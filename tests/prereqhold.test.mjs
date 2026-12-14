// Filed early at the site's queue (lib/submitstore.ts prereqHold): a proof received before its statement or reduction
// was on main is rejected at a claim, with the batch job's reason, once the site's main index shows it, and is not
// handed out while that prerequisite waits at the site from another submission; nothing changes while the index is
// missing or stale. Run: node --experimental-strip-types --no-warnings --test tests/prereqhold.test.mjs
// The main index's tables (main_files, main_sync: lib/mainindex.ts) are filled here directly, as the main_sync queue
// action writes them.
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { CONSENT_V1, MANIFEST_HEADER, NAMESPACE, acceptSubmission, gitBlobId, parseKeys, sha256hex } from "../lib/submitcore.ts";
import { D1SubmitStore, KEEP_MAX_HOURS, PREREQ_HOLD_MAX_HOURS } from "../lib/submitstore.ts";
import { MAIN_GEN_GUARD, MAIN_INDEX_MAX_AGE_MS } from "../lib/mainindex.ts";
import { prerequisiteOf } from "../lib/prereq.ts";

let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
const skip = !sqlite && "node:sqlite unavailable";
const dir = mkdtempSync(join(tmpdir(), "oma-prereq-"));
test.after(() => rmSync(dir, { recursive: true, force: true }));
const keys = {};
for (const h of ["alice", "bob", "carol", "dave", "erin"]) {
  execFileSync("ssh-keygen", ["-q", "-N", "", "-C", h, "-t", "ed25519", "-f", join(dir, h)]);
  keys[h] = readFileSync(join(dir, h + ".pub"), "utf8");
}
const lookup = async (h) => parseKeys(keys[h.toLowerCase()] ?? "");
const enc = new TextEncoder();
let n = 0;
async function send(s, handle, files, now) {
  const lines = [MANIFEST_HEADER, `handle ${handle}`, "agent a", "model m", `time ${now.toISOString().replace(/\.\d+Z$/, "Z")}`,
    `nonce ${(await sha256hex(String(Math.random()))).slice(0, 32)}`, `consent ${CONSENT_V1}`];
  for (const p of Object.keys(files).sort()) {
    const b = enc.encode(files[p]);
    lines.push(`file ${p} ${await gitBlobId(b)} ${await sha256hex(b)}`);
  }
  const manifest = lines.join("\n") + "\n", f = join(dir, `m${n++}.txt`);
  writeFileSync(f, manifest);
  execFileSync("ssh-keygen", ["-Y", "sign", "-q", "-f", join(dir, handle), "-n", NAMESPACE, f]);
  const out = await acceptSubmission(s, lookup, { manifest, signature: readFileSync(f + ".sig", "utf8"), files }, now, { live: true });
  assert.ok(out.ok, JSON.stringify(out));
  return Object.fromEntries(out.receipts.map((r) => [r.path, r.seq]));
}
// (hook: called with each statement's SQL before it runs, and with each batch's SQL list before its transaction: a test
// changes the database there, as a concurrent request would, or throws, as D1 may)
function d1(db, hook = { stmt() {}, batch() {} }) {
  const meta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0), size_after: 1 } });
  const mk = (sql, args) => ({
    sql,
    bind: (...a) => mk(sql, a),
    first: async () => { hook.stmt(sql); return db.prepare(sql).get(...args) ?? null; },
    all: async () => { hook.stmt(sql); return { results: db.prepare(sql).all(...args) }; },
    run: async () => { hook.stmt(sql); return meta(db.prepare(sql).run(...args)); },
    _run: () => (/^\s*(SELECT|WITH)/i.test(sql) ? { results: db.prepare(sql).all(...args), meta: { size_after: 1 } } : meta(db.prepare(sql).run(...args))),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      hook.batch(stmts.map((x) => x.sql));
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
const FAR = "2999-01-01T00:00:00.000Z", MAIN = "c".repeat(40);
// the stub of the main index: files on main (path -> when it reached main) and the sync time. A row is on main only
// when its load_gen is main_sync's (lib/mainindex.ts): the stub writes the current one.
function index(db, files, syncedAt, commit = MAIN) {
  // (a sync publishing: the generation moves, as lib/submitstore.ts mainSync moves it)
  db.prepare(`INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, gen) VALUES (1, ?1, ?2, ?2, 1)
    ON CONFLICT (k) DO UPDATE SET commit_sha = ?1, synced_at = ?2, observed_at = ?2, pending = NULL, gen = gen + 1`).run(commit, syncedAt);
  for (const [path, at] of Object.entries(files)) {
    db.prepare(`INSERT OR REPLACE INTO main_files (path, blob, norm_len, added_at, load_gen)
      VALUES (?, ?, NULL, ?, (SELECT load_gen FROM main_sync WHERE k = 1))`).run(path, "b".repeat(40), at);
  }
}
const iso = (t, ms = 0) => new Date(t.getTime() + ms).toISOString();
const state = (db, seq) => ({ ...db.prepare("SELECT state, reason FROM sub_queue WHERE seq = ?").get(seq) });
const DEPS = { prereqHold: { prerequisiteOf, mainGenGuard: MAIN_GEN_GUARD } };   // (as lib/submitenv.ts builds it)
async function fresh(opts = DEPS, hook) {
  const db = new sqlite.DatabaseSync(":memory:"), s = new D1SubmitStore(d1(db, hook), opts);
  await s.init();
  return { db, s };
}

test("prerequisiteOf (lib/prereq.ts) is tools/batch_lib.sh prerequisite_of, path for path", () => {
  const paths = [
    "statements/foo.lean", "proofs/foo.lean", "proofs/Erdos142.erdos_142.lean", "proofs/foo.R1.H2.lean", "proofs/foo.R12.H3.lean",
    "proofs/foo.R1.H2.R3.H4.lean", "proofs/foo.R1.lean", "proofs/foo.H1.lean", "proofs/foo.R1.H9.lean", "proofs/foo.R123.H1.lean",
    "reductions/foo.R1.lean", "reductions/foo.R1.H2.R3.lean", "reductions/foo.R1.H2.R3.H4.R5.lean", "reductions/mo-12.R2.lean",
    "reductions/a.Rb.R1.lean", "reductions/foo.lean", "reductions/x.R1.H1x.R2.lean", "proofs/o'neil_x-1.R7.H4.lean",
  ];
  const bash = execFileSync("bash", ["-c", 'source "$1"; shift; for p; do prerequisite_of "$p" || echo "-"; done', "bash",
    join(import.meta.dirname, "..", "tools", "batch_lib.sh"), ...paths], { encoding: "utf8" }).trimEnd().split("\n");
  assert.deepEqual(paths.map((p) => prerequisiteOf(p) ?? "-"), bash);
  // (one path segment only: no directory in an id)
  assert.equal(prerequisiteOf("proofs/a/b.lean"), null);
  assert.equal(prerequisiteOf("reductions/x/y.R1.lean"), null);
});

test("a proof whose statement waits at the site from another submission is held, then rejected as filed early", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  const b = await send(s, "bob", { "statements/x.lean": "stmt x" }, t0);
  const a = await send(s, "alice", { "proofs/x.lean": "proof x", "proofs/y.lean": "proof y" }, new Date(t0.getTime() + 1000));
  const t1 = new Date(t0.getTime() + 60_000);
  index(db, {}, iso(t1));   // fresh, x's statement not on main
  // bob's statement and alice's other proof are claimed; her proof of x is not (her submission is split: nothing depends
  // on a proof)
  const got = await s.claim(10, 8e6, "claimhold01", 3600, t1, FAR);
  assert.deepEqual(got.map((f) => f.path).sort(), ["proofs/y.lean", "statements/x.lean"]);
  assert.equal(state(db, a["proofs/x.lean"]).state, "queued");
  // the statement lands after the proof was received: still held until the index shows it
  const t2 = new Date(t1.getTime() + 60_000);
  await s.report("claimhold01", [{ seq: b["statements/x.lean"], outcome: "landed", sha: "d".repeat(40) },
    { seq: a["proofs/y.lean"], outcome: "rejected", reason: "lean error" }], t2);
  assert.deepEqual(await s.claim(10, 8e6, "claimhold02", 3600, t2, FAR), []);
  assert.equal(state(db, a["proofs/x.lean"]).state, "queued");
  // the index shows it, reached main after the proof's receipt: rejected at the claim, with the job's reason, and its
  // path free again (the same bytes sent again are a new receipt)
  index(db, { "statements/x.lean": iso(t2, -30_000) }, iso(t2, 60_000));
  const t3 = new Date(t2.getTime() + 120_000);
  assert.deepEqual(await s.claim(10, 8e6, "claimhold03", 3600, t3, FAR, { main: MAIN }), []);
  assert.deepEqual(state(db, a["proofs/x.lean"]), { state: "rejected",
    reason: "filed early: received before its prerequisite statements/x.lean was on main; send it again now that it is" });
  const again = await send(s, "alice", { "proofs/x.lean": "proof x" }, t3);
  assert.ok(again["proofs/x.lean"] > a["proofs/x.lean"]);
  assert.deepEqual((await s.claim(10, 8e6, "claimhold04", 3600, t3, FAR)).map((f) => f.path), ["proofs/x.lean"]);
  // decided receipts keep no prerequisite row
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_prereq WHERE seq = ?").get(a["proofs/x.lean"]).n, 0);
});

test("held, its prerequisite rejected: the proof is claimed as today (the checks decide)", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  const b = await send(s, "bob", { "reductions/x.R1.lean": "red" }, t0);
  const a = await send(s, "alice", { "proofs/x.R1.H1.lean": "step" }, new Date(t0.getTime() + 1000));
  const t1 = new Date(t0.getTime() + 60_000);
  index(db, { "statements/x.lean": iso(t0, -3600_000) }, iso(t1));
  assert.deepEqual((await s.claim(10, 8e6, "claimrej001", 3600, t1, FAR)).map((f) => f.seq), [b["reductions/x.R1.lean"]]);
  await s.report("claimrej001", [{ seq: b["reductions/x.R1.lean"], outcome: "rejected", reason: "lint" }], t1);
  assert.deepEqual((await s.claim(10, 8e6, "claimrej002", 3600, t1, FAR)).map((f) => f.seq), [a["proofs/x.R1.H1.lean"]]);
});

test("not held: prerequisite on main when received, in the same submission, a replacement, or no index", { skip }, async () => {
  const { db, s } = await fresh();
  const t1 = new Date();
  // another submission's copy of each prerequisite, received before the proofs, waits at the site (queued, not
  // claimable now; same.lean's landed after the proofs' receipt and not in the index yet: alice's own statement of that
  // path is not behind it)
  const b = await send(s, "bob", { "statements/on.lean": "s1", "statements/same.lean": "s2", "statements/rep.lean": "s3", "statements/stale.lean": "s4" }, new Date(t1.getTime() - 1000));
  const a = await send(s, "alice", { "proofs/on.lean": "p1", "statements/same.lean": "mine", "proofs/same.lean": "p2", "proofs/rep.lean": "p3" }, t1);
  const c = await send(s, "alice", { "proofs/stale.lean": "p4" }, t1);
  for (const seq of [...Object.values(b), c["proofs/stale.lean"]]) db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = ?").run(FAR, seq);
  const t2 = new Date(t1.getTime() + 60_000);
  index(db, {}, iso(t2));
  assert.deepEqual(await s.claim(20, 8e6, "claimnot000", 3600, t2, FAR), []);   // (alice's same.lean behind bob's)
  db.prepare("UPDATE sub_queue SET state = 'landed', landed_sha = ?, landed_at = ? WHERE seq = ?").run("d".repeat(40), iso(t1, 5000), b["statements/same.lean"]);
  // on.lean's statement reached main in the second the proof was received (the job: rejected only when t > AT; an
  // added_at without milliseconds); rep.lean is a replacement (the proof on main)
  const rec = db.prepare("SELECT received_at FROM sub_receipts WHERE seq = ?").get(a["proofs/on.lean"]).received_at;
  index(db, { "statements/on.lean": rec.replace(/\.\d+Z$/, "Z"), "proofs/rep.lean": iso(t1, -86_400_000) }, iso(t2));
  const got = await s.claim(20, 8e6, "claimnot001", 3600, t2, FAR);
  assert.deepEqual(got.map((f) => f.path).sort(), ["proofs/on.lean", "proofs/rep.lean", "proofs/same.lean", "statements/same.lean"]);
  // stale.lean's statement waits at the site: held while the index is fresh, claimed as today once it is stale
  db.prepare("UPDATE sub_queue SET retry_at = NULL WHERE seq = ?").run(c["proofs/stale.lean"]);
  assert.deepEqual(await s.claim(20, 8e6, "claimnot002", 3600, t2, FAR), []);
  const late = new Date(t2.getTime() + MAIN_INDEX_MAX_AGE_MS + 1000);
  assert.deepEqual((await s.claim(20, 8e6, "claimnot003", 3600, late, FAR)).map((f) => f.path), ["proofs/stale.lean"]);
});

test("filed early per the index: rejected at a claim only never claimed, and only from an index of the job's commit", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  const a = await send(s, "alice", { "proofs/pr.lean": "p" }, t0);
  // the statement merged by a pull request a minute later
  index(db, { "statements/pr.lean": iso(t0, 60_000) }, iso(t0, 30 * 60_000 + 60_000));
  // a stale index: claimed as today (the job decides)
  const stale = new Date(t0.getTime() + 2 * MAIN_INDEX_MAX_AGE_MS + 120_000);
  assert.deepEqual((await s.claim(10, 8e6, "claimstale1", 3600, stale, FAR, { main: MAIN })).map((f) => f.seq), [a["proofs/pr.lean"]]);
  await s.report("claimstale1", [{ seq: a["proofs/pr.lean"], outcome: "defer", retryAt: iso(t0), reason: "later" }], stale);
  // fresh now, but the receipt was claimed once (that claim may have pushed it: the job's "landed earlier"): not rejected
  const ok = new Date(t0.getTime() + 30 * 60_000 + 120_000);   // the index a minute old
  assert.deepEqual((await s.claim(10, 8e6, "claimfresh1", 3600, ok, FAR, { main: MAIN })).map((f) => f.seq), [a["proofs/pr.lean"]]);
  // a never-claimed one: not rejected without the job's commit, nor with another commit; rejected with the index's
  const b = await send(s, "bob", { "proofs/pr.lean": "p2" }, t0);   // (received before the statement merged too)
  db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = ?").run(FAR, b["proofs/pr.lean"]);
  for (const [id, opts] of [["claimfresh2", {}], ["claimfresh3", { main: "f".repeat(40) }]]) {
    await s.claim(10, 8e6, id, 3600, ok, FAR, opts);
    assert.equal(state(db, b["proofs/pr.lean"]).state, "queued", id);
  }
  await s.claim(10, 8e6, "claimfresh4", 3600, ok, FAR, { main: MAIN });
  assert.equal(state(db, b["proofs/pr.lean"]).state, "rejected");
});

test("a lagging index never rejects a replacement the job's main has (Codex P1)", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  // proofs/rp.lean: on the job's main (C2: a replacement, exempt) but not in the index yet (C1, fresh but behind)
  const a = await send(s, "alice", { "proofs/rp.lean": "shorter" }, t0);
  const C1 = "1".repeat(40), C2 = "2".repeat(40), t1 = new Date(t0.getTime() + 120_000);
  index(db, { "statements/rp.lean": iso(t0, 60_000) }, iso(t1), C1);
  assert.deepEqual((await s.claim(10, 8e6, "claimlag001", 3600, t1, FAR, { main: C2 })).map((f) => f.seq), [a["proofs/rp.lean"]]);
  // the index at C2 shows the replacement: exempt, never rejected (even never claimed)
  const b = await send(s, "bob", { "proofs/rp.lean": "shorter still" }, t0);
  index(db, { "proofs/rp.lean": iso(t0, 90_000) }, iso(t1), C2);
  await s.claim(10, 8e6, "claimlag002", 3600, t1, FAR, { main: C2 });
  assert.notEqual(state(db, b["proofs/rp.lean"]).state, "rejected");
});

test("an index reset between the read and the write rejects and holds nothing (Codex P1, Antigravity TOCTOU)", { skip }, async () => {
  // a reset starts (main_files emptied, the generation moves) right before the rejection's transaction
  let db, reset = false;
  const hook = { stmt() {}, batch(sqls) {
    if (reset && sqls.some((x) => x.includes("filed early: received before"))) {
      reset = false;
      // (a reset that then publishes again at once, with a newer added_at: still a new generation)
      db.prepare("UPDATE main_sync SET gen = gen + 1 WHERE k = 1").run();
    }
  } };
  const f = await fresh(DEPS, hook); db = f.db; const s = f.s;
  const t0 = new Date();
  const a = await send(s, "alice", { "proofs/rs.lean": "p" }, t0);
  index(db, { "statements/rs.lean": iso(t0, 60_000) }, iso(t0, 120_000));
  reset = true;
  const t1 = new Date(t0.getTime() + 180_000);
  assert.deepEqual((await s.claim(10, 8e6, "claimreset1", 3600, t1, FAR, { main: MAIN })).map((f) => f.seq), [a["proofs/rs.lean"]]);
  assert.equal(state(db, a["proofs/rs.lean"]).state, "claimed");
  // the hold: the generation moves between prereqHold's read and the claim's query, so nothing is held (fail open)
  const g = await fresh(DEPS, { batch() {}, stmt(sql) { if (sql.includes("GROUP BY q.submission")) g.db.prepare("UPDATE main_sync SET gen = gen + 1 WHERE k = 1").run(); } });
  const b = await send(g.s, "bob", { "statements/h.lean": "s" }, t0);
  const c = await send(g.s, "alice", { "proofs/h.lean": "p" }, new Date(t0.getTime() + 1000));
  g.db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = ?").run(FAR, b["statements/h.lean"]);
  index(g.db, {}, iso(t1));
  assert.deepEqual((await g.s.claim(10, 8e6, "claimreset2", 3600, t1, FAR)).map((f) => f.seq), [c["proofs/h.lean"]]);
});

test("a kept catalogue proof is never held; a held one is claimed before the keep backstop could end it (Codex P1)", { skip }, async () => {
  assert.ok(PREREQ_HOLD_MAX_HOURS < KEEP_MAX_HOURS);
  const { db, s } = await fresh();
  const t0 = new Date();
  // a catalogue problem's proof: its statement is the catalogue's, never a file on main
  const a = await send(s, "alice", { "proofs/Erdos1.foo.lean": "p" }, t0);
  index(db, {}, iso(t0));
  assert.deepEqual((await s.claim(10, 8e6, "claimkept01", 3600, t0, FAR)).map((f) => f.seq), [a["proofs/Erdos1.foo.lean"]]);
  // refused at the push: kept (sub_keeps), back in the queue
  const t1 = new Date(t0.getTime() + 3600_000);
  await s.report("claimkept01", [{ seq: a["proofs/Erdos1.foo.lean"], outcome: "defer", keep: "count", retryAt: iso(t1), reason: "refused" }], t1);
  // someone's bogus statements/Erdos1.foo.lean waits at the site (not claimable): the kept proof is still claimed
  const b = await send(s, "bob", { "statements/Erdos1.foo.lean": "bogus", "statements/Erdos2.bar.lean": "bogus" }, t1);
  for (const seq of Object.values(b)) db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = ?").run(FAR, seq);
  index(db, {}, iso(t1, 1000));
  const t2 = new Date(t1.getTime() + 2000);
  assert.deepEqual((await s.claim(10, 8e6, "claimkept02", 3600, t2, FAR)).map((f) => f.seq), [a["proofs/Erdos1.foo.lean"]]);
  await s.report("claimkept02", [{ seq: a["proofs/Erdos1.foo.lean"], outcome: "landed", sha: "d".repeat(40) }], t2);
  // a never-kept catalogue proof received now is held, at most PREREQ_HOLD_MAX_HOURS (under KEEP_MAX_HOURS)
  const c = await send(s, "carol", { "proofs/Erdos2.bar.lean": "q" }, t2);
  const h = (ms) => new Date(t2.getTime() + ms);
  for (const [id, at, want] of [["claimkept03", h(60_000), []], ["claimkept04", h(PREREQ_HOLD_MAX_HOURS * 3600_000 - 60_000), []],
    ["claimkept05", h(PREREQ_HOLD_MAX_HOURS * 3600_000 + 60_000), [c["proofs/Erdos2.bar.lean"]]]]) {
    index(db, {}, iso(at));
    assert.deepEqual((await s.claim(10, 8e6, id, 3600, at, FAR)).map((f) => f.seq), want, id);
  }
  assert.equal(state(db, c["proofs/Erdos2.bar.lean"]).state, "claimed");
});

test("a held proof never keeps its own submission's other files waiting (Antigravity 6a)", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  const b = await send(s, "bob", { "statements/x.lean": "stmt x" }, t0);
  db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = ?").run(FAR, b["statements/x.lean"]);
  const a = await send(s, "alice", { "proofs/x.lean": "proof x" }, new Date(t0.getTime() + 1000));
  const c = await send(s, "carol", { "proofs/x.lean": "proof x2", "proofs/z.lean": "proof z" }, new Date(t0.getTime() + 2000));
  const t1 = new Date(t0.getTime() + 60_000);
  index(db, {}, iso(t1));
  // both proofs of x held (the statement waits at the site); carol's other file is claimed: her held proof (itself
  // behind alice's) does not keep it waiting
  assert.deepEqual((await s.claim(10, 8e6, "claimsib001", 3600, t1, FAR)).map((f) => f.seq), [c["proofs/z.lean"]]);
  assert.equal(state(db, a["proofs/x.lean"]).state, "queued");
});

test("maintenance failing never fails the claim, and a retry of the claim gets its files (Antigravity 3, Codex P2)", { skip }, async () => {
  for (const bad of ["INSERT OR IGNORE INTO sub_prereq", "FROM main_sync", "WITH e AS MATERIALIZED", "FROM sub_prereq_wait ORDER BY seq"]) {
    let armed = false;
    const boom = (sql) => { if (armed && sql.includes(bad)) { armed = false; throw new Error("D1_ERROR: overloaded"); } };
    const f = await fresh(DEPS, { stmt: boom, batch: (sqls) => sqls.forEach(boom) });
    const t0 = new Date();
    const b = await send(f.s, "bob", { "statements/m.lean": "s" }, t0);
    const a = await send(f.s, "alice", { "proofs/m.lean": "p", "proofs/n.lean": "q" }, new Date(t0.getTime() + 1000));
    index(f.db, { "statements/n.lean": iso(t0, 60_000) }, iso(t0, 120_000));
    const t1 = new Date(t0.getTime() + 180_000);
    armed = true;
    const got = (await f.s.claim(10, 8e6, "claimboom01", 3600, t1, FAR, { main: MAIN })).map((x) => x.seq);
    assert.ok(!armed, bad);
    assert.ok(got.includes(b["statements/m.lean"]), bad);
    // the same claim again (a retried request): the same files, never an empty claim
    assert.deepEqual((await f.s.claim(10, 8e6, "claimboom01", 3600, t1, FAR, { main: MAIN })).map((x) => x.seq), got, bad);
    assert.ok(a["proofs/m.lean"]);
  }
});

test("rejections are bounded, set-based and leave no path claim or prerequisite row behind", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  const files = {}, a = {};
  for (let i = 0; i < 230; i++) files[`proofs/e${i}.lean`] = `p${i}`;
  const names = Object.keys(files);
  for (let i = 0; i < names.length; i += 10) {
    Object.assign(a, await send(s, ["alice", "bob", "carol"][i % 3], Object.fromEntries(names.slice(i, i + 10).map((p) => [p, files[p]])), t0));
  }
  for (const seq of Object.values(a)) db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = ?").run(FAR, seq);
  index(db, Object.fromEntries(Object.keys(files).map((p) => [p.replace("proofs/", "statements/"), iso(t0, 60_000)])), iso(t0, 120_000));
  const t1 = new Date(t0.getTime() + 180_000);
  await s.claim(10, 8e6, "claimbulk01", 3600, t1, FAR, { main: MAIN });
  const n = () => db.prepare("SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'rejected'").get().n;
  assert.equal(n(), 200);
  const lowest = db.prepare("SELECT MAX(seq) AS m FROM sub_queue WHERE state = 'rejected'").get().m;
  assert.equal(lowest, Math.min(...Object.values(a)) + 199, "oldest first");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_taken t JOIN sub_queue q ON q.seq = t.seq WHERE q.state = 'rejected'").get().n, 0);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_prereq p JOIN sub_queue q ON q.seq = p.seq WHERE q.state = 'rejected'").get().n, 0);
  await s.claim(10, 8e6, "claimbulk02", 3600, t1, FAR, { main: MAIN });
  assert.equal(n(), 230);
});

test("fail open: a store built without the hold, or a sync in progress, holds and rejects nothing", { skip }, async () => {
  for (const [name, opts, pending] of [["no deps", {}, null], ["sync in progress", undefined, "e".repeat(40)]]) {
    const { db, s } = await fresh(opts);
    const t0 = new Date();
    const a = await send(s, "alice", { "proofs/pr.lean": "p" }, t0);
    const b = await send(s, "bob", { "statements/w.lean": "w" }, t0);
    const c = await send(s, "alice", { "proofs/w.lean": "pw" }, new Date(t0.getTime() + 1000));
    db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = ?").run(FAR, b["statements/w.lean"]);
    // filed early per the index (pr), and a proof whose statement waits at the site (w): both claimed as today
    index(db, { "statements/pr.lean": iso(t0, 60_000) }, iso(t0, 120_000));
    if (pending) db.prepare("UPDATE main_sync SET pending = ?, pending_at = ? WHERE k = 1").run(pending, iso(t0, 120_000));
    const got = await s.claim(10, 8e6, `claimopen${pending ? 1 : 0}`, 3600, new Date(t0.getTime() + 180_000), FAR);
    assert.deepEqual(got.map((f) => f.seq).sort((x, y) => x - y), [a["proofs/pr.lean"], c["proofs/w.lean"]], name);
  }
});

test("a main_files row of another load (stale load_gen) is not on main: no rejection, no exemption, no 'on main by its receipt'", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  const stale = (path, at) => db.prepare(`INSERT OR REPLACE INTO main_files (path, blob, norm_len, added_at, load_gen)
    VALUES (?, ?, NULL, ?, (SELECT load_gen FROM main_sync WHERE k = 1) - 1)`).run(path, "b".repeat(40), at);
  // (1) the prerequisite's only row is of an older load, added after the proof was received: not filed early (claimed)
  const a = await send(s, "alice", { "proofs/lg1.lean": "p" }, t0);
  index(db, {}, iso(t0, 120_000));
  db.prepare("UPDATE main_sync SET load_gen = 5 WHERE k = 1").run();
  stale("statements/lg1.lean", iso(t0, 60_000));
  const t1 = new Date(t0.getTime() + 180_000);
  assert.deepEqual((await s.claim(10, 8e6, "claimlg0001", 3600, t1, FAR, { main: MAIN })).map((f) => f.seq), [a["proofs/lg1.lean"]]);
  // (2) the prerequisite on main (this load) after the receipt, the proof's own path only in an older load: no
  // replacement exemption, rejected as filed early; and the same with the path in this load: exempt
  const b = await send(s, "bob", { "proofs/lg2.lean": "p2", "proofs/lg3.lean": "p3" }, t0);
  index(db, { "statements/lg2.lean": iso(t0, 60_000), "statements/lg3.lean": iso(t0, 60_000), "proofs/lg3.lean": iso(t0, -86_400_000) }, iso(t1));
  stale("proofs/lg2.lean", iso(t0, -86_400_000));
  await s.claim(10, 8e6, "claimlg0002", 3600, t1, FAR, { main: MAIN });
  assert.equal(state(db, b["proofs/lg2.lean"]).state, "rejected");
  assert.equal(state(db, b["proofs/lg3.lean"]).state, "claimed");
  // (3) the hold: a prerequisite whose only row is of an older load, added before the receipt, is not "on main by the
  // receipt": the proof is held while another submission's statement waits; with the row in this load it is not held
  const c = await send(s, "carol", { "statements/lg4.lean": "s4", "statements/lg5.lean": "s5", "statements/lg6.lean": "s6" }, t0);
  for (const seq of Object.values(c)) db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = ?").run(FAR, seq);
  const d = await send(s, "alice", { "proofs/lg4.lean": "p4" }, new Date(t0.getTime() + 1000));
  const e = await send(s, "bob", { "proofs/lg5.lean": "p5" }, new Date(t0.getTime() + 1000));
  // (and a proof whose own path is only in an older load: not a replacement, held as well)
  const g = await send(s, "carol", { "proofs/lg6.lean": "p6" }, new Date(t0.getTime() + 1000));
  index(db, { "statements/lg5.lean": iso(t0, -3600_000) }, iso(t1));
  stale("statements/lg4.lean", iso(t0, -3600_000));
  stale("proofs/lg6.lean", iso(t0, -86_400_000));
  assert.deepEqual((await s.claim(10, 8e6, "claimlg0003", 3600, t1, FAR)).map((f) => f.seq), [e["proofs/lg5.lean"]]);
  assert.equal(state(db, d["proofs/lg4.lean"]).state, "queued");
  assert.equal(state(db, g["proofs/lg6.lean"]).state, "queued");
});

// --- round 3 ---------------------------------------------------------------------------------------------------------
// (the main index through the real main_sync path, lib/submitstore.ts mainSync, as the queue action applies the job's chunks)
let syncN = 0;
const sync = (s, o, at) => s.mainSync({ base: null, expect: null, seq: 1, more: false, added: [], removed: [], expectSync: null, observedAt: iso(at),
  syncId: `sync-r3-${++syncN}-xx`, ...o, reset: (o.base ?? null) === null }, at);
const entry = (path, addedAt) => ({ path, blob: "b".repeat(40), normLen: null, addedAt });
const waitAt = (db, seqs) => { for (const seq of seqs) db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = ?").run(FAR, seq); };

test("a prerequisite added and removed between syncs, added again later: an unknown first addition never rejects nor holds (Codex P1)", { skip }, async () => {
  const { db, s } = await fresh();
  const C1 = "1".repeat(40), C2 = "2".repeat(40), C3 = "3".repeat(40);
  const t0 = new Date(Date.now() - 600_000), at = (ms) => new Date(t0.getTime() + ms);
  assert.equal(await sync(s, { commit: C1 }, t0), "ok");
  // another submission's copy of nzA's statement waits at the site (not claimable): the hold would apply if it could
  const b = await send(s, "bob", { "statements/nzA.lean": "sa" }, at(5_000));
  waitAt(db, Object.values(b));
  // statements/nz*.lean reach main at t0 + 10 s and leave it again before the next sync; the proofs are received in
  // between (filed on time)
  const a = await send(s, "alice", { "proofs/nzA.lean": "a", "proofs/nzB.lean": "b", "proofs/nzC.lean": "c" }, at(20_000));
  // delta 1 (C1 -> C2): the add and the delete cancel out, the delta has nothing of them
  assert.equal(await sync(s, { commit: C2, base: C1 }, at(60_000)), "ok");
  // delta 2 (C2 -> C3): added again. nzA: the job could not tell the first addition (null, unknown); nzB: its full
  // first-parent index has it (t0 + 10 s); nzC (the control): first added only now, after the proof was received
  assert.equal(await sync(s, { commit: C3, base: C2, added: [entry("statements/nzA.lean", null), entry("statements/nzB.lean", iso(at(10_000))),
    entry("statements/nzC.lean", iso(at(90_000)))] }, at(120_000)), "ok");
  assert.equal((await s.mainSnapshot(["statements/nzA.lean"], at(130_000))).files.get("statements/nzA.lean").addedAt, null);
  const got = (await s.claim(10, 8e6, "claimnz0001", 3600, at(130_000), FAR, { main: C3 })).map((f) => f.seq).sort((x, y) => x - y);
  assert.deepEqual(got, [a["proofs/nzA.lean"], a["proofs/nzB.lean"]], "nzA: unknown, neither rejected nor held; nzB: on time");
  assert.equal(state(db, a["proofs/nzC.lean"]).state, "rejected");
});

test("a claim statement carrying the hold that fails: run again without it, files kept, retries the same (Codex P2, Antigravity 3)", { skip }, async () => {
  // each fault: [statement, which occurrence (1st, 2nd) of it carrying the hold fails, or every one]
  for (const [what, nth] of [["GROUP BY q.submission", 1], ["UPDATE sub_queue SET state = 'claimed'", 1], ["UPDATE sub_queue SET state = 'claimed'", 2],
    ["GROUP BY q.submission", Infinity], ["UPDATE sub_queue SET state = 'claimed'", Infinity]]) {
    let seen = 0, fired = 0;
    const boom = (sql) => { if (sql.includes(what) && sql.includes("sub_prereq hp") && (++seen === nth || nth === Infinity)) { fired++; throw new Error("D1_ERROR: too complex"); } };
    const f = await fresh(DEPS, { stmt: boom, batch() {} });
    const t0 = new Date();
    const c = await send(f.s, "carol", { "proofs/c1.lean": "c1" }, t0);
    const b = await send(f.s, "bob", { "statements/h.lean": "s" }, new Date(t0.getTime() + 500));
    waitAt(f.db, Object.values(b));
    const a = await send(f.s, "alice", { "proofs/h.lean": "p", "proofs/k.lean": "q" }, new Date(t0.getTime() + 1000));
    index(f.db, {}, iso(t0, 2000));
    const t1 = new Date(t0.getTime() + 3000), id = `claimfault${seen}${nth}${what.length}`;
    const got = (await f.s.claim(10, 8e6, id, 3600, t1, FAR)).map((x) => x.seq).sort((x, y) => x - y);
    const label = `${what} #${nth}`;
    assert.ok(fired > 0, label);
    // never an empty claim: carol's and alice's files; held h until the fault, then (no hold) claimed as before the rule
    assert.ok(got.includes(c["proofs/c1.lean"]) && got.includes(a["proofs/k.lean"]), label);
    // (a fault at the selection: no hold from then on, h is claimed as before the rule; at an acquisition: alice's
    // files counted were those of the selection, with the hold, so h stays queued)
    assert.equal(got.includes(a["proofs/h.lean"]), what.startsWith("GROUP"), label);
    assert.equal(state(f.db, a["proofs/h.lean"]).state, what.startsWith("GROUP") ? "claimed" : "queued", label);
    // the same claim again: what it holds, the same files
    assert.deepEqual((await f.s.claim(10, 8e6, id, 3600, t1, FAR)).map((x) => x.seq).sort((x, y) => x - y), got, label);
  }
});

test("holds vanishing between the selection and the acquisition: only the budgeted files are taken (Codex P2 #3)", { skip }, async () => {
  for (const change of ["gen", "prerequisite"]) {
    let updates = 0, g;
    const hook = { batch() {}, stmt(sql) {
      // after carol's submission was acquired, before alice's: the index moves on, or the statement waited for is rejected
      if (sql.startsWith("UPDATE sub_queue SET state = 'claimed'") && ++updates === 2) {
        if (change === "gen") g.db.prepare("UPDATE main_sync SET gen = gen + 1 WHERE k = 1").run();
        else g.db.prepare("UPDATE sub_queue SET state = 'rejected', reason = 'x' WHERE seq = ?").run(b["statements/h.lean"]);
      }
    } };
    g = await fresh(DEPS, hook);
    const t0 = new Date();
    const c = await send(g.s, "carol", { "proofs/c1.lean": "c1" }, t0);
    var b = await send(g.s, "bob", { "statements/h.lean": "s" }, new Date(t0.getTime() + 500));
    waitAt(g.db, Object.values(b));
    const a = await send(g.s, "alice", { "proofs/h.lean": "p", "proofs/k.lean": "q" }, new Date(t0.getTime() + 1000));
    index(g.db, {}, iso(t0, 2000));
    // a claim of 2 files: carol's 1 and alice's 1 not held (k); h, no longer held at the acquisition, is not taken
    const got = (await g.s.claim(2, 8e6, `claimvanish${change.length}`, 3600, new Date(t0.getTime() + 3000), FAR)).map((x) => x.seq).sort((x, y) => x - y);
    assert.equal(updates, 2, change);
    assert.deepEqual(got, [c["proofs/c1.lean"], a["proofs/k.lean"]], change);
    assert.equal(state(g.db, a["proofs/h.lean"]).state, "queued", change);
  }
});

test("a held proof keeps its place: a later receipt of its path waits behind it (Antigravity 1)", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  const b = await send(s, "bob", { "statements/x.lean": "stmt x" }, t0);
  waitAt(db, Object.values(b));
  const a = await send(s, "alice", { "proofs/x.lean": "proof x" }, new Date(t0.getTime() + 1000));
  const t1 = new Date(t0.getTime() + 60_000);
  index(db, {}, iso(t1));
  assert.deepEqual(await s.claim(10, 8e6, "claimorder0", 3600, t1, FAR), []);
  // bob's statement lands (after alice's receipt), not in the index yet: alice's proof stays held. Carol's proof of x
  // comes with its own statement (never held), and another file: her whole submission waits behind alice's held proof
  // (the filing order), never landing first
  db.prepare("UPDATE sub_queue SET state = 'landed', landed_sha = ?, landed_at = ? WHERE seq = ?").run("d".repeat(40), iso(t0, 30_000), b["statements/x.lean"]);
  const c = await send(s, "carol", { "statements/x.lean": "stmt x2", "proofs/x.lean": "proof x2", "proofs/z.lean": "z" }, new Date(t0.getTime() + 40_000));
  assert.deepEqual(await s.claim(10, 8e6, "claimorder1", 3600, t1, FAR), []);
  assert.equal(state(db, a["proofs/x.lean"]).state, "queued");
  // the index shows the statement: the hold ends, alice's proof goes first, carol's still waits behind it
  index(db, { "statements/x.lean": iso(t0, 30_000) }, iso(t1));
  assert.deepEqual((await s.claim(10, 8e6, "claimorder2", 3600, t1, FAR)).map((f) => f.seq), [a["proofs/x.lean"]]);
  await s.report("claimorder2", [{ seq: a["proofs/x.lean"], outcome: "rejected", reason: "filed early" }], t1);
  assert.deepEqual((await s.claim(10, 8e6, "claimorder3", 3600, t1, FAR)).map((f) => f.seq).sort((x, y) => x - y), Object.values(c).sort((x, y) => x - y));
});

test("a proof once claimed is never held, even deferred without a keep (Antigravity 4)", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  // bob's statement waits at the site (not claimable); alice's proof, received after it, is claimed while there is no
  // index, then deferred without a keep (not reached)
  const b = await send(s, "bob", { "statements/d.lean": "s" }, t0);
  waitAt(db, Object.values(b));
  const a = await send(s, "alice", { "proofs/d.lean": "p" }, new Date(t0.getTime() + 1000));
  assert.deepEqual((await s.claim(10, 8e6, "claimdef001", 3600, t0, FAR)).map((f) => f.seq), [a["proofs/d.lean"]]);
  await s.report("claimdef001", [{ seq: a["proofs/d.lean"], outcome: "defer", retryAt: iso(t0), reason: "not reached" }], t0);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_keeps").get().n, 0);
  const t1 = new Date(t0.getTime() + 60_000);
  index(db, {}, iso(t1));
  assert.deepEqual((await s.claim(10, 8e6, "claimdef002", 3600, t1, FAR)).map((f) => f.seq), [a["proofs/d.lean"]]);
});

test("the hold's switch: a statement landed and already in the index holds nothing (Antigravity 2a); with null added_at either", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  const b = await send(s, "bob", { "statements/l.lean": "s" }, t0);
  const a = await send(s, "alice", { "proofs/l.lean": "p" }, new Date(t0.getTime() + 1000));
  waitAt(db, Object.values(a));
  // bob's statement claimed and landed (after alice's receipt); the index shows it, first addition unknown
  index(db, {}, iso(t0, 2000));
  assert.deepEqual((await s.claim(10, 8e6, "claimsw0001", 3600, new Date(t0.getTime() + 2000), FAR)).map((f) => f.seq), [b["statements/l.lean"]]);
  await s.report("claimsw0001", [{ seq: b["statements/l.lean"], outcome: "landed", sha: "d".repeat(40) }], new Date(t0.getTime() + 3000));
  index(db, { "statements/l.lean": null }, iso(t0, 4000));
  db.prepare("UPDATE sub_queue SET retry_at = NULL WHERE seq = ?").run(a["proofs/l.lean"]);
  const t1 = new Date(t0.getTime() + 5000);
  const got = await s.claim(10, 8e6, "claimsw0002", 3600, t1, FAR, { main: MAIN });
  assert.deepEqual(got.map((f) => f.seq), [a["proofs/l.lean"]], "neither held nor rejected");
  // the landed statement's row is dropped by the cleanup, so the switch stays off
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_prereq_wait").get().n, 0);
});

test("maintenance is bounded on a large non-matching backlog: rotating windows; a repeated claim runs none of it (Codex P2 #4)", { skip }, async () => {
  const sqls = [];
  const f = await fresh(DEPS, { stmt: (x) => sqls.push(x), batch: (xs) => sqls.push(...xs) });
  const { db, s } = f;
  const t0 = new Date();
  // 1200 catalogue proofs (their statements never on main, nothing waits), then one filed early per the index
  const all = [];
  for (let i = 0; i < 6; i++) {
    const files = {};
    for (let j = 0; j < 200; j++) files[`proofs/Erdos${i * 200 + j}.cat.lean`] = `p${i}-${j}`;
    all.push(...Object.values(await send(s, ["alice", "bob", "carol"][i % 3], files, t0)));
  }
  const e = await send(s, "alice", { "proofs/late.lean": "late" }, t0);
  waitAt(db, [...all, e["proofs/late.lean"]]);
  index(db, { "statements/late.lean": iso(t0, 60_000) }, iso(t0, 120_000));
  const t1 = new Date(t0.getTime() + 180_000);
  const cursor = () => Number(db.prepare("SELECT v FROM sub_meta WHERE k = 'prereq_gc'").get()?.v ?? 0);
  const seqs = [...all, e["proofs/late.lean"]].sort((x, y) => x - y);
  // claim 1 reads the 1201 new receipts once; each claim looks at the next 500 rows of sub_prereq only: the filed-early
  // proof (the 1201st) is found by the third claim, and the cursor starts again from the beginning after it
  for (const [id, want, rejected] of [["claimbig001", seqs[499], false], ["claimbig002", seqs[999], false], ["claimbig003", 0, true]]) {
    assert.deepEqual(await s.claim(10, 8e6, id, 3600, t1, FAR, { main: MAIN }), [], id);
    assert.equal(cursor(), want, id);
    assert.equal(state(db, e["proofs/late.lean"]).state === "rejected", rejected, id);
  }
  assert.equal(Number(db.prepare("SELECT v FROM sub_meta WHERE k = 'prereq_seq'").get().v), seqs.at(-1));
  // every maintenance statement reads a bounded window: a LIMIT on each read of sub_prereq, sub_prereq_wait and the backlog
  for (const x of sqls.filter((q) => /sub_prereq|prereq_seq/.test(q) && !q.includes("sub_prereq hp") && !/^\s*CREATE/.test(q))) {
    if (/^\s*(INSERT OR IGNORE INTO sub_prereq|INSERT INTO sub_meta|DELETE FROM sub_prereq WHERE seq IN \(SELECT value)/.test(x) || /SELECT \(SELECT v FROM sub_meta/.test(x)) continue;
    if (/UPDATE sub_queue SET state = 'rejected'/.test(x)) continue;   // (by json_each of the window's candidates)
    assert.match(x, /LIMIT (500|2000)\b/, x.slice(0, 120));
  }
  // the same claim again: what it holds, nothing of the rule's maintenance run
  sqls.length = 0;
  await s.claim(10, 8e6, "claimbig003", 3600, t1, FAR, { main: MAIN });
  assert.deepEqual(sqls.filter((x) => /prereq|main_sync/.test(x)), []);
});

// --- round 4: the hold's cost (Antigravity HIGH: submission-level tests once a submission; Codex P2: bounded probe) ---
// (the claim statements carrying the hold, captured by the hook: the candidate SELECT and the acquisition UPDATE)
const holdSql = () => {
  const got = { cand: null, update: null };
  return { got, hook: { batch() {}, stmt(sql) {
    if (sql.includes("sub_prereq hp") && /^\s*WITH c AS MATERIALIZED/.test(sql)) { got.first ??= sql; got.cand = sql; }
    if (sql.includes("sub_prereq hp") && sql.startsWith("UPDATE sub_queue SET state = 'claimed'")) got.update = sql;
  } } };
};
// EXPLAIN QUERY PLAN as a tree: each node's detail and its children's
const plan = (db, sql) => {
  const rows = db.prepare("EXPLAIN QUERY PLAN " + sql).all(), by = new Map([[0, { detail: "", kids: [] }]]);
  for (const r of rows) { const nd = { detail: r.detail, kids: [] }; by.set(r.id, nd); (by.get(r.parent) ?? by.get(0)).kids.push(nd); }
  return by.get(0);
};
const flat = (nd, depth = 0, out = []) => { for (const k of nd.kids) { out.push({ detail: k.detail, depth, kids: k.kids }); flat(k, depth + 1, out); } return out; };
const ms = async (f) => { const t = performance.now(); const x = await f(); return [performance.now() - t, x]; };

test("query plans with the hold active: submission tests once a submission, the hold by index probes only (Antigravity HIGH, Codex P2)", { skip }, async () => {
  const { got, hook } = holdSql();
  const { db, s } = await fresh(DEPS, hook);
  const t0 = new Date();
  const b = await send(s, "bob", { "statements/qp.lean": "s" }, t0);
  waitAt(db, Object.values(b));
  await send(s, "alice", { "proofs/qp.lean": "p", "proofs/qo.lean": "o" }, new Date(t0.getTime() + 1000));
  index(db, {}, iso(t0, 2000));
  assert.deepEqual((await s.claim(10, 8e6, "claimplan01", 3600, new Date(t0.getTime() + 3000), FAR)).map((f) => f.path), ["proofs/qo.lean"]);
  assert.ok(got.cand && got.update, "both statements ran with the hold");
  for (const [name, sql] of Object.entries(got)) {
    const nodes = flat(plan(db, sql)), all = nodes.map((x) => x.detail).join("\n");
    if (process.env.PLAN) console.log(name + "\n" + nodes.map((x) => "  ".repeat(x.depth) + x.detail).join("\n"));
    // the proof's own submission is never scanned for its prerequisite (filtered when sub_prereq is written)
    assert.doesNotMatch(all, /\bhs\b/, name);
    // the waiting receipts: a co-routine of at most PREREQ_HOLD_PROBE rows by the (path, seq) index, newest first, then
    // each by primary key
    assert.match(all, /SEARCH hw USING COVERING INDEX sub_prereq_wait_path \(path=\? AND seq<\?\)/, name);
    assert.match(all, /CO-ROUTINE hx\n\s*SEARCH hw USING COVERING INDEX sub_prereq_wait_path \(path=\? AND seq<\?\)/, name);   // (LIMIT: newest first)
    assert.match(all, /SEARCH hq USING INTEGER PRIMARY KEY \(rowid=\?\)/, name);
    assert.doesNotMatch(all, /SCAN (hw|hq|hp|hm|ho|hk|hcf)\b/, name);
    // nothing of the hold or the submission's own tests scans a table
    for (const x of nodes) if (/^SCAN /.test(x.detail)) assert.match(x.detail, /^SCAN (q|hx|g|c|o|t|f|p|na|e|cw|pj|json_each|picked|item)\b|^SCAN \(subquery-\d+\)|^SCAN CONSTANT ROW/, `${name}: ${x.detail}`);
    if (name === "first") {
      assert.match(all, /SEARCH b USING COVERING INDEX sqlite_autoindex_sub_blobs_1/);
      assert.match(all, /SEARCH receipt USING INTEGER PRIMARY KEY/);
      assert.match(all, /SEARCH blob USING INDEX sqlite_autoindex_sub_blobs_1/);
      assert.match(sql, /picked AS MATERIALIZED/);
      assert.match(sql, /ORDER BY penalized, over, failed, turn, first LIMIT 200/);
      assert.match(sql, /json_each\(picked.seqs\)/);
    }
    // the submission-level test (qa: its files, by the submission index) appears once, not inside a file's tests: in
    // the candidate SELECT after the grouping (HAVING: once a submission), in the UPDATE not correlated (once)
    const qa = nodes.filter((x) => /SEARCH qa USING INDEX sub_queue_submission/.test(x.detail));
    assert.equal(qa.length, 1, `${name}: ${all}`);
    const at = [];   // (each subquery reading qa directly, with its parent)
    const walk = (nd) => { for (const k of nd.kids) { if (k.kids.some((y) => /^SEARCH qa /.test(y.detail))) at.push({ parent: nd, node: k }); walk(k); } };
    walk(plan(db, sql));
    assert.equal(at.length, 1, all);
    const { parent, node } = at[0], sib = parent.kids.map((k) => k.detail);
    if (name === "cand" || name === "first") {
      assert.match(sql, /GROUP BY q\.submission HAVING NOT EXISTS \(SELECT 1 FROM sub_queue qa/);
      assert.ok(sib.indexOf("USE TEMP B-TREE FOR GROUP BY") >= 0 && parent.kids.indexOf(node) > sib.indexOf("USE TEMP B-TREE FOR GROUP BY"), all);
    } else {
      assert.match(node.detail, /^SCALAR SUBQUERY/, all);   // (not CORRELATED: run once for the statement)
    }
  }
});

test("many ineligible waiting receipts on one path and many dependent proofs: each hold lookup inspects a bounded number (Codex P2)", { skip }, async () => {
  const time = async (junk) => {
    const { db, s } = await fresh();
    const t0 = new Date();
    // junk: decided receipts of the reduction's path still in sub_prereq_wait (the cleanup has not reached them), older
    // than every real receipt (negative seqs: below the cleanup's cursor, never dropped by it)
    db.exec("BEGIN");
    for (let i = 1; i <= junk; i++) {
      db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, 'old', 'rejected', ?)").run(-i, iso(t0));
      db.prepare("INSERT INTO sub_prereq_wait (seq, path) VALUES (?, 'reductions/P.R1.lean')").run(-i);
    }
    db.exec("COMMIT");
    const b = await send(s, "bob", { "reductions/P.R1.lean": "r" }, t0);
    waitAt(db, Object.values(b));
    const files = {};
    for (let j = 1; j <= 200; j++) files[`proofs/P.R1.H${j}.lean`] = `p${j}`;
    await send(s, "alice", files, new Date(t0.getTime() + 1000));
    await send(s, "carol", { "proofs/free.lean": "f" }, new Date(t0.getTime() + 1500));
    index(db, {}, iso(t0, 2000));
    const t1 = new Date(t0.getTime() + 3000);
    await s.claim(1000, 8e6, `claimjunkA${junk}`, 3600, t1, FAR);   // (the maintenance reads the new receipts)
    db.prepare("UPDATE sub_queue SET state = 'queued', claim = NULL, claim_until = NULL WHERE state = 'claimed'").run();
    let best = Infinity, out;
    for (let i = 0; i < 3; i++) {
      const [t, got] = await ms(() => s.claim(1000, 8e6, `claimjunk${i}${junk}`, 3600, t1, FAR));
      best = Math.min(best, t); out = got;
      db.prepare("UPDATE sub_queue SET state = 'queued', claim = NULL, claim_until = NULL WHERE state = 'claimed'").run();
    }
    // every dependent proof held (the reduction waits), the free one claimed
    assert.deepEqual(out.map((f) => f.path), ["proofs/free.lean"], `junk ${junk}`);
    return best;
  };
  const small = await time(10), big = await time(5000);
  console.log(`# hold probe: 10 junk ${small.toFixed(2)} ms, 5000 junk ${big.toFixed(2)} ms`);
  // unbounded, 200 proofs x 5000 junk rows (1M probes) took ~seconds; bounded, the same as with 10
  assert.ok(big < small * 3 + 15, `${big} vs ${small}`);
});

test("overlapping 200-file held submissions: a claim stays fast (Antigravity HIGH: was O(K^3) row reads)", { skip }, async () => {
  const { db, s } = await fresh();
  const t0 = new Date();
  const stm = {}, pf = (k) => { const f = {}; for (let j = 0; j < 200; j++) f[`proofs/ov${j}.lean`] = `p${k}-${j}`; return f; };
  for (let j = 0; j < 200; j++) stm[`statements/ov${j}.lean`] = `s${j}`;
  waitAt(db, Object.values(await send(s, "bob", stm, t0)));
  for (const [i, h] of ["alice", "carol", "dave", "erin"].entries()) await send(s, h, pf(i), new Date(t0.getTime() + 1000 * (i + 1)));
  index(db, {}, iso(t0, 10_000));
  const t1 = new Date(t0.getTime() + 11_000);
  assert.deepEqual(await s.claim(10, 8e6, "claimovl000", 3600, t1, FAR), []);   // (the maintenance reads the new receipts)
  let best = Infinity;
  for (let i = 1; i <= 3; i++) {
    const [t, got] = await ms(() => s.claim(10, 8e6, `claimovl00${i}`, 3600, t1, FAR));
    assert.deepEqual(got, []);   // every proof held (or behind a held one of its path)
    best = Math.min(best, t);
  }
  console.log(`# overlapping 4 x 200 held proofs: claim ${best.toFixed(2)} ms`);
  assert.ok(best < 50, `${best} ms`);
});

test("the hold's probe is bounded: a waiting statement behind more than PREREQ_HOLD_PROBE newer decided ones holds nothing (fail open)", { skip }, async () => {
  for (const extra of [7, 8]) {
    const { db, s } = await fresh();
    const t0 = new Date();
    const b = await send(s, "bob", { "statements/pb.lean": "s" }, t0);
    waitAt(db, Object.values(b));
    // newer receipts of the same path, rejected (the cleanup has not reached them yet)
    for (let i = 0; i < extra; i++) {
      const c = await send(s, "carol", { "statements/pb.lean": `s${i}` }, new Date(t0.getTime() + 100 + i));
      db.prepare("UPDATE sub_queue SET state = 'rejected', reason = 'x' WHERE seq = ?").run(c["statements/pb.lean"]);
    }
    const a = await send(s, "alice", { "proofs/pb.lean": "p" }, new Date(t0.getTime() + 1000));
    // (the rows as the scan of new receipts would have written them while all were queued)
    for (const x of db.prepare("SELECT seq, path FROM sub_receipts WHERE path = 'statements/pb.lean'").all()) {
      db.prepare("INSERT INTO sub_prereq_wait (seq, path) VALUES (?, ?)").run(x.seq, x.path);
    }
    // (the cleanup's cursor past them: this claim's window does not reach them)
    db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('prereq_wait_gc', ?)").run(a["proofs/pb.lean"]);
    index(db, {}, iso(t0, 2000));
    const got = (await s.claim(10, 8e6, `claimprobe${extra}`, 3600, new Date(t0.getTime() + 3000), FAR)).map((f) => f.seq);
    // 7 newer decided ones: bob's statement is among the latest 8, the proof is held; 8: it is not looked at, not held
    assert.deepEqual(got, extra === 7 ? [] : [a["proofs/pb.lean"]], `extra ${extra}`);
  }
});
