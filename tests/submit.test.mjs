// Submissions through the site (lib/submitcore.ts, lib/submitstore.ts): manifests, SSH signatures made by ssh-keygen
// (Ed25519, ECDSA, RSA), the door's checks and the receipt chain, against an in-memory store and, when node:sqlite is
// available, the D1 store's SQL. Run: node --experimental-strip-types --no-warnings --test tests/submit.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import {
  CONSENT_V1, MANIFEST_HEADER, NAMESPACE, LIMITS, acceptSubmission, gitBlobId, parseKeys, parseManifest, parseSshSig,
  receiptLine, sha256hex, verifyChain, verifySshSig, parseResults, parseCredits, receiptAsPr, receiptUrl, githubKeyLookup, earliestView,
  readLimited, QUEUE_BODY_MAX, parseRestoreGuard, restoreGate, checkpointState, restoreGuardReader, GUARD_KEYS, GUARD_TTL_MS, GUARD_STALE_MS,
  kvSeqMark, SEQ_MARK_KEY, earliestCacheKey, EARLIEST_TTL, openPrNumbers, openPrSet,
} from "../lib/submitcore.ts";
import { isShorter, normLen } from "../lib/mainindex.ts";
import { D1SubmitStore, DEPENDENT_WAIT_RE, HOLD_RANGES, claimTimeBad, ORDER_HOLD_SECONDS, SECOND_TRY_NOTE, KEEP_HOURS, KEEP_LONE_HOURS, KEEP_MAX, KEEP_MAX_HOURS, MAX_ATTEMPTS, LAPSES_ALONE, LAPSES_ALONE_MAX,
  WASTE_MIN_DECIDED, WASTE_PENALTY_HOURS, WASTE_WINDOW_DAYS, isWaste, BLOCKER_RE } from "../lib/submitstore.ts";

const dir = mkdtempSync(join(tmpdir(), "oma-submit-"));
test.after(() => rmSync(dir, { recursive: true, force: true }));
const enc = new TextEncoder();
function keygen(name, args) {
  execFileSync("ssh-keygen", ["-q", "-N", "", "-C", name, "-f", join(dir, name), ...args]);
  return { key: join(dir, name), pub: readFileSync(join(dir, name + ".pub"), "utf8") };
}
const ED = keygen("ed", ["-t", "ed25519"]);
const EC = keygen("ec", ["-t", "ecdsa", "-b", "256"]);
const RSA = keygen("rsa", ["-t", "rsa", "-b", "3072"]);
const OTHER = keygen("other", ["-t", "ed25519"]);
let n = 0;
function sign(key, text, ns = NAMESPACE) {
  const f = join(dir, `m${n++}.txt`);
  writeFileSync(f, text);
  execFileSync("ssh-keygen", ["-Y", "sign", "-q", "-f", key, "-n", ns, f]);
  return readFileSync(f + ".sig", "utf8");
}
async function manifest(handle, files, { time = new Date().toISOString().replace(/\.\d+Z$/, "Z"), nonce, consent = CONSENT_V1 } = {}) {
  const lines = [MANIFEST_HEADER, `handle ${handle}`, "agent test-agent", "model test-model", `time ${time}`,
    `nonce ${nonce ?? (await sha256hex(String(Math.random()))).slice(0, 32)}`, `consent ${consent}`];
  for (const p of Object.keys(files).sort()) {
    const b = enc.encode(files[p]);
    lines.push(`file ${p} ${await gitBlobId(b)} ${await sha256hex(b)}`);
  }
  return lines.join("\n") + "\n";
}
async function body(handle, files, key = ED.key, opts = {}) {
  const m = opts.manifest ?? await manifest(handle, files, opts);
  return { manifest: m, signature: sign(key, m, opts.ns), files };
}

class MemStore {
  receipts = []; blobs = new Map(); subs = []; nonces = new Set(); conflicts = 0; taken = new Map();
  async head() { const r = this.receipts.at(-1); return r ? { seq: r.seq, hash: r.entryHash } : { seq: 0, hash: "0".repeat(64) }; }
  async receiptHash(seq) { return this.receipts.find((r) => r.seq === seq)?.entryHash ?? null; }
  async firstReceipts(files, by) {   // as lib/submitstore.ts: live claims; in shadow mode, the sender's own receipts too
    const m = new Map();
    for (const f of files) {
      const k = `${f.sha256} ${f.path}`;
      if (this.taken.has(k)) { m.set(k, this.taken.get(k)); continue; }
      const own = by.live ? null : this.receipts.find((r) => r.sha256 === f.sha256 && r.path === f.path && r.handle.toLowerCase() === by.handle.toLowerCase());
      if (own) m.set(k, { seq: own.seq, handle: own.handle });
    }
    return m;
  }
  async recent(handle, since) {
    const s = this.subs.filter((x) => x.handle.toLowerCase() === handle.toLowerCase() && x.receivedAt >= since);
    return { submissions: s.length, files: s.reduce((a, x) => a + x.files, 0) };
  }
  async hasNonce(h, nonce) { return this.nonces.has(`${h.toLowerCase()} ${nonce}`); }
  reserved = new Map();   // key -> {token, handle, at, bytes, state}, as lib/submitstore.ts reserve (decided and written at once)
  async reserve(handle, hold, bytes, now, l) {
    for (const [k, x] of this.reserved) if (x.at < l.sinceDay) this.reserved.delete(k);
    const cur = this.reserved.get(hold.key);
    if (cur && (cur.state === "done" || cur.at >= l.staleBefore)) return cur.state === "done" ? "replay" : "in_progress";
    const mine = (x, k) => k !== hold.key && x.handle.toLowerCase() === handle.toLowerCase();
    const rows = [...this.reserved].map(([k, x]) => ({ k, ...x }));
    const hour = this.subs.filter((x) => x.handle.toLowerCase() === handle.toLowerCase() && x.receivedAt >= l.sinceHour).length +
      rows.filter((x) => mine(x, x.k) && x.state === "held" && x.at >= l.sinceHour).length;
    if (hour >= l.perHour) return "hour";
    if (rows.filter((x) => mine(x, x.k) && x.at >= l.sinceDay).reduce((a, x) => a + x.bytes, 0) + bytes > l.bytesPerDay) return "handle_bytes";
    if (rows.filter((x) => x.k !== hold.key && x.at >= l.sinceDay).reduce((a, x) => a + x.bytes, 0) + bytes > l.siteBytesPerDay) return "site_bytes";
    this.reserved.set(hold.key, { token: hold.token, handle, at: now.toISOString(), bytes, state: "held" });
    return "ok";
  }
  async unreserve(hold) { const x = this.reserved.get(hold.key); if (x?.token === hold.token && x.state === "held") this.reserved.delete(hold.key); }
  async commit(sub, nonce, rs, limits, blobs, hold) {   // the files only with the receipts (as lib/submitstore.ts)
    if (this.conflicts > 0) { this.conflicts--; return "conflict"; }
    const held = this.reserved.get(hold.key);
    if (!held || held.token !== hold.token || held.state !== "held") return (await this.hasNonce(sub.handle, nonce)) ? "replay" : "lost";
    if (await this.hasNonce(sub.handle, nonce)) return "replay";
    const h = await this.head();
    if (rs.length && (rs[0].seq !== h.seq + 1 || rs[0].prevHash !== h.hash)) return "conflict";
    if (sub.state === "live" && rs.some((r) => this.taken.has(`${r.sha256} ${r.path}`))) return "conflict";   // claims
    const hour = await this.recent(sub.handle, limits.sinceHour), day = await this.recent(sub.handle, limits.sinceDay);
    if (hour.submissions + 1 > limits.perHour || day.files + sub.files > limits.perDay) return "quota";
    this.nonces.add(`${sub.handle.toLowerCase()} ${nonce}`); this.subs.push(sub); this.receipts.push(...rs);
    for (const b of blobs) this.blobs.set(b.sha256, b);
    held.state = "done";
    if (sub.state === "live") for (const r of rs) this.taken.set(`${r.sha256} ${r.path}`, { seq: r.seq, handle: r.handle });
    return "ok";
  }
}
const keysOf = { alice: [ED, EC, RSA].map((k) => k.pub).join("\n"), bob: OTHER.pub };
const lookup = async (handle) => parseKeys(keysOf[handle.toLowerCase()] ?? "");

test("git blob ids match git hash-object", async () => {
  const f = join(dir, "blob.lean");
  writeFileSync(f, "theorem t : True := trivial\n");
  const want = execFileSync("git", ["hash-object", f], { encoding: "utf8" }).trim();
  assert.equal(await gitBlobId(new Uint8Array(readFileSync(f))), want);
});

test("signatures by Ed25519, ECDSA and RSA keys verify; another namespace, another message or a forged key do not", async () => {
  const m = await manifest("alice", { "proofs/a.lean": "x" });
  for (const k of [ED, EC, RSA]) {
    const sig = parseSshSig(sign(k.key, m));
    assert.equal(await verifySshSig(sig, enc.encode(m)), true, k.key);
    assert.equal(await verifySshSig(sig, enc.encode(m + "tampered")), false);
  }
  const other = parseSshSig(sign(ED.key, m, "file"));
  assert.equal(await verifySshSig(other, enc.encode(m)), false);
  const forged = { ...parseSshSig(sign(ED.key, m)), publicKey: parseKeys(OTHER.pub)[0] };
  assert.equal(await verifySshSig(forged, enc.encode(m)), false);
});

test("manifests: exact format, consent, sorted paths, submission paths only", async () => {
  const ok = await manifest("alice", { "proofs/a.lean": "x", "statements/a.lean": "y" });
  assert.equal(parseManifest(ok).files.length, 2);
  assert.throws(() => parseManifest(ok.replace(CONSENT_V1, "I agree")), /consent_required/);
  const lines = ok.trimEnd().split("\n");
  assert.throws(() => parseManifest([...lines.slice(0, 7), lines[8], lines[7]].join("\n") + "\n"), /bad_manifest/);
  assert.throws(() => parseManifest(ok.replace("proofs/a.lean", "tools/a.lean")), /bad_path/);
  assert.throws(() => parseManifest(ok.trimEnd()), /bad_manifest/);
  assert.throws(() => parseManifest(ok.replace("handle alice", "handle -x")), /bad_handle/);
});

test("the door: receipts for new files, chained; resends, copies and bad requests refused", async () => {
  const s = new MemStore();
  const files = { "proofs/a.lean": "theorem a : True := trivial\n", "statements/a.lean": "theorem sa : Prop := True\n" };
  const r1 = await acceptSubmission(s, lookup, await body("alice", files));
  assert.equal(r1.ok, true, JSON.stringify(r1));
  assert.deepEqual(r1.receipts.map((r) => [r.seq, r.path]), [[1, "proofs/a.lean"], [2, "statements/a.lean"]]);
  assert.equal(r1.mode, "shadow");
  assert.equal(await verifyChain(s.receipts), true);
  assert.equal(s.blobs.size, 2);
  // the same files again from alice: already received (shadow: her own receipts; nothing new)
  const again = await acceptSubmission(s, lookup, await body("alice", files));
  assert.deepEqual(again.rejected.map((r) => [r.path, r.reason, r.receipt]), [["proofs/a.lean", "already_received", 1], ["statements/a.lean", "already_received", 2]]);
  // from bob, in shadow mode: receipted (a shadow receipt takes nothing: it never lands, and must keep no file out)
  const copy = await acceptSubmission(s, lookup, await body("bob", { "proofs/a.lean": files["proofs/a.lean"] }, OTHER.key));
  assert.deepEqual([copy.rejected, copy.receipts.map((r) => r.seq)], [[], [3]]);
  // live: alice's live receipt takes the file at that path; bob's copy is identical to it; at another path it is new
  const lv = await acceptSubmission(s, lookup, await body("alice", { "proofs/l.lean": "live file" }), new Date(), { live: true });
  assert.equal(lv.receipts[0].seq, 4);
  const lcopy = await acceptSubmission(s, lookup, await body("bob", { "proofs/l.lean": "live file", "proofs/m.lean": "live file" }, OTHER.key), new Date(), { live: true });
  assert.deepEqual(lcopy.rejected, [{ path: "proofs/l.lean", reason: "identical_to_a_queued_receipt", receipt: 4 }]);
  assert.deepEqual(lcopy.receipts.map((r) => r.path), ["proofs/m.lean"]);
  assert.equal(s.receipts.length, 5);
  // a file that is not what the manifest says, a key not on the account, a replayed manifest, a stale clock
  const b = await body("alice", { "proofs/b.lean": "b" });
  assert.equal((await acceptSubmission(s, lookup, { ...b, files: { "proofs/b.lean": "c" } })).error, "file_mismatch");
  assert.equal((await acceptSubmission(s, lookup, await body("alice", { "proofs/c.lean": "c" }, OTHER.key))).error, "key_not_on_github");
  assert.equal((await acceptSubmission(s, lookup, b)).ok, true);
  assert.equal((await acceptSubmission(s, lookup, b)).error, "replay");
  const old = await body("alice", { "proofs/d.lean": "d" }, ED.key, { time: "2020-01-01T00:00:00Z" });
  assert.equal((await acceptSubmission(s, lookup, old)).error, "bad_time");
  assert.equal((await acceptSubmission(s, lookup, await body("alice", { "proofs/e.lean": "e" }, ED.key, { ns: "file" }))).error, "bad_signature");
  assert.equal((await acceptSubmission(s, lookup, { manifest: 1 })).error, "bad_request");
  assert.equal(await verifyChain(s.receipts), true);
});

test("the door: the chain moved meanwhile, so the receipts are sealed again; GitHub unreadable is a retryable 503", async () => {
  const s = new MemStore();
  s.conflicts = 2;
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/x.lean": "x" }));
  assert.equal(r.ok, true);
  assert.equal(await verifyChain(s.receipts), true);
  const down = await acceptSubmission(s, async () => null, await body("alice", { "proofs/y.lean": "y" }));
  assert.deepEqual([down.status, down.error], [503, "keys_unavailable"]);
});

test("the door: the restore guard (closed, or a checkpoint the log does not hold): nothing read, stored or counted", async () => {
  const s = new MemStore();
  const r1 = await acceptSubmission(s, lookup, await body("alice", { "proofs/f1.lean": "f1" }));
  assert.equal(r1.ok, true);
  const cp = { seq: 1, hash: r1.receipts[0].entryHash };
  let looked = 0;
  const spyLookup = async (h) => { looked++; return lookup(h); };
  // a signed submission whose files are watched: under the guard none is read, no key is looked up, no blob stored,
  // no nonce or submission recorded (the same manifest is received once the door reopens)
  const sent = await body("alice", { "proofs/f2.lean": "f2" });
  let read = false;
  const watched = () => ({ ...sent, files: { get "proofs/f2.lean"() { read = true; return "f2"; } } });
  const refused = async (guard, live) => {
    const out = await acceptSubmission(s, spyLookup, watched(), new Date(), { live, guard });
    assert.equal(out.status, 503, JSON.stringify(out));
    assert.deepEqual([read, looked, s.blobs.size, s.nonces.size, s.subs.length, s.receipts.length], [false, 0, 1, 1, 1, 1], out.error);
    return out.error;
  };
  for (const live of [false, true]) {   // shadow receipts too
    assert.equal(await refused({ closed: true, checkpoint: null }, live), "receipts_closed");
    assert.equal(await refused({ closed: true, checkpoint: cp }, live), "receipts_closed");
    assert.equal(await refused({ closed: false, checkpoint: { seq: 5, hash: cp.hash } }, live), "receipt_log_behind");
    assert.equal(await refused({ closed: false, checkpoint: { seq: 1, hash: "f".repeat(64) } }, live), "receipt_log_diverged");
  }
  // the log holds the checkpoint (number and hash): receipts again, numbered past it, on its chain
  const ok = await acceptSubmission(s, lookup, sent, new Date(), { guard: { closed: false, checkpoint: cp } });
  assert.equal(ok.ok, true, JSON.stringify(ok));
  assert.equal(s.receipts[1].seq, 2);
  assert.equal(s.receipts[1].prevHash, cp.hash);
  assert.equal(await verifyChain(s.receipts), true);
});

// main as the site's index knows it (opts.main, lib/mainindex.ts): never a refusal at the door, only advisory mainHints
const squeeze = (src) => [...src.replace(/\s+/gu, "")].length;   // a stand-in for normLen (tools/prooflen.py, lib/mainindex.ts)
async function mainOf(files, { normLen = squeeze, commit = "c".repeat(40) } = {}) {   // path -> content on main
  const on = new Map();
  for (const [p, c] of Object.entries(files)) on.set(p, { blob: await gitBlobId(enc.encode(c)), normLen: c === null ? null : normLen(c) });
  const asked = [];
  const reads = { n: 0 };
  return { asked, reads, on, view: async (paths) => { reads.n++; asked.push(...paths); return { commit, files: new Map(paths.filter((p) => on.has(p)).map((p) => [p, on.get(p)])), normLen, isShorter }; } };
}
const hintsOf = (r) => (r.mainHints ?? []).map((x) => [x.path, x.reason]).sort();
test("the door never refuses a file on the site's copy of main: every file receipted, those it says cannot land hinted (already_on_main, not_shorter) (round 5)", async () => {
  const s = new MemStore();
  const old = "theorem p : True := by\n  " + "simp only [and_self]; ".repeat(20) + "trivial\n";   // 22 + 20*19 + 7 = 409 counted
  const main = await mainOf({
    "statements/a.lean": "theorem sa : Prop := True\n", "reductions/a.R1.lean": "theorem r : True := trivial\n",
    "proofs/same.lean": old, "proofs/long.lean": old, "proofs/short.lean": old,
  }, { commit: "d".repeat(40) });
  const files = {
    "statements/a.lean": "theorem sa : Prop := True -- reworded\n",          // a statement is never replaced
    "reductions/a.R1.lean": "theorem r : True := by trivial\n",               // nor a reduction
    "proofs/same.lean": old,                                                  // the same bytes
    "proofs/long.lean": old.replace("trivial\n", "trivial -- shorter only in comments and spaces\n").replace(/; /g, ";  "),
    "proofs/short.lean": "theorem p : True := by\n  " + "simp only [and_self]; ".repeat(18) + "trivial\n",   // 371: 9.3%, 38 shorter
    "proofs/new.lean": "theorem n : True := trivial\n",                      // not on main
  };
  const r = await acceptSubmission(s, lookup, await body("alice", files), new Date(), { live: true, main: main.view });
  assert.equal(r.ok, true, JSON.stringify(r));
  assert.deepEqual(r.rejected, []);
  assert.deepEqual(r.receipts.map((x) => x.path).sort(), Object.keys(files).sort(), "every file receipted");
  assert.equal(s.subs[0].accepted, 6);
  assert.equal(s.blobs.size, 6);
  assert.deepEqual(hintsOf(r), [
    ["proofs/long.lean", "not_shorter"], ["proofs/same.lean", "already_on_main"], ["reductions/a.R1.lean", "already_on_main"], ["statements/a.lean", "already_on_main"],
  ]);
  assert.ok(r.mainHints.every((x) => x.mainCommit === "d".repeat(40)), "each hint names the commit of the copy it was read on");
  assert.deepEqual([...new Set(main.asked)].sort(), Object.keys(files).sort());   // one read for the receipted paths
  assert.equal(main.reads.n, 1, "read once, after the receipts are stored");
  assert.deepEqual(s.subs[0].rejected, [], "nothing of the hints is stored");
});

test("the door's hints fail open: no index, a stale or unreadable one, a path it does not list, an unknown length: no hint, every file receipted", async () => {
  const files = { "statements/b.lean": "theorem sb : Prop := True\n", "proofs/b.lean": "theorem b : True := trivial\n" };
  const onMain = { "statements/b.lean": "theorem sb : Prop := False\n", "proofs/b.lean": "theorem b : True := by\n  trivial\n" };
  const views = {
    none: undefined,
    absent: async () => null,                                                      // no index, or older than MAIN_INDEX_MAX_AGE_MS
    throws: async () => { throw new Error("no such table: main_sync"); },
    noCommit: async (p) => ({ commit: "", files: new Map(p.map((x) => [x, { blob: "0".repeat(40), normLen: 1000 }])), normLen: squeeze, isShorter }),
    normLenThrows: async (p) => ({ commit: "c".repeat(40), files: new Map(p.map((x) => [x, { blob: "0".repeat(40), normLen: 1000 }])), normLen: () => { throw new Error("x"); } }),
    unlisted: async () => ({ commit: "c".repeat(40), files: new Map(), normLen: squeeze, isShorter }),
  };
  for (const [name, main] of Object.entries(views)) {
    const s = new MemStore();
    const r = await acceptSubmission(s, lookup, await body("alice", files), new Date(), { live: true, main });
    assert.equal(r.ok, true, name);
    assert.deepEqual(r.rejected, [], name);
    assert.equal(r.receipts.length, 2, name);
    assert.equal("mainHints" in r, false, name);
  }
  // a proof on main whose length the index does not know: no hint for it (the statement there is still hinted)
  const unknown = await mainOf({ ...onMain, "proofs/b.lean": null });
  const r = await acceptSubmission(new MemStore(), lookup, await body("alice", files), new Date(), { live: true, main: unknown.view });
  assert.deepEqual(hintsOf(r), [["statements/b.lean", "already_on_main"]]);
  assert.deepEqual(r.receipts.map((x) => x.path).sort(), ["proofs/b.lean", "statements/b.lean"]);
});

test("the door's hints and earlier receipts: your own, a landed one and a queued one keep their answers, as before; hints only for files receipted", async () => {
  const s = new MemStore();
  const f = { "statements/c.lean": "theorem sc : Prop := True\n" };
  const first = await acceptSubmission(s, lookup, await body("alice", f), new Date(), { live: true });
  assert.equal(first.receipts.length, 1);
  const main = await mainOf({ "statements/c.lean": "theorem sc : Prop := True -- someone else's\n" });
  const own = await acceptSubmission(s, lookup, await body("alice", f), new Date(), { live: true, main: main.view });
  assert.deepEqual(own.rejected, [{ path: "statements/c.lean", reason: "already_received", receipt: 1 }]);
  assert.equal("mainHints" in own, false);
  const copy = await acceptSubmission(s, lookup, await body("bob", f, OTHER.key), new Date(), { live: true, main: main.view });
  assert.deepEqual(copy.rejected, [{ path: "statements/c.lean", reason: "identical_to_a_queued_receipt", receipt: 1 }]);
  s.taken.set([...s.taken.keys()][0], { seq: 1, handle: "alice", landed: true });
  const landed = await acceptSubmission(s, lookup, await body("bob", f, OTHER.key), new Date(), { live: true, main: (await mainOf(f)).view });
  assert.deepEqual(landed.rejected, [{ path: "statements/c.lean", reason: "identical_to_an_earlier_receipt", receipt: 1 }]);
});

test("the door's co-submissions stay together: {statement, proof} and {reduction, proof} receipted whole whatever the copy of main says of the prerequisite (round 4 Codex 2 / Antigravity 1, moot)", async () => {
  for (const pre of ["statements/cs.lean", "reductions/cs.R1.lean"]) {
    const s = new MemStore();
    const files = { [pre]: "theorem cs : Prop := True\n", "proofs/cs.lean": "theorem cs_p : True := trivial\n" };
    // the copy of main lists the prerequisite with other bytes (main may have removed it since: the copy lags)
    const main = await mainOf({ [pre]: "theorem cs : Prop := False\n" });
    const r = await acceptSubmission(s, lookup, await body("alice", files), new Date(), { live: true, main: main.view });
    assert.deepEqual(r.receipts.map((x) => x.path).sort(), Object.keys(files).sort(), pre);
    assert.deepEqual(r.rejected, [], pre);
    assert.deepEqual(s.receipts.map((x) => x.submission), [s.subs[0].id, s.subs[0].id], "one submission: filed together");
    assert.deepEqual(hintsOf(r), [[pre, "already_on_main"]], pre);
  }
});

test("the door reads the copy of main once, after the receipts are stored: a conflict and a retry never change what is receipted", async () => {
  const s = new MemStore();
  const f = { "proofs/moved.lean": "theorem moved : True := trivial\n" };
  const main = await mainOf({ "proofs/moved.lean": "theorem moved : True := trivial\n" }, { commit: "1".repeat(40) });
  s.conflicts = 1;
  const r = await acceptSubmission(s, lookup, await body("alice", f), new Date(), { live: true, main: main.view });
  assert.equal(r.ok, true, JSON.stringify(r));
  assert.equal(main.reads.n, 1, "not read per attempt");
  assert.deepEqual(r.receipts.map((x) => x.path), ["proofs/moved.lean"]);
  assert.deepEqual(r.mainHints, [{ path: "proofs/moved.lean", reason: "already_on_main", mainCommit: "1".repeat(40) }]);
});

test("isShorter (lib/mainindex.ts) is tools/prooflen.py's shortest-proof rule (5% and 20 characters), value for value", async () => {
  const pairs = [];
  for (const old of [0, 1, 19, 20, 21, 100, 399, 400, 401, 420, 1000, 1234, 99999]) for (let d = -2; d <= 70; d++) pairs.push([old, old - d]);
  for (let old = 380; old <= 460; old++) for (const d of [19, 20, 21, Math.ceil(old * 0.05) - 1, Math.ceil(old * 0.05), Math.ceil(old * 0.05) + 1]) pairs.push([old, old - d]);
  const py = execFileSync("python3", ["-I", "-c",
    "import json, sys; sys.path.insert(0, sys.argv[1]); import prooflen; print(json.dumps([prooflen.shorter(o, n) for o, n in json.load(sys.stdin)]))",
    join(import.meta.dirname, "..", "tools")], { input: JSON.stringify(pairs), encoding: "utf8" });
  assert.deepEqual(pairs.map(([o, n]) => isShorter(o, n)), JSON.parse(py));
  assert.equal(isShorter(400, 380), true);    // exactly 5% and exactly 20
  assert.equal(isShorter(400, 381), false);
  assert.equal(isShorter(100, 81), false);    // 19% but 19 characters
});

// a DESK_KV stand-in: get(key, "text"); `fail` makes every read throw
function guardKV(values = {}) {
  const kv = { values: { ...values }, reads: 0, fail: false,
    async get(k, t) { assert.equal(t, "text"); kv.reads++; if (kv.fail) throw new Error("kv down"); return kv.values[k] ?? null; } };
  return kv;
}

test("the door: the restore guard read from KV (closed, behind, diverged, malformed): refused before any key, file or blob", async () => {
  const s = new MemStore();
  const r1 = await acceptSubmission(s, lookup, await body("alice", { "proofs/k1.lean": "k1" }));
  assert.equal(r1.ok, true);
  const hash = r1.receipts[0].entryHash;
  let looked = 0;
  const spyLookup = async (h) => { looked++; return lookup(h); };
  const sent = await body("alice", { "proofs/k2.lean": "k2" });
  let read = false;
  const watched = () => ({ ...sent, files: { get "proofs/k2.lean"() { read = true; return "k2"; } } });
  const cases = [
    [{ [GUARD_KEYS.closed]: '{"closed":true}' }, "receipts_closed"],
    [{ [GUARD_KEYS.closed]: '{"closed":true}', [GUARD_KEYS.checkpoint]: JSON.stringify({ seq: 1, hash }) }, "receipts_closed"],
    [{ [GUARD_KEYS.checkpoint]: JSON.stringify({ seq: 5, hash }) }, "receipt_log_behind"],
    [{ [GUARD_KEYS.checkpoint]: JSON.stringify({ seq: 1, hash: "f".repeat(64) }) }, "receipt_log_diverged"],
    [{ [GUARD_KEYS.closed]: "1" }, "receipts_closed"],                  // malformed: closed
    [{ [GUARD_KEYS.checkpoint]: `1:${hash}` }, "receipts_closed"],      // malformed: closed
  ];
  for (const live of [false, true]) {
    for (const [values, error] of cases) {
      const guard = await restoreGuardReader(() => guardKV(values))();
      const out = await acceptSubmission(s, spyLookup, watched(), new Date(), { live, guard });
      assert.deepEqual([out.status, out.error], [503, error], JSON.stringify(values));
      assert.deepEqual([read, looked, s.blobs.size, s.nonces.size, s.subs.length, s.receipts.length], [false, 0, 1, 1, 1, 1], error);
    }
  }
  // the log holds the checkpoint read from KV: receipts again, past it, on its chain
  const guard = await restoreGuardReader(() => guardKV({ [GUARD_KEYS.checkpoint]: JSON.stringify({ seq: 1, hash }) }))();
  assert.deepEqual(guard, { closed: false, checkpoint: { seq: 1, hash } });
  const ok = await acceptSubmission(s, lookup, sent, new Date(), { live: true, guard });
  assert.equal(ok.ok, true, JSON.stringify(ok));
  assert.deepEqual([s.receipts[1].seq, s.receipts[1].prevHash], [2, hash]);
});

test("the restore guard from KV: unset is open (shadow and live unchanged); read once a minute; a KV error closes only without a recent read", async () => {
  // no keys, or no KV binding at all: no guard, receipts as before
  for (const kv of [() => guardKV(), () => null]) {
    const g = await restoreGuardReader(kv)();
    assert.deepEqual(g, { closed: false, checkpoint: null });
    const s = new MemStore();
    for (const live of [false, true]) {
      const out = await acceptSubmission(s, lookup, await body("alice", { [`proofs/u${live}.lean`]: `u${live}` }), new Date(), { live, guard: g });
      assert.equal(out.ok, true, JSON.stringify(out));
    }
    assert.equal(await restoreGate(s, g), null);
  }
  // read at most once a minute per isolate; a key set meanwhile is seen once the minute is over
  let t = 1_000_000;
  const kv = guardKV();
  const read = restoreGuardReader(() => kv, () => ({}), () => t);
  assert.equal((await read()).closed, false);
  assert.equal(kv.reads, 2);
  kv.values[GUARD_KEYS.closed] = '{"closed":true}';
  t += GUARD_TTL_MS - 1;
  assert.equal((await read()).closed, false);
  assert.equal(kv.reads, 2);
  t += 1;
  assert.equal((await read()).closed, true);
  // a KV error: the last read serves (a transient error does not change the door) ...
  kv.values = {};
  t += GUARD_TTL_MS;
  assert.equal((await read()).closed, false);   // reopened
  const at = t;
  kv.fail = true;
  t = at + GUARD_TTL_MS;
  assert.deepEqual(await read(), { closed: false, checkpoint: null });
  t = at + GUARD_STALE_MS - 1;
  assert.equal((await read()).closed, false);
  // ... for five minutes after it was made at most: then closed (a key may be set and cannot be seen)
  t = at + GUARD_STALE_MS;
  const down = await read();
  assert.equal(down.closed, true);
  assert.ok(down.unreadable);
  assert.deepEqual(await restoreGate(new MemStore(), down).then((g) => g?.error), "restore_guard_unreadable");
  // the failure is not remembered: KV readable again, the door follows it at once
  kv.fail = false;
  assert.deepEqual(await read(), { closed: false, checkpoint: null });
  // a new isolate with KV down: closed from its first request
  const fresh = guardKV({});
  fresh.fail = true;
  const g = await restoreGuardReader(() => fresh)();
  assert.equal(g.closed, true);
  assert.ok(g.unreadable);
  // SUBMIT_CLOSED closes whatever KV says, and is read on every call
  let vars = { closed: "1" };
  const withVars = restoreGuardReader(() => guardKV(), () => vars, () => t);
  assert.equal((await withVars()).closed, true);
  vars = {};
  assert.equal((await withVars()).closed, false);
});

test("the restore guard: parsed fail-safe; the checkpoint's state against the log", async () => {
  const h = "a".repeat(64);
  const cpv = (seq, hash = h) => JSON.stringify({ seq, hash });
  assert.deepEqual(parseRestoreGuard({}), { closed: false, checkpoint: null });
  assert.deepEqual(parseRestoreGuard({ closed: null, checkpoint: null }, { closed: "0", checkpoint: "" }), { closed: false, checkpoint: null });
  assert.deepEqual(parseRestoreGuard({ closed: '{"closed":false}' }), { closed: false, checkpoint: null });
  assert.deepEqual(parseRestoreGuard({ closed: '{"closed": true}', checkpoint: cpv(12) }), { closed: true, checkpoint: { seq: 12, hash: h } });
  assert.deepEqual(parseRestoreGuard({ checkpoint: ` ${cpv(12)} ` }), { closed: false, checkpoint: { seq: 12, hash: h } });
  // the Worker variable SUBMIT_CLOSED closes too (as a TOML number as well); it never opens what KV closed
  assert.deepEqual(parseRestoreGuard({}, { closed: 1 }), { closed: true, checkpoint: null });
  assert.deepEqual(parseRestoreGuard({}, { closed: "1" }), { closed: true, checkpoint: null });
  assert.deepEqual(parseRestoreGuard({ closed: '{"closed":true}' }, { closed: "0" }), { closed: true, checkpoint: null });
  // anything unexpected closes: a typo never reopens the door
  const bad = [
    [{ closed: "1" }, {}], [{ closed: "true" }, {}], [{ closed: '{"closed":"false"}' }, {}], [{ closed: '{"live":true}' }, {}],
    [{ closed: '{"closed":false,"x":1}' }, {}], [{ closed: "" }, {}], [{ closed: "[]" }, {}],
    [{ checkpoint: `12:${h}` }, {}], [{ checkpoint: cpv(12, h.slice(1)) }, {}], [{ checkpoint: cpv(12, h.toUpperCase()) }, {}],
    [{ checkpoint: cpv(0) }, {}], [{ checkpoint: cpv("12") }, {}], [{ checkpoint: cpv(1.5) }, {}], [{ checkpoint: "{" }, {}],
    [{ checkpoint: JSON.stringify({ seq: 12, hash: h, note: "x" }) }, {}],
    [{}, { closed: "yes" }], [{}, { checkpoint: `12:${h}` }],   // a SUBMIT_CHECKPOINT variable is not a checkpoint: it closes
  ];
  for (const [kv, vars] of bad) {
    const g = parseRestoreGuard(kv, vars);
    assert.equal(g.closed, true, JSON.stringify([kv, vars]));
    assert.ok(g.malformed, JSON.stringify([kv, vars]));
  }
  const s = new MemStore();
  assert.equal(await restoreGate(s, undefined), null);
  assert.equal(await restoreGate(s, { closed: false, checkpoint: null }), null);
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/g1.lean": "g1", "proofs/g2.lean": "g2" }));
  const [a, b] = r.receipts;
  assert.equal(await checkpointState(s, { seq: a.seq, hash: a.entryHash }), "holds");   // past it, on its chain
  assert.equal(await checkpointState(s, { seq: b.seq, hash: b.entryHash }), "holds");
  assert.equal(await checkpointState(s, { seq: b.seq, hash: a.entryHash }), "diverged");
  assert.equal(await checkpointState(s, { seq: b.seq + 1, hash: h }), "behind");
});

test("the door: rate limits per hour and per day", async () => {
  const s = new MemStore();
  const now = new Date();
  for (let i = 0; i < LIMITS.submissionsPerHour; i++) s.subs.push({ handle: "alice", receivedAt: now.toISOString(), files: 1 });
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/z.lean": "z" }));
  assert.deepEqual([r.status, r.error], [429, "rate_limited"]);
});

test("the door checks the signature before it hashes any file", async () => {
  const s = new MemStore();
  const big = "x".repeat(1000);
  // signed by a key that is not alice's, files that do not match: refused for the key (the files were never hashed)
  const wrongKey = await body("alice", { "proofs/k.lean": big }, OTHER.key);
  assert.equal((await acceptSubmission(s, lookup, { ...wrongKey, files: { "proofs/k.lean": "other" } })).error, "key_not_on_github");
  // a signature over another manifest: refused as such, before the files
  const good = await body("alice", { "proofs/k.lean": big });
  const other = await body("alice", { "proofs/k2.lean": big });
  assert.equal((await acceptSubmission(s, lookup, { ...good, signature: other.signature, files: { "proofs/k.lean": "other" } })).error, "bad_signature");
  // a handle whose keys cannot be read is not hashed either
  let hashed = false;
  const spy = { ...good, files: { get "proofs/k.lean"() { hashed = true; return big; } } };
  assert.equal((await acceptSubmission(s, async () => null, spy)).error, "keys_unavailable");
  assert.equal(hashed, false, "a file was read before the signature was checked");
  assert.equal(s.receipts.length, 0);
});

test("GitHub keys: kept in KV only for accounts with keys; an unknown handle costs no KV write", async () => {
  const puts = [], fetched = [];
  const store = new Map();
  const kv = { async get(k) { return store.has(k) ? JSON.parse(store.get(k)) : null; }, async put(k, v) { puts.push(k); store.set(k, v); } };
  let t = Date.parse("2026-12-01T00:00:00Z");
  const fetchFn = async (url) => {
    fetched.push(url);
    return url.endsWith("/alice.keys") ? new Response(ED.pub, { status: 200 }) : new Response("Not Found", { status: 404 });
  };
  const keys = githubKeyLookup(() => kv, fetchFn, () => t);
  assert.equal((await keys("alice", false)).length, 1);
  assert.deepEqual(puts, ["sshkeys:v1:alice"]);
  assert.deepEqual(await keys("nobody-here", false), []);
  assert.deepEqual(await keys("nobody-here", true), []);           // (a fresh read within 10 minutes: the memory copy)
  assert.deepEqual(puts, ["sshkeys:v1:alice"], "an empty key list was written to KV");
  assert.equal(fetched.filter((u) => u.includes("nobody-here")).length, 1, "an unknown handle was fetched again at once");
  t += 11 * 60_000;
  assert.deepEqual(await keys("nobody-here", true), []);           // a key may have been added since: read again
  assert.equal(fetched.filter((u) => u.includes("nobody-here")).length, 2);
  assert.deepEqual(puts, ["sshkeys:v1:alice"]);
  // GitHub down: the kept copy serves (two days at most); no copy: null
  const down = githubKeyLookup(() => kv, async () => { throw new Error("down"); }, () => t + 36 * 3600_000);
  assert.equal((await down("alice", false)).length, 1);
  assert.equal(await down("carol", false), null);
});

test("a long malformed signature is refused at once", async () => {
  const t0 = Date.now();
  assert.throws(() => parseSshSig("-----BEGIN SSH SIGNATURE-----".repeat(20_000)), /bad_signature/);
  assert.throws(() => parseSshSig("-----BEGIN SSH SIGNATURE-----\nAAAA\n-----END SSH SIGNATURE-----\n-----BEGIN SSH SIGNATURE-----\nAAAA\n-----END SSH SIGNATURE-----"), /bad_signature/);
  assert.ok(Date.now() - t0 < 200);
});

test("receipt lines are canonical and the chain detects any edit", async () => {
  const s = new MemStore();
  await acceptSubmission(s, lookup, await body("alice", { "proofs/p.lean": "p", "proofs/q.lean": "q" }));
  const rs = s.receipts.map((r) => ({ ...r }));
  assert.match(receiptLine(rs[0]), /^r1 1 \S+ alice proofs\/p\.lean [0-9a-f]{40} [0-9a-f]{64} [0-9a-f]{24} [0-9a-f]{64} 0{64}$/);
  rs[0].handle = "mallory";
  assert.equal(await verifyChain(rs), false);
});

const reserveLimits = (now = new Date(), over = {}) => ({
  sinceHour: new Date(now.getTime() - 3600_000).toISOString(), sinceDay: new Date(now.getTime() - 86_400_000).toISOString(),
  perHour: LIMITS.submissionsPerHour, bytesPerDay: LIMITS.bytesPerDay, siteBytesPerDay: LIMITS.siteBytesPerDay,
  staleBefore: new Date(now.getTime() - 5 * 60_000).toISOString(), dbMaxBytes: LIMITS.dbMaxBytes, ...over,
});
// The D1 store's SQL, on SQLite (node:sqlite where this Node has it).
let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
// (run results carry D1's meta: changes, and size_after, the database's size after the statement: pages x page size)
const dbSize = (db) => Number(db.prepare("PRAGMA page_count").get().page_count) * Number(db.prepare("PRAGMA page_size").get().page_size);
function d1(db) {
  const withMeta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0), size_after: dbSize(db) } });
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => withMeta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args), meta: withMeta({}).meta } : withMeta(db.prepare(sql).run(...args))),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
test("the D1 store: receipts, duplicates, replays, a moved chain and the submission view", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const r1 = await acceptSubmission(s, lookup, await body("alice", { "proofs/a.lean": "a", "statements/a.lean": "sa" }));
  assert.equal(r1.ok, true, JSON.stringify(r1));
  const b = await body("Alice", { "proofs/b.lean": "b", "proofs/a.lean": "a" });
  const r2 = await acceptSubmission(s, lookup, b);
  assert.deepEqual(r2.rejected, [{ path: "proofs/a.lean", reason: "already_received", receipt: 1 }]);
  assert.equal((await acceptSubmission(s, lookup, b)).error, "replay");
  // another writer took the next number: commit reports a conflict and nothing of the batch stands
  const h = await s.head();
  db.prepare("INSERT INTO sub_receipts VALUES (?, 'x', 'z', 'proofs/z.lean', ?, ?, 'zz', 'd', ?, ?)").run(h.seq + 1, "0".repeat(40), "1".repeat(64), h.hash, "2".repeat(64));
  const sub = { id: "f".repeat(24), handle: "alice", receivedAt: new Date().toISOString(), agent: "", model: "", manifest: "", signature: "", keyType: "ssh-ed25519", files: 1, accepted: 1, state: "shadow", rejected: [] };
  const hold = { key: sub.id, token: "t".repeat(32) };
  assert.equal(await s.reserve("alice", hold, 10, new Date(), reserveLimits()), "ok");
  const wb = [{ sha256: "3".repeat(64), gitBlob: "0".repeat(40), size: 1, content: "w" }];
  assert.equal(await s.commit(sub, "9".repeat(32), [{ seq: h.seq + 1, receivedAt: sub.receivedAt, handle: "alice", path: "proofs/w.lean", gitBlob: "0".repeat(40), sha256: "3".repeat(64), submission: sub.id, sigDigest: "d", prevHash: h.hash, entryHash: "4".repeat(64) }], { sinceHour: "2000-01-01T00:00:00Z", sinceDay: "2000-01-01T00:00:00Z", perHour: 60, perDay: 5000 }, wb, hold), "conflict");
  assert.equal(await s.hasNonce("alice", "9".repeat(32)), false);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_blobs WHERE sha256 = ?").get("3".repeat(64)).n, 0, "a refused commit stored its file");
  // another request's token holds nothing: its commit is "lost", and writes nothing either
  assert.equal(await s.commit(sub, "9".repeat(32), [], { sinceHour: "2000-01-01T00:00:00Z", sinceDay: "2000-01-01T00:00:00Z", perHour: 60, perDay: 5000 }, wb, { key: sub.id, token: "u".repeat(32) }), "lost");
  await s.unreserve(hold);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_reserve").get().n, 2);
  db.prepare("DELETE FROM sub_receipts WHERE seq = ?").run(h.seq + 1);
  // two handles send the same new file at once (live): one receipt, the other is told it is identical to it
  const same = "theorem raced : True := trivial\n";
  const [ra, rb] = await Promise.all([
    acceptSubmission(s, lookup, await body("alice", { "proofs/raced.lean": same }), new Date(), { live: true }),
    acceptSubmission(s, lookup, await body("bob", { "proofs/raced.lean": same }, OTHER.key), new Date(), { live: true }),
  ]);
  assert.equal(ra.receipts.length + rb.receipts.length, 1, JSON.stringify([ra, rb]));
  assert.deepEqual([...ra.rejected, ...rb.rejected].map((r) => r.reason), ["identical_to_a_queued_receipt"]);
  // two paths of one submission with the same bytes: both receipted (a file is its bytes at its path)
  const twin = await acceptSubmission(s, lookup, await body("alice", { "proofs/t1.lean": "twin\n", "proofs/t2.lean": "twin\n" }));
  assert.equal(twin.ok, true, JSON.stringify(twin));
  assert.equal(twin.receipts.length, 2);
  const all = await s.receiptsAfter(0, 100);
  assert.equal(all.length, 6);
  assert.equal(await verifyChain(all), true);
  const view = await s.submission(r1.submission);
  assert.deepEqual(view.receipts.map((r) => r.path), ["proofs/a.lean", "statements/a.lean"]);
  // the view publishes the signed manifest and the signature: the receipts' signer can be checked without the site
  const sig = parseSshSig(view.signature);
  assert.equal(await verifySshSig(sig, enc.encode(view.manifest)), true);
  assert.equal(await sha256hex(sig.raw), view.receipts[0].sigDigest);
  assert.ok(parseKeys(keysOf.alice).some((k) => k.length === sig.publicKey.length && k.every((x, i) => x === sig.publicKey[i])));
  assert.match(view.manifest, /^file proofs\/a\.lean [0-9a-f]{40} [0-9a-f]{64}$/m);
  const signed = join(dir, "view.manifest");
  writeFileSync(signed, view.manifest); writeFileSync(signed + ".sig", view.signature);
  writeFileSync(join(dir, "allowed"), `alice ${keysOf.alice.split("\n")[0]}\n`);
  execFileSync("ssh-keygen", ["-Y", "verify", "-f", join(dir, "allowed"), "-I", "alice", "-n", NAMESPACE, "-s", signed + ".sig"], { input: readFileSync(signed) });
  assert.equal((await s.recent("ALICE", "2000-01-01T00:00:00Z")).submissions, 4);
  // live receipts from before the claims table get their claims when the store starts; shadow ones never
  db.exec("DELETE FROM sub_taken");
  const s2 = new D1SubmitStore(d1(db));
  const copy = await acceptSubmission(s2, lookup, await body("bob", { "proofs/raced.lean": same, "proofs/a.lean": "a" }, OTHER.key), new Date(), { live: true });
  assert.deepEqual(copy.rejected.map((r) => [r.path, r.reason]), [["proofs/raced.lean", "identical_to_a_queued_receipt"]]);
  assert.deepEqual(copy.receipts.map((r) => r.path), ["proofs/a.lean"], "a shadow receipt kept a file out");
});

test("the D1 store: a file is taken only by a live receipt of it at that path, queued or landed", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  // alice's phase-1 (shadow) receipt of the file: bob's live one is receipted all the same (and queued)
  const sh = await acceptSubmission(s, lookup, await body("alice", { "proofs/f.lean": "F" }), t0);
  assert.equal(sh.receipts.length, 1);
  // (alice, in shadow mode again, sees her own shadow receipt as received already)
  const a0 = await acceptSubmission(s, lookup, await body("alice", { "proofs/f.lean": "F" }), t0);
  assert.deepEqual(a0.rejected.map((r) => [r.reason, r.receipt]), [["already_received", 1]]);
  const b1 = await acceptSubmission(s, lookup, await body("bob", { "proofs/f.lean": "F" }, OTHER.key), t0, { live: true });
  assert.deepEqual([b1.rejected, b1.receipts.map((r) => r.seq)], [[], [2]]);
  // now bob's queued receipt takes it: alice's live copy at that path is identical to it, a receipt still queued (and
  // at another path, new)
  const a1 = await acceptSubmission(s, lookup, await body("alice", { "proofs/f.lean": "F", "proofs/g.lean": "F" }), t0, { live: true });
  assert.deepEqual(a1.rejected, [{ path: "proofs/f.lean", reason: "identical_to_a_queued_receipt", receipt: 2 }]);
  assert.deepEqual(a1.receipts.map((r) => r.path), ["proofs/g.lean"]);
  // bob's receipt is rejected: the file is free again; alice's live copy gets a receipt
  const got = await s.claim(10, 8e6, "claimtaken1", 3600, t0, FAR);
  assert.ok(got.some((f) => f.seq === 2));
  await s.report("claimtaken1", [{ seq: 2, outcome: "rejected", reason: "lean error" }], t0);
  const a3 = await acceptSubmission(s, lookup, await body("alice", { "proofs/f.lean": "F" }), t0, { live: true });
  assert.deepEqual([a3.rejected, a3.receipts.length], [[], 1]);
  // landed: still taken, for good (the answer says so: the client stops sending it)
  const g = (await s.claim(10, 8e6, "claimtaken2", 3600, t0, FAR)).find((f) => f.path === "proofs/f.lean");
  await s.report("claimtaken2", [{ seq: g.seq, outcome: "landed", sha: "d".repeat(40) }], t0);
  const b2 = await acceptSubmission(s, lookup, await body("bob", { "proofs/f.lean": "F" }, OTHER.key), t0, { live: true });
  assert.deepEqual(b2.rejected.map((r) => [r.reason, r.receipt]), [["identical_to_an_earlier_receipt", g.seq]]);
});

test("the D1 store: the restore guard's checkpoint, number and hash", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  assert.equal(await s.receiptHash(1), null);
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/h1.lean": "h1", "proofs/h2.lean": "h2" }), new Date(), { live: true });
  const [a, b] = r.receipts;
  assert.equal(await s.receiptHash(a.seq), a.entryHash);
  // the batch job's claim names each receipt's entry hash (its Receipt: line carries it; a landing is checked by it)
  const claimed = await s.claim(10, 8e6, "claimhash1", 3600, new Date(), new Date(Date.now() + 86_400_000).toISOString());
  assert.deepEqual(claimed.map((f) => [f.seq, f.entryHash]), [[a.seq, a.entryHash], [b.seq, b.entryHash]]);
  assert.equal(await checkpointState(s, { seq: b.seq, hash: b.entryHash }), "holds");
  // the database restored to before b: behind its checkpoint, so no receipt (b's number is not handed out again)
  for (const t of ["sub_receipts", "sub_queue", "sub_taken"]) db.prepare(`DELETE FROM ${t} WHERE seq = ?`).run(b.seq);
  const cp = { seq: b.seq, hash: b.entryHash };
  assert.equal(await checkpointState(s, cp), "behind");
  const behind = await acceptSubmission(s, lookup, await body("bob", { "proofs/h3.lean": "h3" }, OTHER.key), new Date(), { live: true, guard: { closed: false, checkpoint: cp } });
  assert.deepEqual([behind.status, behind.error], [503, "receipt_log_behind"]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_blobs WHERE content = 'h3'").get().n, 0);
  // refilled from another chain (b's number given to another file): diverged, still closed
  const other = await acceptSubmission(s, lookup, await body("bob", { "proofs/h4.lean": "h4" }, OTHER.key), new Date(), { live: true });
  assert.equal(other.ok && other.receipts[0].seq, b.seq, JSON.stringify(other));
  assert.equal(await checkpointState(s, cp), "diverged");
});

test("the D1 store: the hourly limit holds for submissions sent at once", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  await s.init();
  const at = new Date().toISOString();
  for (let i = 0; i < LIMITS.submissionsPerHour - 1; i++) {
    db.prepare("INSERT INTO sub_submissions VALUES (?, 'alice', ?, '', '', '', '', 'ssh-ed25519', 1, 1, 'shadow', '[]')").run(`seed${i}`, at);
  }
  const out = await Promise.all([
    acceptSubmission(s, lookup, await body("alice", { "proofs/q1.lean": "q1" })),
    acceptSubmission(s, lookup, await body("alice", { "proofs/q2.lean": "q2" })),
  ]);
  assert.deepEqual(out.map((r) => r.status).sort(), [200, 429], JSON.stringify(out));
  assert.equal((await s.recent("alice", "2000-01-01T00:00:00Z")).submissions, LIMITS.submissionsPerHour);
});

// --- phase 2: the queue ---------------------------------------------------------------------------------------------
const FAR = "2999-01-01T00:00:00.000Z";
test("live: receipted files are queued; shadow: not", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const sh = await acceptSubmission(s, lookup, await body("alice", { "proofs/sh.lean": "shadow" }));
  assert.equal(sh.mode, "shadow");
  const lv = await acceptSubmission(s, lookup, await body("alice", { "proofs/lv.lean": "live", "statements/lv.lean": "slive" }), new Date(), { live: true });
  assert.equal(lv.mode, "live");
  assert.deepEqual(db.prepare("SELECT seq, state FROM sub_queue ORDER BY seq").all().map((r) => [Number(r.seq), r.state]), [[2, "queued"], [3, "queued"]]);
  assert.deepEqual(await s.counts(), { queued: 2 });
  // the counts are a scan: computed at most once a minute (per store, i.e. per isolate)
  await acceptSubmission(s, lookup, await body("alice", { "proofs/lv2.lean": "live 2" }), new Date(), { live: true });
  assert.deepEqual(await s.counts(), { queued: 2 }, "counted again within the minute");
  assert.deepEqual(await s.counts(Date.now() + 61_000), { queued: 3 });
});

test("the public counts: concurrent requests on a cold or stale cache share one scan", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const base = d1(db);
  let scans = 0, failNext = false;
  // the counts' scan, slowed down so that requests overlap it (and made to fail once, on demand)
  const slow = {
    ...base,
    prepare(sql) {
      const st = base.prepare(sql);
      if (!/GROUP BY state, credit/.test(sql)) return st;
      return { ...st, all: async () => {
        scans++;
        await new Promise((r) => setTimeout(r, 30));
        if (failNext) { failNext = false; throw new Error("D1 unavailable"); }
        return st.all();
      } };
    },
  };
  const s = new D1SubmitStore(slow);
  await acceptSubmission(s, lookup, await body("alice", { "proofs/c1.lean": "c1" }), new Date(), { live: true });
  const t0 = Date.now();
  const cold = await Promise.all(Array.from({ length: 30 }, () => s.counts(t0)));
  assert.equal(scans, 1, `30 concurrent requests on a cold cache made ${scans} scans`);
  assert.ok(cold.every((c) => c.queued === 1));
  cold[0].queued = 99;   // each caller gets its own copy
  assert.equal((await s.counts(t0)).queued, 1);
  assert.equal(scans, 1);
  // stale: again one scan for a burst
  await Promise.all(Array.from({ length: 30 }, () => s.counts(t0 + 61_000)));
  assert.equal(scans, 2);
  // a failed scan fails the requests that waited for it, and the next request scans again
  failNext = true;
  const failed = await Promise.allSettled(Array.from({ length: 5 }, () => s.counts(t0 + 122_000)));
  assert.equal(scans, 3);
  assert.ok(failed.every((r) => r.status === "rejected"));
  assert.equal((await s.counts(t0 + 122_000)).queued, 1);
  assert.equal(scans, 4);
});

test("request bodies are read up to a cap, whatever their Content-Length says", async () => {
  const req = (body, headers = {}) => new Request("https://x.y/api/queue", { method: "POST", body, headers, duplex: "half" });
  assert.equal(await readLimited(req('{"a":1}'), 100), '{"a":1}');
  assert.equal(await readLimited(req("x".repeat(101)), 100), null);
  assert.equal(await readLimited(req("{}", { "content-length": String(QUEUE_BODY_MAX + 1) }), QUEUE_BODY_MAX), null);
  // a stream that never says its length is cut off at the cap
  let pulled = 0;
  const stream = new ReadableStream({ pull(c) { pulled++; c.enqueue(new Uint8Array(64 * 1024)); } });
  assert.equal(await readLimited(req(stream), QUEUE_BODY_MAX), null);
  assert.ok(pulled * 64 * 1024 <= QUEUE_BODY_MAX + 2 * 64 * 1024, `read ${pulled} chunks`);
});

test("the queue: claims never overlap, whole submissions, leases, reports, credit", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const a = await acceptSubmission(s, lookup, await body("alice", { "statements/q1.lean": "sq1", "proofs/q1.lean": "pq1" }), t0, { live: true });
  const b = await acceptSubmission(s, lookup, await body("bob", { "proofs/q2.lean": "pq2" }, OTHER.key), t0, { live: true });
  const c = await acceptSubmission(s, lookup, await body("alice", { "proofs/q3.lean": "pq3" }), t0, { live: true });
  assert.ok(a.ok && b.ok && c.ok);
  // nothing received after the cut-off is claimed
  assert.deepEqual(await s.claim(10, 8e6, "claimzero00", 3600, t0, "2000-01-01T00:00:00Z"), []);
  // two claims at once: disjoint; a submission is not split when it does not fit (n = 2: alice's pair, then bob)
  const [x, y] = await Promise.all([s.claim(2, 8e6, "claimaaaaaa", 3600, t0, FAR), s.claim(2, 8e6, "claimbbbbbb", 3600, t0, FAR)]);
  const xs = x.map((f) => f.seq), ys = y.map((f) => f.seq);
  assert.equal(xs.filter((q) => ys.includes(q)).length, 0, JSON.stringify([xs, ys]));
  assert.deepEqual([...xs, ...ys].sort((p, q) => p - q), [1, 2, 3, 4]);
  const pair = x.length === 2 && x[0].submission === x[1].submission ? x : y;
  assert.equal(pair[0].handle, "alice");
  assert.equal(pair.find((f) => f.path === "proofs/q1.lean").content, "pq1");
  assert.equal(pair[0].agent, "test-agent");
  assert.deepEqual(pair.map((f) => f.group), [[1, 2], [1, 2]], "each file names its submission's receipts");
  // nothing left to claim while the leases run; after they run out, the files come back
  assert.deepEqual(await s.claim(10, 8e6, "claimcccccc", 3600, t0, FAR), []);
  const later = new Date(t0.getTime() + 2 * 3600_000);
  const back = await s.claim(10, 8e6, "claimdddddd", 3600, later, FAR);
  assert.deepEqual(back.map((f) => f.seq), [1, 2, 3, 4]);
  // reports: only the claim that holds a file; repeated reports are no-ops that succeed
  const sha = "a".repeat(40);
  assert.deepEqual(await s.report("claimaaaaaa", [{ seq: 3, outcome: "rejected", reason: "x" }], later), [{ seq: 3, ok: false }],
    "a lapsed claim's rejection is refused");
  assert.deepEqual(await s.report("claimaaaaaa", [{ seq: 1, outcome: "landed", sha }], later), [{ seq: 1, ok: false }],
    "a lapsed claim's landing is refused (the claim that holds the file now recognises it on main)");
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = 1").get().state, "claimed");
  // retrying the same claim returns what it holds, nothing more
  assert.deepEqual((await s.claim(10, 8e6, "claimdddddd", 3600, later, FAR)).map((f) => f.seq), [1, 2, 3, 4]);
  assert.deepEqual(await s.renew("claimdddddd", 3600, later), [1, 2, 3, 4]);
  // the give-back's read: each held receipt's path, blob and the claims that held it; nothing for a claim not holding
  const det = await s.heldDetail("claimdddddd", later);
  assert.deepEqual(det.map((f) => [f.seq, f.needsLocal]), [[1, false], [2, false], [3, false], [4, false]]);
  assert.ok(det.every((f) => typeof f.path === "string" && /^[0-9a-f]{40}$/.test(f.gitBlob) && f.claims.includes("claimdddddd")), JSON.stringify(det));
  assert.deepEqual(await s.heldDetail("claimzzzzzz", later), []);
  const r2 = await s.report("claimdddddd", [{ seq: 1, outcome: "landed", sha }, { seq: 2, outcome: "landed", sha }, { seq: 3, outcome: "rejected", reason: "no statement" }, { seq: 4, outcome: "fault", reason: "timeout" }], later);
  assert.ok(r2.every((r) => r.ok === true || r.seq === 4), JSON.stringify(r2));
  assert.deepEqual(await s.report("claimdddddd", [{ seq: 1, outcome: "landed", sha }], later), [{ seq: 1, ok: true }]);
  const view = await s.submission(a.submission);
  assert.deepEqual(view.receipts.map((r) => [r.seq, r.state, r.landed]), [[1, "landed", sha], [2, "landed", sha]]);
  assert.equal((await s.submission(b.submission)).receipts[0].reason, "no statement");
  // a fault goes back to the queue, and after MAX_ATTEMPTS it is rejected
  let at = later;
  for (let k = 0; k < MAX_ATTEMPTS + 1; k++) {
    at = new Date(at.getTime() + 2 * 3600_000);
    const got = await s.claim(10, 8e6, `claimfault${k}`, 3600, at, FAR);
    if (!got.length) break;
    await s.report(`claimfault${k}`, [{ seq: 4, outcome: "fault", reason: "timeout" }], at);
  }
  const st = db.prepare("SELECT state, reason FROM sub_queue WHERE seq = 4").get();
  assert.equal(st.state, "rejected");
  assert.match(st.reason, /failed 5 times/);
  // credit: landed files are owed until credited; held ones once due; withheld ones every sweep
  assert.deepEqual((await s.owed(later, 100)).map((f) => f.seq), [1, 2]);
  await s.credit([{ seq: 1, credit: "ok" }, { seq: 2, credit: "held", due: new Date(later.getTime() + 3600_000).toISOString() }], later);
  assert.deepEqual((await s.owed(later, 100)).map((f) => f.seq), []);
  assert.deepEqual((await s.owed(new Date(later.getTime() + 2 * 3600_000), 100)).map((f) => f.seq), [2]);
  await s.credit([{ seq: 1, credit: "owed" }], later);   // an ok credit never goes back
  assert.equal(db.prepare("SELECT credit FROM sub_queue WHERE seq = 1").get().credit, "ok");
  const rec = await s.receiptForCredit(2);
  assert.equal(rec.landedSha, sha);
  // when the landing was recorded: the verdict route scores the credit at that time (lib/points.ts pointsAtMerge)
  assert.equal(rec.landedAt, db.prepare("SELECT landed_at FROM sub_queue WHERE seq = 2").get().landed_at);
  assert.ok(Number.isFinite(Date.parse(rec.landedAt)));
  const pr = receiptAsPr(rec, "https://lefttosolve.com/", "added");
  assert.equal(pr.url, "https://lefttosolve.com/r/2#statements/q1.lean");   // (manifest order: by path)
  assert.equal(pr.handle, "alice");
  assert.equal(pr.body, "Agent: test-agent\nModel: test-model");
  assert.equal(receiptUrl("https://x.y", 7, "statements/a.lean"), "https://x.y/r/7#statements/a.lean");
  assert.deepEqual(await s.counts(), { landed: 2, rejected: 2, credit_ok: 1, credit_held: 1 });
});

test("queue reports and credit states are validated", () => {
  assert.deepEqual(parseResults([{ seq: 1, outcome: "landed", sha: "b".repeat(40) }, { seq: 2, outcome: "landed", sha: "nope" },
    { seq: 3, outcome: "rejected", reason: "a\nb" }, { seq: -1, outcome: "fault" }, { seq: 4, outcome: "x" }]),
  [{ seq: 1, outcome: "landed", sha: "b".repeat(40) }, { seq: 3, outcome: "rejected", reason: "a b" }]);
  assert.deepEqual(parseCredits([{ seq: 1, credit: "held", due: "2026-12-03T00:00:00Z" }, { seq: 2, credit: "paid" }, { seq: 3, credit: "ok", due: "x" }]),
    [{ seq: 1, credit: "held", due: "2026-12-03T00:00:00.000Z" }, { seq: 3, credit: "ok" }]);
});

test("the shadow run: past submissions through the door's checks, counted", () => {
  const f = join(dir, "replay.jsonl");
  const big = "x".repeat(LIMITS.fileBytes + 1);
  writeFileSync(f, [
    { handle: "alice", at: "2026-11-30T00:00:00Z", pr: 1, files: [{ path: "proofs/a.lean", content: "A" }, { path: "statements/a.lean", content: "SA" }] },
    { handle: "bob", at: "2026-11-30T00:05:00Z", pr: 2, files: [{ path: "proofs/b.lean", content: "A" }] },          // alice's bytes, another path
    { handle: "frank", at: "2026-11-30T00:05:30Z", pr: 7, files: [{ path: "proofs/a.lean", content: "A" }] },        // a copy of alice's file
    { handle: "alice", at: "2026-11-30T00:06:00Z", pr: 3, files: [{ path: "proofs/a.lean", content: "A" }] },        // her own again
    { handle: "carol", at: "2026-11-30T00:07:00Z", pr: 4, files: [{ path: "proofs/a.lean", content: "other" }] },    // same path, later
    { handle: "dan", at: "2026-11-30T00:08:00Z", pr: 5, files: [{ path: "README.md", content: "x" }] },
    { handle: "eve", at: "2026-11-30T00:09:00Z", pr: 6, files: [{ path: "proofs/e.lean", content: big }] },
  ].map((o) => JSON.stringify(o)).join("\n") + "\n");
  const outp = JSON.parse(execFileSync(process.execPath, ["--experimental-strip-types", "--no-warnings", "tools/shadow_replay.mjs", f], { encoding: "utf8" }));
  assert.deepEqual(outp.outcomes, { receipted: 3, identical_to_an_earlier_receipt: 1, already_received: 1, same_path_earlier: 1, bad_path: 1, file_too_large: 1 });
  assert.equal(outp.submissions, 7);
});

test("the queue: receipt order per path across jobs, deferrals, resending a rejected file, earliest receipts", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const a = await acceptSubmission(s, lookup, await body("alice", { "proofs/p.lean": "alice's p" }), t0, { live: true });
  const b = await acceptSubmission(s, lookup, await body("bob", { "proofs/p.lean": "bob's p", "proofs/r.lean": "bob's r" }, OTHER.key), t0, { live: true });
  assert.ok(a.ok && b.ok);
  // one job takes alice's submission; another cannot take bob's while alice's earlier receipt of proofs/p.lean is outstanding
  assert.deepEqual((await s.claim(1, 8e6, "claimalice1", 3600, t0, FAR)).map((f) => f.seq), [1]);
  assert.deepEqual(await s.claim(10, 8e6, "claimbob001", 3600, t0, FAR), []);
  const early = await s.earliestOutstanding(["proofs/p.lean", "proofs/r.lean"], "carol");
  assert.equal(early.get("proofs/p.lean").handle, "alice");
  assert.equal(early.get("proofs/r.lean").handle, "bob");
  assert.equal((await s.earliestOutstanding(["proofs/p.lean"], "ALICE")).get("proofs/p.lean").handle, "bob");
  // the public view: the same while live; nothing at all once the live switch is off (a rollback)
  assert.equal((await earliestView(s, true, ["proofs/p.lean"], "carol")).earliest["proofs/p.lean"].handle, "alice");
  assert.deepEqual(await earliestView(s, false, ["proofs/p.lean"], "carol"), { enabled: true, live: false, earliest: {} });
  assert.deepEqual(await earliestView(null, false, ["proofs/p.lean"], "carol"), { enabled: false, live: false, earliest: {} });
  // alice's is deferred (an earlier pull request): bob's whole submission comes free only after hers is decided
  const soon = new Date(t0.getTime() + 600_000);
  assert.deepEqual(await s.report("claimalice1", [{ seq: 1, outcome: "defer", retryAt: soon.toISOString(), reason: "an earlier pull request" }], t0), [{ seq: 1, ok: true }]);
  assert.deepEqual(await s.claim(10, 8e6, "claimbob002", 3600, t0, FAR), [], "a deferred earlier receipt still holds its path");
  assert.deepEqual((await s.claim(10, 8e6, "claimalice2", 3600, soon, FAR)).map((f) => f.seq), [1]);
  await s.report("claimalice2", [{ seq: 1, outcome: "rejected", reason: "an earlier pull request merged" }], soon);
  assert.deepEqual((await s.claim(10, 8e6, "claimbob003", 3600, soon, FAR)).map((f) => f.seq), [2, 3]);
  // alice sends the same bytes again: a NEW receipt (a new number and time), behind bob's; the rejected one stays rejected
  const later = new Date(soon.getTime() + 60_000);
  const again = await acceptSubmission(s, lookup, await body("alice", { "proofs/p.lean": "alice's p" }), later, { live: true });
  assert.deepEqual(again.rejected, []);
  assert.deepEqual(again.receipts.map((r) => [r.seq, r.path]), [[4, "proofs/p.lean"]]);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = 1").get().state, "rejected");
  assert.equal(db.prepare("SELECT received_at FROM sub_receipts WHERE seq = 4").get().received_at, later.toISOString());
  // the filing order sees the new receipt, not the old one: bob's earlier receipt of proofs/p.lean goes first
  const early2 = await s.earliestOutstanding(["proofs/p.lean"], "carol");
  assert.deepEqual([early2.get("proofs/p.lean").seq, early2.get("proofs/p.lean").handle], [2, "bob"]);
  assert.equal((await s.earliestOutstanding(["proofs/p.lean"], "bob")).get("proofs/p.lean").receivedAt, later.toISOString());
  // and the new receipt is claimed only after bob's is decided (receipt order per path)
  assert.deepEqual(await s.claim(10, 8e6, "claimalice3", 3600, later, FAR), []);
  await s.report("claimbob003", [{ seq: 2, outcome: "landed", sha: "c".repeat(40) }, { seq: 3, outcome: "landed", sha: "c".repeat(40) }], later);
  assert.deepEqual((await s.claim(10, 8e6, "claimalice4", 3600, later, FAR)).map((f) => f.seq), [4]);
});

test("the queue: a claim id acquires once, deferrals are not faults, a rejected file sent again is a new receipt", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  for (const p of ["a", "b", "c"]) assert.ok((await acceptSubmission(s, lookup, await body("alice", { [`proofs/${p}.lean`]: `p-${p}` }), t0, { live: true })).ok);
  const [x, y] = await Promise.all([s.claim(1, 8e6, "claimsame01", 3600, t0, FAR), s.claim(1, 8e6, "claimsame01", 3600, t0, FAR)]);
  assert.ok(x.length <= 1 && y.length <= 1, JSON.stringify([x, y]));
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_queue WHERE claim = 'claimsame01'").get().n, 1);
  // four deferrals and a fault: still in the queue (a deferral is not a failed attempt)
  let at = t0;
  for (let k = 0; k < 4; k++) {
    at = new Date(at.getTime() + 3 * 3600_000);
    const got = await s.claim(1, 8e6, `claimdefer${k}`, 3600, at, FAR);
    await s.report(`claimdefer${k}`, got.map((f) => ({ seq: f.seq, outcome: "defer", retryAt: at.toISOString(), reason: "blocked" })), at);
  }
  at = new Date(at.getTime() + 3 * 3600_000);
  const g = await s.claim(1, 8e6, "claimfaultx", 3600, at, FAR);
  await s.report("claimfaultx", [{ seq: g[0].seq, outcome: "fault", reason: "timeout" }], at);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(g[0].seq).state, "queued");
  // a rejection (by the claim that holds the file) gives the file's claim up: the same bytes, sent again, get a new
  // receipt; a fault that reaches MAX_ATTEMPTS is a rejection too
  at = new Date(at.getTime() + 3 * 3600_000);
  const one = await acceptSubmission(s, lookup, await body("alice", { "proofs/d1.lean": "same" }), new Date(), { live: true });
  const seq1 = one.receipts[0].seq;
  const held = await s.claim(10, 8e6, "claimreject", 3600, at, FAR);
  assert.ok(held.some((f) => f.seq === seq1));
  assert.deepEqual(await s.report("claimreject", [{ seq: seq1, outcome: "rejected", reason: "lean error" }], at), [{ seq: seq1, ok: true }]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_taken WHERE seq = ?").get(seq1).n, 0);
  const again = await acceptSubmission(s, lookup, await body("alice", { "proofs/d1.lean": "same" }), new Date(), { live: true });
  assert.deepEqual(again.rejected, []);
  assert.ok(again.receipts[0].seq > seq1);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(seq1).state, "rejected");
  // the same file again while that new receipt is queued: already received (no third receipt)
  const thrice = await acceptSubmission(s, lookup, await body("alice", { "proofs/d1.lean": "same" }), new Date(), { live: true });
  assert.deepEqual(thrice.rejected.map((r) => [r.reason, r.receipt]), [["already_received", again.receipts[0].seq]]);
});

test("the queue: a refused push keeps a file's place at most KEEP_MAX times or KEEP_HOURS, then it is rejected", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  assert.deepEqual(parseResults([{ seq: 1, outcome: "defer", retryAt: t0.toISOString(), keep: "count" }, { seq: 2, outcome: "defer", retryAt: t0.toISOString(), keep: "forever" }])
    .map((r) => r.keep), ["count", undefined]);
  const a = await acceptSubmission(s, lookup, await body("alice", { "proofs/k1.lean": "poison" }), t0, { live: true });
  const ka = a.receipts[0].seq;
  // alice's file refused alone, every 15 minutes (counted): kept KEEP_MAX - 1 times, then rejected with its reason
  let at = t0, last;
  for (let k = 1; k <= KEEP_MAX; k++) {
    at = new Date(at.getTime() + 15 * 60_000);
    const got = await s.claim(10, 8e6, `claimkeepa${k}`, 3600, at, FAR);
    assert.ok(got.some((f) => f.seq === ka), `claimed again (${k})`);
    last = await s.report(`claimkeepa${k}`, [{ seq: ka, outcome: "defer", retryAt: at.toISOString(), reason: "the push to main was refused with this file alone", keep: "count" }], at);
    const st = db.prepare("SELECT state, reason FROM sub_queue WHERE seq = ?").get(ka);
    if (k < KEEP_MAX) { assert.equal(st.state, "queued", `kept (${k})`); assert.ok(!last[0].rejected); }
    else { assert.equal(st.state, "rejected"); assert.match(st.reason, /refused with this file alone 5 times: rejected/); assert.match(last[0].rejected, /5 times/); }
    // another claim's report (not holding it) counts nothing
    await s.report("claimnothold", [{ seq: ka, outcome: "defer", retryAt: at.toISOString(), reason: "x", keep: "count" }], at);
  }
  assert.equal(db.prepare("SELECT n FROM sub_keeps WHERE seq = ?").get(ka).n, KEEP_MAX);
  // rejected, its claim is given up: sent again, it is a new receipt
  const again = await acceptSubmission(s, lookup, await body("alice", { "proofs/k1.lean": "poison" }), new Date(), { live: true });
  assert.ok(again.ok && again.receipts.length === 1 && again.receipts[0].seq > ka, JSON.stringify(again));
  // bob's file: pushes failing for everything (not shown to be the file, "time"): kept for KEEP_HOURS, then rejected
  const db2 = new sqlite.DatabaseSync(":memory:"), s2 = new D1SubmitStore(d1(db2));
  const b = await acceptSubmission(s2, lookup, await body("bob", { "proofs/k2.lean": "slow" }, OTHER.key), t0, { live: true });
  const kb = b.receipts[0].seq;
  at = t0;
  for (let k = 0; ; k++) {
    at = new Date(t0.getTime() + k * 2 * 3600_000);
    const got = await s2.claim(10, 8e6, `claimkeepb${k}`, 3600, at, FAR);
    if (!got.some((f) => f.seq === kb)) { assert.equal(db2.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(kb).state, "rejected"); break; }
    // every keep, by time too, is in the claim ("refused"): the job pushes such a file after the others, alone
    assert.equal(got.find((f) => f.seq === kb).refused, k > 0 ? k : undefined, `refused in the claim (${k})`);
    await s2.report(`claimkeepb${k}`, got.filter((f) => f.seq === kb).map((f) => ({ seq: f.seq, outcome: "defer", retryAt: at.toISOString(), reason: "the push to main failed", keep: "time" })), at);
    // (other files in that claim, left as they were)
    await s2.report(`claimkeepb${k}`, got.filter((f) => f.seq !== kb).map((f) => ({ seq: f.seq, outcome: "defer", retryAt: at.toISOString(), reason: "later" })), at);
    assert.ok(k <= KEEP_HOURS / 2 + 1, "kept for longer than KEEP_HOURS");
  }
  assert.ok(at.getTime() - t0.getTime() >= KEEP_HOURS * 3600_000);
  assert.match(db2.prepare("SELECT reason FROM sub_queue WHERE seq = ?").get(kb).reason, /over 24 hours: rejected/);
  assert.equal(db2.prepare("SELECT n FROM sub_keeps WHERE seq = ?").get(kb).n, 0);
  // a pause of KEEP_GAP_HOURS between such deferrals starts a new count (they are a run, not a lifetime's total)
  const c = await acceptSubmission(s, lookup, await body("bob", { "proofs/k3.lean": "gap" }, OTHER.key), t0, { live: true });
  const kc = c.receipts[0].seq;
  for (const [k, h] of [[0, 1], [1, 2], [2, 10], [3, 11]]) {
    at = new Date(t0.getTime() + h * 3600_000);
    const got = await s.claim(10, 8e6, `claimkeepc${k}`, 3600, at, FAR);
    await s.report(`claimkeepc${k}`, got.map((f) => ({ seq: f.seq, outcome: "defer", retryAt: at.toISOString(), reason: "refused", ...(f.seq === kc ? { keep: "count" } : {}) })), at);
  }
  const kk = db.prepare("SELECT n, since FROM sub_keeps WHERE seq = ?").get(kc);
  assert.deepEqual([kk.n, kk.since], [2, new Date(t0.getTime() + 10 * 3600_000).toISOString()]);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(kc).state, "queued");
});
test("the queue: another author's refused files cost no place or time (review of series2, S1)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  // bob (the refusing author, "mallory" in the review) sends two refused statements; alice an innocent file, and then an
  // honest file at bob's refused path. The batch job (tools/site_batch.sh) reports a keep only for a file it pushed
  // alone and saw refused: bob's, counted; alice's files, in the worst case never reached (the push budget), are
  // deferred with no keep, every 15 minutes for 30 hours.
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const m = await acceptSubmission(s, lookup, await body("bob", { "statements/m1.lean": "POISON 1", "statements/m2.lean": "POISON 2" }, OTHER.key), t0, { live: true });
  const a = await acceptSubmission(s, lookup, await body("alice", { "statements/q1.lean": "innocent" }), t0, { live: true });
  const c = await acceptSubmission(s, lookup, await body("alice", { "statements/m1.lean": "an honest m1" }), t0, { live: true });
  const poison = m.receipts.map((r) => r.seq), qa = a.receipts[0].seq, qc = c.receipts[0].seq;
  let t = t0, carolAt = null, refusedSeen = 0;
  for (let k = 0; k < 120; k++) {   // 30 hours
    t = new Date(t0.getTime() + k * 15 * 60_000);
    const got = await s.claim(100, 8e6, `claimS1r${k}`, 3600, t, FAR);
    for (const f of got) if (poison.includes(f.seq) && f.refused) refusedSeen = Math.max(refusedSeen, f.refused);
    if (got.some((f) => f.seq === qc) && !carolAt) carolAt = t;
    await s.report(`claimS1r${k}`, got.map((f) => poison.includes(f.seq)
      ? { seq: f.seq, outcome: "defer", retryAt: t.toISOString(), reason: "the push to main was refused with this file alone (GH013)", keep: "count" }
      : { seq: f.seq, outcome: "defer", retryAt: t.toISOString(), reason: "not pushed alone in this run (other files' pushes were refused): tried again" }), t);
  }
  for (const q of poison) assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state, "rejected", "the refused files end");
  assert.equal(refusedSeen, KEEP_MAX - 1, "the claim tells the job how often a file was refused (it pushes it last, alone)");
  const st = db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(qa);
  assert.equal(st.state, "queued", "alice's innocent file keeps its receipt and place after 30 hours");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_keeps WHERE seq = ?").get(qa).n, 0, "no count, no clock for alice");
  assert.ok(carolAt && carolAt.getTime() - t0.getTime() <= KEEP_MAX * 15 * 60_000, `the honest file at the refused path is claimed once those end (${carolAt})`);
});

test("the queue: a proof claimed after its statement landed still names the statement's receipt (same submission)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const a = await acceptSubmission(s, lookup, await body("alice", { "statements/g1.lean": "sg1", "proofs/g1.lean": "pg1" }), t0, { live: true });
  const b = await acceptSubmission(s, lookup, await body("bob", { "proofs/g2.lean": "pg2" }, OTHER.key), t0, { live: true });
  assert.ok(a.ok && b.ok);
  const [st, pf] = [a.receipts.find((r) => r.path === "statements/g1.lean").seq, a.receipts.find((r) => r.path === "proofs/g1.lean").seq];
  const first = await s.claim(10, 8e6, "claimgroup1", 3600, t0, FAR);
  assert.deepEqual(first.find((f) => f.seq === pf).group, [st, pf].sort((x, y) => x - y));
  assert.deepEqual(first.find((f) => f.path === "proofs/g2.lean").group, [b.receipts[0].seq]);
  // the statement lands; the proof waits (an earlier pull request on its path); bob's is rejected
  const soon = new Date(t0.getTime() + 600_000);
  await s.report("claimgroup1", [{ seq: st, outcome: "landed", sha: "d".repeat(40) },
    { seq: pf, outcome: "defer", retryAt: soon.toISOString(), reason: "an earlier pull request" }, { seq: b.receipts[0].seq, outcome: "rejected", reason: "x" }], t0);
  // the next claim holds the proof alone, and still names the landed statement's receipt as its submission's
  const next = await s.claim(10, 8e6, "claimgroup2", 3600, soon, FAR);
  assert.deepEqual(next.map((f) => [f.seq, f.group]), [[pf, [st, pf].sort((x, y) => x - y)]]);
  // a repeated claim request answers the same
  assert.deepEqual((await s.claim(10, 8e6, "claimgroup2", 3600, soon, FAR)).map((f) => f.group), [[st, pf].sort((x, y) => x - y)]);
});

test("the door: a copy of another author's QUEUED receipt is not lost when that receipt is rejected", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const proof = "theorem t1 : 2 + 2 = 4 := by norm_num\n";   // short proofs are often byte-identical across authors
  const a = await acceptSubmission(s, lookup, await body("alice", { "proofs/t1.lean": proof }), t0, { live: true });
  assert.equal(a.receipts.length, 1);
  // bob sends the same bytes while alice's receipt is queued: told so, as queued (not taken for good)
  const b = await acceptSubmission(s, lookup, await body("bob", { "proofs/t1.lean": proof }, OTHER.key), t0, { live: true });
  assert.deepEqual([b.ok, b.receipts, b.rejected], [true, [], [{ path: "proofs/t1.lean", reason: "identical_to_a_queued_receipt", receipt: a.receipts[0].seq }]]);
  // alice's receipt is rejected (filed early): the file is free; bob's resend (tools/oma.sh kept it) is receipted
  const got = await s.claim(10, 8e6, "claimqueued1", 3600, t0, FAR);
  await s.report("claimqueued1", got.map((f) => ({ seq: f.seq, outcome: "rejected", reason: "filed early" })), t0);
  const b2 = await acceptSubmission(s, lookup, await body("bob", { "proofs/t1.lean": proof }, OTHER.key), t0, { live: true });
  assert.deepEqual([b2.rejected, b2.receipts.map((r) => [r.path, r.seq > a.receipts[0].seq])], [[], [["proofs/t1.lean", true]]]);
  // bob's lands: alice's resend of the same bytes is now identical to a LANDED receipt (taken for good)
  const g = await s.claim(10, 8e6, "claimqueued2", 3600, t0, FAR);
  await s.report("claimqueued2", g.map((f) => ({ seq: f.seq, outcome: "landed", sha: "e".repeat(40) })), t0);
  const a2 = await acceptSubmission(s, lookup, await body("alice", { "proofs/t1.lean": proof }), t0, { live: true });
  assert.deepEqual(a2.rejected.map((r) => [r.reason, r.receipt]), [["identical_to_an_earlier_receipt", b2.receipts[0].seq]]);
});

test("the queue: files that fail alone with nothing landing are bounded (lone keeps) and claimed after fresher ones (review of series2c, x7)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  assert.deepEqual(parseResults([{ seq: 1, outcome: "defer", retryAt: t0.toISOString(), keep: "lone" }]).map((r) => r.keep), ["lone"]);
  // bob: one submission of 100 files whose push always fails alone with nothing else landing, sent first; alice: an
  // innocent file, and an honest file at one of bob's paths
  const files = {}; for (let k = 0; k < 100; k++) files[`statements/m${k}.lean`] = `POISON ${k}`;
  const m = await acceptSubmission(s, lookup, await body("bob", files, OTHER.key), t0, { live: true });
  const a = await acceptSubmission(s, lookup, await body("alice", { "statements/q1.lean": "innocent q1" }), t0, { live: true });
  const c = await acceptSubmission(s, lookup, await body("alice", { "statements/m7.lean": "an honest m7" }), t0, { live: true });
  assert.ok(m.ok && a.ok && c.ok);
  const bad = new Set(m.receipts.map((r) => r.seq)), qa = a.receipts[0].seq, qc = c.receipts[0].seq;
  let aliceAt = -1, honestAt = -1, maxBad = 0, endedAt = -1;
  for (let k = 0; k < 4 * 96; k++) {   // four days, a run every 15 minutes
    const t = new Date(t0.getTime() + k * 15 * 60_000);
    const got = await s.claim(100, 8e6, `claimlone${k}`, 3600, t, FAR);
    maxBad = Math.max(maxBad, got.filter((f) => bad.has(f.seq)).length);
    if (aliceAt < 0 && got.some((f) => f.seq === qa)) aliceAt = k;
    if (honestAt < 0 && got.some((f) => f.seq === qc)) honestAt = k;
    // the job (tools/site_batch.sh): bob's files alone, nothing landing in that run, are "lone"; others land
    const landing = got.some((f) => !bad.has(f.seq));
    await s.report(`claimlone${k}`, got.map((f) => bad.has(f.seq)
      ? { seq: f.seq, outcome: "defer", retryAt: new Date(t.getTime() + 900_000).toISOString(), reason: "failed alone, nothing landed", ...(landing ? { keep: "time" } : { keep: "lone" }) }
      : { seq: f.seq, outcome: "landed", sha: "e".repeat(40) }), t);
    if (endedAt < 0 && db.prepare(`SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'rejected' AND seq IN (${[...bad].join(",")})`).get().n === 100) endedAt = k;
  }
  assert.equal(aliceAt, 0, "alice's file is claimed in the first run (bob may take at most a quarter while she waits)");
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(qa).state, "landed");
  assert.ok(endedAt >= 0 && endedAt * 15 * 60_000 >= KEEP_LONE_HOURS * 3600_000 && endedAt * 15 * 60_000 <= (KEEP_LONE_HOURS + 1) * 3600_000,
    `bob's files end ${KEEP_LONE_HOURS} hours after they first failed alone (run ${endedAt})`);
  assert.equal(db.prepare("SELECT MAX(n) AS n FROM sub_keeps").get().n, 0, "never counted");
  assert.ok(honestAt > endedAt - 1 && honestAt <= endedAt + 1, `the honest file at bob's path is claimed once his ends (${honestAt})`);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(qc).state, "landed");
  assert.equal((await s.earliestOutstanding(["statements/m8.lean"], "carol")).get("statements/m8.lean"), undefined, "no pull request held behind them");

  // not claimed again (claimed after fresher submissions, or the job stopped): still ended at the next claim, its claim
  // on the path given up
  const db2 = new sqlite.DatabaseSync(":memory:"), s2 = new D1SubmitStore(d1(db2), { keepLoneHours: 4 });
  const b = await acceptSubmission(s2, lookup, await body("bob", { "proofs/hot.lean": "POISON" }, OTHER.key), t0, { live: true });
  const kb = b.receipts[0].seq;
  await s2.claim(10, 8e6, "claimhot1", 3600, t0, FAR);
  await s2.report("claimhot1", [{ seq: kb, outcome: "defer", retryAt: t0.toISOString(), reason: "alone", keep: "lone" }], t0);
  assert.equal(db2.prepare("SELECT kept, n FROM sub_keeps WHERE seq = ?").get(kb).kept, 1);
  await s2.claim(10, 8e6, "claimhot2", 3600, new Date(t0.getTime() + 3 * 3600_000), "2000-01-01T00:00:00Z");
  assert.equal(db2.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(kb).state, "queued");
  await s2.claim(10, 8e6, "claimhot3", 3600, new Date(t0.getTime() + 4 * 3600_000), "2000-01-01T00:00:00Z");
  assert.match(db2.prepare("SELECT state || ' ' || reason AS x FROM sub_queue WHERE seq = ?").get(kb).x, /^rejected .*over 4 hours/);
  const again = await acceptSubmission(s2, lookup, await body("alice", { "proofs/hot.lean": "POISON" }), t0, { live: true });
  assert.ok(again.ok && again.receipts.length === 1, "the path is free again");
});
test("the queue: sub_keeps from before its later columns gets them (migration)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  db.exec("CREATE TABLE sub_keeps (seq INTEGER PRIMARY KEY, n INTEGER NOT NULL, since TEXT NOT NULL, last_at TEXT NOT NULL)");
  db.exec("INSERT INTO sub_keeps VALUES (7, 2, '2026-01-01T00:00:00.000Z', '2026-01-01T00:00:00.000Z')");
  await Promise.all([new D1SubmitStore(d1(db)).init(), new D1SubmitStore(d1(db)).init()]);
  const cols = db.prepare("PRAGMA table_info(sub_keeps)").all().map((c) => c.name);
  assert.deepEqual(cols, ["seq", "n", "since", "last_at", "kept", "lone_since", "lone_at", "first_at"]);
  assert.deepEqual({ ...db.prepare("SELECT n, kept, lone_since FROM sub_keeps WHERE seq = 7").get() }, { n: 2, kept: 0, lone_since: null });
});
test("the queue: only an unbroken run of lone keeps ends a file; refused submissions share a quarter of a claim (review of series2c, round 6)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const H = (h) => new Date(t0.getTime() + h * 3600_000);
  // x9: alice's file fails alone once (a short incident on main), then is only deferred (a review flag) for four days
  const a = await acceptSubmission(s, lookup, await body("alice", { "proofs/p1.lean": "an honest proof" }), t0, { live: true });
  const qa = a.receipts[0].seq;
  for (let k = 0; k < 4 * 24 * 4; k++) {
    const t = new Date(t0.getTime() + k * 15 * 60_000), got = await s.claim(10, 8e6, `claimx9${k}`, 3600, t, FAR);
    if (!got.length) continue;
    await s.report(`claimx9${k}`, [{ seq: qa, outcome: "defer", retryAt: t.toISOString(), reason: k ? "its statement is flagged in review" : "failed alone, nothing landed", ...(k ? {} : { keep: "lone" }) }], t);
  }
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(qa).state, "queued", "one lone keep, long ago, ends nothing");
  // a run of lone keeps broken by a gap of KEEP_GAP_HOURS starts again
  const b = await acceptSubmission(s, lookup, await body("bob", { "proofs/p2.lean": "bad" }, OTHER.key), t0, { live: true });
  const qb = b.receipts[0].seq;
  const hours = [100, 101]; for (let h = 108; h <= 184; h += 4) hours.push(h);   // a gap after 101: the run starts again at 108
  for (const h of hours) {
    const got = await s.claim(10, 8e6, `claimgap${h}`, 3600, H(h), FAR);
    if (got.some((f) => f.seq === qb)) await s.report(`claimgap${h}`, [{ seq: qb, outcome: "defer", retryAt: H(h).toISOString(), reason: "alone", keep: "lone" }], H(h));
    const st = db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(qb).state;
    assert.equal(st, h < 180 ? "queued" : "rejected", `at +${h - 100} h`);
    if (st === "rejected") break;
  }
  // "mark": no count, no clock, no lone run; only the claim's order
  const c = await acceptSubmission(s, lookup, await body("alice", { "proofs/p3.lean": "p3" }), t0, { live: true });
  const qc = c.receipts[0].seq;
  await s.claim(10, 8e6, "claimmark1", 3600, H(200), FAR);
  await s.report("claimmark1", [{ seq: qc, outcome: "defer", retryAt: H(200).toISOString(), reason: "in a refused push", keep: "mark" }], H(200));
  assert.deepEqual({ ...db.prepare("SELECT n, kept, lone_since FROM sub_keeps WHERE seq = ?").get(qc) }, { n: 0, kept: 1, lone_since: null });
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(qc).state, "queued");

  // x8b: four sock puppets with 25 files each, all refused in the last claim (marked), and two clean authors waiting: the
  // next claim holds the clean ones (tools/site_batch.sh tests show the claims of a whole run)
  const db2 = new sqlite.DatabaseSync(":memory:"), s2 = new D1SubmitStore(d1(db2));
  const pup = [];
  for (const h of ["bob1", "bob2", "bob3", "bob4", "carol", "dave"]) keysOf[h] = OTHER.pub;
  for (const i of [1, 2, 3, 4]) {
    const f = {}; for (let j = 0; j < 25; j++) f[`statements/b${i}m${j}.lean`] = `POISON ${i} ${j}`;
    const r = await acceptSubmission(s2, lookup, await body(`bob${i}`, f, OTHER.key), t0, { live: true });
    pup.push(...r.receipts.map((x) => x.seq));
  }
  const first = await s2.claim(100, 8e6, "claimpup1", 3600, t0, FAR);
  assert.equal(first.length, 100);
  await s2.report("claimpup1", first.map((f) => ({ seq: f.seq, outcome: "defer", retryAt: t0.toISOString(), reason: "in a refused push", keep: "mark" })), t0);
  const al = await acceptSubmission(s2, lookup, await body("alice", { "statements/a1.lean": "a1", "statements/a2.lean": "a2" }), t0, { live: true });
  const ca = await acceptSubmission(s2, lookup, await body("carol", { "statements/c1.lean": "c1" }, OTHER.key), t0, { live: true });
  const next = await s2.claim(100, 8e6, "claimpup2", 3600, H(0.25), FAR);
  const clean = new Set([...al.receipts, ...ca.receipts].map((r) => r.seq));
  assert.deepEqual(next.filter((f) => clean.has(f.seq)).length, 3, "the clean files are claimed");
  // a refused submission over the share, its latest keep CLAIM_STARVE_HOURS old, is claimed first however busy the queue
  await s2.report("claimpup2", next.map((f) => clean.has(f.seq) ? { seq: f.seq, outcome: "landed", sha: "d".repeat(40) } : { seq: f.seq, outcome: "defer", retryAt: H(0.25).toISOString(), reason: "x", keep: "mark" }), H(0.25));
  await acceptSubmission(s2, lookup, await body("dave", { "statements/d1.lean": "d1" }, OTHER.key), t0, { live: true });
  const late = await s2.claim(100, 8e6, "claimpup3", 3600, H(3.5), FAR);
  assert.ok(late.filter((f) => pup.includes(f.seq)).length >= 25, "a starved refused submission is claimed");
});
test("the queue: the backstop ends any kept receipt KEEP_MAX_HOURS after its first keep; the starvation guard is limited (review of series2c, round 7)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000);
  for (const h of ["bob1", "bob2", "carol", "dave"]) keysOf[h] = OTHER.pub;
  const st = (q) => db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state;
  // a file "mark"ed once, then deferred with no keep (another reason) every run: rejected at the claim after 96 hours
  const a = await acceptSubmission(s, lookup, await body("bob1", { "proofs/b1.lean": "x" }, OTHER.key), t0, { live: true });
  const qa = a.receipts[0].seq;
  await s.claim(10, 8e6, "claimbs0", 3600, t0, FAR);
  await s.report("claimbs0", [{ seq: qa, outcome: "defer", retryAt: t0.toISOString(), reason: "in a refused push", keep: "mark" }], t0);
  for (const h of [1, 30, 60, 95]) {
    const got = await s.claim(10, 8e6, `claimbs${h}`, 3600, H(h), FAR);
    await s.report(`claimbs${h}`, got.map((f) => ({ seq: f.seq, outcome: "defer", retryAt: H(h).toISOString(), reason: "flagged" })), H(h));
    assert.equal(st(qa), "queued", `+${h} h`);
  }
  await s.claim(10, 8e6, "claimbs96", 3600, H(KEEP_MAX_HOURS), "2000-01-01T00:00:00Z");
  assert.equal(st(qa), "rejected");
  assert.match(db.prepare("SELECT reason FROM sub_queue WHERE seq = ?").get(qa).reason, /not landed within 96 hours/);
  // ... and at a report: claimed just before, deferred just after
  const b = await acceptSubmission(s, lookup, await body("bob2", { "proofs/b2.lean": "x" }, OTHER.key), t0, { live: true });
  const qb = b.receipts[0].seq;
  await s.claim(10, 8e6, "claimbr0", 3600, H(1), FAR);
  await s.report("claimbr0", [{ seq: qb, outcome: "defer", retryAt: H(1).toISOString(), reason: "x", keep: "lone" }], H(1));
  const got = await s.claim(10, 8e6, "claimbr1", 3600, H(96.9), FAR);
  assert.ok(got.some((f) => f.seq === qb));
  const r = await s.report("claimbr1", [{ seq: qb, outcome: "defer", retryAt: H(97).toISOString(), reason: "not pushed" }], H(97));
  assert.match(r[0].rejected, /not landed within 96 hours/);
  assert.equal(st(qb), "rejected");

  // the starvation guard: two small refused submissions starved, clean ones waiting (received after their last keeps)
  const db2 = new sqlite.DatabaseSync(":memory:"), s2 = new D1SubmitStore(d1(db2));
  const p1 = await acceptSubmission(s2, lookup, await body("bob1", { "statements/p1.lean": "x1" }, OTHER.key), t0, { live: true });
  const p2 = await acceptSubmission(s2, lookup, await body("bob2", { "statements/p2.lean": "x2" }, OTHER.key), t0, { live: true });
  const sp = [p1.receipts[0].seq, p2.receipts[0].seq];
  const c0 = await s2.claim(100, 8e6, "claimsv0", 3600, t0, FAR);
  await s2.report("claimsv0", c0.map((f) => ({ seq: f.seq, outcome: "defer", retryAt: t0.toISOString(), reason: "x", keep: "lone" })), t0);
  // clean single-file submissions, more than a claim of 10 takes, keep every claim full
  const cl = [];
  for (let j = 0; j < 40; j++) cl.push((await acceptSubmission(s2, lookup, await body("carol", { [`statements/c${j}.lean`]: `c${j}` }, OTHER.key), t0, { live: true })).receipts[0].seq);
  const recv = (qs, h) => db2.exec(`UPDATE sub_receipts SET received_at = '${H(h).toISOString()}' WHERE seq IN (${qs.join(",")})`);
  recv(cl.slice(0, 10), -0.1); recv(cl.slice(10), 2.2);   // ten waiting since before the keeps, the others since after
  const claimAt = async (id, h) => { const g = await s2.claim(10, 8e6, id, 3600, H(h), FAR); await s2.report(id, g.map((f) => sp.includes(f.seq)
    ? { seq: f.seq, outcome: "defer", retryAt: H(h).toISOString(), reason: "x", keep: "lone" } : { seq: f.seq, outcome: "landed", sha: "c".repeat(40) }), H(h)); return g; };
  const w = await claimAt("claimsv1", 2.1);
  assert.ok(!w.some((f) => sp.includes(f.seq)), "not ahead of clean submissions that have waited longer");
  const c1 = await claimAt("claimsv2", 2.3);
  assert.equal(c1.filter((f) => sp.includes(f.seq)).length, 1, "one starved submission a claim");
  const c2 = await claimAt("claimsv3", 2.55);
  assert.equal(c2.filter((f) => sp.includes(f.seq)).length, 0, "at most once an hour across claims");
  const c3 = await claimAt("claimsv4", 3.35);
  assert.equal(c3.filter((f) => sp.includes(f.seq)).length, 1, "the next hour, the other");
  assert.notDeepEqual(c1.filter((f) => sp.includes(f.seq)).map((f) => f.seq), c3.filter((f) => sp.includes(f.seq)).map((f) => f.seq));
});
test("the queue: an honest submission over the share, kept once by an incident, is claimed again within hours (review of series2c, round 8: x13)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000);
  for (const h of ["carol", "dave"]) keysOf[h] = OTHER.pub;
  const files = {}; for (let j = 0; j < 40; j++) files[`statements/al${j}.lean`] = `honest ${j}`;
  const a = await acceptSubmission(s, lookup, await body("alice", files), t0, { live: true });
  const al = new Set(a.receipts.map((r) => r.seq));
  let incident = true, again = -1;
  for (let k = 0; k < 4 * 12 && again < 0; k++) {
    const t = new Date(t0.getTime() + k * 15 * 60_000);
    // steady clean traffic: one ordinary file, and 30 junk files over one author's share (they wait), every 15 minutes
    const o = await acceptSubmission(s, lookup, await body("dave", { [`statements/d${k}.lean`]: `d${k}` }, OTHER.key), t0, { live: true });
    const jf = {}; for (let j = 0; j < 30; j++) jf[`statements/j${k}x${j}.lean`] = `junk ${k} ${j}`;
    const jn = await acceptSubmission(s, lookup, await body("carol", jf, OTHER.key), t0, { live: true });
    db.exec(`UPDATE sub_receipts SET received_at = '${t.toISOString()}' WHERE seq IN (${[...o.receipts, ...jn.receipts].map((r) => r.seq).join(",")})`);
    const got = await s.claim(100, 8e6, `claimx13${k}`, 3600, t, FAR);
    const mine = got.filter((f) => al.has(f.seq));
    if (mine.length && !incident) again = k;
    await s.report(`claimx13${k}`, got.map((f) => al.has(f.seq) && incident
      ? { seq: f.seq, outcome: "defer", retryAt: t.toISOString(), reason: "server error on main, alone, nothing landed", keep: "lone" }
      : f.handle === "carol" ? { seq: f.seq, outcome: "rejected", reason: "lint" } : { seq: f.seq, outcome: "landed", sha: "e".repeat(40) }), t);
    if (mine.length) incident = false;   // a 15-minute incident at alice's first claim
  }
  assert.ok(again >= 0 && again <= 4 * 8, `alice's submission is claimed again within hours (run ${again})`);
  assert.equal(db.prepare(`SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'landed' AND seq IN (${[...al].join(",")})`).get().n, 40);
});

test("the queue: a receipt never claimed is never ended by the keep timers, however long it waits (a backlog)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000);
  for (const h of ["dave", "erin"]) keysOf[h] = OTHER.pub;
  const st = (q) => db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state;
  // dave's files, received first, are claimed, kept (every kind), refused and lapsed for longer than every timer;
  // erin's file, received later, waits behind them all that time (the claims' cut-off: never claimable)
  const files = {}; for (let j = 0; j < 8; j++) files[`statements/dv${j}.lean`] = `dave ${j}`;
  const d = await acceptSubmission(s, lookup, await body("dave", files, OTHER.key), t0, { live: true });
  const e = await acceptSubmission(s, lookup, await body("erin", { "proofs/er.lean": "erin" }, OTHER.key), t0, { live: true });
  const qe = e.receipts[0].seq;
  db.exec(`UPDATE sub_receipts SET received_at = '${H(-2).toISOString()}' WHERE seq IN (${d.receipts.map((r) => r.seq).join(",")})`);
  const kinds = ["count", "mark", "lone", "time"];
  const end = Math.max(KEEP_HOURS, KEEP_LONE_HOURS, KEEP_MAX_HOURS) + 7 * 24 + 6;
  for (let h = 0, k = 0; h <= end; h += 3, k++) {
    const got = await s.claim(10, 8e6, `claimbk${k}`, 3600, H(h), H(-1).toISOString());
    assert.ok(!got.some((f) => f.seq === qe), `+${h} h: claimed past the cut-off`);
    if (k % 5 === 4) continue;   // no report: the lease lapses
    await s.report(`claimbk${k}`, got.map((f) => ({ seq: f.seq, outcome: "defer", retryAt: H(h).toISOString(), reason: "refused", keep: kinds[k % 4] })), H(h));
    assert.equal(st(qe), "queued", `+${h} h`);
  }
  assert.ok(db.prepare("SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'rejected'").get().n > 0, "dave's files were ended by the timers");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_keeps WHERE seq = ?").get(qe).n, 0);
  // its first claim, after more than a week in the queue: claimed, and a deferral with no keep does not end it
  const got = await s.claim(10, 8e6, "claimbkfirst", 3600, H(end + 1), FAR);
  assert.ok(got.some((f) => f.seq === qe));
  const r = await s.report("claimbkfirst", [{ seq: qe, outcome: "defer", retryAt: H(end + 1).toISOString(), reason: "an earlier pull request" }], H(end + 1));
  assert.equal(r[0].rejected, undefined);
  assert.equal(st(qe), "queued");
});

// k one-file submissions of a handle, received at `at`, queued: copies of a real one (its blob, its signature), each at
// its own path, straight into the tables (the door's hourly limit would take days to send that many)
async function bulk(db, s, handle, k, at, tag) {
  const t = await acceptSubmission(s, lookup, await body(handle, { [`statements/${tag}0.lean`]: `${tag} 0` }, OTHER.key), new Date(), { live: true });
  assert.ok(t.ok, JSON.stringify(t));
  const r0 = db.prepare("SELECT * FROM sub_receipts WHERE seq = ?").get(t.receipts[0].seq), s0 = db.prepare("SELECT * FROM sub_submissions WHERE id = ?").get(r0.submission);
  db.exec(`UPDATE sub_receipts SET received_at = '${at}' WHERE seq = ${r0.seq}`);
  db.exec(`UPDATE sub_submissions SET received_at = '${at}' WHERE id = '${s0.id}'`);
  const seqs = [r0.seq];
  for (let j = 1; j < k; j++) {
    const id = `${s0.id}-${j}`, seq = Number(db.prepare("SELECT MAX(seq) AS m FROM sub_receipts").get().m) + 1;
    db.prepare("INSERT INTO sub_submissions SELECT ?, handle, ?, agent, model, manifest, signature, key_type, files, accepted, state, rejected FROM sub_submissions WHERE id = ?").run(id, at, s0.id);
    db.prepare("INSERT INTO sub_receipts SELECT ?, ?, handle, ?, git_blob, sha256, ?, sig_digest, prev_hash, entry_hash FROM sub_receipts WHERE seq = ?").run(seq, at, `statements/${tag}${j}.lean`, id, r0.seq);
    db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, ?, 'queued', ?)").run(seq, id, at);
    seqs.push(seq);
  }
  return seqs;
}

test("the queue: fair share, one handle's bulk dump (over the 200 oldest) does not take whole claims", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  for (const h of ["bulky", "carol", "dave"]) keysOf[h] = OTHER.pub;
  const bk = await bulk(db, s, "bulky", 260, H(-5), "bk");
  const c = await bulk(db, s, "carol", 1, H(-1), "ca"), d = await bulk(db, s, "dave", 3, H(-1), "dv");
  const got = await s.claim(20, 8e6, "claimfair01", 3600, t0, FAR);
  const by = (h) => got.filter((f) => f.handle === h).length;
  assert.equal(by("carol"), 1, JSON.stringify(got.map((f) => f.handle)));
  assert.equal(by("dave"), 3);
  // the rest of the claim is the bulk handle's (nobody else waits: no claim goes short)
  assert.equal(got.length, 20);
  // in turns, oldest first within a turn: bulky's oldest goes first (it has waited longest), then carol's and dave's
  assert.equal(got[0].seq, bk[0]);
  // alone in the queue, the bulk handle takes whole claims again (nobody waits)
  await s.report("claimfair01", got.map((f) => ({ seq: f.seq, outcome: "landed", sha: "e".repeat(40) })), t0);
  const next = await s.claim(20, 8e6, "claimfair02", 3600, t0, FAR);
  assert.equal(next.length, 20);
  assert.ok(next.every((f) => f.handle === "bulky"));
  assert.ok(c.concat(d).every((q) => db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state === "landed"));
  // two bulk handles: an equal split, so the claim still fills (CLAIM_SHARE alone would leave half of it empty)
  keysOf.other2 = OTHER.pub;
  await bulk(db, s, "other2", 40, H(-4), "o2");
  await s.report("claimfair02", next.map((f) => ({ seq: f.seq, outcome: "landed", sha: "e".repeat(40) })), t0);
  const two = await s.claim(40, 8e6, "claimfair03", 3600, t0, FAR);
  assert.equal(two.length, 40);
  assert.deepEqual([two.filter((f) => f.handle === "bulky").length, two.filter((f) => f.handle === "other2").length], [20, 20]);
});

test("the queue: waste rate, a handle whose Lean/lint errors are over 90% of 50 decided files in 7 days goes to the back for 72 hours", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000);
  for (const h of ["mallory", "erin"]) keysOf[h] = OTHER.pub;
  // which rejections are the submitter's waste
  for (const r of ["does not compile", "compiler reported errors", "uses forbidden axioms: sorryAx",
    "lint: forbidden: 'native_decide'", "lint: no double-quote characters (string literals) allowed; x has no Lean statement yet: send statements/x.lean first (it must be reviewed and merged)",
    // the file's text cannot fake an exempt error: an attribute quoting one is still two errors
    "lint: attribute @[x; must contain exactly one `theorem OMA.solution : P := ...`] not allowed (only @[simp], @[local simp])",
    "lint: must contain exactly one `theorem OMA.solution : P := ...` or `theorem OMA.disproof : ¬ (P) := ...`, and no other mention of them; forbidden: 'sorry'",
    // a missing or duplicate theorem gives the same message as a changed statement: counted
    "lint: must contain exactly one `theorem OMA.solution : P := ...` or `theorem OMA.disproof : ¬ (P) := ...`, and no other mention of them"])
    assert.ok(isWaste(r), r);
  for (const r of ["timeout: over 30 minutes", "does not compile (exit 137)", "no axiom report for OMA.solution", "", "already proved: proofs/x.lean is on main. A new proof ...",
    "not a submission path", "lint: x has no Lean statement yet: send statements/x.lean first (it must be reviewed and merged)",
    "lint: a step needs its reduction merged first: wait for reductions/x.R1.lean on main before filing proofs/x.R1.H1.lean; forbidden: 'sorry'",
    "lint: unknown problem or step id x.R9",
    // cut off at the batch job's 300 characters
    `lint: ${"x".repeat(200)} has no Lean statement yet: send statements/${"x".repeat(80)}`,
    "filed early: received before its prerequisite statements/x.lean was on main; send it again now that it is",
    "already on main", "already on main: proofs/x.lean (someone else's was merged first); take another problem",
    `the checks failed ${MAX_ATTEMPTS} times: checker produced no verdict (exit 137)`, "x (kept since 2026-12-01T00:00:00Z, not landed within 96 hours: rejected, so it holds no place; send it again)"])
    assert.ok(!isWaste(r), r);
  // mallory: 60 files; 4 land, 6 are "already on main" (races: not counted), 50 fail lint: 46 wasted of 50 decided (92%)
  const m = await bulk(db, s, "mallory", 60, H(-10).toISOString(), "ml");
  const got = await s.claim(100, 8e6, "claimwaste1", 3600, H(-9), FAR);
  assert.equal(got.length, 60);
  const verdict = (q, i) => i < 4 ? { seq: q, outcome: "landed", sha: "e".repeat(40) } : i < 10 ? { seq: q, outcome: "rejected", reason: "already on main" }
    : { seq: q, outcome: "rejected", reason: "compiler reported errors" };
  // the first 49 decisions: no penalty yet (under WASTE_MIN_DECIDED decided)
  await s.report("claimwaste1", m.slice(0, 52).map(verdict), H(-9));
  let w = await s.waste("Mallory", H(-9));
  assert.deepEqual([w.decided, w.wasted, w.deprioritized], [46, 42, false]);
  // a retried report (even at the same instant), or a file twice in one report, counts nothing twice
  await s.report("claimwaste1", m.slice(0, 52).map(verdict), H(-9));
  await s.report("claimwaste1", [verdict(m[20], 20), verdict(m[20], 20)], H(-9));
  assert.equal((await s.waste("mallory", H(-9))).decided, 46);
  await s.report("claimwaste1", m.slice(52).map((q, i) => verdict(q, 52 + i)), H(-9));
  w = await s.waste("mallory", H(-9));
  assert.equal(w.deprioritized, true);
  assert.equal(w.until, H(-9 + WASTE_PENALTY_HOURS).toISOString());
  // (penalized at its 50th decided file, 46 wasted; the next window counts only the hours after the penalty's: the 4
  // decided after it in the same hour are not counted, so a renewal needs WASTE_MIN_DECIDED new decisions)
  assert.deepEqual(w.penalty, { rate: 46 / WASTE_MIN_DECIDED, decided: 50, wasted: 46 });
  assert.deepEqual([w.decided, w.wasted], [0, 0], JSON.stringify(w));
  // the handle sees it on its submissions
  assert.equal((await s.submission(db.prepare("SELECT submission FROM sub_receipts WHERE seq = ?").get(m[0]).submission)).waste.deprioritized, true);
  // mallory's next files (older) wait behind erin's (newer), even as the oldest fresh submission that has waited long
  const m2 = await bulk(db, s, "mallory", 3, H(-8).toISOString(), "mm");
  const e = await bulk(db, s, "erin", 2, H(-1).toISOString(), "er");
  const c1 = await s.claim(2, 8e6, "claimwaste2", 3600, t0, FAR);
  assert.deepEqual(c1.map((f) => f.seq), e);
  // with nobody else waiting, a penalized handle is still served (back of the queue, not banned)
  const c2 = await s.claim(10, 8e6, "claimwaste3", 3600, t0, FAR);
  assert.deepEqual(c2.map((f) => f.seq), m2);
  await s.report("claimwaste3", c2.map((f) => ({ seq: f.seq, outcome: "defer", retryAt: t0.toISOString(), reason: "later" })), t0);
  // after WASTE_PENALTY_HOURS, mallory's oldest files go first again
  const e2 = await bulk(db, s, "erin", 1, H(-1).toISOString(), "e2");
  const after = H(-9 + WASTE_PENALTY_HOURS + 1);
  assert.equal((await s.waste("mallory", after)).deprioritized, false);
  const c3 = await s.claim(1, 8e6, "claimwaste4", 3600, after, FAR);
  assert.deepEqual(c3.map((f) => f.seq), [m2[0]]);
  // a window older than WASTE_WINDOW_DAYS starts afresh
  await s.report("claimwaste4", [{ seq: m2[0], outcome: "rejected", reason: "does not compile" }], after);
  const late = new Date(after.getTime() + (WASTE_WINDOW_DAYS + 1) * 86400_000);
  const c4 = await s.claim(10, 8e6, "claimwaste5", 3600, late, FAR);
  await s.report("claimwaste5", c4.filter((f) => f.handle === "mallory").map((f) => ({ seq: f.seq, outcome: "rejected", reason: "does not compile" })), late);
  w = await s.waste("mallory", late);
  assert.deepEqual([w.decided, w.wasted], [2, 2], "a rolling window: decisions older than WASTE_WINDOW_DAYS no longer count");
  assert.ok(e2.length === 1);
});

test("the queue: waste rate, a landing never starts a penalty; with only penalized handles waiting, the refused share holds", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000);
  for (const h of ["zed", "pa", "pb"]) keysOf[h] = OTHER.pub;
  const z = await bulk(db, s, "zed", 51, H(-3).toISOString(), "zd");
  await s.claim(100, 8e6, "claimzed1", 3600, H(-2), FAR);
  await s.report("claimzed1", z.slice(0, 49).map((q) => ({ seq: q, outcome: "rejected", reason: "does not compile" })), H(-2));
  await s.report("claimzed1", [{ seq: z[49], outcome: "landed", sha: "e".repeat(40) }], H(-2));
  assert.equal((await s.waste("zed", H(-2))).deprioritized, false, "the 50th decision is a landing: no penalty");
  await s.report("claimzed1", [{ seq: z[50], outcome: "rejected", reason: "does not compile" }], H(-2));
  assert.equal((await s.waste("zed", H(-2))).deprioritized, true);
  // renewed while it holds (50 more wasted, in a later hour): the pause's start (paused_since) stays the run's first
  const z2 = await bulk(db, s, "zed", 50, H(-3).toISOString(), "zz");
  await s.claim(100, 8e6, "claimzed2", 3600, H(-1), FAR);
  await s.report("claimzed2", z2.map((q) => ({ seq: q, outcome: "rejected", reason: "does not compile" })), H(-1));
  const zw = db.prepare("SELECT penalized_at, until FROM sub_waste WHERE handle = 'zed'").get();
  assert.deepEqual([zw.penalized_at, zw.until], [H(-1).toISOString(), H(-1 + WASTE_PENALTY_HOURS).toISOString()]);
  assert.deepEqual(db.prepare("SELECT since, until FROM sub_waste_runs WHERE handle = 'zed'").all().map((x) => [x.since, x.until]),
    [[H(-2).toISOString(), H(-1 + WASTE_PENALTY_HOURS).toISOString()]], "one run, extended");
  // pa (clean files) and pb (refused files: kept lately), both penalized, nobody else waiting: pb takes at most the
  // refused share (CLAIM_SHARE) while pa's clean files wait
  const pa = await bulk(db, s, "pa", 100, H(-1).toISOString(), "pa"), pb = await bulk(db, s, "pb", 100, H(-1).toISOString(), "pb");
  for (const q of pb) db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, 0, ?, ?, 1, ?)").run(q, t0.toISOString(), t0.toISOString(), t0.toISOString());
  for (const h of ["pa", "pb"]) db.prepare("INSERT INTO sub_waste (handle, until, rate, decided, wasted, penalized_at) VALUES (?, ?, 1, 50, 50, ?)").run(h, H(72).toISOString(), t0.toISOString());
  const got = await s.claim(100, 8e6, "claimpen1", 3600, t0, FAR);
  const b = got.filter((f) => f.handle === "pb").length;
  assert.ok(b <= 25, `pb took ${b}`);
  assert.ok(got.filter((f) => f.handle === "pa").length >= 50);
  assert.ok(pa.length === 100);
});

test("the queue: the keep backstop's clock stops while a handle is deprioritized (Guillaume's review of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000);
  keysOf.kp = OTHER.pub;
  const before = H(-101).toISOString();   // the claims' cut-off: they never take kp's receipts, only run the backstop
  const kept = async (tag, firstKeep) => {
    const [q] = await bulk(db, s, "kp", 1, H(-100).toISOString(), tag);
    db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, 0, ?, ?, 1, ?)").run(q, H(firstKeep).toISOString(), H(firstKeep).toISOString(), H(firstKeep).toISOString());
    return () => db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state;
  };
  const run = (since, until) => db.prepare("INSERT INTO sub_waste_runs (handle, since, until) VALUES ('kp', ?, ?)").run(H(since).toISOString(), H(until).toISOString());
  const at = async (h, checks) => {
    await s.claim(10, 8e6, `claimkp${h}`, 3600, H(h), before);
    for (const [st, want, what] of checks) assert.equal(st(), want, `${what} at +${h} h`);
  };
  // a: first keep at -90 (backstop +6), one run 0..72: paused 72 h, ends at +78
  // b: first keep at +30 (backstop +126), runs 0..72 and 100..172 (a second run after a gap): paused 42 + 72, ends at +240
  // c: first keep at +180, after both runs: no pause, ends at +276
  const a = await kept("ka", -90), b = await kept("kb", 30), c = await kept("kc", 180);
  run(0, 72); run(100, 172);
  await at(7, [[a, "queued", "a"]]);
  await at(77, [[a, "queued", "a"]]);
  await at(79, [[a, "rejected", "a"], [b, "queued", "b"]]);
  await at(239, [[b, "queued", "b"], [c, "queued", "c"]]);
  await at(241, [[b, "rejected", "b"], [c, "queued", "c"]]);
  await at(277, [[c, "rejected", "c"]]);
  assert.equal(KEEP_MAX_HOURS, 96);
});

test("the queue: a penalized handle's overdue starved submission is in the claim window however many others wait (Metavert's review of #202397, P1)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  for (const h of ["p1a", "p1b", "pz"]) keysOf[h] = OTHER.pub;
  await bulk(db, s, "p1a", 110, H(-5), "pa");
  await bulk(db, s, "p1b", 110, H(-5), "pb");
  const [z] = await bulk(db, s, "pz", 1, H(-60), "pz");
  // (refused lately too: its latest keep 3 h ago, so it sorts with the refused, after 220 clean ones)
  db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, 1, ?, ?, 1, ?)").run(z, H(-50), H(-3), H(-50));
  db.prepare("INSERT INTO sub_waste (handle, until, rate, decided, wasted, penalized_at) VALUES ('pz', ?, 1, 50, 50, ?)").run(H(40), H(-32));
  const got = await s.claim(10, 8e6, "claimp1", 3600, t0, FAR);
  // the guard takes it (220 others wait, over the 200 window: before, it was sorted out of the window)
  assert.ok(got.some((f) => f.seq === z), JSON.stringify(got.map((f) => f.handle)));
  // not overdue yet (first keep 30 h ago): it waits at the back
  const [y] = await bulk(db, s, "pz", 1, H(-60), "py");
  db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, 1, ?, ?, 1, ?)").run(y, H(-30), H(-30), H(-30));
  const next = await s.claim(10, 8e6, "claimp2", 3600, new Date(H(2)), FAR);
  assert.ok(next.every((f) => f.handle !== "pz"));
});

test("the queue: in turns, a submission over the claim's bytes is passed over, not the end of the claim (Metavert's review of #202397, P2)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  for (const h of ["p2a", "p2b", "p2c"]) keysOf[h] = OTHER.pub;
  const a = await bulk(db, s, "p2a", 12, H(-9), "qa");
  const [big] = await bulk(db, s, "p2b", 1, H(-8), "qb");
  db.prepare("UPDATE sub_blobs SET size = 5000000 WHERE sha256 = (SELECT sha256 FROM sub_receipts WHERE seq = ?)").run(big);
  const c = await bulk(db, s, "p2c", 48, H(-7), "qc");
  const got = await s.claim(60, 1e6, "claimp2a", 3600, t0, FAR);
  const by = (h) => got.filter((f) => f.handle === h).length;
  // the big one does not fit: the 48 small ones after it are still taken
  assert.deepEqual([by("p2a"), by("p2b"), by("p2c")], [a.length, 0, c.length]);
});

test("the queue: overdue starved submissions of a penalized handle never take its place at the back (round 9 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  for (const h of ["r9p", "r9n"]) keysOf[h] = OTHER.pub;
  const pz = await bulk(db, s, "r9p", 200, H(-60), "rp");
  for (const q of pz) db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, 1, ?, ?, 1, ?)").run(q, H(-50), H(-30), H(-50));
  db.prepare("INSERT INTO sub_waste (handle, until, rate, decided, wasted, penalized_at) VALUES ('r9p', ?, 1, 50, 50, ?)").run(H(40), H(-32));
  const [nq] = await bulk(db, s, "r9n", 1, H(-5), "rn");
  db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, 1, ?, ?, 1, ?)").run(nq, H(-3), H(-3), H(-3));
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('starved_at', ?)").run(t0.toISOString());   // the guard's slot spent
  // the other handle's refused submission is in the window and taken (before: 200 overdue penalized rows sorted ahead
  // of it filled the window, so nobody else seemed to wait and the penalized handle took whole claims); once nobody
  // else waits, the penalized handle is served as usual
  const got = await s.claim(20, 8e6, "claimr9a", 3600, t0, FAR);
  assert.ok(got.some((f) => f.seq === nq), JSON.stringify(got.map((f) => f.handle)));
});

test("the queue: the shares count only what can still be taken: a lone or over-the-refused-share submission leaves no claim short (round 9 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  for (const h of ["r9a", "r9b", "r9c", "r9d", "r9e"]) keysOf[h] = OTHER.pub;
  // a clean handle and a refused one (kept 3 h ago): the refused share stops the refused at 25, the clean one fills the rest
  const pa = await bulk(db, s, "r9a", 100, H(-9), "ra");
  const pb = await bulk(db, s, "r9b", 100, H(-9), "rb");
  for (const q of pb) db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, 1, ?, ?, 1, ?)").run(q, H(-3), H(-3), H(-3));
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('starved_at', ?)").run(t0.toISOString());   // no guard turn
  const got = await s.claim(100, 8e6, "claimr9b", 3600, t0, FAR);
  assert.deepEqual([got.filter((f) => f.handle === "r9a").length, got.filter((f) => f.handle === "r9b").length], [75, 25]);
  await s.report("claimr9b", got.map((f) => ({ seq: f.seq, outcome: "landed", sha: "e".repeat(40) })), t0);
  db.exec("DELETE FROM sub_queue WHERE state = 'queued'");
  // a submission claimed alone (lapsed LAPSES_ALONE times), not first: passed over, and its handle holds no share
  const c = await bulk(db, s, "r9c", 12, H(-8), "rc");
  const [d] = await bulk(db, s, "r9d", 1, H(-7), "rd");
  db.prepare("INSERT INTO sub_lapses (seq, n, last_at) VALUES (?, ?, ?)").run(d, LAPSES_ALONE, H(-6));
  const e = await bulk(db, s, "r9e", 48, H(-6), "re");
  const two = await s.claim(60, 8e6, "claimr9c", 3600, t0, FAR);
  const by = (h) => two.filter((f) => f.handle === h).length;
  assert.deepEqual([by("r9c"), by("r9d"), by("r9e")], [c.length, 0, e.length]);
});

test("the queue: a share cap below the others' submissions leaves no claim mostly empty: a fill round gives the room left (round 10 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const multi = async (s, handle, k, tag, at) => {
    const files = {};
    for (let j = 0; j < k; j++) files[`statements/${tag}${j}.lean`] = `${tag} ${j}`;
    const t = await acceptSubmission(s, lookup, await body(handle, files, OTHER.key), at, { live: true });
    assert.ok(t.ok, JSON.stringify(t));
  };
  for (const h of ["f1a", "f1b", "f1c", "f1d"]) keysOf[h] = OTHER.pub;
  {
    // Codex: n = 60, one handle's 260 older one-file submissions, two fresh 21-file ones (not "first" yet): the cap (20) holds
    // the bulk handle and is under the others' submissions; before, the claim stopped at 20
    const db = new sqlite.DatabaseSync(":memory:");
    const s = new D1SubmitStore(d1(db));
    const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
    await bulk(db, s, "f1a", 260, H(-9), "fa");
    await multi(s, "f1b", 21, "fb", new Date(t0.getTime() - 600_000));
    await multi(s, "f1c", 21, "fc", new Date(t0.getTime() - 600_000));
    const got = await s.claim(60, 8e6, "claimf1a", 3600, t0, FAR);
    assert.equal(got.length, 60, JSON.stringify(got.map((f) => f.handle)));
    assert.ok(got.some((f) => f.handle === "f1b"));
  }
  {
    // Antigravity: n = 100, 100 one-file submissions and three fresh 26-file ones (cap 25): 100, not 25
    const db = new sqlite.DatabaseSync(":memory:");
    const s = new D1SubmitStore(d1(db));
    const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
    await bulk(db, s, "f1a", 100, H(-9), "ga");
    for (const h of ["f1b", "f1c", "f1d"]) await multi(s, h, 26, `g${h}`, new Date(t0.getTime() - 600_000));
    const got = await s.claim(100, 8e6, "claimf1b", 3600, t0, FAR);
    assert.equal(got.length, 100, JSON.stringify(got.map((f) => f.handle)));
  }
  {
    // round 11: the fill round only once the cap took nothing; a round that took something recounts the shares (a
    // handle of 35-file submissions does not take 70 when the one-file handles left can fill the claim)
    const db = new sqlite.DatabaseSync(":memory:");
    const s = new D1SubmitStore(d1(db));
    const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
    for (const h of ["f2c", "f2d", "f2e"]) keysOf[h] = OTHER.pub;
    for (let j = 0; j < 4; j++) await multi(s, "f1a", 35, `h${j}x`, new Date(t0.getTime() - 600_000));
    await bulk(db, s, "f1b", 100, H(-9), "hb");
    for (const h of ["f2c", "f2d", "f2e"]) await bulk(db, s, h, 1, H(-9), `h${h}`);
    const got = await s.claim(100, 8e6, "claimf1c", 3600, t0, FAR);
    const by = (h) => got.filter((f) => f.handle === h).length;
    assert.deepEqual([by("f1a"), by("f1b"), by("f2c") + by("f2d") + by("f2e")], [35, 62, 3]);
    // (a handle's own submissions in filing order: its oldest is the one taken)
    assert.ok(got.some((f) => f.path === "statements/h0x0.lean"), JSON.stringify(got.filter((f) => f.handle === "f1a").map((f) => f.path).slice(0, 2)));
  }
});

test("the queue: a penalty committed between the backstop's read and its write moves the deadline back (round 12 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const base = d1(db), hook = { at: null };
  const tagged = (st, sql) => ({ ...st, _sql: sql, bind: (...a) => tagged(st.bind(...a), sql) });
  const s = new D1SubmitStore({
    prepare: (sql) => tagged(base.prepare(sql), sql),
    async batch(stmts) {   // (the race: the penalty's run commits just before the rejection's batch)
      if (hook.at && stmts.some((x) => /SET state = 'rejected'/.test(x._sql))) { hook.at(); hook.at = null; }
      return base.batch(stmts);
    },
  });
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  keysOf.rc12 = OTHER.pub;
  const run = () => db.prepare("INSERT OR IGNORE INTO sub_waste_runs (handle, since, until) VALUES ('rc12', ?, ?)").run(H(-2), H(70));
  // the claim's sweep (expireKept): first keep 97 h ago (deadline 1 h ago); a run that began 2 h ago commits meanwhile
  const [a] = await bulk(db, s, "rc12", 1, H(-120), "rca");
  db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, 1, ?, ?, 1, ?)").run(a, H(-97), H(-97), H(-97));
  hook.at = run;
  await s.claim(10, 8e6, "claimrc12a", 3600, t0, H(-130));   // (the cut-off before it: the sweep only)
  assert.equal(hook.at, null, "the sweep's rejection was reached");
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(a).state, "queued");
  // the report's deferral past the backstop (overKept): the same race, the deferral kept
  const got = await s.claim(10, 8e6, "claimrc12b", 3600, t0, FAR);
  assert.deepEqual(got.map((f) => f.seq), [a]);
  db.exec("DELETE FROM sub_waste_runs");   // (as if not committed yet when the report reads the backstop)
  hook.at = run;
  // (two reports of it at once, a retried request: neither ends it; the second try's count goes with the deferral)
  const deferral = { seq: a, outcome: "defer", reason: "second try: over its time limit", retryAt: H(1), slow: true };
  const [[rep], [rep2]] = await Promise.all([s.report("claimrc12b", [deferral], t0), s.report("claimrc12b", [deferral], t0)]);
  assert.equal(hook.at, null, "the report's rejection was reached");
  assert.ok((rep.ok || rep2.ok) && !rep.rejected && !rep2.rejected, JSON.stringify([rep, rep2]));
  const row = db.prepare("SELECT state, reason FROM sub_queue WHERE seq = ?").get(a);
  assert.deepEqual([row.state, row.reason], ["queued", "second try: over its time limit"]);
  assert.equal(db.prepare("SELECT n FROM sub_slow WHERE seq = ?").get(a).n, 1);
  // with no penalty, the backstop ends it
  db.exec("DELETE FROM sub_waste_runs");
  await s.claim(10, 8e6, "claimrc12c", 3600, new Date(H(2)), H(-130));
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(a).state, "rejected");
  // the other keep limits are not paused: KEEP_MAX refusals alone end it even while the handle is deprioritized
  const [b] = await bulk(db, s, "rc12", 1, H(-120), "rcb");
  db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, ?, ?, ?, 1, ?)").run(b, KEEP_MAX - 1, H(-1), H(-1), H(-1));
  db.prepare("INSERT OR IGNORE INTO sub_waste_runs (handle, since, until) VALUES ('rc12', ?, ?)").run(H(-2), H(70));
  const gb = await s.claim(10, 8e6, "claimrc12d", 3600, new Date(H(2)), FAR);
  assert.deepEqual(gb.map((f) => f.seq), [b]);
  const [rb] = await s.report("claimrc12d", [{ seq: b, outcome: "defer", reason: "refused", keep: "count", retryAt: H(3) }], new Date(H(2)));
  assert.ok(rb.ok && /refused with this file alone/.test(rb.rejected ?? ""), JSON.stringify(rb));
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(b).state, "rejected");
});

test("the queue: fresh submissions each over the claim's size are not stuck behind each other's share (round 12 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  for (const h of ["ov1", "ov2"]) {
    keysOf[h] = OTHER.pub;
    const files = {};
    for (let j = 0; j < 25; j++) files[`statements/${h}x${j}.lean`] = `${h} ${j}`;
    assert.ok((await acceptSubmission(s, lookup, await body(h, files, OTHER.key), new Date(t0.getTime() - 600_000), { live: true })).ok);
  }
  // n = 20: each 25-file submission is over the claim (the door allows them); one is taken (the first in a claim), not none
  const got = await s.claim(20, 8e6, "claimov", 3600, t0, FAR);
  assert.equal(got.length, 25);
  assert.equal(new Set(got.map((f) => f.handle)).size, 1);
});

test("the queue: a later round's window holds only what can still fit (round 14 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  keysOf.wsa = OTHER.pub;
  const a = await bulk(db, s, "wsa", 200, H(-9), "wa");
  for (let j = 0; j < 24; j++) {
    keysOf[`wsb${j}`] = OTHER.pub;
    const b = await bulk(db, s, `wsb${j}`, 8, H(-5), `wb${j}x`);
    db.prepare("UPDATE sub_blobs SET size = 1500000 WHERE sha256 = (SELECT sha256 FROM sub_receipts WHERE seq = ?)").run(b[0]);
  }
  // 1 MB a claim: every other handle's file is over it; before, each round's window was 8 of wsa's and 192 of those
  const got = await s.claim(60, 1e6, "claimws", 3600, t0, FAR);
  assert.equal(got.length, 60);
  assert.ok(got.every((f) => f.handle === "wsa"));
  assert.ok(a.length >= 60);
});

test("the queue: a penalized handle stays at the back while another handle's submission waits, even one that no longer fits (round 15 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  for (const h of ["pqa", "pqb", "pqm"]) keysOf[h] = OTHER.pub;
  await bulk(db, s, "pqa", 1, H(-9), "qa");
  const files = {};
  for (let j = 0; j < 100; j++) files[`statements/qb${j}.lean`] = `qb ${j}`;
  assert.ok((await acceptSubmission(s, lookup, await body("pqb", files, OTHER.key), new Date(t0.getTime() - 600_000), { live: true })).ok);
  await bulk(db, s, "pqm", 99, H(-8), "qm");
  db.prepare("INSERT INTO sub_waste (handle, until, rate, decided, wasted, penalized_at) VALUES ('pqm', ?, 1, 50, 50, ?)").run(H(40), H(-32));
  const got = await s.claim(100, 8e6, "claimpq", 3600, t0, FAR);
  assert.equal(got.filter((f) => f.handle === "pqm").length, 0, JSON.stringify(got.map((f) => f.handle)));
});

test("the queue: submissions over the author share do not fill every round's window (round 15 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  keysOf.oca = OTHER.pub;
  await bulk(db, s, "oca", 120, H(-9), "oa");
  for (let i = 0; i < 99; i++) {
    keysOf[`ocb${i}`] = OTHER.pub;
    for (let k = 0; k < 2; k++) {
      const files = {};
      for (let j = 0; j < 26; j++) files[`statements/ob${i}y${k}z${j}.lean`] = `ob ${i} ${k} ${j}`;
      assert.ok((await acceptSubmission(s, lookup, await body(`ocb${i}`, files, OTHER.key), new Date(t0.getTime() - 600_000), { live: true })).ok);
    }
  }
  const got = await s.claim(100, 8e6, "claimoc", 3600, t0, FAR);
  assert.ok(got.length >= 90, String(got.length));   // (before: 12)
  assert.ok(got.filter((f) => f.handle === "oca").length >= 25, "the small handle gets its share");
});

test("the queue: shares recounted every round, a handle's first submission may go over its share, one fill round when the shares hold everything back (round 16 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  // [handle, submission sizes (files)] in filing order, all fresh (not "first" yet), n = 100: the files claimed
  const cases = [
    [[["a", [20, 35]], ["b", [1]], ["c", [1]], ["d", [1]]], 58],
    [[["a", [26, 26]], ["b", [26, 26]]], 78],
    [[["a", [1, 25]], ["b", [1, 25]], ["c", [1, 25]], ["d", [1, 25]]], 79],
    [[["a", [13, 13]], ["b", [13, 13]], ["c", [13, 13]], ["d", [13, 13]]], 91],
    [[["a", [30, 30]], ["b", [30, 30]]], 90],
    [[["a", [1, 30]], ["b", [1]], ["c", [1]], ["d", [1]]], 34],
    [[["a", [15, 30]], ["b", [15, 30]], ["c", [1]], ["d", [1]]], 92],
  ];
  let i = 0;
  for (const [subs, want] of cases) {
    const db = new sqlite.DatabaseSync(":memory:");
    const s = new D1SubmitStore(d1(db));
    const t0 = new Date();
    i++;
    for (const [h, sizes] of subs) {
      keysOf[`r16${h}`] = OTHER.pub;
      for (let k = 0; k < sizes.length; k++) {
        const files = {};
        for (let j = 0; j < sizes[k]; j++) files[`statements/r16c${i}${h}${k}x${j}.lean`] = `${i} ${h} ${k} ${j}`;
        assert.ok((await acceptSubmission(s, lookup, await body(`r16${h}`, files, OTHER.key), new Date(t0.getTime() - 600_000), { live: true })).ok);
      }
    }
    const got = await s.claim(100, 8e6, `claimr16x${i}`, 3600, t0, FAR);
    assert.equal(got.length, want, JSON.stringify(subs));
  }
});

test("the queue: fresh large submissions never take the shares of handles with small ones waiting (round 17 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  for (const h of ["bka", "bkb", "bkc", "bkd", "bkz"]) keysOf[h] = OTHER.pub;
  await bulk(db, s, "bka", 50, H(-9), "ka");
  for (let k = 0; k < 5; k++) {
    const files = {};
    for (let j = 0; j < 99; j++) files[`statements/kz${k}y${j}.lean`] = `kz ${k} ${j}`;
    assert.ok((await acceptSubmission(s, lookup, await body("bkz", files, OTHER.key), new Date(t0.getTime() - 600_000), { live: true })).ok);
  }
  for (const h of ["bkb", "bkc", "bkd"]) await bulk(db, s, h, 50, H(-8), `k${h}`);
  const got = await s.claim(100, 8e6, "claimbk", 3600, t0, FAR);
  const by = (h) => got.filter((f) => f.handle === h).length;
  assert.deepEqual(["bka", "bkb", "bkc", "bkd", "bkz"].map(by), [25, 25, 25, 25, 0]);
});

test("the queue: many handles each with a small file and larger ones over the share still fill the claim within its rounds (round 17 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  keysOf.mho = OTHER.pub;
  await bulk(db, s, "mho", 100, H(-9), "mo");
  for (let i = 0; i < 33; i++) {
    keysOf[`mh${i}`] = OTHER.pub;
    await bulk(db, s, `mh${i}`, 1, H(-8), `mh${i}s`);
    for (let k = 0; k < 6; k++) {
      const files = {};
      for (let j = 0; j < 25; j++) files[`statements/mh${i}y${k}z${j}.lean`] = `mh ${i} ${k} ${j}`;
      assert.ok((await acceptSubmission(s, lookup, await body(`mh${i}`, files, OTHER.key), new Date(t0.getTime() - 600_000), { live: true })).ok);
    }
  }
  const got = await s.claim(100, 8e6, "claimmh", 3600, t0, FAR);
  assert.ok(got.length >= 95, String(got.length));
  assert.ok(got.filter((f) => f.handle === "mho").length >= 25, "the small handle gets its share");
});

test("the queue: room is given past the shares only after they are recounted, so a fresh large submission never takes a waiting small handle's share (round 18 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const run = async (setup, n) => {
    const db = new sqlite.DatabaseSync(":memory:");
    const s = new D1SubmitStore(d1(db));
    const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
    let i = 0;
    for (const [h, k, size, fresh] of setup) {
      keysOf[`r18${h}`] = OTHER.pub;
      if (!fresh) { await bulk(db, s, `r18${h}`, k, H(-9), `r18${h}q`); continue; }
      for (let x = 0; x < k; x++) {
        const files = {};
        for (let j = 0; j < size; j++) files[`statements/r18${h}y${x}z${j}.lean`] = `${h} ${x} ${j} ${i++}`;
        assert.ok((await acceptSubmission(s, lookup, await body(`r18${h}`, files, OTHER.key), new Date(t0.getTime() - 600_000), { live: true })).ok);
      }
    }
    const got = await s.claim(n, 8e6, `claimr18${Math.random()}`, 3600, t0, FAR);
    return (h) => got.filter((f) => f.handle === `r18${h}`).length;
  };
  // [handle, submissions, files each, fresh]
  let by = await run([["a", 25, 1], ["b", 25, 1], ["c", 25, 1], ["d", 25, 1], ...Array.from({ length: 16 }, (_, j) => [`z${j}`, 10, 60, true])], 100);
  assert.deepEqual(["a", "b", "c", "d", "z0"].map(by), [25, 25, 25, 25, 0]);
  by = await run([["al", 100, 1], ["big", 1, 70, true], ["c", 1, 1], ["d", 1, 1], ["e", 1, 1]], 100);
  assert.deepEqual(["al", "big"].map(by), [97, 0]);
  by = await run([["al", 50, 1], ["bo", 50, 1], ["ca", 1, 1], ["big", 1, 48, true]], 100);
  assert.equal(by("big"), 0);
});

test("the queue: the over-share sort never takes an aged submission's first turn, nor lets refused work past the refused share (round 19 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  let db0;
  const mk = () => { const db = new sqlite.DatabaseSync(":memory:"); db0 = db; return { db, s: new D1SubmitStore(d1(db)) }; };
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  const big = async (s, h, k, at, tag) => {
    keysOf[h] = OTHER.pub;
    const files = {};
    for (let j = 0; j < k; j++) files[`statements/${tag}${j}.lean`] = `${tag} ${j}`;
    const r = await acceptSubmission(s, lookup, await body(h, files, OTHER.key), new Date(t0.getTime() - 60_000), { live: true });
    assert.ok(r.ok, JSON.stringify(r));
    const seqs = r.receipts.map((x) => x.seq), when = new Date(at).toISOString();
    db0.prepare(`UPDATE sub_receipts SET received_at = ? WHERE seq IN (${seqs.join(",")})`).run(when);
    db0.prepare("UPDATE sub_submissions SET received_at = ? WHERE id = (SELECT submission FROM sub_receipts WHERE seq = ?)").run(when, seqs[0]);
    return seqs;
  };
  const refuse = (db, seqs) => { for (const q of seqs) db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, 1, ?, ?, 1, ?)").run(q, H(-1), H(-1), H(-1)); };
  {
    // an old (3 h), never kept 100-file submission and 200 newer one-file ones: it goes first, whole
    const { db, s } = mk();
    const a = await big(s, "r19a", 100, H(-3), "r19a");
    keysOf.r19b = OTHER.pub;
    await bulk(db, s, "r19b", 200, H(-1), "r19b");
    const got = await s.claim(100, 8e6, "claimr19a", 3600, t0, FAR);
    assert.deepEqual(got.map((f) => f.seq), a);
  }
  {
    // the same with 51 files, 10 h old, and 100 one-file ones a minute old
    const { db, s } = mk();
    await big(s, "r19c", 51, H(-10), "r19c");
    keysOf.r19d = OTHER.pub;
    await bulk(db, s, "r19d", 100, new Date(t0.getTime() - 60_000).toISOString(), "r19d");
    const got = await s.claim(100, 8e6, "claimr19b", 3600, t0, FAR);
    assert.equal(got.filter((f) => f.handle === "r19c").length, 51);
  }
  {
    // refused one-file work (kept an hour ago) and a fresh clean 60-file submission: the refused stay within their share
    const { db, s } = mk();
    keysOf.r19r = OTHER.pub;
    refuse(db, await bulk(db, s, "r19r", 200, H(-5), "r19r"));
    await big(s, "r19e", 60, t0.getTime() - 600_000, "r19e");
    const got = await s.claim(100, 8e6, "claimr19c", 3600, t0, FAR);
    // (25 while the clean one waits; once it is taken, nothing clean waits and the refused fill the room left)
    assert.deepEqual([got.filter((f) => f.handle === "r19r").length, got.filter((f) => f.handle === "r19e").length], [40, 60]);
  }
  {
    // two clean handles and two refused ones: the refused, together, at most their share
    const { db, s } = mk();
    for (const h of ["r19f", "r19g", "r19h", "r19i"]) keysOf[h] = OTHER.pub;
    await bulk(db, s, "r19f", 100, H(-5), "r19f");
    await bulk(db, s, "r19g", 100, H(-5), "r19g");
    refuse(db, await bulk(db, s, "r19h", 100, H(-6), "r19h"));
    refuse(db, await bulk(db, s, "r19i", 100, H(-6), "r19i"));
    const got = await s.claim(100, 8e6, "claimr19d", 3600, t0, FAR);
    assert.equal(got.length, 100);
    assert.equal(got.filter((f) => f.handle === "r19h" || f.handle === "r19i").length, 25);
  }
});

test("the queue: starved submissions sort with the rest; the guard reaches them through its own rows, whether its slot is free or not (round 20 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  const mk = () => { const db = new sqlite.DatabaseSync(":memory:"); return { db, s: new D1SubmitStore(d1(db)) }; };
  const multi = async (db, s, h, k, files, at, tag) => {
    keysOf[h] = OTHER.pub;
    const out = [];
    for (let x = 0; x < k; x++) {
      const fs = {};
      for (let j = 0; j < files; j++) fs[`statements/${tag}${x}z${j}.lean`] = `${tag} ${x} ${j}`;
      const r = await acceptSubmission(s, lookup, await body(h, fs, OTHER.key), new Date(t0.getTime() - 60_000), { live: true });
      assert.ok(r.ok);
      const seqs = r.receipts.map((y) => y.seq);
      db.prepare(`UPDATE sub_receipts SET received_at = ? WHERE seq IN (${seqs.join(",")})`).run(at);
      db.prepare("UPDATE sub_submissions SET received_at = ? WHERE id = (SELECT submission FROM sub_receipts WHERE seq = ?)").run(at, seqs[0]);
      out.push(seqs);
    }
    return out;
  };
  const keep = (db, seqs, first, last) => { for (const q of seqs.flat()) db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, 1, ?, ?, 1, ?)").run(q, first, last, first); };
  const spent = (db) => db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('starved_at', ?)").run(new Date(t0.getTime() - 1800_000).toISOString());
  {
    // Codex: n = 20, 200 refused 11-file submissions kept 3 h ago, two fresh clean 25-file ones, the guard's slot spent
    const { db, s } = mk();
    keep(db, await multi(db, s, "r20r", 200, 11, H(-5), "r20r"), H(-3), H(-3));
    await multi(db, s, "r20a", 1, 25, H(-0.2), "r20a");
    await multi(db, s, "r20b", 1, 25, H(-0.2), "r20b");
    spent(db);
    const got = await s.claim(20, 8e6, "claimr20a", 3600, t0, FAR);
    assert.ok(got.length > 0, "a claim is never empty while work it can take waits");
  }
  {
    // Antigravity: one handle's three starved (kept 25 h ago) 26-file submissions and four fresh clean ones, slot spent:
    // the starved handle does not take the whole claim
    const { db, s } = mk();
    keep(db, await multi(db, s, "r20s", 3, 26, H(-30), "r20s"), H(-25), H(-25));
    for (const h of ["r20c", "r20d", "r20e", "r20f"]) await multi(db, s, h, 1, 26, H(-0.2), h);
    spent(db);
    const got = await s.claim(100, 8e6, "claimr20b", 3600, t0, FAR);
    assert.ok(got.filter((f) => f.handle === "r20s").length <= 26, JSON.stringify(got.map((f) => f.handle)));
  }
  {
    // the slot free: a large starved submission (not overdue) behind 250 small ones received after its last keep is reached and goes first
    const { db, s } = mk();
    const [st] = await multi(db, s, "r20t", 1, 60, H(-30), "r20t");
    keep(db, [st], H(-20), H(-20));
    for (let i = 0; i < 5; i++) { keysOf[`r20u${i}`] = OTHER.pub; await bulk(db, s, `r20u${i}`, 50, H(-15), `r20u${i}`); }
    const got = await s.claim(100, 8e6, "claimr20c", 3600, t0, FAR);
    assert.ok(st.every((q) => got.some((f) => f.seq === q)), "the starved submission is claimed");
  }
});

test("the queue: the refused share holds while clean work waits even if it does not fit this claim; one handle alone is not over its own share (round 21 of #202397)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000).toISOString();
  const mk = () => { const db = new sqlite.DatabaseSync(":memory:"); return { db, s: new D1SubmitStore(d1(db)) }; };
  const multi = async (db, s, h, k, files, at, tag) => {
    keysOf[h] = OTHER.pub;
    const out = [];
    for (let x = 0; x < k; x++) {
      const fs = {};
      for (let j = 0; j < files; j++) fs[`statements/${tag}${x}z${j}.lean`] = `${tag} ${x} ${j}`;
      const r = await acceptSubmission(s, lookup, await body(h, fs, OTHER.key), new Date(t0.getTime() - 60_000), { live: true });
      assert.ok(r.ok);
      const seqs = r.receipts.map((y) => y.seq);
      db.prepare(`UPDATE sub_receipts SET received_at = ? WHERE seq IN (${seqs.join(",")})`).run(at);
      db.prepare("UPDATE sub_submissions SET received_at = ? WHERE id = (SELECT submission FROM sub_receipts WHERE seq = ?)").run(at, seqs[0]);
      out.push(seqs);
    }
    return out;
  };
  const keep = (db, seqs, first, last) => { for (const q of seqs.flat()) db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, 1, ?, ?, 1, ?)").run(q, first, last, first); };
  const refused = (got) => got.filter((f) => f.handle.startsWith("r21r")).length;
  {
    // Antigravity (a): 200 refused one-file submissions and one fresh clean 76-file one: refused work keeps to its share
    const { db, s } = mk();
    keysOf.r21ra = OTHER.pub;
    keep(db, await bulk(db, s, "r21ra", 200, H(-5), "r21ra"), H(-1), H(-1));
    await multi(db, s, "r21a", 1, 76, H(-0.2), "r21a");
    const got = await s.claim(100, 8e6, "claimr21a", 3600, t0, FAR);
    assert.ok(refused(got) <= 25, `refused ${refused(got)} of ${got.length}`);
  }
  {
    // Antigravity (b): a clean one-file submission, a clean 100-file one past its 2 hours, 99 refused one-file ones
    const { db, s } = mk();
    await multi(db, s, "r21c", 1, 1, H(-4), "r21c");
    await multi(db, s, "r21b", 1, 100, H(-3), "r21b");
    keysOf.r21rb = OTHER.pub;
    keep(db, await bulk(db, s, "r21rb", 99, H(-5), "r21rb"), H(-1), H(-1));
    const got = await s.claim(100, 8e6, "claimr21b", 3600, t0, FAR);
    assert.ok(refused(got) <= 25, `refused ${refused(got)} of ${got.length}`);
  }
  {
    // Antigravity issue 2: alice alone, an older 25-file submission and a newer one-file one, n = 20: the older goes first
    const { db, s } = mk();
    const [old] = await multi(db, s, "r21al", 1, 25, H(-10 / 60), "r21o");
    await multi(db, s, "r21al", 1, 1, H(-5 / 60), "r21n");
    const got = await s.claim(20, 8e6, "claimr21c", 3600, t0, FAR);
    assert.ok(old.every((q) => got.some((f) => f.seq === q)), JSON.stringify(got.map((f) => f.path)));
  }
});

// --- door storage: what a submission may add is reserved before anything is written; files only with their receipts ----
const count = (db, sql, ...a) => Number(db.prepare(sql).get(...a).n);
const seedHour = (db, handle, n, at = new Date().toISOString()) => {
  for (let i = 0; i < n; i++) db.prepare("INSERT INTO sub_submissions VALUES (?, ?, ?, '', '', '', '', 'ssh-ed25519', 1, 1, 'shadow', '[]')").run(`seed-${handle}-${i}`, handle, at);
};
const keyOf = (h) => (h === "bob" ? OTHER.key : ED.key);
for (const n of [4, 30]) {
  test(`door storage: ${n} requests at once at 59/60 an hour store one submission's files, the others none`, { skip: !sqlite && "node:sqlite unavailable" }, async () => {
    const db = new sqlite.DatabaseSync(":memory:"), s = new D1SubmitStore(d1(db));
    await s.init();
    seedHour(db, "alice", LIMITS.submissionsPerHour - 1);
    const bodies = await Promise.all(Array.from({ length: n }, (_, i) => body("alice", { [`proofs/h${i}.lean`]: `hour ${i}` })));
    const out = await Promise.all(bodies.map((b) => acceptSubmission(s, lookup, b)));
    assert.equal(out.filter((r) => r.ok).length, 1, JSON.stringify(out.map((r) => r.error ?? "ok")));
    assert.ok(out.filter((r) => !r.ok).every((r) => r.status === 429 && r.error === "rate_limited"));
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_blobs"), 1);
    assert.deepEqual(db.prepare("SELECT state, COUNT(*) AS n FROM sub_reserve GROUP BY state").all().map((x) => [x.state, x.n]), [["done", 1]]);
  });
  test(`door storage: ${n} requests at once sharing one nonce (different files) hold one reservation and store one manifest's files`, { skip: !sqlite && "node:sqlite unavailable" }, async () => {
    const db = new sqlite.DatabaseSync(":memory:"), s = new D1SubmitStore(d1(db));
    const nonce = "ab".repeat(16);
    const bodies = await Promise.all(Array.from({ length: n }, (_, i) => body("alice", { [`proofs/n${i}a.lean`]: `n${i}a`, [`proofs/n${i}b.lean`]: `n${i}b` }, ED.key, { nonce })));
    const out = await Promise.all(bodies.map((b) => acceptSubmission(s, lookup, b)));
    const ok = out.filter((r) => r.ok);
    assert.equal(ok.length, 1, JSON.stringify(out.map((r) => r.error ?? "ok")));
    assert.ok(out.filter((r) => !r.ok).every((r) => r.status === 409 && ["in_progress", "replay"].includes(r.error)), JSON.stringify(out));
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_blobs"), 2);
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_blobs b WHERE NOT EXISTS (SELECT 1 FROM sub_receipts r WHERE r.sha256 = b.sha256)"), 0);
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_reserve"), 1);
    // and once it is committed, the others sent again are replays (nothing more stored)
    const again = await Promise.all(bodies.map((b) => acceptSubmission(s, lookup, b)));
    assert.ok(again.every((r) => r.status === 409 && r.error === "replay"));
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_blobs"), 2);
  });
  test(`door storage: ${n} requests at once near the handle's daily bytes store no more than it allows`, { skip: !sqlite && "node:sqlite unavailable" }, async () => {
    const db = new sqlite.DatabaseSync(":memory:"), s = new D1SubmitStore(d1(db));
    await s.init();
    const t0 = new Date();
    db.prepare("INSERT INTO sub_reserve VALUES ('seed', 'x', 'Alice', ?, ?, 'done')").run(t0.toISOString(), LIMITS.bytesPerDay - 10_000);
    // each request: a 2 KB file, its manifest and signature (about 3 KB): three fit
    const bodies = await Promise.all(Array.from({ length: n }, (_, i) => body("alice", { [`proofs/b${i}.lean`]: `${i}`.padEnd(2000, "x") })));
    const out = await Promise.all(bodies.map((b) => acceptSubmission(s, lookup, b, t0)));
    const ok = out.filter((r) => r.ok);
    assert.ok(ok.length >= 1 && ok.length <= 4, JSON.stringify(out.map((r) => r.error ?? "ok")));
    assert.ok(out.filter((r) => !r.ok).every((r) => r.status === 429 && /MB of files a day/.test(r.hint)), JSON.stringify(out));
    assert.ok(count(db, "SELECT SUM(bytes) AS n FROM sub_reserve WHERE handle = 'alice'") <= LIMITS.bytesPerDay);
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_blobs"), ok.length);
    assert.equal(count(db, "SELECT COALESCE(SUM(size), 0) AS n FROM sub_blobs"), ok.length * 2000);
    assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_reserve WHERE state = 'held'"), 0);
  });
}

test("door storage: the site's daily bytes across handles; refused with 507 and nothing stored", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const site = 12_000;   // room for about three 3 KB submissions from everyone
  const bodies = await Promise.all(Array.from({ length: 20 }, (_, i) => { const h = i % 2 ? "bob" : "alice"; return body(h, { [`proofs/g${i}.lean`]: `${i}`.padEnd(2000, "g") }, keyOf(h)); }));
  const out = await Promise.all(bodies.map((b) => acceptSubmission(s, lookup, b, t0, { siteBytesPerDay: site })));
  const ok = out.filter((r) => r.ok), refused = out.filter((r) => !r.ok);
  assert.ok(ok.length >= 1 && ok.length <= 4, JSON.stringify(out.map((r) => r.error ?? "ok")));
  assert.ok(refused.length >= 16 && refused.every((r) => r.status === 507 && r.error === "site_full_today"), JSON.stringify(refused));
  assert.ok(count(db, "SELECT SUM(bytes) AS n FROM sub_reserve") <= site);
  assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_blobs"), ok.length);
  assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_reserve WHERE state = 'held'"), 0);
  // a day later the budget is back, and the old reservations are gone
  const later = new Date(t0.getTime() + 86_400_000 + 1000);
  const next = await acceptSubmission(s, lookup, await body("bob", { "proofs/later.lean": "later" }, OTHER.key, { time: later.toISOString().replace(/\.\d+Z$/, "Z") }), later, { siteBytesPerDay: site });
  assert.equal(next.ok, true, JSON.stringify(next));
  assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_reserve"), 1);
  // the in-memory store (the same rules) refuses too, storing nothing
  const m = new MemStore();
  m.reserved.set("seed", { token: "x", handle: "carol", at: new Date().toISOString(), bytes: LIMITS.siteBytesPerDay, state: "done" });
  const r = await acceptSubmission(m, lookup, await body("alice", { "proofs/one.lean": "1" }));
  assert.deepEqual([r.status, r.error, m.blobs.size, m.reserved.size], [507, "site_full_today", 0, 1]);
});

test("door storage: a submission refused after its reservation (busy, replay, quota, the log behind) stores nothing and gives it back", async () => {
  const s = new MemStore();
  const sent = await body("alice", { "proofs/busy.lean": "busy" });
  s.conflicts = 6;   // the chain moves under every attempt
  const busy = await acceptSubmission(s, lookup, sent);
  assert.deepEqual([busy.status, busy.error, s.blobs.size, s.reserved.size], [503, "busy", 0, 0]);
  // its reservation was given back: the same manifest sent again is received
  const again = await acceptSubmission(s, lookup, sent);
  assert.equal(again.ok, true, JSON.stringify(again));
  assert.deepEqual([s.blobs.size, [...s.reserved.values()].map((x) => x.state)], [1, ["done"]]);
  // the log goes behind its checkpoint between the gate and the receipts: nothing stored, the reservation given back
  const cp = { seq: 1, hash: again.receipts[0].entryHash };
  let heads = 0;
  const realHead = s.head.bind(s);
  s.head = async () => (++heads > 1 ? { seq: 0, hash: "0".repeat(64) } : realHead());
  const behind = await acceptSubmission(s, lookup, await body("alice", { "proofs/behind.lean": "behind" }), new Date(), { guard: { closed: false, checkpoint: cp } });
  assert.deepEqual([behind.status, behind.error, s.blobs.size, s.reserved.size], [503, "receipt_log_behind", 1, 1]);
});

test("door storage: the restore guard refuses before any reservation; a dead request's reservation is taken over after 5 minutes", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const first = await acceptSubmission(s, lookup, await body("alice", { "proofs/r1.lean": "r1" }), t0);
  assert.equal(first.ok, true);
  const sent = await body("alice", { "proofs/r2.lean": "r2" });
  for (const guard of [{ closed: true, checkpoint: null }, { closed: false, checkpoint: { seq: 9, hash: "f".repeat(64) } }]) {
    const r = await acceptSubmission(s, lookup, sent, t0, { guard });
    assert.equal(r.status, 503);
    assert.deepEqual([count(db, "SELECT COUNT(*) AS n FROM sub_blobs"), count(db, "SELECT COUNT(*) AS n FROM sub_reserve")], [1, 1], r.error);
  }
  // a request reserved this manifest and never finished (its isolate stopped): the resend waits, then takes it over
  const id = (await sha256hex(`alice ${parseManifest(sent.manifest).nonce}`)).slice(0, 24);
  assert.equal(await s.reserve("alice", { key: id, token: "dead" }, 5_000, t0, reserveLimits(t0)), "ok");
  const wait = await acceptSubmission(s, lookup, sent, new Date(t0.getTime() + 60_000));
  assert.deepEqual([wait.status, wait.error], [409, "in_progress"]);
  const t6 = new Date(t0.getTime() + 6 * 60_000);
  const took = await acceptSubmission(s, lookup, sent, t6);
  assert.equal(took.ok, true, JSON.stringify(took));
  // the dead request's 5,000 bytes left the hourly totals with its row: they add up to the reservations that stand
  hoursAddUp(db);
  assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_reserve WHERE token = 'dead'"), 0);
  assert.deepEqual(db.prepare("SELECT state, bytes FROM sub_reserve WHERE key = ?").get(id).state, "done");
  // a normal submission's reservation: its files, manifest and signature, committed
  const row = db.prepare("SELECT bytes, state FROM sub_reserve WHERE key = ?").get(first.submission);
  assert.equal(row.state, "done");
  assert.ok(Number(row.bytes) > LIMITS.rowBytesPerFile && Number(row.bytes) < LIMITS.rowBytesPerFile + 2_000, String(row.bytes));
});

// the hourly totals of the site's budget always add up to the reservations (none older than a day here)
const hoursAddUp = (db) => assert.equal(count(db, "SELECT COALESCE(SUM(bytes), 0) AS n FROM sub_reserve_hours"), count(db, "SELECT COALESCE(SUM(bytes), 0) AS n FROM sub_reserve"));

test("door storage: the database's size (D1 meta.size_after) is a hard cap: near it, refused with 507 and nothing kept", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), s = new D1SubmitStore(d1(db));
  const ok = await acceptSubmission(s, lookup, await body("alice", { "proofs/c1.lean": "c1".padEnd(2000, "c") }), new Date(), { dbMaxBytes: 50_000_000 });
  assert.equal(ok.ok, true, JSON.stringify(ok));   // under the cap: as before
  const blobs = count(db, "SELECT COUNT(*) AS n FROM sub_blobs"), rows = count(db, "SELECT COUNT(*) AS n FROM sub_reserve");
  // the cap just above the database as it is: a 2 KB submission (with its rows) would pass it
  const cap = dbSize(db) + 3_000;
  const out = await Promise.all([1, 2, 3].map(async (i) => acceptSubmission(s, lookup, await body(i === 2 ? "bob" : "alice", { [`proofs/c${i + 1}.lean`]: `${i}`.padEnd(2000, "c") }, keyOf(i === 2 ? "bob" : "alice")), new Date(), { dbMaxBytes: cap })));
  assert.ok(out.every((r) => r.status === 507 && r.error === "site_full"), JSON.stringify(out));
  assert.deepEqual([count(db, "SELECT COUNT(*) AS n FROM sub_blobs"), count(db, "SELECT COUNT(*) AS n FROM sub_reserve"), count(db, "SELECT COUNT(*) AS n FROM sub_reserve WHERE state = 'held'")], [blobs, rows, 0]);
  hoursAddUp(db);
  // 30 requests at once, 1.5 MB of room, 300 KB each: their files are not in the database until they commit, so the cap
  // counts what requests in flight hold too; at most what fits is stored
  const room = dbSize(db) + 1_500_000;
  const burst = await Promise.all(Array.from({ length: 30 }, async (_, i) => { const h = i % 2 ? "bob" : "alice"; return body(h, { [`proofs/cb${i}.lean`]: `${i}`.padEnd(300_000, "b") }, keyOf(h)); }));
  const got = await Promise.all(burst.map((b) => acceptSubmission(s, lookup, b, new Date(), { dbMaxBytes: room })));
  const won = got.filter((r) => r.ok).length;
  assert.ok(won >= 1 && won <= 4, JSON.stringify(got.map((r) => r.error ?? "ok")));
  assert.ok(got.filter((r) => !r.ok).every((r) => r.status === 507 && r.error === "site_full"));
  assert.ok(dbSize(db) <= room, `${dbSize(db)} > ${room}`);
  assert.equal(count(db, "SELECT COUNT(*) AS n FROM sub_reserve WHERE state = 'held'"), 0);
  hoursAddUp(db);
  // D1 reporting no size (no meta.size_after): the cap cannot be checked, so nothing is received (fail closed)
  // (a stand-in whose results are rewritten: `meta` gets only `changes` plus `extra`; `rows` rewrites a SELECT's rows)
  const altered = (db2, { extra = {}, rows = (r) => r } = {}) => {
    const plain = d1(db2);
    const fix = (r) => ({ ...r, ...(r.results ? { results: rows(r.results) } : {}), meta: { changes: r.meta.changes, ...extra } });
    const wrap = (st) => ({ ...st, bind: (...a) => wrap(st.bind(...a)), run: async () => fix(await st.run()), _run: () => fix(st._run()) });
    return { prepare: (sql) => wrap(plain.prepare(sql)), batch: plain.batch };
  };
  const nothingKept = (db2) => assert.deepEqual([count(db2, "SELECT COUNT(*) AS n FROM sub_blobs"), count(db2, "SELECT COUNT(*) AS n FROM sub_reserve"), count(db2, "SELECT COALESCE(SUM(bytes), 0) AS n FROM sub_reserve_hours")], [0, 0, 0]);
  for (const [why, how] of [["no meta.size_after", {}], ["meta.size_after null", { extra: { size_after: null } }], ["meta.size_after a string", { extra: { size_after: "5" } }]]) {
    const db2 = new sqlite.DatabaseSync(":memory:"), s2 = new D1SubmitStore(altered(db2, how));
    for (const dbMaxBytes of [1, undefined]) {
      const blind = await acceptSubmission(s2, lookup, await body("alice", { [`proofs/blind${dbMaxBytes}.lean`]: "x".repeat(5000) }), new Date(), { dbMaxBytes });
      assert.deepEqual([blind.status, blind.error], [503, "store_size_unknown"], why);
    }
    nothingKept(db2);
  }
  // the size reported, but the total held missing (the SELECT's row dropped, or its value null): refused too
  for (const [why, rows] of [["no row", () => []], ["held null", (r) => r.map((x) => ("held" in x ? { ...x, held: null } : x))]]) {
    const db2 = new sqlite.DatabaseSync(":memory:"), s2 = new D1SubmitStore(altered(db2, { extra: { size_after: 4096 }, rows }));
    const blind = await acceptSubmission(s2, lookup, await body("bob", { "proofs/noheld.lean": "h".repeat(5000) }, OTHER.key));
    assert.deepEqual([blind.status, blind.error], [503, "store_size_unknown"], why);
    nothingKept(db2);
  }
  // the give-back failing too (D1 down): still a clean 507, nothing stored (the row lapses with the day)
  const db3 = new sqlite.DatabaseSync(":memory:"), s3 = new D1SubmitStore(d1(db3));
  s3.unreserve = async () => { throw new Error("D1_ERROR: overloaded"); };
  const down = await acceptSubmission(s3, lookup, await body("bob", { "proofs/down.lean": "z" }, OTHER.key), new Date(), { dbMaxBytes: 1 });
  assert.deepEqual([down.status, down.error, count(db3, "SELECT COUNT(*) AS n FROM sub_blobs")], [507, "site_full", 0]);
  // GET /api/submit's default: 7 GB
  assert.equal(LIMITS.dbMaxBytes, 7_000_000_000);
});

for (const [live, long] of [[false, false], [true, false], [false, true], [true, true]]) {
  test(`door storage: many tiny files cost rows, not bytes: what is reserved covers the database's growth (${live ? "live" : "shadow"}${long ? ", 200-character paths" : ""})`, { skip: !sqlite && "node:sqlite unavailable" }, async () => {
    const db = new sqlite.DatabaseSync(":memory:"), s = new D1SubmitStore(d1(db));
    await acceptSubmission(s, lookup, await body("bob", { "proofs/warm.lean": "warm" }, OTHER.key), new Date(), { live });   // (the schema's pages)
    const before = dbSize(db), reservedBefore = count(db, "SELECT SUM(bytes) AS n FROM sub_reserve");
    // (long paths: the longest the door takes, each stored several times over: the reservation counts their bytes)
    const name = (k, i) => long ? `${"p".repeat(200 - `_${k}_${i}`.length)}_${k}_${i}` : `tiny_${k}_${i}`;
    for (let k = 0; k < (long ? 20 : 25); k++) {
      const files = Object.fromEntries(Array.from({ length: long ? 100 : 200 }, (_, i) => [`proofs/${name(k, i)}.lean`, `t${k}.${i}`]));
      const r = await acceptSubmission(s, lookup, await body(k % 2 ? "bob" : "alice", files, keyOf(k % 2 ? "bob" : "alice")), new Date(), { live });
      assert.equal(r.ok, true, JSON.stringify(r).slice(0, 300));
    }
    const grew = dbSize(db) - before, reserved = count(db, "SELECT SUM(bytes) AS n FROM sub_reserve") - reservedBefore;
    assert.ok(reserved >= grew, `reserved ${reserved} B, the database grew ${grew} B`);
    hoursAddUp(db);
  });
}

test("the duplicate lookup reads only the (hash, path) pairs asked about, not every path a hash was ever sent at", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const read = [];   // rows each statement returned during the lookups
  let spying = false;
  const base = d1(db), spy = { ...base, prepare: (sql) => {
    const st = base.prepare(sql), wrap = (x) => ({ ...x, bind: (...a) => wrap(x.bind(...a)), all: async () => { const r = await x.all(); if (spying) read.push(r.results.length); return r; } });
    return wrap(st);
  } };
  const s = new D1SubmitStore(spy);
  await s.init();
  // one content, sent at 3,000 paths over time by others (receipts, claims, queued), and twice by alice at one path
  const h = "c".repeat(64), seqs = [];
  const ins = db.prepare("INSERT INTO sub_receipts VALUES (?, '2026-01-01T00:00:00Z', ?, ?, ?, ?, 'sub', 'd', ?, ?)");
  for (let i = 1; i <= 3000; i++) {
    ins.run(i, i % 7 ? "bob" : "carol", `proofs/old${i}.lean`, "0".repeat(40), h, "0".repeat(64), "1".repeat(64));
    db.prepare("INSERT INTO sub_taken VALUES (?, ?, ?, ?)").run(h, `proofs/old${i}.lean`, i, "bob");
  }
  ins.run(3001, "alice", "proofs/mine.lean", "0".repeat(40), h, "0".repeat(64), "1".repeat(64));
  ins.run(3002, "alice", "proofs/mine.lean", "0".repeat(40), h, "0".repeat(64), "1".repeat(64));
  const files = [{ sha256: h, path: "proofs/old17.lean" }, { sha256: h, path: "proofs/mine.lean" }, { sha256: h, path: "proofs/new.lean" }, { sha256: "d".repeat(64), path: "proofs/old17.lean" }];
  spying = true;
  const live = await s.firstReceipts(files, { handle: "alice", live: true });
  assert.deepEqual([...live].map(([k, v]) => [k.split(" ")[1], v.seq]), [["proofs/old17.lean", 17]]);
  const shadow = await s.firstReceipts(files, { handle: "alice", live: false });
  spying = false;
  assert.deepEqual([...shadow].map(([k, v]) => [k.split(" ")[1], v.seq]).sort(), [["proofs/mine.lean", 3001], ["proofs/old17.lean", 17]]);
  assert.ok(read.length && read.every((n) => n <= files.length), `a lookup read ${Math.max(...read)} rows for ${files.length} files`);
  // and by index, not by scanning the hash's rows (the query plans)
  const plan = (sql) => db.prepare(`EXPLAIN QUERY PLAN ${sql}`).all("x", "y").map((r) => r.detail).join("; ");
  assert.match(plan("SELECT t.seq FROM (VALUES (?, ?)) AS v JOIN sub_taken t ON t.sha256 = v.column1 AND t.path = v.column2"), /USING PRIMARY KEY/);
  assert.match(plan("SELECT r.seq FROM (VALUES (?, ?)) AS v JOIN sub_receipts r INDEXED BY sub_receipts_path ON r.path = v.column2 AND r.sha256 = v.column1"), /USING INDEX sub_receipts_path/);
});

test("door storage: a path's name is at most 200 characters (its bytes are stored several times; the reservation counts them)", async () => {
  const ok = `proofs/${"a".repeat(200)}.lean`, long = `proofs/${"a".repeat(201)}.lean`, huge = `proofs/${"a".repeat(60_000)}.lean`;
  assert.equal(parseManifest(await manifest("alice", { [ok]: "x" })).files[0].path, ok);
  for (const p of [long, huge]) { const m = await manifest("alice", { [p]: "x" }); assert.throws(() => parseManifest(m), /bad_path|manifest_too_large/); }
  const r = await acceptSubmission(new MemStore(), lookup, await body("alice", { [huge]: "x" }));
  assert.equal(r.ok, false);
  // two submissions alike but for their paths' lengths: reserved bytes differ by pathCopiesPerFile x the difference
  const seen = [];
  for (const p of ["proofs/s.lean", `proofs/${"s".repeat(190)}.lean`]) {
    const st = new MemStore(), base = st.reserve.bind(st);
    st.reserve = (h, hold, bytes, ...rest) => { seen.push(bytes); return base(h, hold, bytes, ...rest); };
    const b = await body("alice", { [p]: "same content" }), m = b.manifest;
    assert.equal((await acceptSubmission(st, lookup, b)).ok, true);
    seen.push(-enc.encode(m).length - enc.encode(b.signature).length);
  }
  const net = [seen[0] + seen[1], seen[2] + seen[3]];   // (manifest and signature taken out: they differ with the path too)
  assert.equal(net[1] - net[0], LIMITS.pathCopiesPerFile * 189);
});

test("door storage: reservations still held (requests in flight) count in the handle's hour; an hour old, no longer", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), s = new D1SubmitStore(d1(db));
  await s.init();
  const t0 = new Date();
  seedHour(db, "alice", LIMITS.submissionsPerHour - 10, t0.toISOString());
  const held = (i, at) => db.prepare("INSERT INTO sub_reserve VALUES (?, 'x', 'alice', ?, 10, 'held')").run(`held${i}`, at);
  for (let i = 0; i < 9; i++) held(i, t0.toISOString());
  const one = await acceptSubmission(s, lookup, await body("alice", { "proofs/f1.lean": "f1" }), t0);
  assert.equal(one.ok, true, JSON.stringify(one));   // 50 + 9 held + this one: 60
  db.prepare("DELETE FROM sub_submissions WHERE id = ?").run(one.submission);   // (back to 50 committed)
  held(9, t0.toISOString());
  const full = await acceptSubmission(s, lookup, await body("alice", { "proofs/f2.lean": "f2" }), t0);
  assert.deepEqual([full.status, full.error], [429, "rate_limited"]);
  assert.match(full.hint, /submissions an hour/);
  // held more than an hour ago (a request that never finished): not in the hour
  db.prepare("UPDATE sub_reserve SET at = ? WHERE key LIKE 'held%'").run(new Date(t0.getTime() - 3601_000).toISOString());
  const later = await acceptSubmission(s, lookup, await body("alice", { "proofs/f3.lean": "f3" }), t0);
  assert.equal(later.ok, true, JSON.stringify(later));
});

test("the queue: a claim's answer lists every claim that has held each file (a landing on main is believed only from one)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  let at = new Date();
  const a = await acceptSubmission(s, lookup, await body("alice", { "proofs/h1.lean": "h1" }), at, { live: true });
  const seq = a.receipts[0].seq;
  const first = await s.claim(10, 8e6, "claimhist01", 3600, at, FAR);
  assert.deepEqual(first.map((f) => [f.seq, f.claims]), [[seq, ["claimhist01"]]]);
  // deferred, then claimed by another job (and a lapsed lease, then a third): each answer names them all
  await s.report("claimhist01", [{ seq, outcome: "defer", retryAt: at.toISOString(), reason: "blocked" }], at);
  at = new Date(at.getTime() + 60_000);
  assert.deepEqual((await s.claim(10, 8e6, "claimhist02", 3600, at, FAR)).map((f) => f.claims), [["claimhist01", "claimhist02"]]);
  at = new Date(at.getTime() + 2 * 3600_000);
  assert.deepEqual((await s.claim(10, 8e6, "claimhist03", 3600, at, FAR)).map((f) => f.claims), [["claimhist01", "claimhist02", "claimhist03"]]);
  // a retried claim request: the same list; another receipt's claims are not listed
  const b = await acceptSubmission(s, lookup, await body("bob", { "proofs/h2.lean": "h2" }, OTHER.key), new Date(), { live: true });
  assert.deepEqual((await s.claim(10, 8e6, "claimhist03", 3600, at, FAR)).map((f) => f.claims), [["claimhist01", "claimhist02", "claimhist03"]]);
  // a retry also records what the claim holds (an earlier attempt may have stopped before writing it)
  db.exec("DELETE FROM sub_claim_files WHERE claim = 'claimhist03'");
  assert.deepEqual((await s.claim(10, 8e6, "claimhist03", 3600, at, FAR)).map((f) => f.claims), [["claimhist01", "claimhist02", "claimhist03"]]);
  at = new Date(at.getTime() + 60_000);
  assert.deepEqual((await s.claim(10, 8e6, "claimhist04", 3600, at, FAR)).map((f) => [f.seq, f.claims]), [[b.receipts[0].seq, ["claimhist04"]]]);
  // claims held before the table: recorded when the store starts (once)
  db.exec("DELETE FROM sub_claim_files");
  const s2 = new D1SubmitStore(d1(db));
  await s2.init();
  assert.deepEqual(db.prepare("SELECT claim, seq FROM sub_claim_files ORDER BY seq").all().map((r) => [r.claim, r.seq]),
    [["claimhist03", seq], ["claimhist04", b.receipts[0].seq]]);
});

test("the door checks replays and the handle's limits before it reads or hashes any file", async () => {
  const s = new MemStore();
  const big = "y".repeat(1000);
  const sent = await body("alice", { "proofs/r.lean": big });
  assert.equal((await acceptSubmission(s, lookup, sent)).ok, true);
  const spy = (b) => { const o = { hashed: false }; o.req = { ...b, files: { get "proofs/r.lean"() { o.hashed = true; return big; } } }; return o; };
  // the same manifest again: a replay, its files never read
  const again = spy(sent);
  const r = await acceptSubmission(s, lookup, again.req);
  assert.deepEqual([r.status, r.error, again.hashed], [409, "replay", false]);
  // a replay whose files do not match: still a replay (the files are not looked at)
  assert.equal((await acceptSubmission(s, lookup, { ...sent, files: { "proofs/r.lean": "other" } })).error, "replay");
  // a handle at its hourly limit, or past its daily files: refused before any file is read
  const now = new Date();
  for (let i = 0; i < LIMITS.submissionsPerHour; i++) s.subs.push({ handle: "alice", receivedAt: now.toISOString(), files: 1 });
  const hour = spy(await body("alice", { "proofs/r.lean": big }));
  const h = await acceptSubmission(s, lookup, hour.req);
  assert.deepEqual([h.status, h.error, hour.hashed], [429, "rate_limited", false]);
  const s2 = new MemStore();
  s2.subs.push({ handle: "alice", receivedAt: new Date(now.getTime() - 2 * 3600_000).toISOString(), files: LIMITS.filesPerDay });
  const day = spy(await body("alice", { "proofs/r.lean": big }));
  const d = await acceptSubmission(s2, lookup, day.req);
  assert.deepEqual([d.status, d.error, day.hashed], [429, "rate_limited", false]);
});

test("blocking batches: the open batches queued receipts wait behind, from their filing-order reasons, most first", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  for (let i = 0; i < 7; i++) {
    assert.ok((await acceptSubmission(s, lookup, await body("alice", { [`proofs/b${i}.lean`]: `b${i}` }), t0, { live: true })).ok);
  }
  const has = (n) => `an earlier open batch from another author (#${n}) has this file: it goes first`;
  const unread = (n) => `an open batch from another author opened before this file was received (#${n}) could not be read yet (filing order)`;
  const set = (seq, state, reason) => db.prepare("UPDATE sub_queue SET state = ?, reason = ? WHERE seq = ?").run(state, reason, seq);
  set(1, "queued", has(178733)); set(2, "queued", has(178733)); set(3, "claimed", unread(179075));
  set(4, "queued", "an earlier open pull request from another author (#5000) is waiting with this problem: it goes first");
  set(5, "rejected", has(42));   // decided: holds nothing back
  set(6, "queued", has(179075)); set(7, "queued", "second try: no verdict");
  // 178733: alice twice (2 receipts, 1 author); 179075: alice under both reasons, one claimed "unread" + one queued
  // "has" (2 receipts, still 1 author: counted once across the two reasons)
  assert.deepEqual(await s.blockingBatches(10), [{ pr: 178733, files: 2, authors: 1 }, { pr: 179075, files: 2, authors: 1 }]);
  // more authors rank first, then more receipts
  for (const [h, k] of [["bob", OTHER], ["carol", OTHER]]) {
    assert.ok((await acceptSubmission(s, lookup, await body(h, { [`proofs/c${h}.lean`]: h }, k.key), t0, { live: true })).ok);
  }
  db.prepare("UPDATE sub_queue SET state = 'queued', reason = ? WHERE seq IN (8, 9)").run(has(5));
  // (bob and carol behind #5 outrank alice behind #179075 under both reasons: 2 authors against 1, the same receipts)
  assert.deepEqual((await s.blockingBatches(10)).map((x) => [x.pr, x.files, x.authors]), [[5, 2, 2], [178733, 2, 1], [179075, 2, 1]]);
  assert.deepEqual((await s.blockingBatches(1)).map((x) => x.pr), [5]);
  // anchored: only the two filing-order reasons, the number right after them
  assert.equal(BLOCKER_RE.exec("an earlier open pull request from another author (#7) is waiting"), null);
  assert.equal(BLOCKER_RE.exec("second try: " + has(7)), null);
  assert.equal(BLOCKER_RE.exec(has(12))[1], "12");
  assert.equal(BLOCKER_RE.exec(unread(13))[1], "13");
  // the read uses the partial index (no scan of every queued row)
  const plan = db.prepare("EXPLAIN QUERY PLAN SELECT q.reason FROM sub_queue q INDEXED BY sub_queue_waiting_reason WHERE q.state IN ('queued', 'claimed') AND q.reason >= ? AND q.reason < ?").all("a", "b");
  assert.ok(plan.some((r) => /sub_queue_waiting_reason/.test(String(r.detail))), JSON.stringify(plan));
});

test("filing-order hold: a deferral due again while its pull request or batch is still open waits, not claimed again", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const ta = new Date();
  for (let i = 0; i < 6; i++) {
    assert.ok((await acceptSubmission(s, lookup, await body("alice", { [`proofs/h${i}.lean`]: `h${i}` }), ta, { live: true })).ok);
  }
  const t0 = new Date(ta.getTime() + 120_000), past = ta.toISOString(), later = new Date(t0.getTime() + 600_000).toISOString();
  const has = (n) => `an earlier open batch from another author (#${n}) has this file: it goes first`;
  const pr = (n) => `an earlier open pull request from another author (#${n}) is waiting with this problem: it goes first`;
  const unread = (n) => `an open batch from another author opened before this file was received (#${n}) could not be read yet (filing order)`;
  const set = (seq, reason, retry) => db.prepare("UPDATE sub_queue SET state = 'queued', reason = ?, retry_at = ? WHERE seq = ?").run(reason, retry, seq);
  set(1, has(100), past);      // behind open batch #100: held
  set(2, pr(200), past);       // behind open pull request #200: held
  set(3, has(300), past);      // #300 closed (not on the list): claimable
  set(4, unread(100), past);   // not read yet: never held by the open list
  set(5, has(100), later);     // not due yet: untouched
  set(6, "second try: no verdict", past);
  const open = new Set([100, 200]);
  const got = (await s.claim(10, 8e6, "claimhold001", 3600, t0, FAR, { openPrs: open })).map((f) => f.seq).sort((a, b) => a - b);
  assert.deepEqual(got, [3, 4, 6]);
  const retry = (seq) => db.prepare("SELECT retry_at AS r FROM sub_queue WHERE seq = ?").get(seq).r;
  const want = new Date(t0.getTime() + ORDER_HOLD_SECONDS * 1000).toISOString();
  assert.deepEqual([retry(1), retry(2), retry(5)], [want, want, later]);
  // once the blocker leaves the list (merged or closed), the file is claimed at the next claim after its hold
  const t1 = new Date(t0.getTime() + (ORDER_HOLD_SECONDS + 60) * 1000);
  const got2 = (await s.claim(10, 8e6, "claimhold002", 3600, t1, FAR, { openPrs: new Set([200]) })).map((f) => f.seq).sort((a, b) => a - b);
  // (3, 4 and 6 again too: the first claim's lease ran out)
  assert.deepEqual(got2, [1, 3, 4, 5, 6]);
  // no list (or an empty one): nothing held, as before
  set(2, pr(200), past);
  const got3 = (await s.claim(10, 8e6, "claimhold003", 3600, t1, FAR, {})).map((f) => f.seq);
  assert.deepEqual(got3, [2]);
  // the read searches the hold index by due time (never a scan of every waiting row)
  const q = HOLD_RANGES.replace(/reason/g, "q.reason");
  const plan = db.prepare(`EXPLAIN QUERY PLAN SELECT q.seq FROM sub_queue q INDEXED BY sub_queue_hold WHERE q.state = 'queued' AND ${q} AND q.retry_at <= ? ORDER BY q.retry_at, q.seq LIMIT 5`).all("c");
  assert.ok(plan.some((r) => /SEARCH .*sub_queue_hold/.test(String(r.detail))), JSON.stringify(plan));
});

test("filing-order hold: the open list ([batch] included, rejected not), siblings, the week rule, many rows at once", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  // the published open list: every open pull request, [batch] titles included; rejected ones, repeats and junk left out
  assert.deepEqual(openPrNumbers([{ pr: 9, id: "[batch] 12 files from @a" }, { pr: 3, id: "x", st: "rejected" }, { pr: 4, id: "y", st: "verdict" },
    { pr: 9 }, { pr: 0 }, { pr: -2 }, { pr: 1.5 }, { pr: "7" }, null, { pr: 2 ** 60 }]), [4, 9]);
  assert.deepEqual([...openPrSet([5, 5, 0, "6", 7.5, 8])], [5, 8]);
  assert.deepEqual([...openPrSet(undefined)], []);
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const ta = new Date();
  // 1, 2: a submission of two files (1 blocked, 2 free); 3: blocked, first claimed 8 days ago; 4..123: one submission, blocked
  assert.ok((await acceptSubmission(s, lookup, await body("alice", { "proofs/s1.lean": "s1", "proofs/s2.lean": "s2" }), ta, { live: true })).ok);
  assert.ok((await acceptSubmission(s, lookup, await body("alice", { "proofs/m3.lean": "m3" }), ta, { live: true })).ok);
  const many = {};
  for (let i = 4; i <= 123; i++) many[`proofs/m${i}.lean`] = `m${i}`;
  assert.ok((await acceptSubmission(s, lookup, await body("alice", many), ta, { live: true })).ok);
  const t0 = new Date(ta.getTime() + 120_000), past = ta.toISOString();
  const has = (n) => `an earlier open batch from another author (#${n}) has this file: it goes first`;
  const set = (seq, reason) => db.prepare("UPDATE sub_queue SET state = 'queued', reason = ?, retry_at = ? WHERE seq = ?").run(reason, past, seq);
  set(1, has(100)); set(2, "second try: no verdict");
  for (let i = 3; i <= 123; i++) set(i, has(100));
  const old = new Date(t0.getTime() - 8 * 86400_000).toISOString().replace(/[-:T]/g, "").slice(0, 14);
  db.prepare("INSERT INTO sub_claim_files (claim, seq) VALUES (?, 3)").run(`c${old}000000001`);
  const fresh = new Date(t0.getTime() - 86400_000).toISOString().replace(/[-:T]/g, "").slice(0, 14);
  db.prepare("INSERT INTO sub_claim_files (claim, seq) VALUES (?, 4)").run(`c${fresh}000000001`);
  // held: 4..123 (120 rows, one statement); not 1 (its sibling 2 is due), not 3 (first claimed over a week ago)
  assert.equal((await s.holdBlocked(new Set([100]), t0)).held, 120);
  const retry = (seq) => db.prepare("SELECT retry_at AS r FROM sub_queue WHERE seq = ?").get(seq).r;
  const want = new Date(t0.getTime() + ORDER_HOLD_SECONDS * 1000).toISOString();
  assert.deepEqual([retry(1), retry(2), retry(3), retry(4), retry(123)], [past, past, past, want, want]);
  // held already: a second pass changes nothing
  assert.equal((await s.holdBlocked(new Set([100]), t0)).held, 0);
  // the claim takes the submission of 1 and 2 whole, and 3 (for the job's week rule), none of 4..123
  const got = (await s.claim(200, 8e6, "claimhold010", 3600, t0, FAR, { openPrs: new Set([100]) })).map((f) => f.seq).sort((a, b) => a - b);
  assert.deepEqual(got, [1, 2, 3]);
  // a receipt a claim of another id held (its first try unreadable here): never held
  db.prepare("UPDATE sub_queue SET state = 'queued', retry_at = ? WHERE seq = 4").run(past);
  db.prepare("INSERT INTO sub_claim_files (claim, seq) VALUES ('legacy-claim-001', 4)").run();
  assert.equal((await s.holdBlocked(new Set([100]), new Date(t0.getTime() + 60_000))).held, 0);
  // ids shaped as a time but no real one, or in the future: never held either
  const y = t0.getUTCFullYear();
  // the time test alone, on fixed ids: no real time (normalized away or unparsed) is bad, a real one (a leap day) is not
  const bad = (id) => db.prepare(`SELECT (${claimTimeBad("?1")}) AS b`).get(id).b === 1;
  for (const id of ["c20260229000000001", "c20260230000000001", "c20260431000000001", "c20261208240000001", "c20261208245959001",
    "c20261208236000001", "c20261208235960001", "c20261232000000001", "c20261300000000001", "c20260001000000001", "c99999999999999001"]) {
    assert.ok(bad(id), id);
  }
  for (const id of ["c20240229000000001", "c20261208235959001", "c20261208000000001", "c202612091014293140529494"]) assert.ok(!bad(id), id);
  // (hour 24, minute 60, second 60 of yesterday: inside the week, so only the time test keeps them out)
  for (const bad of [`c${fresh.slice(0, 8)}240000001`, `c${fresh.slice(0, 8)}245959001`, `c${fresh.slice(0, 10)}6000001`, `c${fresh.slice(0, 12)}60001`,
    `c${y}1301101429001`, "c99999999999999001", `c${y + 1}0101101429001`]) {
    db.prepare("DELETE FROM sub_claim_files WHERE seq = 4").run();
    db.prepare("INSERT INTO sub_claim_files (claim, seq) VALUES (?, 4)").run(bad);
    assert.equal((await s.holdBlocked(new Set([100]), new Date(t0.getTime() + 60_000))).held, 0, bad);
  }
  db.prepare("DELETE FROM sub_claim_files WHERE seq = 4").run();
  db.prepare("INSERT INTO sub_claim_files (claim, seq) VALUES (?, 4)").run(`c${fresh}000000001`);
  assert.equal((await s.holdBlocked(new Set([100]), new Date(t0.getTime() + 60_000))).held, 1);
  // the plans: the sibling read driven by the candidates (sub_queue_submission), the write by primary key
  const sib = db.prepare(`EXPLAIN QUERY PLAN SELECT q.seq FROM json_each(?) s CROSS JOIN sub_queue q INDEXED BY sub_queue_submission ON q.submission = s.value
    WHERE (q.state = 'queued' AND (q.retry_at IS NULL OR q.retry_at <= ?)) OR (q.state = 'claimed' AND q.claim_until < ?)`).all("[]", "x", "x");
  assert.ok(sib.some((r) => /SEARCH q USING INDEX sub_queue_submission/.test(String(r.detail))), JSON.stringify(sib));
  const upd = db.prepare(`EXPLAIN QUERY PLAN WITH j(seq, reason) AS MATERIALIZED (SELECT json_extract(value, '$[0]'), json_extract(value, '$[1]') FROM json_each(?))
    UPDATE sub_queue SET retry_at = ? FROM j WHERE sub_queue.seq = j.seq AND sub_queue.reason = j.reason AND sub_queue.state = 'queued' AND sub_queue.retry_at <= ?`).all("[]", "x", "x");
  assert.ok(upd.some((r) => /SEARCH sub_queue USING INTEGER PRIMARY KEY/.test(String(r.detail))) && !upd.some((r) => /CORRELATED/.test(String(r.detail))), JSON.stringify(upd));
});


test("filing-order hold: a dependent waiting on a held file of its own submission waits with it; any other due file frees it", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  assert.equal(DEPENDENT_WAIT_RE.exec("its statements/a.b_c'd-1.lean waits")[1], "statements/a.b_c'd-1.lean");
  assert.equal(DEPENDENT_WAIT_RE.exec("its reductions/x.R1.H2.lean waits")[1], "reductions/x.R1.H2.lean");
  for (const no of ["its proofs/x.lean waits", "its statements/a/b.lean waits", "its statements/x.lean waits!", "second try: its statements/x.lean waits", "its statements/x y.lean waits"]) {
    assert.equal(DEPENDENT_WAIT_RE.exec(no), null, no);
  }
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const ta = new Date();
  const sub = async (files) => assert.ok((await acceptSubmission(s, lookup, await body("alice", files), ta, { live: true })).ok);
  await sub({ "statements/t1.lean": "a", "proofs/t1.lean": "b" });                                   // 1, 2: held together
  await sub({ "statements/t2.lean": "c", "proofs/t2.lean": "d" });                                   // 3, 4: names another submission's file: frees
  await sub({ "statements/t3.lean": "e", "reductions/t3.R1.lean": "f", "proofs/t3.R1.H1.lean": "g" }); // 5, 6, 7: a chain, held
  await sub({ "statements/t4.lean": "h", "proofs/t4.lean": "i", "reductions/t4.R1.lean": "j" });    // 8, 9, 10: a free third: frees
  const seqOf = (p) => db.prepare("SELECT seq FROM sub_receipts WHERE path = ?").get(p).seq;
  const t0 = new Date(ta.getTime() + 120_000), past = ta.toISOString();
  const has = (n) => `an earlier open batch from another author (#${n}) has this file: it goes first`;
  const set = (p, reason) => db.prepare("UPDATE sub_queue SET state = 'queued', reason = ?, retry_at = ? WHERE seq = ?").run(reason, past, seqOf(p));
  set("statements/t1.lean", has(100)); set("proofs/t1.lean", "its statements/t1.lean waits");
  set("statements/t2.lean", has(100)); set("proofs/t2.lean", "its statements/t1.lean waits");
  set("statements/t3.lean", has(100)); set("reductions/t3.R1.lean", "its statements/t3.lean waits"); set("proofs/t3.R1.H1.lean", "its reductions/t3.R1.lean waits");
  set("statements/t4.lean", has(100)); set("proofs/t4.lean", "its statements/t4.lean waits"); set("reductions/t4.R1.lean", "second try: no verdict");
  const st = await s.holdBlocked(new Set([100]), t0);
  assert.deepEqual(st, { held: 2, due: 4, open: 4, freed: 2 });
  const retry = (p) => db.prepare("SELECT retry_at AS r FROM sub_queue WHERE seq = ?").get(seqOf(p)).r;
  const want = new Date(t0.getTime() + ORDER_HOLD_SECONDS * 1000).toISOString();
  assert.deepEqual(["statements/t1.lean", "statements/t2.lean", "statements/t3.lean", "statements/t4.lean"].map(retry), [want, past, want, past]);
  // the claim: t2 and t4 whole; neither t1 nor t3 (each waits with its held statement)
  const paths = async (claim, at, open) => (await s.claim(200, 8e6, claim, 3600, at, FAR, { openPrs: open })).map((f) => f.path).sort();
  assert.deepEqual(await paths("claimdep0001", t0, new Set([100])),
    ["proofs/t2.lean", "proofs/t4.lean", "reductions/t4.R1.lean", "statements/t2.lean", "statements/t4.lean"]);
  // #100 closed and the hold over: t1 and t3 whole (t2 and t4 again too: the first claim's lease ran out)
  const t1 = new Date(t0.getTime() + (ORDER_HOLD_SECONDS + 60) * 1000);
  const second = await paths("claimdep0002", t1, new Set([999]));
  for (const p of ["proofs/t1.lean", "proofs/t3.R1.H1.lean", "reductions/t3.R1.lean", "statements/t1.lean", "statements/t3.lean"]) assert.ok(second.includes(p), p);
  // nothing behind an open one: open 0
  assert.deepEqual(await s.holdBlocked(new Set([999]), t1), { held: 0, due: 0, open: 0, freed: 0 });
});

test("the earliest view without an author: per path the earliest receipt and the earliest from another handle, one read for every author", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  // proofs/x.lean: alice twice (other bytes), then bob, then alice again; proofs/y.lean: bob only; proofs/z.lean: none
  for (const [h, k, c] of [["alice", ED, "x1"], ["Alice", ED, "x2"], ["bob", OTHER, "x3"], ["alice", ED, "x4"]]) {
    assert.ok((await acceptSubmission(s, lookup, await body(h, { "proofs/x.lean": c }, k.key), t0, { live: true })).ok);
  }
  assert.ok((await acceptSubmission(s, lookup, await body("bob", { "proofs/y.lean": "y" }, OTHER.key), t0, { live: true })).ok);
  const all = await s.earliestOutstandingAll(["proofs/x.lean", "proofs/y.lean", "proofs/z.lean", "proofs/x.lean"]);
  assert.deepEqual([...all.keys()].sort(), ["proofs/x.lean", "proofs/y.lean"]);
  const x = all.get("proofs/x.lean"), y = all.get("proofs/y.lean");
  assert.deepEqual([x.seq, x.handle, x.other.seq, x.other.handle], [1, "alice", 3, "bob"]);
  assert.deepEqual([y.seq, y.handle, y.other], [5, "bob", undefined]);
  // the same decision as the per-author read, for every author
  for (const by of ["alice", "ALICE", "bob", "carol"]) {
    const one = await s.earliestOutstanding(["proofs/x.lean", "proofs/y.lean"], by);
    for (const p of ["proofs/x.lean", "proofs/y.lean"]) {
      const e = all.get(p), pick = e.handle.toLowerCase() === by.toLowerCase() ? e.other : { seq: e.seq, handle: e.handle, receivedAt: e.receivedAt };
      assert.deepEqual(pick ?? null, one.get(p) ?? null, `${by} ${p}`);
    }
  }
  // landed or rejected receipts are not outstanding: x's first two decided, so bob's is first and alice's next
  db.exec("UPDATE sub_queue SET state = 'rejected' WHERE seq = 1; UPDATE sub_queue SET state = 'landed' WHERE seq = 2; UPDATE sub_queue SET state = 'claimed' WHERE seq = 3");
  const x2 = (await s.earliestOutstandingAll(["proofs/x.lean"])).get("proofs/x.lean");
  assert.deepEqual([x2.seq, x2.handle, x2.other.seq, x2.other.handle], [3, "bob", 4, "alice"]);
  // the public view: by omitted gives this form; by given, the older one; nothing while not live
  assert.equal((await earliestView(s, true, ["proofs/x.lean"], "")).earliest["proofs/x.lean"].other.seq, 4);
  assert.equal((await earliestView(s, true, ["proofs/x.lean"], "bob")).earliest["proofs/x.lean"].seq, 4);
  assert.deepEqual(await earliestView(s, false, ["proofs/x.lean"], ""), { enabled: true, live: false, earliest: {} });
});

test("the door: a high-water mark of receipt numbers outside D1 (KV) detects a restored database by itself", async () => {
  const store = new Map(); let puts = 0, now = 1_000_000;
  const kv = { async get(k) { return store.has(k) ? JSON.parse(store.get(k)) : null; }, async put(k, v) { puts++; store.set(k, v); } };
  const clock = () => now;
  const files = (tag, n) => Object.fromEntries(Array.from({ length: n }, (_, i) => [`proofs/${tag}${String(i).padStart(3, "0")}.lean`, `${tag} ${i}`]));
  const s = new MemStore();
  const mark = kvSeqMark(() => kv, 50, clock);
  // 120 receipts in three submissions: the mark is written once per 50 (at 50, at 100), never more often
  for (const [tag, n] of [["a", 40], ["b", 40], ["c", 40]]) {
    const r = await acceptSubmission(s, lookup, await body("alice", files(tag, n)), new Date(), { seqMark: mark });
    assert.equal(r.ok, true, JSON.stringify(r));
  }
  assert.equal((await s.head()).seq, 120);
  assert.equal(puts, 2);
  assert.equal(JSON.parse(store.get(SEQ_MARK_KEY)).seq, 100);
  // D1 restored to receipt 80 (Time Travel): a new isolate (only the KV mark) refuses to issue numbers again
  s.receipts = s.receipts.slice(0, 80);
  now += 120_000;
  const fresh = kvSeqMark(() => kv, 50, clock);
  const behind = await acceptSubmission(s, lookup, await body("alice", { "proofs/zz1.lean": "zz1" }), new Date(), { seqMark: fresh });
  assert.deepEqual([behind.status, behind.error], [503, "receipt_log_behind"]);
  // the isolate that saw 120 refuses too, from what it saw itself
  const seen = await acceptSubmission(s, lookup, await body("alice", { "proofs/zz2.lean": "zz2" }), new Date(), { seqMark: mark });
  assert.deepEqual([seen.status, seen.error], [503, "receipt_log_behind"]);
  assert.equal(s.receipts.length, 80, "a receipt was issued below the mark");
  // the receipts since put back (here: the log at 100 again, the mark's own number): new receipts again, from 101
  const ns = new MemStore();
  ns.receipts = Array.from({ length: 100 }, (_, i) => ({ ...s.receipts[0], seq: i + 1, entryHash: (i + 1).toString(16).padStart(64, "0") }));
  const back = await acceptSubmission(ns, lookup, await body("alice", { "proofs/zz3.lean": "zz3" }), new Date(), { seqMark: fresh });
  assert.deepEqual([back.ok, back.receipts?.[0]?.seq], [true, 101]);
  // a KV that fails never refuses a receipt
  const broken = kvSeqMark(() => ({ async get() { throw new Error("kv down"); }, async put() { throw new Error("kv down"); } }), 50, clock, () => {});
  const ok = await acceptSubmission(new MemStore(), lookup, await body("alice", { "proofs/zz4.lean": "zz4" }), new Date(), { seqMark: broken });
  assert.equal(ok.ok, true);
  // an isolate whose copy is a minute old does not write over a higher stored mark, and one that cannot read the key
  // writes nothing (each refused write is logged)
  const st2 = new Map(); let puts2 = 0, getFails = false;
  const kv2 = { async get(k) { if (getFails) throw new Error("kv down"); return st2.has(k) ? JSON.parse(st2.get(k)) : null; }, async put(k, v) { puts2++; st2.set(k, v); } };
  const stale = kvSeqMark(() => kv2, 50, clock);
  assert.equal(await stale.floor(), 0);               // read now: no mark (kept for a minute)
  st2.set(SEQ_MARK_KEY, JSON.stringify({ seq: 300 }));  // another isolate passes 300
  await stale.seen(150);
  assert.deepEqual([puts2, JSON.parse(st2.get(SEQ_MARK_KEY)).seq, await stale.floor()], [0, 300, 300]);
  const logged = [];
  const blind = kvSeqMark(() => kv2, 50, clock, (m) => logged.push(m));
  getFails = true;
  await blind.seen(200);
  assert.deepEqual([puts2, JSON.parse(st2.get(SEQ_MARK_KEY)).seq], [0, 300]);
  assert.equal(logged.length, 1);
  assert.match(logged[0], /submit:seqmark:v1 not written \(200\): kv down/);
  getFails = false;
  await blind.seen(350);
  assert.deepEqual([puts2, JSON.parse(st2.get(SEQ_MARK_KEY)).seq], [1, 350]);
  // what an isolate saw itself counts above the KV mark: the log restored to 110 (above the mark, 100) is refused by
  // the isolate that saw 120, and only by it
  const s3 = new MemStore(), st3 = new Map();
  const kv3 = { async get(k) { return st3.has(k) ? JSON.parse(st3.get(k)) : null; }, async put(k, v) { st3.set(k, v); } };
  const saw = kvSeqMark(() => kv3, 50, clock);
  for (const [tag, n] of [["d", 60], ["e", 60]]) assert.ok((await acceptSubmission(s3, lookup, await body("alice", files(tag, n)), new Date(), { seqMark: saw })).ok);
  assert.deepEqual([(await s3.head()).seq, JSON.parse(st3.get(SEQ_MARK_KEY)).seq], [120, 100]);
  s3.receipts = s3.receipts.slice(0, 110);
  const r110 = await acceptSubmission(s3, lookup, await body("alice", { "proofs/zz5.lean": "zz5" }), new Date(), { seqMark: saw });
  assert.deepEqual([r110.status, r110.error], [503, "receipt_log_behind"]);
  const other = await acceptSubmission(s3, lookup, await body("alice", { "proofs/zz6.lean": "zz6" }), new Date(), { seqMark: kvSeqMark(() => kv3, 50, clock) });
  assert.deepEqual([other.ok, other.receipts?.[0]?.seq], [true, 111]);
  // by default the mark is written after every submission that receipted files: its last number
  const st4 = new Map(); let puts4 = 0;
  const kv4 = { async get(k) { return st4.has(k) ? JSON.parse(st4.get(k)) : null; }, async put(k, v) { puts4++; st4.set(k, v); } };
  const each = kvSeqMark(() => kv4, undefined, clock), s4 = new MemStore();
  for (const [tag, n] of [["f", 3], ["g", 2], ["h", 4]]) assert.ok((await acceptSubmission(s4, lookup, await body("alice", files(tag, n)), new Date(), { seqMark: each })).ok);
  assert.deepEqual([puts4, JSON.parse(st4.get(SEQ_MARK_KEY)).seq], [3, 9]);
  s4.receipts = s4.receipts.slice(0, 8);   // one receipt lost: seen
  const lost1 = await acceptSubmission(s4, lookup, await body("alice", { "proofs/zz7.lean": "zz7" }), new Date(), { seqMark: kvSeqMark(() => kv4, undefined, clock) });
  assert.deepEqual([lost1.status, lost1.error], [503, "receipt_log_behind"]);
});

test("the earliest view: one cache key per set of paths and author; a 200-path read is three queries", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const k = await earliestCacheKey(["proofs/b.lean", "proofs/a.lean", "proofs/b.lean"], "Alice");
  assert.equal(k, await earliestCacheKey(["proofs/a.lean", "proofs/b.lean"], "alice"));
  assert.notEqual(k, await earliestCacheKey(["proofs/a.lean", "proofs/b.lean"], ""));
  assert.notEqual(k, await earliestCacheKey(["proofs/a.lean"], "alice"));
  assert.ok(k.length < 120 && EARLIEST_TTL >= 15 && EARLIEST_TTL <= 30);
  const db = new sqlite.DatabaseSync(":memory:");
  const inner = d1(db);
  let n = 0;
  const counting = { ...inner, prepare: (sql) => { if (/FROM sub_receipts r JOIN sub_queue q/.test(sql)) n++; return inner.prepare(sql); } };
  const s = new D1SubmitStore(counting);
  await s.init();
  const paths = Array.from({ length: 200 }, (_, i) => `proofs/p${i}.lean`);
  await s.earliestOutstandingAll(paths);
  assert.equal(n, 3);
  n = 0;
  await s.earliestOutstanding(paths, "alice");
  assert.equal(n, 3);
});

// --- review of the door (sitemax/review-door, F2-F6; F1 is covered by the storage reservations above) ---------------

test("door review F2: a key removed from GitHub stops signing within minutes; an emptied list reaches KV", async () => {
  let t = Date.now(), served = ED.pub;
  const store = new Map(), puts = [];
  const kv = { async get(k) { return store.has(k) ? JSON.parse(store.get(k)) : null; }, async put(k, v) { puts.push(JSON.parse(v).keys.length); store.set(k, v); } };
  const keys = githubKeyLookup(() => kv, async () => new Response(served, { status: 200 }), () => t);
  const s = new MemStore();
  assert.equal((await acceptSubmission(s, keys, await body("alice", { "proofs/r1.lean": "1" }), new Date(t))).ok, true);
  served = OTHER.pub;   // the owner swaps the key on GitHub
  t += 11 * 60_000;
  const time = () => new Date(t).toISOString().replace(/\.\d+Z$/, "Z");
  const r = await acceptSubmission(s, keys, await body("alice", { "proofs/r2.lean": "2" }, ED.key, { time: time() }), new Date(t));
  assert.equal(r.error, "key_not_on_github", "a key removed from the account 11 minutes ago still signs");
  // every key removed: the empty list is written to KV, so another isolate (reading KV) refuses it too
  served = "";
  t += 11 * 60_000;
  assert.deepEqual(await keys("alice", true), []);
  assert.equal(puts.at(-1), 0, "an emptied key list was not written to KV");
  const other = githubKeyLookup(() => kv, async () => { throw new Error("GitHub down"); }, () => t + 60_000);
  assert.deepEqual(await other("alice", true), [], "another isolate still serves the removed key from KV");
  // GitHub unreadable: the last copy serves up to 48 hours (documented), then nothing
  const later = githubKeyLookup(() => kv, async () => { throw new Error("GitHub down"); }, () => t + 49 * 3600_000);
  assert.equal(await later("alice", true), null);
  // a handle that never had keys still costs no KV write
  const n0 = puts.length;
  const none = githubKeyLookup(() => kv, async () => new Response("", { status: 404 }), () => t);
  assert.deepEqual(await none("nobody-here", true), []);
  assert.equal(puts.length, n0);
});

test("door review F3: a submission within the limits, as tools/oma.sh sends it, fits the body cap; the cap keeps two requests in memory", async () => {
  const { SUBMIT_BODY_MAX } = await import("../lib/submitcore.ts");
  // ~4 copies of the body per request (bytes, text, parsed strings): two at once must stay under ~80 MB of a 128 MB isolate
  assert.ok(SUBMIT_BODY_MAX * 4 * 2 <= 82_000_000, `a ${SUBMIT_BODY_MAX}-byte cap lets two requests take more than ~80 MB`);
  const lean = "  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx⟩⟩\n  · simp only [← mul_assoc] at h ⊢\n";
  const files = {};
  let total = 0;
  for (let i = 0; total + 1_800_000 <= LIMITS.totalBytes; i++) {
    const c = lean.repeat(Math.floor(1_800_000 / enc.encode(lean).length)); files[`proofs/u${i}.lean`] = c; total += enc.encode(c).length;
  }
  // as tools/oma.sh writes it: json.dump(..., ensure_ascii=False), UTF-8 as is
  const fj = join(dir, "files.json");
  writeFileSync(fj, JSON.stringify(files));
  const py = execFileSync("python3", ["-I", "-c", 'import json,sys; sys.stdout.write(json.dumps({"manifest": "m" * 64000, "signature": "s" * 400, "files": json.load(open(sys.argv[1], encoding="utf-8"))}, ensure_ascii=False))', fj], { encoding: "utf8", maxBuffer: 64e6 });
  const req = new Request("https://x/api/submit", { method: "POST", body: py });
  const got = await readLimited(req, SUBMIT_BODY_MAX);
  assert.notEqual(got, null, `a ${total}-byte submission is ${enc.encode(py).length} bytes of JSON, over the ${SUBMIT_BODY_MAX}-byte cap`);
  assert.deepEqual(JSON.parse(got).files, files);
  // a body read without Content-Length, in small chunks, comes back whole
  const chunks = enc.encode(py), stream = new ReadableStream({ start(c) { for (let o = 0; o < chunks.length; o += 70_001) c.enqueue(chunks.subarray(o, o + 70_001)); c.close(); } });
  assert.equal(await readLimited(new Request("https://x", { method: "POST", body: stream, duplex: "half" }), SUBMIT_BODY_MAX), py);
  // tools/oma.sh keeps UTF-8 in both json.dump calls, and checks the body against the cap before sending
  const oma = readFileSync(new URL("../tools/oma.sh", import.meta.url), "utf8");
  assert.equal((oma.match(/json\.dump\(.*\n?.*ensure_ascii=False\)/g) ?? []).length, 2, "tools/oma.sh's two json.dump calls keep UTF-8 as is");
  assert.match(oma, new RegExp(`OMA_SITE_BODY_MAX:-${SUBMIT_BODY_MAX}\\}`), "tools/oma.sh checks the body against SUBMIT_BODY_MAX");
});

test("door review F4: a security-key (FIDO) signature gets 400 unsupported_key_type with a hint", async () => {
  const u32 = (v) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, v); return b; };
  const str = (b) => { b = typeof b === "string" ? enc.encode(b) : b; return Uint8Array.from([...u32(b.length), ...b]); };
  const cat = (...p) => Uint8Array.from(p.flatMap((x) => [...x]));
  const pk = cat(str("sk-ssh-ed25519@openssh.com"), str(new Uint8Array(32).fill(7)), str("ssh:"));
  const sigBlob = cat(str("sk-ssh-ed25519@openssh.com"), str(new Uint8Array(64)), Uint8Array.of(1), u32(5));   // flags and counter after it
  const raw = cat(enc.encode("SSHSIG"), u32(1), str(pk), str(NAMESPACE), str(""), str("sha512"), str(sigBlob));
  const armored = `-----BEGIN SSH SIGNATURE-----\n${btoa(String.fromCharCode(...raw))}\n-----END SSH SIGNATURE-----\n`;
  const m = await manifest("alice", { "proofs/sk.lean": "sk" });
  let read = 0;
  const r = await acceptSubmission(new MemStore(), async () => { read++; return []; }, { manifest: m, signature: armored, files: { "proofs/sk.lean": "sk" } });
  assert.deepEqual([r.status, r.error, read], [400, "unsupported_key_type", 0], JSON.stringify(r));
  assert.match(r.hint, /Ed25519/);
  // trailing bytes after any other signature format are still malformed
  const bad = cat(str("ssh-ed25519"), str(new Uint8Array(64)), Uint8Array.of(1));
  const raw2 = cat(enc.encode("SSHSIG"), u32(1), str(pk), str(NAMESPACE), str(""), str("sha512"), str(bad));
  assert.throws(() => parseSshSig(`-----BEGIN SSH SIGNATURE-----\n${btoa(String.fromCharCode(...raw2))}\n-----END SSH SIGNATURE-----\n`), /bad_signature/);
});

test("door review F5: the signature is checked against the key it carries before GitHub is read", async () => {
  let fetched = 0;
  const keys = githubKeyLookup(() => null, async () => { fetched++; return new Response(ED.pub, { status: 200 }); });
  const a = await body("someone-else", { "proofs/g.lean": "g" }), b = await body("someone-else", { "proofs/h.lean": "h" });
  const r = await acceptSubmission(new MemStore(), keys, { ...a, signature: b.signature });
  assert.equal(r.error, "bad_signature");
  assert.equal(fetched, 0, "GitHub was read for a request whose signature does not verify");
  // a valid signature by a key not on the account: read, then refused for the key
  const c = await body("someone-else", { "proofs/i.lean": "i" }, OTHER.key);
  assert.equal((await acceptSubmission(new MemStore(), keys, c)).error, "key_not_on_github");
  assert.equal(fetched, 1);
});

test("door review F6b: GET /api/queue?view=earliest accepts any path length (PATH_SHAPE_RE), the door 200 characters", () => {
  const route = readFileSync(new URL("../app/api/queue/route.ts", import.meta.url), "utf8");
  assert.match(route, /paths\.every\(\(p\) => PATH_SHAPE_RE\.test\(p\)\)/, "the queue's read validates paths with PATH_SHAPE_RE");
  assert.doesNotMatch(route, /[^_]PATH_RE\b/, "the queue's read uses the door's PATH_RE (200 characters)");
});

test("door review F6: a file name over 200 characters is refused at the door; reads accept any length", async () => {
  const ok = `proofs/${"a".repeat(200)}.lean`, long = `proofs/${"a".repeat(201)}.lean`;
  assert.equal(parseManifest(await manifest("alice", { [ok]: "x" })).files[0].path, ok);
  const lm = await manifest("alice", { [long]: "x" });
  assert.throws(() => parseManifest(lm), /bad_path/);
  const { PATH_SHAPE_RE } = await import("../lib/submitcore.ts");
  assert.ok(PATH_SHAPE_RE.test(long));
});

// --- review of the queue (sitemax/review-queue, B1 and B2; B3 is in tests/test_site_batch.sh, 3c) --------------------

test("queue review B1: a lease that lapses is not a failed attempt; a lapsing submission is claimed alone, then quarantined until a maintainer releases it", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  assert.deepEqual([LAPSES_ALONE, LAPSES_ALONE_MAX], [2, 2]);
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  // x: a submission that kills the runner; y and z: honest ones, claimed with it at first
  const x = await acceptSubmission(s, lookup, await body("alice", { "proofs/lapse.lean": "lapse" }), t0, { live: true });
  const y = await acceptSubmission(s, lookup, await body("bob", { "proofs/y.lean": "y" }, OTHER.key), t0, { live: true });
  const z = await acceptSubmission(s, lookup, await body("bob", { "proofs/z.lean": "z" }, OTHER.key), t0, { live: true });
  const [sx, sy, sz] = [x, y, z].map((r) => r.receipts[0].seq);
  const st = (q) => ({ ...db.prepare("SELECT state, attempts, reason FROM sub_queue WHERE seq = ?").get(q) });
  let at = t0, k = 0;
  const claim = async (later = true) => { if (later) at = new Date(at.getTime() + 2 * 3600_000); const c = `claimlapse${k++}`; return [c, (await s.claim(10, 8e6, c, 3600, at, FAR)).map((f) => f.seq)]; };
  // 1 lapse: claimed again as before, with the others, and not an attempt
  let [c, got] = await claim();
  assert.deepEqual(got, [sx, sy, sz]);
  [c, got] = await claim();   // (the first claim's lease ran out: its job died)
  assert.deepEqual(got, [sx, sy, sz], "after one lapse the files are claimed again together");
  assert.equal(st(sx).attempts, 1, "a lapsed lease counted as an attempt");
  // each lapse is a "mark" keep, from its first: the claim's order and the 96 h backstop see it
  assert.deepEqual({ ...db.prepare("SELECT n, kept, first_at FROM sub_keeps WHERE seq = ?").get(sx) }, { n: 0, kept: 1, first_at: new Date(t0.getTime() + 4 * 3600_000).toISOString() });
  // a checker fault after it: back in the queue (one fault, not a lapse plus a fault)
  assert.deepEqual(await s.report(c, [{ seq: sz, outcome: "fault", reason: "sandbox unavailable" }], at), [{ seq: sz, ok: true }]);
  assert.equal(st(sz).state, "queued");
  // the second lapse (x and y were in the lapsed claim): each claimed ALONE from now on, nothing else in its claim
  [c, got] = await claim();
  assert.deepEqual(got, [sx], "a submission lapsed twice is claimed alone");
  const [cy, gy] = await claim(false);   // (at the same time: x's claim still runs)
  assert.deepEqual(gy, [sy], "and so is every other one that lapsed twice, each in its own claim");
  assert.deepEqual(await s.report(cy, [{ seq: sy, outcome: "landed", sha: "e".repeat(40) }], at), [{ seq: sy, ok: true }]);
  const [cz, gz] = await claim(false);
  assert.deepEqual(gz, [sz], "a submission that lapsed once is claimed as before");
  assert.deepEqual(await s.report(cz, [{ seq: sz, outcome: "landed", sha: "e".repeat(40) }], at), [{ seq: sz, ok: true }]);
  // x's alone claims lapse twice: quarantined, never claimed again, its path claim released
  [c, got] = await claim();
  assert.deepEqual(got, [sx], "claimed alone again after its first lapse alone");
  [c, got] = await claim();
  assert.deepEqual(got, [], "a submission whose claims lapsed twice while alone was claimed again");
  assert.equal(st(sx).state, "quarantined");
  assert.match(st(sx).reason, /quarantined/);
  [c, got] = await claim();
  assert.deepEqual(got, []);
  // visible as such (the view /r/<seq> and /api/submissions/<id> show); y and z unaffected
  const view = (await s.submission(x.submission)).receipts.find((r) => r.seq === sx);
  assert.equal(view.state, "quarantined");
  assert.match(view.reason, /maintainer/);
  assert.deepEqual([st(sy).state, st(sz).state], ["landed", "landed"]);
  // parked, not holding anyone back: out of the filing order, and its file receivable from another author
  assert.equal((await s.earliestOutstanding(["proofs/lapse.lean"], "carol")).get("proofs/lapse.lean"), undefined);
  const copy = await acceptSubmission(s, lookup, await body("bob", { "proofs/lapse.lean": "lapse" }, OTHER.key, { time: at.toISOString().replace(/\.\d+Z$/, "Z") }), at, { live: true });
  assert.deepEqual([copy.receipts?.length, copy.rejected], [1, []], `a quarantined receipt still holds its path claim: ${JSON.stringify(copy)}`);
  [c, got] = await claim();
  assert.deepEqual(got, [copy.receipts[0].seq], "a later receipt at the quarantined receipt's path is held back by it");
  assert.deepEqual(await s.report(c, [{ seq: copy.receipts[0].seq, outcome: "rejected", reason: "x" }], at), [{ seq: copy.receipts[0].seq, ok: true }]);
  // the backstops leave it parked
  at = new Date(at.getTime() + 30 * 86_400_000);
  [c, got] = await claim();
  assert.equal(st(sx).state, "quarantined");
  // a maintainer's release (POST /api/queue {action: "release", seq}): claimable again, with others (lapses forgotten)
  assert.deepEqual(await s.releaseQuarantine(sy, at), [], "only a quarantined receipt is released");
  assert.deepEqual(await s.releaseQuarantine(sx, at), [sx]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_keeps WHERE seq = ?").get(sx).n, 0, "a release left the lapses' keeps (the backstop would end it at once)");
  assert.equal(st(sx).state, "queued");
  const w = await acceptSubmission(s, lookup, await body("bob", { "proofs/w.lean": "w" }, OTHER.key, { time: at.toISOString().replace(/\.\d+Z$/, "Z") }), at, { live: true });
  [c, got] = await claim();
  assert.deepEqual(got, [sx, w.receipts[0].seq], "a released receipt is claimed again, with others");
  assert.equal((await s.submission(x.submission)).receipts[0].state, "queued");
  // tools/site_batch.sh counts a blocked file's week from its first claim (the claims listed with it): neither its
  // lapses nor its release from quarantine forget an earlier claim, so neither starts its week again
  const again = (await s.claim(10, 8e6, c, 3600, at, FAR)).find((f) => f.seq === sx);
  for (const k of ["claimlapse0", "claimlapse1", "claimlapse2", c]) {
    assert.ok(again.claims.includes(k), `claim ${k} forgotten after lapses and a release: ${JSON.stringify(again.claims)}`);
  }
});

test("queue review N2: a lapse is a keep: a receipt whose claims keep lapsing, never landed, ends at the 96 h backstop", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const x = await acceptSubmission(s, lookup, await body("alice", { "proofs/n2.lean": "n2" }), t0, { live: true });
  const sx = x.receipts[0].seq;
  assert.deepEqual((await s.claim(10, 8e6, "claimn2aaaa", 3600, t0, FAR)).map((f) => f.seq), [sx]);
  // its job dies; the next claim (2 h later) finds the lapse: a keep from then
  const t1 = new Date(t0.getTime() + 2 * 3600_000);
  assert.deepEqual((await s.claim(10, 8e6, "claimn2bbbb", 3600, t1, FAR)).map((f) => f.seq), [sx]);
  assert.equal(db.prepare("SELECT first_at FROM sub_keeps WHERE seq = ?").get(sx).first_at, t1.toISOString());
  // deferred since (an earlier pull request, say), never landed: KEEP_MAX_HOURS after the lapse, rejected
  await s.report("claimn2bbbb", [{ seq: sx, outcome: "defer", reason: "an earlier pull request", retryAt: t1.toISOString() }], t1);
  assert.deepEqual(await s.claim(10, 8e6, "claimn2cccc", 3600, new Date(t1.getTime() + (KEEP_MAX_HOURS - 1) * 3600_000), "2000-01-01T00:00:00Z"), []);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(sx).state, "queued");
  assert.deepEqual(await s.claim(10, 8e6, "claimn2dddd", 3600, new Date(t1.getTime() + (KEEP_MAX_HOURS + 1) * 3600_000), FAR), []);
  const row = db.prepare("SELECT state, reason FROM sub_queue WHERE seq = ?").get(sx);
  assert.equal(row.state, "rejected");
  assert.match(row.reason, /not landed within 96 hours/);
});

test("queue review B2: receipt times never go back along the chain (a slow request committed after a faster one)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t12 = new Date(), t10 = new Date(t12.getTime() - 2000);
  // bob's request arrived at t12 and was receipted first; alice's arrived at t10 but was slower (GitHub's key list,
  // hashing, a moved chain) and is receipted after it
  const b = await acceptSubmission(s, lookup, await body("bob", { "proofs/m.lean": "bob" }, OTHER.key), t12, { live: true });
  const a = await acceptSubmission(s, lookup, await body("alice", { "proofs/m.lean": "alice" }), t10, { live: true });
  assert.ok(a.ok && b.ok, JSON.stringify([a, b]));
  const rs = await s.receiptsAfter(0, 10);
  assert.deepEqual(rs.map((r) => r.handle), ["bob", "alice"]);
  assert.ok(rs[1].receivedAt >= rs[0].receivedAt, `receipt ${rs[1].seq} at ${rs[1].receivedAt} before receipt ${rs[0].seq} at ${rs[0].receivedAt}`);
  // so the earliest outstanding receipt of a path (by number: the batch job's order) is also the earliest by time (the
  // order the merger and the batches compare with a pull request's opening time)
  const e = (await s.earliestOutstanding(["proofs/m.lean"], "carol")).get("proofs/m.lean");
  assert.equal(e.receivedAt, rs.map((r) => r.receivedAt).sort()[0]);
  assert.equal(await verifyChain(rs), true);
});

// --- review of landing and credit (sitemax/review-landing, 4) --------------------------------------------------------

test("landing review 4: a credit the ledger refused for good is recorded as such and never owed again", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  assert.deepEqual(parseCredits([{ seq: 4, credit: "refused" }, { seq: 5, credit: "paid" }]), [{ seq: 4, credit: "refused" }]);
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const a = await acceptSubmission(s, lookup, await body("alice", { "statements/r1.lean": "sr1", "statements/r2.lean": "sr2" }), t0, { live: true });
  assert.ok(a.ok);
  assert.equal((await s.claim(10, 8e6, "claimrefuse", 3600, t0, FAR)).length, 2);
  await s.report("claimrefuse", a.receipts.map((r) => ({ seq: r.seq, outcome: "landed", sha: "c".repeat(40) })), t0);
  const [r1, r2] = a.receipts.map((r) => r.seq);
  assert.equal(await s.credit(parseCredits([{ seq: r1, credit: "refused" }, { seq: r2, credit: "owed" }]), t0), 2);
  // owed comes back in two hours; refused never
  assert.deepEqual((await s.owed(new Date(t0.getTime() + 30 * 86400_000), 100)).map((f) => f.seq), [r2]);
  assert.deepEqual({ ...db.prepare("SELECT credit, credit_due FROM sub_queue WHERE seq = ?").get(r1) }, { credit: "refused", credit_due: null });
});

test("the D1 store: the one-time fills of sub_taken and sub_claim_files run only while their table is empty", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/fill.lean": "fill" }), new Date(), { live: true });
  assert.equal(r.ok, true, JSON.stringify(r));
  db.prepare("UPDATE sub_queue SET claim = 'c-fill' WHERE seq = ?").run(r.receipts[0].seq);
  // an isolate starting on a database whose tables are filled: no fill statement runs
  const seen = [];
  const spy = (inner) => ({ ...inner, prepare: (sql) => { seen.push(sql); return inner.prepare(sql); } });
  db.exec("INSERT OR IGNORE INTO sub_claim_files (claim, seq) SELECT claim, seq FROM sub_queue WHERE claim IS NOT NULL");
  await new D1SubmitStore(spy(d1(db))).init();
  assert.equal(seen.filter((q) => /^INSERT OR IGNORE INTO sub_(taken|claim_files)/.test(q)).length, 0, "a fill ran on filled tables");
  // empty tables (a database from before them): both are filled once, as before
  db.exec("DELETE FROM sub_taken; DELETE FROM sub_claim_files");
  await new D1SubmitStore(d1(db)).init();
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_taken WHERE path = 'proofs/fill.lean'").get().n, 1);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_claim_files WHERE claim = 'c-fill'").get().n, 1);
});
test("the queue: a submission over the share kept only by its claims' lapses is tried again before the backstop, fresh ones waiting (4 Dec, receipt 6024)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(), H = (h) => new Date(t0.getTime() + h * 3600_000);
  keysOf.carol = OTHER.pub;
  const files = {}; for (let j = 0; j < 40; j++) files[`statements/lx${j}.lean`] = `lapsed ${j}`;
  const a = await acceptSubmission(s, lookup, await body("alice", files), t0, { live: true });
  const al = new Set(a.receipts.map((r) => r.seq));
  // its claim lapses (the job died: no report); the next claim's sweep keeps its files ("mark") and counts the lapse
  const c0 = await s.claim(100, 8e6, "claimlx0", 3600, t0, FAR);
  assert.equal(c0.filter((f) => al.has(f.seq)).length, 40);
  // fresh single-file submissions from another author, received before that keep, deferred every claim (filing order)
  const cl = [];
  for (let j = 0; j < 40; j++) cl.push((await acceptSubmission(s, lookup, await body("carol", { [`statements/cx${j}.lean`]: `c${j}` }, OTHER.key), t0, { live: true })).receipts[0].seq);
  db.exec(`UPDATE sub_receipts SET received_at = '${H(-1).toISOString()}' WHERE seq IN (${cl.join(",")})`);
  const claimAt = async (id, h) => { const g = await s.claim(10, 8e6, id, 3600, H(h), FAR); await s.report(id, g.map((f) => al.has(f.seq)
    ? { seq: f.seq, outcome: "landed", sha: "e".repeat(40) } : { seq: f.seq, outcome: "defer", retryAt: H(h).toISOString(), reason: "an earlier open pull request" }), H(h)); return g; };
  await claimAt("claimlx1", 1.5);
  assert.equal(db.prepare(`SELECT COUNT(*) AS n FROM sub_keeps WHERE seq IN (${[...al].join(",")})`).get().n, 40, "the lapse kept its files");
  // within CLAIM_STARVE_OVERDUE_HOURS of its first keep: still behind the fresh ones that waited longer (as before)
  const mid = await claimAt("claimlx2", 26);
  assert.equal(mid.filter((f) => al.has(f.seq)).length, 0, "not ahead of fresh submissions that waited longer, yet");
  // after: the starvation guard takes it, whole, long before the backstop (KEEP_MAX_HOURS from its first keep)
  const late = await claimAt("claimlx3", 49.6);
  assert.equal(late.filter((f) => al.has(f.seq)).length, 40, "an overdue starved submission is tried again");
  assert.equal(db.prepare(`SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'landed' AND seq IN (${[...al].join(",")})`).get().n, 40);
});

test("the queue: second tries (sub_slow): counted from a slow deferral, given in the claim, shown on the receipt with a fixed note", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const a = await acceptSubmission(s, lookup, await body("alice", { "proofs/p.lean": "alice's slow p" }), t0, { live: true });
  assert.ok(a.ok);
  const first = await s.claim(1, 8e6, "claimslow01", 3600, t0, FAR);
  assert.deepEqual(first.map((f) => [f.seq, f.slow, f.attempts, f.runnerFaults]), [[1, 0, 1, 0]]);
  const soon = new Date(t0.getTime() + 600_000);
  const results = parseResults([{ seq: 1, outcome: "defer", retryAt: soon.toISOString(), reason: "second try: its first check ran over its time limit", slow: true }]);
  assert.equal(results[0].slow, true);
  assert.equal(parseResults([{ seq: 1, outcome: "defer", retryAt: soon.toISOString(), reason: "x", slow: "yes" }])[0].slow, undefined, "only slow: true counts");
  assert.equal(parseResults([{ seq: 1, outcome: "rejected", reason: "x", slow: true }])[0].slow, undefined, "only on a deferral");
  assert.deepEqual(await s.report("claimslow01", results, t0), [{ seq: 1, ok: true }]);
  assert.deepEqual(await s.report("claimslow01", results, t0), [{ seq: 1, ok: false }], "the same report again: no longer held");
  assert.equal(db.prepare("SELECT n FROM sub_slow WHERE seq = 1").get().n, 1, "counted once, with the release");
  // the receipt: the fixed note, not the job's text
  let view = await s.submission(a.submission);
  assert.deepEqual([view.receipts[0].state, view.receipts[0].reason], ["queued", SECOND_TRY_NOTE]);
  // a later deferral for another reason (filing order) does not erase the count
  const c2 = await s.claim(1, 8e6, "claimslow02", 3600, soon, FAR);
  assert.deepEqual(c2.map((f) => [f.seq, f.slow]), [[1, 1]]);
  const later = new Date(soon.getTime() + 600_000);
  await s.report("claimslow02", parseResults([{ seq: 1, outcome: "defer", retryAt: later.toISOString(), reason: "an earlier pull request" }]), soon);
  const c3 = await s.claim(1, 8e6, "claimslow03", 3600, later, FAR);
  assert.deepEqual(c3.map((f) => [f.seq, f.slow]), [[1, 1]], "the count survives other deferrals");
  // a report from a claim that does not hold the file counts nothing
  await s.report("claimother1", parseResults([{ seq: 1, outcome: "defer", retryAt: later.toISOString(), reason: "x", slow: true }]), later);
  assert.equal(db.prepare("SELECT n FROM sub_slow WHERE seq = 1").get().n, 1);
  // it passes a check, then goes back for another reason (slowPassed): its counts are cleared, the note goes away
  const later2 = new Date(later.getTime() + 600_000);
  await s.report("claimslow03", parseResults([{ seq: 1, outcome: "defer", retryAt: later2.toISOString(), reason: "the push was refused", slowPassed: true }]), later);
  assert.equal(db.prepare("SELECT COUNT(*) AS c FROM sub_slow WHERE seq = 1").get().c, 0);
  view = await s.submission(a.submission);
  assert.deepEqual([view.receipts[0].state, view.receipts[0].reason], ["queued", undefined]);
  // a runner failure (no verdict): counted in f, no attempt spent; given back in the claim as runnerFaults
  const c4 = await s.claim(1, 8e6, "claimslow04", 3600, later2, FAR);
  const att = c4[0].attempts;
  const later3 = new Date(later2.getTime() + 600_000);
  await s.report("claimslow04", parseResults([{ seq: 1, outcome: "defer", retryAt: later3.toISOString(), reason: "no verdict", runnerFault: true }]), later2);
  const c5 = await s.claim(1, 8e6, "claimslow05", 3600, later3, FAR);
  assert.deepEqual([c5[0].slow, c5[0].runnerFaults, c5[0].attempts], [0, 1, att], "a runner failure spends no attempt");
  view = await s.submission(a.submission);
  assert.equal(view.receipts[0].reason, undefined, "no second-try note for a runner failure alone");
  // a claim that does not hold the file: runnerFault and slowPassed change nothing
  await s.report("claimother2", parseResults([{ seq: 1, outcome: "defer", retryAt: later3.toISOString(), reason: "x", runnerFault: true }]), later3);
  await s.report("claimother2", parseResults([{ seq: 1, outcome: "defer", retryAt: later3.toISOString(), reason: "x", slowPassed: true }]), later3);
  const counts = () => { const r = db.prepare("SELECT n, f FROM sub_slow WHERE seq = 1").get(); return r ? [r.n, r.f] : null; };
  assert.deepEqual(counts(), [0, 1]);
  // each counter adds to the row and keeps the other: runnerFault again (f + 1), slow after it, runnerFault after slow
  let t = later3, k = 5;
  const step = async (flags) => {
    const next = new Date(t.getTime() + 600_000);
    assert.deepEqual(await s.report(`claimslow0${k}`, parseResults([{ seq: 1, outcome: "defer", retryAt: next.toISOString(), reason: "r", ...flags }]), t), [{ seq: 1, ok: true }]);
    t = next; k += 1;
    return await s.claim(1, 8e6, `claimslow0${k}`, 3600, t, FAR);
  };
  let c = await step({ runnerFault: true });
  assert.deepEqual(counts(), [0, 2]);
  assert.deepEqual([c[0].slow, c[0].runnerFaults, c[0].attempts], [0, 2, att]);
  c = await step({ slow: true });
  assert.deepEqual(counts(), [1, 2], "slow after runner failures keeps f");
  c = await step({ runnerFault: true });
  assert.deepEqual(counts(), [1, 3], "a runner failure after slow keeps n");
  assert.deepEqual([c[0].slow, c[0].runnerFaults], [1, 3]);
  // a pass clears both counts at once
  c = await step({ slowPassed: true });
  assert.equal(counts(), null);
  assert.deepEqual([c[0].slow, c[0].runnerFaults], [0, 0]);
  // only literal true counts, and only on a deferral
  for (const flag of ["runnerFault", "slowPassed"]) {
    assert.equal(parseResults([{ seq: 1, outcome: "defer", retryAt: t.toISOString(), reason: "x", [flag]: "true" }])[0][flag], undefined, `only ${flag}: true counts`);
    assert.equal(parseResults([{ seq: 1, outcome: "defer", retryAt: t.toISOString(), reason: "x", [flag]: 1 }])[0][flag], undefined);
    assert.equal(parseResults([{ seq: 1, outcome: "fault", reason: "x", [flag]: true }])[0][flag], undefined, `${flag} only on a deferral`);
    assert.equal(parseResults([{ seq: 1, outcome: "defer", retryAt: t.toISOString(), reason: "x", [flag]: true }])[0][flag], true);
  }
  await s.report(`claimslow0${k}`, [{ seq: 1, outcome: "rejected", reason: "timeout: checked alone, in a later batch, it ran over its time limit" }], t);
  view = await s.submission(a.submission);
  assert.deepEqual([view.receipts[0].state, view.receipts[0].reason], ["rejected", "timeout: checked alone, in a later batch, it ran over its time limit"]);
});

test("the queue: needsLocal (a job without Lean gave a file back for a hosted runner): a claim with noLocal leaves its submission out, any other claim takes it, a deferral without it clears the mark", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  // alice: a statement and its proof (one submission); bob: a proof of another problem
  const a = await acceptSubmission(s, lookup, await body("alice", { "statements/nl.lean": "alice's nl", "proofs/nl.lean": "alice's p-nl" }), t0, { live: true });
  const b = await acceptSubmission(s, lookup, await body("bob", { "proofs/q.lean": "bob's q" }, OTHER.key), t0, { live: true });
  assert.ok(a.ok && b.ok);
  const [st, pr] = a.receipts.map((r) => r.seq).sort((x, y) => x - y), bq = b.receipts[0].seq;
  const H = (h) => new Date(t0.getTime() + h * 3600_000);
  const c1 = await s.claim(10, 8e6, "claimnl01", 3600, t0, FAR, { noLocal: true });
  assert.deepEqual(c1.map((f) => f.seq).sort((x, y) => x - y), [st, pr, bq], "nothing marked yet: noLocal takes everything");
  // the statement needs a check on a hosted runner; its proof waits with it (no mark); bob's file too, unmarked
  const att = c1.find((f) => f.seq === st).attempts;
  const res = parseResults([
    { seq: st, outcome: "defer", retryAt: H(1).toISOString(), reason: "needs hosted runner: 3 runner failures already", needsLocal: true },
    { seq: pr, outcome: "defer", retryAt: H(1).toISOString(), reason: "its statements/nl.lean waits" },
    { seq: bq, outcome: "defer", retryAt: H(1).toISOString(), reason: "an earlier pull request" },
  ]);
  assert.deepEqual(res.map((r) => r.needsLocal), [true, undefined, undefined]);
  assert.deepEqual(await s.report("claimnl01", res, t0), [{ seq: st, ok: true }, { seq: pr, ok: true }, { seq: bq, ok: true }]);
  assert.deepEqual(db.prepare("SELECT seq FROM sub_needs_local").all().map((r) => r.seq), [st], "only the file reported needsLocal is marked");
  // a claim with noLocal: alice's whole submission is left out (its statement is marked), bob's is taken
  const c2 = await s.claim(10, 8e6, "claimnl02", 3600, H(1.1), FAR, { noLocal: true });
  assert.deepEqual(c2.map((f) => f.seq), [bq], "noLocal: the marked submission left out, whole");
  await s.report("claimnl02", parseResults([{ seq: bq, outcome: "landed", sha: "f".repeat(40) }]), H(1.1));
  // a claim without noLocal (a hosted runner) takes it, whole; no try was spent by the deferral
  const c3 = await s.claim(10, 8e6, "claimnl03", 3600, H(1.2), FAR);
  assert.deepEqual(c3.map((f) => f.seq).sort((x, y) => x - y), [st, pr], "a claim without noLocal takes the marked submission");
  assert.equal(c3.find((f) => f.seq === st).attempts, att, "a needsLocal deferral spends no attempt");
  // the claim's answer carries each file's stored mark (the job keeps it on a deferral unless it checks the file)
  assert.equal(c3.find((f) => f.seq === st).needsLocal, true, "the marked file carries needsLocal");
  assert.equal(c3.find((f) => f.seq === pr).needsLocal, undefined, "its unmarked proof does not");
  // the hosted runner defers it for another reason (no needsLocal): the mark is cleared, noLocal takes it again
  await s.report("claimnl03", parseResults([
    { seq: st, outcome: "defer", retryAt: H(1.3).toISOString(), reason: "the push to main was refused" },
    { seq: pr, outcome: "defer", retryAt: H(1.3).toISOString(), reason: "its statements/nl.lean waits" },
  ]), H(1.2));
  assert.equal(db.prepare("SELECT COUNT(*) AS c FROM sub_needs_local").get().c, 0, "a deferral without needsLocal clears the mark");
  const c4 = await s.claim(10, 8e6, "claimnl04", 3600, H(1.4), FAR, { noLocal: true });
  assert.deepEqual(c4.map((f) => f.seq).sort((x, y) => x - y), [st, pr]);
  assert.ok(c4.every((f) => f.needsLocal === undefined), "the mark cleared: no longer in the claim's answer");
  // a report from a claim that does not hold the file marks nothing
  await s.report("claimother9", parseResults([{ seq: st, outcome: "defer", retryAt: H(2).toISOString(), reason: "x", needsLocal: true }]), H(1.4));
  assert.equal(db.prepare("SELECT COUNT(*) AS c FROM sub_needs_local").get().c, 0);
  // only literal true, only on a deferral
  assert.equal(parseResults([{ seq: st, outcome: "defer", retryAt: H(2).toISOString(), reason: "x", needsLocal: "true" }])[0].needsLocal, undefined);
  assert.equal(parseResults([{ seq: st, outcome: "fault", reason: "x", needsLocal: true }])[0].needsLocal, undefined);
});

test("the queue: needsLocalOnly (a job with Lean whose checking server is down or full): only the submissions with a file marked needsLocal, whole, oldest first, within n; nothing else", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  // alice: a statement and its proof (one submission); bob: a proof; carol: a statement
  const a = await acceptSubmission(s, lookup, await body("alice", { "statements/nlo.lean": "alice's nlo", "proofs/nlo.lean": "alice's p-nlo" }), t0, { live: true });
  const b = await acceptSubmission(s, lookup, await body("bob", { "proofs/q2.lean": "bob's q2" }, OTHER.key), t0, { live: true });
  assert.ok(a.ok && b.ok);
  const [st, pr] = a.receipts.map((r) => r.seq).sort((x, y) => x - y), bq = b.receipts[0].seq;
  const H = (h) => new Date(t0.getTime() + h * 3600_000);
  // nothing marked: a needsLocalOnly claim takes nothing (the rest waits for the checking server)
  assert.deepEqual(await s.claim(10, 8e6, "claimlo00", 3600, t0, FAR, { needsLocalOnly: true }), [], "nothing marked: nothing taken");
  const c1 = await s.claim(10, 8e6, "claimlo01", 3600, t0, FAR, { noLocal: true });
  assert.equal(c1.length, 3);
  await s.report("claimlo01", parseResults([
    { seq: st, outcome: "defer", retryAt: H(1).toISOString(), reason: "needs hosted runner: owed a check alone", needsLocal: true },
    { seq: pr, outcome: "defer", retryAt: H(1).toISOString(), reason: "its statements/nlo.lean waits" },
    { seq: bq, outcome: "defer", retryAt: H(1).toISOString(), reason: "an earlier pull request" },
  ]), t0);
  // before the retry time: nothing (the deferral's retryAt holds for this claim too)
  assert.deepEqual(await s.claim(10, 8e6, "claimlo02", 3600, H(0.5), FAR, { needsLocalOnly: true }), []);
  // after it: alice's whole submission (the marked statement and its proof), never bob's unmarked one
  const c3 = await s.claim(10, 8e6, "claimlo03", 3600, H(1.1), FAR, { needsLocalOnly: true });
  assert.deepEqual(c3.map((f) => f.seq).sort((x, y) => x - y), [st, pr], "needsLocalOnly: the marked submission, whole");
  assert.deepEqual(c3.map((f) => [f.seq, f.needsLocal]).sort((x, y) => x[0] - y[0]), [[st, true], [pr, undefined]], "needsLocalOnly: the stored mark in the answer");
  // checked there (landed): the mark no longer counts; bob's file stays for an ordinary claim
  await s.report("claimlo03", parseResults([{ seq: st, outcome: "landed", sha: "e".repeat(40) }, { seq: pr, outcome: "landed", sha: "e".repeat(40) }]), H(1.1));
  assert.deepEqual(await s.claim(10, 8e6, "claimlo04", 3600, H(1.2), FAR, { needsLocalOnly: true }), [], "landed: no longer taken");
  const c5 = await s.claim(10, 8e6, "claimlo05", 3600, H(1.2), FAR);
  assert.deepEqual(c5.map((f) => f.seq), [bq]);
});

test("the queue: needsLocalOnly claims take turns between authors (round 13, Antigravity 2: SITE_NEEDS_LOCAL_MAX equals CLAIM_SHARE_MIN, so the share never binds)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  // alice: three marked submissions, received first; bob: one, received after them
  const subs = [];
  for (const k of [1, 2, 3]) subs.push(await acceptSubmission(s, lookup, await body("alice", { [`statements/ta${k}.lean`]: `alice's ta${k}` }), t0, { live: true }));
  subs.push(await acceptSubmission(s, lookup, await body("bob", { "statements/tb1.lean": "bob's tb1" }, OTHER.key), t0, { live: true }));
  assert.ok(subs.every((x) => x.ok));
  const [a1, a2, a3, b1] = subs.map((x) => x.receipts[0].seq);
  const H = (h) => new Date(t0.getTime() + h * 3600_000);
  const c1 = await s.claim(10, 8e6, "claimtu01", 3600, t0, FAR, { noLocal: true });
  assert.equal(c1.length, 4);
  await s.report("claimtu01", parseResults([a1, a2, a3, b1].map((seq) => ({ seq, outcome: "defer", retryAt: H(1).toISOString(), reason: "needs hosted runner: owed a check alone", needsLocal: true }))), t0);
  // a claim of 2: alice's oldest, then bob's (his turn), not alice's second
  const c2 = await s.claim(2, 8e6, "claimtu02", 3600, H(1.1), FAR, { needsLocalOnly: true });
  assert.deepEqual(c2.map((f) => f.seq).sort((x, y) => x - y), [a1, b1], "needsLocalOnly: one submission an author while another author has marked work");
  // only alice's left: she takes the rest of the claim (no turn to wait for)
  const c3 = await s.claim(10, 8e6, "claimtu03", 3600, H(1.2), FAR, { needsLocalOnly: true });
  assert.deepEqual(c3.map((f) => f.seq).sort((x, y) => x - y), [a2, a3], "needsLocalOnly: a lone author is not held back");
  // an ordinary claim is not touched by the rule: main's fair share (#202397) already orders the window in turns
  // (alice's first, bob's first, alice's second), so a claim of 2 takes one of each there too
  const d = new sqlite.DatabaseSync(":memory:"), s2 = new D1SubmitStore(d1(d));
  const o = [];
  for (const k of [1, 2]) o.push(await acceptSubmission(s2, lookup, await body("alice", { [`statements/oa${k}.lean`]: `alice's oa${k}` }), t0, { live: true }));
  o.push(await acceptSubmission(s2, lookup, await body("bob", { "statements/ob1.lean": "bob's ob1" }, OTHER.key), t0, { live: true }));
  const c4 = await s2.claim(2, 8e6, "claimtu04", 3600, t0, FAR);
  assert.deepEqual(c4.map((f) => f.seq).sort((x, y) => x - y), [o[0], o[2]].map((x) => x.receipts[0].seq), "an ordinary claim: main's turns");
});

// --- the purge after a main sync (lib/submitstore.ts purgeDead, lib/mainpurge.ts) --------------------------------------
// main_files is the main index's (lib/mainindex.ts, created by the store's schema); normLen and isShorter as there. A
// row is on main only in the load main_sync records (load_gen; LOAD here, both written by these stubs)
const LOAD = 7;
const onMain = async (db, path, content, len = normLen(content), load = LOAD) =>
  db.prepare("INSERT OR REPLACE INTO main_files (path, blob, norm_len, added_at, load_gen) VALUES (?, ?, ?, ?, ?)").run(path, await gitBlobId(enc.encode(content)), len, "2026-12-01T00:00:00Z", load);
// the index's record: complete at `commit`, main observed at `at` (generation gen); mainSync's own bump is tested in mainindex
const indexAt = (db, at, commit = "a".repeat(40), gen = 1) =>
  db.prepare("INSERT OR REPLACE INTO main_sync (k, commit_sha, synced_at, observed_at, pending, pending_at, gen, load_gen) VALUES (1, ?, ?, ?, NULL, NULL, ?, ?)")
    .run(commit, at.toISOString(), at.toISOString(), gen, LOAD);
// the purge as the batch job runs it (lib/mainpurge.ts, tools/site_batch.sh purge_run): the site's candidates, each
// "confirmed" by a job whose main is the site's copy here (o.mainOf(path) -> {blob, normLen} | null overrides it: main
// as the job fetched it), then purgeConfirm; answered as one result
const purge = async (s, now, o = {}) => {
  const { commit = "a".repeat(40), observedAt = now.toISOString(), mainOf, ...rest } = o;
  const offer = await s.purgeCandidates(now, { normLen, shorter: isShorter, ...rest });
  const snap = mainOf ? null : await s.mainSnapshot(offer.candidates.map((c) => c.path), now, 1e15);
  const items = [];
  for (const c of offer.candidates) {
    const m = mainOf ? mainOf(c.path) : snap?.files.get(c.path);
    if (!m) continue;
    if (m.blob === c.gitBlob || !c.path.startsWith("proofs/")) items.push({ seq: c.seq, path: c.path, reason: "already_on_main" });
    else if (typeof c.normLen === "number" && typeof m.normLen === "number" && !isShorter(m.normLen, c.normLen)) items.push({ seq: c.seq, path: c.path, reason: "not_shorter", len: c.normLen, mainLen: m.normLen });
  }
  // (the offer's cursors stored with the confirmations, as the job sends them once it judged the whole offer)
  const done = offer.skipped ? { rejected: [], already_on_main: 0, not_shorter: 0 } : await s.purgeConfirm(now, { ...(items.length ? { commit, observedAt } : {}), items, cursor: offer.cursor, tail: offer.tail });
  return { ...done, candidates: offer.candidates, scanned: offer.scanned, cursor: offer.cursor, tail: offer.tail, tailDone: offer.tailDone, bytes: offer.bytes, ...(offer.skipped ? { skipped: offer.skipped } : {}) };
};

test("the purge after a main sync: queued receipts whose path is on main, or a proof not shorter, are rejected before any claim; anything unsure is left", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date("2026-12-04T00:00:00Z");
  const long = "theorem t : 1 + 1 = 2 := by\n  " + "simp only [Nat.add_eq, Nat.succ_eq_add_one] <;> ".repeat(4) + "rfl\n";
  const time = t0.toISOString().replace(/\.\d+Z$/, "Z");
  const send = async (who, files, key = ED.key) => (await acceptSubmission(s, lookup, await body(who, files, key, { time }), t0, { live: true })).receipts.map((r) => r.seq);
  // h: claimed (and deferred) earlier, the same bytes as main's: it may be its own landing; l: its claims lapsed
  const [h] = await send("alice", { "proofs/held.lean": "held proof" });
  const [cl] = (await s.claim(10, 8e6, "claimpurge0", 3600, t0, FAR)).map((f) => f.seq);
  assert.equal(cl, h);
  await s.report("claimpurge0", [{ seq: h, outcome: "defer", reason: "an earlier pull request", retryAt: t0.toISOString() }], t0);
  const [st] = await send("alice", { "statements/st.lean": "my statement" });
  const [same] = await send("bob", { "proofs/same.lean": "the very proof on main" }, OTHER.key);
  const [notShorter] = await send("bob", { "proofs/ns.lean": long.replace("rfl", "rfl -- a comment does not count") }, OTHER.key);
  const [shorter] = await send("bob", { "proofs/sh.lean": "theorem t : 1 + 1 = 2 := by rfl\n" }, OTHER.key);
  const [unknown] = await send("bob", { "proofs/unk.lean": "unknown length" }, OTHER.key);
  const [absent] = await send("bob", { "proofs/absent.lean": "not on main" }, OTHER.key);
  const [lapsed] = await send("bob", { "reductions/lap.R1.lean": "lapsed" }, OTHER.key);
  db.prepare("INSERT INTO sub_lapses (seq, n, last_at) VALUES (?, 1, ?)").run(lapsed, t0.toISOString());
  await onMain(db, "proofs/held.lean", "held proof");
  await onMain(db, "statements/st.lean", "someone else's statement");
  await onMain(db, "proofs/same.lean", "the very proof on main");
  await onMain(db, "proofs/ns.lean", long);
  await onMain(db, "proofs/sh.lean", long);
  await onMain(db, "proofs/unk.lean", "x", null);
  await onMain(db, "reductions/lap.R1.lean", "theirs");
  await indexAt(db, t0);
  const got = await purge(s, t0, { commit: "a".repeat(40), paths: ["statements/st.lean"] });
  assert.deepEqual(got.rejected, [{ seq: st, reason: "already_on_main" }, { seq: same, reason: "already_on_main" }, { seq: notShorter, reason: "not_shorter" }]);
  assert.deepEqual([got.already_on_main, got.not_shorter], [2, 1]);
  const row = (q) => ({ ...db.prepare("SELECT state, reason FROM sub_queue WHERE seq = ?").get(q) });
  for (const q of [h, shorter, unknown, absent, lapsed]) assert.equal(row(q).state, "queued", `receipt ${q} is left queued`);
  assert.match(row(st).reason, /^already_on_main: already on main: statements\/st\.lean \(main at aaaaaaaaaaaa\)/);
  const len = normLen(long);
  assert.match(row(notShorter).reason, new RegExp(`^not_shorter: already proved: proofs/ns\\.lean is on main.*\\(yours: ${len}, current: ${len}\\)`));
  // as the lane's rejection: its path claim given up (the same bytes are receivable again), no credit
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_taken WHERE seq IN (?, ?, ?)").get(st, same, notShorter).n, 0);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_queue WHERE credit IS NOT NULL").get().n, 0);
  const again = await acceptSubmission(s, lookup, await body("alice", { "statements/st.lean": "my statement" }, ED.key, { time }), t0, { live: true });
  assert.equal(again.receipts.length, 1, "sent again, it is a new receipt (the purge freed its claim)");
  // the claim never hands out a purged receipt
  const claimed = (await s.claim(50, 8e6, "claimpurge1", 3600, new Date(t0.getTime() + 60_000), FAR)).map((f) => f.seq);
  for (const q of [st, same, notShorter]) assert.ok(!claimed.includes(q));
  assert.ok(claimed.includes(again.receipts[0].seq));
  // a second sync: nothing more (the resent receipt is held by a claim: never purged, the lane decides it)
  const twice = await purge(s, t0, { paths: ["statements/st.lean"] });
  assert.deepEqual(twice.rejected, []);
  assert.equal(row(again.receipts[0].seq).state, "claimed");
});

test("the purge after a main sync is bounded: at most `limit` rejections and a window of `scan` receipts a call, the cursor sweeping the whole queue", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date("2026-12-04T00:00:00Z");
  const seqs = [], time = t0.toISOString().replace(/\.\d+Z$/, "Z");
  for (let i = 0; i < 7; i++) seqs.push(...(await acceptSubmission(s, lookup, await body(i % 2 ? "alice" : "bob", { [`statements/b${i}.lean`]: `s${i}` }, i % 2 ? ED.key : OTHER.key, { time }), t0, { live: true })).receipts.map((r) => r.seq));
  for (const i of [1, 2, 3, 4, 6]) await onMain(db, `statements/b${i}.lean`, `theirs ${i}`);
  await indexAt(db, t0);
  const reads = [];
  let sweeps = 0;
  for (let k = 0; k < 6; k++) {
    const r = await purge(s, t0, { limit: 2, scan: 3 });
    assert.ok(r.rejected.length <= 2 && r.scanned <= 3, JSON.stringify(r));
    reads.push(...r.rejected.map((x) => x.seq));
    if (r.cursor === 0) sweeps++;
  }
  assert.deepEqual(reads.sort((a, b) => a - b), [1, 2, 3, 4, 6].map((i) => seqs[i]));
  assert.ok(sweeps >= 1, "the cursor went back to the start");
  assert.deepEqual(db.prepare("SELECT seq FROM sub_queue WHERE state = 'queued' ORDER BY seq").all().map((x) => Number(x.seq)), [seqs[0], seqs[5]]);
});

test("the purge fails open: main_files unreadable, or a store without it, leaves the queue as it was; a confirmation that fails rejects nothing", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const { purgeCandidatesAction, purgeConfirmAction } = await import("../lib/mainpurge.ts");
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const [q] = (await acceptSubmission(s, lookup, await body("alice", { "statements/fo.lean": "fo" }), new Date(), { live: true })).receipts.map((r) => r.seq);
  await indexAt(db, new Date(), "b".repeat(40));
  const rule = { normLen, isShorter };
  const conf = { commit: "b".repeat(40), observedAt: new Date().toISOString(), confirmed: [{ seq: q, path: "statements/fo.lean", reason: "already_on_main" }] };
  db.exec("DROP TABLE main_files");   // (unreadable: candidates that fail)
  const r = await purgeCandidatesAction(s, {}, new Date(), rule, async () => true);
  assert.equal(r.status, 200);
  assert.deepEqual([r.body.candidates, r.body.skipped], [[], "failed"]);
  assert.match(r.body.error, /main_files/);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state, "queued");
  db.exec("DROP TABLE sub_lapses");   // (a confirmation that fails: its transaction writes nothing)
  const c = await purgeConfirmAction(s, conf, new Date(), rule, async () => true);
  assert.deepEqual([c.status, c.body.rejected, c.body.skipped], [200, [], "failed"]);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state, "queued");
  assert.equal((await purgeCandidatesAction({}, {}, new Date(), rule, async () => true)).body.skipped, "unsupported");
  assert.equal((await purgeConfirmAction({}, conf, new Date(), rule, async () => true)).body.skipped, "unsupported");
});

test("the D1 store's index snapshot at the door: one batch, null while a sync is in progress or stale; the route's reader", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date("2026-12-04T00:00:00Z"), C1 = "1".repeat(40), C2 = "2".repeat(40);
  const st = "theorem dsn : Prop := False\n";
  const blob = await gitBlobId(enc.encode(st));
  const chunk = (o) => ({ base: null, expect: null, syncId: "sync-door-1", seq: 1, reset: false, more: false, observedAt: t0.toISOString(), added: [], removed: [], expectSync: null, ...o });
  assert.equal(await s.mainSync(chunk({ commit: C1, reset: true, added: [{ path: "statements/dsn.lean", blob, normLen: 10, addedAt: t0.toISOString() }] }), t0), "ok");
  const reader = async (paths) => { const x = await s.mainSnapshot(paths, t0); return x ? { commit: x.commit, files: x.files, normLen, isShorter } : null; };
  const f = { "statements/dsn.lean": "theorem dsn : Prop := True\n" };
  const r = await acceptSubmission(s, lookup, await body("alice", f, ED.key, { time: t0.toISOString().replace(/\.\d+Z$/, "Z") }), t0, { live: true, main: reader });
  assert.deepEqual(r.rejected, []);
  assert.equal(r.receipts.length, 1);
  assert.deepEqual(r.mainHints, [{ path: "statements/dsn.lean", reason: "already_on_main", mainCommit: C1 }]);
  // a delta under way (pending): no snapshot, no hint
  // (observed a second later: two observations of different commits in one second are unordered, lib/mainindex.ts)
  assert.equal(await s.mainSync(chunk({ commit: C2, base: C1, syncId: "sync-door-2", more: true, observedAt: new Date(t0.getTime() + 1000).toISOString(), removed: ["statements/dsn.lean"] }), new Date(t0.getTime() + 1000)), "ok");
  assert.equal(await s.mainSnapshot(["statements/dsn.lean"], t0), null);
  const r2 = await acceptSubmission(s, lookup, await body("alice", { "statements/dsn.lean": "theorem dsn : Prop := True -- again\n" }, ED.key, { time: t0.toISOString().replace(/\.\d+Z$/, "Z") }), t0, { live: true, main: reader });
  assert.equal(r2.receipts.length, 1);
  assert.equal("mainHints" in r2, false);
});

// --- the purge, round 2: never a receipt ever claimed or lapsed; the index generation; budgets; the cursor; the gate ---
// a d1() whose batch runs `before` first (what another request does between the purge's reads and its writes)
function d1Hooked(db, hook) {
  const base = d1(db);
  const tag = (st, sql) => ({ ...st, _sql: sql, bind: (...a) => tag(st.bind(...a), sql) });
  return {
    prepare: (sql) => tag(base.prepare(sql), sql),
    async batch(stmts) {   // (the purge's writes: the batch that moves its cursor)
      if (hook.before && stmts.some((x) => /purge_after/.test(x._sql))) { const f = hook.before; hook.before = null; f(); }
      return base.batch(stmts);
    },
  };
}
// a d1() that records the SQL of each read (and its JSON parameter), to see which bodies were read
function d1Logged(db, log) {
  const base = d1(db);
  const wrap = (st, sql) => ({ ...st, bind: (...a) => wrap(st.bind(...a), sql), all: async () => { log.push({ sql, args: st._args }); return st.all(); }, _args: st._args });
  return { ...base, prepare: (sql) => { const st = base.prepare(sql); const w = wrap(st, sql); const bind = (...a) => { const b = st.bind(...a); return { ...wrap(b, sql), _args: a, all: async () => { log.push({ sql, args: a }); return b.all(); }, first: async () => { log.push({ sql, args: a }); return b.first(); } }; }; return { ...w, bind }; } };
}
const sendAt = (s, t) => async (who, files, key) => (await acceptSubmission(s, lookup, await body(who, files, key, { time: t.toISOString().replace(/\.\d+Z$/, "Z") }), t, { live: true })).receipts.map((r) => r.seq);

test("the purge never rejects a receipt that any claim ever held or whose lease lapsed, whatever its bytes (a lost reply, a released quarantine)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const log = [];
  const s = new D1SubmitStore(d1Logged(db, log));
  const t0 = new Date("2026-12-04T00:00:00Z");
  const send = sendAt(s, t0);
  const long = "theorem t : 1 + 1 = 2 := by\n  " + "simp only [Nat.add_eq, Nat.succ_eq_add_one] <;> ".repeat(4) + "rfl\n";
  // claimed then deferred (a push whose reply was lost: its landing may be the very commit main has now), other bytes
  const [cst] = await send("alice", { "statements/cst.lean": "my statement" });
  const [cpr] = await send("alice", { "proofs/cpr.lean": long + "-- mine\n" });
  const c0 = (await s.claim(10, 8e6, "claimrr0", 3600, t0, FAR)).map((f) => f.seq);
  assert.deepEqual(c0.sort((a, b) => a - b), [cst, cpr]);
  await s.report("claimrr0", [cst, cpr].map((seq) => ({ seq, outcome: "defer", reason: "push answer lost", retryAt: t0.toISOString() })), t0);
  // claimed, lapsed, quarantined and released by a maintainer: its lapses forgotten, its claim not
  const [rel] = await send("bob", { "reductions/rel.R1.lean": "released" }, OTHER.key);
  db.prepare("INSERT INTO sub_claim_files (claim, seq) VALUES ('claimold', ?)").run(rel);
  db.prepare("INSERT INTO sub_lapses (seq, n, last_at) VALUES (?, 3, ?)").run(rel, t0.toISOString());
  db.prepare("UPDATE sub_queue SET state = 'quarantined' WHERE seq = ?").run(rel);
  assert.deepEqual(await s.releaseQuarantine(rel, t0), [rel]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_lapses WHERE seq = ?").get(rel).n, 0);
  // lapsed only (no claim row: an older store)
  const [lap] = await send("bob", { "proofs/lap.lean": long + "-- lapsed\n" }, OTHER.key);
  db.prepare("INSERT INTO sub_lapses (seq, n, last_at) VALUES (?, 1, ?)").run(lap, t0.toISOString());
  // never claimed: purged
  const [fresh] = await send("bob", { "statements/fresh.lean": "fresh" }, OTHER.key);
  await onMain(db, "statements/cst.lean", "theirs");
  await onMain(db, "proofs/cpr.lean", long);
  await onMain(db, "reductions/rel.R1.lean", "theirs");
  await onMain(db, "proofs/lap.lean", long);
  await onMain(db, "statements/fresh.lean", "theirs");
  await indexAt(db, t0);
  log.length = 0;
  const got = await purge(s, t0, { paths: ["statements/cst.lean", "proofs/cpr.lean", "reductions/rel.R1.lean", "proofs/lap.lean"] });
  assert.deepEqual(got.rejected, [{ seq: fresh, reason: "already_on_main" }]);
  for (const q of [cst, cpr, rel, lap]) assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state, "queued", `receipt ${q} left`);
  // their bodies were never read (excluded in SQL, before any body)
  assert.equal(got.bytes, 0);
  assert.equal(log.filter((x) => /b\.content/.test(x.sql)).length, 0);
});

test("the purge is the job's: candidates come from one recent snapshot (none, pending or stale: none) and write nothing but the cursor; a confirmation rejects only what is still as offered (round 4, Codex 2)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date("2026-12-04T00:00:00Z");
  const send = sendAt(s, t0);
  const [a] = await send("alice", { "statements/ga.lean": "a" });
  const [b] = await send("bob", { "statements/gb.lean": "b" }, OTHER.key);
  const [c] = await send("bob", { "statements/gc.lean": "c" }, OTHER.key);
  await onMain(db, "statements/ga.lean", "theirs a");
  await onMain(db, "statements/gb.lean", "theirs b");
  await onMain(db, "statements/gc.lean", "theirs c");
  const queued = () => db.prepare("SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'queued'").get().n;
  const offer = (now = t0) => s.purgeCandidates(now, { normLen, shorter: isShorter });
  assert.equal((await offer()).skipped, "no_index");
  await indexAt(db, t0);
  db.prepare("UPDATE main_sync SET pending = ? WHERE k = 1").run("b".repeat(40));
  assert.equal((await offer()).skipped, "no_index", "a sync in progress");
  await indexAt(db, new Date(t0.getTime() - 3 * 3600_000));
  assert.equal((await offer()).skipped, "no_index", "stale");
  await indexAt(db, t0);
  // the site's copy of main says all three are dead: offered, and nothing rejected on that alone
  const o = await offer();
  assert.deepEqual(o.candidates.map((x) => [x.seq, x.path, x.reason, x.normLen]), [[a, "statements/ga.lean", "already_on_main", null], [b, "statements/gb.lean", "already_on_main", null], [c, "statements/gc.lean", "already_on_main", null]]);
  assert.equal(o.commit, "a".repeat(40));
  assert.equal(queued(), 3, "an offer rejects nothing");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_taken").get().n, 3, "no path claim released");
  // upstream main moved with no sync of the site's copy (no generation change): ga reverted on main, gc's statement
  // there; the job confirms only gc on the main it fetched: ga and gb stay queued
  const job = await purge(s, t0, { mainOf: (p) => (p === "statements/gc.lean" ? { blob: "f".repeat(40), normLen: null } : null) });
  assert.deepEqual(job.rejected, [{ seq: c, reason: "already_on_main" }]);
  assert.equal(queued(), 2);
  // a confirmation of a receipt a claim took after the offer: left to the claim
  db.prepare("INSERT INTO sub_claim_files (claim, seq) VALUES ('claimrace', ?)").run(a);
  const conf = (items, observedAt = t0.toISOString()) => s.purgeConfirm(t0, { commit: "c".repeat(40), observedAt, items });
  assert.deepEqual((await conf([{ seq: a, path: "statements/ga.lean", reason: "already_on_main" }])).rejected, []);
  // the wrong path for that receipt, or a receipt received after the job's observation of main: nothing
  assert.deepEqual((await conf([{ seq: b, path: "statements/ga.lean", reason: "already_on_main" }])).rejected, []);
  assert.deepEqual((await conf([{ seq: b, path: "statements/gb.lean", reason: "already_on_main" }], new Date(t0.getTime() - 1000).toISOString())).rejected, []);
  assert.equal(queued(), 2);
  const ok = await conf([{ seq: b, path: "statements/gb.lean", reason: "already_on_main" }]);
  assert.deepEqual(ok.rejected, [{ seq: b, reason: "already_on_main" }]);
  assert.match(db.prepare("SELECT reason FROM sub_queue WHERE seq = ?").get(b).reason, /^already_on_main: already on main: statements\/gb\.lean \(main at cccccccccccc\)/);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(a).state, "queued");
});

test("the purge's budgets: candidates capped at scan (paths and window together), bodies read in bounded batches, stopped by the byte budget with the cursor kept", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const log = [];
  const s = new D1SubmitStore(d1Logged(db, log));
  const t0 = new Date("2026-12-04T00:00:00Z");
  const send = sendAt(s, t0);
  const main = "theorem big : True := by\n  " + "simp only [and_self]; ".repeat(40) + "trivial\n";
  const seqs = [];
  for (let i = 0; i < 8; i++) {
    const mine = main + `-- version ${i} ` + "x".repeat(200) + "\n";   // not shorter (a comment): not_shorter
    seqs.push(...await send(i % 2 ? "alice" : "bob", { [`proofs/big${i}.lean`]: mine }, i % 2 ? ED.key : OTHER.key));
    await onMain(db, `proofs/big${i}.lean`, main);
  }
  const size = Number(db.prepare("SELECT size FROM sub_blobs LIMIT 1").get().size);
  await indexAt(db, t0);
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('purge_tail', '999999')").run();   // (the tail past them all: the window alone)
  // scan 5: 3 from the paths, 2 from the window, never more
  log.length = 0;
  const capped = await purge(s, t0, { scan: 5, paths: ["proofs/big5.lean", "proofs/big6.lean", "proofs/big7.lean"], maxBytes: 1e9, batchBytes: 2 * size + 1 });
  assert.equal(capped.scanned, 5);
  assert.deepEqual(log.filter((x) => /b\.content/.test(x.sql)).map((x) => JSON.parse(x.args[0]).length), [2, 2, 1], "at most batchBytes a read");
  assert.deepEqual(capped.rejected.map((x) => x.seq), [seqs[0], seqs[1], seqs[5], seqs[6], seqs[7]]);
  assert.equal(capped.cursor, seqs[1], "the window: the first two queued receipts");
  // bodies: at most 2 a call (maxBytes); stopped there, the cursor at the last window receipt decided
  log.length = 0;
  const r = await purge(s, t0, { scan: 100, batchBytes: 2 * size + 1, maxBytes: 2 * size + 1 });
  assert.deepEqual(log.filter((x) => /b\.content/.test(x.sql)).map((x) => JSON.parse(x.args[0]).length), [2]);
  assert.equal(r.bytes, 2 * size);
  assert.deepEqual(r.rejected.map((x) => x.seq), [seqs[2], seqs[3]]);
  assert.equal(r.cursor, seqs[3], "stopped by the budget: the cursor at the last decided, not past the window");
  const rest = await purge(s, t0, { scan: 100, batchBytes: 2 * size + 1, maxBytes: 2 * size + 1 });
  assert.deepEqual(rest.rejected.map((x) => x.seq), [seqs[4]]);
  assert.equal(rest.cursor, 0, "the end of the queue: back to the start");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'queued'").get().n, 0);
});

test("the purge's cursor never moves back: the limit reached on the sync's paths, below the cursor, keeps it", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date("2026-12-04T00:00:00Z");
  const send = sendAt(s, t0);
  const seqs = [];
  for (let i = 0; i < 6; i++) seqs.push(...await send(i % 2 ? "alice" : "bob", { [`statements/cb${i}.lean`]: `c${i}` }, i % 2 ? ED.key : OTHER.key));
  for (let i = 0; i < 6; i++) await onMain(db, `statements/cb${i}.lean`, `theirs ${i}`);
  await indexAt(db, t0);
  db.prepare("INSERT INTO sub_meta (k, v) VALUES ('purge_after', ?)").run(String(seqs[3]));
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('purge_tail', '999999')").run();   // (the tail past them all: the window alone)
  const r = await purge(s, t0, { limit: 2, paths: ["statements/cb0.lean", "statements/cb1.lean", "statements/cb2.lean"] });
  assert.deepEqual(r.rejected.map((x) => x.seq), [seqs[0], seqs[1]]);
  assert.equal(r.cursor, seqs[3], "not back below where it was");
  assert.equal(db.prepare("SELECT v FROM sub_meta WHERE k = 'purge_after'").get().v, String(seqs[3]));
  const r2 = await purge(s, t0, { limit: 10 });
  assert.deepEqual(r2.rejected.map((x) => x.seq), [seqs[4], seqs[5]]);
});

test("the purge reads only the newest receipts of each path the sync added (the rest: the sweep)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date("2026-12-04T00:00:00Z");
  const send = sendAt(s, t0);
  const seqs = [];
  for (let i = 0; i < 20; i++) seqs.push(...await send(i % 2 ? "alice" : "bob", { "statements/many.lean": `version ${i}` }, i % 2 ? ED.key : OTHER.key));
  await onMain(db, "statements/many.lean", "theirs");
  await indexAt(db, t0);
  db.prepare("INSERT INTO sub_meta (k, v) VALUES ('purge_after', ?)").run(String(seqs.at(-1)));   // (the window past them all)
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('purge_tail', '999999')").run();   // (the tail past them all: the window alone)
  const r = await purge(s, t0, { paths: ["statements/many.lean"] });
  assert.deepEqual(r.rejected.map((x) => x.seq), seqs.slice(4), "the newest 16");
});

test("the purge's gate: only live, the restore guard open and the receipt log at its high-water mark; any doubt, nothing offered and nothing rejected", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const { purgeCandidatesAction, purgeConfirmAction, purgeGate } = await import("../lib/mainpurge.ts");
  const { restoreGate } = await import("../lib/submitcore.ts");
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date();
  const [q] = await sendAt(s, t0)("alice", { "statements/gate.lean": "g" });
  await onMain(db, "statements/gate.lean", "theirs");
  await indexAt(db, t0, "c".repeat(40));
  const open = { closed: false, checkpoint: null };
  const mark = (f) => ({ floor: async () => 0, seen: async () => {}, strictFloor: f });
  const gate = (o = {}) => purgeGate({ store: s, live: async () => true, guard: async () => open, seqMark: mark(async () => 0), restoreGate, ...o });
  const rule = { normLen, isShorter };
  const conf = { commit: "c".repeat(40), observedAt: new Date(t0.getTime() + 1000).toISOString(), confirmed: [{ seq: q, path: "statements/gate.lean", reason: "already_on_main" }] };
  for (const [name, g] of [
    ["shadow", gate({ live: async () => false })],
    ["live unknown (null)", gate({ live: async () => null })],
    ["closed", gate({ guard: async () => ({ closed: true, checkpoint: null }) })],
    ["guard unreadable", gate({ guard: async () => ({ closed: false, checkpoint: null, unreadable: "kv down" }) })],
    ["behind its checkpoint", gate({ guard: async () => ({ closed: false, checkpoint: { seq: q + 5, hash: "0".repeat(64) } }) })],
    ["below the high-water mark", gate({ seqMark: mark(async () => q + 1) })],
    ["mark unreadable (null)", gate({ seqMark: mark(async () => null) })],
    ["mark throws", gate({ seqMark: mark(async () => { throw new Error("kv down"); }) })],
    ["a mark without a strict reader", gate({ seqMark: { floor: async () => 0, seen: async () => {} } })],
    ["live throws", gate({ live: async () => { throw new Error("kv down"); } })],
  ]) {
    assert.equal(await g(), false, name);
    assert.deepEqual((await purgeCandidatesAction(s, {}, t0, rule, g)).body, { ok: true, candidates: [], skipped: "closed" }, name);
    assert.equal((await purgeConfirmAction(s, conf, t0, rule, g)).body.skipped, "closed", name);
    assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state, "queued", name);
  }
  assert.equal((await purgeCandidatesAction(s, {}, t0, rule)).body.skipped, "closed", "no gate: none");
  const offered = await purgeCandidatesAction(s, {}, t0, rule, gate());
  assert.deepEqual(offered.body.candidates.map((x) => x.seq), [q]);
  const ok = await purgeConfirmAction(s, conf, t0, rule, gate());
  assert.deepEqual(ok.body.rejected, [{ seq: q, reason: "already_on_main" }]);
  // malformed requests: 400, nothing done
  for (const bad of [{ ...conf, commit: "x" }, { ...conf, observedAt: "soon" }, { ...conf, confirmed: [{ seq: q, path: "statements/gate.lean", reason: "maybe" }] },
    { ...conf, confirmed: [{ seq: q, path: "proofs/p.lean", reason: "not_shorter", len: 10, mainLen: 100 }] },   // (shorter: not a rejection)
    { ...conf, confirmed: [{ seq: q, path: "statements/gate.lean", reason: "not_shorter", len: 10, mainLen: 10 }] },   // (only a proof)
    { ...conf, confirmed: [{ seq: q, path: "../x.lean", reason: "already_on_main" }] }, { ...conf, confirmed: Array.from({ length: 201 }, (_, i) => ({ seq: i + 1, path: "statements/a.lean", reason: "already_on_main" })) }]) {
    assert.equal((await purgeConfirmAction(s, bad, t0, rule, gate())).status, 400, JSON.stringify(bad).slice(0, 120));
  }
  assert.equal((await purgeCandidatesAction(s, { paths: ["nope"] }, t0, rule, gate())).status, 400);
  assert.equal((await purgeCandidatesAction(s, { paths: Array.from({ length: 501 }, (_, i) => `statements/p${i}.lean`) }, t0, rule, gate())).status, 400);
});

test("the purge's gate with the real strict readers: KV that fails is not KV that holds nothing (round 3, Codex 4)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const { purgeGate } = await import("../lib/mainpurge.ts");
  const { restoreGate, kvSeqMark, restoreGuardStrict, liveStrict, SEQ_MARK_KEY, GUARD_KEYS, LIVE_KEY } = await import("../lib/submitcore.ts");
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const [q] = await sendAt(s, new Date())("alice", { "statements/strict.lean": "g" });
  // one KV for all three keys; `down` makes every read throw
  const kv = { down: false, data: new Map([[LIVE_KEY, JSON.stringify({ live: true })], [SEQ_MARK_KEY, JSON.stringify({ seq: q })]]),
    async get(k, t) { if (this.down) throw new Error("KV unavailable"); const v = this.data.get(k) ?? null; return v === null ? null : t === "json" ? JSON.parse(v) : v; },
    async put(k, v) { if (this.down) throw new Error("KV unavailable"); this.data.set(k, v); } };
  const seqMark = kvSeqMark(() => kv);
  const gate = purgeGate({ store: s, live: () => liveStrict(kv), guard: () => restoreGuardStrict(kv), seqMark, restoreGate });
  assert.equal(await gate(), true, "read, live, open, at the mark");
  assert.equal(await seqMark.floor(), q, "(the door's reader now holds a copy)");
  kv.down = true;
  assert.equal(await seqMark.floor(), q, "the door's reader serves its copy");
  assert.equal(await seqMark.strictFloor(), null, "the strict one does not");
  assert.equal(await liveStrict(kv), null);
  assert.equal((await restoreGuardStrict(kv)).unreadable !== undefined, true);
  assert.equal(await gate(), false, "KV down: no purge");
  // each reader alone failing closes the gate
  kv.down = false;
  const only = (name) => purgeGate({
    store: s, restoreGate,
    live: () => liveStrict(name === "live" ? { get: async () => { throw new Error("x"); } } : kv),
    guard: () => restoreGuardStrict(name === "guard" ? { get: async () => { throw new Error("x"); } } : kv),
    seqMark: name === "mark" ? kvSeqMark(() => ({ get: async () => { throw new Error("x"); }, put: async () => {} })) : seqMark,
  });
  for (const n of ["live", "guard", "mark"]) assert.equal(await only(n)(), false, n);
  assert.equal(await only("none")(), true);
  // read and absent: no mark (0) is a mark of 0, no live key is not live, no guard key is open
  kv.data.delete(SEQ_MARK_KEY);
  assert.equal(await kvSeqMark(() => kv).strictFloor(), 0);
  kv.data.delete(LIVE_KEY);
  assert.equal(await liveStrict(kv), false);
  assert.equal(await liveStrict(kv, "1"), true, "the Worker variable wins");
  kv.data.set(GUARD_KEYS.closed, JSON.stringify({ closed: true }));
  assert.equal((await restoreGuardStrict(kv)).closed, true);
});

test("the queue route: the purge's two actions behind the strict gate with the freshness override; main_sync rejects nothing", () => {
  const route = readFileSync(new URL("../app/api/queue/route.ts", import.meta.url), "utf8");
  assert.match(route, /const r = await mainSyncAction\(store, b, now\);/);
  assert.match(route, /purgeCandidatesAction\(store, b, now, \{ normLen, isShorter, maxAgeMs: mainIndexMaxAgeMs\(\) \}, whole\)/);
  assert.match(route, /purgeConfirmAction\(store, b, now, \{ isShorter \}, whole\)/);
  assert.match(route, /purgeGate\(\{ store, live: submitLiveStrict, guard: submitRestoreGuardStrict, seqMark: submitSeqMark, restoreGate \}\)/);
  const env = readFileSync(new URL("../lib/submitenv.ts", import.meta.url), "utf8");
  assert.match(env, /strictFloor: \(\) => theMark\(\)\.strictFloor!\(\)/);
  const submit = readFileSync(new URL("../app/api/submit/route.ts", import.meta.url), "utf8");
  assert.match(submit, /return snap \? \{ commit: snap\.commit, files: snap\.files, normLen, isShorter \} : null;/, "the door's view: hints only");
  assert.doesNotMatch(submit, /MAIN_GEN_GUARD/, "no generation-guarded commit at the door");
  const store = readFileSync(new URL("../lib/submitstore.ts", import.meta.url), "utf8");
  assert.doesNotMatch(store, /purgeDead/, "no purge on the site's copy alone");
});

test("the purge never takes a main_files row of another load (stale load_gen) for main: by the sync's paths or by the window", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date("2026-12-04T00:00:00Z");
  const long = "theorem t : 1 + 1 = 2 := by\n  " + "simp only [Nat.add_eq, Nat.succ_eq_add_one] <;> ".repeat(4) + "rfl\n";
  const time = t0.toISOString().replace(/\.\d+Z$/, "Z");
  const send = async (who, files) => (await acceptSubmission(s, lookup, await body(who, files, ED.key, { time }), t0, { live: true })).receipts.map((r) => r.seq);
  // rows kept from an older load (a path removed from main, or not in the full load that began this one): provenance
  // only, not on main; the same receipts' paths in this load are
  const [st] = await send("alice", { "statements/lgs.lean": "my statement" });
  const [same] = await send("alice", { "proofs/lgp.lean": "the very proof" });
  const [ns] = await send("alice", { "proofs/lgn.lean": long });
  const [cur] = await send("alice", { "statements/lgc.lean": "mine" });
  await onMain(db, "statements/lgs.lean", "someone else's statement", undefined, LOAD - 1);
  await onMain(db, "proofs/lgp.lean", "the very proof", undefined, LOAD - 1);
  await onMain(db, "proofs/lgn.lean", long, undefined, null);
  await onMain(db, "statements/lgc.lean", "theirs");
  await indexAt(db, t0);
  const got = await purge(s, t0, { commit: "a".repeat(40), paths: ["statements/lgs.lean", "proofs/lgp.lean", "proofs/lgn.lean", "statements/lgc.lean"] });
  assert.deepEqual(got.rejected, [{ seq: cur, reason: "already_on_main" }]);
  for (const q of [st, same, ns]) assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state, "queued");
  // the window alone (a full load names no paths): the same
  db.prepare("DELETE FROM sub_meta WHERE k = 'purge_after'").run();
  const win = await purge(s, t0, { commit: "a".repeat(40), paths: [] });
  assert.deepEqual(win.rejected, []);
  for (const q of [st, same, ns]) assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state, "queued");
  // and once this load holds them, they go
  db.prepare("UPDATE main_files SET load_gen = ? WHERE path IN ('statements/lgs.lean', 'proofs/lgp.lean', 'proofs/lgn.lean')").run(LOAD);
  db.prepare("DELETE FROM sub_meta WHERE k = 'purge_after'").run();
  const now = await purge(s, t0, { commit: "a".repeat(40), paths: [] });
  assert.deepEqual(now.rejected.map((x) => x.seq).sort((a, b) => a - b), [st, same, ns]);
});

// --- round 3 ------------------------------------------------------------------------------------------------------------
test("the purge judges only receipts received by the time main was observed, on an index at most 5 minutes old (or the operator's shorter window) (round 3, Codex 2 / Antigravity 1)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const { purgeCandidatesAction, PURGE_MAX_AGE_MS, purgeMaxAgeMs } = await import("../lib/mainpurge.ts");
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date("2026-12-04T00:00:00Z"), later = new Date(t0.getTime() + 60_000);
  const [before] = await sendAt(s, t0)("alice", { "statements/ob1.lean": "mine 1" });
  // received after main was observed (main may have moved since: the path removed, the proof lengthened)
  const [after] = await sendAt(s, later)("bob", { "statements/ob2.lean": "mine 2" }, OTHER.key);
  await onMain(db, "statements/ob1.lean", "theirs 1");
  await onMain(db, "statements/ob2.lean", "theirs 2");
  await indexAt(db, t0);
  const state = (q) => db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state;
  const r = await purge(s, later, { paths: ["statements/ob1.lean", "statements/ob2.lean"] });
  assert.deepEqual(r.rejected, [{ seq: before, reason: "already_on_main" }]);
  assert.equal(state(after), "queued", "received after observedAt: never judged on it");
  assert.equal(r.cursor, 0, "the window ended at the observation: back to the start, the later receipt not skipped");
  // an index observed more than 5 minutes ago: nothing (the default and the action's)
  await indexAt(db, t0);
  assert.equal((await purge(s, new Date(t0.getTime() + PURGE_MAX_AGE_MS + 1000))).skipped, "no_index");
  const gate = async () => true, rule = { normLen, isShorter };
  assert.equal((await purgeCandidatesAction(s, {}, new Date(t0.getTime() + 6 * 60_000), rule, gate)).body.skipped, "no_index");
  // the operator's MAIN_INDEX_MAX_AGE_MS, shorter, wins; longer, 5 minutes still
  assert.equal(purgeMaxAgeMs(60_000), 60_000);
  assert.equal(purgeMaxAgeMs(3_600_000), PURGE_MAX_AGE_MS);
  assert.equal(purgeMaxAgeMs(undefined), PURGE_MAX_AGE_MS);
  assert.equal((await purgeCandidatesAction(s, {}, new Date(t0.getTime() + 2 * 60_000), { ...rule, maxAgeMs: 60_000 }, gate)).body.skipped, "no_index");
  // a later observation covers it (the window found it again)
  await indexAt(db, later);
  const r2 = await purge(s, later);
  assert.deepEqual(r2.rejected, [{ seq: after, reason: "already_on_main" }]);
  // an observedAt without milliseconds compares by time, not by text
  const [edge] = await sendAt(s, new Date(t0.getTime() + 120_500))("alice", { "statements/ob3.lean": "mine 3" });
  await onMain(db, "statements/ob3.lean", "theirs 3");
  db.prepare("UPDATE main_sync SET observed_at = ?, synced_at = ? WHERE k = 1").run("2026-12-04T00:02:00Z", "2026-12-04T00:02:00Z");
  assert.deepEqual((await purge(s, new Date(t0.getTime() + 150_000), { paths: ["statements/ob3.lean"] })).rejected, [], "received at 00:02:00.500, after 00:02:00Z");
  assert.equal(state(edge), "queued");
});

test("the purge's targeted lookup reads receipt numbers per path first, then receipts by key: bounded by the paths, whatever the unrelated backlog (round 3, Codex 5)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const log = [];
  const s = new D1SubmitStore(d1Logged(db, log));
  const t0 = new Date("2026-12-04T00:00:00Z");
  const [mine] = await sendAt(s, t0)("alice", { "statements/tl.lean": "mine" });
  // a large unrelated backlog: 5000 queued receipts at other paths
  const ins = db.prepare("INSERT INTO sub_receipts (seq, received_at, handle, path, git_blob, sha256, submission, sig_digest, prev_hash, entry_hash) VALUES (?, ?, 'zed', ?, ?, ?, 'backlog', 'd', 'p', 'e')");
  const insq = db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, 'backlog', 'queued', ?)");
  db.exec("BEGIN");
  for (let i = 0; i < 5000; i++) { ins.run(1000 + i, t0.toISOString(), `statements/bk${i}.lean`, "0".repeat(40), String(i).padStart(64, "0")); insq.run(1000 + i, t0.toISOString()); }
  db.exec("COMMIT");
  db.exec("ANALYZE");
  await onMain(db, "statements/tl.lean", "theirs");
  await indexAt(db, t0);
  db.prepare("INSERT INTO sub_meta (k, v) VALUES ('purge_after', '999999')").run();   // (no window: the paths alone)
  log.length = 0;
  const r = await purge(s, t0, { paths: ["statements/tl.lean"] });
  assert.deepEqual(r.rejected, [{ seq: mine, reason: "already_on_main" }]);
  const ids = log.find((x) => /INDEXED BY sub_receipts_path ON r\.path = p\.value/.test(x.sql));
  assert.ok(ids, "the receipt numbers first");
  assert.doesNotMatch(ids.sql, /sub_queue/, "no queue table in the per-path read");
  const plan = (sql, args) => db.prepare(`EXPLAIN QUERY PLAN ${sql}`).all(...args).map((x) => x.detail).join("\n");
  const p1 = plan(ids.sql, ids.args);
  assert.match(p1, /SCAN p|SCAN json_each/, p1);
  assert.match(p1, /SEARCH r USING (COVERING )?INDEX sub_receipts_path \(path=\? AND seq>\?\)/, p1);
  const meta = log.find((x) => /FROM json_each\(\?\) s CROSS JOIN sub_queue q/.test(x.sql));
  const p2 = plan(meta.sql, meta.args);
  assert.match(p2, /SEARCH q USING INTEGER PRIMARY KEY/, p2);
  assert.match(p2, /SEARCH r USING INTEGER PRIMARY KEY/, p2);
  assert.doesNotMatch(p2, /SCAN q|SCAN r\b|sub_queue_state/, p2);
  // and the rows they touch: the per-path read returns this path's receipts only
  assert.deepEqual(db.prepare(ids.sql).all(...ids.args).map((x) => Number(x.seq)), [mine]);
});

test("the purge's body reads: a blob larger than the call's budget is left alone, never a stop; a read takes no more bodies than rejections still allowed (round 3, Antigravity 3)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const log = [];
  const s = new D1SubmitStore(d1Logged(db, log));
  const t0 = new Date("2026-12-04T00:00:00Z");
  const send = sendAt(s, t0);
  const main = "theorem big : True := by\n  " + "simp only [and_self]; ".repeat(40) + "trivial\n";
  const seqs = [];
  // the first: a huge proof (not shorter), larger than maxBytes; then five ordinary not-shorter ones
  seqs.push(...await send("bob", { "proofs/huge0.lean": main + "-- " + "x".repeat(5000) + "\n" }, OTHER.key));
  for (let i = 1; i < 6; i++) seqs.push(...await send(i % 2 ? "alice" : "bob", { [`proofs/huge${i}.lean`]: main + `-- v${i}\n` }, i % 2 ? ED.key : OTHER.key));
  for (let i = 0; i < 6; i++) await onMain(db, `proofs/huge${i}.lean`, main);
  await indexAt(db, t0);
  const size1 = Number(db.prepare("SELECT b.size FROM sub_blobs b JOIN sub_receipts r ON r.sha256 = b.sha256 WHERE r.seq = ?").get(seqs[1]).size);
  log.length = 0;
  const r = await purge(s, t0, { maxBytes: 3 * size1 + 1, batchBytes: 1e9, limit: 2 });
  assert.deepEqual(r.rejected.map((x) => x.seq), [seqs[1], seqs[2]], "the huge one skipped, not a stop");
  assert.deepEqual(log.filter((x) => /b\.content/.test(x.sql)).map((x) => JSON.parse(x.args[0])), [[seqs[1], seqs[2]]], "two bodies: the limit");
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(seqs[0]).state, "queued");
  // further calls go on past it (no livelock on the huge one)
  const r2 = await purge(s, t0, { maxBytes: 3 * size1 + 1, batchBytes: 1e9, limit: 10 });
  assert.deepEqual(r2.rejected.map((x) => x.seq), [seqs[3], seqs[4], seqs[5]]);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(seqs[0]).state, "queued");
  // certain rejections on the way count toward the limit: limit 2 with an already_on_main first reads one body
  const db2 = new sqlite.DatabaseSync(":memory:");
  const log2 = [];
  const s2 = new D1SubmitStore(d1Logged(db2, log2));
  const send2 = sendAt(s2, t0);
  const [st] = await send2("alice", { "statements/cert.lean": "mine" });
  const ps = [];
  for (let i = 0; i < 3; i++) ps.push(...await send2(i % 2 ? "alice" : "bob", { [`proofs/cert${i}.lean`]: main + `-- c${i}\n` }, i % 2 ? ED.key : OTHER.key));
  await onMain(db2, "statements/cert.lean", "theirs");
  for (let i = 0; i < 3; i++) await onMain(db2, `proofs/cert${i}.lean`, main);
  await indexAt(db2, t0);
  log2.length = 0;
  const r3 = await purge(s2, t0, { limit: 2 });
  assert.deepEqual(r3.rejected.map((x) => x.seq), [st, ps[0]]);
  assert.deepEqual(log2.filter((x) => /b\.content/.test(x.sql)).map((x) => JSON.parse(x.args[0]).length), [1]);
});

test("the purge leaves receipts from before sub_claim_files and sub_lapses that show any sign of a claim: attempts, a reason, a retry time, a keep (round 3, Antigravity 6)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date("2026-12-04T00:00:00Z");
  const send = sendAt(s, t0);
  const q = {};
  for (const k of ["attempts", "reason", "retry", "keep", "clean"]) {
    [q[k]] = await send(k.length % 2 ? "alice" : "bob", { [`statements/lg${k}.lean`]: `mine ${k}` }, k.length % 2 ? ED.key : OTHER.key);
    await onMain(db, `statements/lg${k}.lean`, `theirs ${k}`);
  }
  db.prepare("UPDATE sub_queue SET attempts = 1 WHERE seq = ?").run(q.attempts);
  db.prepare("UPDATE sub_queue SET reason = 'deferred: an earlier pull request' WHERE seq = ?").run(q.reason);
  db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = ?").run(t0.toISOString(), q.retry);
  db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at) VALUES (?, 1, ?, ?)").run(q.keep, t0.toISOString(), t0.toISOString());
  await indexAt(db, t0);
  const r = await purge(s, t0);
  assert.deepEqual(r.rejected, [{ seq: q.clean, reason: "already_on_main" }]);
  for (const k of ["attempts", "reason", "retry", "keep"]) assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q[k]).state, "queued", k);
});

// --- round 4 ------------------------------------------------------------------------------------------------------------
test("the purge never offers nor rejects a statement or reduction while another receipt of its submission waits: a proof filed with it keeps its prerequisite (round 4, Codex 1)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date("2026-12-04T00:00:00Z");
  const send = sendAt(s, t0);
  // (receipts come in path order: each looked up by its path)
  const at = (p) => Number(db.prepare("SELECT MAX(seq) AS q FROM sub_receipts WHERE path = ?").get(p).q);
  const pair = async (...a) => { const r = await send(...a); assert.equal(r.length, 2); return Object.keys(a[1]).map(at); };
  // a statement and its proof, together; a reduction and a proof that uses it, together; another author's statement and
  // reduction land on main at those paths (a different version)
  const [st, pr] = await pair("alice", { "statements/co.lean": "my statement", "proofs/co.lean": "my proof" });
  const [rd, rp] = await pair("bob", { "reductions/co.R1.lean": "my reduction", "proofs/co2.lean": "uses it" }, OTHER.key);
  await onMain(db, "statements/co.lean", "their statement");
  await onMain(db, "reductions/co.R1.lean", "their reduction");
  await indexAt(db, t0);
  const state = (q) => db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(q).state;
  const offer = () => s.purgeCandidates(t0, { normLen, shorter: isShorter, paths: ["statements/co.lean", "reductions/co.R1.lean"] });
  assert.deepEqual((await offer()).candidates, [], "their proofs still queued: never offered");
  // nor rejected if the job confirms one anyway (a confirmation is checked as the offer is)
  const conf = (items) => s.purgeConfirm(t0, { commit: "a".repeat(40), observedAt: t0.toISOString(), items });
  assert.deepEqual((await conf([{ seq: st, path: "statements/co.lean", reason: "already_on_main" }, { seq: rd, path: "reductions/co.R1.lean", reason: "already_on_main" }])).rejected, []);
  // claimed (the lane decides them together, the same-submission exception kept): still not offered
  const c = (await s.claim(10, 8e6, "claimco0", 3600, new Date(t0.getTime() + 1000), FAR)).map((f) => f.seq);
  assert.deepEqual(c.sort((a, b) => a - b), [st, pr, rd, rp].sort((a, b) => a - b));
  await s.report("claimco0", [{ seq: st, outcome: "defer", reason: "x", retryAt: t0.toISOString() }, { seq: rd, outcome: "defer", reason: "x", retryAt: t0.toISOString() }], t0);
  assert.deepEqual((await offer()).candidates, []);
  for (const q of [st, pr, rd, rp]) assert.notEqual(state(q), "rejected");
  // a fresh pair whose proof is rejected (not by the purge): the statement alone, then offered and rejected
  const [st2, pr2] = await pair("alice", { "statements/co3.lean": "mine 3", "proofs/co3.lean": "proof 3" });
  await onMain(db, "statements/co3.lean", "theirs 3");
  const quarantine = () => db.prepare("UPDATE sub_queue SET state = 'quarantined' WHERE seq = ?").run(pr2);
  quarantine();
  assert.deepEqual((await s.purgeCandidates(t0, { normLen, shorter: isShorter, paths: ["statements/co3.lean"] })).candidates, [], "a quarantined proof still needs it");
  db.prepare("UPDATE sub_queue SET state = 'rejected', reason = 'lean error' WHERE seq = ?").run(pr2);
  const got = await purge(s, t0, { paths: ["statements/co3.lean"] });
  assert.deepEqual(got.rejected, [{ seq: st2, reason: "already_on_main" }]);
  // a proof never waits on this rule (nothing needs it)
  const [st4, pr4] = await pair("bob", { "statements/co4.lean": "mine 4", "proofs/co4.lean": "proof 4" }, OTHER.key);
  await onMain(db, "proofs/co4.lean", "proof 4");
  const p4 = await purge(s, t0, { paths: ["proofs/co4.lean"] });
  assert.deepEqual(p4.rejected, [{ seq: pr4, reason: "already_on_main" }]);
  assert.equal(state(st4), "queued");
});

test("the purge's sweep reads at most its budget of queue ids, whatever the receipts received after the observation, and goes back to the start there (round 4, Codex 4)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const log = [];
  const s = new D1SubmitStore(d1Logged(db, log));
  const t0 = new Date("2026-12-04T00:00:00Z"), later = new Date(t0.getTime() + 60_000);
  const [mine] = await sendAt(s, t0)("alice", { "statements/sw.lean": "mine" });
  // 5000 queued receipts received after main was observed
  const ins = db.prepare("INSERT INTO sub_receipts (seq, received_at, handle, path, git_blob, sha256, submission, sig_digest, prev_hash, entry_hash) VALUES (?, ?, 'zed', ?, ?, ?, ?, 'd', 'p', 'e')");
  const insq = db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, ?, 'queued', ?)");
  db.exec("BEGIN");
  for (let i = 0; i < 5000; i++) { ins.run(1000 + i, later.toISOString(), `statements/sw${i}.lean`, "0".repeat(40), String(i).padStart(64, "0"), `late${i}`); insq.run(1000 + i, `late${i}`, later.toISOString()); }
  db.exec("COMMIT");
  db.exec("ANALYZE");
  await onMain(db, "statements/sw.lean", "theirs");
  await onMain(db, "statements/sw7.lean", "theirs");
  await indexAt(db, t0);
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('purge_tail', '999999')").run();   // (the tail past them all: the window alone)
  log.length = 0;
  const o = await s.purgeCandidates(later, { normLen, shorter: isShorter, scan: 100 });
  assert.deepEqual(o.candidates.map((x) => x.seq), [mine]);
  assert.equal(o.cursor, 0, "the window met the observation: back to the start");
  assert.ok(o.scanned <= 100, String(o.scanned));
  const w = log.filter((x) => /INDEXED BY sub_queue_state/.test(x.sql)).at(-1);   // (the tail's first, then the window's)
  assert.ok(w, "the window's ids from the (state, seq) index");
  assert.equal(w.args[1], 100, "at most the scan budget of ids");
  assert.doesNotMatch(w.sql, /sub_receipts|received_at/, "no receipt read, no time filter, in the window's ids");
  const plan = (sql, args) => db.prepare(`EXPLAIN QUERY PLAN ${sql}`).all(...args).map((x) => x.detail).join("\n");
  assert.match(plan(w.sql, w.args), /SEARCH sub_queue USING (COVERING )?INDEX sub_queue_state \(state=\? AND seq>\?\)/);
  assert.equal(db.prepare(w.sql).all(...w.args).length, 100);
  const t = log.find((x) => /WHERE r\.received_at > \?/.test(x.sql));
  assert.ok(t && JSON.parse(t.args[0]).length === 100, "the receipt times of those ids only, by key");
  assert.match(plan(t.sql, t.args), /SEARCH r USING INTEGER PRIMARY KEY/);
  // the next sweep starts again at the start: never past a receipt it has not judged
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('purge_after', '0')").run();
  await indexAt(db, new Date(later.getTime() + 1000));
  const o2 = await s.purgeCandidates(new Date(later.getTime() + 1000), { normLen, shorter: isShorter, scan: 100 });
  assert.equal(o2.cursor, 1098, "observed later: the window goes on (100 ids: the first receipt and 1000..1098)");
  assert.deepEqual(o2.candidates.map((x) => x.seq), [mine, 1007]);
});

// --- round 5: the door never refuses on the copy of main; the purge confirms on the job's own fresh main ---------------
test("POST /api/submit's core on D1: upstream changed with the copy of main at the same commit and generation: every file receipted with its hint; the purge offers the hinted receipts at once (the tail) and rejects only what the job's fresh main confirms (round 5)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date(Math.floor((Date.now() - 60_000) / 1000) * 1000), C1 = "1".repeat(40);   // (whole seconds, as the job observes main)
  const time = t0.toISOString().replace(/\.\d+Z$/, "Z");
  const long = "theorem rp : True := by\n  " + "simp only [and_self]; ".repeat(20) + "trivial\n";
  const mineRp = long.replace(/; /g, ";  ");   // the same counted length: not shorter than the copy's
  const rq = "theorem rq : True := trivial\n";
  const chunk = (o) => ({ base: null, expect: null, syncId: "sync-r5-1", seq: 1, reset: false, more: false, observedAt: t0.toISOString(), added: [], removed: [], expectSync: null, ...o });
  const e = async (path, c) => ({ path, blob: await gitBlobId(enc.encode(c)), normLen: c === null ? null : normLen(c), addedAt: t0.toISOString() });
  assert.equal(await s.mainSync(chunk({ commit: C1, reset: true, added: [await e("statements/ru.lean", "theorem ru : Prop := False\n"), await e("proofs/rp.lean", long), await e("proofs/rq.lean", rq)] }), t0), "ok");
  const gen = (await s.mainSnapshot([], t0)).gen;
  // the route's reader (app/api/submit: freshMainSnapshot, hints only)
  const reader = async (paths) => { const x = await s.mainSnapshot(paths, t0); return x ? { commit: x.commit, files: x.files, normLen, isShorter } : null; };
  // upstream main has since REMOVED statements/ru.lean and LENGTHENED proofs/rp.lean; no sync yet: the copy is still C1
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('purge_after', '999999')").run();   // (the sweep past them all)
  const a = await acceptSubmission(s, lookup, await body("alice", { "statements/ru.lean": "theorem ru : Prop := True\n", "proofs/rp.lean": mineRp }, ED.key, { time }), t0, { live: true, main: reader });
  assert.equal(a.ok, true, JSON.stringify(a));
  assert.deepEqual(a.rejected, [], "nothing refused on the copy of main");
  assert.deepEqual(a.receipts.map((x) => x.path).sort(), ["proofs/rp.lean", "statements/ru.lean"]);
  assert.deepEqual(hintsOf(a), [["proofs/rp.lean", "not_shorter"], ["statements/ru.lean", "already_on_main"]]);
  assert.ok(a.mainHints.every((x) => x.mainCommit === C1));
  const b = await acceptSubmission(s, lookup, await body("bob", { "proofs/rq.lean": rq }, OTHER.key, { time }), t0, { live: true, main: reader });
  assert.deepEqual(b.mainHints, [{ path: "proofs/rq.lean", reason: "already_on_main", mainCommit: C1 }]);
  assert.equal((await s.mainSnapshot([], t0)).gen, gen, "the same generation throughout");
  assert.deepEqual(db.prepare("SELECT state FROM sub_queue ORDER BY seq").all().map((x) => x.state), ["queued", "queued", "queued"], "all queued");
  // the purge: no paths named (no sync), the sweep past them, yet the tail offers them; the statement is not offered while
  // the proof filed with it waits (a co-submission stays together)
  const seqOf = (p) => db.prepare("SELECT seq FROM sub_receipts WHERE path = ?").get(p).seq;
  const rqBlob = await gitBlobId(enc.encode(rq)), longer = long + "-- and more\n" + "  simp only [and_self]\n".repeat(10);
  const jobMain = { "proofs/rq.lean": { blob: rqBlob, normLen: normLen(rq) }, "proofs/rp.lean": { blob: await gitBlobId(enc.encode(longer)), normLen: normLen(longer) } };
  const r = await purge(s, new Date(), { paths: [], mainOf: (p) => jobMain[p] ?? null });
  assert.deepEqual(r.candidates.map((c) => c.seq).sort((x, y) => x - y), [seqOf("proofs/rp.lean"), seqOf("proofs/rq.lean")], "the hinted receipts offered (the statement kept with its proof)");
  assert.deepEqual(r.rejected.map((x) => x.seq), [seqOf("proofs/rq.lean")], "only what the job's own main confirms");
  const st = (p) => db.prepare("SELECT q.state FROM sub_queue q JOIN sub_receipts r ON r.seq = q.seq WHERE r.path = ?").get(p).state;
  assert.deepEqual([st("statements/ru.lean"), st("proofs/rp.lean"), st("proofs/rq.lean")], ["queued", "queued", "rejected"]);
  assert.equal(db.prepare("SELECT v FROM sub_meta WHERE k = 'purge_tail'").get().v, String(seqOf("proofs/rq.lean")), "the tail moved past them with the confirmation");
});

test("the purge's cursors move only with a confirmation: an offer alone writes nothing, so a lost round is offered again (round 4 note)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const now = new Date();
  const time = now.toISOString().replace(/\.\d+Z$/, "Z");
  const seqs = [];
  for (let i = 0; i < 3; i++) seqs.push(...(await acceptSubmission(s, lookup, await body("alice", { [`statements/lc${i}.lean`]: `s${i}` }, ED.key, { time }), now, { live: true })).receipts.map((r) => r.seq));
  for (let i = 0; i < 3; i++) await onMain(db, `statements/lc${i}.lean`, `theirs ${i}`);
  await indexAt(db, now);
  const meta = () => db.prepare("SELECT k, v FROM sub_meta WHERE k IN ('purge_after', 'purge_tail') ORDER BY k").all().map((x) => [x.k, x.v]);
  const before = meta();
  const o1 = await s.purgeCandidates(now, { normLen, shorter: isShorter, scan: 4, limit: 50 });
  assert.deepEqual(meta(), before, "an offer writes nothing");
  assert.ok(o1.candidates.length > 0);
  const o2 = await s.purgeCandidates(now, { normLen, shorter: isShorter, scan: 4, limit: 50 });
  assert.deepEqual(o2.candidates.map((c) => c.seq), o1.candidates.map((c) => c.seq), "the lost round offered again");
  await s.purgeConfirm(now, { items: [], cursor: o1.cursor, tail: o1.tail });
  assert.deepEqual(meta(), [["purge_after", String(o1.cursor)], ["purge_tail", String(o1.tail)]], "stored with the (empty) confirmation");
  assert.ok(seqs.length === 3);
});

test("the purge's tail: the receipts since the last purge offered first, whatever the sweep's place; it waits at the first received after the observation, never past it (round 5)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date("2026-12-04T00:00:00Z"), later = new Date(t0.getTime() + 60_000);
  const [a] = await sendAt(s, t0)("alice", { "statements/ta.lean": "mine a" });
  const [b] = await sendAt(s, later)("bob", { "statements/tb.lean": "mine b" }, OTHER.key);
  await onMain(db, "statements/ta.lean", "theirs a");
  await onMain(db, "statements/tb.lean", "theirs b");
  await indexAt(db, t0);
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('purge_after', '999999')").run();   // (the sweep past them all)
  const r = await purge(s, later, {});
  assert.deepEqual(r.rejected.map((x) => x.seq), [a], "the tail: a received by the observation");
  assert.equal(r.tail, a, "waits before b (received after the observation)");
  assert.equal(r.tailDone, true, "drained: up to what this copy may judge");
  assert.equal(db.prepare("SELECT v FROM sub_meta WHERE k = 'purge_tail'").get().v, String(a));
  await indexAt(db, new Date(later.getTime() + 1000));
  const r2 = await purge(s, new Date(later.getTime() + 1000), {});
  assert.deepEqual(r2.rejected.map((x) => x.seq), [b], "then b, on a copy observed after it");
  assert.equal(r2.tail, b);
});

test("the purge's tail: cut by its share of the scan, it is not drained (tailDone false) even when the sweep's cursor is back at 0; the next offer goes on (round 6)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const t0 = new Date("2026-12-04T00:00:00Z"), later = new Date(t0.getTime() + 60_000);
  const seqs = [];
  for (const [i, who, key] of [[1, "alice", undefined], [2, "bob", OTHER.key], [3, "alice", undefined]]) {
    const [q] = await sendAt(s, t0)(who, { [`statements/tq${i}.lean`]: `mine ${i}` }, key);
    seqs.push(q);
    await onMain(db, `statements/tq${i}.lean`, `theirs ${i}`);
  }
  await indexAt(db, later);
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('purge_after', '999999')").run();   // (the sweep past them all)
  // scan 2: the tail gets 1, the window (past the end of the queue) the rest: the cursor 0, the tail not drained
  const r = await purge(s, later, { scan: 2 });
  assert.equal(r.cursor, 0);
  assert.equal(r.tailDone, false, "the tail stopped by its share, not by the end");
  assert.deepEqual(r.rejected.map((x) => x.seq), [seqs[0]]);
  const r2 = await purge(s, later, { scan: 2 });
  assert.deepEqual([r2.rejected.map((x) => x.seq), r2.tailDone], [[seqs[1]], false]);
  const r3 = await purge(s, later, { scan: 4 });
  assert.deepEqual([r3.rejected.map((x) => x.seq), r3.tailDone], [[seqs[2]], true], "then drained");
});

test("D1 refuses long GLOB/LIKE patterns (\"LIKE or GLOB pattern too complex\"): no SQL pattern in lib/submitstore.ts has more than 8 character classes", () => {
  // (node:sqlite accepts them, production D1 does not: the filing-order hold failed open on every claim because of one)
  const src = readFileSync(new URL("../lib/submitstore.ts", import.meta.url), "utf8");
  for (const m of src.matchAll(/(?:GLOB|LIKE)\s+'([^']*)'/g)) {
    const classes = (m[1].match(/\[[^\]]*\]/g) ?? []).length;
    assert.ok(classes <= 8, `pattern too complex for D1: ${m[1]}`);
  }
});

test("a failed first selection can retry the same claim id; a completed id cannot take another lot", { skip: !sqlite }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const base = d1(db);
  let fail = true, replayed = 0;
  const store = new D1SubmitStore({ ...base, prepare(sql) {
    if (fail && sql.includes("WITH c AS MATERIALIZED")) {
      fail = false;
      throw new Error("simulated D1 timeout");
    }
    return base.prepare(sql);
  } });
  const now = new Date();
  for (const id of ["one", "two"]) {
    assert.ok((await acceptSubmission(store, lookup, await body("alice", { [`proofs/${id}.lean`]: id }), now, { live: true })).ok);
  }
  const acquire = () => store.claim(1, 8e6, "retrytimeout01", 3600, now, FAR, { onReplay: () => { replayed++; } });
  await assert.rejects(acquire(), /simulated D1 timeout/);
  assert.equal(db.prepare("SELECT COUNT(*) n FROM sub_claim_ids").get().n, 0);
  assert.deepEqual((await acquire()).map(f => f.seq), [1]);
  assert.equal(replayed, 0);
  assert.deepEqual((await acquire()).map(f => f.seq), [1]);
  assert.equal(replayed, 1);
  assert.equal(db.prepare("SELECT sum(attempts) n FROM sub_queue").get().n, 1);
  assert.equal(db.prepare("SELECT count(*) n FROM sub_claim_files").get().n, 1);
  assert.deepEqual(await store.claim(1, 8e6, "earlyempty01", 3600, now, "2000-01-01T00:00:00Z"), []);
  assert.deepEqual(await store.claim(1, 8e6, "earlyempty01", 3600, now, FAR, { onReplay: () => { replayed++; } }), []);
  assert.equal(replayed, 2);
  assert.deepEqual((await store.claim(1, 8e6, "newrequest02", 3600, now, FAR)).map(f => f.seq), [2]);
  db.close();
});
