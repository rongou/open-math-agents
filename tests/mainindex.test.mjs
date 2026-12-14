// The site's index of main (lib/mainindex.ts, lib/submitstore.ts main_files/main_sync, POST /api/queue main_state and
// main_sync): normLen against tools/prooflen.py (the batch job's "comments and spaces not counted") on fixed and random
// sources, lone surrogates, and Python's whitespace over every code point; the D1 store's sync on node:sqlite (full
// loads in chunks, deltas, the base check, chunks in sequence under one sync id, retries applied once, concurrent full
// loads, a stale sync taken over, first additions kept across removals, observedAt, gen and MAIN_GEN_GUARD);
// mainSnapshot (one batch, failing open); freshMainIndex failing open; the route's actions behind the workflow token.
// Run: node --experimental-strip-types --no-warnings --test tests/mainindex.test.mjs   (Node 22.13+, python3)
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { registerHooks } from "node:module";
import { fileURLToPath } from "node:url";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { MAIN_GEN_GUARD, MAIN_INDEX_MAX_AGE_MS, MAIN_SYNC_MAX, MAIN_SYNC_STALE_MS, freshMainIndex, freshMainSnapshot, isShorter, mainInvalidateAction, mainStateAction, mainSyncAction, normLen, parseMainSync, stripLean } from "../lib/mainindex.ts";

const TOOLS = fileURLToPath(new URL("../tools", import.meta.url));
// prooflen.py on each source, read as the job reads a file (UTF-8 bytes, errors replaced, universal newlines)
function pyLens(sources) {
  const prog = `import io, json, sys; sys.path.insert(0, sys.argv[1]); import prooflen
src = json.load(sys.stdin)
print(json.dumps([len(prooflen.strip(io.TextIOWrapper(io.BytesIO(s.encode("utf-8")), encoding="utf-8", errors="replace").read())) for s in src]))`;
  return JSON.parse(execFileSync("python3", ["-I", "-c", prog, TOOLS], { input: JSON.stringify(sources), maxBuffer: 1 << 26 }).toString());
}

test("normLen is tools/prooflen.py's length: fixed cases", () => {
  const cases = [
    "", "a b\n  c -- note\n/- x /- nested -/ y -/d", 's := "-- x /- y" ++ t', 'theorem x : True := by\n  trivial',
    "a -- comment\r\nb", "a -- comment\rb", "a\r\n\r\nb", 'x "unterminated -- string', 'x "esc \\" -- still string" y',
    'x "ends with backslash\\', "/- never closed", "a /- -/ b -/ c", "a -/ b", "-- only a comment", "a---b", "a/--b-/c",
    "λ x, x ∘ y -- ∀", "𝔽 𝕜 -- astral", '"𝔽\\𝔽" --x', "a\u00a0b\u2003c\u3000d\u0085e\u001cf\ufeffg\u200bh", "tab\tvtab\vff\f",
    "\ufefftheorem t", "a\u2028b\u2029c", "/-/ x -/ y", "/--/ y", "\"\"--", "''-- x", "a -/- b",
    // Lean's own lexing (prooflen.py lean_scan): character literals, «» names, raw strings, primes, tokens before a quote
    "'\"' -- c\n\"x\" -- d", "'a' -- c", "«a -- b» c -- d", 'r#"-- x"# y -- z', "h' -- c", "∑' x -- c", "xs[i]'h -- c",
    's!"{x -- y}" z', "'\\n' -- c", "f '' s -- c", "2e--x", "/-- doc -/ y -- z", 'x r"a" -- c', 'car"d" -- c', 'r"a-/ b', 'r""--',
  ];
  assert.deepEqual(cases.map(normLen), pyLens(cases));
  assert.equal(stripLean("a b\n  c -- note\n/- x /- nested -/ y -/d"), "abcd");
  assert.equal(stripLean('s := "-- x /- y" ++ t'), 's:="--x/-y"++t');
});

test("normLen is tools/prooflen.py's length: random sources", () => {
  const alphabet = ["-", "-", "/", "/", '"', "\\", " ", "\n", "\r", "\t", "a", "b", "λ", "𝔽", "\u00a0", "\u0085", "\u001f", "\ufeff", "\u3000", "{", "}",
    "'", "'", "«", "»", "r", "#", "0", "(", "]", "∑"];
  let seed = 12345;
  const rnd = (n) => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed % n; };
  const sources = Array.from({ length: 3000 }, () => Array.from({ length: rnd(60) }, () => alphabet[rnd(alphabet.length)]).join(""));
  const py = pyLens(sources);
  const bad = sources.map((s, i) => [s, normLen(s), py[i]]).filter(([, a, b]) => a !== b);
  assert.deepEqual(bad.slice(0, 5), []);
});

test("normLen's whitespace is Python's, over every code point", () => {
  const prog = "import re, sys, json; print(json.dumps([c for c in range(sys.maxunicode + 1) if re.match(r'\\s', chr(c))]))";
  const py = new Set(JSON.parse(execFileSync("python3", ["-I", "-c", prog]).toString()));
  const js = new Set();
  for (let c = 0; c <= 0x10ffff; c++) {
    if (c >= 0xd800 && c <= 0xdfff) continue;
    if (normLen("a" + String.fromCodePoint(c) + "b") === 2) js.add(c);
  }
  // (\r is not whitespace to the scan but a newline, as Python's universal newlines read it: removed all the same)
  assert.deepEqual([...js].sort((a, b) => a - b), [...py].sort((a, b) => a - b));
});

test("normLen: lone surrogates count as the U+FFFD their bytes hold", () => {
  const cases = ["a\ud800b", "\udc00", "x\ud835", "\ud835\udd3d\ud800 -- c", '"\udfff"', "\ud800\ud800\udc00"];
  // (the file's bytes, as the site writes them: TextEncoder; Python reads them as the job does)
  const prog = `import io, json, sys, base64; sys.path.insert(0, sys.argv[1]); import prooflen
print(json.dumps([len(prooflen.strip(io.TextIOWrapper(io.BytesIO(base64.b64decode(s)), encoding="utf-8", errors="replace").read())) for s in json.load(sys.stdin)]))`;
  const py = JSON.parse(execFileSync("python3", ["-I", "-c", prog, TOOLS], { input: JSON.stringify(cases.map((c) => Buffer.from(new TextEncoder().encode(c)).toString("base64"))) }).toString());
  assert.deepEqual(cases.map(normLen), py);
  assert.equal(normLen("a\ud800b"), 3);
});

test("the shortest-proof thresholds (prooflen.py shorter)", () => {
  assert.ok(isShorter(1000, 950)); assert.ok(!isShorter(1000, 951)); assert.ok(!isShorter(100, 81)); assert.ok(isShorter(100, 80));
});

// --- the D1 store ------------------------------------------------------------------------------------------------------
let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
function d1(db) {   // as tests/submit.test.mjs
  const withMeta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0) } });
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => withMeta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args) } : withMeta(db.prepare(sql).run(...args))),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
const C1 = "1".repeat(40), C2 = "2".repeat(40), C3 = "3".repeat(40), C4 = "4".repeat(40), B = (c) => c.repeat(40);
const e = (path, blob, normLen, addedAt) => ({ path, blob: B(blob), normLen, addedAt });
const T0 = new Date("2026-12-05T10:00:00Z"), later = (min) => new Date(T0.getTime() + min * 60_000);
const iso = (d) => d.toISOString();
const sec = (d, n) => new Date(d.getTime() + n * 1000);   // (n seconds after d: observations of different commits a second apart at least)
let sidN = 0;
// one chunk: {commit, base, expect, expectSync, syncId, seq, more, added, removed, observedAt}
const chunk = (o) => ({ base: null, expect: null, expectSync: null, seq: 1, more: false, added: [], removed: [], observedAt: iso(T0), ...o, reset: (o.base ?? null) === null && (o.seq ?? 1) === 1 });
const sid = () => `sync-${++sidN}-xxxx`;
const store = () => { const db = new sqlite.DatabaseSync(":memory:"); return [new D1SubmitStore(d1(db)), db]; };
const files = async (s, paths, now) => { const x = await s.mainSnapshot(paths, now); return x && Object.fromEntries(x.files); };

test("the D1 store: a full load in chunks, deltas, the base check, a sync in progress", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const [s] = store();
  assert.equal(await s.mainIndex(), null);
  assert.deepEqual(await s.mainSyncState(), { commit: null, syncedAt: null, observedAt: null, observedCommit: null, gen: 0, pending: null, pendingAt: null, syncId: null, seq: 0 });
  assert.equal(await s.mainSnapshot([], T0), null);
  // a delta with no index: refused (the job sends a full load)
  assert.equal(await s.mainSync(chunk({ commit: C1, base: C2, syncId: sid() }), T0), "base_mismatch");
  // a full load in two chunks: no index until the last
  const A = sid();
  assert.equal(await s.mainSync(chunk({ commit: C1, syncId: A, more: true, added: [e("statements/a.lean", "a", null, "2026-11-01T00:00:00.000Z"), e("proofs/a.lean", "b", 120, "2026-11-02T00:00:00.000Z")] }), T0), "ok");
  assert.equal(await s.mainIndex(), null);
  assert.equal(await s.mainSnapshot(["proofs/a.lean"], T0), null);
  assert.deepEqual(await s.mainSyncState(), { commit: null, syncedAt: null, observedAt: iso(T0), observedCommit: C1, gen: 1, pending: C1, pendingAt: iso(T0), syncId: A, seq: 1 }, "the load's observation recorded at its first chunk");
  // (another commit's chunk meanwhile: refused; another load's chunk 2: refused)
  assert.equal(await s.mainSync(chunk({ commit: C2, base: C1, syncId: sid(), added: [e("statements/z.lean", "f", null, "2026-11-01T00:00:00Z")] }), T0), "base_mismatch");
  assert.equal(await s.mainSync(chunk({ commit: C1, syncId: sid(), seq: 2 }), T0), "base_mismatch");
  // (observed before the last chunk: freshness counts from the observation, not the upload)
  assert.equal(await s.mainSync(chunk({ commit: C1, syncId: A, seq: 2, observedAt: iso(T0), added: [e("reductions/a.R1.lean", "c", null, "2026-11-03T00:00:00.000Z")] }), later(6)), "ok");
  assert.deepEqual(await s.mainIndex(), { commit: C1, syncedAt: iso(later(6)), observedAt: iso(T0), gen: 2 });
  assert.deepEqual(await freshMainIndex(s, later(7)), { commit: C1, syncedAt: iso(later(6)), observedAt: iso(T0), gen: 2 });
  const snap = await s.mainSnapshot(["statements/a.lean", "proofs/a.lean", "reductions/a.R1.lean", "statements/z.lean", "proofs/a.lean"], later(7));
  assert.deepEqual([snap.commit, snap.gen, snap.observedAt], [C1, 2, iso(T0)]);
  assert.deepEqual(Object.fromEntries(snap.files), {
    "statements/a.lean": { blob: B("a"), normLen: null, addedAt: "2026-11-01T00:00:00.000Z" },
    "proofs/a.lean": { blob: B("b"), normLen: 120, addedAt: "2026-11-02T00:00:00.000Z" },
    "reductions/a.R1.lean": { blob: B("c"), normLen: null, addedAt: "2026-11-03T00:00:00.000Z" },
  });
  // stale MAIN_INDEX_MAX_AGE_MS after the observation; an empty sync confirms it again (observed again, gen kept)
  assert.equal(await s.mainSnapshot([], new Date(T0.getTime() + MAIN_INDEX_MAX_AGE_MS + 1)), null);
  assert.equal(await s.mainSync(chunk({ commit: C1, base: C1, syncId: sid(), observedAt: iso(later(40)) }), later(40)), "ok");
  assert.deepEqual([(await s.mainSnapshot([], later(41))).gen, (await s.mainIndex()).observedAt], [2, iso(later(40))]);
  // (an observation in the future is clamped to now; an older one never moves it back for the same commit)
  assert.equal(await s.mainSync(chunk({ commit: C1, base: C1, syncId: sid(), observedAt: iso(later(30)) }), later(41)), "ok");
  assert.equal((await s.mainIndex()).observedAt, iso(later(40)));
  // a delta: a shorter proof replaces one (the whole row the job's: a proof's addedAt null), a statement removed, one
  // added: gen + 1
  assert.equal(await s.mainSync(chunk({ commit: C2, base: C1, syncId: sid(), observedAt: iso(later(42)), added: [e("proofs/a.lean", "d", 90, null), e("statements/b.lean", "e", null, "2026-12-05T09:00:00.000Z")], removed: ["statements/a.lean"] }), later(42)), "ok");
  const d = await files(s, ["proofs/a.lean", "statements/a.lean", "statements/b.lean"], later(42));
  assert.deepEqual(d["proofs/a.lean"], { blob: B("d"), normLen: 90, addedAt: null });
  assert.equal("statements/a.lean" in d, false);
  assert.equal(d["statements/b.lean"].addedAt, "2026-12-05T09:00:00.000Z");
  assert.equal((await s.mainIndex()).gen, 3);
  // an old base (another job synced first): nothing written
  assert.equal(await s.mainSync(chunk({ commit: C3, base: C1, syncId: sid(), observedAt: iso(later(43)), added: [e("statements/c.lean", "f", null, "2026-12-05T09:00:00Z")] }), later(43)), "base_mismatch");
  assert.equal("statements/c.lean" in await files(s, ["statements/c.lean"], later(43)), false);
  // a delta in chunks: the index is not used in between; a third commit's chunk is refused meanwhile
  const D = sid();
  assert.equal(await s.mainSync(chunk({ commit: C3, base: C2, syncId: D, more: true, observedAt: iso(later(44)), added: [e("statements/c.lean", "f", null, "2026-12-05T09:30:00.000Z")] }), later(44)), "ok");
  assert.deepEqual(await s.mainIndex(), { commit: C2, syncedAt: iso(later(42)), observedAt: iso(later(44)), gen: 3, pending: C3 });
  assert.equal(await s.mainSnapshot([], later(44)), null);
  assert.equal(await freshMainIndex(s, later(44)), null);
  assert.equal(await s.mainSync(chunk({ commit: C1, base: C2, syncId: sid(), observedAt: iso(later(44)) }), later(44)), "base_mismatch");
  assert.equal(await s.mainSync(chunk({ commit: C3, base: C2, syncId: D, seq: 2, observedAt: iso(later(44)), removed: ["statements/b.lean"] }), later(45)), "ok");
  assert.deepEqual(await s.mainSyncState(), { commit: C3, syncedAt: iso(later(45)), observedAt: iso(later(44)), observedCommit: C3, gen: 4, pending: null, pendingAt: null, syncId: D, seq: 2 });
  assert.deepEqual(Object.keys(await files(s, ["statements/b.lean", "statements/c.lean"], later(45))), ["statements/c.lean"]);
  // many paths at once (over the 500 a statement), read in ONE batch
  const many = Array.from({ length: MAIN_SYNC_MAX }, (_, i) => e(`proofs/m${i}.lean`, "a", i, "2026-11-01T00:00:00.000Z"));
  assert.equal(await s.mainSync(chunk({ commit: C4, base: C3, syncId: sid(), observedAt: iso(later(51)), added: many }), later(51)), "ok");
  const got = await s.mainSnapshot(many.map((x) => x.path).concat(["proofs/nope.lean"]), later(51));
  assert.equal(got.files.size, MAIN_SYNC_MAX);
  assert.equal(got.files.get("proofs/m1999.lean").normLen, 1999);
});

test("the D1 store: concurrent full loads never publish an incomplete index; retries are applied once", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const [s] = store();
  const A = sid(), Bs = sid();
  const a = (k, more, extra = {}) => chunk({ commit: C1, syncId: A, seq: k, more, added: [e(`statements/a${k}.lean`, "a", null, "2026-11-01T00:00:00Z")], ...extra });
  assert.equal(await s.mainSync(a(1, true), T0), "ok");
  assert.equal(await s.mainSync(a(2, true), later(1)), "ok");
  // another job's full load while A's is in progress (not stale): refused, nothing written
  assert.equal(await s.mainSync(chunk({ commit: C2, syncId: Bs, more: true, added: [e("statements/b1.lean", "b", null, "2026-11-01T00:00:00Z")] }), later(2)), "base_mismatch");
  // (a chunk out of order: refused)
  assert.equal(await s.mainSync(a(4, false), later(2)), "base_mismatch");
  // a retry of chunk 2 (its answer lost): "ok", not applied again
  const st = await s.mainSyncState();
  assert.equal(await s.mainSync(a(2, true), later(2)), "ok");
  assert.deepEqual(await s.mainSyncState(), st);
  assert.equal(await s.mainSync(a(3, false), later(3)), "ok");
  assert.deepEqual(Object.keys(await files(s, ["statements/a1.lean", "statements/a2.lean", "statements/a3.lean", "statements/b1.lean"], later(3))).sort(),
    ["statements/a1.lean", "statements/a2.lean", "statements/a3.lean"]);
  // (the last chunk's retry, after it published: "ok", gen unchanged)
  const g = (await s.mainIndex()).gen;
  assert.equal(await s.mainSync(a(3, false), later(4)), "ok");
  assert.equal((await s.mainIndex()).gen, g);

  // A1, A2, then B takes over A's sync once it is stale, then A3 (the last): refused; B's load publishes alone
  const [t] = store();
  const A2 = sid(), B2 = sid();
  const x = (id, c, k, more, name, now) => t.mainSync(chunk({ commit: c, syncId: id, seq: k, more, observedAt: iso(now), added: [e(`statements/${name}.lean`, "a", null, "2026-11-01T00:00:00Z")] }), now);
  assert.equal(await x(A2, C1, 1, true, "a1", T0), "ok");
  assert.equal(await x(A2, C1, 2, true, "a2", later(1)), "ok");
  const stale = new Date(later(1).getTime() + MAIN_SYNC_STALE_MS + 1000);
  const take = (es, now) => t.mainSync(chunk({ commit: C2, syncId: B2, more: true, observedAt: iso(now), expectSync: es, added: [e("statements/b1.lean", "a", null, "2026-11-01T00:00:00Z")] }), now);
  // (a takeover only of the very sync the job read, at the chunk it read, and only once stale)
  assert.equal(await take({ syncId: A2, seq: 2 }, later(3)), "base_mismatch", "not stale yet");
  assert.equal(await take(null, stale), "base_mismatch", "no sync named");
  assert.equal(await take({ syncId: A2, seq: 1 }, stale), "base_mismatch", "the sync moved on since the job read it");
  assert.equal(await take({ syncId: sid(), seq: 2 }, stale), "base_mismatch", "another sync");
  assert.equal(await take({ syncId: A2, seq: 2 }, stale), "ok");
  assert.equal(await x(A2, C1, 3, false, "a3", stale), "base_mismatch");
  assert.equal(await t.mainIndex(), null);
  assert.equal(await x(B2, C2, 2, false, "b2", stale), "ok");
  const ix = await t.mainSnapshot(["statements/a1.lean", "statements/a2.lean", "statements/a3.lean", "statements/b1.lean", "statements/b2.lean"], stale);
  assert.equal(ix.commit, C2);
  assert.deepEqual([...ix.files.keys()].sort(), ["statements/b1.lean", "statements/b2.lean"], "A's rows are not in B's index");

  // a full load replacing a complete index: only when the record is the one the job read (expect)
  assert.equal(await t.mainSync(chunk({ commit: C3, syncId: sid(), expect: C1 }), stale), "base_mismatch");
  assert.equal(await t.mainSync(chunk({ commit: C3, syncId: sid(), expect: null }), stale), "base_mismatch");
  const g0 = (await t.mainIndex()).gen;
  // (observed in a later second: the same second as B's, of another commit, is unordered: refused)
  const s1 = new Date(stale.getTime() + 1000), s2 = new Date(stale.getTime() + 2000);
  assert.equal(await t.mainSync(chunk({ commit: C3, syncId: sid(), expect: C2, observedAt: iso(stale) }), s1), "base_mismatch", "the same second as the record's");
  assert.equal(await t.mainSync(chunk({ commit: C3, syncId: sid(), expect: C2, observedAt: iso(s1), added: [e("statements/c.lean", "c", null, "2026-11-01T00:00:00Z")] }), s1), "ok");
  assert.equal((await t.mainIndex()).gen, g0 + 2, "a reset and a publish: two generations");
  assert.deepEqual([...(await t.mainSnapshot(["statements/b1.lean", "statements/c.lean"], s1)).files.keys()], ["statements/c.lean"]);
  // a one-chunk sync retried after it published, its record now its own base or expect: "ok", NOT applied again (no
  // second gen bump, no second write)
  const g1 = (await t.mainIndex()).gen, R1 = sid();
  const full = chunk({ commit: C4, syncId: R1, expect: C3, observedAt: iso(s2), added: [e("statements/d.lean", "d", null, "2026-11-01T00:00:00Z")] });
  assert.equal(await t.mainSync(full, s2), "ok");
  assert.equal((await t.mainIndex()).gen, g1 + 2);
  assert.equal(await t.mainSync({ ...full, expect: C4 }, s2), "ok");   // (as if the job had read the record it made)
  assert.equal((await t.mainIndex()).gen, g1 + 2, "a retried full load is not applied twice");
  const conf = chunk({ commit: C4, base: C4, syncId: sid(), observedAt: iso(s2), added: [e("statements/e.lean", "e", null, null)] });
  assert.equal(await t.mainSync(conf, s2), "ok");
  assert.equal(await t.mainSync(conf, s2), "ok");
  assert.equal((await t.mainIndex()).gen, g1 + 3, "a retried one-chunk delta from its own commit is not applied twice");
});

test("the D1 store: every load writes each row's addedAt (null: unknown); nothing kept from an earlier or abandoned load", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const [s] = store();
  // load 1 (history H1): x first added 2026-11-01
  assert.equal(await s.mainSync(chunk({ commit: C1, syncId: sid(), added: [e("statements/x.lean", "a", null, "2026-11-01T00:00:00Z")] }), T0), "ok");
  // a reset to a replacement history without x (abandoned half-way, then a complete one)
  assert.equal(await s.mainSync(chunk({ commit: C2, syncId: sid(), expect: C1, more: true, observedAt: iso(later(1)), added: [e("statements/y.lean", "b", null, "2026-10-01T00:00:00Z")] }), later(1)), "ok");
  const stale = new Date(later(1).getTime() + MAIN_SYNC_STALE_MS + 1000), st = await s.mainSyncState();
  assert.equal(await s.mainSync(chunk({ commit: C2, syncId: sid(), expectSync: { syncId: st.syncId, seq: st.seq }, observedAt: iso(stale), added: [e("statements/y.lean", "b", null, "2026-10-01T00:00:00Z")] }), stale), "ok");
  assert.deepEqual(Object.keys(await files(s, ["statements/x.lean", "statements/y.lean"], stale)), ["statements/y.lean"]);
  // a later delta adds x (first added in this history 2026-11-20): the job's time, not load 1's
  assert.equal(await s.mainSync(chunk({ commit: C3, base: C2, syncId: sid(), observedAt: iso(sec(stale, 1)), added: [e("statements/x.lean", "c", null, "2026-11-20T00:00:00Z")] }), sec(stale, 1)), "ok");
  assert.equal((await files(s, ["statements/x.lean"], sec(stale, 1)))["statements/x.lean"].addedAt, "2026-11-20T00:00:00.000Z");
  // unknown (the job could not read the history): null, over any earlier time; and a later known time over null
  assert.equal(await s.mainSync(chunk({ commit: C4, base: C3, syncId: sid(), observedAt: iso(sec(stale, 2)), added: [e("statements/x.lean", "d", null, null), e("statements/n.lean", "d", null, null)] }), sec(stale, 2)), "ok");
  let f = await files(s, ["statements/x.lean", "statements/n.lean"], sec(stale, 2));
  assert.deepEqual([f["statements/x.lean"].addedAt, f["statements/n.lean"].addedAt], [null, null]);
  assert.equal(await s.mainSync(chunk({ commit: C1, base: C4, syncId: sid(), observedAt: iso(sec(stale, 3)), added: [e("statements/n.lean", "d", null, "2026-11-30T00:00:00Z")] }), sec(stale, 3)), "ok");
  f = await files(s, ["statements/n.lean"], sec(stale, 3));
  assert.equal(f["statements/n.lean"].addedAt, "2026-11-30T00:00:00.000Z");
});

test("the D1 store: observedAt is monotonic: an older observation of main never replaces a newer one (an ancestor rollback)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  // main S -> R -> C (first parent). Job A fetched C (T+5) and prepared S -> C; main was then reset to R, and job B,
  // fetching after the reset (T+10), published S -> R. A's S -> C is refused (base), and so is everything A could then
  // send from its older fetch: R -> C (a delta from the record), a full load to C; a confirmation of R is not refused
  // (it changes no commit), and the newer observation is kept. Nothing written by a refused one.
  const S = C1, R = C2, C = C3;
  const [s] = store();
  assert.equal(await s.mainSync(chunk({ commit: S, syncId: sid(), observedAt: iso(T0), added: [e("statements/s.lean", "a", null, null)] }), T0), "ok");
  assert.equal(await s.mainSync(chunk({ commit: R, base: S, syncId: sid(), observedAt: iso(later(10)), added: [e("statements/r.lean", "b", null, null)] }), later(11)), "ok");
  const st = await s.mainSyncState();
  assert.equal(st.observedAt, iso(later(10)));
  assert.equal(await s.mainSync(chunk({ commit: C, base: S, syncId: sid(), observedAt: iso(later(5)) }), later(12)), "base_mismatch");
  assert.equal(await s.mainSync(chunk({ commit: C, base: R, syncId: sid(), observedAt: iso(later(5)), added: [e("statements/c.lean", "c", null, null)] }), later(12)), "base_mismatch", "a delta from an older fetch");
  assert.equal(await s.mainSync(chunk({ commit: C, base: R, syncId: sid(), more: true, observedAt: iso(later(5)) }), later(12)), "base_mismatch", "its first chunk of several");
  assert.equal(await s.mainSync(chunk({ commit: C, syncId: sid(), expect: R, observedAt: iso(later(5)) }), later(12)), "base_mismatch", "a full load from an older fetch");
  assert.deepEqual(await s.mainSyncState(), st, "nothing written");
  assert.equal("statements/c.lean" in await files(s, ["statements/c.lean"], later(12)), false);
  assert.equal(await s.mainSync(chunk({ commit: R, base: R, syncId: sid(), observedAt: iso(later(5)) }), later(12)), "ok", "a confirmation of the recorded commit");
  assert.equal((await s.mainIndex()).observedAt, iso(later(10)));
  // (the same observation, or a newer one, moves it: main as fetched after B's)
  assert.equal(await s.mainSync(chunk({ commit: C, base: R, syncId: sid(), observedAt: iso(later(20)) }), later(21)), "ok");
  assert.equal((await s.mainIndex()).commit, C);
  // a full load in progress records its own observation at its first chunk: a stale one is taken over only by a newer
  // observation than the load's
  const A = sid();
  assert.equal(await s.mainSync(chunk({ commit: C4, syncId: A, expect: C, more: true, observedAt: iso(later(30)) }), later(30)), "ok");
  assert.deepEqual([(await s.mainSyncState()).observedAt, (await s.mainSyncState()).observedCommit], [iso(later(30)), C4], "the load's observation");
  const stale = later(30 + MAIN_SYNC_STALE_MS / 60_000 + 1);
  assert.equal(await s.mainSync(chunk({ commit: R, syncId: sid(), expectSync: { syncId: A, seq: 1 }, observedAt: iso(later(25)) }), stale), "base_mismatch", "an older takeover");
  assert.equal(await s.mainSync(chunk({ commit: R, syncId: sid(), expectSync: { syncId: A, seq: 1 }, observedAt: iso(later(30)) }), stale), "base_mismatch", "the same second, another commit");
  assert.equal(await s.mainSync(chunk({ commit: R, syncId: sid(), expectSync: { syncId: A, seq: 1 }, observedAt: iso(later(35)) }), stale), "ok");
  assert.deepEqual([(await s.mainIndex()).commit, (await s.mainIndex()).observedAt], [R, iso(later(35))]);
  // (a reload of the recorded commit from an older observation: refused; a confirmation from one: never moves it back)
  assert.equal(await s.mainSync(chunk({ commit: R, syncId: sid(), expect: R, observedAt: iso(later(34)) }), stale), "base_mismatch", "a reset from an older observation");
  assert.equal(await s.mainSync(chunk({ commit: R, base: R, syncId: sid(), observedAt: iso(later(34)) }), stale), "ok");
  assert.equal((await s.mainIndex()).observedAt, iso(later(35)));
});

test("the D1 store: observations in the same second of different commits are unordered (an ancestor rollback in one second)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  // main S -> R -> C. Job A fetched C at T+5 s and prepared S -> C; main was rolled back to R, and job B, fetching R in
  // the SAME second (T+5 s), published S -> R. A's S -> C is refused (base), and so is everything A could send from
  // that fetch: R -> C, its first chunk of several, a full load to C. A fetch in a later second moves it; a
  // confirmation of R from the same second is fine; sub-second times are whole seconds (observed 5.9 s: 5 s).
  const S = C1, R = C2, C = C3, t5 = sec(T0, 5);
  const [s] = store();
  assert.equal(await s.mainSync(chunk({ commit: S, syncId: sid(), observedAt: iso(T0) }), T0), "ok");
  assert.equal(await s.mainSync(chunk({ commit: R, base: S, syncId: sid(), observedAt: iso(new Date(t5.getTime() + 900)) }), sec(T0, 6)), "ok");
  const st = await s.mainSyncState();
  assert.deepEqual([st.commit, st.observedAt, st.observedCommit], [R, iso(t5), R]);
  assert.equal(await s.mainSync(chunk({ commit: C, base: S, syncId: sid(), observedAt: iso(t5) }), sec(T0, 7)), "base_mismatch");
  assert.equal(await s.mainSync(chunk({ commit: C, base: R, syncId: sid(), observedAt: iso(t5), added: [e("statements/c.lean", "c", null, null)] }), sec(T0, 7)), "base_mismatch", "a delta from the same second");
  assert.equal(await s.mainSync(chunk({ commit: C, base: R, syncId: sid(), more: true, observedAt: iso(t5) }), sec(T0, 7)), "base_mismatch", "its first chunk of several");
  assert.equal(await s.mainSync(chunk({ commit: C, syncId: sid(), expect: R, observedAt: iso(t5) }), sec(T0, 7)), "base_mismatch", "a full load from the same second");
  assert.deepEqual(await s.mainSyncState(), st, "nothing written");
  assert.equal(await s.mainSync(chunk({ commit: R, base: R, syncId: sid(), observedAt: iso(t5) }), sec(T0, 7)), "ok", "a confirmation");
  // (an accepted sync's next chunks, and a retry of them, still apply: its first chunk recorded its own observation)
  const D = sid();
  assert.equal(await s.mainSync(chunk({ commit: C, base: R, syncId: D, more: true, observedAt: iso(sec(T0, 8)) }), sec(T0, 8)), "ok");
  assert.equal(await s.mainSync(chunk({ commit: C, base: R, syncId: D, seq: 2, more: true, observedAt: iso(sec(T0, 8)) }), sec(T0, 9)), "ok");
  assert.equal(await s.mainSync(chunk({ commit: C, base: R, syncId: D, seq: 2, more: true, observedAt: iso(sec(T0, 8)) }), sec(T0, 9)), "ok", "a retry");
  assert.equal(await s.mainSync(chunk({ commit: C, base: R, syncId: D, seq: 3, observedAt: iso(sec(T0, 8)) }), sec(T0, 10)), "ok");
  assert.deepEqual([(await s.mainIndex()).commit, (await s.mainIndex()).observedAt], [C, iso(sec(T0, 8))]);
});

test("the D1 store: main rolled back below the published commit: the generation invalidated, then the older tip loaded", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  // C published (observed T+10 s); main reset to its ancestor R. A job observing R strictly later invalidates that
  // generation (guarded by commit, gen and the observation), then loads R in full; nothing reads the index meanwhile;
  // an older or same-second observation, another generation, a sync in progress: nothing written.
  const R = C1, C = C2, t10 = sec(T0, 10);
  const [s] = store();
  assert.equal(await s.mainSync(chunk({ commit: R, syncId: sid(), observedAt: iso(T0), added: [e("statements/r.lean", "a", null, null)] }), T0), "ok");
  assert.equal(await s.mainSync(chunk({ commit: C, base: R, syncId: sid(), observedAt: iso(t10), added: [e("statements/c.lean", "c", null, null)] }), t10), "ok");
  const st = await s.mainSyncState(), inv = (o, now) => s.mainInvalidate({ commit: C, gen: st.gen, main: R, ...o }, now);
  assert.equal(await inv({ observedAt: iso(sec(T0, 9)) }, sec(T0, 12)), "base_mismatch", "an older observation");
  assert.equal(await inv({ observedAt: iso(t10) }, sec(T0, 12)), "base_mismatch", "the same second");
  assert.equal(await inv({ observedAt: iso(sec(T0, 11)), gen: st.gen - 1 }, sec(T0, 12)), "base_mismatch", "another generation");
  assert.equal(await inv({ observedAt: iso(sec(T0, 11)), commit: R }, sec(T0, 12)), "base_mismatch", "another commit");
  assert.deepEqual(await s.mainSyncState(), st, "nothing written");
  assert.ok(await s.mainSnapshot(["statements/c.lean"], sec(T0, 12)));
  assert.equal(await inv({ observedAt: iso(sec(T0, 11)) }, sec(T0, 12)), "ok");
  assert.equal(await inv({ observedAt: iso(sec(T0, 11)) }, sec(T0, 12)), "ok", "a retry");
  const after = await s.mainSyncState();
  assert.deepEqual([after.commit, after.gen, after.observedAt, after.observedCommit], [null, st.gen + 1, iso(sec(T0, 11)), R]);
  assert.equal(await s.mainIndex(), null);
  assert.equal(await s.mainSnapshot(["statements/c.lean"], sec(T0, 12)), null, "unusable meanwhile");
  assert.equal(await freshMainIndex(s, sec(T0, 12)), null);
  // (C again from an older fetch: refused; R from that very observation: loaded)
  assert.equal(await s.mainSync(chunk({ commit: C, syncId: sid(), observedAt: iso(t10) }), sec(T0, 12)), "base_mismatch");
  assert.equal(await s.mainSync(chunk({ commit: C, syncId: sid(), observedAt: iso(sec(T0, 11)) }), sec(T0, 12)), "base_mismatch", "the same second, another commit");
  assert.equal(await s.mainSync(chunk({ commit: R, syncId: sid(), observedAt: iso(sec(T0, 11)), added: [e("statements/r.lean", "a", null, null)] }), sec(T0, 12)), "ok");
  const ix = await s.mainSnapshot(["statements/c.lean", "statements/r.lean"], sec(T0, 12));
  assert.deepEqual([ix.commit, [...ix.files.keys()]], [R, ["statements/r.lean"]]);
  // (no invalidation while a sync is in progress)
  assert.equal(await s.mainSync(chunk({ commit: C, base: R, syncId: sid(), more: true, observedAt: iso(sec(T0, 20)) }), sec(T0, 20)), "ok");
  const g = (await s.mainSyncState()).gen;
  assert.equal(await s.mainInvalidate({ commit: R, gen: g, main: C3, observedAt: iso(sec(T0, 30)) }, sec(T0, 30)), "base_mismatch");
  // the route: validated
  assert.equal((await mainInvalidateAction(s, { commit: R, gen: g, main: R, observedAt: iso(T0) }, T0)).status, 400);
  assert.equal((await mainInvalidateAction(s, { commit: R, gen: -1, main: C, observedAt: iso(T0) }, T0)).status, 400);
  assert.deepEqual((await mainInvalidateAction(s, { commit: R, gen: g, main: C3, observedAt: iso(sec(T0, 30)) }, sec(T0, 30))).body.result, "base_mismatch");
});

test("the D1 store: main_state lists the proofs of unknown normLen (the job's backfill), from an index, bounded", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const [s, db] = store();
  assert.equal(await s.mainSync(chunk({ commit: C1, syncId: sid(), added: [e("proofs/a.lean", "a", null, null), e("proofs/b.lean", "b", 7, null), e("statements/c.lean", "c", null, "2026-11-01T00:00:00Z"), e("proofs/d.lean", "d", null, null)] }), T0), "ok");
  assert.deepEqual(await s.mainUnknownLens(10), [{ path: "proofs/a.lean", blob: B("a") }, { path: "proofs/d.lean", blob: B("d") }]);
  assert.deepEqual(await s.mainUnknownLens(1), [{ path: "proofs/a.lean", blob: B("a") }]);
  const plan = db.prepare(`EXPLAIN QUERY PLAN SELECT path, blob FROM main_files WHERE load_gen = (SELECT load_gen FROM main_sync WHERE k = 1) AND norm_len IS NULL
    AND path >= 'proofs/' AND path < 'proofs0' ORDER BY path LIMIT 10`).all().map((r) => r.detail).join(" | ");
  assert.match(plan, /main_files_nolen/, plan);
  // read again (a delta of the same commit): no longer listed; main_state carries the list, not while a sync is in progress
  assert.equal(await s.mainSync(chunk({ commit: C1, base: C1, syncId: sid(), added: [e("proofs/a.lean", "a", 5, null)] }), T0), "ok");
  const r = await mainStateAction(s);
  assert.deepEqual(r.body.state.unknownLens, [{ path: "proofs/d.lean", blob: B("d") }]);
  assert.equal(await s.mainSync(chunk({ commit: C2, base: C1, syncId: sid(), more: true, observedAt: iso(sec(T0, 1)) }), sec(T0, 1)), "ok");
  assert.equal("unknownLens" in (await mainStateAction(s)).body.state, false);
});

test("mainSnapshot and MAIN_GEN_GUARD: one read, a write that commits nothing once the index changed", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const [s, db] = store();
  assert.equal(await s.mainSync(chunk({ commit: C1, syncId: sid(), added: [e("proofs/p.lean", "a", 50, "2026-11-01T00:00:00Z")] }), T0), "ok");
  db.exec("CREATE TABLE t (k INTEGER PRIMARY KEY, v TEXT)"); db.exec("INSERT INTO t VALUES (1, 'x')");
  const guarded = (gen) => db.prepare(`UPDATE t SET v = 'y' WHERE k = 1 AND ${MAIN_GEN_GUARD}`).run(gen).changes;
  const snap = await s.mainSnapshot(["proofs/p.lean"], T0);
  assert.equal(snap.files.get("proofs/p.lean").normLen, 50);
  assert.equal(guarded(snap.gen + 1), 0);
  // a confirmation keeps the generation: the evidence still holds
  assert.equal(await s.mainSync(chunk({ commit: C1, base: C1, syncId: sid() }), T0), "ok");
  assert.equal((await s.mainSnapshot([], T0)).gen, snap.gen);
  // a delta in progress, then published: the old generation's write commits nothing
  const D = sid();
  assert.equal(await s.mainSync(chunk({ commit: C2, base: C1, syncId: D, more: true, observedAt: iso(sec(T0, 1)), removed: ["proofs/p.lean"] }), sec(T0, 1)), "ok");
  assert.equal(guarded(snap.gen), 0, "while a sync is in progress");
  assert.equal(await s.mainSync(chunk({ commit: C2, base: C1, syncId: D, seq: 2, observedAt: iso(sec(T0, 1)) }), sec(T0, 1)), "ok");
  assert.equal(guarded(snap.gen), 0, "after a publish");
  const now = await s.mainSnapshot(["proofs/p.lean"], T0);
  assert.equal(now.files.size, 0);
  assert.equal(guarded(now.gen), 1);
  // one D1 batch for the record and every path (here 1,200 paths: three statements); any failure: null
  let batches = 0, prepares = 0;
  const wrap = { prepare: (q) => { prepares++; return s.db.prepare(q); }, batch: (x) => { batches++; return s.db.batch(x); } };
  const s2 = Object.assign(Object.create(Object.getPrototypeOf(s)), s, { db: wrap });
  assert.ok(await s2.mainSnapshot(Array.from({ length: 1200 }, (_, i) => `proofs/q${i}.lean`), T0));
  assert.deepEqual([batches, prepares], [1, 4]);
  const broken = Object.assign(Object.create(Object.getPrototypeOf(s)), s, { db: { prepare: s.db.prepare.bind(s.db), batch: async () => { throw new Error("D1 down"); } } });
  assert.equal(await broken.mainSnapshot(["proofs/p.lean"], T0), null);
  assert.equal(await freshMainSnapshot(broken, ["proofs/p.lean"], T0), null);
  assert.equal(await freshMainSnapshot({}, [], T0), null);
  assert.equal(await freshMainSnapshot({ mainSnapshot: async () => { throw new Error("x"); } }, [], T0), null);
  assert.equal(await s.mainSnapshot([], new Date(NaN)), null);
  assert.equal(await s.mainSnapshot([], later(-5)), null, "observed in the future");
});

test("freshMainIndex fails open", async () => {
  const at = (observedAt, extra = {}) => ({ mainIndex: async () => ({ commit: C1, syncedAt: observedAt, observedAt, gen: 3, ...extra }) });
  assert.equal(await freshMainIndex(null, T0), null);
  assert.equal(await freshMainIndex({}, T0), null, "a store without the index");
  assert.equal(await freshMainIndex({ mainIndex: async () => { throw new Error("D1 down"); } }, T0), null);
  assert.equal(await freshMainIndex({ mainIndex: async () => null }, T0), null);
  assert.equal(await freshMainIndex(at(iso(T0), { pending: C2 }), T0), null, "a sync in progress");
  assert.equal(await freshMainIndex(at("not a time"), T0), null);
  assert.equal(await freshMainIndex(at(iso(later(5))), T0), null, "from the future");
  assert.equal(await freshMainIndex(at(iso(T0)), new Date(NaN)), null, "now not a time");
  assert.equal(await freshMainIndex(at(iso(T0), { gen: NaN }), T0), null);
  assert.deepEqual(await freshMainIndex(at(iso(later(-29))), T0), { commit: C1, syncedAt: iso(later(-29)), observedAt: iso(later(-29)), gen: 3 });
  assert.equal(await freshMainIndex(at(iso(later(-31))), T0), null);
  assert.ok(await freshMainIndex(at(iso(later(-31))), T0, 60 * 60_000), "maxAgeMs");
  // (freshness counts from the observation of main, not from when the sync was recorded)
  assert.equal(await freshMainIndex({ mainIndex: async () => ({ commit: C1, syncedAt: iso(T0), observedAt: iso(later(-31)), gen: 1 }) }, T0), null);
});

test("main_sync bodies are validated", () => {
  const ok = { commit: C1, base: null, syncId: "sync-abcdef", seq: 1, observedAt: "2026-12-05T10:00:00Z", reset: true, added: [e("proofs/a.lean", "a", 3, "2026-11-01T00:00:00Z")], removed: [] };
  const p = parseMainSync(ok);
  assert.deepEqual(p, { commit: C1, base: null, expect: null, expectSync: null, syncId: "sync-abcdef", seq: 1, observedAt: "2026-12-05T10:00:00.000Z", reset: true, more: false, added: [e("proofs/a.lean", "a", 3, "2026-11-01T00:00:00.000Z")], removed: [] });
  const bad = (o) => assert.equal(parseMainSync({ ...ok, ...o }).error, "bad_request", JSON.stringify(o));
  bad({ commit: "abc" }); bad({ base: "x" }); bad({ base: C2 });   // (reset: base null)
  bad({ reset: false }); bad({ seq: 2 }); bad({ seq: 0 }); bad({ seq: 1.5 }); bad({ syncId: "x" }); bad({ syncId: undefined });
  bad({ more: "true" }); bad({ reset: 1 }); bad({ expect: "x" });
  bad({ observedAt: undefined }); bad({ observedAt: "2026-12-05" }); bad({ observedAt: "2026-12-05T10:00:00+01:00" });
  bad({ added: [{ ...ok.added[0], path: "data/x.lean" }] }); bad({ added: [{ ...ok.added[0], path: "proofs/../x.lean" }] });
  bad({ added: [{ ...ok.added[0], blob: "x" }] }); bad({ added: [{ ...ok.added[0], normLen: -1 }] }); bad({ added: [{ ...ok.added[0], normLen: 1.5 }] });
  bad({ added: [{ ...ok.added[0], addedAt: "soon" }] }); bad({ added: [{ ...ok.added[0], addedAt: "Mon, 01 Nov 2026 00:00:00 GMT" }] });
  bad({ removed: ["x"] }); bad({ added: "x" }); bad({ removed: ["proofs/a.lean"] }); bad({ gone: [{ path: "proofs/g.lean", addedAt: "2026-11-01T00:00:00Z" }] });
  bad({ added: [{ path: "proofs/a.lean", blob: B("a"), normLen: 3 }] });   // (addedAt: a time or null, never left out)
  bad({ expectSync: { syncId: "x", seq: 1 } }); bad({ expectSync: { syncId: "sync-abcdef", seq: 0 } }); bad({ expectSync: "sync-abcdef" });
  bad({ added: Array.from({ length: MAIN_SYNC_MAX }, (_, i) => e(`proofs/a${i}.lean`, "a", 3, "2026-11-01T00:00:00Z")), removed: ["proofs/b.lean"] });
  assert.equal(parseMainSync({ ...ok, added: [{ ...ok.added[0], addedAt: null }] }).added[0].addedAt, null, "addedAt null: unknown");
  assert.deepEqual(parseMainSync({ ...ok, expectSync: { syncId: "sync-zzzzzz", seq: 4 } }).expectSync, { syncId: "sync-zzzzzz", seq: 4 });
  assert.equal(parseMainSync({ ...ok, base: C2, reset: false, expectSync: { syncId: "sync-zzzzzz", seq: 4 } }).expectSync, null, "a delta takes over nothing");
  assert.equal(parseMainSync({ ...ok, added: [{ ...ok.added[0], normLen: null }] }).added[0].normLen, null);
  assert.equal(parseMainSync({ ...ok, expect: C2 }).expect, C2);
  assert.equal(parseMainSync({ ...ok, reset: undefined }).error, "bad_request", "the first chunk of a full load says reset");
  assert.deepEqual(parseMainSync({ commit: C1, base: C2, syncId: "sync-abcdef", seq: 3, observedAt: "2026-12-05T10:00:00.5Z", added: [], removed: [] }).observedAt, "2026-12-05T10:00:00.500Z");
});

// --- the route ---------------------------------------------------------------------------------------------------------
const STUBS = {
  "@/lib/desk": `export const json = (b, status = 200) => new Response(JSON.stringify(b), { status }); export const guarded = (f) => f;`,
  "@/lib/ghoidc": `export const verifyWorkflowToken = async (t) => t === "good" ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/batch-pr.yml@refs/heads/main" }
    : t === "other" ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/check-proof.yml@refs/heads/main" } : null;`,
  "@/lib/submissions": "export const getPrList = async () => null;",
  "@/lib/edgecache": "export const cachedJSON = async (k, t, f) => f();",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__store; export const submitLive = async () => globalThis.__live ?? true;
    export const submitLiveStrict = async () => globalThis.__live === undefined ? true : globalThis.__live;
    export const submitRestoreGuard = async () => ({}); export const submitRestoreGuardStrict = async () => ({ closed: false, checkpoint: null });
    export const mainIndexMaxAgeMs = () => 1800000;
    export const submitSeqMark = { floor: async () => globalThis.__floor ?? 0, seen: async () => {}, strictFloor: async () => globalThis.__floor === undefined ? 0 : globalThis.__floor };`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});

test("POST /api/queue main_state, main_sync: the batch workflow's token only; GET reads nothing of the index", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  globalThis.__store = new D1SubmitStore(d1(db));
  const { GET, POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  const body = { action: "main_sync", commit: C1, base: null, syncId: "sync-route1", seq: 1, observedAt: "2026-12-05T10:00:00Z", reset: true, added: [e("statements/a.lean", "a", null, "2026-11-01T00:00:00Z")], removed: [] };
  assert.equal((await post({ ...body, oidc: "bad" }))[0], 401);
  assert.equal((await post({ ...body, oidc: "other" }))[0], 401);
  assert.equal((await post({ action: "main_state", oidc: "bad" }))[0], 401);
  assert.equal(await globalThis.__store.mainIndex(), null);
  assert.deepEqual(await post({ action: "main_state", oidc: "good" }), [200, { ok: true, state: { commit: null, syncedAt: null, observedAt: null, observedCommit: null, gen: 0, pending: null, pendingAt: null, syncId: null, seq: 0 } }]);
  assert.equal((await post({ ...body, oidc: "good", commit: "zz" }))[0], 400);
  const [st, ans] = await post({ ...body, oidc: "good" });
  assert.equal(st, 200);
  assert.equal(ans.result, "ok"); assert.equal(ans.ok, true);
  assert.equal(ans.state.commit, C1); assert.equal(ans.state.pending, null);
  const [, mis] = await post({ ...body, oidc: "good", commit: C3, base: C2, reset: false, syncId: "sync-route2" });
  assert.deepEqual([mis.ok, mis.result, mis.state.commit], [false, "base_mismatch", C1]);
  assert.equal((await post({ action: "main_state", oidc: "good" }))[1].state.commit, C1);
  const g = await (await GET(new Request("https://x.y/api/queue"))).json();
  assert.equal("main" in g, false, "the public GET reads nothing of the index");
  assert.equal((await post({ action: "nope", oidc: "good" }))[1].hint.includes("main_state | main_sync | main_invalidate"), true);
  // main_invalidate: the workflow's token only, validated, guarded (another generation: nothing written)
  assert.equal((await post({ action: "main_invalidate", oidc: "bad" }))[0], 401);
  assert.equal((await post({ action: "main_invalidate", oidc: "good", commit: C1, gen: 1, main: C1, observedAt: "2026-12-05T10:00:01Z" }))[0], 400);
  const [ist, inv] = await post({ action: "main_invalidate", oidc: "good", commit: C1, gen: 999, main: C2, observedAt: "2026-12-05T11:00:00Z" });
  assert.deepEqual([ist, inv.ok, inv.result, inv.state.commit], [200, false, "base_mismatch", C1]);
  // mainSyncAction alone
  const r = await mainSyncAction(globalThis.__store, { commit: C2, base: C1, syncId: "sync-route3", seq: 1, observedAt: "2026-12-05T10:00:01Z", added: [], removed: ["statements/a.lean"] }, later(1));
  assert.deepEqual([r.status, r.body.result, r.body.state.commit], [200, "ok", C2]);
  assert.equal((await globalThis.__store.mainSnapshot(["statements/a.lean"], later(1))).files.size, 0);
  // main_state unreadable: 503, never an empty record
  const real = globalThis.__store;
  globalThis.__store = Object.assign(Object.create(Object.getPrototypeOf(real)), real, { mainSyncState: async () => { throw new Error("D1 down"); } });
  assert.deepEqual(await post({ action: "main_state", oidc: "good" }), [503, { ok: false, error: "unavailable" }]);
  globalThis.__store = real;
});

test("POST /api/queue purge_candidates, purge_confirm: the batch workflow's token only; offered from a fresh index, rejected only when the job confirms; nothing while not live or below the high-water mark (PR 2, round 4)", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  globalThis.__store = new D1SubmitStore(d1(db));
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  const now = new Date(), iso = (t) => new Date(t).toISOString();
  // a fresh index of main: statements/pa.lean there (another's); a queued receipt of a different statement at that path
  assert.equal((await post({ action: "main_sync", oidc: "good", commit: C1, base: null, syncId: "sync-purge1", seq: 1, observedAt: iso(now).replace(/\.\d+Z$/, "Z"), reset: true, added: [e("statements/pa.lean", "c", null, "2026-11-01T00:00:00Z")], removed: [] }))[1].result, "ok");
  db.prepare("INSERT INTO sub_receipts (seq, received_at, handle, path, git_blob, sha256, submission, sig_digest, prev_hash, entry_hash) VALUES (1, ?, 'zed', 'statements/pa.lean', ?, ?, 'subpa', 'd', 'p', 'e')").run(iso(now.getTime() - 60_000), "1".repeat(40), "2".repeat(64));
  db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (1, 'subpa', 'queued', ?)").run(iso(now));
  assert.equal((await post({ action: "purge_candidates", oidc: "bad" }))[0], 401);
  assert.equal((await post({ action: "purge_confirm", oidc: "other" }))[0], 401);
  const [st, offer] = await post({ action: "purge_candidates", oidc: "good", paths: ["statements/pa.lean"] });
  assert.equal(st, 200);
  assert.deepEqual(offer.candidates, [{ seq: 1, path: "statements/pa.lean", gitBlob: "1".repeat(40), normLen: null, reason: "already_on_main" }]);
  assert.equal(offer.commit, C1);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = 1").get().state, "queued", "an offer rejects nothing");
  assert.equal((await post({ action: "purge_candidates", oidc: "good", paths: "statements/pa.lean" }))[0], 400);
  const confirm = { action: "purge_confirm", oidc: "good", commit: C2, observedAt: iso(now), confirmed: [{ seq: 1, path: "statements/pa.lean", reason: "already_on_main" }] };
  assert.equal((await post({ ...confirm, commit: "nope" }))[0], 400);
  // not live, the live switch unreadable, or below the receipt log's high-water mark (a restored D1): nothing either way
  for (const [live, floor] of [[false, undefined], [null, undefined], [true, null], [true, 99]]) {
    globalThis.__live = live; globalThis.__floor = floor;
    assert.equal((await post({ action: "purge_candidates", oidc: "good" }))[1].skipped, "closed");
    assert.equal((await post(confirm))[1].skipped, "closed");
  }
  globalThis.__live = undefined; globalThis.__floor = undefined;
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = 1").get().state, "queued");
  const [cs, done] = await post(confirm);
  assert.equal(cs, 200);
  assert.deepEqual([done.rejected, done.already_on_main], [[{ seq: 1, reason: "already_on_main" }], 1]);
  // round 5: the offer's cursors (cursor, tail) stored only by purge_confirm, with or without confirmations; a
  // confirmation needs its commit and observedAt; a cursor is a whole number
  assert.equal(typeof offer.tail, "number");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_meta WHERE k IN ('purge_after', 'purge_tail')").get().n, 0, "an offer writes no cursor");
  assert.equal((await post({ action: "purge_confirm", oidc: "good", confirmed: [{ seq: 1, path: "statements/pa.lean", reason: "already_on_main" }] }))[0], 400);
  assert.equal((await post({ action: "purge_confirm", oidc: "good", confirmed: [], cursor: -1 }))[0], 400);
  assert.equal((await post({ action: "purge_confirm", oidc: "good", confirmed: [], tail: "3" }))[0], 400);
  const [ec, empty] = await post({ action: "purge_confirm", oidc: "good", confirmed: [], cursor: 0, tail: 1 });
  assert.deepEqual([ec, empty.rejected], [200, []]);
  assert.deepEqual(db.prepare("SELECT k, v FROM sub_meta WHERE k IN ('purge_after', 'purge_tail') ORDER BY k").all().map((x) => [x.k, x.v]), [["purge_after", "0"], ["purge_tail", "1"]]);
  assert.match(db.prepare("SELECT reason FROM sub_queue WHERE seq = 1").get().reason, new RegExp(`main at ${C2.slice(0, 12)}`));
});
