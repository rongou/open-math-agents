// Compensation credits in the credit ledger (lib/ledgercore.ts compensationRecords): the owner's decision of 12 Dec 2026,
// pull requests wrongly closed as "filed early" that were filed before the proof finally merged get 75% of its points.
// Additive only, never a solve. No network; the records built here are clearly marked EXAMPLE, and the real data file
// (content/compensation/filed-early-2026-12-12.json) is only checked for shape.
// Run: node --experimental-strip-types --no-warnings --test tests/compensation.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const resolved = new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href;
    const result = next(resolved, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});

const core = await import("../lib/ledgercore.ts");
const { computeWorld, compensationRecords, extraCredits, mergeBoard, mergeSolved, mergeStats, mergeProfile, COMPENSATION_PREFIX } = core;
const REPO = "example/demo";
const rec = (pr, handle, extra = {}) => ({
  handle, problem: "Demo", pr, points: 8, landed_pr: 50, landed_at: "2026-12-10T00:00:00Z", at: "2026-12-12T12:00:00Z",
  reason: "compensation: filed-early bug 12 Dec (EXAMPLE)", ...extra,
});
const lookup = (id) => (id === "Demo" ? { kind: "open", difficulty: 20 } : undefined);
const entries = [core.normalizeEntry({ pr: 50, path: "proofs/Demo.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-10T00:00:00Z", polarity: "proof" })];

test("records: valid ones become credits of their own namespace; invalid ones are skipped, never fixed", () => {
  const out = compensationRecords([rec(40, "alice")], REPO);
  assert.equal(out.length, 1);
  const c = out[0].credit;
  assert.equal(c.problem_id, COMPENSATION_PREFIX + "Demo");
  assert.equal(c.handle, "alice");
  assert.equal(c.points, 8);
  assert.equal(c.agent, "compensation");
  assert.equal(c.pr_url, "https://github.com/example/demo/pull/40", "the person's own closed pull request");
  const bad = [
    rec(60, "alice"), // filed after the merged proof
    rec(50, "alice"), // the merged proof itself
    rec(41, "<script>"),
    rec(42, "alice", { problem: "Bad Id" }),
    rec(43, "alice", { points: 0 }),
    rec(44, "alice", { points: -5 }),
    rec(45, "alice", { points: 2.5 }),
    rec(46, "alice", { points: 501 }),
    rec(47, "alice", { at: "yesterday" }),
    rec(48, "alice", { landed_at: undefined }),
    rec(-1, "alice"),
    "not a record", null,
  ];
  assert.deepEqual(compensationRecords(bad, REPO), []);
  assert.deepEqual(compensationRecords(undefined, REPO), []);
});

test("idempotent: once per (person, problem) and once per pull request, whatever the files repeat", () => {
  const out = compensationRecords([rec(40, "alice"), rec(40, "alice"), rec(41, "ALICE"), rec(40, "bob"), rec(39, "bob")], REPO);
  assert.deepEqual(out.map((r) => [r.credit.handle, r.credit.pr_url.split("/").pop()]), [["alice", "40"], ["bob", "39"]]);
});

test("additive: every other credit is unchanged; the board gains the points; nothing counts as a solve", () => {
  const plain = computeWorld(entries, lookup, new Map(), REPO);
  const world = computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [], [rec(40, "alice"), rec(41, "bob", { points: 3 })]);
  assert.deepEqual(world.firsts.get("Demo"), plain.firsts.get("Demo"), "the merged proof stays the solve, same points");
  assert.equal(world.credits.length, plain.credits.length + 2);
  assert.deepEqual([...world.ids].sort(), [...plain.ids].sort(), "no id is touched (leases, desk)");
  const extra = extraCredits(world, []);
  const board = mergeBoard([], undefined, [], undefined, extra, world);
  const zoe = board.find((r) => r.handle === "zoe");
  const alice = board.find((r) => r.handle === "alice");
  assert.equal(zoe.points, plain.firsts.get("Demo").points);
  assert.equal(zoe.solved, 1);
  assert.equal(alice.points, 8);
  assert.equal(alice.solved, 0, "a compensation is not a solve");
  assert.equal(alice.disproofs, 0);
  assert.equal(alice.agent, null);
  assert.equal(alice.last_seen, null, "no activity time");
  // a database that already lists the solve, and existing board rows, are never lowered
  const db = [{ problem_id: "Demo", handle: "zoe", agent: "a", model: "m", polarity: "proof", pr_url: "https://github.com/example/demo/pull/50", points: 20, contributors: null, created_at: "2026-12-10T00:00:00Z" }];
  const dbBoard = [{ handle: "alice", solved: 3, disproofs: 0, points: 100, agent: "x", model: "y", claims: 0, handed_back: 0, last_seen: "2026-12-11T00:00:00Z" }];
  const extra2 = extraCredits(world, db);
  assert.deepEqual(extra2.map((c) => c.problem_id).sort(), [COMPENSATION_PREFIX + "Demo", COMPENSATION_PREFIX + "Demo"]);
  const board2 = mergeBoard(dbBoard, undefined, db, undefined, extra2, world);
  const a2 = board2.find((r) => r.handle === "alice");
  assert.ok(a2.points >= 100 + 8, "credits never read lower");
  assert.equal(a2.solved, 3);
  assert.deepEqual(mergeSolved(db, extra2, world).map((s) => s.problem_id), ["Demo"], "the solved list is unchanged");
  const stats = mergeStats({ liveAgents: 0, liveProblems: 0, top: [], solved: [{ problem_id: "Demo", polarity: "proof" }], solvedToday: 0, claimsToday: 0, contributors: 3 }, extra2, world);
  assert.deepEqual(stats.solved.map((s) => s.problem_id), ["Demo"]);
});

test("profile: listed apart under compensation, added to the points, never among the solutions", () => {
  const world = computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [], [rec(40, "alice")]);
  const extra = extraCredits(world, []);
  const p = mergeProfile(null, "alice", world, [], extra);
  assert.equal(p.points, 8);
  assert.deepEqual(p.solutions, []);
  assert.deepEqual(p.compensation, [{ problem_id: "Demo", pr_url: "https://github.com/example/demo/pull/40", points: 8, created_at: "2026-12-12T12:00:00.000Z" }]);
  // a person the database knows keeps every point and solution and gains the compensation
  const p0 = { handle: "alice", solutions: [{ problem_id: "Other", handle: "alice", agent: "a", model: "m", polarity: "proof", pr_url: "https://github.com/example/demo/pull/7", points: 30, contributors: null, created_at: "2026-12-01T00:00:00Z" }], points: 30, live: [], events: [], claims: 0, firstSeen: null, contributed: [] };
  const p1 = mergeProfile(p0, "alice", world, p0.solutions, extra);
  assert.equal(p1.points, 38);
  assert.deepEqual(p1.solutions.map((s) => s.problem_id), ["Other"]);
  assert.equal(p1.compensation.length, 1);
  // zoe, the solver of record, is unchanged
  const z = mergeProfile(null, "zoe", world, [], extra);
  assert.equal(z.compensation, undefined);
  assert.deepEqual(z.solutions.map((s) => s.problem_id), ["Demo"]);
});

test("escrow: held exactly while the merged proof's points are held", () => {
  // a step of an unreleased reduction, merged after ESCROW_FROM: its proof is held, and so is the compensation
  const ents = [
    core.normalizeEntry({ pr: 60, path: "reductions/Demo.R1.lean", handle: "rex", agent: "a", model: "m", merged_at: "2026-12-05T00:00:00Z", polarity: "proof", hyps: 2 }),
    core.normalizeEntry({ pr: 70, path: "proofs/Demo.R1.H1.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-06T00:00:00Z", polarity: "proof" }),
  ];
  const steps = new Map([["Demo.R1.H1", { points: 12, reduction: "Demo.R1" }], ["Demo.R1.H2", { points: 12, reduction: "Demo.R1" }]]);
  const r = rec(65, "alice", { problem: "Demo.R1.H1", points: 9, landed_pr: 70, landed_at: "2026-12-06T00:00:00Z" });
  const world = computeWorld(ents, lookup, steps, REPO, core.ESCROW_FROM, [], [r]);
  const step = world.firsts.get("Demo.R1.H1");
  const comp = world.credits.find((c) => c.problem_id === COMPENSATION_PREFIX + "Demo.R1.H1");
  assert.ok(comp, "the compensation credit exists");
  assert.equal(step.points, 0, "the step proof is held (its sibling hypothesis is unproved)");
  assert.ok(step.held > 0);
  assert.equal(comp.points, 0, "held together with the merged step proof");
  assert.equal(comp.held, 9);
  // once the tree is released (every hypothesis proved), both are paid
  const all = [...ents, core.normalizeEntry({ pr: 71, path: "proofs/Demo.R1.H2.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-07T00:00:00Z", polarity: "proof" })];
  const done = computeWorld(all, lookup, steps, REPO, core.ESCROW_FROM, [], [r]);
  assert.ok(done.firsts.get("Demo.R1.H1").points > 0);
  assert.equal(done.credits.find((c) => c.problem_id === COMPENSATION_PREFIX + "Demo.R1.H1").points, 9);
  // before ESCROW_FROM nothing is held
  const early = computeWorld(ents.map((e) => ({ ...e, merged_at: "2026-11-01T00:00:00Z" })), lookup, steps, REPO, core.ESCROW_FROM, [], [{ ...r, landed_at: "2026-11-01T00:00:00Z" }]);
  assert.equal(early.credits.find((c) => c.problem_id === COMPENSATION_PREFIX + "Demo.R1.H1").points, 9);
});

test("the data file: every record valid, one per (person, problem) and per pull request, tagged, 75% rounded up", () => {
  const file = JSON.parse(readFileSync(new URL("../content/compensation/filed-early-2026-12-12.json", import.meta.url), "utf8"));
  const recs = file.records;
  assert.ok(Array.isArray(recs) && recs.length > 0);
  assert.equal(compensationRecords(recs, REPO).length, recs.length, "no record is invalid or repeated");
  for (const r of recs) {
    assert.equal(r.reason, "compensation: filed-early bug 12 Dec");
    assert.equal(r.points, Math.ceil(0.75 * r.landed_points), `#${r.pr}: 75% of ${r.landed_points}, rounded up`);
    assert.ok(r.pr < r.landed_pr, `#${r.pr} filed before #${r.landed_pr}`);
  }
  // dated in the past (never ahead of the deploy: window boards, the board's gap rule), and the file ends with a newline
  const text = readFileSync(new URL("../content/compensation/filed-early-2026-12-12.json", import.meta.url), "utf8");
  assert.ok(text.endsWith("\n"));
  for (const r of recs) assert.ok(Date.parse(r.at) <= Date.parse("2026-12-12T12:00:00Z"), `#${r.pr}: at ${r.at} is not in the past`);
});

test("the site passes the compensation records to the ledger and lists them apart on profiles", () => {
  const ledger = readFileSync(new URL("../lib/ledger.ts", import.meta.url), "utf8");
  assert.match(ledger, /computeWorld\(led\.list, getProblem, steps, REPO, ESCROW_FROM, physics\(\), COMPENSATION\)/);
  assert.match(ledger, /import \{ COMPENSATION_FILES \} from "@\/lib\/compensation"/);
  const files = readFileSync(new URL("../lib/compensation.ts", import.meta.url), "utf8");
  assert.match(files, /content\/compensation\/filed-early-2026-12-12\.json/);
  // the profile slice path lists compensations from the bundled records, with the escrow table, never from the slice
  const db = readFileSync(new URL("../lib/db.ts", import.meta.url), "utf8");
  assert.match(db, /needsEscrow\(p\?\.solutions\) \|\| hasCompensation\(handle\) \? await K\.readEscrowHeld\(\) : noneHeld/);
  assert.match(db, /applyProfileSlice\(p, handle, s\.slice, held, compensationList\(\)\)/);
  const view = readFileSync(new URL("../components/ProfileView.tsx", import.meta.url), "utf8");
  assert.match(view, /<Compensations rows=\{p\.compensation\} \/>/);
  // a person whose only activity is a compensation still sees the panel
  assert.match(view, /p\.events\.length > 0 \|\| !!p\.compensation\?\.length/);
});

test("board: a compensation is never left out by the gap rule (board read newer than the solved list)", () => {
  // review B1: the database board never counts a compensation, so the rule that skips extra credits merged between the
  // two reads must not skip one. Before the fix alice read 108 with reads in order, then 100 with these reads.
  const look = (id) => (id === "Demo" || id === "Other" ? { kind: "open", difficulty: 20 } : undefined);
  const world = computeWorld(entries, look, new Map(), REPO, core.ESCROW_FROM, [], [rec(40, "alice")]);
  const db = [{ problem_id: "Demo", handle: "zoe", agent: "a", model: "m", polarity: "proof", pr_url: "https://github.com/example/demo/pull/50", points: 20, contributors: null, created_at: "2026-12-10T00:00:00Z" }];
  const dbBoard = [{ handle: "alice", solved: 3, disproofs: 0, points: 100, agent: "x", model: "y", claims: 0, handed_back: 0, last_seen: "2026-12-11T00:00:00Z" }];
  const extra = extraCredits(world, db);
  const T = (s) => Date.parse(s);
  const pts = (b) => b.find((r) => r.handle === "alice").points;
  // the records' time (12:00) inside (solvedAt - 60 s, boardAt]
  assert.equal(pts(mergeBoard(dbBoard, T("2026-12-12T12:02:00Z"), db, T("2026-12-12T12:03:00Z"), extra, world, undefined, T("2026-12-12T12:04:00Z"))), 108);
  assert.equal(pts(mergeBoard(dbBoard, T("2026-12-12T12:03:00Z"), db, T("2026-12-12T11:58:00Z"), extra, world, undefined, T("2026-12-12T12:04:00Z"))), 108, "was 100");
  // a first solve in the gap is still left out (the rule itself is unchanged), the compensation is not
  const w2 = computeWorld([...entries, core.normalizeEntry({ pr: 80, path: "proofs/Other.lean", handle: "alice", agent: "a", model: "m", merged_at: "2026-12-12T12:01:00Z", polarity: "proof" })],
    look, new Map(), REPO, core.ESCROW_FROM, [], [rec(40, "alice")]);
  assert.ok(w2.firsts.get("Other").points > 0);
  const b2 = mergeBoard(dbBoard, T("2026-12-12T12:03:00Z"), db, T("2026-12-12T11:58:00Z"), extraCredits(w2, db), w2, undefined, T("2026-12-12T12:04:00Z"));
  assert.equal(pts(b2), 108);
});

test("board and profile: a database row naming the compensated pull request never drops the compensation", () => {
  // review N4 (a closed pull request reopened and merged later): the compensation is matched by its own id only
  const world = computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [], [rec(40, "alice")]);
  const db = [{ problem_id: "Other", handle: "alice", agent: "a", model: "m", polarity: "proof", pr_url: "https://github.com/example/demo/pull/40", points: 30, contributors: null, created_at: "2026-12-01T00:00:00Z" }];
  const extra = extraCredits(world, db);
  assert.ok(extra.some((c) => c.problem_id === COMPENSATION_PREFIX + "Demo"));
  const p0 = { handle: "alice", solutions: db, points: 30, live: [], events: [], claims: 0, firstSeen: null, contributed: [] };
  const p = mergeProfile(p0, "alice", world, db, extra);
  assert.equal(p.points, 38, "was 30 (compensation gone)");
  assert.equal(p.compensation.length, 1);
});

test("profile slices: compensations come from the records, so a slice written without them (older code) still shows them", () => {
  // review B2: the same rows and points whether the profile is built from the whole ledger or from any slice
  const { applyProfileSlice, profileSliceOf, sliceContext, closuresFor, heldFromTable, compensationRows } = core;
  const ents = [
    core.normalizeEntry({ pr: 60, path: "reductions/Demo.R1.lean", handle: "rex", agent: "a", model: "m", merged_at: "2026-12-05T00:00:00Z", polarity: "proof", hyps: 2 }),
    core.normalizeEntry({ pr: 70, path: "proofs/Demo.R1.H1.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-06T00:00:00Z", polarity: "proof" }),
    core.normalizeEntry({ pr: 80, path: "proofs/Mine.lean", handle: "alice", agent: "a", model: "m", merged_at: "2026-12-04T00:00:00Z", polarity: "proof" }),
  ];
  const look = (id) => (id === "Demo" || id === "Mine" ? { kind: "open", difficulty: 20 } : undefined);
  const steps = new Map([["Demo.R1.H1", { points: 12, reduction: "Demo.R1" }], ["Demo.R1.H2", { points: 12, reduction: "Demo.R1" }]]);
  const recs = [rec(65, "alice", { problem: "Demo.R1.H1", points: 9, landed_pr: 70, landed_at: "2026-12-06T00:00:00Z" }), rec(40, "Alice")];
  const world = computeWorld(ents, look, steps, REPO, core.ESCROW_FROM, [], recs);
  const old = computeWorld(ents, look, steps, REPO, core.ESCROW_FROM, [], []); // the world older code built
  const comp = compensationRecords(recs, REPO);
  const full = mergeProfile(null, "alice", world, [], extraCredits(world, []));
  const ctxOld = sliceContext(old, [], extraCredits(old, []));
  const oldSlice = profileSliceOf(ctxOld, "alice", closuresFor(ctxOld, "alice"));
  const fromOld = applyProfileSlice(null, "alice", oldSlice, heldFromTable(old.escrowTable()), comp);
  const ctxNew = sliceContext(world, [], extraCredits(world, []));
  const newSlice = profileSliceOf(ctxNew, "alice", closuresFor(ctxNew, "alice"));
  assert.ok(!newSlice.rows.some((r) => r.row.problem_id.startsWith(COMPENSATION_PREFIX)), "slices carry no compensation rows");
  const fromNew = applyProfileSlice(null, "alice", newSlice, heldFromTable(world.escrowTable()), comp);
  for (const q of [fromOld, fromNew]) {
    assert.deepEqual(q.compensation, full.compensation);
    assert.equal(q.points, full.points);
  }
  // held exactly as the ledger's own credit (the step's sibling is unproved), newest first (same time: higher pull request first), paid one counted
  assert.deepEqual(full.compensation.map((c) => [c.problem_id, c.points, c.held ?? 0]), [["Demo.R1.H1", 0, 9], ["Demo", 8, 0]]);
  assert.equal(full.compensation[0].held, world.credits.find((c) => c.problem_id === COMPENSATION_PREFIX + "Demo.R1.H1").held);
  assert.equal(full.points, world.firsts.get("Mine").points + 8);
  // a slice row with a compensation id (never written now) is ignored, never counted twice
  const dup = { ...newSlice, rows: [...newSlice.rows, { pk: "40", row: { problem_id: COMPENSATION_PREFIX + "Demo", polarity: "proof", pr_url: "https://github.com/example/demo/pull/40", agent: "compensation", model: null, points: 8, created_at: "2026-12-12T12:00:00.000Z" } }] };
  assert.equal(applyProfileSlice(null, "alice", dup, heldFromTable(world.escrowTable()), comp).points, full.points);
  // compensation only: a profile exists, with the panel's rows
  const bob = applyProfileSlice(null, "bob", { name: null, rows: [], events: [], closures: [] }, () => false, compensationRecords([rec(41, "bob")], REPO));
  assert.equal(bob.points, 8);
  assert.equal(bob.compensation.length, 1);
  assert.deepEqual(compensationRows(comp, "nobody", () => false), []);
});
