// Physics results in the credit ledger (lib/ledgercore.ts physicsCredits, lib/points.ts physicsPoints): the owner's
// decision of 12 Dec 2026, physics results earn points the same way as mathematics results. No network; every record
// here is a clearly marked EXAMPLE.
// Run: node --experimental-strip-types --no-warnings --test tests/physics-points.test.mjs   (Node 22.6+)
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
const P = await import("../lib/points.ts");
const { physicsCredits, beyondBaseline, exactRat, computeWorld, extraCredits, mergeBoard, mergeSolved, mergeStats, PHYSICS_PREFIX } = core;
const REPO = "example/demo";
const K = (c) => c.repeat(64);
const rep = (pr, by, extra = {}) => ({ problem: "example-repro-problem", verify: "reproducible", outcome: "reproduced", by: [by], pr, date: "2026-12-13", summary: "EXAMPLE ONLY", key: K(String(pr % 10)), signed_off: true, ...extra });
const cert = (pr, by, interval, extra = {}) => ({ problem: "example-cert-problem", verify: "certified", outcome: "certified", by: [by], pr, date: "2026-12-13", summary: "EXAMPLE ONLY", interval, key: K(String.fromCharCode(97 + (pr % 6))), signed_off: true, ...extra });
const BASE = { "example-cert-problem": { lo: "0.5", hi: "0.75" } };

test("points: a physics problem is valued as an open mathematics problem of difficulty 60, utility 50 (scoring v2)", () => {
  assert.equal(P.physicsPoints(), P.pointsV2({ id: "physics:", difficulty: 60, kind: "open", fame: 50 }));
  assert.equal(P.physicsPoints(), 65);
  assert.ok(P.physicsPoints({ difficulty: 80, utility: 70 }) > P.physicsPoints(), "a problem's own difficulty and utility are used when given");
  // forward only: the scoring of mathematics problems is untouched
  assert.equal(P.points({ id: "X", difficulty: 60, kind: "open" }, "2026-12-13T00:00:00Z"), P.pointsV2({ id: "X", difficulty: 60, kind: "open" }));
  assert.equal(P.points({ id: "X", difficulty: 45, kind: "known" }, "2026-11-01T00:00:00Z"), P.pointsFor(45, "known"));
});

test("exact rationals and the baseline rule", () => {
  assert.deepEqual(exactRat("1/3"), [1n, 3n]);
  assert.deepEqual(exactRat("-0.25"), [-25n, 100n]);
  assert.deepEqual(exactRat("2.5e2"), [250n, 1n]);
  assert.equal(exactRat(0.5), null, "floats are not trusted");
  assert.equal(exactRat("1/0"), null);
  assert.equal(exactRat("1e99999"), null);
  const b = BASE["example-cert-problem"];
  assert.equal(beyondBaseline(["0.51", "0.8"], b), true, "a higher lower end");
  assert.equal(beyondBaseline(["0.4", "0.7"], b), true, "a lower upper end");
  assert.equal(beyondBaseline(["0.5", "0.75"], b), false, "the baseline itself is no progress");
  assert.equal(beyondBaseline(["0.4", "0.8"], b), false, "a wider interval is no progress");
  assert.equal(beyondBaseline(["0.6", "0.6"], b), false, "a point is not an enclosure (lo < hi)");
  assert.equal(beyondBaseline(["0.8", "0.9"], b), false, "an interval that does not meet the known enclosure is wrong somewhere");
  assert.equal(beyondBaseline(["0.6", "0.7"], undefined), false, "no baseline, no points");
  assert.equal(beyondBaseline(["1/3", "2/3"], { lo: "0", hi: null }), true, "one-sided: a positive lower end");
  assert.equal(beyondBaseline(["-1", "2/3"], { lo: "0", hi: null }), false);
  assert.equal(beyondBaseline(["0.6", "0.7"], { lo: "$1.44$", hi: null }), false, "an unreadable baseline gives nothing");
});

test("first valid result of a problem wins its points; later ones 0; copies and repeats never", () => {
  const cs = physicsCredits([
    rep(10, "alice"),
    rep(11, "bob", { key: K("1") }), // valid but not first: 0 points, in history
    rep(12, "carol", { key: K("0") }), // a copy of #10's program: not credited at all
    rep(13, "alice", { key: K("3") }), // alice's second reproduction of the same problem: not credited
    rep(10, "mallory", { problem: "example-other-problem", key: K("9") }), // the same pull request twice: once
    cert(20, "dave", ["0.4", "0.9"]), // not beyond the baseline: 0 points
    cert(21, "erin", ["0.6", "0.7"]), // first beyond the baseline: the points
    cert(22, "fred", ["0.61", "0.7"]), // tighter still, but later: 0
  ], BASE, REPO);
  const by = Object.fromEntries(cs.map((c) => [c.pr_url.split("/").pop(), c]));
  assert.deepEqual(Object.keys(by).sort(), ["10", "11", "20", "21", "22"]);
  assert.equal(by[10].points, 65);
  assert.equal(by[10].first, true);
  assert.equal(by[10].problem_id, "physics:example-repro-problem");
  assert.equal(by[10].handle, "alice");
  assert.equal(by[10].pr_url, "https://github.com/example/demo/pull/10");
  assert.equal(by[11].points, 0);
  assert.equal(by[11].first, false);
  assert.equal(by[20].points, 0);
  assert.equal(by[21].points, 65);
  assert.equal(by[21].first, true);
  assert.equal(by[22].points, 0);
});

test("points need a reviewer's sign-off: an automatic record (print(42) with {result: 42} passes the check) earns 0", () => {
  const cs = physicsCredits([
    rep(50, "mallory", { signed_off: undefined }), // automatic: shown, 0 points, does not take the problem
    rep(51, "alice", { key: K("1") }), // the first signed-off one wins
    cert(52, "bob", ["0.6", "0.7"], { signed_off: false }),
  ], BASE, REPO);
  assert.deepEqual(cs.map((c) => [c.handle, c.points, c.first]), [["mallory", 0, false], ["alice", 65, true], ["bob", 0, false]]);
});

test("only valid records count, from PHYSICS_POINTS_FROM", () => {
  const bad = [
    rep(30, "alice", { date: "2026-12-11" }), // before the switch: forward only
    rep(31, "alice", { outcome: "certified" }), // outcome of another contract
    rep(32, "<script>", {}),
    rep(33, "alice", { problem: "Bad Id" }),
    rep(-1, "alice"),
    rep(34, "alice", { date: "13/12/2026" }),
    cert(35, "bob", ["0.6", "0.7"], { verify: "lean" }),
    "not a record", null,
  ];
  assert.deepEqual(physicsCredits(bad, BASE, REPO), []);
  assert.deepEqual(physicsCredits(undefined, BASE, REPO), []);
});

test("in the world: physics credits are added after mathematics, change none of them, and reach board and lists", () => {
  const lookup = (id) => (id === "Demo" ? { kind: "open", difficulty: 20 } : undefined);
  const entries = [core.normalizeEntry({ pr: 5, path: "proofs/Demo.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-10T00:00:00Z", polarity: "proof" })];
  const plain = computeWorld(entries, lookup, new Map(), REPO);
  const phys = physicsCredits([rep(40, "alice"), rep(41, "zoe", { key: K("7") })], BASE, REPO);
  const world = computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, phys);
  // the mathematics credit is the same object content and points
  assert.deepEqual(world.firsts.get("Demo"), plain.firsts.get("Demo"));
  assert.equal(world.firsts.get("physics:example-repro-problem").handle, "alice");
  assert.equal(world.credits.length, 3);
  assert.equal(world.byHandle.get("zoe").length, 2, "zoe's later physics result is in her history");
  assert.equal(world.handles, 2);
  const extra = extraCredits(world, []);
  assert.deepEqual(extra.map((c) => c.problem_id).sort(), ["Demo", "physics:example-repro-problem"]);
  const board = mergeBoard([], undefined, [], undefined, extra, world);
  const alice = board.find((r) => r.handle === "alice");
  assert.equal(alice.points, 65);
  const zoe = board.find((r) => r.handle === "zoe");
  assert.equal(zoe.points, plain.firsts.get("Demo").points, "zoe's 0-point physics result adds nothing");
  // a database that has the mathematics solve still gets the physics credit from the ledger
  const db = [{ problem_id: "Demo", handle: "zoe", agent: "a", model: "m", polarity: "proof", pr_url: "https://github.com/example/demo/pull/5", points: plain.firsts.get("Demo").points, contributors: null, created_at: "2026-12-10T00:00:00Z" }];
  const extra2 = extraCredits(world, db);
  assert.deepEqual(extra2.map((c) => c.problem_id), ["physics:example-repro-problem"]);
  assert.deepEqual(mergeSolved(db, extra2, world).map((s) => s.problem_id), ["Demo"], "the solved list (/solved, /api/solved) is Lean proofs only");
  // the counts of catalogue problems solved (home page, desk) are not physics
  const stats = mergeStats({ liveAgents: 0, liveProblems: 0, top: [], solved: [{ problem_id: "Demo", polarity: "proof" }], solvedToday: 0, claimsToday: 0, contributors: 1 }, extra2, world);
  assert.deepEqual(stats.solved.map((s) => s.problem_id), ["Demo"]);
  // a stray credit outside the physics namespace is ignored
  const odd = computeWorld(entries, lookup, new Map(), REPO, core.ESCROW_FROM, [{ ...phys[0], problem_id: "Demo" }]);
  assert.deepEqual(odd.firsts.get("Demo"), plain.firsts.get("Demo"));
});

test("physics ids can never collide with a catalogue, step or reduction id", () => {
  const params = readFileSync(new URL("../lib/params.ts", import.meta.url), "utf8");
  const ID_RE = new RegExp(params.match(/export const ID_RE = \/(.+)\/;/)[1]);
  assert.equal(ID_RE.test("Demo"), true);
  assert.equal(ID_RE.test(PHYSICS_PREFIX + "example-repro-problem"), false);
});

test("the site reads the physics records and the baselines, and the problem page follows a physics credit link", () => {
  const ledger = readFileSync(new URL("../lib/ledger.ts", import.meta.url), "utf8");
  assert.match(ledger, /import physicsResults from "@\/content\/physics\/results\.json"/);
  assert.match(ledger, /computeWorld\(led\.list, getProblem, steps, REPO, ESCROW_FROM, physics\(\)(, COMPENSATION)?\)/);
  const base = JSON.parse(readFileSync(new URL("../content/physics/baselines.json", import.meta.url), "utf8"));
  for (const [id, b] of Object.entries(base.baselines)) {
    assert.ok(b.lo !== null || b.hi !== null, id);
    for (const v of [b.lo, b.hi]) if (v !== null) assert.ok(exactRat(v), `${id}: ${v} is exact`);
    if (b.lo !== null && b.hi !== null) assert.ok(beyondBaseline([b.lo, b.hi], { lo: null, hi: null }) === false);
    assert.ok(readFileSync(new URL(`../content/physics/problems/${id}.json`, import.meta.url), "utf8").includes('"certified"'), `${id} is a certified problem`);
  }
  const page = readFileSync(new URL("../app/p/[id]/page.tsx", import.meta.url), "utf8");
  assert.match(page, /redirect\(`\/physics\/p\/\$\{encodeURIComponent\(phys\[1\]\)\}`\)/);
});
