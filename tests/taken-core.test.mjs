// lib/taken-core.ts: the desk's list of taken problems (12 Dec 2026: agents were sent to problems already filed).
// node --experimental-strip-types --no-warnings --test tests/taken-core.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { buildTaken, overCap, takenByOther, takenRows, takenView, HANDLE_CAP, LIST_MARGIN_MS, SUBMIT_HOLD_MS, SUBMIT_HOURS } from "../lib/taken-core.ts";

const NOW = Date.parse("2026-12-12T12:00:00Z");
const iso = (msAgo) => new Date(NOW - msAgo).toISOString();
const MIN = 60_000;

test("takenRows keeps the old shape and the new fields, drops bad rows", () => {
  const rows = takenRows([
    { id: "erdos-1", pr: 10, since: "2026-12-12T10:00:00Z" },                                  // an older merger's row
    { id: "erdos-2", pr: 11, since: "2026-12-12T10:00:00Z", by: "alice", ok: true },
    { id: "erdos-3", pr: 12, since: "x", by: "bob", f: "proofs/erdos-3.lean" },                // a batch file
    { id: "erdos-4", pr: 13, since: "x", by: "bob", f: "proofs/other.lean" },                  // file of another problem
    { id: "bad id!", pr: 14, since: "x" },
    { id: "erdos-5", pr: 0, since: "x" },
    { id: "erdos-6", pr: 15, since: "x", by: "not a handle", ok: "yes" },
    null,
  ]);
  assert.deepEqual(rows, [
    { id: "erdos-1", pr: 10, since: "2026-12-12T10:00:00Z", src: "pr" },
    { id: "erdos-2", pr: 11, since: "2026-12-12T10:00:00Z", by: "alice", ok: true, src: "pr" },
    { id: "erdos-3", pr: 12, since: "x", by: "bob", f: "proofs/erdos-3.lean", src: "batch" },
    { id: "erdos-6", pr: 15, since: "x", src: "pr" },
  ]);
});

test("the merger's rows: a passed check first, then the lowest pull request", () => {
  const kv = takenRows([
    { id: "p", pr: 30, since: iso(60 * MIN), by: "carol" },
    { id: "p", pr: 20, since: iso(90 * MIN), by: "bob" },
    { id: "p", pr: 40, since: iso(30 * MIN), by: "dave", ok: true },
  ]);
  const m = buildTaken(kv, NOW - 5 * MIN, NOW - 10 * MIN, [], NOW);
  const t = m.get("p");
  assert.equal(t.pr, 40);
  assert.equal(t.ok, true);
  assert.deepEqual(t.rows.map((r) => r.pr), [40, 20, 30]);
});

test("a submit event bridges until both lists were made after it, then the problem is free again", () => {
  const kv = takenRows([{ id: "listed", pr: 5, since: iso(3 * 3600_000), by: "alice" }]);
  const published = NOW - 5 * MIN, batches = NOW - 20 * MIN;
  const events = [
    { problem_id: "fresh", handle: "bob", created_at: iso(30 * MIN) },          // after the lists: counts
    { problem_id: "covered", handle: "carol", created_at: iso(70 * MIN) },      // 50 min before the batch list: dropped
    { problem_id: "listed", handle: "alice", created_at: iso(2 * 3600_000) },   // has its row anyway
    { problem_id: "old", handle: "dan", created_at: iso((SUBMIT_HOURS + 1) * 3600_000) },
  ];
  const m = buildTaken(kv, published, batches, events, NOW);
  assert.equal(m.get("fresh")?.by, "bob");
  assert.equal(m.get("fresh")?.rows[0].src, "submit");
  assert.equal(m.has("covered"), false);
  assert.equal(m.has("old"), false);
  assert.equal(m.get("listed").pr, 5);   // the pull request row ranks before the event
  // the edge: exactly at min(lists) - margin is covered, a second after is not
  const edge = buildTaken(kv, published, batches, [
    { problem_id: "a", handle: "x", created_at: new Date(batches - LIST_MARGIN_MS).toISOString() },
    { problem_id: "b", handle: "x", created_at: new Date(batches - LIST_MARGIN_MS + 1000).toISOString() },
  ], NOW);
  assert.equal(edge.has("a"), false);
  assert.equal(edge.has("b"), true);
});

test("without a batch list date (an older merger) or without a publication, events count their 2 hours", () => {
  const ev = [{ problem_id: "e", handle: "bob", created_at: iso(90 * MIN) }];
  assert.equal(buildTaken(takenRows([]), NOW - 5 * MIN, null, ev, NOW).has("e"), true);
  assert.equal(buildTaken(null, 0, null, ev, NOW).has("e"), true);
});

test("a submit event holds its problem at most 2 hours (it proves nothing: anyone can release a lease so)", () => {
  assert.equal(SUBMIT_HOLD_MS, 2 * 3600_000);
  const ev = [
    { problem_id: "in", handle: "bob", created_at: new Date(NOW - SUBMIT_HOLD_MS).toISOString() },        // exactly 2 h: still
    { problem_id: "out", handle: "bob", created_at: new Date(NOW - SUBMIT_HOLD_MS - 1000).toISOString() }, // a second more: free
    { problem_id: "five", handle: "bob", created_at: iso(5 * 3600_000) },                                  // 5 h (6 before v3)
  ];
  for (const m of [buildTaken(null, 0, null, ev, NOW), buildTaken(takenRows([]), NOW, null, ev, NOW)]) {
    assert.equal(m.has("in"), true);
    assert.equal(m.has("out"), false);
    assert.equal(m.has("five"), false);
  }
  // an hour later the same event is gone from the desk's map and from GET /api/desk/taken
  const later = NOW + 3600_000;
  assert.equal(buildTaken(null, 0, null, ev, later).has("in"), false);
  assert.deepEqual(takenView(["in"], "alice", buildTaken(null, 0, null, ev, later), new Set(), "o/r", new Map(), later), {});
});

test("per-handle cap: a handle that released more than 20 problems as submitted in 6 hours holds none", () => {
  assert.equal(HANDLE_CAP, 20);
  const burst = (h, n, ago = MIN) => Array.from({ length: n }, (_, i) => ({ problem_id: `${h}-${i}`, handle: h, created_at: iso(ago) }));
  // exactly the cap: all held; one more: none, while another handle's stay held
  const atCap = buildTaken(null, 0, null, burst("ok", HANDLE_CAP), NOW);
  assert.equal(atCap.size, HANDLE_CAP);
  const events = [...burst("Griefer", HANDLE_CAP + 1), ...burst("bob", 3)];
  const m = buildTaken(null, 0, null, events, NOW);
  assert.equal([...m.keys()].filter((k) => k.startsWith("Griefer")).length, 0);
  assert.equal([...m.keys()].filter((k) => k.startsWith("bob")).length, 3);
  assert.deepEqual([...overCap(events, NOW)], ["griefer"]);   // case-insensitive
  // the same problem released again and again counts once
  assert.equal(overCap(Array.from({ length: 50 }, () => ({ problem_id: "same", handle: "x", created_at: iso(MIN) })), NOW).size, 0);
  // counted over 6 hours, though each event holds only 2: 21 problems released 3-5 h ago still cap the handle now
  const old = burst("slow", HANDLE_CAP + 1, 4 * 3600_000);
  const m2 = buildTaken(null, 0, null, [...old, { problem_id: "fresh", handle: "slow", created_at: iso(MIN) }], NOW);
  assert.equal(m2.has("fresh"), false);
  // older than 6 hours: no longer counted
  assert.equal(overCap(burst("gone", HANDLE_CAP + 1, (SUBMIT_HOURS + 1) * 3600_000), NOW).size, 0);
  // a capped handle's pull requests (the merger's rows) still count: only the unverified events are ignored
  const m3 = buildTaken(takenRows([{ id: "Griefer-0", pr: 4, since: "s", by: "Griefer" }]), NOW, NOW - 70 * MIN, events, NOW);
  assert.equal(m3.get("Griefer-0")?.pr, 4);
  assert.equal(m3.get("Griefer-0")?.rows.length, 1);
});

test("takenByOther never counts your own filing", () => {
  const m = buildTaken(takenRows([{ id: "p", pr: 9, since: "s", by: "Alice" }]), NOW, NOW, [
    { problem_id: "p", handle: "bob", created_at: iso(MIN) },
  ], NOW);
  assert.equal(takenByOther(m.get("p"), "alice")?.by, "bob");
  assert.equal(takenByOther(m.get("p"), "bob")?.by, "Alice");
  const own = buildTaken(takenRows([{ id: "q", pr: 9, since: "s", by: "alice" }]), NOW, NOW, [], NOW);
  assert.equal(takenByOther(own.get("q"), "ALICE"), null);
  assert.equal(takenByOther(undefined, "x"), null);
});

test("takenView: on main, another author's pull request, a fresh submission; nothing for free or own", () => {
  const m = buildTaken(takenRows([
    { id: "pr1", pr: 7, since: "s", by: "bob", ok: true },
    { id: "b1", pr: 8, since: "s", by: "bob", f: "proofs/b1.lean" },
    { id: "mine", pr: 9, since: "s", by: "alice" },
  ]), NOW, NOW, [{ problem_id: "sub", handle: "carol", created_at: iso(MIN) }], NOW);
  const v = takenView(["pr1", "b1", "sub", "mine", "free", "main1"], "alice", m, new Set(["main1"]), "o/r");
  assert.deepEqual(Object.keys(v).sort(), ["b1", "main1", "pr1", "sub"]);
  assert.equal(v.pr1.why, "pr");
  assert.equal(v.pr1.passed, true);
  assert.match(v.pr1.hint, /github\.com\/o\/r\/pull\/7/);
  assert.equal(v.b1.why, "batch");
  assert.equal(v.sub.why, "submitted");
  assert.equal(v.sub.by, "carol");
  assert.equal(v.main1.why, "on_main");
});

test("twins: a problem listed twice is taken through its other listing", async () => {
  const { twinOf, TWINS } = await import("../lib/taken-core.ts");
  assert.equal(twinOf("mo-272953"), "mse-2335075");
  assert.equal(twinOf("mse-2335075"), "mo-272953");
  assert.equal(twinOf("erdos-1"), undefined);
  assert.equal(new Set(TWINS.flat()).size, TWINS.length * 2);   // each listing in one pair only
  const m = buildTaken(takenRows([{ id: "oeis-a087811", pr: 3, since: "s", by: "bob" }]), NOW, NOW, [], NOW);
  const v = takenView(["oeis-a008621", "erdos-334", "free"], "alice", m, new Set(["Green59.green_59"]), "o/r");
  assert.equal(v["oeis-a008621"].why, "pr");
  assert.equal(v["oeis-a008621"].twin, "oeis-a087811");
  assert.match(v["oeis-a008621"].hint, /same problem, listed twice/);
  assert.equal(v["erdos-334"].why, "on_main");
  assert.equal(v["erdos-334"].twin, "Green59.green_59");
  assert.equal(v.free, undefined);
});

test("site queue: another author's receipt counts (for the twin too), your own never, 2 hours at most, not over the cap", () => {
  const m = buildTaken(takenRows([]), NOW, NOW, [], NOW);
  const t = iso(30 * MIN);
  const q = new Map([
    ["proofs/a.lean", { seq: 5, handle: "bob", receivedAt: t }],
    ["proofs/mine.lean", { seq: 6, handle: "Alice", receivedAt: t }],
    ["proofs/oeis-a212211.lean", { seq: 7, handle: "bob", receivedAt: t }],
    ["proofs/old.lean", { seq: 8, handle: "bob", receivedAt: new Date(NOW - SUBMIT_HOLD_MS - 1000).toISOString() }],
    ["proofs/undated.lean", { seq: 9, handle: "bob", receivedAt: "t" }],
    ["proofs/g.lean", { seq: 10, handle: "Griefer", receivedAt: t }],
  ]);
  const v = takenView(["a", "mine", "oeis-a212210", "b", "old", "undated", "g"], "alice", m, new Set(), "o/r", q, NOW, new Set(["griefer"]));
  assert.deepEqual(Object.keys(v).sort(), ["a", "oeis-a212210"]);
  assert.equal(v.a.why, "site");
  assert.equal(v.a.seq, 5);
  assert.equal(v.a.since, t);
  assert.equal(v["oeis-a212210"].twin, "oeis-a212211");
});
