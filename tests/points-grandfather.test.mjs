// A reclassified problem (an open problem found settled elsewhere and relabelled known, or claimed: lib/points.ts `was`)
// keeps its former points for work merged before the change, so no credit already earned or shown drops.
// Run: node --experimental-strip-types --no-warnings --test tests/points-grandfather.test.mjs
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});
const { points, pointsAtMerge, mergeTime, quotePoints } = await import("../lib/points.ts");
const { computeWorld, normalizeEntry } = await import("../lib/ledgercore.ts");

// (in the past: the ledger ignores merge times in the future)
const UNTIL = "2026-12-08T00:00:00Z";
const before = "2026-12-05T10:00:00Z"; // merged before the change (and after scoring v2)
const after = "2026-12-10T10:00:00Z";
const base = { id: "Demo", difficulty: 60, fame: 80 };
const open = { ...base, kind: "open" };
const relabelled = { ...base, kind: "known", was: { kind: "open", until: UNTIL } };
const claimed = { ...base, kind: "open", fame: 50, was: { kind: "open", fame: 80, until: UNTIL } };

test("points before `until` are the former kind's, after it the new kind's", () => {
  assert.ok(points(open, before) > points({ ...base, kind: "known" }, before), "an open problem is worth more");
  assert.equal(points(relabelled, before), points(open, before));
  assert.equal(points(relabelled, Date.parse(UNTIL) - 1), points(open, before));
  assert.equal(points(relabelled, UNTIL), points({ ...base, kind: "known" }, UNTIL));
  assert.equal(points(relabelled, after), points({ ...base, kind: "known" }, after));
  // before scoring v2 the old formula still applies, with the former kind
  assert.equal(points(relabelled, "2026-11-01T00:00:00Z"), points(open, "2026-11-01T00:00:00Z"));
  // a claim lowers fame: the former fame sets the points before `until`
  assert.equal(points(claimed, before), points(open, before));
  assert.equal(points(claimed, after), points({ ...base, kind: "open", fame: 50 }, after));
  // no `was`: unchanged behaviour
  assert.equal(points({ ...base, kind: "known", was: null }, before), points({ ...base, kind: "known" }, before));
});

const entry = (pr, path, handle, when, hyps = null) => normalizeEntry({ pr, path, polarity: "proof", hyps, handle, merged_at: when });
const world = (problem, entries) => computeWorld(entries, (id) => (id === "Demo" ? problem : undefined), new Map(), "example/demo");
const sum = (w, h) => (w.byHandle.get(h) ?? []).reduce((a, c) => a + c.points + (c.held ?? 0), 0);

test("the ledger gives steps merged before the change the same points (paid or held) as before it", () => {
  const entries = [
    entry(1, "reductions/Demo.R1.lean", "author", before, 2),
    entry(2, "proofs/Demo.R1.H1.lean", "alice", before),
    entry(3, "proofs/Demo.R1.H2.lean", "bob", before),
  ];
  for (const p of [relabelled, claimed]) {
    const was = world(open, entries), now = world(p, entries);
    for (const h of ["author", "alice", "bob"]) assert.equal(sum(now, h), sum(was, h), `${h} keeps ${sum(was, h)}`);
    for (const id of ["Demo.R1.H1", "Demo.R1.H2", "Demo"]) {
      assert.equal(now.firsts.get(id)?.points, was.firsts.get(id)?.points, id);
      assert.equal(now.firsts.get(id)?.held ?? 0, was.firsts.get(id)?.held ?? 0, id);
    }
  }
  // An unfinished tree (held steps) keeps its held amount too.
  const held = entries.slice(0, 2);
  assert.equal(sum(world(relabelled, held), "alice"), sum(world(open, held), "alice"));
  assert.ok(sum(world(open, held), "alice") > 0);
});

test("work merged after the change is scored as the new kind", () => {
  const entries = [entry(1, "reductions/Demo.R1.lean", "author", after, 2), entry(2, "proofs/Demo.R1.H1.lean", "alice", after), entry(3, "proofs/Demo.R1.H2.lean", "bob", after)];
  const known = { ...base, kind: "known" };
  assert.equal(world(relabelled, entries).firsts.get("Demo.R1.H1").points, world(known, entries).firsts.get("Demo.R1.H1").points);
  const direct = [entry(4, "proofs/Demo.lean", "carol", after)];
  assert.equal(world(relabelled, direct).firsts.get("Demo").points, points(known, after));
});

test("every \"from\" in the data parses (settled_elsewhere files and claimed overrides)", () => {
  const dir = new URL("../data/settled_elsewhere/", import.meta.url);
  const froms = [];
  for (const f of readdirSync(dir).filter((f) => f.endsWith(".json"))) {
    for (const [id, e] of Object.entries(JSON.parse(readFileSync(new URL(f, dir), "utf8")).entries ?? {})) if (e.from) froms.push([id, e.from]);
  }
  for (const o of JSON.parse(readFileSync(new URL("../data/status_overrides.json", import.meta.url), "utf8")).entries) {
    if (o.from) { assert.equal(o.status, "claimed", `${o.id}: "from" is read on claimed entries only`); froms.push([o.id, o.from]); }
  }
  assert.ok(froms.length > 0);
  for (const [id, from] of froms) assert.ok(Number.isFinite(Date.parse(from)) && /Z$/.test(from), `${id}: ${from}`);
  // the reclassifications of the 12 Dec 2026 sweep share one cutoff (moved together, never one alone)
  const sweep = froms.filter(([, from]) => from.startsWith("2026-12-1"));
  assert.equal(sweep.length, 19);
  assert.deepEqual([...new Set(sweep.map(([, from]) => from))], ["2026-12-13T00:00:00Z"]);
});

test("a credit is scored at its merge time, not when the credit call arrives (app/api/verdict/route.ts)", () => {
  // merged 2 minutes before the change, the credit call 2 minutes after it: the open-problem points, as the ledger shows
  const merged = Date.parse(UNTIL) - 120_000, called = Date.parse(UNTIL) + 120_000;
  const atMerge = pointsAtMerge(relabelled, mergeTime(new Date(merged).toISOString(), called), "2026-12-07T00:00:00Z", called);
  assert.equal(atMerge, points(open, merged));
  assert.ok(atMerge > points(relabelled, called), "the credit call's own time would have stored less");
  // the ledger's figure for the same merge
  const w = world(relabelled, [entry(5, "proofs/Demo.lean", "dave", new Date(merged).toISOString())]);
  assert.equal(w.firsts.get("Demo").points, atMerge);
  // merged after the change: the new kind's points
  assert.equal(pointsAtMerge(relabelled, mergeTime(new Date(called - 1000).toISOString(), called), null, called), points(relabelled, called));
  // claimed (fame lowered): the same rule
  assert.equal(pointsAtMerge(claimed, merged, null, called), points(open, merged));
});

test("a merge time that cannot be right is not believed; without one, never below either end", () => {
  const now = Date.parse("2026-12-14T00:00:00Z");
  assert.equal(mergeTime("2026-12-13T23:00:00Z", now), Date.parse("2026-12-13T23:00:00Z"));
  assert.equal(mergeTime(Date.parse("2026-12-13T23:00:00Z"), now), Date.parse("2026-12-13T23:00:00Z"));
  // what the ledger would not take either (lib/ledgercore.ts normalizeEntry): not a time, before 2026, over an hour ahead
  for (const bad of [undefined, null, "", "yesterday", "2025-12-31T23:59:59Z", "2026-12-14T02:00:00Z", {}, NaN]) assert.equal(mergeTime(bad, now), null, String(bad));
  assert.equal(mergeTime("2026-12-14T00:30:00Z", now), now, "a clock a little ahead: read as now");
  // an older caller (no merge time): the higher of the scorings when the pull request was opened and now
  const opened = "2026-12-07T23:00:00Z", later = "2026-12-09T00:00:00Z";
  assert.equal(pointsAtMerge(relabelled, null, opened, Date.parse(later)), points(open, opened));
  assert.equal(pointsAtMerge(relabelled, null, null, Date.parse(later)), points(relabelled, later));
  assert.equal(pointsAtMerge(open, null, opened, Date.parse(later)), points(open, later));
});

test("the verdict route scores every credit through pointsAtMerge and the callers send the merge time", () => {
  const route = readFileSync(new URL("../app/api/verdict/route.ts", import.meta.url), "utf8");
  assert.doesNotMatch(route, /scorePoints|\bpoints\(\s*\w+\s*\)/, "a credit scored at the call's own time");
  assert.equal(route.match(/pointsAtMerge\(/g)?.length, 3, "maintainer replay, reduction, proof");
  assert.equal(route.match(/mergeTime\(b\.mergedAt\)/g)?.length, 4, "maintainer replay (and its check), receipt, pull request");
  assert.match(route, /mergeTime\(rec\.landedAt\)/);
  const credit = readFileSync(new URL("../tools/credit.sh", import.meta.url), "utf8");
  assert.match(credit, /mergedAt: \(\$pr\.merged_at \/\/ null\)/);
  const batch = readFileSync(new URL("../tools/site_batch.sh", import.meta.url), "utf8");
  assert.match(batch, /\{mergedAt: \$at\}/);
});

test("a lease quote never exceeds the credit, whenever the proof merges (quotePoints)", () => {
  const leaseAt = Date.parse(UNTIL) - 3600_000; // an hour before the change
  for (const p of [relabelled, claimed]) {
    const q = quotePoints(p, leaseAt);
    assert.ok(q <= points(p, leaseAt), "merged before the change");
    assert.ok(q <= points(p, Date.parse(UNTIL) + 1), "merged after the change");
    assert.equal(q, points(p, Date.parse(UNTIL) + 1));
    assert.equal(quotePoints(p, Date.parse(UNTIL) + 1), points(p, Date.parse(UNTIL) + 1), "after the change: the points");
  }
  assert.equal(quotePoints(open, leaseAt), points(open, leaseAt), "not reclassified: the points");
  const route = readFileSync(new URL("../app/api/desk/next/route.ts", import.meta.url), "utf8");
  assert.equal(route.match(/quotePoints\(/g)?.length, 3, "both takes and the quote shown");
});

test("a former unformalized kind is not restored (a statement merged since makes it provable)", () => {
  const p = { ...base, kind: "open", fame: 50, was: { kind: "unformalized", fame: 80, until: UNTIL } };
  assert.ok(points(p, before) > 0);
  assert.equal(points(p, before), points({ ...base, kind: "open" }, before));
});
