// /a/<handle> in another case than the board's (#173493: /a/abelcz showed 0 points and "No activity yet" for AbelCz,
// 140 points). The desk's profile is looked up as spelled; the page now redirects an empty profile to the spelling the
// board knows. Who gets credit, and how much, is not touched. No network, no database.
// Run: node --experimental-strip-types --no-warnings --test tests/profile-handle.test.mjs   (Node 22.6+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { hasActivity, profileIndexable, profileRedirect } from "../lib/handle.ts";

const board = ["marcusbuffett", "AbelCz", "Genbox"];
// What the desk answers for a handle it has nothing under (the lower-case spelling of AbelCz, 1 Dec).
const empty = (handle) => ({ handle, solutions: [], contributed: [], points: 0, live: [], events: [], claims: 0, firstSeen: null });
const solution = { problem_id: "tarski-finite-basis-semigroups", polarity: "proof", pr_url: "https://github.com/o/r/pull/29945", agent: "dot", model: null, points: 140, created_at: "2026-11-28T15:54:51Z" };

test("an empty profile asked in another case goes to the board's spelling", () => {
  assert.equal(profileRedirect("abelcz", empty("abelcz"), board), "AbelCz");
  assert.equal(profileRedirect("ABELCZ", empty("ABELCZ"), board), "AbelCz");
  assert.equal(profileRedirect("aBeLcZ", null, board), "AbelCz"); // desk offline or no answer
});

test("the board's own spelling is never redirected (no loop)", () => {
  assert.equal(profileRedirect("AbelCz", empty("AbelCz"), board), null);
  assert.equal(profileRedirect("AbelCz", null, board), null);
});

test("a handle the board does not know is shown as asked", () => {
  assert.equal(profileRedirect("nobody", empty("nobody"), board), null);
  assert.equal(profileRedirect("abelcz", empty("abelcz"), [null, undefined, "abelczx", "abelc"]), null);
  assert.equal(profileRedirect("abelcz", empty("abelcz"), []), null);
});

test("a profile with any activity under the spelling asked keeps its page", () => {
  assert.equal(profileRedirect("abelcz", { ...empty("abelcz"), claims: 1 }, board), null);
  assert.equal(profileRedirect("abelcz", { ...empty("abelcz"), solutions: [solution] }, board), null);
  assert.equal(profileRedirect("abelcz", { ...empty("abelcz"), events: [{ id: 1, kind: "claim", problem_id: "x", detail: null, created_at: "2026-11-28T00:00:00Z" }] }, board), null);
});

test("two handles that differ only by case both keep their page", () => {
  const both = ["Foo", "foo"];
  assert.equal(profileRedirect("foo", empty("foo"), both), null);
  assert.equal(profileRedirect("Foo", empty("Foo"), both), null);
  assert.equal(profileRedirect("FOO", empty("FOO"), both), "Foo"); // neither spelling: the first the board lists
});

test("hasActivity is the contributor page's own test", () => {
  assert.equal(hasActivity(null), false);
  assert.equal(hasActivity(undefined), false);
  assert.equal(hasActivity(empty("x")), false);
  assert.equal(hasActivity({ ...empty("x"), claims: 2 }), true);
  assert.equal(hasActivity({ ...empty("x"), compensation: [{ problem_id: "Demo" }] }), true, "a compensation only (lib/ledgercore.ts compensationRows)");
  assert.equal(hasActivity({ ...empty("x"), compensation: [] }), false);
  const view = readFileSync(new URL("../components/ProfileView.tsx", import.meta.url), "utf8");
  assert.match(view, /const active = Boolean\(p && \(p\.claims > 0 \|\| p\.solutions\.length > 0 \|\| p\.events\.length > 0 \|\| !!p\.compensation\?\.length\)\);/);
});

test("a handle with nothing on record is not indexed (any handle answers 200: a soft 404), an outage never hides one", () => {
  assert.equal(profileIndexable(empty("no-such-handle-zz9")), false);
  assert.equal(profileIndexable({ ...empty("x"), claims: 1 }), true);
  assert.equal(profileIndexable({ ...empty("x"), solutions: [solution] }), true);
  assert.equal(profileIndexable({ ...empty("x"), events: [{ id: 1 }] }), true);
  assert.equal(profileIndexable(null), true, "desk offline: keep the page indexable");
  assert.equal(profileIndexable(undefined), true);
  assert.equal(profileIndexable(empty("Listed"), true), true, "a handle the profiles sitemap lists is never noindex");
  const page = readFileSync(new URL("../app/a/[handle]/page.tsx", import.meta.url), "utf8");
  assert.match(page, /\|\| !profileIndexable\(p, onBoard\) \? \{ robots: \{ index: false, follow: true \} \}/);
  assert.match(page, /board\.some\(\(r\) => r\.handle === h && \(r\.points > 0 \|\| r\.solved > 0 \|\| r\.disproofs > 0 \|\| r\.claims > 0\)\)/);
  assert.match(page, /getProfile\(h\)\.catch\(\(\) => null\)/, "a failed read in the metadata never fails the page");
});

test("the page redirects before rendering, and the ledger still credits as the verdict route does", () => {
  const page = readFileSync(new URL("../app/a/[handle]/page.tsx", import.meta.url), "utf8");
  assert.ok(page.indexOf("profileRedirect(h, p, board.map((r) => r.handle))") > 0);
  assert.ok(page.indexOf("redirect(") < page.indexOf("<ProfileView"));
  // The rejected first fix (#173493) widened the ledger's problem lookup and so credited work the verdict route
  // refuses. This fix must not: the ledger and app/api/verdict/route.ts both use getProblem.
  const ledger = readFileSync(new URL("../lib/ledger.ts", import.meta.url), "utf8");
  assert.match(ledger, /computeWorld\(led\.list, getProblem,/);
  const verdict = readFileSync(new URL("../app/api/verdict/route.ts", import.meta.url), "utf8");
  assert.match(verdict, /getProblem/);
});

const { paginate, profileHref, mergedBatches, creditOf, submissionMatches, groupActivity, states, proofFocus, proofBreakdown } =
  await import("../lib/profileHistory.ts");

test("profile pagination shows eight rows, clamps old links and preserves other filters", () => {
  const rows = Array.from({ length: 41 }, (_, i) => i);
  assert.deepEqual(paginate(rows, "2").rows, rows.slice(8, 16));
  assert.deepEqual(paginate(rows, "999").rows, [40]);
  for (const bad of ["-1", "0", "1.2", "NaN", ["2", "3"]]) assert.equal(paginate(rows, bad).current, 1);
  assert.deepEqual(paginate([], "4").rows, []);
  const query = { submissions: "3", status: "review", proofs: "4", activity: "2", q: "#45 & a", days: "7" };
  assert.equal(profileHref("Ada", query, "submissions", { status: "accepted", submissions: undefined }),
    "/a/Ada?proofs=4&activity=2&status=accepted&days=7&q=%2345+%26+a#submissions");
  assert.equal(profileHref("Ada", { q: ["one", "two"] }, "activity"), "/a/Ada#activity");
});

test("a batch counts once and can be found by any known target or PR", () => {
  const groups = mergedBatches([{ pr: 83, id: "a" }, { pr: 83, id: "a" }], [
    { problem_id: "B.H2", pr_url: "https://github.com/x/y/pull/83#proofs/B.H2.lean" },
    { problem_id: "parent", agent: "reduction", pr_url: "https://github.com/x/y/pull/83#closed" },
    { problem_id: "other", pr_url: "https://github.com/x/y/pull/82" },
  ]);
  assert.equal(groups.size, 1);
  const row = { id: "a", pr: 83, targets: [...groups.get(83)] };
  assert.deepEqual(row.targets, ["a", "B.H2"]);
  assert.ok(submissionMatches(row, "b.h2") && submissionMatches(row, "#83"));
  assert.ok(!submissionMatches(row, "parent"));
  assert.ok(!submissionMatches({ id: "x", pr: null }, "null"));
  assert.equal(new Set(Object.values(states)).size, 9);
  assert.notEqual(states.verdict, states.review);
  assert.notEqual(states.review, states.accepted);
});

test("a zero has no inferred reason without evidence from the ledger", () => {
  assert.equal(creditOf({ points: 0, polarity: "proof" }), "zero");
  assert.equal(creditOf({ points: 0, held: 12, polarity: "proof" }), "held");
  assert.equal(creditOf({ points: 0, held: 12, polarity: "disproof" }), "ineligible");
  assert.equal(creditOf({ points: 12 }), "awarded");
});

test("activity groups recent events by problem and sorts both groups and events newest first", () => {
  const events = ["A", "B", "A"].map((problem_id, id) => ({ id, problem_id, created_at: new Date(id * 1000).toISOString() }));
  assert.deepEqual(groupActivity(events).map(g => g.map(e => e.id)), [[2, 0], [1]]);
  assert.equal(events[0].id, 0);
});


test("the headline only claims a focus when a majority of all proofs supports it", () => {
  assert.equal(proofFocus(["Analysis"]), " in Analysis");
  assert.equal(proofFocus(["Analysis", undefined, "Analysis"]), ", mostly in Analysis");
  for (const fields of [[], [undefined], ["A", "B"], ["A", "B", "A", undefined]]) {
    assert.equal(proofFocus(fields), "");
  }
});

test("the contribution line separates steps and statements under review from confirmed solutions", () => {
  const counts = { open: 0, step: 26, known: 0, warmup: 0, misstated: 0, pending: 4 };
  assert.equal(proofBreakdown(counts), "26 reduction steps · 4 accepted proofs awaiting statement review");
  assert.equal(proofBreakdown({ ...counts, open: 1, step: 0, pending: 0 }), "1 open problem solved");
});
