// Open pull requests whose title is no problem id (lib/otherprs-core.ts): the kind each title gets, and the rows the
// site stores for the "Proposals and notes" section of /a/<handle> (validation, rejected and listed ones left out, newest
// first, per-author and total caps).
// Run: node --experimental-strip-types --no-warnings --test tests/otherprs.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import { normalizeOthers, otherKind, othersRows, OTHERS_PER_AUTHOR, OTHERS_TOTAL } from "../lib/otherprs-core.ts";

const valid = (by) => /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/.test(by.replace(/\[bot\]$/, ""));

test("each title gets its kind: batch, then proposal, then research, else other", () => {
  const cases = {
    "[batch] Shorter Beal quartic residue proofs": "batch",
    "[Batch] CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2 via smaller orbit intersections": "batch",
    "  [batch] oeis-a374464.R1 reduction": "batch",
    "Problem proposal: Ternary Seven-Cycle Conjecture": "proposal",
    "Physics proposal: Symmetric retrocausal quantum capacity of two qubit erasure channels": "proposal",
    "Propose the 23-of-47 Cantor Cycle-Entry Conjecture": "proposal",
    "Propose signed credit for Lean-verified mathematical building blocks": "proposal",
    "Classical Collatz research: matching parity factors recover exact prefix residues": "research",
    "Research notes on the Lonely Runner": "research",
    "Note: a cleaner reduction": "research",
    "[infra] Add 50 PRs to the ilakkmanoharan profile": "other",
    "Proposition 3 cleanup": "other",
    "Researcher list": "other",
  };
  for (const [title, kind] of Object.entries(cases)) assert.equal(otherKind(title), kind, title);
});

test("rows are validated, deduplicated, and listed or rejected pull requests are left out", () => {
  const rows = [
    { pr: 5, title: "Problem proposal:  A\n\tconjecture ", by: "ada", since: "2026-12-10T01:00:00Z" },
    { pr: 5, title: "Problem proposal: A conjecture", by: "ada", since: "2026-12-10T01:00:00Z" },
    { pr: 6, title: "[batch] x", by: "ada", since: "2026-12-10T02:00:00Z", st: "rejected" },
    { pr: 7, title: "Collatz research: y", by: "ada", since: "2026-12-10T03:00:00Z", st: "review" },
    { pr: 8, title: "Foo", by: "ada", since: "2026-12-10T04:00:00Z" },           // listed: a problem id
    { pr: 9, title: "x", by: "bad handle", since: "2026-12-10T05:00:00Z" },
    { pr: 10, title: "", by: "ada", since: "2026-12-10T05:00:00Z" },
    { pr: 11, title: "x", by: "ada", since: "not a date" },
    { pr: -1, title: "x", by: "ada", since: "2026-12-10T05:00:00Z" },
    { pr: 1.5, title: "x", by: "ada", since: "2026-12-10T05:00:00Z" },
    null, "text", 3,
    { pr: 12, title: "x".repeat(500), by: "dependabot[bot]", since: "2026-12-10T00:00:00Z" },
  ];
  const out = normalizeOthers(rows, new Set([8]), valid);
  assert.deepEqual(out.map((p) => p.pr), [7, 5, 12]);
  assert.deepEqual(out[0], { pr: 7, by: "ada", title: "Collatz research: y", since: "2026-12-10T03:00:00Z", kind: "research" });
  assert.equal(out[1].title, "Problem proposal: A conjecture");
  assert.equal(out[1].kind, "proposal");
  assert.equal(out[2].title.length, 200);
});

test("newest first, at most OTHERS_PER_AUTHOR per author (any case) and OTHERS_TOTAL in all", () => {
  const t = (i) => new Date(Date.UTC(2026, 0, 1) + i * 60_000).toISOString().replace(".000", "");
  const rows = Array.from({ length: 150 }, (_, i) => ({ pr: i + 1, title: `[batch] b${i}`, by: i % 2 ? "Ada" : "ada", since: t(i) }));
  rows.push({ pr: 1000, title: "Problem proposal: z", by: "bob", since: t(0) });
  const out = normalizeOthers(rows, new Set(), valid);
  const ada = out.filter((p) => p.by.toLowerCase() === "ada");
  assert.equal(ada.length, OTHERS_PER_AUTHOR);
  assert.deepEqual(ada.map((p) => p.pr), Array.from({ length: 100 }, (_, i) => 150 - i));
  assert.ok(out.some((p) => p.pr === 1000));
  const many = Array.from({ length: OTHERS_TOTAL + 500 }, (_, i) => ({ pr: i + 1, title: "x", by: `u${i}`, since: t(i) }));
  const capped = normalizeOthers(many, new Set(), valid);
  assert.equal(capped.length, OTHERS_TOTAL);
  assert.equal(capped[0].pr, OTHERS_TOTAL + 500);
  assert.ok(JSON.stringify(capped).length < 4 * 1024 * 1024);
});

test("a post's own others list wins; without one, the prs rows the problem-id filter leaves out fill it", () => {
  const prs = [
    { pr: 1, id: "Erdos3.erdos_3", by: "ada", since: "2026-12-10T01:00:00Z" },
    { pr: 2, id: "[batch] Collatz parity deficit via maximal odd blocks", by: "ada", since: "2026-12-10T02:00:00Z" },
    { pr: 3, id: "Problem proposal: Hilbert curve Cycle-Entry Conjecture", by: "ada", since: "2026-12-10T03:00:00Z", st: "rejected" },
    null,
  ];
  assert.equal(othersRows(undefined, undefined), null);
  const own = [{ pr: 9, title: "Propose x", by: "ada", since: "2026-12-10T00:00:00Z" }];
  assert.equal(othersRows(own, prs), own);
  const out = normalizeOthers(othersRows(undefined, prs), new Set([1]), valid);
  assert.deepEqual(out, [{ pr: 2, by: "ada", title: "[batch] Collatz parity deficit via maximal odd blocks", since: "2026-12-10T02:00:00Z", kind: "batch" }]);
});
