// The compact solved list (lib/solvedrows.ts; supabase oma_solved_compact_raw), read since 11 Dec 2026 instead of the
// 14.7 MB list of objects that, with the ledger and the steps, made pages exceed the Worker's memory. Checked against
// 192 real rows of both forms on 11 Dec (contributors, every link form, disproofs, null agents: no difference) and on
// the 58,628 rows of /api/solved (round trip).
// Run: node --experimental-strip-types --no-warnings --test tests/solved-compact.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import { firstSolution, solutionsById, expandSolvedSnapshot, compactSolved, compactSolvedList, expandSolvedList, expandSolvedRow } from "../lib/solvedrows.ts";

const row = (over = {}) => ({
  problem_id: "Erdos470.erdos_470.parts.ii.R3.H2", handle: "someone", agent: "codex", model: "gpt-6.2-sol", polarity: "proof",
  pr_url: "https://github.com/lefttosolve2/open-math-agents/pull/249385", points: 12, contributors: null,
  created_at: "2026-12-11T12:29:48.997663+00:00", ...over,
});

test("a row as the database sends it gives the old object, keys in the same order", () => {
  const s = expandSolvedRow(["mo-352741", "deetilya", "codex", null, 1, "g:249380", 45, "2026-12-11T12:29:37.165106+00:00"]);
  assert.equal(JSON.stringify(s), JSON.stringify({
    problem_id: "mo-352741", handle: "deetilya", agent: "codex", model: null, polarity: "disproof",
    pr_url: "https://github.com/lefttosolve2/open-math-agents/pull/249380", points: 45, contributors: null,
    created_at: "2026-12-11T12:29:37.165106+00:00",
  }));
});

test("every link form, polarity and contributors survive the round trip", () => {
  const rows = [
    row(),
    row({ pr_url: "https://github.com/lefttosolve2/open-math-agents/pull/118327#closed", agent: "reduction", model: null, contributors: ["a", "b"] }),
    row({ pr_url: "https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1000", polarity: "disproof" }),
    row({ pr_url: "https://lefttosolve.com/r/10777" }),
    row({ pr_url: "https://example.org/x", polarity: "odd", agent: null }),
    row({ pr_url: "" }),
  ];
  const back = expandSolvedList(JSON.parse(JSON.stringify(compactSolvedList(rows))));
  assert.equal(JSON.stringify(back), JSON.stringify(rows));
  assert.deepEqual(compactSolved(rows[1]).slice(4, 6), [0, "g:118327#closed"]);
  assert.equal(compactSolved(rows[0]).length, 8);
  assert.equal(compactSolved(rows[1]).length, 9);
});

test("expansion is in place, idempotent, and shares repeated strings", () => {
  const list = JSON.parse(JSON.stringify(compactSolvedList([row(), row({ problem_id: "x" })])));
  const out = expandSolvedList(list);
  assert.equal(out, list);
  assert.ok(!Array.isArray(out[0]));
  assert.equal(expandSolvedList(out), out);
  assert.equal(JSON.stringify(expandSolvedList(out)), JSON.stringify([row(), row({ problem_id: "x" })]));
  assert.deepEqual(expandSolvedList(null), []);
  assert.deepEqual(expandSolvedList({}), []);
});

test("cached lookups preserve first and last results for duplicates and expire with the snapshot", () => {
  const a = row(), b = row({ handle: "second" }), c = row({ handle: "third" });
  const list = [a, b, c], id = a.problem_id;
  assert.equal(firstSolution(list, id), a);
  const index = solutionsById(list);
  assert.equal(solutionsById(list), index);
  assert.equal(index.first(id), a);
  assert.equal(firstSolution(list, id), a);
  assert.equal(index.get(id), c);
  assert.equal(index.get("missing"), undefined);
  assert.equal(solutionsById([b]).first(id), b);
});

test("snapshot expansion is idempotent and mutable lists can still receive new rows", () => {
  const list = compactSolvedList([row()]);
  assert.deepEqual(expandSolvedSnapshot(list), [row()]);
  assert.equal(expandSolvedSnapshot(list), list);
  list.push(compactSolved(row()));
  assert.deepEqual(expandSolvedList(list), [row(), row()]);
});
