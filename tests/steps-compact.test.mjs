// The compact list of every step (lib/steps.ts expandStepRow; supabase oma_steps_compact_raw), read since 11 Dec 2026
// instead of the 28 MB list of objects that made pages exceed the Worker's memory. Checked against 400 real rows of the
// old format on 11 Dec (no difference). Run: node --experimental-strip-types --no-warnings --test tests/steps-compact.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import { stepTitles, ledgerStepIndex, touchesStep, snapshotRefutations, expandStepRow, parseStep, reductionModule } from "../lib/steps.ts";

const id = "Erdos470.erdos_470.parts.ii.R3.H2.R1.H2";
const red = "Erdos470.erdos_470.parts.ii.R3.H2.R1";

test("parent, reduction, k and module come from the id", () => {
  const s = expandStepRow([id, 9, 0, "someone", "2026-12-11T11:56:11.595739+00:00", "g:182318"]);
  assert.equal(s.parent, "Erdos470.erdos_470.parts.ii.R3.H2");
  assert.equal(s.parent, parseStep(id).parent);
  assert.equal(s.reduction, red);
  assert.equal(s.k, 2);
  assert.equal(s.module, reductionModule(red));
  assert.equal(s.statement, "");
  assert.equal(s.points, 9);
  assert.equal(s.solved, false);
  assert.equal(s.reduction_by, "someone");
  assert.equal(s.created_at, "2026-12-11T11:56:11.595739+00:00");
  assert.equal(s.reduction_pr, "https://github.com/lefttosolve2/open-math-agents/pull/182318");
});

test("every shortened pull request form is restored", () => {
  const pr = (p) => expandStepRow([id, 1, 1, "x", "t", p]).reduction_pr;
  assert.equal(pr("g:106497#*"), `https://github.com/lefttosolve2/open-math-agents/pull/106497#reductions/${red}.lean`);
  assert.equal(pr("G:1000"), "https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1000");
  assert.equal(pr("s:10777#*"), `https://lefttosolve.com/r/10777#reductions/${red}.lean`);
  assert.equal(pr("https://example.org/x#*"), "https://example.org/x#*");
  assert.equal(pr(null), "");
  assert.equal(expandStepRow([id, 1, 1, "x", "t", "g:1"]).solved, true);
});

test("extra fields are kept, and an id that is not a step gives empty parts", () => {
  assert.equal(expandStepRow([id, 1, 0, "x", "t", "g:1", { refuted: true }]).refuted, true);
  const odd = expandStepRow(["not-a-step", 1, 0, null, "t", "g:1"]);
  assert.equal(odd.parent, "");
  assert.equal(odd.reduction, "");
  assert.equal(odd.module, "");
  assert.equal(odd.reduction_by, "");
});

test("parent checks match full expansion, including overrides and nested steps", () => {
  const simple = (x) => [x, 1, 0, "someone", "t", "g:1#*"];
  const rows = [simple(id), simple("X.R1.H10"), simple("Y.R2.H1.R1.H1"),
    [...simple("Hidden.R1.H1"), { id: "Override", parent: "Other" }], expandStepRow(simple("Z.R12.H4"))];
  for (const list of [[], rows, ...rows.map((r) => [r])]) {
    const full = list.map((r) => Array.isArray(r) ? expandStepRow(r) : r);
    for (const key of ["", id, parseStep(id).parent, "X", "Y", "Y.R2.H1", "Z", "Hidden", "Hidden.R1.H1", "Other", "Override", "missing"]) {
      assert.equal(touchesStep(list, key), full.some((s) => s.id === key || s.parent === key), key);
    }
  }
});

test("refutations are scoped to each published snapshot", () => {
  const a = [{ problem_id: id, polarity: "disproof" }];
  const b = [{ problem_id: id, polarity: "proof" }];
  assert.equal(snapshotRefutations(a), snapshotRefutations(a));
  assert.deepEqual([...snapshotRefutations(a)], [red]);
  assert.equal(snapshotRefutations(b).size, 0);
});

test("ledger and title indexes match expansion, without replacing the cached compact rows", () => {
  const row = [id, 9, 0, "x", "t", "g:1#*"];
  const rows = [row, ["odd", 1, 0, null, "t", null], expandStepRow(["X.R12.H4", 2, 1, "x", "t", "s:4"]),
    [...row, { id: "custom", parent: "Y", k: 3, reduction: "Y.R2", points: 18 }], [...row, { points: 7 }]];
  const full = rows.map((r) => Array.isArray(r) ? expandStepRow(r) : r);
  assert.deepEqual(ledgerStepIndex(rows), new Map(full.map((s) => [s.id, { points: s.points, reduction: s.reduction }])));
  assert.deepEqual(stepTitles(rows), new Map(full.map((s) => [s.id, { k: s.k, parent: s.parent }])));
  assert.equal(rows[0], row);
});
