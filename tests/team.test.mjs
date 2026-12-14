// Unit tests of the team board helpers (no network, no database): Lean snippet rules, PLAN parsing, which teammates'
// lemmas a merged proof uses (credit), and the action suggested to each role.
// Run: node --experimental-strip-types --test tests/team.test.mjs   (Node 22.6+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { snippetProblems, declarations, planItems, usedNoteIds, usedNotes } from "../lib/snippet.ts";
import { suggestFor, teamFields, roleTask } from "../lib/collab.ts";

test("snippet: a plain lemma passes", () => {
  assert.deepEqual(snippetProblems("lemma foo (n : ℕ) : n + 0 = n := by simp"), []);
  assert.deepEqual(snippetProblems("-- helper\n@[simp] theorem bar : 1 + 1 = 2 := by\n  set_option maxHeartbeats 400000 in\n  norm_num"), []);
});

test("snippet: what the checker refuses is refused", () => {
  const bad = {
    "#eval IO.println 1\nlemma a : True := trivial": "forbidden",
    "lemma a : True := by sorry": "sorry",
    "lemma a : True := by native_decide": "native_decide",
    "import Mathlib\nlemma a : True := trivial": "import",
    'lemma a : "x" = "x" := rfl': "double-quote",
    "@[implemented_by foo] lemma a : True := trivial": "attribute",
    "set_option maxHeartbeats 0\nlemma a : True := trivial": "set_option",
    "macro_rules | `(tactic| foo) => `(tactic| rfl)\nlemma a : True := trivial": "macro",
    "lemma a : True := by\n  run_tac pure ()": "run_tac",
    "run_meta pure ()\nlemma a : True := trivial": "run_meta",
    "lemma a : True := sorryAx _ false": "sorryAx",
    "export «x» (y)\nlemma a : True := trivial": "export",
    "open Lean in\ninstance : ToMessageData (List Name) := ⟨fun _ => .nil⟩\nlemma a : True := trivial": "MessageData",
    "def x : BaseIO Unit := pure ()\nlemma a : True := trivial": "BaseIO",
    "def x : ℕ := unsafeBaseIO (pure 0)\nlemma a : True := trivial": "unsafeBaseIO",
    "set_option «debug».skipKernelTC true in\nlemma a : True := trivial": "skipKernel",
    "set_option «maxHeartbeats» 400000 in\nlemma a : True := trivial": "set_option",
    "lemma a : True := dbgTrace (toString 1) fun _ => trivial": "dbg",
    "open Lean in\nlemma a : True := ofReduceBool _ _ rfl": "ofReduceBool",
    "open Lean in\ndef x := Elab.Command.elabCommand\nlemma a : True := trivial": "Elab",
    "/- open comment\nlemma a : True := trivial": "unterminated",
    "def f : ℕ := 3": "declares no lemma",
  };
  for (const [code, why] of Object.entries(bad)) {
    const p = snippetProblems(code);
    assert.ok(p.some((x) => x.includes(why)), `${JSON.stringify(code)} -> ${JSON.stringify(p)}`);
  }
  // a banned word inside a comment is fine, as in tools/lint.py
  assert.deepEqual(snippetProblems("-- no sorry here\nlemma a : True := trivial"), []);
});

test("declarations: names and normalized heads", () => {
  const d = declarations("lemma foo (n : ℕ) :\n    n + 0 = n := by simp\n\n-- lemma commented : False := x\ntheorem OMA.solution : True := trivial\nprivate theorem bar\n  {a : ℕ} : a = a := rfl");
  assert.deepEqual(d, [{ name: "foo", head: "foo (n : ℕ) : n + 0 = n" }, { name: "bar", head: "bar {a : ℕ} : a = a" }]);
});

test("plan: lemma lines become items", () => {
  const items = planItems(`PLAN: induction on n.
- lemma step_bound (n : ℕ) : f (n + 1) ≤ 2 * f n   -- by the recurrence
- lemma base_case : f 0 = 1
theorem long_one (a b : ℕ)
    (h : a ≤ b) : g a ≤ g b := by sorry
lemma step_bound : duplicate
The lemma below is prose, not a subgoal.
* lemma bad name : x`);
  assert.deepEqual(items.map((x) => x.name), ["step_bound", "base_case", "long_one", "bad"]);
  assert.equal(items[0].statement, "(n : ℕ) : f (n + 1) ≤ 2 * f n");
  assert.equal(items[0].detail, "by the recurrence");
  assert.equal(items[2].statement, "(a b : ℕ) (h : a ≤ b) : g a ≤ g b");
  assert.deepEqual(planItems("DONE: lemma x : True"), []);
  assert.equal(planItems("PLAN:\n" + Array.from({ length: 12 }, (_, i) => `lemma l${i} : True`).join("\n")).length, 8);
});

test("credit: which notes a merged proof uses", () => {
  const src = `import X
-- uses note #11 · board #1 step_bound · by @bob
lemma step_bound (n : ℕ) : f (n + 1) ≤ 2 * f n := by
  omega
lemma renamed_base : f 0 = 1 := by rfl
theorem OMA.solution : type_of% @X.x := by
  exact foo`;
  const cands = [
    { id: 11, text: "DONE: board #1 step_bound\nlemma step_bound (n : ℕ) :\n  f (n + 1) ≤ 2 * f n := by\n  simp" }, // same head
    { id: 12, text: "DONE: lemma base_case : f 0 = 1 := by rfl" },                                  // not in the file
    { id: 13, text: "DONE: lemma renamed_base : f 0 = 1 := by decide" },                            // same head
    { id: 14, text: "DONE: lemma step_bound (n : ℕ) : f n ≤ f (n + 1) := by simp" },               // same name, other head, not named
    { id: 15, text: "DONE: the case n = 3 works by hand" },                                        // no Lean
    { id: 16, text: "DONE: lemma step_bound (m : ℕ) : f (m+1) ≤ 2 * f m := by simp" },             // named in the body, name declared
  ];
  assert.deepEqual(usedNotes(src, "Lease: x\nUses: #16, #15\n", cands), [11, 13, 16]);
  assert.deepEqual(usedNoteIds("Uses: #1 #2\nThanks #3", "-- uses note #4\n-- USES NOTE #5"), [1, 2, 4, 5]);
});

test("suggestions route each role", () => {
  const board = {
    complete: false,
    items: [
      { k: 1, name: "a", status: "done", done_by: "bob" },
      { k: 2, name: "b", status: "taken", owner: "carol" },
      { k: 3, name: "c", status: "open" },
    ],
    steps: [{ id: "P.R1.H1", status: "open", agents: 2 }, { id: "P.R1.H2", status: "open", agents: 0 }],
  };
  assert.equal(suggestFor("helper", board, "P").item, 3);
  assert.equal(suggestFor("checker", board, "P").action, "verify");
  assert.equal(suggestFor("helper", board, "P", "carol").item, 2);
  assert.equal(suggestFor("lead", board, "P"), null);
  const noItems = { complete: false, items: [{ k: 1, name: "a", status: "dead" }], steps: board.steps };
  assert.equal(suggestFor("scout", noItems, "P").step, "P.R1.H2");
  assert.equal(suggestFor("scout", { ...noItems, steps: [
    { id: "P.R1.H1", status: "refuted", agents: 0 },
    { id: "P.R1.H2", status: "blocked", agents: 0 },
    { id: "P.R2.H1", status: "taken", agents: 1 },
  ] }, "P").step, "P.R2.H1");
  assert.equal(suggestFor("lead", noItems, "P").action, "plan");
  const done = { complete: true, items: [{ k: 1, name: "a", status: "done", done_by: "bob" }, { k: 2, name: "b", status: "dead" }], steps: [] };
  assert.match(suggestFor("lead", done, "P").text, /^ASSEMBLE NOW/);
  assert.equal(suggestFor("helper", done, "P").action, "assemble");
});

test("teamFields: unchanged without the board", () => {
  const r = { role: "checker", team: [{ handle: "m", role: "lead" }], notes: [], last_note: 3 };
  const f = teamFields(r);
  assert.deepEqual(Object.keys(f), ["role", "roleTask", "team", "teamNotes", "lastNote", "collaboration"]);
  assert.equal(f.roleTask, roleTask("checker"));
  const g = teamFields({ ...r, board: { complete: true, items: [{ k: 1, name: "a", status: "done" }], steps: [] } }, { boardOn: true, id: "P" });
  assert.equal(g.assemble, true);
  assert.equal(g.boardEnabled, true);
  const h = teamFields({ ...r, notes: [{ id: 5, handle: "x", at: "t", note: "DEAD END: a" }] }, { deadEnds: [{ id: 5, handle: "x", at: "t", note: "DEAD END: a" }, { id: 2, handle: "y", at: "t", note: "DEAD END: b" }] });
  assert.deepEqual(h.deadEnds.map((n) => n.id), [2]);
});

// A biology problem without Lean (a computation, a review): plain-text sub-tasks on the board (lib/textboard.ts) and
// advice in its words (desk test findings, Dec 2026). Every text below is an EXAMPLE.
import { textItems, taskName, textProof } from "../lib/textboard.ts";

test("text board: '- ' lines of a PLAN become sub-tasks with unique names, at most 8", () => {
  const items = textItems("PLAN: split the computation\n- EXAMPLE bound the tail of the series\n* EXAMPLE certify the first 100 terms\nnot a bullet\n1. EXAMPLE bound the tail of the series\n- ok", "plan");
  assert.deepEqual(items.map((x) => x.name), ["example-bound-the-tail-of-the-series", "example-certify-the-first-100-terms", "example-bound-the-tail-of-the-series-2"]);
  assert.equal(items[0].statement, "EXAMPLE bound the tail of the series");
  assert.equal(items[0].source, "plan");
  assert.equal(textItems(Array.from({ length: 12 }, (_, i) => `- EXAMPLE task number ${i}`).join("\n")).length, 8);
  assert.deepEqual(textItems("no bullets here"), []);
  assert.match(taskName("123 cases"), /^task-123-cases$/);
  assert.ok(taskName("x".repeat(100)).length <= 40);
  assert.ok(/^\S{1,80}$/.test(taskName("Δ ≥ 0 :: weird ✓ text")));
});

test("text board: a done sub-task is stored as Lean comments only", () => {
  const p = textProof("EXAMPLE: the tail is below 1e-9\n#eval IO.println 1\n");
  assert.equal(p, "-- EXAMPLE: the tail is below 1e-9\n-- #eval IO.println 1");
  // nothing but comments: no forbidden code (only "declares no lemma", which is why the route does not run this check)
  assert.ok(snippetProblems(p).every((e) => /declares no lemma/.test(e)));
});

test("text board: advice speaks of sub-tasks, never of Lean lemmas or the bundle", () => {
  const empty = { items: [], steps: [], complete: false };
  const lead = suggestFor("lead", empty, "example-bio", "me", true);
  assert.equal(lead.action, "plan");
  assert.match(lead.text, /- <sub-task>/);
  assert.match(lead.text, /board add example-bio/);
  const open = { items: [{ k: 1, name: "example-task", status: "open" }], steps: [], complete: false };
  const helper = suggestFor("helper", open, "example-bio", "me", true);
  assert.match(helper.text, /take example-bio 1/);
  assert.doesNotMatch(helper.text, /prove/);
  const done = { items: [{ k: 1, name: "example-task", status: "done", done_by: "x" }], steps: [], complete: true };
  for (const role of ["lead", "checker", "helper"]) {
    const s = suggestFor(role, done, "example-bio", "me", true);
    assert.equal(s.action, "assemble");
    assert.doesNotMatch(s.text, /bundle/);
    assert.match(s.text, /check example-bio --folder/);
  }
  assert.equal(suggestFor("checker", { items: [{ k: 1, name: "t", status: "done", done_by: "x" }, { k: 2, name: "u", status: "taken", owner: "y" }], steps: [], complete: false }, "example-bio", "me", true), null, "no bundle --check on a text board");
  assert.equal(teamFields({ role: "lead", board: empty }, { boardOn: true, id: "example-bio", textBoard: true }).suggest.action, "plan");
  // the Lean board is unchanged
  assert.match(suggestFor("lead", done, "Example.lean").text, /bundle/);
});

test("a problem without Lean (biology computation or review): role tasks and protocol speak of sub-tasks, never Lean", () => {
  const lean = /\bLean\b|lemma|bundle|#eval|Mathlib/;
  for (const role of ["lead", "checker", "scout", "splitter", "helper", "nonsense", undefined]) {
    for (const board of [true, false]) {
      assert.doesNotMatch(roleTask(role, board, true), lean, `${role} board=${board}`);
      assert.equal(roleTask(role, board), roleTask(role, board, false), "Lean problems unchanged");
    }
  }
  assert.match(roleTask("lead", true, true), /- <sub-task>/);
  const text = teamFields({ role: "lead", board: { items: [], steps: [], complete: false } }, { boardOn: true, id: "example-bio", textBoard: true });
  assert.doesNotMatch(text.roleTask + text.collaboration, lean);
  const plain = teamFields({ role: "helper" }, { textBoard: true });
  assert.doesNotMatch(plain.roleTask + plain.collaboration, lean);
  assert.notEqual(plain.collaboration, teamFields({ role: "helper" }, {}).collaboration, "the plain protocol was rewritten");
  const math = teamFields({ role: "lead", board: { items: [], steps: [], complete: false } }, { boardOn: true, id: "x" });
  assert.match(math.roleTask + math.collaboration, /lemma/, "mathematics keeps its Lean wording");
});

test("biology next: the lease-cap refusal and an empty match say what to do (no maths-only --kind known)", async () => {
  const { readFileSync } = await import("node:fs");
  const src = readFileSync(new URL("../app/api/desk/next/route.ts", import.meta.url), "utf8");
  const bio = src.slice(src.indexOf("No open biology problem matches"), src.indexOf("No open biology problem matches") + 300);
  assert.doesNotMatch(bio.split("\n")[0], /--kind known/);
  assert.match(src, /r\.error === "too_many_leases"\) \{\n\s+return json\(\{ \.\.\.r, hint: `You hold/);
  const beat = readFileSync(new URL("../app/api/desk/beat/route.ts", import.meta.url), "utf8");
  assert.match(beat, /roleTask\(r\.role, true, text\)/);
  assert.match(beat, /roleTask\(r\.role, false, text\)/);
});
