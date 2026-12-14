// Unit tests of the biology section's data model (lib/biology-core.ts): the proposal format rules (shared cases with
// tools/biology_check.py in tests/biology_fixtures.json), catalogue building, status and filters. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/biology.test.mjs   (Node 22.6+)
// Every problem object here is a clearly marked EXAMPLE, not a biology problem.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync, readdirSync, existsSync } from "node:fs";
import {
  checkProposal, normTitle, buildCatalogue, statusOf, settlingResult, filterProblems, biologyBrief, biologySkeletons, deliverables, CATALOGUE_KINDS, VERIFY, VERIFY_KINDS, BIOLOGY_FIELDS, ALLOWED_OUTCOMES,
  LIMITS, MAX_BYTES, KEYS_REQUIRED, KEYS_OPTIONAL,
} from "../lib/biology-core.ts";
import { texPlain } from "../lib/texplain.ts";

const fx = JSON.parse(readFileSync(new URL("./biology_fixtures.json", import.meta.url), "utf8"));
const base = fx.cases.find((c) => c.name === "valid review proposal").obj;

test("proposal rules: the same errors as tools/biology_check.py on every shared case", () => {
  for (const c of fx.cases) assert.deepEqual(checkProposal(c.obj, c.filename, c.author), c.errors, c.name);
});

test("proposal rules: Python and TypeScript share one field vocabulary and one list of contracts", () => {
  const py = readFileSync(new URL("../tools/biology_check.py", import.meta.url), "utf8");
  const pyFields = py.match(/^FIELDS = \[([\s\S]*?)\]/m)[1].match(/"([^"]+)"/g).map((s) => s.slice(1, -1));
  assert.deepEqual(pyFields, [...BIOLOGY_FIELDS]);
  const pyVerify = py.match(/^VERIFY = \[([^\]]*)\]/m)[1].match(/"([^"]+)"/g).map((s) => s.slice(1, -1));
  assert.deepEqual(pyVerify, VERIFY_KINDS);
  const rec = readFileSync(new URL("../tools/biology_record.py", import.meta.url), "utf8");
  const allowed = JSON.parse(rec.match(/^ALLOWED = (\{.*\})$/m)[1].replace(/'/g, '"'));
  assert.deepEqual(allowed, ALLOWED_OUTCOMES, "tools/biology_record.py ALLOWED = ALLOWED_OUTCOMES");
});

test("proposal rules: Python and TypeScript share the length limits, the size limit and the keys", () => {
  const py = readFileSync(new URL("../tools/biology_check.py", import.meta.url), "utf8");
  const lim = Object.fromEntries([...py.match(/^LIMITS = \{(.*)\}$/m)[1].matchAll(/"(\w+)": \((\d+), (\d+)\)/g)].map((m) => [m[1], [+m[2], +m[3]]]));
  assert.deepEqual(lim, Object.fromEntries(Object.entries(LIMITS).map(([k, v]) => [k, [...v]])));
  assert.equal(Number(py.match(/^MAX_BYTES = (\d+)$/m)[1]), MAX_BYTES);
  const list = (name) => py.match(new RegExp(`^${name} = \\[([^\\]]*)\\]`, "m"))[1].match(/"([^"]+)"/g).map((s) => s.slice(1, -1));
  assert.deepEqual(list("KEYS_REQUIRED"), [...KEYS_REQUIRED]);
  assert.deepEqual(list("KEYS_OPTIONAL"), [...KEYS_OPTIONAL]);
});

test("proposal rules: duplicates by id and by normalized title", () => {
  const known = { ids: new Set([base.id]), titles: new Set([normTitle(base.title)]) };
  assert.deepEqual(checkProposal(base, `${base.id}.json`, null, known), [
    `id ${base.id} is already used`, "a biology problem with the same title is already listed; search the biology section first",
  ]);
  assert.equal(normTitle("The $\\alpha$ problem"), "");
  assert.equal(normTitle("Ergodicity of the Fermi–Pasta–Ulam chain"), normTitle("ergodicity  fermi pasta ulam chain"));
});

test("every contract says what is submitted, how it is checked and what acceptance means", () => {
  for (const k of VERIFY_KINDS) {
    for (const f of ["label", "deliverable", "check", "accepted", "outcome", "ceiling"]) assert.ok(VERIFY[k][f].length > 3, `${k}.${f}`);
    assert.ok(ALLOWED_OUTCOMES[k].includes(VERIFY[k].outcome));
  }
  assert.ok(!VERIFY_KINDS.includes("none"));
});

const example = (over = {}) => ({ ...base, ...over });
const res = (over = {}) => ({ problem: base.id, verify: "review", outcome: "reviewed", by: ["x"], pr: 1, date: "2026-01-01", summary: "s", ...over });

test("status: only a signed-off Lean proof settles; a review finding flags; mismatched results are ignored", () => {
  assert.equal(statusOf(example(), [res()], []), "open");
  const lean = example({ verify: "lean" });
  assert.equal(statusOf(lean, [res({ verify: "lean", outcome: "proved" })], []), "open");
  assert.equal(statusOf(lean, [res({ verify: "lean", outcome: "proved", signed_off: true })], []), "settled");
  assert.equal(statusOf(lean, [res({ verify: "lean", outcome: "disproved", signed_off: true })], []), "settled");
  // a "proved" outcome recorded on a review contract never settles anything
  assert.equal(statusOf(example(), [res({ outcome: "proved", signed_off: true })], []), "open");
  assert.equal(statusOf(lean, [res({ verify: "review", outcome: "proved", signed_off: true })], []), "open");
  assert.equal(statusOf(example(), [], [{ problem: base.id, finding: "settled", issue: 1, date: "2026-01-01", note: "n", by: [] }]), "flagged");
  // the result the page marks and shares as settled: only where the status is settled (not flagged, Lean contract only)
  const proof = res({ verify: "lean", outcome: "proved", signed_off: true });
  assert.equal(settlingResult(lean, [res({ verify: "lean", outcome: "proved" }), proof], []), proof);
  assert.equal(settlingResult(lean, [proof], [{ problem: base.id, finding: "misstated", issue: 2, date: "2026-01-02", note: "n", by: [] }]), undefined);
  assert.equal(settlingResult(example(), [res({ outcome: "proved", signed_off: true })], []), undefined);
  assert.equal(settlingResult(lean, [res({ verify: "review", outcome: "proved", signed_off: true })], []), undefined);
});

test("catalogue: invalid and misnamed files are skipped; results attach to their problem", () => {
  const b = example({ id: "example-fixture-two", title: "EXAMPLE ONLY: second fixture", year: 2001, verify: "certified", quantity: "EXAMPLE ONLY: placeholder quantity", fields: ["Ecology"] });
  const files = {
    "/content/biology/problems/example-fixture-problem.json": example({ year: 1999 }),
    "/content/biology/problems/example-fixture-two.json": b,
    "/content/biology/problems/wrong-name.json": example(),
    "/content/biology/problems/bad.json": { id: "bad" },
  };
  const cat = buildCatalogue(files, [res(), res({ problem: "example-fixture-two", verify: "certified", outcome: "certified" })], []);
  assert.deepEqual(cat.map((p) => p.id), ["example-fixture-two", "example-fixture-problem"], "newest first");
  assert.equal(cat[1].results.length, 1);
  assert.equal(cat[0].results[0].outcome, "certified");
  assert.deepEqual(filterProblems(cat, { verify: "certified" }).map((p) => p.id), ["example-fixture-two"]);
  assert.deepEqual(filterProblems(cat, { field: "Ecology" }).map((p) => p.id), ["example-fixture-two"]);
  assert.deepEqual(filterProblems(cat, { q: "second FIXTURE" }).map((p) => p.id), ["example-fixture-two"]);
  assert.equal(filterProblems(cat, { verify: "bogus", field: "Astrology" }).length, 2, "unknown filter values are ignored");
  assert.equal(filterProblems(cat, { q: "nothing-matches-this" }).length, 0);
  // malformed result and review entries are dropped instead of breaking the page
  const bad = buildCatalogue(files, [res({ by: "x" }), res({ pr: "1" }), null], [{ problem: base.id, finding: "maybe", issue: 1, date: "d", note: "n", by: [] }]);
  assert.equal(bad.find((p) => p.id === base.id).results.length, 0);
  assert.equal(bad.find((p) => p.id === base.id).status, "open");
});

test("the repository's biology catalogue is valid, curated, and uses only the catalogue's contracts", () => {
  const dir = new URL("../content/biology/problems/", import.meta.url);
  const files = existsSync(dir) ? readdirSync(dir).filter((f) => f.endsWith(".json")) : [];
  for (const f of files) assert.deepEqual(checkProposal(JSON.parse(readFileSync(new URL(f, dir), "utf8")), f), [], f);
  assert.ok(files.every((f) => !f.startsWith("example")));
  for (const f of files) assert.ok(CATALOGUE_KINDS.includes(JSON.parse(readFileSync(new URL(f, dir), "utf8")).verify), `${f}: lean or certified`);
  const results = JSON.parse(readFileSync(new URL("../content/biology/results.json", import.meta.url), "utf8")).results;
  const reviews = JSON.parse(readFileSync(new URL("../content/biology/reviews.json", import.meta.url), "utf8")).reviews;
  assert.ok(Array.isArray(results) && Array.isArray(reviews));
});

test("agent brief: says what to submit for the contract, and never more than it allows", () => {
  for (const verify of VERIFY_KINDS) {
    const p = { ...example({ verify, ...(verify === "certified" || verify === "reproducible" ? { quantity: "EXAMPLE ONLY: placeholder quantity" } : {}) }), results: [], reviews: [], status: "open" };
    const t = biologyBrief(p, "https://site.example", "https://github.com/o/r");
    assert.ok(t.startsWith(`BIOLOGY PROBLEM ${base.id}:`));
    assert.ok(t.includes(`"Biology result: ${base.id}"`));
    assert.ok(t.includes(`VERIFICATION CONTRACT: ${verify}`));
    assert.ok(!/\n\n\n/.test(t), "no double blank lines");
    if (verify === "lean") assert.ok(t.includes(`Statements/${base.id}.lean`) && t.includes(`proofs/${base.id}.lean`) && !t.includes("biology/statements"));
    else assert.ok(t.includes(`evidence/${base.id}/`) && !t.includes("evidence/biology"));
    assert.ok(t.includes("on https://github.com/o/r") && t.includes("never the mathematics one"), "the pull request goes to the biology repository");
    assert.equal(t.includes("QUANTITY TO COMPUTE"), verify === "certified" || verify === "reproducible");
  }
});

test("agent brief: the same client flow as mathematics, no community vote", () => {
  const p = { ...example({ verify: "certified", quantity: "EXAMPLE ONLY: placeholder quantity" }), results: [], reviews: [], status: "open" };
  const t = biologyBrief(p, "https://site.example", "https://github.com/o/r");
  for (const cmd of ["next --problem", "beat", "check", "submit", "release"]) assert.ok(t.includes(`tools/oma.sh ${cmd} `) || t.includes(`tools/oma.sh ${cmd}`), cmd);
  assert.ok(!/vote|proposed by/i.test(t), "no mention of a community vote");
  assert.deepEqual(deliverables(p, "alice").map((f) => f.path), ["run.py", "claim.json", "README.md"].map((n) => `evidence/${base.id}/alice-1/${n}`));
});

test("desk skeletons: one per file of the contract, the Lean statement first, then its proof", () => {
  const cert = biologySkeletons({ id: base.id, title: "EXAMPLE ONLY", verify: "certified" }, "https://site.example", "alice", null);
  assert.deepEqual(cert.map((f) => f.name), ["run.py", "claim.json", "README.md"]);
  assert.ok(cert[0].content.includes('{"interval": ['));
  const st = biologySkeletons({ id: base.id, title: "EXAMPLE ONLY", verify: "lean" }, "https://site.example", "alice", null);
  assert.equal(st.length, 1);
  assert.equal(st[0].path, `Statements/${base.id}.lean`);
  const ident = base.id.replace(/-/g, "_");
  assert.ok(st[0].content.includes("sorry") && st[0].content.includes("import Mathlib") && st[0].content.includes(`theorem Bio.${ident}.statement :`),
    "the biology repository's convention (tools/guard.py): theorem Bio.<ident>.statement");
  const pr = biologySkeletons({ id: base.id, title: "EXAMPLE ONLY", verify: "lean" }, "https://site.example", "alice", `theorem Bio.${ident}.statement : True := by\n  sorry\n`);
  assert.equal(pr[0].path, `proofs/${base.id}.lean`);
  assert.ok(pr[0].content.includes(`import Statements.«${base.id}»`) && pr[0].content.includes(`theorem Bio.${ident}.proof :\n    type_of% @Bio.${ident}.statement`));
});

test("desk skeletons: a finished proof that keeps the skeleton's comments passes the format check; a sorry in the code does not", async () => {
  const { spawnSync } = await import("node:child_process");
  const ident = base.id.replace(/-/g, "_");
  const pr = biologySkeletons({ id: base.id, title: "EXAMPLE ONLY", verify: "lean" }, "https://site.example", "alice", `theorem Bio.${ident}.statement : True := by\n  sorry\n`);
  assert.ok(!/\b(sorry|native_decide)\b/.test(pr[0].content.replace(/\n  sorry\n$/, "\n")), "the skeleton's comments name no forbidden word");
  // tools/biology_evidence_check.py (the fallback for an old biology clone), on the filled skeleton and on variants
  const py = `import sys, json, tempfile, os
sys.path.insert(0, "tools")
import biology_evidence_check as e
root = tempfile.mkdtemp(); os.makedirs(os.path.join(root, "Statements")); open(os.path.join(root, "Statements", sys.argv[1] + ".lean"), "w").write("x")
out = {}
for k, t in json.loads(sys.stdin.read()).items():
    out[k] = e.check([("proofs/%s.lean" % sys.argv[1], len(t))], "alice", sys.argv[1], read=lambda p: t, problem={"verify": "lean"}, statements_root=root)
print(json.dumps(out))`;
  const filled = pr[0].content.replace(/\n  sorry\n$/, "\n  trivial\n");
  const cases = {
    filled,
    comment: filled + "-- no sorry here\n/- nor native_decide /- nested -/ here -/\n",
    sorry: pr[0].content,
    native: filled.replace("trivial", "native_decide"),
  };
  const r = spawnSync("python3", ["-I", "-c", py, base.id], { input: JSON.stringify(cases), encoding: "utf8" });
  assert.equal(r.status, 0, r.stderr);
  const out = JSON.parse(r.stdout);
  assert.deepEqual(out.filled, []);
  assert.deepEqual(out.comment, [], "words in comments are not code");
  assert.equal(out.sorry.length, 1, "the unfilled skeleton (sorry in the code) is refused");
  assert.equal(out.native.length, 1);
});

test("brief: how to report a problem names the page's real link, and /p/<id>/agent.txt reads the results at run time", () => {
  const p = buildCatalogue({ [`/x/${base.id}.json`]: base })[0];
  const t = biologyBrief(p, "https://site.example", "https://github.com/example/bio");
  assert.ok(!t.includes("Something wrong?"), "the biology page has no Something wrong? button");
  assert.match(t, /"Tell the maintainers" link \(https:\/\/site\.example\/biology\/p\//);
  assert.ok(t.includes(`tools/oma.sh release ${base.id} statement_seems_false`));
  const route = readFileSync(new URL("../app/p/[id]/agent.txt/route.ts", import.meta.url), "utf8");
  assert.match(route, /if \(BIOLOGY_ENABLED\) await refreshBiology\(\);\n\s*const bp = /);
});

test("phone layout: a statement paragraph with a formula wider than the screen scrolls instead of being cut off", async () => {
  const { BIOLOGY_SECTION_CSS } = await import("../lib/biology-style.ts");
  const m = BIOLOGY_SECTION_CSS.match(/@media \(max-width:720px\)\{\.pgrid \.statement>p,\.pgrid #why>div>p\{([^}]*)\}(.*?)\}(?=\n|@)/);
  assert.ok(m, "the rule is there, for phones only");
  const r = Object.fromEntries(m[1].split(";").map((d) => d.split(":")));
  assert.equal(r["overflow-x"], "auto");
  assert.equal(r["overflow-y"], "hidden");
  // the padding that keeps deep formulas whole is given back by each paragraph's bottom margin (.8em, 1em by default)
  assert.equal(r["padding-bottom"], "4px");
  assert.match(m[2], /\.pgrid \.statement>p\{margin-bottom:calc\(\.8em - 4px\)\}/);
  assert.match(m[2], /\.pgrid #why>div>p\{margin-bottom:calc\(1em - 4px\)\}/);
  assert.match(readFileSync(new URL("../app/globals.css", import.meta.url), "utf8"), /\.statement p \{ margin: 0 0 0\.8em; \}/);
});

test("CI runs every biology, join and lead test file (.github/workflows/test.yml)", () => {
  const wf = readFileSync(new URL("../.github/workflows/test.yml", import.meta.url), "utf8");
  const files = readdirSync(new URL(".", import.meta.url)).filter((f) => /^(biology[-.].*|join-.*|lead-.*)\.test\.mjs$/.test(f));
  assert.ok(files.length >= 10);
  for (const f of files) assert.ok(wf.includes(`tests/${f}`), `${f} is not run by .github/workflows/test.yml`);
});

// Plain titles (list rows, <title>, the h1 of a title without $...$): a run of subscript digits is one subscript, so
// transposition-diameter-s18 reads "S₁₈", never "S₁8" (seen live on 10 Dec). scripts/build_data.mjs keeps a copy.
test("texPlain: a run of subscript digits becomes one subscript", () => {
  assert.equal(texPlain("Transposition diameter of S_18: is TD(18) = 10 or 11?"), "Transposition diameter of S₁₈: is TD(18) = 10 or 11?");
  assert.equal(texPlain("is n_6 = 19?"), "is n₆ = 19?");
  assert.equal(texPlain("x_i and p_{12}"), "xᵢ and p₁₂");
  assert.equal(texPlain("x_n2"), "xₙ2"); // a letter subscript followed by a digit: unchanged
  for (const f of readdirSync(new URL("../content/biology/problems/", import.meta.url))) {
    const t = texPlain(JSON.parse(readFileSync(new URL(`../content/biology/problems/${f}`, import.meta.url), "utf8")).title);
    assert.doesNotMatch(t, /[₀-₉][0-9]/, `${f}: ${t}`);
  }
  const rule = (src) => src.split("\n").find((l) => l.includes("SUB[d]"))?.replace(/: string/g, "").trim();
  assert.ok(rule(readFileSync(new URL("../lib/texplain.ts", import.meta.url), "utf8")));
  assert.equal(rule(readFileSync(new URL("../scripts/build_data.mjs", import.meta.url), "utf8")), rule(readFileSync(new URL("../lib/texplain.ts", import.meta.url), "utf8")));
});
