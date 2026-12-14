// Unit tests of the biology grand challenges (lib/biology-challenges-core.ts): the format rules, shared with
// tools/biology_challenges_check.py in tests/biology_challenges_fixtures.json, and how the pages build their list. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/biology-challenges.test.mjs   (Node 22.6+)
// Every challenge object here is a clearly marked EXAMPLE, not a challenge.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import {
  checkChallenge, buildChallenges, challengeCounts, CHALLENGE_KEYS, SCOPE_KEYS, CANDIDATE_KEYS, CANDIDATE_OPTIONAL, CANDIDATE_STATUS,
  CHALLENGE_LIMITS, MAX_PROBLEMS, MAX_CANDIDATES, MAX_REFERENCES, CHALLENGE_MAX_BYTES, ID_RE, URL_RE, BAD_RE,
  CHALLENGE_OPTIONAL, DISEASE_KEYS, TASK_KEYS, MAX_TASKS, MAX_ORDER,
} from "../lib/biology-challenges-core.ts";
import * as core from "../lib/biology-core.ts";

const fx = JSON.parse(readFileSync(new URL("./biology_challenges_fixtures.json", import.meta.url), "utf8"));
const base = fx.cases.find((c) => c.name === "valid challenge").obj;
const py = readFileSync(new URL("../tools/biology_challenges_check.py", import.meta.url), "utf8");

test("challenge rules: the same errors as tools/biology_challenges_check.py on every shared case", () => {
  for (const c of fx.cases) assert.deepEqual(checkChallenge(c.obj, c.filename, c.problems ? new Set(c.problems) : null), c.errors, c.name);
});

test("challenge rules: Python and TypeScript share the keys, the limits and the sizes", () => {
  const list = (name) => py.match(new RegExp(`^${name} = \\[([^\\]]*)\\]`, "m"))[1].match(/"([^"]+)"/g).map((s) => s.slice(1, -1));
  assert.deepEqual(list("KEYS"), [...CHALLENGE_KEYS]);
  assert.deepEqual(list("SCOPE_KEYS"), [...SCOPE_KEYS]);
  assert.deepEqual(list("CANDIDATE_KEYS"), [...CANDIDATE_KEYS]);
  assert.deepEqual(list("CANDIDATE_OPTIONAL"), [...CANDIDATE_OPTIONAL]);
  assert.deepEqual(list("CANDIDATE_STATUS"), [...CANDIDATE_STATUS]);
  assert.deepEqual(list("OPTIONAL_KEYS"), [...CHALLENGE_OPTIONAL]);
  assert.deepEqual(list("DISEASE_KEYS"), [...DISEASE_KEYS]);
  assert.deepEqual(list("TASK_KEYS"), [...TASK_KEYS]);
  const lim = Object.fromEntries([...py.match(/^LIMITS = \{([\s\S]*?)\}$/m)[1].matchAll(/"(\w+)": \((\d+), (\d+)\)/g)].map((m) => [m[1], [+m[2], +m[3]]]));
  assert.deepEqual(lim, Object.fromEntries(Object.entries(CHALLENGE_LIMITS).map(([k, v]) => [k, [...v]])));
  const num = (name) => Number(py.match(new RegExp(`^${name} = (\\d+)$`, "m"))[1]);
  assert.equal(num("MAX_PROBLEMS"), MAX_PROBLEMS);
  assert.equal(num("MAX_CANDIDATES"), MAX_CANDIDATES);
  assert.equal(num("MAX_REFERENCES"), MAX_REFERENCES);
  assert.equal(num("MAX_BYTES"), CHALLENGE_MAX_BYTES);
  assert.equal(num("MAX_TASKS"), MAX_TASKS);
  assert.equal(num("MAX_ORDER"), MAX_ORDER);
});

test("challenge rules: the patterns are the ones of lib/biology-core.ts", () => {
  assert.equal(ID_RE.source, core.ID_RE.source);
  assert.equal(URL_RE.source, core.URL_RE.source);
  assert.equal(BAD_RE.source, core.BAD_RE.source);
  assert.equal(BAD_RE.flags, core.BAD_RE.flags);
});

test("buildChallenges: invalid files are left out, unknown problem ids dropped, sorted by number of problems, then title", () => {
  const known = new Set(["example-problem-one", "example-problem-two"]);
  const files = {
    "/content/biology/challenges/example-challenge.json": base,
    "/content/biology/challenges/example-bigger.json": { ...base, id: "example-bigger", title: "EXAMPLE ONLY: bigger", problems: ["example-problem-one", "example-problem-two"] },
    "/content/biology/challenges/example-stale.json": { ...base, id: "example-stale", title: "EXAMPLE ONLY: stale id", problems: ["example-problem-one", "renamed-since"] },
    "/content/biology/challenges/example-empty.json": { ...base, id: "example-empty", title: "EXAMPLE ONLY: emptied", problems: ["renamed-since"], candidates: [] },
    "/content/biology/challenges/misnamed.json": base,
    "/content/biology/challenges/example-broken.json": { id: "example-broken" },
  };
  const list = buildChallenges(files, known);
  assert.deepEqual(list.map((c) => c.id), ["example-bigger", "example-stale", "example-challenge"]);
  assert.deepEqual(list.find((c) => c.id === "example-stale").problems, ["example-problem-one"]);
});

test("buildChallenges: challenges with an order come first, lowest first; agent tasks lose stale problem ids", () => {
  const known = new Set(["example-problem-one", "example-problem-two"]);
  const view = { disease: "Example", headline: "EXAMPLE ONLY: a direct sentence.", plain: "EXAMPLE ONLY: plain sentences long enough to pass the length rule of the plain field." };
  const files = {
    "/content/biology/challenges/example-bigger.json": { ...base, id: "example-bigger", title: "EXAMPLE ONLY: bigger", problems: ["example-problem-one", "example-problem-two"] },
    "/content/biology/challenges/example-second.json": { ...base, ...view, order: 2, id: "example-second", title: "EXAMPLE ONLY: second" },
    "/content/biology/challenges/example-first.json": { ...base, ...view, order: 1, id: "example-first", title: "EXAMPLE ONLY: first", problems: ["example-problem-one", "renamed-since"],
      agent_tasks: [{ text: "EXAMPLE ONLY: a task.", problems: ["example-problem-one", "renamed-since"] }, { text: "EXAMPLE ONLY: stale task.", problems: ["renamed-since"] }] },
  };
  const list = buildChallenges(files, known);
  assert.deepEqual(list.map((c) => c.id), ["example-first", "example-second", "example-bigger"]);
  assert.deepEqual(list[0].agent_tasks, [{ text: "EXAMPLE ONLY: a task.", problems: ["example-problem-one"] }]);
  assert.equal("agent_tasks" in list[1], false);
});

test("challengeCounts: problems by contract and candidates", () => {
  const verify = { "example-problem-one": "lean", "example-problem-two": "certified", "example-problem-three": "certified" };
  const n = challengeCounts({ problems: Object.keys(verify), candidates: base.candidates }, (id) => verify[id]);
  assert.deepEqual(n, { problems: 3, lean: 1, certified: 2, candidates: 1 });
});

test("the real challenges are valid, and every problem id is in the biology catalogue", () => {
  const dir = new URL("../content/biology/challenges/", import.meta.url);
  const pdir = new URL("../content/biology/problems/", import.meta.url);
  const ids = new Set(readdirSync(pdir).filter((f) => f.endsWith(".json")).map((f) => f.slice(0, -5)));
  const files = readdirSync(dir).filter((f) => f.endsWith(".json"));
  assert.ok(files.length >= 1);
  const parsed = {};
  for (const f of files) {
    const obj = JSON.parse(readFileSync(new URL(f, dir), "utf8"));
    assert.deepEqual(checkChallenge(obj, f, ids), [], f);
    parsed[`/content/biology/challenges/${f}`] = obj;
  }
  assert.equal(buildChallenges(parsed, ids).length, files.length, "no real challenge is left out by the site");
});

test("every real challenge has its plain-language disease view: disease, headline, plain, order, sourced figures, tasks", () => {
  const dir = new URL("../content/biology/challenges/", import.meta.url);
  const pdir = new URL("../content/biology/problems/", import.meta.url);
  const all = readdirSync(dir).filter((f) => f.endsWith(".json")).map((f) => JSON.parse(readFileSync(new URL(f, dir), "utf8")));
  for (const c of all) {
    for (const k of DISEASE_KEYS) assert.ok(k in c, `${c.id}: ${k}`);
    // a figure in the plain text (a digit) must come with the source it was checked against
    if (/\d/.test(c.plain)) assert.ok(Array.isArray(c.plain_sources) && c.plain_sources.length >= 1, `${c.id}: plain has a figure but no plain_sources`);
    assert.ok(Array.isArray(c.agent_tasks) && c.agent_tasks.length >= 2, `${c.id}: 2 to 4 agent_tasks`);
  }
  const orders = all.map((c) => c.order);
  assert.equal(new Set(orders).size, orders.length, "each challenge has its own order");
  assert.equal(all.find((c) => c.order === Math.min(...orders)).id, "cancer-evolution", "cancer is shown first");
  // a problem's plain_statement, where there is one, is a single sentence without formulas
  for (const f of readdirSync(pdir).filter((f) => f.endsWith(".json"))) {
    const p = JSON.parse(readFileSync(new URL(f, pdir), "utf8"));
    if (!("plain_statement" in p)) continue;
    assert.deepEqual(core.checkProposal(p, f), [], f);
    assert.ok(!/[$\\]/.test(p.plain_statement), `${f}: plain_statement has no TeX`);
  }
});

test("scripts/sync_biology.mjs keeps the site's plain-language fields until the biology repository has them", async () => {
  const { plan, keepSiteFields, SITE_FIELDS } = await import("../scripts/sync_biology.mjs");
  const { mkdtempSync, mkdirSync, writeFileSync, rmSync } = await import("node:fs");
  const { tmpdir } = await import("node:os");
  const { join } = await import("node:path");
  // a biology checkout whose files are the site's copy without those fields: nothing to change, every field kept
  const from = mkdtempSync(join(tmpdir(), "bio-sync-"));
  try {
    for (const [sub, keys] of Object.entries(SITE_FIELDS)) {
      const dir = new URL(`../content/biology/${sub}/`, import.meta.url);
      mkdirSync(join(from, sub));
      for (const f of readdirSync(dir).filter((f) => f.endsWith(".json"))) {
        const obj = JSON.parse(readFileSync(new URL(f, dir), "utf8"));
        for (const k of keys) delete obj[k];
        writeFileSync(join(from, sub, f), JSON.stringify(obj, null, 2) + "\n");
      }
    }
    const { changes, notes } = plan(from);
    assert.deepEqual(changes.map((c) => c.file), []);
    assert.ok(notes.some((n) => n.startsWith("challenges/cancer-evolution.json: kept the site's disease, headline, plain")));
  } finally {
    rmSync(from, { recursive: true, force: true });
  }
  // once the biology repository has a field, its value wins
  const src = JSON.stringify({ id: "example-x", disease: "From biology" }, null, 2) + "\n";
  const dest = JSON.stringify({ id: "example-x", disease: "From site", order: 3 }, null, 2) + "\n";
  const r = keepSiteFields(src, dest, SITE_FIELDS.challenges);
  assert.deepEqual(JSON.parse(r.text), { id: "example-x", disease: "From biology", order: 3 });
  assert.deepEqual(r.kept, ["order"]);
  assert.equal(keepSiteFields(src, null, SITE_FIELDS.challenges).text, src);
});
