// The biology repository's open pull requests per problem (lib/biology-openprs.ts: open-prs.json on its desk-index
// branch) and how the handout counts them (lib/biology-pending.ts withOpenPrs, biologyExisting). Handles, ids and pull
// requests are EXAMPLES. No network: fetch is a stub.
// Run: node --experimental-strip-types --no-warnings --test tests/biology-openprs.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";

registerHooks({
  resolve(specifier, context, next) {
    if (specifier.startsWith("@/")) return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
    return next(specifier, context);
  },
});
process.env.BIOLOGY_OPEN_INDEX_URL = "https://example.invalid/desk-index/open-prs.json";
const { parseOpenIndex, getOpenPrs, OPEN_INDEX_MAX_AGE_MS } = await import("../lib/biology-openprs.ts");
const { withOpenPrs, biologyExisting, biologyCrowd } = await import("../lib/biology-pending.ts");

const NOW = Date.parse("2026-12-09T12:00:00Z");
const FILE = { version: 1, generated_at: "2026-12-09T11:50:00Z", repo: "o/r", open: {
  "example-p": [{ pr: 12, by: "alice", at: "2026-12-09T10:00:00Z" }, { pr: 13, by: "bob", at: "2026-12-09T11:00:00Z" }],
  "example-q": [{ pr: 14, by: "carol", at: null }],
} };

test("parseOpenIndex: valid entries only, nothing from a stale or malformed file", () => {
  const m = parseOpenIndex(FILE, NOW);
  assert.deepEqual([...m.keys()], ["example-p", "example-q"]);
  assert.deepEqual(m.get("example-p").map((x) => x.pr), [12, 13]);
  const bad = parseOpenIndex({ ...FILE, open: {
    "Bad Id": [{ pr: 1, by: "x" }], "../x": [{ pr: 1, by: "x" }], "example-r": [{ pr: "2", by: "x" }, { pr: 3, by: "bad login!" }, { pr: 0, by: "x" }, { pr: 4, by: "dora", at: "<b>" }],
    "example-s": "not a list", "example-t": [] } }, NOW);
  assert.deepEqual([...bad.entries()], [["example-r", [{ pr: 4, by: "dora", at: null }]]]);
  assert.equal(parseOpenIndex({ ...FILE, generated_at: new Date(NOW - OPEN_INDEX_MAX_AGE_MS - 1000).toISOString().replace(/\.\d+Z$/, "Z") }, NOW).size, 0, "stale");
  for (const v of [null, [], "x", { ...FILE, version: 2 }, { ...FILE, generated_at: "yesterday" }, { ...FILE, open: [] }]) assert.equal(parseOpenIndex(v, NOW).size, 0);
  const many = { ...FILE, open: { "example-p": Array.from({ length: 50 }, (_, i) => ({ pr: i + 1, by: "alice" })) } };
  assert.equal(parseOpenIndex(many, NOW).get("example-p").length, 20, "bounded per problem");
});

test("withOpenPrs: a pull request opened by hand counts as pending; the desk's count is not doubled", () => {
  const desk = new Map([["example-p", { submitted: 1, last: "2026-12-09T09:00:00.000Z", handles: ["alice"] }], ["example-z", { submitted: 2, last: null, handles: ["zed"] }]]);
  const m = withOpenPrs(desk, parseOpenIndex(FILE, NOW));
  assert.deepEqual(m.get("example-p"), { submitted: 2, handles: ["alice", "bob"], last: "2026-12-09T11:00:00.000Z", open: FILE.open["example-p"] });
  assert.deepEqual(m.get("example-q"), { submitted: 1, handles: ["carol"], last: null, open: [{ pr: 14, by: "carol", at: null }] }, "a hand-opened pull request the desk never saw");
  assert.deepEqual(m.get("example-z"), desk.get("example-z"), "the desk's own entries stay");
  assert.equal(biologyCrowd(new Map(), m).get("example-q"), 1, "it crowds the problem like an agent at work");
  const e = biologyExisting("example-q", m.get("example-q"), "dave", "o/r");
  assert.match(e.hint, /open now: #14 @carol/);
  assert.match(e.hint, /Do not open a duplicate/);
  assert.deepEqual(e.openPullRequests, [{ pr: 14, by: "carol", at: null, url: "https://github.com/o/r/pull/14" }]);
  assert.equal(withOpenPrs(desk, new Map()).size, 2);
});

test("getOpenPrs: reads the file once per 2 minutes; a failure is an empty map, never an error", async () => {
  const calls = [];
  const real = globalThis.fetch;
  try {
    globalThis.fetch = async (url) => { calls.push(String(url)); return new Response("{ not json", { status: 200 }); };
    assert.equal((await getOpenPrs()).size, 0);
    assert.deepEqual(calls, ["https://example.invalid/desk-index/open-prs.json"]);
    assert.equal((await getOpenPrs()).size, 0);
    assert.equal(calls.length, 1, "cached");
  } finally { globalThis.fetch = real; }
});

test("getOpenPrs: a fresh file is read (a module instance of its own: no cache yet)", async () => {
  const real = globalThis.fetch;
  try {
    const fresh = { ...FILE, generated_at: new Date().toISOString().replace(/\.\d+Z$/, "Z") };
    globalThis.fetch = async () => new Response(JSON.stringify(fresh), { status: 200 });
    const mod = await import(`../lib/biology-openprs.ts?fresh=${Date.now()}`);
    assert.deepEqual([...(await mod.getOpenPrs()).keys()], ["example-p", "example-q"]);
    globalThis.fetch = async () => { throw new Error("network down"); };
    const mod2 = await import(`../lib/biology-openprs.ts?down=${Date.now()}`);
    assert.equal((await mod2.getOpenPrs()).size, 0);
  } finally { globalThis.fetch = real; }
});
