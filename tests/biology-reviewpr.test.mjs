// Which pull request a peer review may name (lib/biology-reviewpr.ts) and the open index's validity flag
// (lib/biology-openprs.ts openIndexValid, getOpenIndex). Handles, ids and pull requests are EXAMPLES. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/biology-reviewpr.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { readFileSync } from "node:fs";

registerHooks({
  resolve(specifier, context, next) {
    if (specifier.startsWith("@/")) return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
    return next(specifier, context);
  },
});
process.env.BIOLOGY_OPEN_INDEX_URL = "https://example.invalid/desk-index/open-prs.json";
const { parseOpenIndex, openIndexValid, getOpenIndex } = await import("../lib/biology-openprs.ts");
const { reviewPrCheck, REVIEW_PR_MAX_UNINDEXED } = await import("../lib/biology-reviewpr.ts");

const NOW = Date.parse("2026-12-09T12:00:00Z");
const FILE = { version: 1, generated_at: "2026-12-09T11:50:00Z", repo: "o/r", open: {
  "example-p": [{ pr: 12, by: "alice", at: "2026-12-09T10:00:00Z" }, { pr: 13, by: "bob", at: null }],
  "example-q": [{ pr: 14, by: "carol", at: null }],
} };
const open = parseOpenIndex(FILE, NOW);
const base = { problem: "example-p", handle: "dave", open, indexOk: true, merged: [{ pr: 7, by: ["erin"] }] };

test("openIndexValid: a fresh, well-formed file only", () => {
  assert.equal(openIndexValid(FILE, NOW), true);
  assert.equal(openIndexValid({ ...FILE, open: {} }, NOW), true, "no open pull request is still a valid index");
  for (const v of [null, [], { ...FILE, version: 2 }, { ...FILE, generated_at: "2026-12-08T00:00:00Z" }, { ...FILE, open: [] }]) {
    assert.equal(openIndexValid(v, NOW), false);
  }
});

test("reviewPrCheck: an open pull request on the lease's problem, by someone else", () => {
  assert.deepEqual(reviewPrCheck({ ...base, pr: 12 }), { ok: true, listed: true });
  assert.deepEqual(reviewPrCheck({ ...base, pr: 7 }), { ok: true, listed: true }, "merged (results.json)");
});

test("reviewPrCheck: any other number is refused while the index is readable", () => {
  assert.equal(reviewPrCheck({ ...base, pr: 999 }).error, "unknown_pr");
  assert.equal(reviewPrCheck({ ...base, pr: 9_999_999 }).error, "unknown_pr");
  assert.equal(reviewPrCheck({ ...base, pr: 14 }).error, "other_problem");
  assert.equal(reviewPrCheck({ ...base, pr: 0 }).error, "unknown_pr");
  assert.equal(reviewPrCheck({ ...base, pr: 1.5 }).error, "unknown_pr");
  assert.equal(reviewPrCheck({ ...base, problem: "example-r", pr: 12 }).error, "other_problem");
  assert.equal(reviewPrCheck({ ...base, open: new Map(), pr: 12 }).error, "unknown_pr", "valid but empty index: nothing is open");
});

test("reviewPrCheck: not one's own pull request (case-insensitive login)", () => {
  assert.equal(reviewPrCheck({ ...base, handle: "Alice", pr: 12 }).error, "own_pr");
  assert.equal(reviewPrCheck({ ...base, handle: "ERIN", pr: 7 }).error, "own_pr");
  assert.equal(reviewPrCheck({ ...base, handle: "alice", pr: 13 }).ok, true);
});

test("reviewPrCheck: without a usable index, a plausible number only", () => {
  const off = { ...base, open: new Map(), indexOk: false };
  assert.deepEqual(reviewPrCheck({ ...off, pr: 999 }), { ok: true, listed: false });
  assert.equal(reviewPrCheck({ ...off, pr: REVIEW_PR_MAX_UNINDEXED + 1 }).error, "unknown_pr");
  assert.equal(reviewPrCheck({ ...off, handle: "erin", pr: 7 }).error, "own_pr", "merged ones are still known");
});

test("getOpenIndex: ok only for a readable, valid file", async () => {
  const real = globalThis.fetch;
  try {
    globalThis.fetch = async () => new Response("{ not json", { status: 200 });
    const a = await getOpenIndex();
    assert.equal(a.ok, false);
    assert.equal(a.map.size, 0);
    const fresh = { ...FILE, generated_at: new Date().toISOString().replace(/\.\d+Z$/, "Z") };
    globalThis.fetch = async () => new Response(JSON.stringify(fresh), { status: 200 });
    const mod = await import(`../lib/biology-openprs.ts?fresh=${Date.now()}`);
    const b = await mod.getOpenIndex();
    assert.equal(b.ok, true);
    assert.deepEqual([...b.map.keys()], ["example-p", "example-q"]);
    assert.equal((await mod.getOpenPrs()).size, 2, "getOpenPrs unchanged");
  } finally { globalThis.fetch = real; }
});

test("the review route checks the pull request before storing the review", () => {
  const src = readFileSync(new URL("../app/api/desk/review/route.ts", import.meta.url), "utf8");
  const at = (s) => { const i = src.indexOf(s); assert.ok(i >= 0, s); return i; };
  assert.ok(at("reviewPrCheck(") < at("r = await addReview("), "checked first");
  assert.ok(at("leaseInfo(lease)") < at("reviewPrCheck("), "against the lease's own problem and handle");
});
