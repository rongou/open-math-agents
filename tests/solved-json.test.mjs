// GET /api/solved written as a stream (lib/solvedjson.ts): the same bytes as the JSON.stringify of the whole object it
// replaced (which made the Worker exceed 128 MB, Error 1102, 12 Dec 2026), made a few hundred rows at a time and only
// as the client reads.
// Run: node --experimental-strip-types --no-warnings --test tests/solved-json.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import { jsonListChunks, streamJson } from "../lib/solvedjson.ts";

const head = {
  creditPolicy: "Solver of record = the GitHub account …",
  outcomes: "open = … \"quoted\" \\ back-slashed",
  count: 0,
  byOutcome: { open: 1, pending: 0, misstated: 0, known: 2, warmup: 0, step: 3 },
};
const row = (i) => ({
  problem_id: `Erdos470.erdos_470.R1.H${i}`, handle: i % 2 ? "someone" : "Ünïcödé", agent: i % 3 ? "codex" : null, model: null,
  polarity: i % 4 ? "proof" : "disproof", pr_url: `https://github.com/lefttosolve2/open-math-agents/pull/${i}#closed`, points: i,
  contributors: i % 5 ? null : ["a", "b"], created_at: "2026-12-12T11:08:33.008699+00:00",
});
const entry = (r) => ({ ...r, title: `Step H${r.points} of “x”`, step: true, pr_url: r.pr_url.replace(/#closed$/, ""), outcome: "step", variantOf: null, skipped: undefined });
const old = (rows) => JSON.stringify({ ...head, count: rows.length, solved: rows.map(entry) });
const chunked = (rows, every) => [...jsonListChunks({ ...head, count: rows.length }, "solved", rows, entry, every)].join("");

test("the same text as the whole object stringified, for empty, short and chunk-boundary lists", () => {
  for (const n of [0, 1, 2, 3, 4, 5, 1001]) {
    const rows = Array.from({ length: n }, (_, i) => row(i));
    for (const every of [1, 2, 500]) assert.equal(chunked(rows, every), old(rows), `n=${n} every=${every}`);
  }
});

test("an entry with no JSON form is written null, as in an array", () => {
  const rows = [1, 2];
  assert.equal([...jsonListChunks({ a: 1 }, "l", rows, (x) => (x === 1 ? undefined : x))].join(""), JSON.stringify({ a: 1, l: [undefined, 2] }));
});

test("pieces of at most `every` rows: the whole list is never one string", () => {
  const rows = Array.from({ length: 1200 }, (_, i) => row(i));
  const parts = [...jsonListChunks(head, "solved", rows, entry, 500)];
  assert.equal(parts.length, 1 + 3, "head, then 500 + 500 + 200 rows");
  const one = JSON.stringify(entry(rows[0])).length;
  for (const p of parts) assert.ok(p.length < 520 * (one + 20));
});

test("the stream makes rows only as they are read, and its bytes parse to the same object", async () => {
  const rows = Array.from({ length: 2000 }, (_, i) => row(i));
  let made = 0;
  const res = streamJson(jsonListChunks(head, "solved", rows, (r) => (made++, entry(r)), 500), { "Cache-Control": "public, s-maxage=60" });
  assert.equal(made, 0, "nothing built before the body is read");
  assert.equal(res.headers.get("content-type"), "application/json; charset=utf-8");
  assert.equal(res.headers.get("cache-control"), "public, s-maxage=60");
  const reader = res.body.getReader();
  await reader.read(); // the head
  assert.ok(made <= 1000, `at most the chunks asked for (and one ahead) are made, got ${made}`);
  const rest = [];
  for (let r = await reader.read(); !r.done; r = await reader.read()) rest.push(r.value);
  assert.equal(made, 2000);
  const again = streamJson(jsonListChunks(head, "solved", rows, entry, 500), {});
  assert.deepEqual(await again.json(), JSON.parse(JSON.stringify({ ...head, solved: rows.map(entry) })));
  assert.equal(await streamJson(jsonListChunks(head, "solved", rows, entry, 7), {}).text(), JSON.stringify({ ...head, solved: rows.map(entry) }));
});

test("a client that goes away stops the rows being made", async () => {
  const rows = Array.from({ length: 5000 }, (_, i) => row(i));
  let made = 0;
  const res = streamJson(jsonListChunks(head, "solved", rows, (r) => (made++, entry(r)), 500), {});
  const reader = res.body.getReader();
  await reader.read();
  await reader.cancel();
  const after = made;
  assert.ok(after < 5000);
  await new Promise((r) => setTimeout(r, 10));
  assert.equal(made, after);
});

test("the route opts out of vinext's cache-admission capture, which would read 16 MB of the stream before sending", async () => {
  const { readFileSync } = await import("node:fs");
  const src = readFileSync(new URL("../app/api/solved/route.ts", import.meta.url), "utf8");
  assert.match(src, /^export const dynamic = "force-dynamic";$/m);
  assert.match(src, /return streamJson\(/);
});
