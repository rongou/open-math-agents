// Offline: node --experimental-strip-types --test tests/research-returns.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { returnsResponse } from "../lib/research-returns.ts";

const item = { problem_id: "Example.R1.H2'", total: 14, seems_false: 1, missing_lemma: 2, too_hard: 3, broken: 4 };
const get = (read, query = "") => returnsResponse(new Request("https://example.org/api/research/returns" + query), read);

test("only aggregate fields, deterministic order, remaining reasons and scope", async () => {
  const rows = Object.freeze([{ ...item, handle: "hidden", note: "hidden", other: 999 }, { ...item, problem_id: "A" }]);
  let reads = 0;
  const r = await get(async () => { ++reads; return rows; });
  assert.equal(reads, 1);
  assert.equal(r.status, 200);
  assert.equal(r.headers.get("access-control-allow-origin"), "*");
  assert.match(r.headers.get("cache-control"), /s-maxage=300/);
  const doc = await r.json();
  assert.equal(doc.schema, "lts.returns.v1");
  assert.equal(doc.limit, 100);
  assert.match(doc.scope, /timeouts/);
  assert.deepEqual(doc.rows, [{ ...item, problem_id: "A", other: 4 }, { ...item, other: 4 }]);
});

test("CSV projection uses the same fixed columns and counts as JSON", async () => {
  const r = await get(async () => [{ ...item, extra: "=not-for-export" }], "?format=csv");
  assert.match(r.headers.get("content-disposition"), /attachment/);
  assert.match(r.headers.get("content-type"), /^text\/csv/);
  assert.equal(await r.text(), "problem_id,total,seems_false,missing_lemma,too_hard,broken,other\r\nExample.R1.H2',14,1,2,3,4,4\r\n");
});

test("invalid formats do not read the desk", async () => {
  let reads = 0;
  const r = await get(async () => { ++reads; return []; }, "?format=raw");
  assert.equal(reads, 0);
  assert.equal(r.status, 400);
  assert.equal(r.headers.get("cache-control"), "no-store");
});

test("missing, incomplete or malformed data is never cached, leaked or reported as zero", async () => {
  const bad = [null, [], [null], [item, item], [{ ...item, total: 9 }], [{ ...item, broken: "1" }],
    [{ ...item, too_hard: -1 }], [{ ...item, missing_lemma: 1.5 }], [{ ...item, total: 2**53 }],
    ...["=1", "-1", "@A", "+3", "a,b", "a\n", "a\r\n1", "../x", "A".repeat(301)].map(problem_id => [{ ...item, problem_id }])];
  for (const read of [async () => { throw Error("secret"); }, ...bad.map(x => async () => x)]) {
    const r = await get(read, "?format=csv");
    assert.equal(r.status, 503);
    assert.equal(r.headers.get("cache-control"), "no-store");
    assert.equal(r.headers.get("retry-after"), "60");
    assert.deepEqual(await r.json(), { error: "temporarily_unavailable" });
  }
});

test("upstream limit is enforced, no hidden extra rows", async () => {
  const rows = Array.from({ length: 101 }, (_, i) => ({ ...item, problem_id: "a" + i, total: i + 10 }));
  const r = await get(async () => rows.slice(0, 100), "?format=json");
  const { rows: projected } = await r.json();
  assert.equal(projected.length, 100);
  assert.equal(projected[0].total, 109);
  assert.equal(projected[99].other, 0);
  assert.equal((await get(async () => rows)).status, 503);
});
