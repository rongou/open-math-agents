// The desk never hands out a problem whose proof is already on main (lib/deskonmain.ts pickOffMain, used by
// app/api/desk/next for catalogue problems). Problem ids are EXAMPLES. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/deskonmain.test.mjs   (Node 22.13+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { pickOffMain, forgetOnMain, knownOnMain } from "../lib/deskonmain.ts";

// draws the candidates in order, skipping those in skip (the desk's weighted choice, made deterministic)
const drawer = (ids) => (skip) => { const id = ids.find((x) => !skip.has(x)); return id ? { id } : null; };
const index = (onMainIds, calls) => async (ids) => { calls?.push(ids); return new Set(ids.filter((x) => onMainIds.includes(x))); };

test("skips problems whose proof is on main, keeps the draw order", async () => {
  forgetOnMain();
  const calls = [];
  const p = await pickOffMain(drawer(["a", "b", "c", "d"]), index(["a", "b"], calls), 3, 3);
  assert.equal(p.id, "c");
  assert.deepEqual(calls, [["a", "b", "c"]]);   // one read for the whole batch
  assert.ok(knownOnMain("a") && knownOnMain("b") && !knownOnMain("c"));
});

test("remembers what it found: no second read for a known one", async () => {
  forgetOnMain();
  await pickOffMain(drawer(["a", "b"]), index(["a"]), 1, 3);
  const calls = [];
  const p = await pickOffMain(drawer(["a", "b"]), index(["a"], calls), 4, 3);
  assert.equal(p.id, "b");
  assert.deepEqual(calls, [["b"]]);
});

test("next batches when a whole batch is on main; null after the last round", async () => {
  forgetOnMain();
  const calls = [];
  const p = await pickOffMain(drawer(["a", "b", "c", "d", "e"]), index(["a", "b", "c", "d"], calls), 2, 3);
  assert.equal(p.id, "e");
  assert.equal(calls.length, 3);
  forgetOnMain();
  assert.equal(await pickOffMain(drawer(["a", "b", "c", "d", "e", "f", "g"]), index(["a", "b", "c", "d", "e", "f", "g"]), 2, 3), null);
});

test("fails open: no usable index, or an error, gives the first draw as before", async () => {
  forgetOnMain();
  assert.equal((await pickOffMain(drawer(["a", "b"]), async () => null)).id, "a");
  assert.equal((await pickOffMain(drawer(["a", "b"]), async () => { throw new Error("d1 down"); })).id, "a");
  assert.equal(knownOnMain("a"), false);
});

test("no candidates: null", async () => {
  forgetOnMain();
  assert.equal(await pickOffMain(drawer([]), index([])), null);
});
