// A handout by kind or challenge skips the problems the asking handle already holds (lib/deskheld.ts takeUnheld, used by
// app/api/desk/next for biology), over the D1 desk (lib/deskd1.ts) on an in-memory SQLite database. Handles and problem
// ids are EXAMPLES. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/deskheld.test.mjs   (Node 22.13+, node:sqlite)
import { test } from "node:test";
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { d1Api } from "../lib/deskd1.ts";
import { takeUnheld } from "../lib/deskheld.ts";

function fakeD1() {
  const db = new DatabaseSync(":memory:");
  const stmt = (sql, args = []) => ({
    bind: (...v) => stmt(sql, v),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => { const r = db.prepare(sql).run(...args); return { meta: { last_row_id: Number(r.lastInsertRowid) } }; },
  });
  return { prepare: (sql) => stmt(sql), batch: async (list) => { const out = []; for (const s of list) out.push(await s.all()); return out; } };
}

const CANDS = ["example-a", "example-b", "example-c"];
// the route's choice: the first candidate not skipped (the live map is stale, as it is for 45 s after a claim)
const nextPick = (skip) => CANDS.find((id) => !skip.has(id)) ?? null;

test("two quick handouts by kind to one handle give two problems and two leases", async () => {
  const db = fakeD1();
  const take = (handle) => (id) => d1Api(db, "claim3", { problem: id, handle, agent: "test", ip_hash: null, points: 0 });
  const one = await takeUnheld(nextPick(new Set()), take("alice"), nextPick);
  const two = await takeUnheld(nextPick(new Set()), take("alice"), nextPick);
  assert.equal(one.id, "example-a");
  assert.equal(two.id, "example-b");
  assert.notEqual(one.r.lease, two.r.lease);
  assert.equal(two.r.held, undefined);
  // another handle still joins the least crowded problem, whoever holds it
  const bob = await takeUnheld(nextPick(new Set()), take("bob"), nextPick);
  assert.equal(bob.id, "example-a");
  assert.notEqual(bob.r.lease, one.r.lease);
});

test("a handle that holds every candidate is told so, not handed one of its own leases again", async () => {
  const db = fakeD1();
  const take = (id) => d1Api(db, "claim3", { problem: id, handle: "carol", agent: "test", ip_hash: null, points: 0 });
  for (const id of CANDS) await take(id);
  const r = await takeUnheld(nextPick(new Set()), take, nextPick);
  assert.equal(r.allHeld, true);
  assert.equal(Number((await db.prepare("SELECT count(*) AS n FROM oma_desk_leases WHERE handle = 'carol' AND status = 'active'").first()).n), 3);
});

test("a desk that does not say held (the main desk, an offline lease) answers as before", async () => {
  let calls = 0;
  const r = await takeUnheld("example-a", async () => { calls++; return { lease: "x" }; }, nextPick);
  assert.deepEqual(r, { id: "example-a", r: { lease: "x" } });
  assert.equal(calls, 1);
});

test("a problem held from another address (held_elsewhere) is skipped like a held one", async () => {
  const { takeUnheld } = await import("../lib/deskheld.ts");
  const answers = { p1: { error: "held_elsewhere", problem: "p1" }, p2: { lease: "L2" } };
  const got = await takeUnheld("p1", async (id) => answers[id], (skip) => (skip.has("p2") ? null : "p2"));
  assert.equal(got.id, "p2");
  assert.equal(got.r.lease, "L2");
});

test("mathematics desk (oma_claim, migration 031): a handout by kind skips a problem held from another address, the next draw async", async () => {
  // oma_claim's answers: a lease (new or handed back: never marked held) or held_elsewhere; the route draws again
  // through pickOffMain, which is async
  const answers = { m1: { error: "held_elsewhere", problem: "m1" }, m2: { error: "held_elsewhere", problem: "m2" }, m3: { lease: "L3" } };
  const order = ["m1", "m2", "m3"];
  const taken = [];
  const got = await takeUnheld("m1", async (id) => { taken.push(id); return answers[id]; }, async (skip) => order.find((id) => !skip.has(id)) ?? null);
  assert.deepEqual(got, { id: "m3", r: { lease: "L3" } });
  assert.deepEqual(taken, ["m1", "m2", "m3"]);
  // a lease handed back by oma_claim (same address) is kept: one claim, no second draw
  let calls = 0;
  const own = await takeUnheld("m3", async (id) => { calls++; return answers[id]; }, async () => "m1");
  assert.deepEqual(own, { id: "m3", r: { lease: "L3" } });
  assert.equal(calls, 1);
  // every candidate held from elsewhere: the refusal comes back (the route answers it 409 with a hint), never a lease id
  const none = await takeUnheld("m1", async (id) => answers[id], async (skip) => (skip.has("m2") ? null : "m2"));
  assert.deepEqual(none, { id: "m2", r: { error: "held_elsewhere", problem: "m2" }, allHeld: true });
});
