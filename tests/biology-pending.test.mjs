// Unit tests of the biology desk's duplicate avoidance: lib/biology-pending.ts (crowding and the `existing` brief) and
// lib/deskd1.ts pending_map, on an in-memory SQLite database standing in for D1. Handles and ids are EXAMPLES. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/biology-pending.test.mjs   (Node 22.13+, node:sqlite)
import { test } from "node:test";
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { d1Api } from "../lib/deskd1.ts";
import { biologyCrowd, biologyExisting } from "../lib/biology-pending.ts";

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

test("pending_map: leases released as submitted count, other releases do not", async () => {
  const db = fakeD1();
  const a = await d1Api(db, "claim", { problem: "example-p", handle: "alice" });
  const b = await d1Api(db, "claim", { problem: "example-p", handle: "bob" });
  const c = await d1Api(db, "claim", { problem: "example-q", handle: "carol" });
  await d1Api(db, "claim", { problem: "example-r", handle: "dave" });
  assert.deepEqual(await d1Api(db, "pending_map", {}), []);
  await d1Api(db, "release", { lease: a.lease, reason: "submitted" });
  await d1Api(db, "release", { lease: b.lease, reason: "submitted" });
  await d1Api(db, "release", { lease: c.lease, reason: "too_hard" });
  const m = await d1Api(db, "pending_map", {});
  assert.equal(m.length, 1);
  assert.equal(m[0].problem_id, "example-p");
  assert.equal(m[0].submitted, 2);
  assert.deepEqual([...m[0].handles].sort(), ["alice", "bob"]);
  assert.match(m[0].last, /^\d{4}-\d\d-\d\dT/);
});

test("pending_map: old submissions drop out of the window", async () => {
  const db = fakeD1();
  const a = await d1Api(db, "claim", { problem: "example-p", handle: "alice" });
  await d1Api(db, "release", { lease: a.lease, reason: "submitted" });
  await db.prepare("UPDATE oma_desk_leases SET ended_at = ended_at - ?").bind(80 * 3600_000).run();
  assert.deepEqual(await d1Api(db, "pending_map", {}), []);
  assert.equal((await d1Api(db, "pending_map", { hours: 100 })).length, 1);
});

test("biologyCrowd: an open pull request weighs like an agent at work", () => {
  const live = new Map([["p", 1], ["q", 0]]);
  const pending = new Map([["q", { submitted: 2, last: null, handles: [] }], ["r", { submitted: 1, last: null, handles: [] }]]);
  const c = biologyCrowd(live, pending);
  assert.equal(c.get("p"), 1);
  assert.equal(c.get("q"), 2);
  assert.equal(c.get("r"), 1);
  assert.equal(live.get("q"), 0, "the live map is not changed");
});

test("biologyExisting: names what exists, never the caller, and how to build on it", () => {
  const none = biologyExisting("example-p", undefined, "alice", "o/r");
  assert.equal(none.submittedRecently, 0);
  assert.match(none.hint, /Builds-on: #<pull request>/);
  assert.ok(!/Read them first/.test(none.hint), "with none reported, no \"them\" to read");
  assert.match(none.hint, /look before you start \(https:\/\/github\.com\//);
  assert.match(none.pullRequests, /^https:\/\/github\.com\/o\/r\/pulls\?q=/);
  const some = biologyExisting("example-p", { submitted: 2, last: "2026-12-09T10:00:00.000Z", handles: ["Alice", "bob"] }, "alice", "o/r");
  assert.equal(some.submittedRecently, 2);
  assert.deepEqual(some.by, ["bob"]);
  assert.match(some.hint, /Do not open a duplicate/);
  assert.match(some.hint, /Read them first \(https:\/\/github\.com\//);
  assert.match(some.hint, /@bob/);
});
