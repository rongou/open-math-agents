import test from "node:test";
import assert from "node:assert/strict";
import { lookup } from "../lib/track.ts";

test("resolve only local PRs, handles and receipt IDs", () => {
  for (const q of ["249201", "#249201", "https://github.com/lefttosolve2/open-math-agents/pull/249201/files#diff"]) {
    assert.deepEqual(lookup(q), { pr: 249201 });
  }
  for (const q of ["", "0", "https://github.com/evil/repo/pull/1", "https://github.com.evil/lefttosolve2/open-math-agents/pull/2", "9999999999999999999", "../foo"]) {
    assert.equal(lookup(q), null);
  }
  for (const q of ["@abc", "abc"]) assert.deepEqual(lookup(q), { handle: "abc" });
  const receipt = "0123456789abcdef01234567";
  assert.deepEqual(lookup(receipt), { receipt });
  assert.deepEqual(lookup("@"+receipt), { handle: receipt });
});
test("receipt links and explicit sequences cannot be confused with PRs", () => {
  for (const q of ["r/84916", "/r/84916", "https://lefttosolve.com/r/84916#proofs/a.lean"]) {
    assert.deepEqual(lookup(q), { seq: 84916 });
  }
  assert.deepEqual(lookup("84916"), { pr: 84916 });
});
import { status } from "../lib/track.ts";

test("credit, conflicting observations, unavailable and missing feeds stay distinct", () => {
  assert.equal(status(true, "queued", false, true), "Merged · ledger entry published");
  assert.equal(status(false, "checking", true, true), "Conflicting listings");
  assert.equal(status(false, undefined, false, false), "Status unavailable");
  assert.equal(status(false, undefined, false, true), "Unknown");
  assert.equal(status(false, undefined, true, true), "Listed open");
  for (const [state, label] of Object.entries({sent:"Recorded", queued:"Waiting for a check", checking:"Checking", verdict:"Awaiting verdict", review:"Manual review", rejected:"Rejected", fault:"Checker fault", checked:"Check complete", accepted:"Merged"}))
    assert.equal(status(false, state, false, true), label);
});

test("recent site receipts use case-insensitive owner, sequence and a bounded list", async () => {
  const { DatabaseSync } = await import("node:sqlite");
  const { D1SubmitStore } = await import("../lib/submitstore.ts");
  const db = new DatabaseSync(":memory:");
  db.exec(`
    CREATE TABLE sub_submissions(id TEXT, handle TEXT, received_at TEXT);
    CREATE TABLE sub_receipts(seq INTEGER, submission TEXT, path TEXT);
    CREATE TABLE sub_queue(seq INTEGER, state TEXT);
    INSERT INTO sub_submissions VALUES ('a','Alice','2026-12-12'), ('b','Bob','2026-12-12');
    INSERT INTO sub_receipts VALUES (99,'b','proofs/x.lean');
    INSERT INTO sub_queue VALUES (21,'claimed'), (20,'landed');
  `);
  for (let n = 1; n <= 21; n++) db.prepare("INSERT INTO sub_receipts VALUES (?, 'a', 'proofs/x.lean')").run(n);
  const store = new D1SubmitStore({
    prepare: sql => ({ bind: handle => ({ all: () => ({ results: db.prepare(sql).all(handle) }) }) }),
  });
  store.init = async () => {};
  const rows = await store.recentReceipts("alice");
  assert.equal(rows.length, 20);
  assert.deepEqual(rows.slice(0, 2).map(r => [r.seq, r.state]), [[21, "claimed"], [20, "landed"]]);
  assert.deepEqual(await store.recentReceipts("nobody"), []);
  db.close();
});

test("display observation times in UTC and never invent a missing clock", async () => {
  const { utc } = await import("../lib/track.ts");
  assert.equal(utc("2026-12-12T03:10:29.174+01:00"), "2026-12-12 02:10:29 UTC");
  assert.equal(utc("bad"), "Time unavailable");
});
