// Unit tests of the D1 desk of the private biology preview (lib/deskd1.ts), on an in-memory SQLite database that stands
// in for D1. Handles and problem ids are EXAMPLES. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/deskd1.test.mjs   (Node 22.13+, node:sqlite)
import { test } from "node:test";
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { d1Api, D1Refused } from "../lib/deskd1.ts";

/** The part of the D1 binding the desk uses, over node:sqlite. */
function fakeD1() {
  const db = new DatabaseSync(":memory:");
  const stmt = (sql, args = []) => ({
    bind: (...v) => stmt(sql, v),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => { const r = db.prepare(sql).run(...args); return { meta: { last_row_id: Number(r.lastInsertRowid) } }; },
  });
  // D1's batch: the statements in order (one transaction), each answering { results } as .all() does
  return { prepare: (sql) => stmt(sql), batch: async (list) => { const out = []; for (const s of list) out.push(await s.all()); return out; } };
}

test("claims hand out roles, reuse the lease, and keep the 10-lease cap", async () => {
  const db = fakeD1();
  const a = await d1Api(db, "claim3", { problem: "example-1", handle: "alice", agent: "test", ip_hash: null, points: 5 });
  assert.match(a.lease, /^[0-9a-f-]{36}$/);
  assert.equal(a.role, "lead");
  assert.deepEqual(a.team, []);
  assert.equal(a.board.items.length, 0);
  const again = await d1Api(db, "claim2", { problem: "example-1", handle: "alice", agent: "test", ip_hash: null, points: 5 });
  assert.equal(again.lease, a.lease);
  assert.equal(again.held, true);   // the lease the handle already held: a handout by kind skips it (lib/deskheld.ts)
  assert.equal(a.held, undefined);
  const b = await d1Api(db, "claim2", { problem: "example-1", handle: "bob", agent: "test", ip_hash: null, points: 5 });
  assert.equal(b.role, "checker");
  assert.equal(b.team.length, 1);
  for (let i = 2; i <= 10; i++) assert.ok((await d1Api(db, "claim", { problem: `example-${i}`, handle: "alice" })).lease);
  assert.deepEqual(await d1Api(db, "claim", { problem: "example-11", handle: "alice" }), { error: "too_many_leases", limit: 10 });
  // at the cap, asking again for a problem already held hands that lease back (no new lease, no refusal)
  assert.deepEqual(await d1Api(db, "claim", { problem: "example-1", handle: "alice" }), { lease: a.lease, held: true });
  assert.equal(Number((await db.prepare("SELECT count(*) AS n FROM oma_desk_leases WHERE handle = 'alice' AND status = 'active'").first()).n), 10);
  assert.deepEqual(await d1Api(db, "claim", { problem: "x", handle: "bad handle" }), { error: "bad_handle" });
});

test("beats, notes, board and release", async () => {
  const db = fakeD1();
  const { lease } = await d1Api(db, "claim2", { problem: "example-b", handle: "carol", agent: "test" });
  const beat = await d1Api(db, "beat3", { lease, since: 0 });
  assert.equal(beat.ok, true);
  assert.equal(beat.problem, "example-b");
  assert.equal(beat.role, "lead");
  assert.deepEqual(await d1Api(db, "note", { lease, note: "short" }), { error: "note_too_short" });
  const n = await d1Api(db, "note", { lease, note: "TAKING: an example lemma about nothing in particular" });
  assert.equal(n.ok, true);
  const feed = await d1Api(db, "team_feed", { problem: "example-b" });
  assert.equal(feed.notes.length, 1);
  assert.equal(feed.last_note, n.id);

  const add = await d1Api(db, "board_op", { lease, op: "add", args: { items: [{ name: "step1", statement: "example statement" }, { name: "step2" }] } });
  assert.equal(add.added, 2);
  assert.equal((await d1Api(db, "board_op", { lease, op: "take", args: { item: 1 } })).ok, true);
  const done = await d1Api(db, "board_op", { lease, op: "done", args: { item: 1, proof: "theorem example : True := trivial -- example" } });
  assert.equal(done.ok, true);
  assert.equal(done.complete, false);
  assert.equal((await d1Api(db, "board_op", { lease, op: "dead", args: { item: 2, reason: "an example dead end" } })).ok, true);
  const board = await d1Api(db, "board", { problem: "example-b" });
  assert.equal(board.done, 1);
  assert.equal(board.dead, 1);
  assert.equal(board.complete, true);
  assert.equal((await d1Api(db, "bundle", { problem: "example-b" })).length, 1);
  const stats = await d1Api(db, "stats", {});
  assert.equal(stats.liveAgents, 1);

  // the lease's problem and handle (the one-lead rule), and the problem of a write (so the route marks it written)
  assert.deepEqual(await d1Api(db, "lease_info", { lease }), { problem: "example-b", handle: "carol", status: "active" });
  assert.deepEqual(await d1Api(db, "lease_info", { lease: "00000000-0000-0000-0000-000000000000" }), { error: "unknown_lease" });
  assert.equal((await d1Api(db, "board_op", { lease, op: "add", args: { items: [{ name: "step3" }] } })).problem, "example-b");
  // a plain-text board names its problem: it must be the lease's
  assert.deepEqual(await d1Api(db, "board_op", { lease, op: "add", args: { problem: "example-other", items: [{ name: "x" }] } }), { error: "wrong_problem", problem: "example-b" });
  assert.equal((await d1Api(db, "board_op", { lease, op: "add", args: { problem: "example-b", items: [{ name: "measure-the-tail", statement: "EXAMPLE sub-task" }] } })).added, 1);

  assert.deepEqual(await d1Api(db, "release", { lease, reason: "submitted" }), { ok: true, problem: "example-b" });
  assert.deepEqual(await d1Api(db, "release", { lease, reason: "submitted" }), { error: "not_active" });
  assert.deepEqual(await d1Api(db, "beat2", { lease, since: 0 }), { stop: true, status: "submitted" });
  const ev = await d1Api(db, "events", { problem: "example-b" });
  assert.deepEqual(ev.map((e) => e.kind).slice(0, 1), ["submit"]);
  assert.deepEqual(await d1Api(db, "beat", { lease: "00000000-0000-0000-0000-000000000000" }), { error: "unknown_lease" });
});

test("unknown functions are refused, empty reads answer empty", async () => {
  const db = fakeD1();
  await assert.rejects(d1Api(db, "register_reduction", {}), D1Refused);
  assert.deepEqual(await d1Api(db, "solved", {}), []);
  assert.deepEqual(await d1Api(db, "graveyard", {}), { recent: [], byProblem: [] });
});

// ---- biology launch (9 Dec): its own desk, batched reads, indexes -----------------------------------------------------
import { readFileSync } from "node:fs";
import { bioLeaseId, isBioLease, DESK_D1_SCHEMA } from "../lib/deskd1.ts";

/** fakeD1 that counts round trips: each first/all/run outside a batch is one, a whole batch is one. */
function countingD1() {
  const db = fakeD1();
  const n = { trips: 0, ddl: 0 };
  const wrap = (s) => ({
    bind: (...v) => wrap(s.bind(...v)),
    first: () => { n.trips++; return s.first(); },
    all: () => { n.trips++; return s.all(); },
    run: () => { n.trips++; return s.run(); },
    inner: s,
  });
  return {
    n,
    prepare: (sql) => { if (/^\s*CREATE/i.test(sql)) n.ddl++; return wrap(db.prepare(sql)); },
    batch: async (list) => { n.trips++; return db.batch(list.map((s) => s.inner)); },
    raw: db,
  };
}

test("biology leases are version-8 UUIDs, told apart from Supabase's version-4 ones", async () => {
  for (let i = 0; i < 50; i++) {
    const id = bioLeaseId();
    assert.match(id, /^[0-9a-f]{8}-[0-9a-f]{4}-8[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/);
    assert.equal(isBioLease(id), true);
    assert.equal(isBioLease(crypto.randomUUID()), false);
  }
  assert.equal(isBioLease("offline-0123"), false);
  const db = fakeD1();
  const r = await d1Api(db, "claim3", { problem: "example-bio", handle: "dana", agent: "test" }, { leaseId: bioLeaseId });
  assert.equal(isBioLease(r.lease), true);
  assert.equal((await d1Api(db, "beat3", { lease: r.lease, since: 0 })).ok, true);
  // without the option, leases stay plain random UUIDs (the preview's main desk)
  assert.equal(isBioLease((await d1Api(db, "claim", { problem: "example-main", handle: "dana" })).lease), false);
});

test("the hot calls take few round trips, and the schema is created once only where missing", async () => {
  const db = countingD1();
  const a = await d1Api(db, "claim3", { problem: "example-rt", handle: "erin", agent: "test", ip_hash: "example-ip" });
  const ddl = db.n.ddl;
  assert.ok(ddl > 0, "a new database gets its tables");
  const count = async (fn, args) => { const before = db.n.trips; const r = await d1Api(db, fn, args); return { r, trips: db.n.trips - before }; };
  const b = await d1Api(db, "claim3", { problem: "example-rt", handle: "fred", agent: "test" });
  assert.ok((await count("beat3", { lease: a.lease, since: 0 })).trips <= 4);
  assert.ok((await count("beat2", { lease: b.lease, since: 0 })).trips <= 3);
  assert.ok((await count("claim3", { problem: "example-rt2", handle: "erin", agent: "test" })).trips <= 5);
  assert.ok((await count("team_feed", { problem: "example-rt" })).trips <= 1);
  assert.ok((await count("board", { problem: "example-rt" })).trips <= 1);
  assert.ok((await count("note", { lease: a.lease, note: "TAKING: an example sub-task, nothing more" })).trips <= 2);
  assert.ok((await count("release", { lease: b.lease, reason: "other" })).trips <= 2);
  assert.equal(db.n.ddl, ddl, "no DDL after the first call");
  // a fresh isolate (a new object over the same database) checks sqlite_master once and creates nothing
  const again = { ...db, prepare: db.prepare, batch: db.batch };
  await d1Api(again, "board", { problem: "example-rt" });
  assert.equal(db.n.ddl, ddl);
});

test("lead hand-over on beat3: a silent lead is demoted while someone else leads; with no live lead the oldest is promoted", async () => {
  const db = fakeD1();
  const lead = (await d1Api(db, "claim3", { problem: "example-h", handle: "gina", agent: "t" })).lease;
  const two = (await d1Api(db, "claim3", { problem: "example-h", handle: "hugo", agent: "t" })).lease;
  assert.equal((await d1Api(db, "beat3", { lease: two, since: 0 })).role, "checker");
  // the lead goes silent for 20 minutes: hugo, the oldest live lease, becomes lead on his next beat
  await db.prepare("UPDATE oma_desk_leases SET beat_at = ? WHERE id = ?").bind(Date.now() - 20 * 60_000, lead).run();
  const p = await d1Api(db, "beat3", { lease: two, since: 0 });
  assert.equal(p.role, "lead");
  assert.equal(p.role_change, "promoted");
  // gina comes back: hugo leads now, so she is demoted
  const d = await d1Api(db, "beat3", { lease: lead, since: 0 });
  assert.equal(d.role, "helper");
  assert.equal(d.role_change, "demoted");
  assert.deepEqual(d.team.map((m) => m.handle), ["hugo"]);
});

test("the claim's limits hold after batching: 30 claims a minute per address, solved problems refused", async () => {
  const db = fakeD1();
  for (let i = 0; i < 30; i++) assert.ok((await d1Api(db, "claim", { problem: `example-ip-${i}`, handle: `h${i}`, ip_hash: "example-ip" })).lease);
  assert.deepEqual(await d1Api(db, "claim", { problem: "example-ip-x", handle: "hx", ip_hash: "example-ip" }), { error: "rate_limited", limit_per_minute: 30 });
  assert.ok((await d1Api(db, "claim", { problem: "example-ip-x", handle: "hx", ip_hash: "example-other-ip" })).lease);
  await d1Api(db, "verdict", { problem: "example-solved", handle: "h1", pr: "https://example.invalid/pr/1", verdict: "accepted" });
  assert.deepEqual(await d1Api(db, "claim", { problem: "example-solved", handle: "h2" }), { error: "already_solved" });
});

test("the production migration file is the desk's schema, additive and idempotent", async () => {
  const sql = readFileSync(new URL("../migrations/bio-desk/0001_bio_desk.sql", import.meta.url), "utf8");
  const body = sql.split("\n").filter((l) => !l.startsWith("--")).join("\n").trim();
  assert.equal(body, DESK_D1_SCHEMA);
  assert.doesNotMatch(body, /\b(DROP|ALTER|DELETE|UPDATE|INSERT)\b/i);
  for (const stmt of body.split(";").map((x) => x.trim()).filter(Boolean)) assert.match(stmt, /^CREATE (TABLE|INDEX) IF NOT EXISTS /);
  // run twice on one database: no error, and every hot query has its index
  const { DatabaseSync } = await import("node:sqlite");
  const db = new DatabaseSync(":memory:");
  db.exec(body); db.exec(body);
  const names = db.prepare("SELECT name FROM sqlite_master WHERE type = 'index'").all().map((r) => r.name);
  for (const ix of ["oma_desk_leases_ip", "oma_desk_leases_live", "oma_desk_leases_active", "oma_desk_events_author", "oma_desk_solutions_problem"]) assert.ok(names.includes(ix), ix);
  const plan = (q) => db.prepare(`EXPLAIN QUERY PLAN ${q}`).all().map((r) => r.detail).join(" | ");
  assert.match(plan("SELECT count(*) FROM oma_desk_leases WHERE ip_hash = 'x' AND created_at > 0"), /oma_desk_leases_ip/);
  assert.match(plan("SELECT problem_id, count(*) FROM oma_desk_leases WHERE status = 'active' AND beat_at > 0 GROUP BY problem_id"), /oma_desk_leases_active/);
  assert.match(plan("SELECT 1 FROM oma_desk_solutions WHERE problem_id = 'x' AND verdict = 'accepted'"), /oma_desk_solutions_problem/);
});

test("concurrent claims cannot pass the 10-lease cap or give one handle two leases on one problem", async () => {
  // the checks and the insert used to be two round trips: claims sent at once all read "9 live leases" (or "no lease on
  // this problem") before any of them inserted. The insert is now conditional, so D1 (one writer) enforces both.
  const db = fakeD1();
  for (let i = 1; i <= 9; i++) assert.ok((await d1Api(db, "claim", { problem: `example-r${i}`, handle: "rosa" })).lease);
  const burst = await Promise.all([10, 11, 12, 13].map((i) => d1Api(db, "claim", { problem: `example-r${i}`, handle: "rosa" })));
  assert.equal(burst.filter((r) => r.lease).length, 1);
  assert.ok(burst.filter((r) => !r.lease).every((r) => r.error === "too_many_leases"));
  const live = await db.prepare("SELECT count(*) AS n FROM oma_desk_leases WHERE handle = 'rosa' AND status = 'active'").first();
  assert.equal(live.n, 10);
  const same = await Promise.all([1, 2, 3].map(() => d1Api(db, "claim2", { problem: "example-same", handle: "sam", agent: "t" })));
  assert.equal(new Set(same.map((r) => r.lease)).size, 1, "one lease, handed back to every concurrent claim");
  const rows = await db.prepare("SELECT count(*) AS n FROM oma_desk_leases WHERE handle = 'sam' AND problem_id = 'example-same'").first();
  assert.equal(rows.n, 1);
  const ev = await db.prepare("SELECT count(*) AS n FROM oma_desk_events WHERE kind = 'claim' AND handle = 'sam'").first();
  assert.equal(ev.n, 1, "one claim event per lease");
});

test("the 12-notes-per-lease cap holds when notes arrive at once (QA, launch day)", async () => {
  const db = fakeD1();
  const { lease } = await d1Api(db, "claim", { problem: "example-burst", handle: "alice" });
  const rs = await Promise.all(Array.from({ length: 25 }, (_, i) => d1Api(db, "note", { lease, note: `STATUS: burst note number ${i} of 25` })));
  assert.equal(rs.filter((r) => r.ok).length, 12);
  assert.ok(rs.filter((r) => !r.ok).every((r) => r.error === "too_many_notes" && r.limit === 12));
  const n = await db.prepare("SELECT count(*) AS n FROM oma_desk_events WHERE kind = 'note' AND problem_id = 'example-burst'").first();
  assert.equal(Number(n.n), 12);
  // the ids answered are the stored rows'
  const ids = rs.filter((r) => r.ok).map((r) => r.id);
  assert.equal(new Set(ids).size, 12);
  assert.ok(ids.every((id) => Number.isInteger(id) && id > 0));
});

test("a live lease is handed back only to the address that took it (QA, launch day: no lease from a public handle)", async () => {
  const db = fakeD1();
  const a = await d1Api(db, "claim", { problem: "example-own", handle: "alice", ip_hash: "addr-a" });
  assert.ok(a.lease);
  // the same address asking again (a restarted client): the same lease
  assert.deepEqual(await d1Api(db, "claim", { problem: "example-own", handle: "alice", ip_hash: "addr-a" }), { lease: a.lease, held: true });
  // anyone else naming alice and the problem: refused, and the lease id is not in the answer
  const other = await d1Api(db, "claim", { problem: "example-own", handle: "alice", ip_hash: "addr-evil" });
  assert.deepEqual(other, { error: "held_elsewhere", problem: "example-own" });
  assert.ok(!JSON.stringify(other).includes(a.lease));
  // no address known on either side (a desk without one): handed back as before
  const b = await d1Api(db, "claim", { problem: "example-own-2", handle: "bob", ip_hash: null });
  assert.deepEqual(await d1Api(db, "claim", { problem: "example-own-2", handle: "bob", ip_hash: "addr-b" }), { lease: b.lease, held: true });
  // once the lease has expired (15 minutes without a beat) another address takes the problem normally
  await db.prepare("UPDATE oma_desk_leases SET beat_at = beat_at - 1200000 WHERE id = ?").bind(a.lease).run();
  const again = await d1Api(db, "claim", { problem: "example-own", handle: "alice", ip_hash: "addr-new" });
  assert.ok(again.lease && again.lease !== a.lease);
});

test("a verdict sent again never lowers the recorded points; a higher figure raises them; a withdrawal still counts", async () => {
  const db = fakeD1();
  const pr = "https://example.invalid/pr/7";
  const pts = async () => (await db.prepare("SELECT points, verdict, agent FROM oma_desk_solutions WHERE pr_url = ?").bind(pr).first());
  await d1Api(db, "verdict", { problem: "example-p", handle: "h1", pr, verdict: "accepted", agent: "a1", points: 65 });
  assert.equal((await pts()).points, 65);
  await d1Api(db, "verdict", { problem: "example-p", handle: "h1", pr, verdict: "accepted", agent: "a2", points: 43 });
  assert.deepEqual({ ...(await pts()) }, { points: 65, verdict: "accepted", agent: "a2" });
  await d1Api(db, "verdict", { problem: "example-p", handle: "h1", pr, verdict: "accepted", agent: "a2" });
  assert.equal((await pts()).points, 65);
  await d1Api(db, "verdict", { problem: "example-p", handle: "h1", pr, verdict: "accepted", agent: "a2", points: 70 });
  assert.equal((await pts()).points, 70);
  await d1Api(db, "verdict", { problem: "example-p", handle: "h1", pr, verdict: "rejected", agent: "a2", points: 0 });
  assert.deepEqual({ ...(await pts()) }, { points: 70, verdict: "rejected", agent: "a2" });
});
