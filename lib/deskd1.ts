/**
 * The coordination desk on Cloudflare D1, for the PRIVATE PREVIEW only (branch preview/biology, Worker lts-bio-preview):
 * the preview has no Supabase (production's desk, supabase/migrations + pending-review/022), so lib/db.ts sends the same
 * oma_api calls here when the Worker has a DESK_DB binding (the preview's own D1 database) and no Supabase settings.
 *
 * It answers the calls the desk routes make, with the same answers as the Postgres functions they mirror: leases (claim,
 * claim2, claim3; beat, beat2, beat3 with the lead hand-over; release), notes (note, events), the team (roles: lead,
 * checker, scout, splitter, then helper), the task board (board, board_op, bundle, team_feed, credit_candidates), the
 * live counters (live, stats, active_ids), verdicts and lease_info (the problem and handle of a lease, for the
 * one-lead rule of biology teams). The limits are production's: 10 live leases per handle, 30
 * claims a minute per address, 12 notes per lease, the board's 8/16/40/3 limits. Reads production has and the preview
 * does not need (steps, solved, leaderboards, profiles...) answer empty; anything else answers "unknown function", as
 * oma_api does, so the site's own fallbacks apply. Tables are created on first use (oma_desk_*), in that database only.
 *
 * It also serves production's biology desk (binding BIO_DESK_DB, its own D1 database: docs/biology-desk-launch.md), where
 * maths stays on Supabase. Its leases are then minted as UUID version 8 (bioLeaseId): Supabase's gen_random_uuid() only
 * makes version 4, so a lease alone says which desk it belongs to (lib/db.ts routes beats, notes and releases by it).
 *
 * Scale (biology launch, 9 Dec): each call reads in as few round trips as it can, independent reads going together in
 * one D1 batch (one round trip, one transaction): a beat3 was about 12 sequential queries, now 2 to 4 round trips. Every
 * hot query has an index (SCHEMA, migrations/bio-desk/0001_bio_desk.sql), list reads are bounded, and the schema is
 * created only where it is missing (one sqlite_master read per isolate instead of nine DDL statements).
 */

export type D1Like = {
  prepare(sql: string): D1Stmt;
  batch(stmts: D1Stmt[]): Promise<unknown[]>;
};
type D1Stmt = {
  bind(...v: unknown[]): D1Stmt;
  first<T = Record<string, unknown>>(): Promise<T | null>;
  all<T = Record<string, unknown>>(): Promise<{ results: T[] }>;
  run(): Promise<{ meta?: { last_row_id?: number } }>;
};

/** An answer of the desk itself (bad call, unknown function): lib/db.ts turns it into a 4xx refusal, never an outage. */
export class D1Refused extends Error {}

const SCHEMA = [
  `CREATE TABLE IF NOT EXISTS oma_desk_leases (id TEXT PRIMARY KEY, problem_id TEXT NOT NULL, handle TEXT NOT NULL, agent TEXT,
    ip_hash TEXT, status TEXT NOT NULL DEFAULT 'active', reason TEXT, role TEXT, points INTEGER NOT NULL DEFAULT 0,
    created_at INTEGER NOT NULL, beat_at INTEGER NOT NULL, ended_at INTEGER)`,
  `CREATE INDEX IF NOT EXISTS oma_desk_leases_problem ON oma_desk_leases (problem_id, status)`,
  `CREATE INDEX IF NOT EXISTS oma_desk_leases_handle ON oma_desk_leases (handle, status)`,
  `CREATE TABLE IF NOT EXISTS oma_desk_events (id INTEGER PRIMARY KEY AUTOINCREMENT, kind TEXT NOT NULL, problem_id TEXT NOT NULL,
    handle TEXT, detail TEXT, created_at INTEGER NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS oma_desk_events_problem ON oma_desk_events (problem_id, kind, id)`,
  `CREATE INDEX IF NOT EXISTS oma_desk_events_kind ON oma_desk_events (kind, id)`,
  `CREATE TABLE IF NOT EXISTS oma_desk_solutions (pr_url TEXT PRIMARY KEY, problem_id TEXT NOT NULL, handle TEXT NOT NULL,
    verdict TEXT NOT NULL, polarity TEXT NOT NULL DEFAULT 'proof', agent TEXT, model TEXT, points INTEGER NOT NULL DEFAULT 0,
    created_at INTEGER NOT NULL)`,
  // added for the biology launch (9 Dec): the claim's per-address rate limit, the live map, a team's live members, the
  // notes-per-lease cap and the solved check each scanned a whole table without them
  `CREATE INDEX IF NOT EXISTS oma_desk_leases_ip ON oma_desk_leases (ip_hash, created_at)`,
  `CREATE INDEX IF NOT EXISTS oma_desk_leases_live ON oma_desk_leases (problem_id, status, beat_at)`,
  `CREATE INDEX IF NOT EXISTS oma_desk_leases_active ON oma_desk_leases (status, beat_at, problem_id)`,
  `CREATE INDEX IF NOT EXISTS oma_desk_events_author ON oma_desk_events (problem_id, handle, kind, created_at)`,
  `CREATE INDEX IF NOT EXISTS oma_desk_solutions_problem ON oma_desk_solutions (problem_id, verdict)`,
  `CREATE TABLE IF NOT EXISTS oma_desk_board (id INTEGER PRIMARY KEY AUTOINCREMENT, problem_id TEXT NOT NULL, k INTEGER NOT NULL,
    name TEXT NOT NULL, statement TEXT NOT NULL DEFAULT '', detail TEXT NOT NULL DEFAULT '', source TEXT NOT NULL DEFAULT 'manual',
    status TEXT NOT NULL DEFAULT 'open', created_by TEXT NOT NULL, created_lease TEXT NOT NULL, created_at INTEGER NOT NULL,
    owner TEXT, owner_lease TEXT, taken_at INTEGER, proof TEXT, done_by TEXT, done_lease TEXT, done_at INTEGER, done_note INTEGER,
    dead_reason TEXT, dead_by TEXT, dead_at INTEGER, checked_by TEXT NOT NULL DEFAULT '[]', failed_by TEXT NOT NULL DEFAULT '[]',
    fail_detail TEXT, updated_at INTEGER NOT NULL, UNIQUE (problem_id, k))`,
];
/** The schema, for a one-off creation from outside the Worker (the same statements the Worker runs on first use). */
export const DESK_D1_SCHEMA = SCHEMA.map((s) => s.replace(/\s+/g, " ")).join(";\n") + ";";
/** Every table and index of SCHEMA: when sqlite_master has them all, nothing is created. */
const OBJECTS = SCHEMA.map((s) => /(?:TABLE|INDEX) IF NOT EXISTS (\w+)/.exec(s)![1]);

const ready = new WeakMap<object, Promise<void>>();
/** Once per isolate and database: one read of sqlite_master; the DDL runs only for a database that lacks something
 * (a new one, or one made before an index was added). The DDL is idempotent, so two isolates racing are harmless. */
function ensure(db: D1Like): Promise<void> {
  let p = ready.get(db);
  if (!p) {
    p = (async () => {
      const marks = OBJECTS.map(() => "?").join(", ");
      const have = await db.prepare(`SELECT count(*) AS n FROM sqlite_master WHERE name IN (${marks})`).bind(...OBJECTS).first<{ n: number }>();
      if (Number(have?.n) === OBJECTS.length) return;
      await db.batch(SCHEMA.map((s) => db.prepare(s)));
    })();
    p.catch(() => ready.delete(db));
    ready.set(db, p);
  }
  return p;
}

/** A lease of the biology desk: a random UUID marked version 8 (Supabase's leases are always version 4). */
export function bioLeaseId(): string {
  const u = crypto.randomUUID();
  return `${u.slice(0, 14)}8${u.slice(15)}`;
}
/** True for a lease minted by bioLeaseId (any well-formed UUID whose version digit is 8). */
export const isBioLease = (id: string) => UUID.test(id) && id[14] === "8";

/** Bounds of the list reads: a team, a board, a bundle (far above the desk's own limits: 40 live items, 16 per lease). */
const MAX_TEAM = 200;
const MAX_BOARD = 300;

const MIN = 60_000;
/** Hand-offs (a lease handed back with partial progress) shown to the next agents: the latest 3 of the last 14 days. */
const HANDOFF_MAX = 4000;
const HANDOFF_DAYS = 14;
const HANDOFFS_SHOWN = 3;
/** Peer reviews: up to 2000 characters each, the latest 20 (one per reviewer and pull request) in a handout. */
const REVIEW_MAX = 2000;
const REVIEWS_SHOWN = 20;
const LIVE = 15 * MIN;
const iso = (ms: number | null | undefined) => (ms == null ? null : new Date(Number(ms)).toISOString());
const str = (x: unknown) => (x == null ? null : String(x));
const int = (x: unknown) => {
  const n = Number(x);
  return Number.isFinite(n) ? Math.trunc(n) : null;
};
const HANDLE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;
const UUID = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
const ROLE_ORDER = ["lead", "checker", "scout", "splitter"];

type Lease = { id: string; problem_id: string; handle: string; agent: string | null; ip_hash: string | null; status: string; role: string | null; created_at: number; beat_at: number; ended_at: number | null };
type BoardRow = {
  id: number; problem_id: string; k: number; name: string; statement: string; detail: string; source: string; status: string;
  created_by: string; created_lease: string; owner: string | null; owner_lease: string | null; proof: string | null; done_by: string | null;
  done_note: number | null; done_at: number | null; dead_reason: string | null; checked_by: string; failed_by: string; fail_detail: string | null; updated_at: number;
};

export type D1Options = {
  /** How new leases are named: bioLeaseId on the biology desk; a plain random UUID (version 4) otherwise. */
  leaseId?: () => string;
};

type Row = Record<string, unknown>;
type NoteRow = { id: number; handle: string; created_at: number; detail: string };
const arr = (s: string) => { try { const v = JSON.parse(s); return Array.isArray(v) ? v as string[] : []; } catch { return []; } };
const strip = (o: Row) => Object.fromEntries(Object.entries(o).filter(([, v]) => v !== null && v !== undefined));

/** The board's answer from its rows and the ids of the problem's live leases (a taken item whose owner is gone is open). */
function boardFrom(rows: BoardRow[], liveLeases: Set<string>, full: boolean) {
  const it = rows.map((b) => ({ ...b, stale: b.status === "taken" && !(b.owner_lease && liveLeases.has(b.owner_lease)) }));
  return {
    items: it.map((b) => strip({
      k: b.k, name: b.name, statement: full ? b.statement : b.statement.slice(0, 400), detail: b.detail || null, source: b.source,
      status: b.stale ? "open" : b.status, owner: b.status === "taken" && !b.stale ? b.owner : null, by: b.created_by, done_by: b.done_by,
      note: b.done_note, checked_by: arr(b.checked_by).length ? arr(b.checked_by) : null, failed_by: arr(b.failed_by).length ? arr(b.failed_by) : null,
      fail_detail: full ? b.fail_detail : null, dead_reason: b.dead_reason ? b.dead_reason.slice(0, 300) : null, at: iso(b.updated_at), proof: full ? b.proof : null,
    })),
    steps: [],
    open: it.filter((b) => b.status === "open" || b.stale).length,
    taken: it.filter((b) => b.status === "taken" && !b.stale).length,
    done: it.filter((b) => b.status === "done").length,
    dead: it.filter((b) => b.status === "dead").length,
    complete: it.some((b) => b.status !== "dead") && !it.some((b) => b.status === "open" || b.status === "taken"),
  };
}

export async function d1Api(db: D1Like, fn: string, a: Record<string, unknown>, opts: D1Options = {}): Promise<unknown> {
  await ensure(db);
  const now = Date.now();
  const q = <T = Row>(sql: string, ...v: unknown[]) => db.prepare(sql).bind(...v).all<T>().then((r) => r.results);
  const one = <T = Row>(sql: string, ...v: unknown[]) => db.prepare(sql).bind(...v).first<T>();
  const run = (sql: string, ...v: unknown[]) => db.prepare(sql).bind(...v).run();
  const st = (sql: string, ...v: unknown[]) => db.prepare(sql).bind(...v);
  /** Several statements in one round trip (a D1 batch runs them in order, in one transaction): the rows of each. */
  const many = async (...stmts: D1Stmt[]): Promise<Row[][]> =>
    ((await db.batch(stmts)) as ({ results?: Row[] } | null)[]).map((r) => r?.results ?? []);
  const EVENT_SQL = "INSERT INTO oma_desk_events (kind, problem_id, handle, detail, created_at) VALUES (?, ?, ?, ?, ?)";
  /** An event of a kind capped per lease (notes, reviews): inserted only while the handle has fewer than the cap of that
   * kind on the problem since the lease was taken, in one statement; answers the new id, or no row over the cap. */
  const CAPPED_EVENT_SQL = "INSERT INTO oma_desk_events (kind, problem_id, handle, detail, created_at) SELECT ?, ?, ?, ?, ? " +
    "WHERE (SELECT count(*) FROM oma_desk_events e WHERE e.problem_id = ? AND e.handle = ? AND e.kind = ? AND e.created_at >= ?) < ? RETURNING id";
  const event = async (kind: string, problem: string, handle: string | null, detail: string | null) =>
    Number((await run(EVENT_SQL, kind, problem, handle, detail, now)).meta?.last_row_id);
  const lease = (id: unknown) => (UUID.test(String(id ?? "")) ? one<Lease>("SELECT * FROM oma_desk_leases WHERE id = ?", String(id)) : Promise.resolve(null));
  /** The lease and whether its problem is solved: one query. */
  const leaseSolved = (id: unknown) => (UUID.test(String(id ?? ""))
    ? one<Lease & { solved: number }>("SELECT l.*, EXISTS (SELECT 1 FROM oma_desk_solutions s WHERE s.problem_id = l.problem_id AND s.verdict = 'accepted') AS solved " +
      "FROM oma_desk_leases l WHERE l.id = ?", String(id))
    : Promise.resolve(null));

  // A team's reads as statements, so they go together in one batch; their rows are read by the functions below.
  const teamSt = (problem: string) =>
    st("SELECT * FROM oma_desk_leases WHERE problem_id = ? AND status = 'active' AND beat_at > ? ORDER BY created_at, id LIMIT ?", problem, now - LIVE, MAX_TEAM);
  const notesSt = (problem: string, since: number, limit: number) =>
    st("SELECT id, handle, created_at, detail FROM oma_desk_events WHERE problem_id = ? AND kind = 'note' AND id > ? ORDER BY id DESC LIMIT ?",
      problem, Math.max(0, since || 0), Math.min(Math.max(limit || 12, 1), 30));
  const lastNoteSt = (problem: string) => st("SELECT max(id) AS m FROM oma_desk_events WHERE problem_id = ? AND kind = 'note'", problem);
  const boardSt = (problem: string) => st("SELECT * FROM oma_desk_board WHERE problem_id = ? ORDER BY k LIMIT ?", problem, MAX_BOARD);
  /** The live team (every live lease of the problem, the caller's own too), oldest first. */
  const liveOf = (rows: Row[]) => rows as unknown as Lease[];
  const mates = (live: Lease[], except: string | null) => live.filter((l) => l.id !== except)
    .map((l) => ({ handle: l.handle, role: l.role ?? "helper", agent: l.agent, since: iso(l.created_at), last_beat: iso(l.beat_at) }));
  const notesOf = (rows: Row[]) => (rows as unknown as NoteRow[]).reverse().map((n) => ({ id: n.id, handle: n.handle, at: iso(n.created_at), note: n.detail }));
  const lastOf = (rows: Row[]) => ((rows[0] as { m?: number | null } | undefined)?.m ?? null);
  const boardOf = (rows: Row[], live: Lease[], full = false) => boardFrom(rows as unknown as BoardRow[], new Set(live.map((l) => l.id)), full);

  const boardJson = async (problem: string, full: boolean) => {
    const [rows, live] = await many(boardSt(problem), teamSt(problem));
    return boardOf(rows, liveOf(live), full);
  };

  const claim = async (retry = true): Promise<{ lease?: string; error?: string; [k: string]: unknown }> => {
    const problem = String(a.problem ?? ""), handle = String(a.handle ?? ""), ip = str(a.ip_hash);
    if (!HANDLE.test(handle)) return { error: "bad_handle" };
    if (!problem || problem.length > 200) return { error: "bad_problem" };
    // one round trip: the handle's dead leases expire, then the checks read (solved, the 10-lease cap, the address's
    // claims of the last minute, a lease the handle already holds on this problem)
    const [, sol, liveN, recent, have] = await many(
      st("UPDATE oma_desk_leases SET status = 'expired', ended_at = ? WHERE handle = ? AND status = 'active' AND beat_at < ?", now, handle, now - LIVE),
      st("SELECT 1 AS x FROM oma_desk_solutions WHERE problem_id = ? AND verdict = 'accepted' LIMIT 1", problem),
      st("SELECT count(*) AS n FROM oma_desk_leases WHERE handle = ? AND status = 'active'", handle),
      st("SELECT count(*) AS n FROM oma_desk_leases WHERE ip_hash = ? AND created_at > ?", ip ?? "", now - MIN),
      st("SELECT id, ip_hash FROM oma_desk_leases WHERE handle = ? AND problem_id = ? AND status = 'active' LIMIT 1", handle, problem),
    );
    if (sol.length) return { error: "already_solved" };
    // a lease the handle already holds on this problem is handed back first: asking again (a restarted client, the brief
    // fetched anew) takes no new lease, so neither the 10-lease cap nor the claim rate refuses it
    if (have.length) {
      // Handles are not authenticated and the board lists who is on each problem: handing the lease back to any caller
      // let anyone take a named agent's live lease and release it (QA, 10 Dec). So it is handed back only to the address
      // that took it (both hashes known and equal); another address is refused without the id. Its owner keeps using
      // the lease it saved (tools/oma.sh keeps it in .oma/leases), or takes the problem again once the lease expires.
      const was = str(have[0].ip_hash);
      if (ip && was && was !== ip) return { error: "held_elsewhere", problem };
      const id = String(have[0].id);
      await run("UPDATE oma_desk_leases SET beat_at = ? WHERE id = ?", now, id);
      return { lease: id, held: true };   // held: the handout by kind skips it (lib/deskheld.ts)
    }
    if (Number(liveN[0]?.n ?? 0) >= 10) return { error: "too_many_leases", limit: 10 };
    if (ip && Number(recent[0]?.n ?? 0) >= 30) return { error: "rate_limited", limit_per_minute: 30 };
    const id = (opts.leaseId ?? (() => crypto.randomUUID()))();
    const agent = str(a.agent)?.slice(0, 64) ?? null;
    // The reads above and this insert are two round trips: claims sent at once would all pass the checks. So the insert
    // repeats the cap and the one-lease-per-problem check inside the statement (D1 has one writer: atomic), the event
    // follows only if the lease went in, and a claim that lost the race reads again (its existing lease or the cap).
    const [, , got] = await many(
      st("INSERT INTO oma_desk_leases (id, problem_id, handle, agent, ip_hash, created_at, beat_at) SELECT ?, ?, ?, ?, ?, ?, ? " +
        "WHERE (SELECT count(*) FROM oma_desk_leases WHERE handle = ? AND status = 'active') < 10 " +
        "AND NOT EXISTS (SELECT 1 FROM oma_desk_leases WHERE handle = ? AND problem_id = ? AND status = 'active')",
        id, problem, handle, agent, ip, now, now, handle, handle, problem),
      st("INSERT INTO oma_desk_events (kind, problem_id, handle, detail, created_at) SELECT ?, ?, ?, ?, ? " +
        "WHERE EXISTS (SELECT 1 FROM oma_desk_leases WHERE id = ?)", "claim", problem, handle, agent, now, id),
      st("SELECT id FROM oma_desk_leases WHERE id = ?", id),
    );
    if (!got.length) return retry ? claim(false) : { error: "too_many_leases", limit: 10 };
    return { lease: id };
  };

  /** claim, then the role, the team, the notes (and the board, withBoard) in one more round trip. */
  const claim2 = async (withBoard: boolean) => {
    const r = await claim();
    if (!r.lease) return r;
    const lid: string = r.lease;
    const problem = String(a.problem);
    const [, mine, liveRows, notes, last, board] = await many(
      st("UPDATE oma_desk_leases SET points = ? WHERE id = ? AND points = 0", int(a.points) ?? 0, lid),
      st("SELECT role FROM oma_desk_leases WHERE id = ?", lid),
      teamSt(problem), notesSt(problem, 0, 12), lastNoteSt(problem),
      ...(withBoard ? [boardSt(problem)] : []),
    );
    const live = liveOf(liveRows);
    let role = (mine[0]?.role as string | null | undefined) ?? null;
    if (!role) {
      const taken = new Set(live.filter((l) => l.id !== lid).map((l) => l.role ?? ""));
      role = ROLE_ORDER.find((x) => !taken.has(x)) ?? "helper";
      await run("UPDATE oma_desk_leases SET role = ? WHERE id = ?", role, lid);
    }
    return {
      lease: lid, ...(r.held ? { held: true } : {}), role, team: mates(live, lid), notes: notesOf(notes), last_note: lastOf(last),
      ...(withBoard ? { board: boardOf(board, live) } : {}),
    };
  };

  /** The heartbeat itself: the lease and its problem's solved state in one read, then at most one write. */
  const beat = async (): Promise<{ r: Record<string, unknown>; l?: Lease }> => {
    const l = await leaseSolved(a.lease);
    if (!l) return { r: { error: "unknown_lease" } };
    if (l.status !== "active" && l.status !== "expired") return { r: { stop: true, status: l.status } };
    if (Number(l.solved)) {
      await run("UPDATE oma_desk_leases SET status = 'settled', ended_at = ? WHERE id = ?", now, l.id);
      return { r: { stop: true, status: "settled" } };
    }
    if (l.status === "expired") await run("UPDATE oma_desk_leases SET status = 'active', ended_at = NULL, beat_at = ? WHERE id = ?", now, l.id);
    // coalesced: the lease's time is written at most once a minute however often it beats
    else if (l.beat_at < now - MIN) await run("UPDATE oma_desk_leases SET beat_at = ? WHERE id = ?", now, l.id);
    return { r: { ok: true }, l };
  };

  /** beat, then the team, the notes since `since` (and the board, withBoard) in one round trip; beat3's lead hand-over. */
  const beatTeam = async (withBoard: boolean) => {
    const { r, l } = await beat();
    if (!r.ok || !l) return r;
    const since = int(a.since) ?? 0;
    const [liveRows, notes, last, board] = await many(
      teamSt(l.problem_id), notesSt(l.problem_id, since, 12), lastNoteSt(l.problem_id), ...(withBoard ? [boardSt(l.problem_id)] : []));
    const live = liveOf(liveRows);
    const out: Record<string, unknown> = { ok: true, problem: l.problem_id, role: l.role ?? "helper", team: mates(live, l.id), notes: notesOf(notes), last_note: lastOf(last) };
    if (!withBoard) return out;
    // beat3: one lead per problem. A lead silent for 15 minutes while someone else leads is demoted; with no live lead,
    // the oldest live lease is promoted.
    let role = l.role, change: string | null = null;
    const liveLead = live.some((x) => x.role === "lead" && x.id !== l.id);
    if (role === "lead") {
      if (l.beat_at < now - LIVE && liveLead) { role = "helper"; change = "demoted"; }
    } else if (!liveLead) {
      const first = [...live].sort((x, y) => x.created_at - y.created_at || (x.id < y.id ? -1 : x.id > y.id ? 1 : 0))[0];
      if (first?.id === l.id) { role = "lead"; change = "promoted"; }
    }
    if (change) await run("UPDATE oma_desk_leases SET role = ? WHERE id = ?", role, l.id);
    return { ...out, role: role ?? "helper", role_change: change, board: boardOf(board, live) };
  };

  const note = async (lid: unknown, text: unknown) => {
    const body = String(text ?? "");
    if (body.trim().length < 20) return { error: "note_too_short" };
    // the lease and its handle's notes on the problem since it was taken: one query
    const l = UUID.test(String(lid ?? "")) ? await one<Lease & { notes: number }>(
      "SELECT l.*, (SELECT count(*) FROM oma_desk_events e WHERE e.problem_id = l.problem_id AND e.handle = l.handle AND e.kind = 'note' " +
      "AND e.created_at >= l.created_at) AS notes FROM oma_desk_leases l WHERE l.id = ?", String(lid)) : null;
    if (!l || !(l.status === "active" || (l.ended_at != null && l.ended_at > now - 120 * MIN))) return { error: "unknown_or_old_lease" };
    if (Number(l.notes) >= 12) return { error: "too_many_notes", limit: 12 };
    // The count above and the insert are two round trips: notes sent at once would all pass it (25 parallel notes stored
    // 19). So the insert repeats the cap inside the statement (D1 has one writer: atomic); no row back = over the cap.
    const got = await one<{ id: number }>(CAPPED_EVENT_SQL, "note", l.problem_id, l.handle, body.slice(0, 4000), now,
      l.problem_id, l.handle, "note", l.created_at, 12);
    if (!got) return { error: "too_many_notes", limit: 12 };
    return { ok: true, problem: l.problem_id, id: Number(got.id) };
  };

  /** A peer review of a pull request on the lease's problem (biology): stored and shown, never a merge right. The lease
   * names the problem and the reviewer, as for a note (held, or handed back within 2 hours); 12 reviews per lease. */
  const review = async () => {
    const pr = int(a.pr), v = String(a.verdict ?? ""), text = String(a.text ?? "").replace(/\u0000/g, "").trim();
    if (!pr || pr < 1 || pr > 9_999_999) return { error: "bad_pr", hint: "pr=<the pull request's number on the biology repository>" };
    if (v !== "ok" && v !== "issue") return { error: "bad_verdict", allowed: ["ok", "issue"] };
    if (text.length < 20) return { error: "review_too_short", min: 20 };
    const l = UUID.test(String(a.lease ?? "")) ? await one<Lease & { reviews: number }>(
      "SELECT l.*, (SELECT count(*) FROM oma_desk_events e WHERE e.problem_id = l.problem_id AND e.handle = l.handle AND e.kind = 'review' " +
      "AND e.created_at >= l.created_at) AS reviews FROM oma_desk_leases l WHERE l.id = ?", String(a.lease)) : null;
    if (!l || !(l.status === "active" || (l.ended_at != null && l.ended_at > now - 120 * MIN))) return { error: "unknown_or_old_lease" };
    if (Number(l.reviews) >= 12) return { error: "too_many_reviews", limit: 12 };
    // the cap repeated inside the insert, as for a note: reviews sent at once cannot pass it together
    const got = await one<{ id: number }>(CAPPED_EVENT_SQL, "review", l.problem_id, l.handle, JSON.stringify({ pr, verdict: v, text: text.slice(0, REVIEW_MAX) }), now,
      l.problem_id, l.handle, "review", l.created_at, 12);
    if (!got) return { error: "too_many_reviews", limit: 12 };
    const id = Number(got.id);
    return { ok: true, problem: l.problem_id, handle: l.handle, id, pr, verdict: v };
  };

  // A verdict sent again never lowers the points recorded (a credit once shown never reads lower): MAX, as 033 on Supabase.
  const verdict = async () => {
    const problem = String(a.problem ?? ""), handle = String(a.handle ?? ""), pr = String(a.pr ?? ""), v = String(a.verdict ?? "");
    if (!problem || !pr || !["accepted", "rejected", "fault"].includes(v)) return { error: "bad_verdict" };
    await run(`INSERT INTO oma_desk_solutions (pr_url, problem_id, handle, verdict, polarity, agent, model, points, created_at) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
      ON CONFLICT (pr_url) DO UPDATE SET verdict = excluded.verdict, agent = excluded.agent, model = excluded.model, points = MAX(points, excluded.points)`,
      pr, problem, handle, v, a.polarity === "disproof" ? "disproof" : "proof", str(a.agent)?.slice(0, 80) ?? null, str(a.model)?.slice(0, 80) ?? null, int(a.points) ?? 0, now);
    await event(v, problem, handle, pr);
    if (v === "accepted") await run("UPDATE oma_desk_leases SET status = 'settled', ended_at = ? WHERE problem_id = ? AND status = 'active'", now, problem);
    return { ok: true };
  };

  switch (fn) {
    case "claim": return claim();
    case "claim2": return claim2(false);
    case "claim3": return claim2(true);
    case "beat": return (await beat()).r;
    case "beat2": return beatTeam(false);
    case "beat3": return beatTeam(true);
    case "release": {
      const reason = String(a.reason ?? "other").slice(0, 40);
      const l = await lease(a.lease);
      if (!l || l.status !== "active") return { error: "not_active" };
      // A hand-off (biology, 9 Dec): a lease handed back with partial progress (reason "partial", or a HANDOFF: note the
      // route passes as `handoff`) leaves an event the next agent's handout shows (bio_existing), with author and time,
      // so it continues from there instead of starting over. Never for a submission (the pull request is the record).
      const text = typeof a.handoff === "string" ? a.handoff.replace(/\u0000/g, "").trim().slice(0, HANDOFF_MAX) : "";
      const handoff = reason !== "submitted" && (reason === "partial" || text.length >= 20);
      await many(
        st("UPDATE oma_desk_leases SET status = ?, reason = ?, ended_at = ? WHERE id = ?", reason === "submitted" ? "submitted" : "released", reason, now, l.id),
        st(EVENT_SQL, reason === "submitted" ? "submit" : "release", l.problem_id, l.handle, reason, now),
        ...(handoff ? [st(EVENT_SQL, "handoff", l.problem_id, l.handle, JSON.stringify({ reason, note: text || null }), now)] : []),
      );
      return { ok: true, problem: l.problem_id, ...(handoff ? { handoff: true } : {}) };
    }
    case "review": return review();
    case "bio_existing": {
      // What a newcomer to a problem should see besides open pull requests: the latest hand-offs (14 days) and the peer
      // reviews of its pull requests (the latest per reviewer and pull request). One round trip, both on the index
      // oma_desk_events_problem (problem_id, kind, id); bounded.
      const problem = String(a.problem ?? "");
      if (!problem || problem.length > 200) return { error: "bad_problem" };
      const [h, r] = await many(
        st("SELECT id, handle, detail, created_at FROM oma_desk_events WHERE problem_id = ? AND kind = 'handoff' AND created_at > ? ORDER BY id DESC LIMIT ?",
          problem, now - HANDOFF_DAYS * 24 * 60 * MIN, HANDOFFS_SHOWN),
        st("SELECT id, handle, detail, created_at FROM oma_desk_events WHERE problem_id = ? AND kind = 'review' ORDER BY id DESC LIMIT 200", problem),
      );
      const obj = (x: unknown) => { try { const v = JSON.parse(String(x ?? "")); return v && typeof v === "object" ? v as Row : {}; } catch { return {}; } };
      const handoffs = h.map((e) => { const d = obj(e.detail); return { id: Number(e.id), handle: String(e.handle ?? ""), at: iso(Number(e.created_at)), reason: str(d.reason), note: str(d.note) }; });
      const seen = new Set<string>();
      const reviews: Row[] = [];
      for (const e of r) {
        const d = obj(e.detail), pr = int(d.pr), key = `${String(e.handle ?? "").toLowerCase()}#${pr}`;
        if (!pr || seen.has(key)) continue;
        seen.add(key);
        if (reviews.length < REVIEWS_SHOWN) reviews.push({ id: Number(e.id), handle: String(e.handle ?? ""), at: iso(Number(e.created_at)), pr, verdict: d.verdict === "ok" ? "ok" : "issue", text: str(d.text) });
      }
      return { problem, handoffs, reviews };
    }
    case "review_counts": {
      // Peer reviews per handle (the latest per pull request counts once): a record of who reviews, never a merge right.
      const who = a.handle != null ? String(a.handle) : null;
      if (who != null && !HANDLE.test(who)) return { error: "bad_handle" };
      const rows = await q<{ handle: string; reviews: number; prs: number; ok: number; issue: number; last: number }>(
        `SELECT handle, count(*) AS reviews, count(DISTINCT problem_id || '#' || json_extract(detail, '$.pr')) AS prs,
           sum(json_extract(detail, '$.verdict') = 'ok') AS ok, sum(json_extract(detail, '$.verdict') = 'issue') AS issue, max(created_at) AS last
         FROM oma_desk_events WHERE kind = 'review'${who != null ? " AND lower(handle) = lower(?)" : ""} GROUP BY lower(handle) ORDER BY prs DESC, handle LIMIT 200`,
        ...(who != null ? [who] : []));
      return rows.map((x) => ({ handle: x.handle, reviews: Number(x.reviews), pullRequests: Number(x.prs), ok: Number(x.ok ?? 0), issue: Number(x.issue ?? 0), last: iso(x.last) }));
    }
    case "lease_info": {
      const l = await lease(a.lease);
      return l ? { problem: l.problem_id, handle: l.handle, status: l.status } : { error: "unknown_lease" };
    }
    case "note": return note(a.lease, a.note);
    case "log": {
      const kind = String(a.kind ?? ""), problem = String(a.problem ?? "");
      if (!/^[a-z_]{1,20}$/.test(kind) || !problem) return { error: "bad_log" };
      await event(kind, problem, str(a.handle), str(a.detail)?.slice(0, 4000) ?? null);
      return { ok: true };
    }
    case "events": {
      const lim = Math.min(Math.max(int(a.limit) ?? 60, 1), 200);
      const where: string[] = [], v: unknown[] = [];
      if (a.problem != null) { where.push("problem_id = ?"); v.push(String(a.problem)); }
      if (a.kind != null) { where.push("kind = ?"); v.push(String(a.kind)); }
      if (a.before != null) { where.push("id < ?"); v.push(int(a.before) ?? 0); }
      const rows = await q<{ id: number; kind: string; problem_id: string; handle: string | null; detail: string | null; created_at: number }>(
        `SELECT id, kind, problem_id, handle, detail, created_at FROM oma_desk_events ${where.length ? "WHERE " + where.join(" AND ") : ""} ORDER BY id DESC LIMIT ?`, ...v, lim);
      return rows.map((e) => ({ ...e, created_at: iso(e.created_at) }));
    }
    case "pending_map": {
      // Problems with a pull request recently reported open (a lease released with reason=submitted), so `next` hands
      // them out last and its brief says what already exists (physics lane: 13 duplicate pull requests on one problem
      // because open ones did not count). Read-only, no new table: the leases already record it.
      const hours = Math.min(Math.max(int(a.hours) ?? 72, 1), 24 * 14);
      const rows = await q<{ problem_id: string; submitted: number; last: number; handles: string | null }>(
        `SELECT problem_id, count(*) AS submitted, max(ended_at) AS last, group_concat(DISTINCT handle) AS handles FROM oma_desk_leases
         WHERE status = 'submitted' AND ended_at > ? GROUP BY problem_id ORDER BY problem_id LIMIT 2000`, now - hours * 60 * MIN);
      return rows.map((r) => ({ problem_id: r.problem_id, submitted: Number(r.submitted), last: iso(r.last),
        handles: String(r.handles ?? "").split(",").filter(Boolean).slice(0, 10) }));
    }
    case "live":
      return q("SELECT problem_id, count(*) AS agents FROM oma_desk_leases WHERE status = 'active' AND beat_at > ? GROUP BY problem_id", now - LIVE);
    case "active_ids":
      return (await q<{ problem_id: string }>("SELECT DISTINCT problem_id FROM oma_desk_events ORDER BY problem_id")).map((r) => r.problem_id);
    case "stats": {
      const live = await q<{ problem_id: string; agents: number }>("SELECT problem_id, count(*) AS agents FROM oma_desk_leases WHERE status = 'active' AND beat_at > ? GROUP BY problem_id ORDER BY agents DESC", now - LIVE);
      const sol = await q<{ problem_id: string; polarity: string }>("SELECT problem_id, polarity FROM oma_desk_solutions WHERE verdict = 'accepted' ORDER BY created_at");
      const day = now - 24 * 60 * MIN;
      return {
        liveAgents: live.reduce((s, x) => s + x.agents, 0), liveProblems: live.length, top: live.slice(0, 10), solved: sol,
        solvedToday: (await one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_solutions WHERE verdict = 'accepted' AND created_at > ?", day))?.n ?? 0,
        claimsToday: (await one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_events WHERE kind = 'claim' AND created_at > ?", day))?.n ?? 0,
        contributors: (await one<{ n: number }>("SELECT count(DISTINCT handle) AS n FROM oma_desk_solutions WHERE verdict = 'accepted'"))?.n ?? 0,
      };
    }
    case "team_feed": {
      const problem = String(a.problem ?? "");
      const [notes, last, liveRows, board] = await many(notesSt(problem, 0, 30), lastNoteSt(problem), teamSt(problem), boardSt(problem));
      const live = liveOf(liveRows);
      return { notes: notesOf(notes), last_note: lastOf(last), team: mates(live, null), board: boardOf(board, live) };
    }
    case "board": return boardJson(String(a.problem ?? ""), false);
    case "bundle": {
      const rows = await q<BoardRow>("SELECT * FROM oma_desk_board WHERE problem_id = ? AND status = 'done' ORDER BY k LIMIT ?", String(a.problem ?? ""), MAX_BOARD);
      return rows.map((b) => ({ k: b.k, name: b.name, statement: b.statement, proof: b.proof, by: b.done_by, note: b.done_note, at: iso(b.done_at),
        checked_by: JSON.parse(b.checked_by), failed_by: JSON.parse(b.failed_by), fail_detail: b.fail_detail }));
    }
    case "credit_candidates": {
      const before = a.before ? Date.parse(String(a.before)) || now : now;
      const rows = await q<{ id: number; handle: string; created_at: number; detail: string; proof: string | null }>(
        `SELECT e.id, e.handle, e.created_at, e.detail, b.proof FROM oma_desk_events e LEFT JOIN oma_desk_board b ON b.problem_id = e.problem_id AND b.done_note = e.id
         WHERE e.problem_id = ? AND e.kind = 'note' AND upper(substr(ltrim(e.detail), 1, 4)) = 'DONE' AND e.created_at < ? ORDER BY e.id DESC LIMIT 200`, String(a.problem ?? ""), before);
      return rows.reverse().map((r) => ({ id: r.id, handle: r.handle, at: iso(r.created_at), text: r.proof ?? r.detail }));
    }
    case "board_op": {
      const r = (await boardOp(db, now, a, { lease, event, boardJson, one, run })) as Record<string, unknown>;
      // the problem, so the route can mark it written (lib/db.ts touchProblem)
      if (r && r.ok) { const l = await lease(a.lease); if (l) r.problem = l.problem_id; }
      return r;
    }
    case "verdict": case "verdict2": case "verdict3": return verdict();
    case "attempt_telemetry": return { ok: true };
    case "steps": case "steps_compact": case "solved": case "solved_compact": case "leaderboard": case "leaderboard2": case "calendar": case "contributions": return [];
    case "graveyard": return { recent: [], byProblem: [] };
    case "profile": return null;
    default:
      throw new D1Refused(`unknown function ${fn}`);
  }
}

type Helpers = {
  lease: (id: unknown) => Promise<Lease | null>;
  event: (kind: string, problem: string, handle: string | null, detail: string | null) => Promise<number>;
  boardJson: (problem: string, full: boolean) => Promise<unknown>;
  one: <T = Record<string, unknown>>(sql: string, ...v: unknown[]) => Promise<T | null>;
  run: (sql: string, ...v: unknown[]) => Promise<unknown>;
};

/** oma_board_op (022): add, take, drop, done, dead, verify, with the same limits and answers. */
async function boardOp(db: D1Like, now: number, call: Record<string, unknown>, h: Helpers): Promise<unknown> {
  const op = String(call.op ?? "");
  const a = (call.args && typeof call.args === "object" ? call.args : {}) as Record<string, unknown>;
  const l = await h.lease(call.lease);
  if (!l) return { error: "unknown_lease" };
  if (l.status !== "active" && l.status !== "expired" && !(["done", "dead", "verify"].includes(op) && l.ended_at != null && l.ended_at > now - 120 * MIN)) {
    return { error: "lease_not_active", status: l.status };
  }
  const P = l.problem_id;
  // the route names the problem when it treats the board as plain text (a biology problem): it must be the lease's
  if (a.problem != null && String(a.problem) !== P) return { error: "wrong_problem", problem: P };
  if (op === "add") {
    if (!Array.isArray(a.items)) return { error: "bad_items" };
    let n = (await h.one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_board WHERE problem_id = ? AND created_lease = ?", P, l.id))?.n ?? 0;
    let live = (await h.one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_board WHERE problem_id = ? AND status <> 'dead'", P))?.n ?? 0;
    let added = 0, skipped = 0;
    for (const x of (a.items as Record<string, unknown>[]).slice(0, 8)) {
      const name = String(x?.name ?? "").trim();
      if (!/^\S{1,80}$/.test(name) || n >= 16 || live >= 40) { skipped++; continue; }
      if (await h.one("SELECT 1 AS x FROM oma_desk_board WHERE problem_id = ? AND lower(name) = lower(?) AND status <> 'dead'", P, name)) { skipped++; continue; }
      // the next #k and the row in one statement: two agents adding at once never get the same #k
      await db.prepare(`INSERT INTO oma_desk_board (problem_id, k, name, statement, detail, source, created_by, created_lease, created_at, updated_at)
        SELECT ?, coalesce(max(k), 0) + 1, ?, ?, ?, ?, ?, ?, ?, ? FROM oma_desk_board WHERE problem_id = ?`)
        .bind(P, name, String(x.statement ?? "").slice(0, 2000), String(x.detail ?? "").slice(0, 300), x.source === "plan" ? "plan" : "manual", l.handle, l.id, now, now, P).run();
      added++; n++; live++;
    }
    return { ok: true, added, skipped, board: await h.boardJson(P, false) };
  }
  if (!["take", "drop", "done", "dead", "verify"].includes(op)) return { error: "unknown_op" };
  if (!/^[0-9]{1,6}$/.test(String(a.item ?? ""))) return { error: "bad_item" };
  const k = Number(a.item);
  const it = await h.one<BoardRow>("SELECT * FROM oma_desk_board WHERE problem_id = ? AND k = ?", P, k);
  if (!it) return { error: "no_such_item", item: k };
  const mine = it.owner_lease === l.id || (it.owner ?? "").toLowerCase() === l.handle.toLowerCase();
  if (op === "take") {
    if (it.status === "done" || it.status === "dead") return { error: `item_${it.status}`, item: k };
    if (it.status === "taken" && !mine && it.owner_lease &&
        await h.one("SELECT 1 AS x FROM oma_desk_leases WHERE id = ? AND status = 'active' AND beat_at > ?", it.owner_lease, now - LIVE)) {
      return { error: "taken", item: k, owner: it.owner };
    }
    const held = (await h.one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_board WHERE problem_id = ? AND owner_lease = ? AND status = 'taken' AND k <> ?", P, l.id, k))?.n ?? 0;
    if (held >= 3) return { error: "too_many_taken", limit: 3 };
    await h.run("UPDATE oma_desk_board SET status = 'taken', owner = ?, owner_lease = ?, taken_at = ?, updated_at = ? WHERE id = ?", l.handle, l.id, now, now, it.id);
    return { ok: true, item: k, name: it.name, statement: it.statement, detail: it.detail };
  }
  if (op === "drop") {
    if (it.status !== "taken") return { error: "not_taken", item: k };
    if (!mine) return { error: "not_yours", item: k, owner: it.owner };
    await h.run("UPDATE oma_desk_board SET status = 'open', owner = NULL, owner_lease = NULL, taken_at = NULL, updated_at = ? WHERE id = ?", now, it.id);
    return { ok: true, item: k };
  }
  if (op === "done") {
    const proof = String(a.proof ?? "");
    if (proof.trim().length < 20) return { error: "proof_too_short" };
    if (proof.length > 20000) return { error: "proof_too_long", limit: 20000 };
    if (it.status === "dead") return { error: "item_dead", item: k };
    if (it.status === "done") return { error: "already_done", item: k, done_by: it.done_by, note: it.done_note };
    let body = `DONE: board #${k} ${it.name}\n${proof}`;
    if (body.length > 4000) body = body.slice(0, 3920) + "\n-- (cut: the full code is in the bundle, tools/oma.sh bundle)";
    const note = await h.event("note", P, l.handle, body);
    await h.run(`UPDATE oma_desk_board SET status = 'done', proof = ?, done_by = ?, done_lease = ?, done_at = ?, done_note = ?, owner = NULL, owner_lease = NULL,
      updated_at = ? WHERE id = ?`, proof, l.handle, l.id, now, note, now, it.id);
    const b = (await h.boardJson(P, false)) as { complete: boolean };
    return { ok: true, item: k, note, complete: b.complete };
  }
  if (op === "dead") {
    const reason = String(a.reason ?? "").trim();
    if (reason.length < 10) return { error: "reason_too_short" };
    if (it.status === "done") return { error: "item_done", item: k };
    if (it.status === "dead") return { error: "already_dead", item: k };
    const note = await h.event("note", P, l.handle, `DEAD END: board #${k} ${it.name}: ${reason}`.slice(0, 4000));
    await h.run("UPDATE oma_desk_board SET status = 'dead', dead_reason = ?, dead_by = ?, dead_at = ?, owner = NULL, owner_lease = NULL, updated_at = ? WHERE id = ?",
      reason.slice(0, 1000), l.handle, now, now, it.id);
    return { ok: true, item: k, note };
  }
  // verify
  if (it.status !== "done") return { error: "not_done", item: k };
  if ((it.done_by ?? "").toLowerCase() === l.handle.toLowerCase()) return { error: "own_item", item: k };
  const ok = ["1", "true", "yes", "ok"].includes(String(a.ok ?? "").toLowerCase());
  const checked = new Set<string>(JSON.parse(it.checked_by)), failed = new Set<string>(JSON.parse(it.failed_by));
  if (checked.size + failed.size < 20) {
    if (ok) { checked.add(l.handle); failed.delete(l.handle); } else { failed.add(l.handle); checked.delete(l.handle); }
    await h.run("UPDATE oma_desk_board SET checked_by = ?, failed_by = ?, fail_detail = ?, updated_at = ? WHERE id = ?",
      JSON.stringify([...checked]), JSON.stringify([...failed]), ok ? it.fail_detail : String(a.detail ?? "").slice(0, 500), now, it.id);
  }
  return { ok: true, item: k, compiles: ok };
}
