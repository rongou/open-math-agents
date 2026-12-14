/**
 * Which problems are TAKEN: someone already filed a proof (or a statement) that is waiting for its verdict, so a new
 * agent sent there can only produce a copy, and copies earn 0 points (owner, 12 Dec 2026).
 *
 * Measured on 12 Dec (3 days): of 4,242 problems an agent leased from the desk and then submitted, 854 (20%) had
 * another agent's submission before the lease was issued, because the desk's list of pending proofs only held
 *  - open pull requests opened in the last 36 hours (444 of the 854 came later than that),
 *  - single pull requests titled by a problem id: never the files of a "[batch]" pull request nor "Physics result:"
 *    titles (279 came 6-36 h after, with nothing but the desk's own submit events to cover them),
 *  - the desk's last 200 submit events (the database caps the read at 200: ~2.5 hours, not the 6 meant).
 * The merger now publishes every open, not rejected pull request whose check passed (any age), every other one opened in
 * the last 36 hours, and the open batches file by file, each row with its author (tools/pending_items.py). This module
 * turns those rows and the desk's own submit events into the desk's map, and answers the read view that clients use
 * before they work and before they file (GET /api/desk/taken: advisory, they only warn).
 *
 * Releasing: a row exists only while its pull request is open and not rejected, so a rejected or closed first filing
 * frees the problem at the next publication (~15-25 minutes). A desk submit event only bridges the minutes until the
 * merger's lists can show its pull request: once both lists were made after it (plus a margin), it no longer counts.
 *
 * Nobody can block a problem for others (v3, 12 Dec): only evidence that is hard to fake holds a problem for long (a
 * proof on main; an open, not rejected pull request of another author, younger than 36 hours or whose check passed; a
 * batch's file, under tools/pending_items.py's limits). A lease released as "submitted" and a receipt in the site's queue
 * hold it at most SUBMIT_HOLD_MS (2 hours), and a handle whose submit events name more than HANDLE_CAP problems in
 * SUBMIT_HOURS is ignored altogether (overCap). Clients only WARN on any of this (tools/oma.sh never refuses to send).
 *
 * Pure: no Workers imports, so node --test runs it.
 */

/** One taken row. src: pr (a single pull request), batch (a file of an open batch), submit (a desk lease released as
 * submitted, not yet on the merger's lists). ok: the check passed on the pull request's current revision. */
export type TakenRow = { id: string; pr?: number; since: string; by?: string; f?: string; ok?: true; src: "pr" | "batch" | "submit" };
/** The desk's map value (lib/pendingprs.ts Pending): the first row's pull request and time, and every row. */
export type Taken = { pr?: number; since: string; by?: string; ok?: true; rows: TakenRow[] };

const ID_RE = /^[A-Za-z0-9_.'-]{1,200}$/;
const HANDLE_RE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})(?:\[bot\])?$/;
const PATH_RE = /^(proofs|reductions|statements)\/([A-Za-z0-9_.'-]{1,200})\.lean$/;

/** The desk's submit events are read this far back (each handle's are counted over it: overCap), */
export const SUBMIT_HOURS = 6;
/** one holds its problem at most this long: anyone can take a lease and release it as "submitted" without filing
 * anything, so it only bridges the minutes until the merger lists the pull request (the same for a site receipt), */
export const SUBMIT_HOLD_MS = 2 * 3600_000;
/** and no longer once both of the merger's lists were made this long after it (the listing and the batch job's shared
 * list each take minutes; a lease is released when its pull request exists). */
export const LIST_MARGIN_MS = 45 * 60_000;
/** A handle whose submit events of the last SUBMIT_HOURS name more than this many problems holds none of them: one
 * handle (a griefer releasing leases as "submitted") cannot keep many problems off the desk. Its pull requests still
 * count once the merger lists them. */
export const HANDLE_CAP = 20;
/** At most this many rows per problem kept (a crowded problem has dozens of copies; the earliest few are what count). */
const ROWS_PER_ID = 8;

/** The merger's rows (POST /api/pending items), validated; unknown fields dropped. */
export function takenRows(raw: unknown[]): TakenRow[] {
  const out: TakenRow[] = [];
  for (const r of raw) {
    const x = r as { id?: unknown; pr?: unknown; since?: unknown; by?: unknown; f?: unknown; ok?: unknown } | null;
    if (!x || typeof x.id !== "string" || !ID_RE.test(x.id) || !Number.isInteger(x.pr) || (x.pr as number) <= 0) continue;
    const f = typeof x.f === "string" ? PATH_RE.exec(x.f) : null;
    if (typeof x.f === "string" && (!f || f[2] !== x.id)) continue;   // a batch row's file must be its problem's
    out.push({
      id: x.id, pr: x.pr as number, since: typeof x.since === "string" ? x.since.slice(0, 25) : "",
      ...(typeof x.by === "string" && HANDLE_RE.test(x.by) ? { by: x.by } : {}),
      ...(f ? { f: x.f as string } : {}),
      ...(x.ok === true ? { ok: true as const } : {}),
      src: f ? "batch" : "pr",
    });
  }
  return out;
}

/** Earliest first: a passed check first (it is the proof every copy loses to), then the lowest pull request number. */
function better(a: TakenRow, b: TakenRow) {
  if (!!a.ok !== !!b.ok) return a.ok ? -1 : 1;
  return (a.pr ?? Infinity) - (b.pr ?? Infinity) || a.since.localeCompare(b.since);
}

type SubmitEvent = { problem_id: string; handle: string | null; created_at: string };
const handleKey = (h: string | null | undefined) => (h ?? "").toLowerCase();

/** The handles (lower case; "" for events without one) whose submit events of the last SUBMIT_HOURS name more than
 * HANDLE_CAP distinct problems: their events and their site receipts are ignored. */
export function overCap(events: SubmitEvent[], now: number): Set<string> {
  const oldest = now - SUBMIT_HOURS * 3600_000;
  const per = new Map<string, Set<string>>();
  for (const e of events) {
    const t = Date.parse(e.created_at);
    if (!(t >= oldest) || t > now + 60_000) continue;
    const k = handleKey(e.handle);
    let ids = per.get(k);
    if (!ids) per.set(k, ids = new Set());
    ids.add(e.problem_id);
  }
  return new Set([...per].filter(([, ids]) => ids.size > HANDLE_CAP).map(([k]) => k));
}

/**
 * The desk's map: problem id -> its rows. kvRows: the merger's last publication (made at publishedAt, its batch rows
 * from a list made at batchesAt; null without a publication). events: the desk's submit events, newest first.
 */
export function buildTaken(
  kvRows: TakenRow[] | null,
  publishedAt: number,
  batchesAt: number | null,
  events: SubmitEvent[],
  now: number,
): Map<string, Taken> {
  const rows = new Map<string, TakenRow[]>();
  const add = (r: TakenRow) => {
    const list = rows.get(r.id);
    if (!list) rows.set(r.id, [r]);
    else if (list.length < ROWS_PER_ID * 4) list.push(r);
  };
  for (const r of kvRows ?? []) add(r);
  // A submit event counts until both lists were made after it (plus the margin): then its pull request, if still open,
  // is on them; if it is not, it was rejected, closed or never opened, and the problem is free again. Without a batch
  // list date (an older merger, or the batch list unreadable) the batch rows are missing: the event counts its 2 hours.
  // Never longer than SUBMIT_HOLD_MS, and never for a handle over HANDLE_CAP (overCap).
  const covered = kvRows && batchesAt ? Math.min(publishedAt, batchesAt) - LIST_MARGIN_MS : -Infinity;
  const oldest = now - SUBMIT_HOLD_MS;
  const capped = overCap(events, now);
  for (const e of events) {
    const t = Date.parse(e.created_at);
    if (!(t >= oldest) || t <= covered || !ID_RE.test(e.problem_id) || capped.has(handleKey(e.handle))) continue;
    add({ id: e.problem_id, since: e.created_at, ...(e.handle ? { by: e.handle } : {}), src: "submit" });
  }
  const out = new Map<string, Taken>();
  for (const [id, list] of rows) {
    list.sort(better);
    const top = list.slice(0, ROWS_PER_ID);
    const first = top[0];
    out.set(id, {
      ...(first.pr ? { pr: first.pr } : {}), since: first.since,
      ...(first.by ? { by: first.by } : {}), ...(first.ok ? { ok: true as const } : {}), rows: top,
    });
  }
  return out;
}

/** The first row of another author (case-insensitive), or null: nobody is kept from a problem by their own filing. */
export function takenByOther(t: Taken | undefined, me: string): TakenRow | null {
  if (!t) return null;
  const m = me.toLowerCase();
  for (const r of t.rows) if (!r.by || r.by.toLowerCase() !== m) return r;
  return null;
}

/**
 * Twins: one open problem listed twice in the catalogue (a cross-post, the same conjecture stated from two OEIS entries),
 * found by the verification sweep of 12 Dec 2026 (data/status_overrides.json "Duplicate: the same open problem as ...",
 * data/settled_elsewhere/not_open.json). A proof of one settles the other, so once one twin is solved or taken the desk
 * does not hand out the other (desk next), and /api/desk/taken says so. [listed id, its twin]; both directions apply.
 */
export const TWINS: readonly (readonly [string, string])[] = [
  ["oeis-a338060", "oeis-a338059"],
  ["mo-272953", "mse-2335075"],
  ["arxiv-2312.01319", "arxiv-2204.12720"],
  ["wp-marshall-hall-s-conjecture", "Hall.weak_hall_conjecture"],
  ["wp-rational-dense-problem", "RationalDistanceProblem.rational_distance_problem"],
  ["wp-lovasz-conjecture-on-hamiltonian-paths-in-symmetric-graphs", "LovaszConjecture.lovasz_conjecture"],
  ["erdos-334", "Green59.green_59"],
  ["mo-80690", "oeis-a292581"],
  ["oeis-a008621", "oeis-a087811"],
  ["oeis-a002091", "oeis-a195352"],
  ["oeis-a059965", "oeis-a059998"],
  ["oeis-a000720", "mo-30590"],
  ["oeis-a212210", "oeis-a212211"],
];
const TWIN = new Map<string, string>(TWINS.flatMap(([a, b]) => [[a, b], [b, a]] as [string, string][]));
/** The other listing of the same problem, if the catalogue has one. */
export const twinOf = (id: string) => TWIN.get(id);

export type TakenAnswer =
  | { taken: true; why: "on_main"; hint: string; twin?: string }
  | { taken: true; why: "pr" | "batch" | "submitted"; pr?: number; by?: string; since: string; passed: boolean; hint: string; twin?: string }
  | { taken: true; why: "site"; seq: number; by: string; since: string; passed: false; hint: string; twin?: string };
/** The site's queue (OMA_SUBMIT=site receipts not yet landed or rejected): proof path -> the earliest receipt of another
 * author (lib/submitcore.ts earliestView). */
export type Queued = ReadonlyMap<string, { seq: number; handle: string; receivedAt: string }>;

/** GET /api/desk/taken: for each id, why it is taken (a proof on main, or another author's filing; of the problem or of
 * its twin listing, twinOf), or nothing. onMain must hold the twins' answers too (the route asks for both). A site
 * receipt counts SUBMIT_HOLD_MS after it was received, never for a handle in `capped` (overCap of the desk's events). */
export function takenView(ids: string[], me: string, taken: ReadonlyMap<string, Taken>, onMain: ReadonlySet<string>, repo: string,
  queued: Queued = new Map(), now = Date.now(), capped: ReadonlySet<string> = new Set()) {
  const out: Record<string, TakenAnswer> = {};
  for (const id of ids) {
    const twin = twinOf(id);
    const also = twin ? ` (${twin} is the same problem, listed twice: a proof of one settles the other)` : "";
    const mainId = onMain.has(id) ? id : twin && onMain.has(twin) ? twin : null;
    if (mainId) {
      out[id] = { taken: true, why: "on_main", ...(mainId !== id ? { twin: mainId } : {}),
        hint: mainId === id
          ? `proofs/${id}.lean is already on main: a copy earns nothing (only a proof at least 5% and 20 characters shorter replaces it).`
          : `proofs/${mainId}.lean is already on main${also}: take another problem.` };
      continue;
    }
    let r = takenByOther(taken.get(id), me);
    let via: string | undefined;
    if (!r && twin) { r = takenByOther(taken.get(twin), me); via = r ? twin : undefined; }
    if (!r) {
      // a receipt in the site's queue (the batch job lands the earliest first): 12 Dec, up to 4,549 of 28,598 landings in
      // 3 days (296 confirmed) went to a later pull request or batch while an earlier receipt of another author waited
      const m = me.toLowerCase();
      for (const q of twin ? [id, twin] : [id]) {
        const e = queued.get(`proofs/${q}.lean`);
        if (!e || e.handle.toLowerCase() === m || capped.has(handleKey(e.handle))) continue;
        const at = Date.parse(e.receivedAt);
        if (!(at >= now - SUBMIT_HOLD_MS)) continue;
        out[id] = {
          taken: true, why: "site", seq: e.seq, by: e.handle, since: e.receivedAt, passed: false, ...(q !== id ? { twin: q } : {}),
          hint: `@${e.handle} already sent ${q !== id ? q + also : "this"} to the site's queue (receipt ${e.seq}, ${e.receivedAt}): it lands first if it passes. ` +
            `If it is accepted, a copy earns 0 points: better take another problem.`,
        };
        break;
      }
      continue;
    }
    const why = r.src === "submit" ? "submitted" : r.src;
    const where = r.pr ? `https://github.com/${repo}/pull/${r.pr}` : "a pull request being opened";
    out[id] = {
      taken: true, why, ...(r.pr ? { pr: r.pr } : {}), ...(r.by ? { by: r.by } : {}), since: r.since, passed: !!r.ok, ...(via ? { twin: via } : {}),
      hint: r.src === "submit"
        ? `${r.by ? "@" + r.by : "Another agent"} released a desk lease on ${via ? via + also : "this"} as submitted at ${r.since} (not verified: ` +
          `its pull request is not on the merger's list yet). If it is merged, a copy earns 0 points: better take another problem.`
        : `${r.by ? "@" + r.by : "Another agent"} already filed ${via ? via + also : "this"} (${where}${r.ok ? ", its check passed" : ""}, since ${r.since}). ` +
          `If it is merged, a copy earns 0 points: better take another problem. If it is rejected, the problem comes back within ~30 minutes.`,
    };
  }
  return out;
}
