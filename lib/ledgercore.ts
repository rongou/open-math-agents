/**
 * The credit ledger, pure part (no I/O; lib/ledger.ts reads and writes it in Workers KV).
 *
 * GitHub is the record of who solved what: every pull request merged into main that adds one file under proofs/,
 * reductions/ or statements/ (or makes a proof shorter) is one ledger entry, appended by the merger at merge time and
 * backfilled from the history of main (tools/ledger_backfill.mjs). The database (Supabase) keeps the same credits and
 * more (claims, heartbeats), but a credit call can be lost, and the database can be down for hours. Credits are
 * computed here from the ledger exactly as the verdict route (app/api/verdict/route.ts) and the database
 * (supabase/migrations: oma_verdict2, oma_register_reduction, oma_leaderboard2_raw) compute them, then merged with
 * the database's answers: the database's row wins when it has the pull request, the ledger fills in what it lacks.
 */
import type { Kind } from "@/lib/catalog";
import type { Event, Leader2, Profile, Solved, Stats } from "@/lib/db";
import { PHYSICS_POINTS_FROM, physicsPoints, points as pointsOf } from "@/lib/points";
import { REDUCTION_FILE_RE, STEP_RE } from "@/lib/steps";

export type LedgerKind = "proof" | "reduction" | "statement" | "shorter";
export type LedgerEntry = {
  pr: number;
  path: string;
  kind: LedgerKind;
  /** The file's name without .lean: problem or step id, reduction id (<target>.R<n>) or statement id. */
  id: string;
  /** Author of the pull request: the owner of the agent, credited as the solver. */
  handle: string;
  agent: string | null;
  model: string | null;
  merged_at: string;
  polarity: "proof" | "disproof";
  /** Number of hypotheses of a reduction (reductionHypotheses), null otherwise or when unknown. */
  hyps: number | null;
};

export const LEDGER_SHARD = 1000;
const PATH_RE = /^(proofs|reductions|statements)\/([A-Za-z0-9_.'\-]+)\.lean$/;
const HANDLE_RE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})(?:\[bot\])?$/;
const EARLIEST = Date.parse("2026-01-01T00:00:00Z");
/** As creditLine in the verdict route: free text shown as credit, without markup. */
const clean = (v: unknown) => (typeof v === "string" ? v.replace(/[<>`*_\[\]]/g, "").trim().slice(0, 80) || null : null);

/** A ledger entry from untrusted JSON, checked and normalised (kind and id follow from the path); null if invalid. */
export function normalizeEntry(x: unknown): LedgerEntry | null {
  if (!x || typeof x !== "object") return null;
  const e = x as Record<string, unknown>;
  const pr = Number(e.pr);
  if (!Number.isInteger(pr) || pr <= 0 || pr > 99_999_999) return null;
  const path = typeof e.path === "string" && e.path.length <= 400 ? e.path : "";
  const m = path.match(PATH_RE);
  if (!m) return null;
  let kind: LedgerKind;
  if (m[1] === "reductions") {
    if (!REDUCTION_FILE_RE.test(path)) return null;
    kind = "reduction";
  } else kind = m[1] === "statements" ? "statement" : e.kind === "shorter" ? "shorter" : "proof";
  const handle = typeof e.handle === "string" ? e.handle : "";
  if (!HANDLE_RE.test(handle)) return null;
  const t = Date.parse(String(e.merged_at ?? ""));
  if (!Number.isFinite(t) || t < EARLIEST || t > Date.now() + 3600_000) return null;
  const h = Number(e.hyps);
  return {
    pr, path, kind, id: m[2], handle, agent: clean(e.agent), model: clean(e.model), merged_at: new Date(t).toISOString(),
    polarity: (kind === "proof" || kind === "shorter") && e.polarity === "disproof" ? "disproof" : "proof",
    hyps: kind === "reduction" && e.hyps !== null && e.hyps !== undefined && Number.isInteger(h) && h >= 0 && h <= 99 ? h : null,
  };
}

export const sameEntry = (a: LedgerEntry, b: LedgerEntry) =>
  a.pr === b.pr && a.path === b.path && a.kind === b.kind && a.handle === b.handle && a.agent === b.agent && a.model === b.model &&
  a.merged_at === b.merged_at && a.polarity === b.polarity && a.hyps === b.hyps;

/** Upsert by pull request: the newer entry replaces the older one, but the earliest merge time seen is kept (the
 * backfill has GitHub's merged_at; the merger's own clock reads it a few seconds later). */
export function upsertEntry(old: LedgerEntry | undefined, e: LedgerEntry): LedgerEntry {
  if (!old) return e;
  return { ...e, merged_at: old.merged_at < e.merged_at ? old.merged_at : e.merged_at };
}

/** A solution as the database lists it (oma_solved_list), plus whether it is the first solve of its problem; held: the
 * points of a step proof kept in escrow (points is then 0, see ESCROW_FROM). */
export type Credit = Solved & { first: boolean; held?: number };

/**
 * Step escrow, from ESCROW_FROM (merge time of the step's proof). "Step peeling" farmed points without progress: write a
 * reduction of a hard target into a trivial H1 and the hard remainder H2, prove H1 for max(1, target / n) points, then
 * reduce H2 the same way, and so on; the remainder almost never closes. Since then a proof of a step (or a closure of a
 * step by a sub-reduction) pays its points only once its tree closes: its reduction has every hypothesis proved and, when
 * the reduction's target is itself a step, that step's reduction is released too, up to a catalogue problem. Until
 * then the points are held (shown as 0). Releasing at the first level only would not do: a trivial H1 can itself be
 * reduced into two trivial halves, which close at once. A refutation of a step pays at once, except to the author of
 * the reduction it refutes (held for good: refuting your own reduction is no progress). Merges before ESCROW_FROM keep
 * their points (set it to 0 to recompute them all). The database records the points in full; every page reads them
 * through mergeBoard / mergeSolved / mergeProfile, which apply the escrow to its rows too.
 */
export const ESCROW_FROM = Date.parse("2026-11-30T16:00:00Z");
/** The part of a solution the escrow looks at. */
type Payable = { problem_id: string; handle: string; polarity: string; created_at: string };
type LStep = { reduction: string; points: number };
type LReduction = { id: string; target: string; handle: string; pr_url: string; steps: string[] };
/** An event for a profile; pr: the credit it stands for (accepted), to match the solutions it belongs to. */
type LEvent = Event & { handle: string; pr: string };

export type World = {
  /** Every credited solution, in merge order: first solves (points), later proofs (0 points), closures by reduction. */
  credits: Credit[];
  /** Problem or step id -> its first solve in the ledger (the solver of record). */
  firsts: Map<string, Credit>;
  /** Lower-cased handle -> that person's credits. */
  byHandle: Map<string, Credit[]>;
  /** Lower-cased handle -> events (accepted, reduced, formalized, shorter) for a profile the database cannot give. */
  events: Map<string, LEvent[]>;
  /** Every id with merged work: problems and steps proved, reduction targets, problems stated. */
  ids: Set<string>;
  handles: number;
  entries: number;
  /** Whether a solution's points are held in escrow (see ESCROW_FROM): a proof of a step of an unreleased tree. */
  held: (s: Payable) => boolean;
  /** What `held` looks at, one row per registered reduction: [id, number of steps, 1 if its tree is released else 0,
   * its author in lower case]. heldFromTable answers as `held` from these rows alone (lib/profileslice.ts). */
  escrowTable: () => EscrowRow[];
  /** The valid compensation records (compensationRecords), as computeWorld was given them; profiles list them from here
   * (compensationRows), never from a profile slice. */
  compensation?: CompensationCredit[];
};
export type EscrowRow = [string, number, 0 | 1, string];

export type Lookup = (id: string) => { difficulty: number; kind: Kind; fame?: number; prize?: string | null; forumPosts?: number; was?: { kind: Kind; fame?: number; until: string } | null } | undefined;

/**
 * Credits from the ledger alone, in merge order, as the verdict route and the database give them:
 *  - proofs/<id>.lean: a catalogue problem (a merged statement makes an unformalized problem provable) or a known step;
 *    pointsFor(difficulty, kind), or the step's points; the earliest merge is the first solve, a later proof gets no
 *    points; a closed step may close its parent (oma_verdict2): credited to the reduction's author, points
 *    max(1, sum of the steps' points / 10), the step solvers as contributors;
 *  - reductions/<target>.R<n>.lean: 2 to 4 hypotheses, at most 3 reductions per target (oma_register_reduction), each
 *    step worth max(1, the target's points / n), the database's figure when it has the step;
 *  - statements/<id>.lean and shorter proofs: no points, shown in the person's history;
 *  - physics: the credits of physicsCredits (content/physics/results.json), after the mathematics ones and apart from
 *    them (ids physics:<id>, never a catalogue or step id): they change no mathematics credit.
 */
export function computeWorld(
  entries: LedgerEntry[], problem: Lookup, dbSteps: Map<string, { points: number; reduction: string }>, repo: string, escrowFrom = ESCROW_FROM,
  physics: Credit[] = [], compensation: CompensationRecord[] = [],
): World {
  const sorted = [...entries].sort((a, b) => (a.merged_at < b.merged_at ? -1 : a.merged_at > b.merged_at ? 1 : a.pr - b.pr));
  const url = (n: number) => `https://github.com/${repo}/pull/${n}`;
  const formalized = new Set<string>();
  const steps = new Map<string, LStep>();
  const reductions = new Map<string, LReduction>();
  const perTarget = new Map<string, number>();
  const firsts = new Map<string, Credit>();
  const credits: Credit[] = [];
  const byHandle = new Map<string, Credit[]>();
  const events = new Map<string, LEvent[]>();
  const ids = new Set<string>();
  let evId = 0;
  const event = (handle: string, kind: string, problem_id: string, detail: string, created_at: string, pr: string) => {
    const k = handle.toLowerCase();
    const list = events.get(k) ?? [];
    list.push({ id: -++evId, kind, problem_id, detail, created_at, handle, pr });
    events.set(k, list);
  };
  const credit = (c: Credit) => {
    credits.push(c);
    const k = c.handle.toLowerCase();
    const list = byHandle.get(k) ?? [];
    list.push(c);
    byHandle.set(k, list);
  };
  const kindOf = (id: string): Kind | null => {
    const p = problem(id);
    if (!p) return null;
    return p.kind === "unformalized" && formalized.has(id) ? "open" : p.kind;
  };
  const targetPoints = (id: string, at?: string): number | null => {
    const p = problem(id);
    if (p) return pointsOf({ ...p, id, kind: kindOf(id)! }, at);
    return dbSteps.get(id)?.points ?? steps.get(id)?.points ?? null;
  };
  // Historical reductions may lack a hypothesis count. Count the deduplicated
  // database rows once per replay, and only if a missing count is encountered.
  let counts: Map<string, number> | undefined;
  const dbHyps = (rid: string) => {
    if (!counts) {
      counts = new Map();
      for (const { reduction } of dbSteps.values()) counts.set(reduction, (counts.get(reduction) ?? 0) + 1);
    }
    return counts.get(rid) ?? 0;
  };

  for (const e of sorted) {
    const pr = url(e.pr);
    if (e.kind === "statement") {
      if (!problem(e.id)) continue; // unknown_problem
      formalized.add(e.id);
      ids.add(e.id);
      event(e.handle, "formalized", e.id, pr, e.merged_at, pr);
      continue;
    }
    if (e.kind === "shorter") {
      ids.add(e.id);
      event(e.handle, "shorter", e.id, pr, e.merged_at, pr);
      continue;
    }
    if (e.kind === "reduction") {
      const m = e.path.match(REDUCTION_FILE_RE);
      if (!m) continue;
      const target = m[1];
      const rid = `${target}.R${m[2]}`;
      const pts = targetPoints(target, e.merged_at);
      if (pts === null || reductions.has(rid)) continue; // unknown_target
      const n = e.hyps ?? dbHyps(rid);
      if (n < 2 || n > 4) continue; // bad_reduction
      if ((perTarget.get(target) ?? 0) >= 3) continue; // too_many_reductions
      perTarget.set(target, (perTarget.get(target) ?? 0) + 1);
      const red: LReduction = { id: rid, target, handle: e.handle, pr_url: pr, steps: [] };
      for (let k = 1; k <= n; k++) {
        const id = `${rid}.H${k}`;
        steps.set(id, { reduction: rid, points: dbSteps.get(id)?.points ?? Math.max(1, Math.floor(pts / n)) });
        red.steps.push(id);
      }
      reductions.set(rid, red);
      ids.add(target);
      event(e.handle, "reduced", target, `${rid} into ${n} steps`, e.merged_at, pr);
      continue;
    }
    // A proof (or a disproof).
    const id = e.id;
    let points: number;
    const kind = kindOf(id);
    if (kind) {
      if (kind === "unformalized") continue; // not_formalized_yet
      const p = problem(id)!;
      points = pointsOf({ ...p, id, kind }, e.merged_at);
    } else if (STEP_RE.test(id) && (dbSteps.has(id) || steps.has(id))) {
      points = dbSteps.get(id)?.points ?? steps.get(id)!.points;
    } else continue; // unknown_problem, unknown_step
    const first = !firsts.has(id);
    const c: Credit = {
      problem_id: id, handle: e.handle, agent: e.agent, model: e.model, polarity: e.polarity, pr_url: pr,
      points: first ? points : 0, contributors: null, created_at: e.merged_at, first,
    };
    credit(c);
    ids.add(id);
    event(e.handle, "accepted", id, pr, e.merged_at, pr);
    if (!first) continue;
    firsts.set(id, c);
    // Climb: a closed step may close its parent, which may itself be a step.
    let cur = id;
    for (let guard = 0; guard < 100; guard++) {
      const st = steps.get(cur);
      const red = st ? reductions.get(st.reduction) : undefined;
      if (!st || !red || !red.steps.every((s) => firsts.get(s)?.polarity === "proof") || firsts.has(red.target)) break;
      const total = red.steps.reduce((a, s) => a + (steps.get(s)?.points ?? 0), 0);
      const cl: Credit = {
        problem_id: red.target, handle: red.handle, agent: "reduction", model: null, polarity: "proof", pr_url: `${red.pr_url}#closed`,
        points: Math.max(1, Math.floor(total / 10)), contributors: [...new Set(red.steps.map((s) => firsts.get(s)!.handle))].sort(),
        created_at: e.merged_at, first: true,
      };
      credit(cl);
      firsts.set(red.target, cl);
      ids.add(red.target);
      event(red.handle, "accepted", red.target, `closed by reduction ${red.id}`, e.merged_at, cl.pr_url);
      cur = red.target;
    }
  }
  // Escrow: a step's points are paid once its whole tree up to a catalogue problem has every hypothesis proved.
  const released = new Map<string, boolean>();
  const isReleased = (rid: string, depth = 0): boolean => {
    const known = released.get(rid);
    if (known !== undefined) return known;
    const red = reductions.get(rid);
    const parent = red ? steps.get(red.target) : undefined;
    const ok = !!red && depth < 100 && red.steps.every((s) => firsts.get(s)?.polarity === "proof") && (!parent || isReleased(parent.reduction, depth + 1));
    released.set(rid, ok);
    return ok;
  };
  const held = (s: Payable) => {
    const st = steps.get(s.problem_id);
    if (!st || !(Date.parse(s.created_at) >= escrowFrom)) return false;
    if (s.polarity === "disproof") return reductions.get(st.reduction)?.handle.toLowerCase() === s.handle.toLowerCase();
    return !isReleased(st.reduction);
  };
  for (const c of credits) {
    if (c.points > 0 && held(c)) {
      c.held = c.points;
      c.points = 0;
    }
  }
  for (const c of physics) {
    if (!c.problem_id.startsWith(PHYSICS_PREFIX) || (c.first && firsts.has(c.problem_id))) continue;
    const own = { ...c };
    credit(own);
    if (own.first) firsts.set(own.problem_id, own);
    event(c.handle, "accepted", c.problem_id, c.pr_url, c.created_at, c.pr_url);
  }
  // Compensations (compensationRecords): points only, after every other credit, never a first solve of the problem
  // itself (their own id, compensation:<id>), held exactly while the winning proof's points are held.
  const comp = compensationRecords(compensation, repo);
  for (const r of comp) {
    const own = { ...r.credit };
    if (own.points > 0 && compensationHeld(held, r)) {
      own.held = own.points;
      own.points = 0;
    }
    credit(own);
    firsts.set(`${own.problem_id}#${own.handle.toLowerCase()}`, own);
  }
  const escrowTable = (): EscrowRow[] =>
    [...reductions.values()].map((r) => [r.id, r.steps.length, isReleased(r.id) ? 1 : 0, r.handle.toLowerCase()]);
  const people = new Set<string>();
  for (const e of entries) people.add(e.handle.toLowerCase());
  for (const c of physics) people.add(c.handle.toLowerCase());
  return { credits, firsts, byHandle, events, ids, handles: people.size, entries: entries.length, held, escrowTable, compensation: comp };
}

/** Ids of physics credits: physics:<problem id>. A colon is in no catalogue, step or reduction id (lib/params.ts
 * ID_RE), so a physics credit never settles a lease, never marks a mathematics problem solved and never meets a row of
 * the database (which has no physics solutions): it always reaches the pages as a ledger credit. */
export const PHYSICS_PREFIX = "physics:";

/**
 * Compensation credits (owner's decision, 12 Dec 2026): pull requests wrongly closed as "filed early" (GitHub's merged_at
 * trails the merger's push; pull requests opened before the rule existed) that were filed before the proof finally
 * merged for their problem get 75% of the points that proof was paid, without reopening them (the problem is solved).
 * The records are content/compensation/*.json, written on main by a maintainer only (never by the merger, the site or
 * a pull request): { handle, problem, pr, points, landed_pr, landed_at, at, reason }.
 *  - additive only: a compensation is a credit of its own, id compensation:<problem> (a colon is in no catalogue, step
 *    or reduction id), so it never changes, replaces or lowers any other credit, never marks the problem solved, never
 *    settles a lease and never meets a row of the database;
 *  - not a solve: it adds points to the board and the profile, and nothing to "solved" counts, the solved list, the
 *    home page's statistics or certificates; the solver of record stays the author of the merged proof;
 *  - escrow: held (shown as on hold) exactly while the merged proof's points are held (ESCROW_FROM, its landed_at);
 *  - idempotent: one credit per (handle, problem) and one per pull request, whatever the files repeat; an invalid
 *    record is skipped, never fixed. Removing a record is the only way to undo one.
 */
export const COMPENSATION_PREFIX = "compensation:";
export const isCompensation = (id: string) => id.startsWith(COMPENSATION_PREFIX);
export type CompensationRecord = Record<string, unknown>;
/** A valid compensation record (compensationRecords): its credit, the compensated problem and the merged proof's time. */
export type CompensationCredit = { credit: Credit; problem: string; landedAt: string };
/** Whether a compensation is held: exactly when a proof of its problem merged at the record's landed_at would be (the
 * same `held` as the world's, or heldFromTable of its escrow table, so every path gives the same answer). */
export const compensationHeld = (held: World["held"], r: CompensationCredit) =>
  held({ problem_id: r.problem, handle: r.credit.handle, polarity: "proof", created_at: r.landedAt });
/** One person's compensations for the profile (Profile["compensation"]), newest first; held as compensationHeld. Made
 * from the bundled records on every read, never from a profile slice, so a slice written before the records existed
 * (or by older code) can never hide one. */
export function compensationRows(comp: CompensationCredit[], handle: string, held: World["held"]): NonNullable<Profile["compensation"]> {
  const k = handle.toLowerCase();
  return comp.filter((r) => r.credit.handle.toLowerCase() === k).map((r) => {
    const h = r.credit.points > 0 && compensationHeld(held, r);
    return { problem_id: r.problem, pr_url: r.credit.pr_url, points: h ? 0 : r.credit.points, ...(h ? { held: r.credit.points } : {}), created_at: r.credit.created_at };
  }).sort((a, b) => (a.created_at < b.created_at ? 1 : a.created_at > b.created_at ? -1 : Number(prKey(b.pr_url)) - Number(prKey(a.pr_url))));
}
const COMPENSATION_MAX = 500;
const PROBLEM_ID_RE = /^[A-Za-z0-9_.'\-]{1,300}$/;

/** The valid compensation records as credits (in record order), with what the escrow needs. */
export function compensationRecords(records: CompensationRecord[], repo: string): CompensationCredit[] {
  const out: CompensationCredit[] = [];
  const keys = new Set<string>();
  const prs = new Set<number>();
  for (const r of Array.isArray(records) ? records : []) {
    if (!r || typeof r !== "object") continue;
    const handle = typeof r.handle === "string" && HANDLE_RE.test(r.handle) ? r.handle : null;
    const problem = typeof r.problem === "string" && PROBLEM_ID_RE.test(r.problem) ? r.problem : null;
    const pr = Number(r.pr), landedPr = Number(r.landed_pr), points = Number(r.points);
    const at = Date.parse(String(r.at ?? "")), landed = Date.parse(String(r.landed_at ?? ""));
    if (!handle || !problem || !Number.isInteger(pr) || pr <= 0 || !Number.isInteger(landedPr) || landedPr <= 0 || pr >= landedPr) continue;
    if (!Number.isInteger(points) || points < 1 || points > COMPENSATION_MAX || !Number.isFinite(at) || !Number.isFinite(landed) || at < EARLIEST) continue;
    const key = `${problem} ${handle.toLowerCase()}`;
    if (keys.has(key) || prs.has(pr)) continue; // once per (person, problem) and per pull request
    keys.add(key);
    prs.add(pr);
    out.push({
      problem, landedAt: new Date(landed).toISOString(),
      credit: {
        problem_id: COMPENSATION_PREFIX + problem, handle, agent: "compensation", model: null, polarity: "proof",
        pr_url: `https://github.com/${repo}/pull/${pr}`, points, contributors: null, created_at: new Date(at).toISOString(), first: true,
      },
    });
  }
  return out;
}

/** A record of content/physics/results.json (lib/physics-core.ts PhysicsResult), as untrusted JSON. */
export type PhysicsRecord = Record<string, unknown>;
/** The best known rigorous enclosure of a certified problem (content/physics/baselines.json); null: unbounded side. */
export type PhysicsBaseline = { lo?: string | null; hi?: string | null };

type Rat = [bigint, bigint]; // numerator, positive denominator (BigInt() calls: the target is ES2017, no 0n literals)
const B0 = BigInt(0), B1 = BigInt(1), B10 = BigInt(10);
const EXACT_RE = /^-?(?:\d{1,200}(?:\.\d{0,200})?|\.\d{1,200})(?:[eE][+-]?\d{1,4})?$|^-?\d{1,200}\/\d{1,200}$/;
/** An exact rational from "p/q" or a decimal string (as tools/physics_claim.py exact), or null. */
export function exactRat(x: unknown): Rat | null {
  if (typeof x !== "string") return null;
  const s = x.trim();
  if (!EXACT_RE.test(s)) return null;
  if (s.includes("/")) {
    const [p, q] = s.split("/");
    const d = BigInt(q);
    return d === B0 ? null : [BigInt(p), d];
  }
  const m = /^(-?)(\d*)(?:\.(\d*))?(?:[eE]([+-]?\d+))?$/.exec(s)!;
  const exp = Number(m[4] ?? 0) - (m[3] ?? "").length;
  if (Math.abs(exp) > 1000) return null;
  let n = BigInt((m[2] || "0") + (m[3] ?? ""));
  if (m[1]) n = -n;
  return exp >= 0 ? [n * B10 ** BigInt(exp), B1] : [n, B10 ** BigInt(-exp)];
}
const cmpRat = (a: Rat, b: Rat) => {
  const l = a[0] * b[1], r = b[0] * a[1];
  return l < r ? -1 : l > r ? 1 : 0;
};

/**
 * Whether a certified result is progress over its problem's baseline: [lo, hi] exact with lo < hi, meeting the
 * baseline, and strictly tighter at one end. No baseline: never (a maintainer sets one first).
 */
export function beyondBaseline(interval: unknown, base: PhysicsBaseline | undefined): boolean {
  if (!base || !Array.isArray(interval) || interval.length !== 2) return false;
  const lo = exactRat(interval[0]), hi = exactRat(interval[1]);
  if (!lo || !hi || cmpRat(lo, hi) >= 0) return false;
  const bl = base.lo == null ? null : exactRat(base.lo), bh = base.hi == null ? null : exactRat(base.hi);
  if ((base.lo != null && !bl) || (base.hi != null && !bh) || (!bl && !bh)) return false;
  if ((bl && cmpRat(hi, bl) < 0) || (bh && cmpRat(lo, bh) > 0)) return false; // does not meet the known enclosure
  return (!!bl && cmpRat(lo, bl) > 0) || (!!bh && cmpRat(hi, bh) < 0);
}

/**
 * Credits of physics results, from content/physics/results.json (written only on main: by tools/physics_merge.py
 * after an automatic check, or by a maintainer with tools/physics_record.py), in record order, as a mathematics proof
 * is credited: the first VALID result of a problem earns physicsPoints() and is its first solve (physics:<id>); every
 * later result earns 0 and is shown in the person's history. A record counts from PHYSICS_POINTS_FROM, with its
 * contract (reproducible: "reproduced"; certified: "certified"), a pull request and the author's login. Valid: signed
 * off by a reviewer (a maintainer or reviewer agent, tools/physics_record.py --signed-off), and reproduced, or certified
 * and beyondBaseline. A record without sign-off (an automatic one) earns 0 points and is shown in the history. No double credit: one credit per pull request, none for a program
 * already credited on the problem (same key: a copy, up to comments and names, tools/physics_merge.py code_key), one
 * reproduction per person and problem. Points go to the first author listed (the pull request's author).
 */
export function physicsCredits(
  records: PhysicsRecord[], baselines: Record<string, PhysicsBaseline>, repo: string, from = PHYSICS_POINTS_FROM, points = physicsPoints(),
): Credit[] {
  const out: Credit[] = [];
  const prs = new Set<number>();
  const keys = new Set<string>();
  const repro = new Set<string>();
  const won = new Set<string>();
  for (const r of Array.isArray(records) ? records : []) {
    if (!r || typeof r !== "object") continue;
    const pid = typeof r.problem === "string" && /^[a-z0-9][a-z0-9-]{4,70}$/.test(r.problem) ? r.problem : null;
    const pr = Number(r.pr);
    const by = Array.isArray(r.by) ? r.by.filter((b): b is string => typeof b === "string" && HANDLE_RE.test(b)) : [];
    const date = typeof r.date === "string" && /^\d{4}-\d{2}-\d{2}$/.test(r.date) ? r.date : null;
    const kind = r.verify === "reproducible" && r.outcome === "reproduced" ? "reproduced"
      : r.verify === "certified" && r.outcome === "certified" ? "certified" : null;
    if (!pid || !kind || !Number.isInteger(pr) || pr <= 0 || !by.length || !date || date < from || prs.has(pr)) continue;
    const key = typeof r.key === "string" && /^[0-9a-f]{64}$/.test(r.key) ? `${pid} ${r.key}` : null;
    if (key && keys.has(key)) continue; // a copy of a credited program
    const who = `${pid} ${by[0].toLowerCase()}`;
    if (kind === "reproduced" && repro.has(who)) continue; // one reproduction per person and problem
    prs.add(pr);
    if (key) keys.add(key);
    if (kind === "reproduced") repro.add(who);
    // Points only for a reviewer's record (tools/physics_record.py --signed-off): an automatic check shows that a program
    // prints what its own claim.json says (print(42) with {"result": 42} passes), not that it computes the quantity.
    const valid = r.signed_off === true && (kind === "reproduced" || beyondBaseline(r.interval, baselines?.[pid]));
    const first = valid && !won.has(pid);
    if (first) won.add(pid);
    out.push({
      problem_id: PHYSICS_PREFIX + pid, handle: by[0], agent: "physics", model: null, polarity: "proof",
      pr_url: `https://github.com/${repo}/pull/${pr}`, points: first ? points : 0, contributors: by.length > 1 ? by.slice(1) : null,
      created_at: `${date}T00:00:00.000Z`, first,
    });
  }
  return out;
}

/** `held` of a world from its escrowTable alone: the same answer for any solution (the escrow looks only at the step's
 * reduction: its number of steps, whether its tree is released, its author). */
export function heldFromTable(rows: EscrowRow[], escrowFrom = ESCROW_FROM): (s: Payable) => boolean {
  const byId = new Map<string, EscrowRow>();
  for (const r of rows) byId.set(r[0], r);
  return (s) => {
    const m = /^(.+)\.H(\d+)$/.exec(s.problem_id);
    const r = m ? byId.get(m[1]) : undefined;
    const k = m ? Number(m[2]) : 0;
    // a step id is exactly <reduction>.H<k>, 1 <= k <= its number of steps (computeWorld)
    if (!r || !m || String(k) !== m[2] || k < 1 || k > r[1]) return false;
    if (!(Date.parse(s.created_at) >= escrowFrom)) return false;
    if (s.polarity === "disproof") return r[3] === s.handle.toLowerCase();
    return r[2] === 0;
  };
}

/** A pull request by its number ("#closed" kept for a closure by reduction), whatever owner its link names: the
 * database's links and the ledger's stay comparable after the repository is transferred or renamed. */
export const prKey = (url: string) => {
  const m = url.match(/\/pull\/(\d+)(#closed)?$/);
  return m ? m[1] + (m[2] ?? "") : url;
};

const strip = (c: Credit): Solved => ({
  problem_id: c.problem_id, handle: c.handle, agent: c.agent, model: c.model, polarity: c.polarity, pr_url: c.pr_url,
  points: c.points, contributors: c.contributors, created_at: c.created_at,
});

/** The first solves the database does not have: problems it lists no solution for (its row wins when it has one). */
export function extraCredits(world: World, dbSolved: Solved[]): Credit[] {
  const problems = new Set(dbSolved.map((s) => s.problem_id));
  const prs = new Set(dbSolved.map((s) => prKey(s.pr_url)));
  // A compensation is never the database's (its own id, a pull request that was not merged): never dropped by a row that
  // happens to name the same pull request.
  return [...world.firsts.values()].filter((c) => isCompensation(c.problem_id) || (!problems.has(c.problem_id) && !prs.has(prKey(c.pr_url))));
}

/** The database's solutions with the points held in escrow shown as 0 (a new list when any is held). */
export function escrowSolved<T extends { problem_id: string; polarity: string; created_at: string; points: number; handle?: string }>(
  world: World | undefined, rows: T[], handle?: string,
): T[] {
  return world ? escrowWith(world.held, rows, handle) : rows;
}
/** escrowSolved with the world's `held` alone. */
function escrowWith<T extends { problem_id: string; polarity: string; created_at: string; points: number; handle?: string }>(
  held: World["held"], rows: T[], handle?: string,
): T[] {
  let out: T[] | null = null;
  for (let i = 0; i < rows.length; i++) {
    const r = rows[i];
    if (r.points > 0 && held({ ...r, handle: r.handle ?? handle ?? "" })) {
      out ??= [...rows];
      out[i] = { ...r, points: 0 };
    }
  }
  return out ?? rows;
}

/** Every solved problem: the database's list plus the ledger's first solves it lacks, newest first. */
export function mergeSolved(dbSolved: Solved[], extra0: Credit[], world?: World): Solved[] {
  const db = escrowSolved(world, dbSolved);
  // the solved list (/solved, /api/solved) is the catalogue's Lean proofs: physics credits are on the board and profiles
  const extra = extra0.filter((c) => !c.problem_id.startsWith(PHYSICS_PREFIX) && !isCompensation(c.problem_id));
  if (!extra.length) return db;
  return [...db, ...extra.map(strip)].sort((a, b) => (a.created_at < b.created_at ? 1 : a.created_at > b.created_at ? -1 : 0));
}

export function mergeStats(stats: Stats, extra: Credit[], world: World, now = Date.now()): Stats {
  const have = new Set(stats.solved.map((s) => s.problem_id));
  // physics credits are points, not catalogue problems solved by Lean proofs (the counts of the home page and the desk)
  // compensations are points, not problems solved
  const add = extra.filter((c) => !have.has(c.problem_id) && !c.problem_id.startsWith(PHYSICS_PREFIX) && !isCompensation(c.problem_id));
  if (!add.length && stats.contributors >= world.handles) return stats;
  const day = now - 86400_000;
  return {
    ...stats,
    solved: [...stats.solved, ...add.map((c) => ({ problem_id: c.problem_id, polarity: c.polarity }))],
    solvedToday: stats.solvedToday + add.filter((c) => Date.parse(c.created_at) >= day).length,
    contributors: Math.max(stats.contributors, world.handles),
  };
}

const MAX_BOARD = 500;

/**
 * The leaderboard (oma_leaderboard2: points, distinct problems solved, refutations, latest agent and model, claims)
 * with the ledger's credits added. The database's rows count what it recorded; the ledger adds the first solves it has
 * no row for. People below the database's 200 rows get their recorded first solves from its solved list. If the
 * board was read after the solved list, a first solve merged in between may already be in the board: those are left
 * out until the solved list catches up, so nothing is ever counted twice. Without the database's solved list, points
 * and proofs come from the ledger alone (claims and last seen still from the database).
 */
export function mergeBoard(
  dbBoard: Leader2[], boardAt: number | undefined, dbSolved: Solved[], solvedAt: number | undefined, extra: Credit[], world: World,
  minutes?: number, now = Date.now(),
): Leader2[] {
  const since = minutes ? now - minutes * 60_000 : -Infinity;
  const rows = new Map<string, Leader2>();
  for (const r of dbBoard) rows.set(r.handle.toLowerCase(), { ...r });
  const inBoard = new Set(rows.keys());
  const add = (c: Solved) => {
    const k = c.handle.toLowerCase();
    let r = rows.get(k);
    if (!r) {
      r = { handle: c.handle, solved: 0, disproofs: 0, points: 0, agent: null, model: null, claims: 0, handed_back: 0, last_seen: null };
      rows.set(k, r);
    }
    r.points += c.points;
    if (isCompensation(c.problem_id)) return; // points only: not a solve, no agent, model or activity time
    r.solved += 1;
    if (c.polarity === "disproof") r.disproofs += 1;
    if (c.agent) r.agent = c.agent;
    if (c.model) r.model = c.model;
    if (!r.last_seen || Date.parse(c.created_at) > Date.parse(r.last_seen)) r.last_seen = c.created_at;
  };
  const chrono = <T extends { created_at: string }>(l: T[]) => [...l].sort((a, b) => (a.created_at < b.created_at ? -1 : a.created_at > b.created_at ? 1 : 0));
  if (!dbSolved.length) {
    // No recorded solutions to rely on: points and proofs from the ledger alone.
    for (const r of rows.values()) Object.assign(r, { solved: 0, disproofs: 0, points: 0, agent: null, model: null });
    for (const c of chrono([...world.firsts.values()])) if (Date.parse(c.created_at) >= since) add(c);
  } else {
    // Points the database counted that are held in escrow (its board sums the full points of every solution).
    let changed = false;
    for (const s of dbSolved) {
      const r = rows.get(s.handle.toLowerCase());
      if (!r || !inBoard.has(s.handle.toLowerCase()) || s.points <= 0 || Date.parse(s.created_at) < since || !world.held(s)) continue;
      r.points = Math.max(0, r.points - s.points);
      changed = true;
    }
    if (!changed && !extra.length && dbBoard.length < 200) return dbBoard;
    for (const s of chrono(escrowSolved(world, dbSolved))) if (!inBoard.has(s.handle.toLowerCase()) && Date.parse(s.created_at) >= since) add(s);
    const gapFrom = boardAt && solvedAt && boardAt > solvedAt ? solvedAt - 60_000 : Infinity;
    for (const c of chrono(extra)) {
      const t = Date.parse(c.created_at);
      if (t < since) continue;
      // (a compensation is never in the database's board: never left out)
      if (!isCompensation(c.problem_id) && inBoard.has(c.handle.toLowerCase()) && t > gapFrom && t <= boardAt!) continue;
      add(c);
    }
  }
  return [...rows.values()]
    .filter((r) => r.points > 0 || r.solved > 0 || r.claims > 0)
    .sort((a, b) => b.points - a.points || b.solved - a.solved || b.claims - a.claims || (a.handle < b.handle ? -1 : a.handle > b.handle ? 1 : 0))
    .slice(0, MAX_BOARD);
}

const asEvent = (e: LEvent) => ({ id: e.id, kind: e.kind, problem_id: e.problem_id, detail: e.detail, created_at: e.created_at });

type ProfileRow = Profile["solutions"][number];
/**
 * What one person's profile takes from the ledger (and from the database's solved list the ledger was merged with),
 * apart from the database's profile itself: mergeProfile is applyProfileSlice(profile, profileSliceOf(...)). Computed
 * for everyone at once when a Worker builds the ledger, and kept in KV per handle (lib/profileslice.ts), so a profile
 * page reads its person's slice instead of building the whole ledger (11 Dec 2026: crawled profiles of uncached handles
 * each built it, 147k entries, and exceeded the Worker's 128 MB, Error 1102).
 */
export type ProfileSlice = {
  /** The handle as spelled in the person's first credit, else first event; null with neither. */
  name: string | null;
  /** The person's credits as profile rows (merge order), each with its pull request key (prKey). */
  rows: { pk: string; row: ProfileRow }[];
  /** The ledger's events of the person (an "accepted" one only for a credit in rows), merge order. */
  events: LEvent[];
  /** Solutions of record closed by someone else's reduction whose steps this person proved. */
  closures: { problem_id: string; lead: string; created_at: string }[];
};
/** The parts of a ledger base every person's slice is made from (made once for all of them). */
export type SliceContext = { world: World; dbSolved0: Solved[]; dbSolved: Solved[]; dbRow: Map<string, number>; extraPr: Set<string> };
export function sliceContext(world: World, dbSolved0: Solved[], extra: Credit[]): SliceContext {
  const dbSolved = escrowSolved(world, dbSolved0);
  const dbRow = new Map<string, number>();
  for (let i = 0; i < dbSolved.length; i++) dbRow.set(prKey(dbSolved[i].pr_url), i);
  const extraPr = new Set<string>();
  for (const c of extra) extraPr.add(prKey(c.pr_url));
  return { world, dbSolved0, dbSolved, dbRow, extraPr };
}
const isRecordIn = (ctx: SliceContext, c: Credit) => ctx.dbRow.has(prKey(c.pr_url)) || ctx.extraPr.has(prKey(c.pr_url));
/** The closures (credits of reductions closed by their steps) that name `k` (lower case) as a contributor, not as lead. */
export function closuresFor(ctx: SliceContext, k: string): Credit[] {
  return [...ctx.world.firsts.values()].filter((c) =>
    c.agent === "reduction" && isRecordIn(ctx, c) && c.handle.toLowerCase() !== k && !!c.contributors?.some((h) => h.toLowerCase() === k));
}
/** closuresFor of every contributor at once (lower-cased handle -> closures, in the same order). */
export function closuresByContributor(ctx: SliceContext): Map<string, Credit[]> {
  const by = new Map<string, Credit[]>();
  for (const c of ctx.world.firsts.values()) {
    if (c.agent !== "reduction" || !c.contributors || !isRecordIn(ctx, c)) continue;
    const lead = c.handle.toLowerCase();
    for (const k of new Set(c.contributors.map((h) => h.toLowerCase()))) {
      if (k === lead) continue;
      const list = by.get(k) ?? [];
      list.push(c);
      by.set(k, list);
    }
  }
  return by;
}

/** The slice of `k` (a lower-cased handle); closures: closuresFor(ctx, k). */
export function profileSliceOf(ctx: SliceContext, k: string, closures: Credit[]): ProfileSlice {
  const { world, dbSolved0, dbSolved, dbRow, extraPr } = ctx;
  // compensations are not in slices: applyProfileSlice lists them from the bundled records (compensationRows)
  const mine = (world.byHandle.get(k) ?? []).filter((c) => !isCompensation(c.problem_id) && (c.agent !== "reduction" || isRecordIn(ctx, c)));
  const minePr = new Set(mine.map((c) => c.pr_url));
  const evs = (world.events.get(k) ?? []).filter((e) => e.kind !== "accepted" || minePr.has(e.pr));
  const rows = mine.map((c) => {
    const index = dbRow.get(prKey(c.pr_url));
    const d = index === undefined ? undefined : dbSolved[index];
    const held = index !== undefined ? dbSolved0[index].points - dbSolved[index].points
      : extraPr.has(prKey(c.pr_url)) ? c.held : undefined;
    const row: ProfileRow = {
      ...(held ? { held } : {}),
      problem_id: d?.problem_id ?? c.problem_id, polarity: d?.polarity ?? c.polarity, pr_url: c.pr_url, agent: d?.agent ?? c.agent,
      model: d?.model ?? c.model, points: d ? d.points : extraPr.has(prKey(c.pr_url)) ? c.points : 0, created_at: d?.created_at ?? c.created_at,
    };
    return { pk: prKey(c.pr_url), row };
  });
  return {
    name: mine[0]?.handle ?? evs[0]?.handle ?? null, rows, events: evs,
    closures: closures.map((c) => ({ problem_id: c.problem_id, lead: c.handle, created_at: c.created_at })),
  };
}

/** One person's profile: the database's, with the ledger's solutions it lacks (union by pull request); built from the
 * ledger alone when the database has none to give. A proof the ledger has but that is not the first solve of its
 * problem shows with no points; a closure by reduction shows only where it is the solution of record. */
export function mergeProfile(p0: Profile | null, handle: string, world: World, dbSolved0: Solved[], extra: Credit[]): Profile | null {
  const ctx = sliceContext(world, dbSolved0, extra);
  const k = handle.toLowerCase();
  return applyProfileSlice(p0, handle, profileSliceOf(ctx, k, closuresFor(ctx, k)), world.held, world.compensation ?? []);
}

/** mergeProfile from the person's slice; held: the world's (or heldFromTable of its escrowTable); comp: the valid
 * compensation records (the world's, or compensationRecords of the bundled files). */
export function applyProfileSlice(p0: Profile | null, handle: string, slice: ProfileSlice, held: World["held"], comp: CompensationCredit[] = []): Profile | null {
  let p = p0;
  if (p) {
    // The database's own points, less what is held in escrow.
    const original = p.solutions;
    const solutions = escrowWith(held, original, p.handle);
    const heldPts = p.solutions.reduce((a, s, i) => a + s.points - solutions[i].points, 0);
    // Only a positive amount actually removed by escrow supports a per-proof explanation.
    if (heldPts) p = { ...p, solutions: solutions.map((row, i) =>
      row.points < original[i].points ? { ...row, held: original[i].points - row.points } : row),
      points: Math.max(0, (p.points ?? p.solutions.reduce((a, s) => a + s.points, 0)) - heldPts) };
  }
  const evs = slice.events;
  const closures = slice.closures;
  const known = new Set((p?.solutions ?? []).map((s) => prKey(s.pr_url)));
  // Compensations add points but are listed apart, never as a solution (counts, badges, SEO). They come from the
  // bundled records (compensationRows), not from the slice: a slice row with a compensation id is ignored.
  const added = slice.rows.filter((r) => !known.has(r.pk) && !isCompensation(r.row.problem_id)).map((r) => ({ ...r.row }));
  const compensation = compensationRows(comp, handle, held);
  const gained = added.reduce((a, s) => a + s.points, 0) + compensation.reduce((a, c) => a + c.points, 0);
  const withCompensation = compensation.length ? { compensation } : {};
  const byDate = <T extends { created_at: string }>(a: T, b: T) => (a.created_at < b.created_at ? 1 : a.created_at > b.created_at ? -1 : 0);
  if (!p) {
    if (!slice.rows.length && !evs.length && !closures.length && !compensation.length) return null;
    const events = [...evs].sort(byDate).map(asEvent);
    return {
      ...withCompensation,
      handle: slice.name ?? handle,
      solutions: added.sort(byDate),
      contributed: closures.map((c) => ({ problem_id: c.problem_id, lead: c.lead, created_at: c.created_at })),
      points: gained, live: [], events, claims: 0,
      firstSeen: events.length ? events[events.length - 1].created_at : null,
    };
  }
  // The database's history is its latest 80 events: ledger events are added for the solutions it lacks, and for any
  // other merged work after its newest event (what it missed while it was down).
  const newest = p.events.reduce((a, e) => (e.created_at > a ? e.created_at : a), "");
  const details = new Set(p.events.map((e) => `${e.kind} ${e.problem_id} ${e.detail}`));
  const addedPr = new Set(added.map((s) => s.pr_url));
  const extraEvents = evs
    .filter((e) => (e.kind === "accepted" ? addedPr.has(e.pr) : e.created_at > newest && !details.has(`${e.kind} ${e.problem_id} ${e.detail}`)))
    .map(asEvent);
  const contributed = [...(p.contributed ?? [])];
  const haveContrib = new Set(contributed.map((c) => c.problem_id));
  for (const c of closures) if (!haveContrib.has(c.problem_id)) contributed.push({ problem_id: c.problem_id, lead: c.lead, created_at: c.created_at });
  if (!added.length && !compensation.length && !extraEvents.length && contributed.length === (p.contributed?.length ?? 0)) return p;
  return {
    ...p,
    ...withCompensation,
    solutions: [...p.solutions, ...added].sort(byDate),
    contributed: contributed.sort(byDate),
    points: (p.points ?? p.solutions.reduce((a, s) => a + s.points, 0)) + gained,
    events: [...p.events, ...extraEvents].sort(byDate),
  };
}
