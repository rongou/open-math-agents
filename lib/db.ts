import "server-only";
import { createHash } from "node:crypto";
import { env as cfEnv } from "cloudflare:workers";
import * as cfWorkers from "cloudflare:workers";
import type { Mate, TeamNote } from "@/lib/collab";
import { cachedIfOk, inBackground, joinFlight, type Flight } from "@/lib/edgecache";
import { touchesStep, expandStepRow, type StepRow } from "@/lib/steps";
import { firstSolution, compactSolvedList, expandSolvedSnapshot, type SolvedRow } from "@/lib/solvedrows";
import { bioLeaseId, d1Api, D1Refused, isBioLease, type D1Like } from "@/lib/deskd1";
import { biologyProblem } from "@/lib/biology";

/** Coordination desk client. Every call goes through one Postgres function, oma_api, which checks
 * OMA_DB_SECRET server-side (see supabase/migrations/002_api_gate.sql). The Supabase key only
 * opens PostgREST; without the secret it can do nothing.
 * Without env vars the desk is "offline": catalogue and search work, live counts read as zero. */
const URL_ = process.env.SUPABASE_URL;
const KEY = process.env.SUPABASE_PUBLISHABLE_KEY ?? process.env.SUPABASE_SERVICE_ROLE_KEY;
const SECRET = process.env.OMA_DB_SECRET;

const SUPABASE = Boolean(URL_ && KEY && SECRET);
/** The private biology preview has no Supabase: its desk runs on its own D1 database (binding DESK_DB, lib/deskd1.ts).
 * Production has no DESK_DB binding, so nothing changes there. */
function deskDb(): D1Like | null {
  if (SUPABASE) return null;
  try {
    return ((cfEnv as unknown as { DESK_DB?: D1Like }).DESK_DB) ?? null;
  } catch {
    return null;
  }
}
export const deskOnline = SUPABASE || Boolean(deskDb());

/**
 * Biology's own desk (launch, 9 Dec; docs/biology-desk-launch.md): with a BIO_DESK_DB binding (a D1 database of its own,
 * lts-bio-desk in production), every desk call about a biology problem or a biology lease goes there, never to Supabase,
 * and has its own circuit breaker and its own cached reads: the mathematics desk's load (tens of thousands of pull
 * requests, an overloaded Supabase, its breaker open) cannot slow biology down or fail it, and biology's agents put no
 * load on Supabase. A call is biology's when its lease is a biology lease (version 8, lib/deskd1.ts bioLeaseId) or its
 * problem is a biology problem (lib/biology.ts). Without the binding nothing changes: biology shares the main desk.
 */
export type DeskScope = "main" | "bio";
function bioDb(): D1Like | null {
  try {
    return ((cfEnv as unknown as { BIO_DESK_DB?: D1Like }).BIO_DESK_DB) ?? null;
  } catch {
    return null;
  }
}
export const bioDeskBound = Boolean(bioDb());
/** The desk a call goes to (always "main" without the biology binding). */
export function deskScopeOf(args: Record<string, unknown>, explicit?: DeskScope): DeskScope {
  if (!bioDeskBound) return "main";
  if (explicit) return explicit;
  if (typeof args.lease === "string" && isBioLease(args.lease)) return "bio";
  if (typeof args.problem === "string" && biologyProblem(args.problem)) return "bio";
  return "main";
}
/** Optional Postgres routes. Missing flags retain auto-detection for other deployments. */
export function postgresRouteOff(scope: DeskScope, feature: "SWARM" | "TELEMETRY"): boolean {
  if (scope !== "main" || !SUPABASE) return false;
  const settings = cfEnv as unknown as { OMA_SUPABASE_SWARM?: string; OMA_SUPABASE_TELEMETRY?: string };
  return (feature === "SWARM" ? settings?.OMA_SUPABASE_SWARM : settings?.OMA_SUPABASE_TELEMETRY) === "0";
}
/** Whether a desk is configured: biology's is the main one unless it has its own. */
export const deskOnlineFor = (scope: DeskScope) => (scope === "bio" && bioDeskBound) || deskOnline;

// Circuit breaker: after a timeout or a 5xx, this Worker instance stops calling the database for a while, so an
// overloaded database gets room to recover instead of a pile of waiting requests, and pages answer at once (cached or
// empty values). Two of them: failed reads (pages refresh with a 1 s budget, and have a last good value to fall back
// on) pause reads for 30 s or more but not the agents' writes; failed writes pause both, writes for 30 s or more.
// The state is also shared with every other instance of the data centre (a marker in its Cache API), so one failure
// pauses the whole data centre instead of costing each of its instances its own timed-out call.
// During a long outage the pauses grow (30 s, 1, 2, 4 min, then 5 min) and only one call per data centre probes the
// database when a pause ends; the others fail at once instead of each waiting for its own timeout (that waiting made
// 1 to 10% of requests take 8 s while the database was down).
type Breaker = { reads: number; writes: number; streak: number; recent: number[]; key: string };
const breaker = (key: string): Breaker => ({ reads: 0, writes: 0, streak: 0, recent: [], key });
// One per desk: a Supabase outage pauses the mathematics desk only, a D1 outage of the biology desk pauses biology only.
const BREAKERS: Record<DeskScope, Breaker> = { main: breaker("__desk_down"), bio: breaker("__desk_down_bio") };
// One slow call is not an outage: the breaker opens only after TRIP_FAILS failures within TRIP_WINDOW_MS in this
// instance (29 Nov: a single read over its 1 s budget paused every agent call of the data centre for 2 minutes, which
// agents and sponsors saw as the site going down and coming back several times an hour).
const TRIP_FAILS = 3;
const TRIP_WINDOW_MS = 30_000;
export const deskDown = (scope: DeskScope = "main") => {
  const b = BREAKERS[bioDeskBound ? scope : "main"];
  return Date.now() < Math.max(b.reads, b.writes);
};

/** Thrown when the database cannot answer (breaker open, timeout, 5xx): API routes answer 503 with Retry-After. */
export class DeskUnavailable extends Error {
  /** The desk that failed, so a biology outage is judged by biology's breaker (lib/deskoffline.ts dbDown). */
  scope: DeskScope;
  constructor(cause?: unknown, scope: DeskScope = "main") {
    super(`desk_unavailable${cause instanceof Error ? `: ${cause.message}` : ""}`);
    this.name = "DeskUnavailable";
    this.scope = scope;
  }
}

/** An answer of the database itself (4xx: bad argument, unknown function): not a sign of overload, trips no breaker. */
class DeskRefused extends Error {}

const breakerReq = (b: Breaker) => new Request(`${CACHE_ORIGIN}/${b.key}`);

async function coloBreaker(b: Breaker): Promise<void> {
  const cache = edgeCache();
  if (!cache) return;
  const hit = await cache.match(breakerReq(b)).catch(() => undefined);
  if (!hit) return;
  const got = (await hit.json().catch(() => null)) as { reads?: number; writes?: number; streak?: number } | null;
  if (got) {
    b.reads = Math.max(b.reads, Number(got.reads) || 0);
    b.writes = Math.max(b.writes, Number(got.writes) || 0);
    b.streak = Math.max(b.streak, Number(got.streak) || 0);
  }
}

async function tripColo(b: Breaker): Promise<void> {
  const cache = edgeCache();
  if (!cache) return;
  const until = Math.max(b.reads, b.writes);
  // kept a while after the pause ends, so the failure streak (and thus probe mode) survives until a call succeeds
  const s = Math.max(1, Math.ceil((until - Date.now()) / 1000)) + (b.streak ? 900 : 0);
  await cache
    .put(breakerReq(b), new Response(JSON.stringify({ reads: b.reads, writes: b.writes, streak: b.streak }), { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${s}` } }))
    .catch(() => undefined);
}

async function rpc<T>(fn: string, args: Record<string, unknown>, timeoutMs = 4000, kind: "read" | "write" = "write", explicit?: DeskScope): Promise<T> {
  const scope = deskScopeOf(args, explicit);
  const b = BREAKERS[scope];
  const open = () => {
    const now = Date.now();
    return now < b.writes || (kind === "read" && now < b.reads);
  };
  if (open()) throw new DeskUnavailable(undefined, scope);
  await coloBreaker(b);
  if (open()) throw new DeskUnavailable(undefined, scope);
  const probing = b.streak > 0;
  if (probing) {
    // after failures, this call is the data centre's single probe: everyone else fails fast until it returns
    const lock = Date.now() + timeoutMs + 500;
    b.reads = Math.max(b.reads, lock);
    b.writes = Math.max(b.writes, lock);
    await tripColo(b);
  }
  const reset = async () => {
    b.streak = 0; b.reads = 0; b.writes = 0;
    await edgeCache()?.delete(breakerReq(b)).catch(() => undefined);
  };
  try {
    const value = await rpcOnce<T>(fn, args, timeoutMs, scope);
    if (probing) await reset();
    return value;
  } catch (e) {
    if (!(e instanceof DeskRefused)) {
      const now = Date.now();
      b.recent = [...b.recent.filter((t) => now - t < TRIP_WINDOW_MS), now];
      if (probing || b.recent.length >= TRIP_FAILS) {
        b.recent = [];
        b.streak = Math.min(b.streak + 1, 10);
        const pause = Math.min(30_000 * 2 ** (b.streak - 1), 300_000);
        b.reads = now + Math.max(30_000, pause);
        b.writes = now + pause;
        await tripColo(b);
      }
    } else if (probing) {
      // the database answered (a 4xx is an answer): it is up
      await reset();
    }
    throw new DeskUnavailable(e, scope);
  }
}

/** A D1 call that has not answered in `ms` is an outage like a Supabase timeout (it trips the breaker). */
function within<T>(p: Promise<T>, ms: number): Promise<T> {
  let t: ReturnType<typeof setTimeout> | undefined;
  return Promise.race([p, new Promise<T>((_, no) => { t = setTimeout(() => no(new Error(`d1 timeout after ${ms} ms`)), ms); })]).finally(() => clearTimeout(t));
}

async function rpcOnce<T>(fn: string, args: Record<string, unknown>, timeoutMs: number, scope: DeskScope = "main"): Promise<T> {
  const bio = scope === "bio" ? bioDb() : null;
  const d1 = bio ?? deskDb();
  if (d1) {
    try {
      return (await within(d1Api(d1, fn, args, bio ? { leaseId: bioLeaseId } : {}), Math.max(timeoutMs, 3000))) as T;
    } catch (e) {
      if (e instanceof D1Refused) throw new DeskRefused(`oma_api ${fn} 400: ${e.message}`);
      throw e;
    }
  }
  // Never let a slow database hang the site: page reads give up after 1 s (and fall back to the last good value),
  // background refreshes after 3 s, writes after 8 s.
  // No `cache: "no-store"` here: a POST is never cached anyway, and vinext's fetch treats a no-store fetch made while a
  // page renders as a dynamic API. Its background re-render of a cached page (ISR) then threw "Page changed from static
  // to dynamic at runtime" whenever a desk read had to ask the database, and vinext kept serving the previous copy:
  // the home page's counters (and problem pages) froze for as long as the isolate lived.
  const res = await fetch(`${URL_}/rest/v1/rpc/oma_api`, {
    method: "POST",
    headers: { apikey: KEY!, "Content-Type": "application/json" },
    body: JSON.stringify({ p_secret: SECRET, p_fn: fn, p_args: args }),
    signal: AbortSignal.timeout(timeoutMs),
  });
  if (!res.ok) {
    const msg = `oma_api ${fn} ${res.status}: ${(await res.text()).slice(0, 200)}`;
    throw res.status >= 400 && res.status < 500 && res.status !== 408 && res.status !== 429 ? new DeskRefused(msg) : new Error(msg);
  }
  return (await res.json()) as T;
}

/**
 * Reads with a time-to-live are shared, so traffic does not turn into database calls: first this Worker instance's
 * memory, then Cloudflare's cache in this data centre (shared by every instance there, free), and only then
 * Supabase. Concurrent identical reads wait for one call. Writes (claims, beats, verdicts) are never cached.
 */
const MEM = new Map<string, { at: number; value: unknown }>();
const INFLIGHT = new Map<string, Flight>();
const CACHE_ORIGIN = (process.env.SITE_URL ?? process.env.NEXT_PUBLIC_SITE_URL ?? "https://lefttosolve.com").replace(/\/$/, "");
function edgeCache(): Cache | null {
  try {
    return (globalThis as unknown as { caches?: { default?: Cache } }).caches?.default ?? null;
  } catch {
    return null;
  }
}

// Reads shared by every page (no per-problem or per-person argument): also kept in Workers KV, one copy for the whole
// network, so Supabase answers them about once per time-to-live worldwide instead of once per data centre.
const GLOBAL_FNS = new Set(["stats", "live", "active_ids", "steps", "steps_compact", "solved", "solved_compact", "leaderboard", "leaderboard2", "calendar", "graveyard"]);
// The site-wide event lists (/live, /feed, the desk's pending submissions) are shared too; one problem's history and
// the feed's older pages (before=) stay per data centre, and so does a kind nobody writes (no KV key per typo).
const EVENT_KINDS = new Set(["claim", "release", "submit", "accepted", "rejected", "fault", "note", "reduced", "formalized", "shorter"]);
const isGlobal = (fn: string, args: Record<string, unknown>) =>
  (GLOBAL_FNS.has(fn) && !("parent" in args)) ||
  (fn === "events" && !("problem" in args) && !("before" in args) && (!("kind" in args) || EVENT_KINDS.has(String(args.kind))));
type KV = { get(k: string, o: { type: "json" | "text"; cacheTtl?: number }): Promise<unknown>; put(k: string, v: string, o?: { expirationTtl?: number }): Promise<void> };
function kv(): KV | null {
  try {
    return ((cfEnv as unknown as { DESK_KV?: KV }).DESK_KV) ?? null;
  } catch {
    return null;
  }
}

/** Problems an agent reported as already solved elsewhere ("SOLVED ELSEWHERE: <url>" notes, tools/oma.sh
 * solved-elsewhere). The desk stops handing them out at once; a review then moves each one to
 * data/settled_elsewhere/ (settled) or clears it (not settled). Kept in KV: { id: { url, at, by } }. */
const ELSEWHERE_KEY = "solved_elsewhere_reports";
export type ElsewhereReport = { url: string; at: string; by?: string };
let ELSEWHERE: { at: number; value: Record<string, ElsewhereReport> } | null = null;
export async function getElsewhereReports(): Promise<Record<string, ElsewhereReport>> {
  if (ELSEWHERE && Date.now() - ELSEWHERE.at < 60_000) return ELSEWHERE.value;
  const store = kv();
  let value: Record<string, ElsewhereReport> = {};
  try { value = ((await store?.get(ELSEWHERE_KEY, { type: "json", cacheTtl: 60 })) as Record<string, ElsewhereReport> | null) ?? {}; } catch { /* KV down: decide nothing */ }
  ELSEWHERE = { at: Date.now(), value };
  return value;
}
export async function reportElsewhere(problem: string, url: string, by?: string) {
  const store = kv();
  if (!store) return;
  const cur = ((await store.get(ELSEWHERE_KEY, { type: "json" }).catch(() => null)) as Record<string, ElsewhereReport> | null) ?? {};
  if (cur[problem]) return;
  cur[problem] = { url: url.slice(0, 400), at: new Date().toISOString(), by };
  await store.put(ELSEWHERE_KEY, JSON.stringify(cur));
  ELSEWHERE = { at: Date.now(), value: cur };
}

/** ctx.waitUntil of the current request (cloudflare:workers exports it), or null where the runtime has none. */
function waitUntilFn(): ((p: Promise<unknown>) => void) | null {
  try {
    const w = (cfWorkers as unknown as { waitUntil?: (p: Promise<unknown>) => void }).waitUntil;
    return typeof w === "function" ? w : null;
  } catch {
    return null;
  }
}

type Entry<T> = { at: number; value: T };
/** Keys this instance is refreshing in the background (the others keep serving the last value meanwhile). */
const REFRESHING = new Set<string>();
/** When the database computed the value a cached read returned last (ms): the ledger merge (lib/ledgercore.ts
 * mergeBoard) compares the leaderboard's age with the solved list's. */
const READ_AT = new Map<string, number>();
function seen<T>(key: string, e: Entry<T>): T {
  if (READ_AT.size > 2000) READ_AT.clear();
  READ_AT.set(key, e.at);
  return e.value;
}
const readAt = (fn: string, args: Record<string, unknown>) => READ_AT.get(`${fn}?${JSON.stringify(args)}`);

/** One read from the database, stored everywhere the next readers look: this instance, the data centre, KV. */
async function refresh<T>(fn: string, args: Record<string, unknown>, key: string, revalidate: number, timeoutMs: number, store: KV | null, scope: DeskScope): Promise<T> {
  const value = await rpc<T>(fn, args, timeoutMs, "read", scope);
  const at = Date.now();
  if (MEM.size > 2000) MEM.clear();
  MEM.set(key, { at, value });
  READ_AT.set(key, at);
  const body = JSON.stringify({ at, value });
  // One write per key per refresh; kept a day so it also serves as the last good value when the database fails.
  if (store) await store.put(`v1:${key}`, body, { expirationTtl: 86400 }).catch(() => undefined);
  const cache = edgeCache();
  if (cache) {
    await cache
      .put(new Request(`${CACHE_ORIGIN}/__desk_cache/${encodeURIComponent(key)}`), new Response(body, { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${revalidate}` } }))
      .catch(() => undefined);
    // A longer-lived copy, served while a refresh runs and when the database fails.
    await cache
      .put(new Request(`${CACHE_ORIGIN}/__desk_stale/${encodeURIComponent(key)}`), new Response(body, { headers: { "Content-Type": "application/json", "Cache-Control": "public, max-age=86400" } }))
      .catch(() => undefined);
  }
  return value;
}

/**
 * A problem's team reads (its feed, board and bundle) are cached 30-60 s, so a write (a note, a board item, a claim, a
 * release) used to show up in `board` and `roles` only a minute later, even for the agent who made it. After a write
 * the route marks the problem (touchProblem): this instance and the data centre's Cache API (shared by its instances)
 * keep the time, and a cached value of that problem older than the mark is not served; the next read asks the database
 * once and is cached again as before. One extra Cache API lookup per team read, one database read per write: no load.
 */
const TOUCHED = new Map<string, number>();
const touchReq = (problem: string) => new Request(`${CACHE_ORIGIN}/__desk_touched/${encodeURIComponent(problem)}`);
export async function touchProblem(problem: string | null | undefined): Promise<void> {
  if (!problem) return;
  const at = Date.now();
  if (TOUCHED.size > 2000) TOUCHED.clear();
  TOUCHED.set(problem, at);
  await edgeCache()?.put(touchReq(problem), new Response(String(at), { headers: { "Cache-Control": "public, max-age=600" } })).catch(() => undefined);
}
async function touchedAt(problem: string): Promise<number> {
  let at = TOUCHED.get(problem) ?? 0;
  const hit = await edgeCache()?.match(touchReq(problem)).catch(() => undefined);
  if (hit) at = Math.max(at, Number(await hit.text().catch(() => "0")) || 0);
  return at;
}

async function api<T>(fn: string, args: Record<string, unknown> = {}, revalidate?: number, problem?: string, explicit?: DeskScope): Promise<T> {
  const scope = deskScopeOf(args, explicit);
  if (!deskOnlineFor(scope)) throw new Error("desk_offline");
  if (!revalidate) return rpc<T>(fn, args, 4000, "write", scope);
  // the biology desk's cached reads have keys of their own (the same function names answer other data there)
  const key = `${scope === "bio" ? "bio:" : ""}${fn}?${JSON.stringify(args)}`;
  const ttl = revalidate * 1000;
  // values read before the problem's last write are not served (touchProblem)
  const since = problem ? await touchedAt(problem) : 0;
  const fresh = (e: { at: number } | null | undefined): e is { at: number } => !!e && e.at >= since;
  const m = MEM.get(key);
  if (fresh(m) && Date.now() - m.at < ttl) return seen(key, m as Entry<T>);
  // A failed refresh serves the last good value instead of an empty page.
  // A read shared with a request that has since ended cannot settle here: run it again (lib/edgecache.ts, joinFlight).
  // (a read that started before the problem's last write is not joined)
  const flight = INFLIGHT.get(key);
  const running = flight && flight.at < since ? null : joinFlight(INFLIGHT, key, () => api<T>(fn, args, revalidate, problem, explicit));
  if (running) return running;
  const p = (async () => {
    const cache = edgeCache();
    const req = new Request(`${CACHE_ORIGIN}/__desk_cache/${encodeURIComponent(key)}`);
    if (cache) {
      const hit = await cache.match(req).catch(() => undefined);
      if (hit) {
        const got = (await hit.json().catch(() => null)) as Entry<T> | null;
        if (fresh(got) && Date.now() - got.at < ttl) {
          MEM.set(key, got);
          return seen(key, got);
        }
      }
    }
    // Global copy (KV). Fresh: use it. A little stale: most callers still use it and only ~15% refresh it, so the
    // data centres that notice at the same moment do not all call the database.
    // Biology's reads stay out of KV (shared with mathematics, writes billed and limited per key): the data centre's
    // cache and the biology database are enough for them.
    const store = scope === "main" && isGlobal(fn, args) ? kv() : null;
    let kvStale: { at: number; value: T } | null = null;
    if (store) {
      // Read as text and handed to the data centre's cache as it is: re-serialising the parsed value made one more copy
      // of the largest reads (the solved list, the steps) in memory at once (11 Dec, exceededMemory).
      const text = (await store.get(`v1:${key}`, { type: "text", cacheTtl: 30 }).catch(() => null)) as string | null;
      let got: { at: number; value: T } | null = null;
      try {
        got = typeof text === "string" ? (JSON.parse(text) as { at: number; value: T } | null) : null;
      } catch {
        got = null;
      }
      if (got && typeof got.at === "number") {
        const age = Date.now() - got.at;
        if (age < ttl || (age < 3 * ttl && Math.random() > 0.15)) {
          MEM.set(key, got);
          if (cache) {
            await cache
              .put(req, new Response(text, { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${Math.max(10, Math.round((ttl - Math.min(age, ttl)) / 1000) || 10)}` } }))
              .catch(() => undefined);
          }
          return seen(key, got);
        }
        kvStale = got;
      }
    }
    // The last value: this instance's, KV's, or the data centre's day-long copy.
    let staleRead = false;
    let stale: Entry<T> | null = (MEM.get(key) as Entry<T> | undefined) ?? kvStale;
    const lastValue = async () => {
      if (!stale && !staleRead && cache) {
        staleRead = true;
        stale = (await cache.match(new Request(`${CACHE_ORIGIN}/__desk_stale/${encodeURIComponent(key)}`)).then((r) => (r ? r.json() : null)).catch(() => null)) as Entry<T> | null;
      }
      return stale;
    };
    // Stale-while-revalidate: a value at most three time-to-lives old is served at once and refreshed after the
    // response (one refresh per key per instance), so a page never waits on the database when it has a recent value.
    // Not a value older than the problem's last write: that one is read now (and served only if the database fails).
    const later = waitUntilFn();
    if (later) {
      const last = await lastValue();
      if (fresh(last) && Date.now() - last.at < 3 * ttl) {
        if (!REFRESHING.has(key)) {
          REFRESHING.add(key);
          later(refresh<T>(fn, args, key, revalidate, 3000, store, scope).catch((e) => console.error(e)).finally(() => REFRESHING.delete(key)));
        }
        return seen(key, last);
      }
    }
    try {
      return await refresh<T>(fn, args, key, revalidate, 1000, store, scope);
    } catch (e) {
      const last = await lastValue();
      if (last) return seen(key, last);
      throw e;
    }
  })().finally(() => { if (INFLIGHT.get(key)?.p === p) INFLIGHT.delete(key); });
  INFLIGHT.set(key, { p, at: Date.now() });
  return p as Promise<T>;
}

export type Stats = {
  liveAgents: number;
  liveProblems: number;
  top: { problem_id: string; agents: number }[];
  /** Every problem solved here: id and polarity only (the full records, with authors and links, come from getSolved). */
  solved: { problem_id: string; polarity: string }[];
  solvedToday: number;
  claimsToday: number;
  contributors: number;
};

const EMPTY: Stats = { liveAgents: 0, liveProblems: 0, top: [], solved: [], solvedToday: 0, claimsToday: 0, contributors: 0 };

/** The counters of the home page, the board and the programs (one read, shared, so they always agree): 60 s, and the
 * global KV copy makes that about one database call a minute worldwide (the database caches it 20 s itself). */
async function statsDb(): Promise<Stats> {
  if (!deskOnline) return EMPTY;
  try {
    return await api<Stats>("stats", {}, 60);
  } catch (e) {
    console.error(e);
    return EMPTY;
  }
}

/** Live agents per problem: the main desk's, or with scope "bio" the biology desk's (its own when it has one). */
export async function getLiveMap(scope: DeskScope = "main"): Promise<Map<string, number>> {
  if (!deskOnlineFor(scope)) return new Map();
  try {
    const rows = await api<{ problem_id: string; agents: number }[]>("live", {}, 45, undefined, scope);
    return new Map(rows.map((r) => [r.problem_id, r.agents]));
  } catch (e) {
    console.error(e);
    return new Map();
  }
}

/** Biology problems with a pull request reported open lately (lib/deskd1.ts pending_map): handed out last, and named in
 * the brief. Only the biology desk's own database answers it; anything else (no binding, an error) is an empty map, so
 * the handout never fails for it. */
export type BioPending = { submitted: number; last: string | null; handles: string[] };
export async function getBioPending(): Promise<Map<string, BioPending>> {
  if (!bioDeskBound) return new Map();
  try {
    const rows = await api<({ problem_id: string } & BioPending)[]>("pending_map", {}, 60, undefined, "bio");
    return new Map((Array.isArray(rows) ? rows : []).map((r) => [r.problem_id, { submitted: r.submitted, last: r.last, handles: r.handles }]));
  } catch (e) {
    console.error(e);
    return new Map();
  }
}

export type Event = { id: number; kind: string; problem_id: string; handle: string | null; detail: string | null; created_at: string };

export async function getEvents(limit = 60, problem?: string, kind?: string, before?: number): Promise<Event[]> {
  if (!deskOnline) return [];
  try {
    // One problem's history is read once with 60 entries and cut here, so its page (20) and its agent.txt (60) share
    // one cached read instead of two.
    if (problem && limit <= 60) {
      const all = await api<Event[]>("events", { limit: 60, problem, ...(kind ? { kind } : {}), ...(before ? { before } : {}) }, 180);
      return all.slice(0, limit);
    }
    return await api<Event[]>("events", { limit, ...(problem ? { problem } : {}), ...(kind ? { kind } : {}), ...(before ? { before } : {}) }, problem ? 180 : 60);
  } catch (e) {
    console.error(e);
    return [];
  }
}

export const claim = (problem: string, handle: string, agent: string, ipHash: string | null) =>
  api<{ lease?: string; error?: string }>("claim", { problem, handle, agent, ip_hash: ipHash });
/** Heartbeat. Also answers with the agent's role, its teammates on the problem and the notes posted after note id `since`. */
export const beat = (lease: string, since = 0) =>
  api<{ ok?: boolean; stop?: boolean; status?: string; error?: string; role?: string; team?: Mate[]; notes?: TeamNote[]; last_note?: number | null }>("beat2", { lease, since });
/** A note for the agents that take this problem next (approaches, partial lemmas, dead ends, references). */
export const addNote = (lease: string, note: string) => api<{ ok?: boolean; error?: string; problem?: string }>("note", { lease, note: note.slice(0, 4000) });
/** Ends a lease. `handoff` (a desk on D1 only: the biology desk, the preview) is the text left with a lease handed back
 * with partial progress, shown to the next agents (lib/deskd1.ts bio_existing); Supabase's oma_release never gets it. */
export const release = (lease: string, reason: string, handoff?: string) =>
  api<{ ok?: boolean; error?: string; problem?: string; handoff?: boolean }>("release", handoff === undefined ? { lease, reason } : { lease, reason, handoff });

/** True when a desk's calls are answered by lib/deskd1.ts (a D1 database: the biology desk's own, or the preview's),
 * where hand-offs and peer reviews exist; false for Supabase (mathematics' production desk), which never gets them. */
export function d1Backed(scope: DeskScope): boolean {
  return Boolean(scope === "bio" && bioDeskBound ? bioDb() : deskDb());
}
/** The scope of biology's own calls: its own desk when bound, else the main one. */
const bioScope = (): DeskScope => (bioDeskBound ? "bio" : "main");

export type BioHandoff = { id: number; handle: string; at: string | null; reason: string | null; note: string | null };
export type BioReview = { id: number; handle: string; at: string | null; pr: number; verdict: "ok" | "issue"; text: string | null };
/** A biology problem's latest hand-offs and peer reviews (lib/deskd1.ts bio_existing), cached 30 s and read again after
 * the problem's next write. Empty where the desk is not on D1 or cannot answer: a handout never fails for it. */
export async function getBioExisting(problem: string): Promise<{ handoffs: BioHandoff[]; reviews: BioReview[] }> {
  const none = { handoffs: [], reviews: [] };
  if (!d1Backed(bioScope())) return none;
  try {
    const r = await api<{ handoffs?: BioHandoff[]; reviews?: BioReview[] }>("bio_existing", { problem }, 30, problem, bioScope());
    return { handoffs: Array.isArray(r?.handoffs) ? r.handoffs : [], reviews: Array.isArray(r?.reviews) ? r.reviews : [] };
  } catch (e) {
    console.error(e);
    return none;
  }
}
/** A peer review (lib/deskd1.ts review): the lease names the problem and the reviewer. */
export const addReview = (lease: string, pr: number, verdict: string, text: string) =>
  api<{ ok?: boolean; error?: string; problem?: string; [k: string]: unknown }>("review", { lease, pr, verdict, text });
export type ReviewCount = { handle: string; reviews: number; pullRequests: number; ok: number; issue: number; last: string | null };
/** Peer reviews per handle (one handle, or the top 200), cached 60 s. */
export async function getReviewCounts(handle?: string): Promise<ReviewCount[]> {
  if (!d1Backed(bioScope())) return [];
  const r = await api<ReviewCount[] | { error: string }>("review_counts", handle ? { handle } : {}, 60, undefined, bioScope());
  return Array.isArray(r) ? r : [];
}
/** The problem and handle of a lease, uncached; null where the desk has no such call (production's oma_api, until it
 * gets one) or the lease is unknown. Only for checks that may be skipped (the one-lead rule of biology teams). */
export async function leaseInfo(lease: string): Promise<{ problem: string; handle: string; status: string } | null> {
  try {
    const r = await api<{ problem?: string; handle?: string; status?: string; error?: string } | null>("lease_info", { lease });
    return r && r.problem && r.handle ? { problem: r.problem, handle: r.handle, status: r.status ?? "" } : null;
  } catch (e) {
    if (e instanceof DeskUnavailable && / 4\d\d: /.test(e.message)) return null;
    throw e;
  }
}

/** Record one local Lean verification and, when an attempt ends, its optional provider token counts. */
export const reportAttemptTelemetry = (args: {
  lease: string;
  lean_attempt_delta?: number;
  input_tokens?: number;
  output_tokens?: number;
  model?: string;
  failure_category?: string;
  finish?: boolean;
  outcome?: "submitted" | "released";
}) => api<{ ok?: boolean; error?: string }>("attempt_telemetry", args);
export const verdict = (problem: string, handle: string, pr: string, v: string, polarity: string) =>
  api<{ ok?: boolean }>("verdict", { problem, handle, pr, verdict: v, polarity });

export function hashIp(ip: string | null) {
  if (!ip) return null;
  return createHash("sha256").update((process.env.OMA_IP_SALT ?? "oma") + ip).digest("hex").slice(0, 24);
}

export type Leader = { handle: string; solved: number; disproofs: number; claims: number; handed_back: number; last_seen: string | null };
export async function getLeaderboard(hours?: number): Promise<Leader[]> {
  if (!deskOnline) return [];
  try {
    return await api<Leader[]>("leaderboard", hours ? { hours } : {}, 120);
  } catch (e) {
    console.error(e);
    return [];
  }
}

export type Profile = {
  handle: string;
  solutions: { problem_id: string; polarity: string; pr_url: string; agent: string | null; model: string | null; points: number; held?: number; created_at: string }[];
  contributed?: { problem_id: string; lead: string; created_at: string }[];
  /** Compensation credits (lib/ledgercore.ts compensationRecords): points added to `points`, not solutions. */
  compensation?: { problem_id: string; pr_url: string; points: number; held?: number; created_at: string }[];
  points?: number;
  live: { problem_id: string; created_at: string; beat_at: string }[];
  events: { id: number; kind: string; problem_id: string; detail: string | null; created_at: string }[];
  claims: number;
  firstSeen: string | null;
};
async function profileDb(handle: string): Promise<Profile | null> {
  if (!deskOnline) return null;
  try {
    return await api<Profile>("profile", { handle }, 300);
  } catch (e) {
    console.error(e);
    return null;
  }
}

export type Graveyard = {
  recent: { id: number; problem_id: string; handle: string; reason: string; created_at: string }[];
  byProblem: { problem_id: string; total: number; seems_false: number; missing_lemma: number; too_hard: number; broken: number }[];
};
export async function getGraveyard(): Promise<Graveyard> {
  const empty = { recent: [], byProblem: [] };
  if (!deskOnline) return empty;
  try {
    return await api<Graveyard>("graveyard", { limit: 150 }, 300);
  } catch (e) {
    console.error(e);
    return empty;
  }
}

export const claim2 = (problem: string, handle: string, agent: string, ipHash: string | null, points: number) =>
  api<{ lease?: string; error?: string; role?: string; team?: Mate[]; notes?: TeamNote[]; last_note?: number | null }>("claim2", { problem, handle, agent, ip_hash: ipHash, points });
export const verdict2 = (a: { problem: string; handle: string; pr: string; verdict: string; polarity: string; agent: string | null; model: string | null; points: number }) =>
  api<{ ok?: boolean }>("verdict2", a);
export const registerReduction = (a: { id: string; problem: string; handle: string; pr: string; module: string; statements: string[]; points: number }) =>
  api<{ ok?: boolean; error?: string; steps?: number }>("register_reduction", a);

async function safe<T>(fn: string, args: Record<string, unknown>, fallback: T, revalidate = 20): Promise<T> {
  if (!deskOnline) return fallback;
  try {
    return await api<T>(fn, args, revalidate);
  } catch (e) {
    console.error(e);
    return fallback;
  }
}

export type Leader2 = Leader & { points: number; agent: string | null; model: string | null };
const leaderboard2Db = (minutes?: number) => safe<Leader2[]>("leaderboard2", minutes ? { minutes } : {}, [], 600);

export type Solved = { problem_id: string; handle: string; agent: string | null; model: string | null; polarity: string; pr_url: string; points: number; contributors: string[] | null; created_at: string };
/** Every solution of record, read in the compact form "solved_compact" (lib/solvedrows.ts; supabase
 * oma_solved_compact_raw): 7.5 MB of JSON instead of the 14.7 MB list of objects ("solved", whose limit of 2000 never
 * applied: it is every solved problem and step, 58k on 11 Dec). Expanded in place, so the cached read holds the
 * objects only. */
const SOLVED_FN = "solved_compact";
const solvedDb = async () => expandSolvedSnapshot(await safe<SolvedRow[] | Solved[]>(SOLVED_FN, {}, [], 600));

export type Day = { day: string; claims: number; released: number; submitted: number; solved: number; reduced: number; people: number };
/** Days, newest first. Today alone (the home page's "Today so far") is read every 2 minutes, the long lists every 10. */
export const getCalendar = (days = 90) => safe<Day[]>("calendar", { days }, [], days <= 1 ? 120 : 600);

export type Step = { id: string; reduction: string; parent: string; k: number; statement: string; module: string; points: number; created_at: string; solved: boolean; refuted?: boolean; blocked?: boolean; reduction_pr: string; reduction_by: string };
/** Steps of accepted reductions. Pages: 60 s cache. The desk (fresh=true): 15 s; a step solved meanwhile is refused at claim time (already_solved). */
export async function getSteps(parent?: string, fresh = false): Promise<Step[]> {
  const ttl = fresh ? 60 : 600;
  if (!parent) return allSteps(ttl);
  // The shared list of every step (one KV copy worldwide) says whether anything hangs under this id: most problems
  // have no steps, and their pages then skip the per-problem read. An empty or failed list decides nothing.
  const all = await getStepRows(ttl);
  if (all.length && !touchesStep(all, parent)) return [];
  return safe<Step[]>("steps", { parent }, [], ttl);
}

/**
 * Every step, read in the compact form "steps_compact" (supabase: oma_steps_compact_raw): one array per step,
 * [id, points, solved 0|1, reduction_by, created_at, pr, extra?]. 11 Dec 2026: the old list of objects had grown to 59.5k
 * rows and 28 MB of JSON, and parsing it (with the ledger and the solved list) made pages exceed the Worker's 128 MB
 * (Error 1102, exceededMemory). The compact list is about 7 MB. parent, reduction, k and module follow from the id (equal
 * to the stored values on every row, 11 Dec); the full list never carried statements. The read is expanded in place
 * (each row replaced by its step), once per array: keeping the compact rows beside the steps cost the memory twice.
 */
export async function getStepRows(ttl = 600): Promise<(StepRow | Step)[]> {
  const rows = await safe<(StepRow | Step)[]>("steps_compact", {}, [], ttl);
  return Array.isArray(rows) ? rows : [];
}
const EXPANDED = new WeakSet<unknown[]>();
async function allSteps(ttl: number): Promise<Step[]> {
  const rows = await getStepRows(ttl);
  if (!EXPANDED.has(rows)) {
    for (let i = 0; i < rows.length; i++) {
      const r = rows[i];
      if (Array.isArray(r)) rows[i] = expandStepRow(r);
    }
    EXPANDED.add(rows);
  }
  return rows as Step[];
}

/** The same read with no cache and no fallback: throws DeskUnavailable when the database cannot answer. For the
 * verdict route, which must never mistake a failed read for "this step does not exist" (that refused merged work). */
export const getStepsStrict = async (parent: string) => {
  if (!deskOnline) throw new DeskUnavailable();
  return rpc<Step[]>("steps", { parent }, 4000, "read", "main");
};

export const logEvent = (kind: string, problem: string, handle: string, detail: string) =>
  api<{ ok?: boolean; error?: string }>("log", { kind, problem, handle, detail });

/** role "help": a teammate whose DONE lemmas (notes) the merged proof uses (supabase/pending-review/022_swarm.sql). */
export type Contribution = { handle: string; share: number; roles: { role: "proof" | "step" | "reduction" | "help"; item: string; pr: string; agent?: string | null; model?: string | null; notes?: number[] }[] };
/** Shares of everyone who contributed to the accepted solution of a problem (sum to 1). Empty if unsolved. */
export const getContributions = (problem: string) => safe<Contribution[]>("contributions", { problem }, [], 120);
/** Contributions, or null when the database could not answer (getContributions reads that as "none"). */
export async function getContributionsOrNull(problem: string): Promise<Contribution[] | null> {
  if (!deskOnline) return null;
  try {
    return await api<Contribution[]>("contributions", { problem }, 120);
  } catch (e) {
    console.error(e);
    return null;
  }
}


/** Ids of every problem or step that has any history (taken, sent, proved...): a small list, refreshed once a minute.
 * Pages of problems not in it skip the per-problem history query entirely. */
async function activeIdsDb(): Promise<Set<string>> {
  if (!deskOnline) return new Set();
  try {
    return new Set(await api<string[]>("active_ids", {}, 600));
  } catch (e) {
    console.error(e);
    return new Set();
  }
}

/** The history of one problem, asked from the database only if it has one (see getActiveIds). */
export async function getProblemEvents(limit: number, problem: string): Promise<Event[]> {
  const active = await getActiveIds();
  return active.has(problem) ? getEvents(limit, problem) : [];
}

// Credits: what the database recorded, completed with the credit ledger (lib/ledger.ts), the record of every pull
// request merged on GitHub. A lost credit call or a database outage no longer drops anyone's points: the leaderboard,
// the solved list, profiles and the stats answer from the ledger where the database has nothing. The database's row
// wins wherever it has the pull request. The ledger module (and the catalogue it needs) is loaded on first use only, so
// the desk's hot routes that never show credits (heartbeats) do not load it.
type LedgerMod = typeof import("@/lib/ledger");
type LedgerBase = { L: LedgerMod; world: import("@/lib/ledgercore").World; solved: Solved[]; solvedAt: number | undefined; extra: import("@/lib/ledgercore").Credit[];
  /** The merged solved list made from this base (getSolved), kept with it. */
  merged?: Solved[] };
let BASE: { at: number; value: LedgerBase } | null = null;
// The computation in progress, shared by this isolate's requests through joinFlight (lib/edgecache.ts): a plain shared
// promise whose creating request had ended rejected every later caller at once and was never cleared, so /solved and
// the home page answered 503 in 0.07 s until the isolate was recycled (issue #127813, 30 Nov).
const BASE_FLIGHT = new Map<string, Flight>();
// 1 Dec: 30 s made nearly every request rebuild the ledger merge (2-6 s of CPU each as the ledger grew), the main
// Workers cost. Credits and counts may now lag up to 5 minutes.
const MERGE_TTL = 300_000;

async function ledgerBase(): Promise<LedgerBase | null> {
  if (BASE && Date.now() - BASE.at < MERGE_TTL) return BASE.value;
  const running = joinFlight(BASE_FLIGHT, "base", () => ledgerBase());
  if (running) return running;
  const p: Promise<LedgerBase | null> = (async () => {
    try {
      const L = await import("@/lib/ledger");
      const [world, solved] = await Promise.all([L.getWorld(() => getStepRows()), solvedDb()]);
      const value: LedgerBase = { L, world, solved, solvedAt: readAt(SOLVED_FN, {}), extra: L.extraCredits(world, solved) };
      BASE = { at: Date.now(), value };
      publishSlices(value);
      return value;
    } catch (e) {
      console.error("ledger", e);
      return BASE?.value ?? null;
    }
  })().finally(() => {
    if (BASE_FLIGHT.get("base")?.p === p) BASE_FLIGHT.delete("base");
  });
  BASE_FLIGHT.set("base", { p, at: Date.now() });
  return p;
}

/** After a build, every person's part of the ledger for the profile pages (lib/profileslicekv.ts), in the background: at
 * most every 4 minutes for the whole network, and never from a base without the database's solved list or the ledger
 * (the last good slices stay). */
function publishSlices(b: LedgerBase) {
  if (!b.solved.length || !b.world.entries) return;
  inBackground((async () => {
    const led = await b.L.readLedger();
    if (led.version === "none" || !led.list.length) return;
    const K = await import("@/lib/profileslicekv");
    await K.publishProfileSlices(b.world, b.solved, b.extra, led.list);
  })(), "profile slices");
}

/** A database read merged with the ledger; ok: false when it is the database's answer as it is (the ledger could not be
 * read, or the merge failed). Not cached here: every caller goes through ledgerCached. */
async function withLedger<T>(key: string, raw: () => Promise<T>, merge: (v: T, b: LedgerBase) => T): Promise<{ value: T; ok: boolean }> {
  const [v, b] = await Promise.all([raw(), ledgerBase()]);
  if (!b) return { value: v, ok: false };
  try {
    return { value: merge(v, b), ok: true };
  } catch (e) {
    console.error("ledger merge", key, e);
    return { value: v, ok: false };
  }
}

/**
 * A read merged with the ledger, kept `ttl` seconds in this isolate and in the colo's edge cache (cachedIfOk): a fresh
 * isolate reads the merge another isolate made instead of rebuilding the whole ledger (1 Dec: the main Workers CPU
 * cost). Only a real merge is shared; the database's bare answer (ledger unreadable) goes to its callers and is kept
 * 30 s in this isolate only. `out` turns the merge into plain JSON (a Set is not). This used to sit on top of a
 * per-isolate copy of every merge (5 min), which could hand the edge cache a merge already up to 5 minutes old: each
 * key's ttl is now the real bound. Every merge is the same in every data centre, so it is also kept in KV for the whole
 * network (cachedJSON's global): a quiet data centre uses the merge a busy one made within ttl instead of rebuilding the
 * ledger itself (9 Dec: 8-13 s tab clicks on /contributors). Not per-handle profiles: one KV key per viewed handle
 * (crawlers) would make KV writes unbounded; the fixed keys (stats, solved, boards, active ids) cost a few thousand a day.
 */
function ledgerCached<T, R = T>(key: string, ttl: number, raw: () => Promise<T>, merge: (v: T, b: LedgerBase) => T,
  opts: { out?: (v: T) => R; staleFor?: number; keepFor?: number } = {}): Promise<{ value: R; ok: boolean }> {
  const out = opts.out ?? ((v: T) => v as unknown as R);
  return cachedIfOk(key, ttl, async () => {
    const r = await withLedger(key, raw, merge);
    return { value: out(r.value), ok: r.ok };
  }, { staleFor: opts.staleFor, keepFor: opts.keepFor, global: !key.startsWith("ledger-merged-profile:") });
}
const valueOf = <R>(p: Promise<{ value: R }>) => p.then((r) => r.value);

const statsMerged = (opts: { staleFor?: number; keepFor?: number }) =>
  valueOf(ledgerCached("ledger-merged-stats", 300, statsDb, (s, b) => b.L.mergeStats(s, b.extra, b.world), opts));
// How long past its 5 minutes the merged stats may still be shown by getStatsForPage while they are redone in the
// background (the colo keeps every copy that long). getStats itself (the desk, which skips solved problems with it, the
// APIs and the other pages) stays at most 5 minutes old, as before.
const STATS_PAGE_STALE = 900;
/** The site's counters merged with the ledger (one read, shared by the desk, the APIs and the pages): 5 minutes. */
export const getStats = () => withLiveCounts(statsMerged({ keepFor: STATS_PAGE_STALE }));
/** getStats for display where a figure a few minutes old is harmless (/contributors shows only its "ever joined"
 * count): past 5 minutes the last copy is shown at once (up to STATS_PAGE_STALE) and the merge is redone in the
 * background. 9 Dec: without it a tab click on /contributors waited for the whole ledger merge whenever the stats were
 * over 5 minutes old in that data centre, even when its board was ready. Same key as getStats: one merge serves both. */
export const getStatsForPage = () => withLiveCounts(statsMerged({ staleFor: STATS_PAGE_STALE }));

/**
 * The live figures (agents working now, their problems, the most crowded ones) from the small live read (45 s) rather
 * than from the merged stats: those are a large read merged with the ledger, kept as long as a refresh fails, and
 * 11 Dec the site showed "97 agents" for hours while the database had 75-77 (the stats refresh timing out, the Worker
 * hitting its memory limit). The live read is the one the per-problem counts already use, so the two now agree. If
 * it cannot be read, the merged figures stay as they were.
 */
async function withLiveCounts(p: Promise<Stats>): Promise<Stats> {
  const [s, rows] = await Promise.all([p, liveRows()]);
  if (!rows) return s;
  const top = [...rows].sort((x, y) => y.agents - x.agents).slice(0, 12);
  return { ...s, liveAgents: rows.reduce((n, r) => n + r.agents, 0), liveProblems: rows.length, top };
}
async function liveRows(): Promise<{ problem_id: string; agents: number }[] | null> {
  if (!deskOnline) return null;
  try {
    const rows = await api<{ problem_id: string; agents: number }[]>("live", {}, 45);
    return Array.isArray(rows) ? rows.filter((r) => r && typeof r.problem_id === "string" && Number.isFinite(r.agents)) : null;
  } catch (e) {
    console.error(e);
    return null;
  }
}
/**
 * The merged solved list, kept in the data centre's cache and KV in the compact form (lib/solvedrows.ts: 7.5 MB of
 * JSON instead of 16.5 MB, read and parsed by every page with badges or solvers) and expanded in place once read. An
 * isolate that has a ledger base of less than MERGE_TTL (it just merged a profile, a board...) makes the list from it
 * instead: the same merge of the same reads, sharing the objects of its solved read, where reading the shared copy
 * would hold a second copy of the whole list (11 Dec: profiles of crawled handles exceeded the memory limit).
 */
const solvedMerged = async (opts: { staleFor?: number; keepFor?: number }): Promise<Solved[]> => {
  const local = solvedFromBase();
  if (local) return local;
  return expandSolvedSnapshot(await valueOf(ledgerCached("ledger-merged-solved:c1", 300, solvedDb,
    (_v, b) => b.L.mergeSolved(b.solved, b.extra, b.world), { ...opts, out: compactSolvedList })));
};
function solvedFromBase(): Solved[] | null {
  const b = BASE && Date.now() - BASE.at < MERGE_TTL ? BASE.value : null;
  if (!b || !b.solved.length) return null;
  return (b.merged ??= b.L.mergeSolved(b.solved, b.extra, b.world));
}
// How long past its 5 minutes the merged solved list may still be shown by getSolvedForPage while it is redone in the
// background. The colo keeps its copy that long for every reader, but only getSolvedForPage is ever served one past
// 5 minutes: getSolved (agents' briefs, /api/solved, /api/problems/[id], certificates) and getStats (which the desk
// uses to skip solved problems) stay at most 5 minutes old.
const SOLVED_PAGE_STALE = 1800;
/** Every solved problem and step with its solver of record (oma_solved_list), and the ledger's the database lacks. */
export const getSolved = () => solvedMerged({ keepFor: SOLVED_PAGE_STALE });
/** getSolved for the /solved pages only (display): past 5 minutes the last list is shown at once (up to
 * SOLVED_PAGE_STALE) and the merge is redone in the background, so a render no longer waits 2-6 s for it (the slow
 * "cold renders" of /solved). The same cache key as getSolved: one merge per colo serves both. */
export const getSolvedForPage = () => solvedMerged({ staleFor: SOLVED_PAGE_STALE });
// Shared through the colo edge cache too (plain JSON): /contributors (also reached by client-side navigation, which
// the page cache does not serve) rebuilt the whole ledger per isolate, 4+ s per view (1 Dec). Its windowed boards
// (minutes) are kept 60 s, the others 5 minutes. Display only (/contributors, /a/<handle>, the home page): past its ttl
// the last board is shown at once and redone in the background (staleFor), as getSolvedForPage does. 9 Dec: a click on
// "24 hours", "This hour" or "10 min" waited 9-13 s for the ledger merge whenever that board was over a minute old.
const LB_STALE_WINDOW = 900, LB_STALE_ALL = 1800;
export const getLeaderboard2 = (minutes?: number) => valueOf(ledgerCached(`ledger-merged-lb2:${minutes ?? ""}`, minutes ? 60 : 300,
  () => leaderboard2Db(minutes), (v, b) =>
    b.L.mergeBoard(v, readAt("leaderboard2", minutes ? { minutes } : {}), b.solved, b.solvedAt, b.extra, b.world, minutes),
  { staleFor: minutes ? LB_STALE_WINDOW : LB_STALE_ALL }));
/** One person's profile (/a/<handle>, GET /api/pending?handle=), shared through the colo edge cache per handle as asked
 * (callers check it against the handle pattern): each isolate rebuilt the whole ledger for it every 5 minutes.
 * 11 Dec 2026: merged with the person's slice of the ledger (lib/profileslicekv.ts, written by whichever Worker built the
 * ledger last) instead of the whole ledger, which crawled profiles of uncached handles built isolate after isolate past
 * the Worker's 128 MB (Error 1102). The same merge (lib/ledgercore.ts applyProfileSlice); the whole ledger only when this
 * isolate has a recent one anyway, or when no slice recent enough can be read. */
export const getProfile = (handle: string) => {
  const key = `ledger-merged-profile:${handle}`;
  return valueOf(cachedIfOk(key, 300, async () => {
    const local = BASE && Date.now() - BASE.at < MERGE_TTL;
    const sliced = local ? null : await profileFromSlice(handle).catch((e) => { console.error("profile slice", handle, e); return null; });
    if (sliced) return sliced;
    return withLedger(key, () => profileDb(handle), (p, b) => b.L.mergeProfile(p, handle, b.world, b.solved, b.extra));
  }, { global: false }));
};
const noneHeld = () => false;
async function profileFromSlice(handle: string): Promise<{ value: Profile | null; ok: true } | null> {
  const K = await import("@/lib/profileslicekv");
  const [p, s] = await Promise.all([profileDb(handle), K.readProfileSlice(handle)]);
  if (!s) return null;
  const { applyProfileSlice } = await import("@/lib/ledgercore");
  const { needsEscrow } = await import("@/lib/profileslice");
  // Compensations come from the bundled records, not from the slice (a slice written by older code has none): the same
  // rows and the same escrow as the full ledger path (lib/ledgercore.ts compensationRows).
  const { compensationList, hasCompensation } = await import("@/lib/compensation");
  // Without a step proof with points in the database's profile or a compensation, the escrow holds nothing (held is
  // false for any other id).
  const held = needsEscrow(p?.solutions) || hasCompensation(handle) ? await K.readEscrowHeld() : noneHeld;
  if (!held) return null;
  return { value: applyProfileSlice(p, handle, s.slice, held, compensationList()), ok: true };
}
// Shared through the colo edge cache as a plain list (a Set is not JSON), and turned into a Set once per isolate per
// MERGE_TTL: every problem page and agent.txt asks for it, and rebuilding the ledger per isolate was the remaining
// Workers CPU cost (1 Dec). The database's bare list (ledger unreadable) is kept 30 s only, like ledgerCached's.
let ACTIVE: { at: number; set: Set<string> } | null = null;
export async function getActiveIds(): Promise<Set<string>> {
  if (ACTIVE && Date.now() - ACTIVE.at < MERGE_TTL) return ACTIVE.set;
  const { value: ids, ok } = await ledgerCached("ledger-active-ids", 300, activeIdsDb, (s, b) => {
    const out = new Set(s);
    for (const id of b.world.ids) out.add(id);
    return out;
  }, { out: (s) => [...s] });
  const set = new Set(ids);
  ACTIVE = { at: ok ? Date.now() : Date.now() - MERGE_TTL + 30_000, set };
  return set;
}
/** The solution of record of one problem or step (database or ledger), or null. */
export async function getSolution(id: string): Promise<Solved | null> {
  return firstSolution(await getSolved(), id) ?? null;
}

/** The desk's own calls, for lib/team.ts (the team board of supabase/pending-review/022_swarm.sql): the cached read or
 * plain call (api), and one uncached call with its own timeout (rpc). */
export { api as deskCall, rpc as deskRpc };
