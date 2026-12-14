/**
 * Per-agent request limits of the biology desk (launch, 9 Dec): a looping or misconfigured agent is answered 429 by the
 * Worker before it reaches the biology database, so one agent cannot take the desk's capacity from the others.
 * Counted in the biology desk's own D1 database (BIO_DESK_DB, table bio_rate: one row per key and kind, a fixed window of
 * a minute, one upsert per request): D1 has one primary, so every Worker isolate and location sees the same count and a
 * burst spread over isolates is refused (an in-memory count alone never saw it, 9 Dec; Cloudflare's Rate Limiting
 * binding, tried first, let 60 beats in 45 s through: its counts are approximate). Without that database (biology off)
 * the Workers Rate Limiting bindings BIO_RL_* count instead. A per-isolate count (Throttle) stays in front of both. The
 * limiter fails open: no database or binding, an error or an answer slower than 500 ms lets the request through, so the
 * desk never goes down because of it. Never the mathematics databases. Far above what tools/oma.sh sends (a beat every
 * 7 minutes, a few notes and board writes an hour), so a normal agent never meets them. The database's own limits stay
 * as they were (10 live leases per handle, 30 claims a minute per address, 12 notes per lease).
 * No imports, so the routes and the unit tests (tests/deskthrottle.test.mjs) share one copy.
 */

export type Limit = { max: number; perMs: number };

/** Per minute: claims per handle, beats / notes / board writes / releases per lease. */
export const BIO_LIMITS: Record<"next" | "beat" | "note" | "board" | "release", Limit> = {
  next: { max: 20, perMs: 60_000 },
  beat: { max: 12, perMs: 60_000 },
  note: { max: 20, perMs: 60_000 },
  board: { max: 30, perMs: 60_000 },
  release: { max: 10, perMs: 60_000 },
};

/**
 * Per address, across every lease (round 3, 9 Dec): the limits above are per lease, and a lease id is chosen by the
 * caller, so a script sending a new random biology-shaped lease (version nibble 8) on every request met no limit, and
 * each request cost one D1 upsert and one new bio_rate row. Counted on the caller's address (clientIpOf) before the
 * lease, for every lease-keyed kind: far above what a person's whole fleet of agents sends (a beat per 7 minutes each).
 */
export const BIO_ADDR_LIMIT: Limit = { max: 120, perMs: 60_000 };

/** The counter key of an address: "addr:" and a 32-bit FNV-1a hash, so bio_rate never stores the address itself. */
export function addrKey(ip: string): string {
  let h = 0x811c9dc5;
  for (const c of ip.trim().toLowerCase()) h = Math.imul(h ^ c.charCodeAt(0), 0x01000193) >>> 0;
  return "addr:" + h.toString(16).padStart(8, "0");
}

/**
 * The body of `req` as text, reading at most `maxBytes` bytes (the rest is never read: the stream is cancelled). Desk
 * routes cut their bodies to 20,000 characters; `await req.text()` read a body of any size into memory first.
 */
export async function readCapped(req: { body: ReadableStream<Uint8Array> | null }, maxBytes: number): Promise<string> {
  if (!req.body) return "";
  const reader = req.body.getReader();
  const parts: Uint8Array[] = [];
  let got = 0;
  try {
    while (got < maxBytes) {
      const { done, value } = await reader.read();
      if (done || !value) break;
      const take = value.byteLength > maxBytes - got ? value.subarray(0, maxBytes - got) : value;
      parts.push(take);
      got += take.byteLength;
    }
  } finally {
    reader.cancel().catch(() => undefined);
  }
  const all = new Uint8Array(got);
  let off = 0;
  for (const p of parts) { all.set(p, off); off += p.byteLength; }
  return new TextDecoder("utf-8", { fatal: false }).decode(all).replace(/\uFFFD$/, "");
}

/** The Workers Rate Limiting binding of each kind (cloudflare.config.ts: simple.limit = BIO_LIMITS[kind].max, period 60). */
export const BIO_RL_BINDINGS: Record<keyof typeof BIO_LIMITS, string> = {
  next: "BIO_RL_NEXT",
  beat: "BIO_RL_BEAT",
  note: "BIO_RL_NOTE",
  board: "BIO_RL_BOARD",
  release: "BIO_RL_RELEASE",
};

/** The part of Cloudflare's rate limiting binding used here. */
export type RateLimiter = { limit(options: { key: string }): Promise<{ success: boolean }> };

/** The part of a D1 binding used here (BIO_DESK_DB). */
export type CounterDb = {
  prepare(sql: string): { bind(...v: unknown[]): { first<T = Record<string, unknown>>(): Promise<T | null>; run(): Promise<unknown> } };
};

/** The counter table, created on first use (IF NOT EXISTS): k = "<kind>:<key>", w = the window's start (ms), n = count. */
export const BIO_RATE_TABLE = "CREATE TABLE IF NOT EXISTS bio_rate (k TEXT PRIMARY KEY, w INTEGER NOT NULL, n INTEGER NOT NULL)";
const BIO_RATE_UPSERT =
  "INSERT INTO bio_rate (k, w, n) VALUES (?1, ?2, 1) ON CONFLICT(k) DO UPDATE SET " +
  "n = CASE WHEN bio_rate.w = excluded.w THEN bio_rate.n + 1 ELSE 1 END, w = excluded.w RETURNING n, w";

/**
 * Counts one request of `key` in `db` (fixed windows of `limit.perMs`): null when allowed, else the seconds until the
 * window ends. Throws on a database error (the caller fails open). Creates the table when it is missing; now and then
 * deletes rows of past windows.
 */
export async function takeDb(db: CounterDb, key: string, limit: Limit, now = Date.now()): Promise<number | null> {
  const w = now - (now % limit.perMs);
  let row: { n: number; w: number } | null;
  try {
    row = await db.prepare(BIO_RATE_UPSERT).bind(key, w).first<{ n: number; w: number }>();
  } catch (e) {
    if (!/no such table/i.test(String((e as Error)?.message ?? e))) throw e;
    await db.prepare(BIO_RATE_TABLE).bind().run();
    row = await db.prepare(BIO_RATE_UPSERT).bind(key, w).first<{ n: number; w: number }>();
  }
  if (Math.random() < 0.01) await db.prepare("DELETE FROM bio_rate WHERE w < ?1").bind(w - limit.perMs).run().catch(() => null);
  if (!row || Number(row.n) <= limit.max) return null;
  return Math.max(1, Math.ceil((w + limit.perMs - now) / 1000));
}

/** Sliding window counters, bounded in memory (the oldest keys go first past maxKeys). */
export class Throttle {
  private hits = new Map<string, number[]>();
  private maxKeys: number;
  constructor(maxKeys = 5000) {
    this.maxKeys = maxKeys;
  }

  /** Counts one request of `key`; null when allowed, else the seconds to wait. */
  take(key: string, limit: Limit, now = Date.now()): number | null {
    const from = now - limit.perMs;
    const list = (this.hits.get(key) ?? []).filter((t) => t > from);
    if (list.length >= limit.max) {
      this.hits.set(key, list);
      return Math.max(1, Math.ceil((list[0] + limit.perMs - now) / 1000));
    }
    list.push(now);
    this.hits.delete(key);
    this.hits.set(key, list);
    if (this.hits.size > this.maxKeys) {
      for (const k of this.hits.keys()) {
        this.hits.delete(k);
        if (this.hits.size <= this.maxKeys * 0.9) break;
      }
    }
    return null;
  }
}

/** `p`, or null after `ms` (a slow limiter must not slow the desk). */
async function within<T>(p: Promise<T>, ms: number): Promise<T | null> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    return await Promise.race([p, new Promise<null>((resolve) => { timer = setTimeout(() => resolve(null), ms); })]);
  } finally {
    if (timer) clearTimeout(timer);
  }
}

/**
 * Counts one request of `key` against `limit`: first in this isolate's memory (`local`), then in the biology desk's
 * database `db` when there is one, else with the rate limiting binding `limiter`. null when allowed, else the seconds to
 * wait. Fails open: nothing bound, an error or an answer slower than `timeoutMs` allows the request (when the database
 * fails, the binding still counts).
 */
export async function takeShared(
  limiter: RateLimiter | null | undefined,
  local: Throttle,
  key: string,
  limit: Limit,
  now = Date.now(),
  timeoutMs = 500,
  db: CounterDb | null = null,
): Promise<number | null> {
  const wait = local.take(key, limit, now);
  if (wait !== null) return wait;
  if (db && typeof db.prepare === "function") {
    try {
      const r = await within(takeDb(db, key, limit, now).then((v) => ({ v })), timeoutMs);
      if (r) return r.v;
    } catch {
      /* fall through to the binding */
    }
  }
  if (!limiter || typeof limiter.limit !== "function") return null;
  try {
    const res = await within(Promise.resolve().then(() => limiter.limit({ key })), timeoutMs);
    if (!res || res.success !== false) return null;
    return Math.max(1, Math.ceil(limit.perMs / 1000));
  } catch {
    return null;
  }
}

/** The 429 body (with Retry-After) a throttled request gets. */
export function throttled(what: string, retryAfter: number, limit: Limit) {
  return {
    error: "rate_limited",
    limit: `${limit.max} ${what} per ${Math.round(limit.perMs / 1000)} s`,
    retry_after: retryAfter,
    hint: `Too many ${what} requests from this agent: wait ${retryAfter} s. tools/oma.sh beats every 7 minutes; poll the board at most once a minute.`,
  };
}

/**
 * The caller's address, for the desk's per-address claim limit (30 a minute, hashed). On Cloudflare the client can send
 * its own X-Forwarded-For (Cloudflare appends to it), so its first entry is whatever the caller wrote: a new value per
 * request used to escape the limit. CF-Connecting-IP is set by Cloudflare itself; the old headers stay only as the
 * fallback where it is absent (local runs, tests). Takes the headers only, so the unit tests share this copy.
 */
export function clientIpOf(h: { get(name: string): string | null }): string | null {
  const cf = h.get("cf-connecting-ip")?.trim();
  if (cf) return cf;
  const xf = h.get("x-forwarded-for");
  return xf ? xf.split(",")[0].trim() : h.get("x-real-ip");
}
