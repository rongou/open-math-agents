import "server-only";
import { ledgerStepIndex } from "@/lib/steps";
import { env as cfEnv } from "cloudflare:workers";
import { getProblem } from "@/lib/catalog";
import { REPO } from "@/lib/site";
import { edgeCache, inBackground, joinFlight, jsonCacheRequest, type Flight } from "@/lib/edgecache";
import { computeWorld, ESCROW_FROM, LEDGER_SHARD, physicsCredits, sameEntry, upsertEntry, type Credit, type LedgerEntry, type PhysicsBaseline, type PhysicsRecord, type World } from "@/lib/ledgercore";
import physicsResults from "@/content/physics/results.json";
import physicsBaselines from "@/content/physics/baselines.json";
import { COMPENSATION_FILES } from "@/lib/compensation";

export * from "@/lib/ledgercore";

/**
 * The credit ledger in Workers KV (DESK_KV): one entry per merged pull request (lib/ledgercore.ts). Two families of
 * keys, sharded by pull request number (1000 per key, value {v, list}), each with a meta listing its shards and their
 * version, so a reader fetches again only the shards that changed:
 *  - live: "ledger:v1:s<k>" and "ledger:v1:meta", written only by this site (POST /api/ledger, from the merger);
 *  - backfill: "ledger:v1:b<k>" and "ledger:v1:bmeta", written only by a maintainer's import of
 *    tools/ledger_backfill.mjs (Cloudflare API), never by the site: the two never overwrite each other's writes
 *    (KV has no transactions, and an import racing the merger's posts on the same key lost entries).
 * The reader takes the union by pull request (upsertEntry: the earliest merge time seen).
 */
export const LEDGER_META = "ledger:v1:meta";
export const ledgerShardKey = (k: number) => `ledger:v1:s${k}`;
export const LEDGER_BACKFILL_META = "ledger:v1:bmeta";
const backfillShardKey = (k: number) => `ledger:v1:b${k}`;
export type LedgerMeta = { v: 1; shards: Record<string, { n: number; v: string }>; count: number; at: string };
type Shard = { v: string; list: LedgerEntry[] };
type KV = { get(k: string, o?: { type: "json" | "text"; cacheTtl?: number }): Promise<unknown>; put(k: string, v: string): Promise<void> };

function kv(): KV | null {
  try {
    return ((cfEnv as unknown as { DESK_KV?: KV }).DESK_KV) ?? null;
  } catch {
    return null;
  }
}

const SHARDS = new Map<string, Shard>();
/** The shards a meta lists, in order. */
const listedShards = (meta: LedgerMeta | null) =>
  Object.keys(meta?.shards ?? {}).map(Number).filter((k) => Number.isInteger(k) && k >= 0 && k <= 9999).sort((a, b) => a - b);
/** Every shard up to the highest one listed (the writer's repair of a meta that lost a shard to a concurrent write). */
const shardRange = (meta: LedgerMeta | null) => {
  const ks = listedShards(meta);
  return ks.length ? Array.from({ length: ks[ks.length - 1] + 1 }, (_, i) => i) : [];
};
/**
 * Shards a meta does not list, from 0 to the one after its highest: a shard written but not listed yet (write() puts
 * the shard, then the meta), or one whose listing a concurrent write lost (repaired at the next write). Most of them do
 * not exist at all (no pull request of that range was credited; 2 Dec: 18 of them, read on every refresh, 80-130k
 * not-found KV reads an hour), so they are looked for at most every PROBE_MS per family and isolate, not at every read.
 * One found is kept and counted like a listed one from then on.
 */
const unlistedShards = (meta: LedgerMeta | null) => {
  const ks = listedShards(meta);
  if (!ks.length) return [];
  const listed = new Set(ks);
  return Array.from({ length: Math.min(ks[ks.length - 1] + 1, 9999) + 1 }, (_, i) => i).filter((k) => !listed.has(k));
};
const PROBE_MS = 600_000;
const PROBED = new Map<string, number>();
type Ledger = { at: number; list: LedgerEntry[]; version: string; meta: LedgerMeta | null };
let LEDGER: Ledger | null = null;
// The read in progress, shared through joinFlight (lib/edgecache.ts): a read whose request has ended cannot settle for
// another request, and a plain shared promise then failed every later read of the isolate (see lib/db.ts BASE_FLIGHT).
const READING = new Map<string, Flight>();
const TTL = 60_000;

/**
 * A listed shard at a given version, also kept in the data centre's Cache API (shared by its isolates; not billed) under
 * a key naming that version: a shard's content never changes under a version (each write makes a new one), so a copy
 * is kept a day and never has to be invalidated. A fresh isolate read every shard from KV (~170 listed, 2 Dec: most of
 * the KV bill); it now reads the two metas and asks the cache for each shard, and only a shard the cache lacks is read
 * from KV (and stored for the next isolate). One entry per shard (~170 KB), never one large value: an isolate never
 * holds more than a few shards' text at once (SHARD_READS). Any cache error falls back to KV.
 */
const SHARD_CACHE_SECONDS = 86_400;
const SHARD_READS = 32;
// Cache writes in flight in this isolate: past this many, a shard is not stored (the next isolate that misses it does).
const MAX_PENDING_PUTS = 32;
let pendingPuts = 0;
const shardRequest = (shardKey: string, v: string) => jsonCacheRequest(`${shardKey}:${v}`);
const asShard = (x: unknown): Shard | null => {
  const sh = x as Shard | null;
  return sh && typeof sh.v === "string" && Array.isArray(sh.list) ? sh : null;
};

/** The shard from the data centre's cache if it holds it at version v, else null (also on any error). */
async function shardFromColo(shardKey: string, v: string): Promise<Shard | null> {
  const cache = edgeCache();
  if (!cache) return null;
  try {
    const hit = await cache.match(shardRequest(shardKey, v));
    if (!hit) return null;
    const sh = asShard(await hit.json());
    return sh?.v === v ? sh : null;
  } catch (e) {
    console.error("ledger shard cache read", e);
    return null;
  }
}

/** A listed shard: from the data centre's cache, else from KV; a KV copy at the version the meta lists is stored in the
 * cache for the next isolate (in the background). A copy older than the meta (another data centre's KV cache) is
 * kept in this isolate, asked again at the next read, and never stored. */
async function readListedShard(store: KV, shardKey: string, want: string): Promise<void> {
  const cached = await shardFromColo(shardKey, want);
  if (cached) {
    SHARDS.set(shardKey, cached);
    return;
  }
  const text = (await store.get(shardKey, { type: "text", cacheTtl: 60 })) as string | null;
  if (typeof text !== "string") return;
  const got = asShard(JSON.parse(text));
  if (!got) return;
  SHARDS.set(shardKey, got);
  const cache = edgeCache();
  if (cache && got.v === want && pendingPuts < MAX_PENDING_PUTS) {
    pendingPuts++;
    const put = (async () => cache.put(shardRequest(shardKey, want), new Response(text, { headers: {
      "Content-Type": "application/json", "Cache-Control": `public, max-age=${SHARD_CACHE_SECONDS}` } })))();
    inBackground(put.finally(() => { pendingPuts--; }), "ledger shard cache write");
  }
}

/** Runs fn on every item, at most `limit` at a time. */
async function eachLimited<T>(items: T[], limit: number, fn: (x: T) => Promise<void>): Promise<void> {
  let next = 0;
  const worker = async () => {
    while (next < items.length) await fn(items[next++]);
  };
  await Promise.all(Array.from({ length: Math.min(limit, items.length) }, worker));
}

/** One family's shards: a listed one is fetched again only when its meta lists a new version, the others only when
 * looked for (unlistedShards). */
async function readFamily(store: KV, metaKey: string, key: (k: number) => string): Promise<{ list: LedgerEntry[]; version: string; meta: LedgerMeta | null }> {
  const meta = (await store.get(metaKey, { type: "json", cacheTtl: 60 })) as LedgerMeta | null;
  const listed = listedShards(meta);
  const unlisted = unlistedShards(meta);
  const now = Date.now();
  const probe = now - (PROBED.get(metaKey) ?? -Infinity) >= PROBE_MS;
  const readShard = async (k: number) => {
    const got = (await store.get(key(k), { type: "json", cacheTtl: 60 })) as Shard | null;
    // A copy older than the meta (another data centre's cache): kept, and asked again at the next read.
    if (got && Array.isArray(got.list)) SHARDS.set(key(k), got);
  };
  const stale = listed.filter((k) => SHARDS.get(key(k))?.v !== meta?.shards?.[k]?.v);
  await Promise.all([
    eachLimited(stale, SHARD_READS, (k) => readListedShard(store, key(k), String(meta?.shards?.[k]?.v))),
    ...(probe ? unlisted.map(readShard) : []),
  ]);
  if (probe) PROBED.set(metaKey, now);
  const keys = [...listed, ...unlisted.filter((k) => SHARDS.has(key(k)))].sort((a, b) => a - b);
  return {
    list: keys.flatMap((k) => SHARDS.get(key(k))?.list ?? []),
    version: keys.map((k) => `${k}:${SHARDS.get(key(k))?.v ?? "-"}`).join(","),
    meta,
  };
}

/** Every entry, backfill and live merged by pull request (cached a minute per isolate; a failed read keeps the last). */
export function readLedger(): Promise<Ledger> {
  if (LEDGER && Date.now() - LEDGER.at < TTL) return Promise.resolve(LEDGER);
  const running = joinFlight(READING, "ledger", () => readLedger());
  if (running) return running;
  let run: Promise<Ledger> | undefined = undefined;
  run = (async (): Promise<Ledger> => {
    await Promise.resolve(); // READING is set before this body runs on
    try {
      const store = kv();
      if (!store) return (LEDGER = { at: Date.now(), list: [], version: "none", meta: null });
      const [bf, live] = await Promise.all([readFamily(store, LEDGER_BACKFILL_META, backfillShardKey), readFamily(store, LEDGER_META, ledgerShardKey)]);
      const byPr = new Map<number, LedgerEntry>();
      for (const e of bf.list) byPr.set(e.pr, e);
      for (const e of live.list) byPr.set(e.pr, upsertEntry(byPr.get(e.pr), e));
      return (LEDGER = { at: Date.now(), list: [...byPr.values()], version: `b${bf.version}|s${live.version}`, meta: live.meta });
    } catch (e) {
      console.error("ledger read", e);
      if (LEDGER) return (LEDGER = { ...LEDGER, at: Date.now() - TTL / 2 });
      return { at: 0, list: [], version: "none", meta: null };
    } finally {
      if (READING.get("ledger")?.p === run) READING.delete("ledger");
    }
  })();
  READING.set("ledger", { p: run, at: Date.now() });
  return run;
}

let WORLD: { key: string; at: number; world: World } | null = null;
// Physics credits: from content/physics/results.json and baselines.json, bundled at build time (written on main only;
// the hourly deploy publishes a new record), the same for every request of a build.
let PHYSICS: Credit[] | null = null;
const physics = () =>
  (PHYSICS ??= physicsCredits(
    (physicsResults as unknown as { results: PhysicsRecord[] }).results,
    (physicsBaselines as unknown as { baselines: Record<string, PhysicsBaseline> }).baselines,
    REPO,
  ));

// Compensation credits (lib/ledgercore.ts compensationRecords): the bundled files of lib/compensation.ts.
const COMPENSATION = COMPENSATION_FILES;

/** Credits computed from the ledger (lib/ledgercore.ts computeWorld), recomputed when the ledger changes. The
 * database's steps (a cached shared read) give the points of the steps it registered. */
export async function getWorld(dbSteps: () => Promise<Parameters<typeof ledgerStepIndex>[0]>): Promise<World> {
  const led = await readLedger();
  if (WORLD && WORLD.key === led.version && Date.now() - WORLD.at < 10 * TTL) return WORLD.world;
  const steps = ledgerStepIndex(await dbSteps().catch(() => []));
  const world = computeWorld(led.list, getProblem, steps, REPO, ESCROW_FROM, physics(), COMPENSATION);
  WORLD = { key: led.version, at: Date.now(), world };
  return world;
}

let WRITING: Promise<unknown> = Promise.resolve();

/** Upserts entries by pull request, one write per changed shard and one for the meta. Writes are serialised in this
 * isolate; the merger posts from one place every few minutes and posts its latest entries again, which repairs a
 * write lost to KV's eventual consistency. */
export function upsertLedger(entries: LedgerEntry[]): Promise<{ changed: number; total: number }> {
  const run = WRITING.then(() => write(entries));
  WRITING = run.catch(() => undefined);
  return run;
}

async function write(entries: LedgerEntry[]): Promise<{ changed: number; total: number }> {
  const store = kv();
  if (!store) throw new Error("kv_unavailable");
  const meta = ((await store.get(LEDGER_META, { type: "json" })) as LedgerMeta | null) ?? { v: 1, shards: {}, count: 0, at: "" };
  const groups = new Map<number, LedgerEntry[]>();
  for (const e of entries) {
    const k = Math.floor(e.pr / LEDGER_SHARD);
    groups.set(k, [...(groups.get(k) ?? []), e]);
  }
  let changed = 0;
  for (const [k, group] of groups) {
    const cur = (await store.get(ledgerShardKey(k), { type: "json" })) as Shard | null;
    const byPr = new Map((cur?.list ?? []).map((e) => [e.pr, e]));
    let n = 0;
    for (const e of group) {
      const old = byPr.get(e.pr);
      const next = upsertEntry(old, e);
      if (!old || !sameEntry(old, next)) { byPr.set(e.pr, next); n++; }
    }
    if (!n) continue;
    const v = `${Date.now().toString(36)}${Math.random().toString(36).slice(2, 6)}`;
    const list = [...byPr.values()].sort((a, b) => a.pr - b.pr);
    await store.put(ledgerShardKey(k), JSON.stringify({ v, list }));
    meta.shards[String(k)] = { n: list.length, v };
    SHARDS.set(ledgerShardKey(k), { v, list });
    changed += n;
  }
  if (changed) {
    // Repair a meta that lost a shard to a concurrent write: list every shard below the highest one again.
    for (const k of shardRange(meta)) {
      if (meta.shards[String(k)]) continue;
      const got = (await store.get(ledgerShardKey(k), { type: "json" })) as Shard | null;
      if (got && Array.isArray(got.list)) meta.shards[String(k)] = { n: got.list.length, v: got.v };
    }
    meta.count = Object.values(meta.shards).reduce((a, s) => a + s.n, 0);
    meta.at = new Date().toISOString();
    await store.put(LEDGER_META, JSON.stringify(meta));
    LEDGER = null;
  }
  return { changed, total: meta.count };
}

/** A single PR needs only its two shards. Undefined means the store was unavailable. */
export async function creditForPr(pr: number) {
  const store = kv();
  if (!store) return undefined;
  const k = Math.floor(pr / LEDGER_SHARD);
  const [old, live] = await Promise.all([backfillShardKey(k), ledgerShardKey(k)].map(async key => {
    const raw = await store.get(key, { type: "json", cacheTtl: 60 });
    const shard = asShard(raw);
    if (raw && !shard) throw new Error("Invalid ledger shard");
    return shard?.list.find(e => e.pr === pr);
  }));
  return live ? upsertEntry(old, live) : old ?? null;
}
