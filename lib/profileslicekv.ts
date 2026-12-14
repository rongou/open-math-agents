import "server-only";
import { env as cfEnv } from "cloudflare:workers";
import {
  closuresByContributor, heldFromTable, profileSliceOf, sliceContext,
  type Credit, type EscrowRow, type LedgerEntry, type ProfileSlice, type World,
} from "@/lib/ledgercore";
import { BUCKETS, bucketOf, decodeSlice, encodeSlice, mergedOrder, type MergedEntry, type SliceJSON } from "@/lib/profileslice";
import type { Solved } from "@/lib/db";

/**
 * Profile slices in Workers KV (lib/profileslice.ts says what they are). Written by a Worker that has just built the
 * ledger base (lib/db.ts ledgerBase, after its response), at most every PUBLISH_MS for the whole network (a meta key
 * says when the last writer started): BUCKETS keys of every person's slice, then the escrow table. Read by profile
 * pages: one bucket (KV keeps a copy in the data centre a minute), never the ledger itself. A bucket or table older
 * than MAX_AGE_MS (no Worker built the ledger for that long) is not used: the caller then builds the ledger as before,
 * which writes them again.
 */
type KV = { get(k: string, o?: { type: "text"; cacheTtl?: number }): Promise<string | null>; put(k: string, v: string, o?: { expirationTtl?: number }): Promise<void> };
function kv(): KV | null {
  try {
    return ((cfEnv as unknown as { DESK_KV?: KV }).DESK_KV) ?? null;
  } catch {
    return null;
  }
}

const META = "pslice:v1:meta";
const ESCROW = "pslice:v1:escrow";
const bucketKey = (i: number) => `pslice:v1:b${i}`;
export const PUBLISH_MS = 240_000;
export const MAX_AGE_MS = 20 * 60_000;
const KEEP_S = 6 * 3600;
const PUT_AT_ONCE = 4;

let LAST_PUBLISH = 0;

/** Writes every person's slice and the escrow table, unless this isolate or another Worker did within PUBLISH_MS. */
export async function publishProfileSlices(world: World, dbSolved: Solved[], extra: Credit[], ledger: LedgerEntry[]): Promise<number> {
  const store = kv();
  if (!store || !world.entries || !ledger.length) return 0;
  const now = Date.now();
  if (now - LAST_PUBLISH < PUBLISH_MS) return 0;
  LAST_PUBLISH = now;
  const meta = await store.get(META, { type: "text" }).catch(() => null);
  let last = 0, start = 0;
  try {
    const state = meta ? JSON.parse(meta) : null;
    last = Number(state?.at || 0);
    if (Number.isInteger(state?.next) && state.next >= 0 && state.next < BUCKETS) start = state.next;
  } catch {
    last = 0;
  }
  if (now - last < PUBLISH_MS) return 0;
  // An interrupted sweep used to update only the same prefix of buckets. Rotate
  // before doing any work. The odd stride visits every start in the 128-bucket ring.
  await store.put(META, JSON.stringify({ at: now, buckets: BUCKETS, next: (start + 33) % BUCKETS }), { expirationTtl: KEEP_S });

  const ctx = sliceContext(world, dbSolved, extra);
  const closures = closuresByContributor(ctx);
  // Lower-cased handles by bucket, and each person's entries (in the ledger's order).
  const entries = new Map<string, LedgerEntry[]>();
  for (const e of ledger) {
    const k = e.handle.toLowerCase();
    const list = entries.get(k);
    if (list) list.push(e);
    else entries.set(k, [e]);
  }
  const buckets: string[][] = Array.from({ length: BUCKETS }, () => []);
  for (const k of new Set([...world.byHandle.keys(), ...world.events.keys(), ...closures.keys(), ...entries.keys()])) buckets[bucketOf(k)].push(k);

  await store.put(ESCROW, JSON.stringify({ at: now, r: world.escrowTable() }), { expirationTtl: KEEP_S });
  let people = 0;
  // Keep encoded arrays out of the asynchronous write frame. The compact wire format
  // already selects the three merged entry fields, so no intermediate copies are needed.
  const bodyFor = (i: number) => {
    const h: Record<string, SliceJSON> = Object.create(null);
    for (const k of buckets[i]) {
      const s = profileSliceOf(ctx, k, closures.get(k) ?? []);
      h[k] = encodeSlice(s, mergedOrder(entries.get(k) ?? []));
      entries.delete(k);
      people++;
    }
    return JSON.stringify({ at: now, n: BUCKETS, h });
  };
  let next = 0;
  const worker = async () => {
    while (next < BUCKETS) {
      const i = (start + next++) % BUCKETS;
      await store.put(bucketKey(i), bodyFor(i), { expirationTtl: KEEP_S });
    }
  };
  await Promise.all(Array.from({ length: PUT_AT_ONCE }, worker));
  return people;
}

export type ReadSlice = { at: number; slice: ProfileSlice; merged: MergedEntry[] };
// This isolate's recent reads (a profile page reads its slice twice: the profile, then the submissions).
const RECENT = new Map<string, { t: number; v: ReadSlice }>();
const RECENT_MS = 60_000;

/** The person's slice (k: any spelling of the handle), or null when there is none recent enough to use. A person the
 * ledger does not know has an empty slice. */
export async function readProfileSlice(handle: string): Promise<ReadSlice | null> {
  const k = handle.toLowerCase();
  const hit = RECENT.get(k);
  if (hit && Date.now() - hit.t < RECENT_MS) return hit.v;
  const store = kv();
  if (!store) return null;
  const text = await store.get(bucketKey(bucketOf(k)), { type: "text", cacheTtl: 60 }).catch(() => null);
  if (typeof text !== "string") return null;
  let b: { at?: number; n?: number; h?: Record<string, unknown> } | null = null;
  try {
    b = JSON.parse(text);
  } catch {
    return null;
  }
  if (!b || b.n !== BUCKETS || typeof b.at !== "number" || Date.now() - b.at > MAX_AGE_MS || !b.h || typeof b.h !== "object") return null;
  const own = Object.prototype.hasOwnProperty.call(b.h, k) ? decodeSlice(b.h[k]) : { slice: { name: null, rows: [], events: [], closures: [] }, merged: [] };
  if (!own) return null;
  const v = { at: b.at, ...own };
  if (RECENT.size >= 64) RECENT.delete(RECENT.keys().next().value as string);
  RECENT.set(k, { t: Date.now(), v });
  return v;
}

let ESCROW_HELD: { t: number; at: number; held: World["held"] } | null = null;
/** The world's `held` from the escrow table (cached a minute per isolate), or null when there is none recent enough. */
export async function readEscrowHeld(): Promise<World["held"] | null> {
  if (ESCROW_HELD && Date.now() - ESCROW_HELD.t < RECENT_MS && Date.now() - ESCROW_HELD.at < MAX_AGE_MS) return ESCROW_HELD.held;
  const store = kv();
  if (!store) return null;
  const text = await store.get(ESCROW, { type: "text", cacheTtl: 60 }).catch(() => null);
  if (typeof text !== "string") return null;
  try {
    const t = JSON.parse(text) as { at?: number; r?: EscrowRow[] };
    if (typeof t.at !== "number" || Date.now() - t.at > MAX_AGE_MS || !Array.isArray(t.r)) return null;
    ESCROW_HELD = { t: Date.now(), at: t.at, held: heldFromTable(t.r) };
    return ESCROW_HELD.held;
  } catch {
    return null;
  }
}
