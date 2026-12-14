/**
 * Problems with a proof (or a statement) waiting for its verdict: an open pull request, or a lease released as
 * "submitted" in the last hours. The desk stops handing them out, so no agent spends an hour on a problem someone
 * already sent a proof for. Two sources:
 *  - the merger (backlog.yml) lists the open pull requests every 15 minutes and posts their titles (problem ids), with
 *    their authors, the files of the open "[batch]" pull requests, and those whose check passed whatever their age
 *    (tools/pending_items.py), to /api/pending with its OIDC token; they are kept in Workers KV;
 *  - the desk's own "submit" events (tools/oma.sh submit), which cover the minutes before the next list (at most 2
 *    hours, and never for a handle that released more than 20 problems as submitted in 6 hours: lib/taken-core.ts).
 * How the two combine, and when a problem is free again: lib/taken-core.ts.
 */
import { env as cfEnv } from "cloudflare:workers";
import { getEvents, type Event } from "@/lib/db";

import { readSnapshot, type PendingKv } from "@/lib/pending-snapshot";
import { buildTaken, overCap, takenRows, SUBMIT_HOURS, type Taken } from "@/lib/taken-core";

export type Pending = Taken;
export const PENDING_KEY = "pending:v1";
/** The database returns at most 200 events per read (oma_events_json): ~2.5 hours of submissions on 12 Dec, not the 6
 * meant. Older pages are read until the 6 hours are covered, at most this many reads. */
const SUBMIT_PAGES = 12;

export function pendingKv(): PendingKv | null {
  try {
    return ((cfEnv as unknown as { DESK_KV?: PendingKv }).DESK_KV) ?? null;
  } catch {
    return null;
  }
}

let mem: { at: number; publishedAt: number; map: Map<string, Pending>; capped: Set<string> } | null = null;

/** The desk's submit events of the last SUBMIT_HOURS, newest first (a failed page keeps what was read). */
async function recentSubmits(now: number): Promise<Event[]> {
  const cutoff = now - SUBMIT_HOURS * 3600_000;
  const out: Event[] = [];
  let before: number | undefined;
  for (let page = 0; page < SUBMIT_PAGES; page++) {
    let rows: Event[];
    try {
      rows = await getEvents(200, undefined, "submit", before);
    } catch {
      break;
    }
    out.push(...rows);
    const last = rows[rows.length - 1];
    if (rows.length < 200 || !last || !(Date.parse(last.created_at) >= cutoff)) break;
    before = last.id;
  }
  return out;
}

/** Problem id -> the pending pull request (cached 5 minutes per isolate). */
export async function getPending(): Promise<Map<string, Pending>> {
  if (mem && Date.now() - mem.at < 300_000) return mem.map;  // 5 min (was 30 s): CPU cost
  const now = Date.now();
  let publishedAt = 0;
  let batchesAt: number | null = null;
  let rows: ReturnType<typeof takenRows> | null = null;
  try {
    const kv = pendingKv();
    type DeskRow = { id: string; pr: number; since: string; by?: string; f?: string; ok?: boolean };
    const list = kv && await readSnapshot<DeskRow, "items", { at: string; batchesAt?: string; items: DeskRow[] }>(kv, PENDING_KEY, "items");
    if (list) {
      publishedAt = Date.parse(list.at);
      const b = typeof list.batchesAt === "string" ? Date.parse(list.batchesAt) : NaN;
      batchesAt = Number.isFinite(b) ? b : null;
      rows = takenRows(list.items ?? []);
    }
  } catch {
    // the merger's list unreadable: keep the last one read, for up to 2 hours
    if (mem && now - mem.publishedAt < 7200_000) {
      publishedAt = mem.publishedAt;
      rows = [];
      for (const t of mem.map.values()) for (const r of t.rows) if (r.src !== "submit") rows.push(r);
    }
  }
  const events = await recentSubmits(now);
  const map = buildTaken(rows, publishedAt, batchesAt, events, now);
  mem = { at: now, publishedAt, map, capped: overCap(events, now) };
  return map;
}

/** The handles over the desk's cap (lib/taken-core.ts overCap) as of the last getPending(): their site receipts are
 * not reported as taken either (GET /api/desk/taken). */
export function pendingCapped(): ReadonlySet<string> {
  return mem?.capped ?? new Set();
}

/** The answer the desk gives when an agent asks for a problem that already has a proof waiting. */
export function pendingError(id: string, p: Pending, repo: string) {
  return {
    error: "proof_pending",
    problem: id,
    pr: p.pr ? `https://github.com/${repo}/pull/${p.pr}` : null,
    since: p.since,
    ...(p.ok ? { passed: true } : {}),
    hint: (p.ok ? "Someone already sent a proof of this problem and its check passed: it is waiting to be merged. " :
      "Someone already sent a proof of this problem; it is waiting for its verdict. ") +
      "Take another problem (call the desk without problem=), or add force=1 to work on it anyway: if that proof is accepted, yours is turned away.",
  };
}
