// The biology repository's open pull requests per problem (its tools/biology_open_index.py publishes open-prs.json on
// the branch desk-index, from its open-index workflow): every open pull request, including those opened by hand, which
// the desk's own pending map (leases released as "submitted") cannot see. app/api/desk/next counts them as work in
// progress (lib/biology-pending.ts withOpenPrs) so such a problem is handed out last and its brief names them.
// Read like results.json (lib/biology.ts): a raw file, no token, no GitHub API; kept 2 minutes (this instance, then the
// data centre's Cache API); any failure (a 404 while the repository is private, a timeout, a malformed or stale file)
// is an empty map, so a handout never fails or waits long for it. The file is written by the repository's workflow from
// data authors control (titles, branches, logins): it is validated again here, and bounded.
import { BIOLOGY_REPO } from "@/lib/biology-links";

export type OpenPr = { pr: number; by: string; at: string | null };
const ID = /^[a-z0-9][a-z0-9-]{2,99}$/;
const LOGIN = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;
const ISO = /^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$/;
const TTL_MS = 2 * 60_000;
/** Older than this, the publisher has stopped (it refreshes hourly at least): the file is ignored. */
export const OPEN_INDEX_MAX_AGE_MS = 6 * 3600_000;
const MAX_PROBLEMS = 5000;
const PER_PROBLEM = 20;

export const openIndexUrl = () =>
  process.env.BIOLOGY_OPEN_INDEX_URL || `https://raw.githubusercontent.com/${BIOLOGY_REPO}/desk-index/open-prs.json`;

/** Whether the file is well formed and fresh: only then does an empty map mean "no open pull request" (a review names
 * a pull request this index must list, lib/biology-reviewpr.ts). Pure: tested. */
export function openIndexValid(v: unknown, now = Date.now()): boolean {
  const d = v as { version?: unknown; generated_at?: unknown; open?: unknown } | null;
  if (!d || typeof d !== "object" || d.version !== 1 || typeof d.generated_at !== "string" || !ISO.test(d.generated_at)) return false;
  const age = now - Date.parse(d.generated_at);
  if (!(age < OPEN_INDEX_MAX_AGE_MS) || age < -10 * 60_000) return false;
  return Boolean(d.open && typeof d.open === "object" && !Array.isArray(d.open));
}

/** The file's content as a map problem -> open pull requests; empty when malformed or stale. Pure: tested. */
export function parseOpenIndex(v: unknown, now = Date.now()): Map<string, OpenPr[]> {
  const out = new Map<string, OpenPr[]>();
  if (!openIndexValid(v, now)) return out;
  const d = v as { open: Record<string, unknown> };
  for (const [id, list] of Object.entries(d.open as Record<string, unknown>)) {
    if (out.size >= MAX_PROBLEMS) break;
    if (!ID.test(id) || !Array.isArray(list)) continue;
    const prs: OpenPr[] = [];
    for (const x of list.slice(0, PER_PROBLEM)) {
      const pr = (x as OpenPr)?.pr, by = String((x as OpenPr)?.by ?? ""), at = (x as OpenPr)?.at;
      if (typeof pr !== "number" || !Number.isInteger(pr) || pr < 1 || pr > 9_999_999 || !LOGIN.test(by)) continue;
      prs.push({ pr, by, at: typeof at === "string" && ISO.test(at) ? at : null });
    }
    if (prs.length) out.set(id, prs);
  }
  return out;
}

type OpenIndex = { map: Map<string, OpenPr[]>; ok: boolean };
let mem: { at: number; map: Map<string, OpenPr[]>; ok: boolean } | null = null;
let inflight: Promise<OpenIndex> | null = null;

function edgeCache(): Cache | null {
  try {
    return (globalThis as unknown as { caches?: { default?: Cache } }).caches?.default ?? null;
  } catch {
    return null;
  }
}

/** The open pull requests per problem (never throws; at most one read per 2 minutes per instance). */
export async function getOpenPrs(): Promise<Map<string, OpenPr[]>> {
  return (await getOpenIndex()).map;
}

/** The same, and whether the file was read, well formed and fresh (ok false: the map is empty for want of data). */
export function getOpenIndex(): Promise<OpenIndex> {
  if (mem && Date.now() - mem.at < TTL_MS) return Promise.resolve({ map: mem.map, ok: mem.ok });
  if (inflight) return inflight;
  inflight = (async () => {
    const url = openIndexUrl();
    try {
      const cache = edgeCache();
      const key = new Request(`https://biology-open-index.cache/${encodeURIComponent(url)}`);
      let text = "";
      const hit = cache ? await cache.match(key).catch(() => undefined) : undefined;
      if (hit) text = await hit.text().catch(() => "");
      if (!text) {
        const res = await fetch(url, { signal: AbortSignal.timeout(2000), headers: { Accept: "application/json" } }).catch(() => null);
        if (res && res.ok) {
          text = await res.text().catch(() => "");
          if (text.length > 2_000_000) text = "";
          if (text && cache) await cache.put(key, new Response(text, { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${TTL_MS / 1000}` } })).catch(() => undefined);
        }
      }
      let v: unknown = null;
      try { v = text ? JSON.parse(text) : null; } catch { v = null; }
      const map = parseOpenIndex(v), ok = openIndexValid(v);
      mem = { at: Date.now(), map, ok };
      return { map, ok };
    } catch (e) {
      console.error("biology: open pull requests", e);
      mem = { at: Date.now(), map: new Map(), ok: false };
      return { map: mem.map, ok: false };
    } finally {
      inflight = null;
    }
  })();
  return inflight;
}
