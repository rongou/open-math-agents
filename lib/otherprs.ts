import "server-only";
import { readSnapshot } from "@/lib/pending-snapshot";
import { pendingKv } from "@/lib/pendingprs";
import type { OtherPr } from "@/lib/otherprs-core";

/**
 * The open pull requests whose title is no problem id (lib/otherprs-core.ts), as app/api/pending/route.ts stored them
 * from the merger's post (every 15 minutes, kept two hours like the submission list): the "Proposals and notes"
 * section of /a/<handle>. Display only: nothing here holds a problem back from the desk.
 */
export const OTHERS_KEY = "pending:others:v1";
export type OtherList = { at: string; others: OtherPr[] };
export type OthersFeed = { at: string; rows: OtherPr[] };

let mem: { at: number; list: OtherList | null } | null = null;
const fresh = (l: OtherList | null | undefined): l is OtherList => !!l && Array.isArray(l.others) && Date.now() - Date.parse(l.at) < 7200_000;
const byHandle = new WeakMap<OtherList, Map<string, OtherPr[]>>();

/** The latest stored list (cached 5 minutes per isolate, never past its two hours), or null. */
export async function getOthers(): Promise<OtherList | null> {
  if (mem && Date.now() - mem.at < 300_000 && fresh(mem.list)) return mem.list;
  let list: OtherList | null = null;
  try {
    const kv = pendingKv();
    list = kv && await readSnapshot<OtherPr, "others", OtherList>(kv, OTHERS_KEY, "others");
  } catch { /* keep the last good list below while it is fresh */ }
  if (!fresh(list)) list = fresh(mem?.list) ? mem!.list : null;
  mem = { at: Date.now(), list };
  return list;
}

/** The pull requests of one author, newest first (as stored), or null when no list is available. */
export async function othersOf(handle: string): Promise<OthersFeed | null> {
  const list = await getOthers();
  if (!list) return null;
  let index = byHandle.get(list);
  if (!index) {
    index = new Map();
    for (const p of list.others) {
      const h = p.by.toLowerCase();
      const bucket = index.get(h);
      if (bucket) bucket.push(p); else index.set(h, [p]);
    }
    byHandle.set(list, index);
  }
  return { at: list.at, rows: index.get(handle.toLowerCase()) ?? [] };
}
