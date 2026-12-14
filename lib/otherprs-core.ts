/**
 * Open pull requests whose title is no problem id: problem proposals, research notes, [batch] pull requests and the
 * like. The submission list (lib/submissions.ts) keeps only titles that are a problem id, so these used to be missing
 * from /a/<handle>. Pure: app/api/pending/route.ts stores the result, lib/otherprs.ts reads it.
 *
 * The kind comes from the title alone, as the merger's listing has it (tools/pending_index.py, open_all.jsonl: the
 * title, the author and only the needs-human-review label, no other label names):
 *  - "batch":    the title starts with "[batch]";
 *  - "proposal": a word propose / proposed / proposes / proposing / proposal(s) anywhere ("Problem proposal: ...",
 *                "Physics proposal: ...", "Propose the ... Conjecture");
 *  - "research": the word research, note or notes anywhere ("Classical Collatz research: ...");
 *  - "other":    anything else ("[infra] ...", a free-text title).
 * Checked in that order, case-insensitively.
 */

export type OtherKind = "proposal" | "research" | "batch" | "other";
export type OtherPr = { pr: number; by: string; title: string; since: string; kind: OtherKind };

export const OTHER_LABELS: Record<OtherKind, string> = { proposal: "Proposal", research: "Research", batch: "Batch", other: "Other" };
/** Newest first, per author: the profile lists at most this many. */
export const OTHERS_PER_AUTHOR = 100;
/** In all (one KV value, never split into overflow pages; about 3 MB at most). */
export const OTHERS_TOTAL = 20_000;
const TITLE_MAX = 200;

export function otherKind(title: string): OtherKind {
  const t = title.trim();
  if (/^\[batch\]/i.test(t)) return "batch";
  if (/\bpropos(?:e|ed|es|ing|als?)\b/i.test(t)) return "proposal";
  if (/\b(?:research|notes?)\b/i.test(t)) return "research";
  return "other";
}

/**
 * What a merger post gives for this list: its `others` when it sends one, else its `prs` rows read as { pr, title: id,
 * by, since, st } (the problem-id filter of app/api/pending/route.ts leaves the others out of the submission list), else
 * null (no list in this post: the stored one is kept).
 */
export function othersRows(others: unknown, prs: unknown): unknown[] | null {
  if (Array.isArray(others)) return others;
  if (!Array.isArray(prs)) return null;
  return prs.map((x) => {
    const p = x as { pr?: unknown; id?: unknown; by?: unknown; since?: unknown; st?: unknown } | null;
    return p && typeof p === "object" ? { pr: p.pr, title: p.id, by: p.by, since: p.since, st: p.st } : null;
  });
}

/**
 * The rows to store, from what the merger posted: each { pr, title, by, since } (an optional st: "rejected" ones are
 * left out, they no longer await review). Pull requests in `listed` (already in the submission list) are left out, as
 * is any row without a whole positive number, a title or an author `validBy` accepts. One row per pull request, newest
 * first (time, then number), at most OTHERS_PER_AUTHOR per author and OTHERS_TOTAL in all.
 */
export function normalizeOthers(rows: unknown[], listed: Set<number>, validBy: (by: string) => boolean): OtherPr[] {
  const byPr = new Map<number, OtherPr>();
  for (const x of rows) {
    const r = x as { pr?: unknown; title?: unknown; by?: unknown; since?: unknown; st?: unknown } | null;
    if (!r || !Number.isSafeInteger(r.pr) || (r.pr as number) <= 0 || listed.has(r.pr as number) || r.st === "rejected") continue;
    if (typeof r.by !== "string" || !validBy(r.by) || typeof r.title !== "string") continue;
    // eslint-disable-next-line no-control-regex
    const title = r.title.replace(/[\u0000-\u001f\u007f]+/g, " ").replace(/\s+/g, " ").trim().slice(0, TITLE_MAX);
    const since = typeof r.since === "string" && !Number.isNaN(Date.parse(r.since)) ? r.since.slice(0, 25) : "";
    if (!title || !since) continue;
    byPr.set(r.pr as number, { pr: r.pr as number, by: r.by, title, since, kind: otherKind(title) });
  }
  const sorted = [...byPr.values()].sort((a, b) => b.since.localeCompare(a.since) || b.pr - a.pr);
  const perAuthor = new Map<string, number>();
  const out: OtherPr[] = [];
  for (const p of sorted) {
    const h = p.by.toLowerCase(), n = perAuthor.get(h) ?? 0;
    if (n >= OTHERS_PER_AUTHOR) continue;
    perAuthor.set(h, n + 1);
    out.push(p);
    if (out.length >= OTHERS_TOTAL) break;
  }
  return out;
}
