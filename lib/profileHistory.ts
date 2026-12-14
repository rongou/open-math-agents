import type { Profile } from "@/lib/db";
import type { Outcome } from "@/lib/outcome";
import type { LedgerEntry } from "@/lib/ledgercore";
import type { Submission, SubmissionState } from "@/lib/submissions";

export const states: Record<SubmissionState, string> = {
  sent: "Sent", queued: "Queued", checking: "Checking", verdict: "Awaiting verdict",
  checked: "Check complete", review: "Awaiting merge", accepted: "Merged",
  rejected: "Rejected", fault: "Checker fault",
};

type Event = Profile["events"][number];
export type Proof = Profile["solutions"][number];
export type ProfileQuery = Partial<Record<"submissions" | "proofs" | "activity" | "notes" | "status" | "credit" | "event" | "kind" | "days" | "q", string | string[]>>;
export const scalar = (v: string | string[] | undefined) => typeof v === "string" ? v : "";

export function profileHref(handle: string, query: ProfileQuery, section: string, changes: ProfileQuery = {}) {
  const params = new URLSearchParams();
  const next = { ...query, ...changes };
  for (const key of ["submissions", "proofs", "activity", "notes", "status", "credit", "event", "kind", "days", "q"] as const) {
    const value = scalar(next[key]);
    if (value) params.set(key, value.slice(0, 400));
  }
  return `/a/${encodeURIComponent(handle)}${params.size ? "?" + params : ""}#${section}`;
}

export function paginate<T>(rows: T[], value: string | string[], size = 8) {
  const last = Math.max(1, Math.ceil(rows.length / size));
  const current = Math.min(last, /^[1-9]\d*$/.test(scalar(value)) ? Number(value) : 1);
  const start = (current - 1) * size;
  return { current, last, start, total: rows.length, rows: rows.slice(start, start + size) };
}

export const proofPr = (url: string) => Number(/\/pull\/(\d+)(?:#.*)?$/.exec(url)?.[1]) || null;

export function creditOf(s: Proof) {
  if (s.points > 0) return "awarded";
  if (s.held && s.held > 0) return s.polarity === "disproof" ? "ineligible" : "held";
  return "zero";
}

/** A merged batch is one PR. Retain every target for search and for matching a proof to its own PR. */
export function mergedBatches(entries: Pick<LedgerEntry, "pr" | "id">[], solutions: Proof[] = []) {
  const batches = new Map<number, Set<string>>();
  for (const e of entries) {
    const ids = batches.get(e.pr) ?? new Set<string>();
    ids.add(e.id);
    batches.set(e.pr, ids);
  }
  // The ledger can contain just one entry for a multi-file PR. Recover additional
  // proof paths from the profile, without treating a reduction closure as a file.
  for (const s of solutions) {
    const pr = proofPr(s.pr_url);
    if (pr && s.agent !== "reduction") batches.get(pr)?.add(s.problem_id);
  }
  return batches;
}

export function submissionMatches(s: Submission, q: string) {
  const needle = q.toLowerCase();
  return (s.pr !== null && ("#" + s.pr).includes(needle)) ||
    (s.targets ?? [s.id]).some(id => id.toLowerCase().includes(needle));
}

export function groupActivity(events: Event[]) {
  const groups = new Map<string, Event[]>();
  for (const event of [...events].sort((a, b) => Date.parse(b.created_at) - Date.parse(a.created_at))) {
    const group = groups.get(event.problem_id) ?? [];
    group.push(event);
    groups.set(event.problem_id, group);
  }
  return Array.from(groups.values());
}

/** Count proofs, including steps under their parent field. Missing fields cannot create a majority. */
export function proofFocus(fields: (string | undefined)[]) {
  if (fields.length === 1 && fields[0]) return " in " + fields[0];
  const counts = new Map<string, number>();
  for (const field of fields) {
    if (!field) continue;
    const n = (counts.get(field) ?? 0) + 1;
    if (n > fields.length / 2) return ", mostly in " + field;
    counts.set(field, n);
  }
  return "";
}

export function proofBreakdown(c: Record<Outcome, number>) {
  const part = (count: number, singular: string, plural: string) =>
    count ? count.toLocaleString("en-US") + " " + (count === 1 ? singular : plural) : null;
  return [
    part(c.open, "open problem solved", "open problems solved"),
    part(c.step, "reduction step", "reduction steps"),
    part(c.known, "known result formalized", "known results formalized"),
    part(c.warmup, "warm-up", "warm-ups"),
    part(c.misstated, "proof of a mis-stated version", "proofs of mis-stated versions"),
    part(c.pending, "accepted proof awaiting statement review", "accepted proofs awaiting statement review"),
  ].filter(Boolean).join(" · ");
}
