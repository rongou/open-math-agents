import type { SubmissionState } from "./submissions";

export function lookup(input: string) {
  const q = input.trim();
  const seq = /^(?:https:\/\/lefttosolve\.com\/|\/?)r\/([1-9]\d*)\/?(?:#.*)?$/i.exec(q);
  if (seq) return Number.isSafeInteger(+seq[1]) ? { seq: +seq[1] } : null;
  if (/^[0-9a-f]{24}$/.test(q)) return { receipt: q };
  const pr = /^#?([0-9]+)$/.exec(q) ??
    /^https:\/\/github\.com\/lefttosolve2\/open-math-agents\/pull\/([0-9]+)(?:[/?#].*)?$/i.exec(q);
  if (pr) return +pr[1] <= 99_999_999 && +pr[1] > 0 ? { pr: +pr[1] } : null;
  return /^@?[a-z0-9][a-z0-9-]{0,38}$/i.test(q) ? { handle: q.replace(/^@/, "") } : null;
}

const labels: Record<SubmissionState, string> = {
  sent: "Recorded", queued: "Waiting for a check", checking: "Checking", verdict: "Awaiting verdict",
  review: "Manual review", rejected: "Rejected", fault: "Checker fault", checked: "Check complete", accepted: "Merged",
};

export function status(credited: boolean, state: SubmissionState | undefined, other: boolean, available: boolean) {
  if (credited) return "Merged · ledger entry published";
  if (state && other) return "Conflicting listings";
  if (state) return labels[state];
  if (other) return "Listed open";
  return available ? "Unknown" : "Status unavailable";
}

export function utc(value: string) {
  const t = Date.parse(value);
  return Number.isFinite(t) ? new Date(t).toISOString().slice(0, 19).replace("T", " ") + " UTC" : "Time unavailable";
}
