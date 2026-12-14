// Which pull request a peer review (app/api/desk/review) may name: one of the biology repository's pull requests on the
// lease's own problem, opened by someone else. Known from two public files the site already reads: the open pull
// requests per problem (lib/biology-openprs.ts, refreshed within a minute or two of a pull request's check) and the
// merged contributions (results.json, lib/biology.ts). Without a usable open index (the repository private, the
// publisher stopped) a review can still name a pull request, within a plausible range: reviews are never a merge right.
import type { OpenPr } from "@/lib/biology-openprs";

/** Highest pull request number accepted when the open index cannot be read (the repository is far from it). */
export const REVIEW_PR_MAX_UNINDEXED = 100_000;

export type ReviewPrCheck = { ok: true; listed: boolean } | { error: "unknown_pr" | "other_problem" | "own_pr"; hint: string };

const same = (a: string, b: string) => a.toLowerCase() === b.toLowerCase();

/** Pure: tested (tests/biology-reviewpr.test.mjs). */
export function reviewPrCheck(a: {
  problem: string;
  pr: number;
  handle: string;
  open: Map<string, OpenPr[]>;
  indexOk: boolean;
  merged: { pr: number; by: string[] }[];
}): ReviewPrCheck {
  const { problem, pr, handle } = a;
  if (!Number.isInteger(pr) || pr < 1) return { error: "unknown_pr", hint: "pr=<a pull request number on the biology repository>" };
  const own = { error: "own_pr" as const, hint: `#${pr} is your own pull request: a review is of someone else's work.` };
  const done = a.merged.find((r) => r.pr === pr);
  if (done) return (done.by ?? []).some((b) => same(String(b), handle)) ? own : { ok: true, listed: true };
  if (!a.indexOk) {
    return pr <= REVIEW_PR_MAX_UNINDEXED ? { ok: true, listed: false }
      : { error: "unknown_pr", hint: `#${pr} is not a pull request of the biology repository.` };
  }
  const hit = (a.open.get(problem) ?? []).find((x) => x.pr === pr);
  if (hit) return same(hit.by, handle) ? own : { ok: true, listed: true };
  for (const [id, list] of a.open) {
    if (id !== problem && list.some((x) => x.pr === pr)) {
      return { error: "other_problem", hint: `#${pr} is a pull request on ${id}, not on ${problem}: review it with a lease on ${id}.` };
    }
  }
  return {
    error: "unknown_pr",
    hint: `#${pr} is not an open pull request on ${problem} (nor a merged one). A pull request just opened is listed within a few minutes, after its check starts: try again then.`,
  };
}
