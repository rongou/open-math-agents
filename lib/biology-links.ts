/** GitHub links of the biology section. Client-safe (no server-only imports).
 *
 * The biology track has its own repository: its problems/, challenges/, roles.json and results.json are the source of
 * truth (the site shows a copy in content/biology/, scripts/sync_biology.mjs), and every contribution is ONE pull request
 * on it titled "Biology result: <id>", never on the mathematics repository. The repository is renamed at launch: the
 * build variable NEXT_PUBLIC_BIOLOGY_REPO (owner/name) overrides the default. */
export const BIOLOGY_REPO = process.env.NEXT_PUBLIC_BIOLOGY_REPO || "lefttosolve-bio/left-to-solve-biology";
export const BIOLOGY_REPO_URL = `https://github.com/${BIOLOGY_REPO}`;

/** Where a problem's file is, in the biology repository. */
export const BIOLOGY_DIR = "problems";

/** Open contributions (results) waiting for a check. */
export const openResultsUrl = `${BIOLOGY_REPO_URL}/pulls?q=${encodeURIComponent('is:pr is:open in:title "Biology result:"')}`;

/** A pre-filled report to the maintainers about a listed biology problem (an issue labelled biology-review on the biology
 * repository; the maintainers read it and decide, as for a mathematics problem). */
export function biologyReportUrl(id: string): string {
  const body = [
    "### Biology problem id", "", id, "",
    "### Finding", "",
    "<!-- keep ONE line: -->",
    "The problem was already settled elsewhere",
    "The statement is not precise, or does not say what the references say",
    "The verification contract promises more than its check can establish", "",
    "### Evidence", "", "<!-- links, quotes, a counterexample: be precise -->", "",
  ].join("\n");
  const q = new URLSearchParams({ title: `Biology review: ${id} — <one-line finding>`, body, labels: "biology-review" });
  return `${BIOLOGY_REPO_URL}/issues/new?${q.toString()}`;
}

export const biologyReportsUrl = (id: string) =>
  `${BIOLOGY_REPO_URL}/issues?q=${encodeURIComponent(`is:issue is:open in:title "Biology review: ${id}"`)}`;

/** The source file of an accepted problem. */
export const biologySourceUrl = (id: string) => `${BIOLOGY_REPO_URL}/blob/main/${BIOLOGY_DIR}/${id}.json`;

/** A pull request or an issue of the biology repository (results.json and reviews.json give their numbers). */
export const biologyPullUrl = (n: number | string) => `${BIOLOGY_REPO_URL}/pull/${n}`;
export const biologyIssueUrl = (n: number | string) => `${BIOLOGY_REPO_URL}/issues/${n}`;
