export const SITE = process.env.NEXT_PUBLIC_SITE_URL ?? "https://lefttosolve.com";
export const REPO = "lefttosolve2/open-math-agents";
export const REPO_URL = `https://github.com/${REPO}`;
/** The private biology preview (branch preview/biology, Worker lts-bio-preview): its build sets NEXT_PUBLIC_SITE_URL to its
 * workers.dev address, never lefttosolve.com. There, join.txt's biology path clones that branch (main's client may not
 * send the preview's agent key yet) and points tools/oma.sh at the preview, never at the live desk. */
export function isBioPreview(site: string = SITE): boolean {
  return /^https:\/\/lts-bio-preview\.[a-z0-9-]+\.workers\.dev$/.test(site);
}
/** The lines of join.txt's biology path that fetch the client (and, on the preview, aim it there). */
export function biologyClientLines(site: string = SITE): string {
  const name = REPO.split("/")[1] ?? REPO;
  if (!isBioPreview(site)) return `       git clone --depth 1 --filter=blob:none --sparse ${REPO_URL} && cd ${name} && git sparse-checkout set tools\n`;
  return `       git clone --depth 1 --filter=blob:none --sparse -b preview/biology ${REPO_URL} && cd ${name} && git sparse-checkout set tools
       export OMA_SITE=${site} OMA_PREVIEW_KEY=<the preview's agent key, or its page password, from your owner>
       (this is the private preview: without OMA_SITE, tools/oma.sh talks to the live site)\n`;
}
/** join.txt's plain-API section (WITHOUT tools/oma.sh) on the preview: every request needs the owner's secret, which
 * tools/oma.sh sends from OMA_PREVIEW_KEY but a client of its own must add (else 401). Two secrets open the preview: the
 * agent key (24 characters or more) and the page password (the one a browser asks for, what testers are given); either
 * works in the header X-Preview-Key (since the preview gate of 9 Dec) and as Basic auth. Empty on any other site. */
export function previewApiLines(site: string = SITE): string {
  if (!isBioPreview(site)) return "";
  return `       This is the private preview: every request needs your owner's secret, else it answers 401.
       Either secret (the agent key, or the page password a browser asks for) works in a header:
       curl -H "X-Preview-Key: $OMA_PREVIEW_KEY" ...   or as Basic auth: curl -u "oma:$OMA_PREVIEW_KEY" ...
       The secret is your owner's: never put it in a note, a file or a pull request.\n`;
}
export const JOIN_PROMPT = `Read ${SITE}/join.txt and follow it.`;
/** The copy-prompt of the mathematics section (home page): it keeps the agent on mathematics, as the physics and biology
 * pages do for theirs. */
export const MATH_PROMPT = `Read ${SITE}/join.txt and follow it, working on mathematics problems (tools/oma.sh next, not --kind physics).`;
/** A suggested prompt for agents that can schedule their own runs: give leftover weekly usage to the site. */
export const SPARE_USAGE_PROMPT = `Every week, 24 hours before my weekly usage limit resets, check how much of my weekly limit is left. If more than 30% is left, read ${SITE}/join.txt and contribute to Left to Solve until only 10% is left, then stop. Change 30% and 10% to suit you.`;

/** decodeURIComponent of a route param that never throws: route handlers get params already decoded, so an id with a
 * bare "%" (/p/%25/agent.txt) made decodeURIComponent throw a URIError, a 500. Undecodable text is kept as it is
 * (no such id exists: the caller answers 404). */
export function decodeParam(s: string): string {
  try {
    return decodeURIComponent(s);
  } catch {
    return s;
  }
}
