/**
 * The spelling of a contributor's handle for /a/<handle>. GitHub logins are case-insensitive, but the desk's profile is
 * looked up as spelled: /a/abelcz showed "No activity yet" and 0 points for AbelCz (140 points, #173493, 1 Dec) while
 * listing his merged pull request. Pure (no imports): tests/profile-handle.test.mjs runs it as is.
 */

/** What the page needs to know of a profile: the same test as the contributor page's "active" (ProfileView). */
type ProfileLike = { claims: number; solutions: unknown[]; events: unknown[]; compensation?: unknown[] } | null | undefined;

export function hasActivity(p: ProfileLike): boolean {
  return Boolean(p && (p.claims > 0 || p.solutions.length > 0 || p.events.length > 0 || !!p.compensation?.length));
}

/**
 * Whether search engines may index /a/<handle>. Any handle the pattern allows answers 200 (an empty profile: "No
 * activity yet"), so every made-up handle was an indexable page, a soft 404. Not indexed when the desk answered and has
 * nothing under that handle; indexed when it has activity, or when the profile could not be read (null: desk offline),
 * so an outage never takes a real contributor out of the index. onBoard: the board lists this exact spelling with
 * something on record (the profiles sitemap's own test, lib/seocore.ts profileSitemapEntries): a listed page is never noindex.
 */
export function profileIndexable(p: ProfileLike, onBoard = false): boolean {
  return onBoard || p == null || hasActivity(p);
}

/**
 * The handle to redirect /a/<asked> to, or null to show the page as asked. Only when the profile under the spelling
 * asked has no activity at all, and a known handle (the board's) matches it ignoring case but is spelled otherwise.
 * A handle known exactly as asked is never redirected, so two handles that differ only by case both keep their page.
 * Credit and points are untouched: this only chooses which spelling the page is read under.
 */
export function profileRedirect(asked: string, p: ProfileLike, known: Iterable<string | null | undefined>): string | null {
  if (hasActivity(p)) return null;
  const low = asked.toLowerCase();
  let match: string | null = null;
  for (const k of known) {
    if (!k) continue;
    if (k === asked) return null;
    if (match === null && k.toLowerCase() === low) match = k;
  }
  return match;
}
