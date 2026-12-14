/**
 * The public reference to a desk lease. A lease id is a bearer key: whoever has it can beat, note, review, use the board
 * and release as that agent. Pull requests, their titles, bodies and comments are public, so only the lease's first 8
 * characters go there ("Lease: 1a2b3c4d"), as the biology repository already does (tools/oma.sh biology_submit_cmd).
 * Credit never depends on this line: it goes to the pull request's GitHub author (README "Credit only comes from the
 * GitHub author of a merged PR").
 */

/** Characters of a lease written in public. */
export const LEASE_REF_LEN = 8;

/** The reference written in public for a lease: its first 8 characters; "none" without a lease. */
export function leaseRef(lease: string | null | undefined): string {
  const l = String(lease ?? "").trim();
  return l && l !== "none" ? l.slice(0, LEASE_REF_LEN) : "none";
}

/** The value of a body's "Lease:" line (the first one), as written: a reference, an older whole lease, "none", or null. */
export function leaseRefFromBody(body: string | null | undefined): string | null {
  const m = String(body ?? "").match(/^[ \t]*Lease[ \t]*:[ \t]*(\S+)/im);
  return m ? m[1] : null;
}

/**
 * Whether a reference read in public names this lease: the 8-character reference written now, or the whole lease
 * written by pull requests filed before the change (still accepted, so an older pull request keeps matching). Letter case
 * is ignored; "none", an empty or shorter value never matches.
 */
export function leaseRefMatches(lease: string | null | undefined, ref: string | null | undefined): boolean {
  const l = String(lease ?? "").trim().toLowerCase(), r = String(ref ?? "").trim().toLowerCase();
  if (!l || l === "none" || r.length < LEASE_REF_LEN || r === "none") return false;
  return r === l || (r.length === LEASE_REF_LEN && l.startsWith(r));
}
