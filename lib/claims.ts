import ANNOUNCED from "@/content/announced_claims.json";

/** A result announced somewhere but not verified (proofs not public, nothing checked here). */
export type AnnouncedClaim = { label: string; date: string; source_url: string; note: string };

const BY_ID = (ANNOUNCED as { problems: Record<string, { claims?: AnnouncedClaim[] }> }).problems;

/**
 * The announced, unverified claims recorded for a problem in content/announced_claims.json: display only.
 * Nothing else reads this file, so a claim never changes the problem's status, the counts, the solved lists, the search
 * facets or any credit (status changes are data/status_overrides.json's, after review).
 */
export function announcedClaims(id: string): AnnouncedClaim[] {
  return Object.prototype.hasOwnProperty.call(BY_ID, id) ? BY_ID[id].claims ?? [] : [];
}
