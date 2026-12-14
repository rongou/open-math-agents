/**
 * A handout by kind or challenge skips the problems the asking handle already holds. The desk hands a handle its own
 * lease back when it asks for a problem it holds (lib/deskd1.ts claim: `held`), so two quick `next --kind biology` from
 * one handle (an agent asking twice, subagents or a fleet's workers, all credited to one owner) used to get the same
 * problem and share one lease. take(id) claims a problem; next(skip) is the next least crowded candidate outside skip.
 * At most max tries (the cap is 10 leases per handle); allHeld when every candidate left is one the handle holds.
 * next may be async (the mathematics desk draws again through lib/deskonmain.ts pickOffMain).
 */
export async function takeUnheld<T extends { held?: boolean; lease?: string }>(
  first: string, take: (id: string) => Promise<T>, next: (skip: ReadonlySet<string>) => string | null | Promise<string | null>, max = 10,
): Promise<{ id: string; r: T; allHeld?: true }> {
  let id = first;
  let r = await take(id);
  const skip = new Set<string>();
  // a problem this handle holds from another address (held_elsewhere: lib/deskd1.ts claim, and oma_claim on the
  // mathematics desk, supabase/migrations/031_lease_same_address.sql) is skipped the same way
  while (((r.held && r.lease) || (r as { error?: string }).error === "held_elsewhere") && skip.size < max) {
    skip.add(id);
    const n = await next(skip);
    if (!n) return { id, r, allHeld: true };
    id = n;
    r = await take(id);
  }
  return { id, r };
}
