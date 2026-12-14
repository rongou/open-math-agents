/**
 * The desk never hands out a problem whose proof is already on main (11 Dec 2026, owner's call: agents were being sent
 * problems proved weeks ago, e.g. mo-457782, merged in #170798, whose brief held a dozen "already on main" notes).
 *
 * The desk's solved list (getStats: the database's solved set merged with the credit ledger) misses proofs that reached
 * main without a desk record, and while the database times out the desk hands out offline leases from the same list.
 * The site's index of main (lib/mainindex.ts, D1 main_files, kept by the batch job) holds every proofs/*.lean on main:
 * the desk asks it about the problems it is about to hand out, in ONE read for a whole batch of candidates.
 *
 * FAIL OPEN: no index, an index older than ON_MAIN_MAX_AGE_MS, or any read error, and the desk hands out exactly what it
 * did before. A proof on main is never removed in practice, so an index a few hours old is still right about what it
 * holds; it can only miss the newest proofs, which the solved list usually has.
 *
 * Pure (no Workers imports), so node --test runs it.
 */

/** How old (from when the batch job observed main) the index may be for this check: presence on main is durable. */
export const ON_MAIN_MAX_AGE_MS = 6 * 3600_000;
/** Candidates checked in one read of the index. */
export const ON_MAIN_BATCH = 24;
/** Reads of the index at most per handout: then the desk answers nothing_matches rather than hand out a solved one. */
export const ON_MAIN_ROUNDS = 3;
/** Problems this isolate already found on main (skipped without a read); bounded. */
const KNOWN_ON_MAIN = new Set<string>();
const KNOWN_MAX = 20_000;

export function rememberOnMain(ids: Iterable<string>) {
  for (const id of ids) {
    if (KNOWN_ON_MAIN.size >= KNOWN_MAX) KNOWN_ON_MAIN.clear();
    KNOWN_ON_MAIN.add(id);
  }
}
export function knownOnMain(id: string) {
  return KNOWN_ON_MAIN.has(id);
}
/** (tests) */
export function forgetOnMain() {
  KNOWN_ON_MAIN.clear();
}

/** Which of these problem ids have a proof on main; null when the index cannot tell (fail open). */
export type OnMain = (ids: string[]) => Promise<Set<string> | null>;

/**
 * The next handout that is not on main. draw(skip) is the desk's usual choice among the candidates not in skip (null:
 * none left). Up to ON_MAIN_ROUNDS reads of ON_MAIN_BATCH draws each; the first draw (in draw order) not on main wins,
 * so the desk's weighting is kept. Without a usable index, the first draw (as before).
 */
export async function pickOffMain<T extends { id: string }>(
  draw: (skip: ReadonlySet<string>) => T | null,
  onMain: OnMain,
  batch = ON_MAIN_BATCH,
  rounds = ON_MAIN_ROUNDS,
): Promise<T | null> {
  const skip = new Set<string>();
  for (let round = 0; round < rounds; round++) {
    const drawn: T[] = [];
    while (drawn.length < batch) {
      const c = draw(skip);
      if (!c) break;
      skip.add(c.id);
      if (knownOnMain(c.id)) continue;
      drawn.push(c);
    }
    if (drawn.length === 0) return null;
    let found: Set<string> | null;
    try { found = await onMain(drawn.map((c) => c.id)); } catch { found = null; }
    if (!found) return drawn[0];
    rememberOnMain(found);
    const free = drawn.find((c) => !found!.has(c.id));
    if (free) return free;
  }
  return null;
}
