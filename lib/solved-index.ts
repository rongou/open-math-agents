// Each stats refresh supplies a new immutable solved array. Live counts can change without
// changing that array. Index by its identity, never by its length, the clock or a user id.
// Weak keys allow the whole index to disappear when the snapshot leaves the caches.
type Result = { problem_id: string };
const ids = new WeakMap<readonly Result[], ReadonlySet<string>>();
export function solvedIds(rows: readonly Result[]): ReadonlySet<string> {
  const found = ids.get(rows);
  if (found) return found;
  const set = new Set<string>();
  for (const row of rows) set.add(row.problem_id);
  ids.set(rows, set);
  return set;
}
