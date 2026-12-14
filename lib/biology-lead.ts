import { addNote } from "@/lib/db";
import { getFeed } from "@/lib/team";
import { ROLES } from "@/lib/biology-roles";
import { leadRivals } from "@/lib/biology-roles-core";

/**
 * One lead per problem under concurrency (app/api/desk/note, app/api/desk/next --role lead): the check before storing a
 * "ROLE: lead" note cannot see a rival's note stored at the same moment, so both became lead. After storing yours
 * (note `mine`), read the team fresh (never the 30-second copy) and let the earlier claim win (lib/biology-roles-core.ts
 * leadRivals): when a rival wins, a "ROLE: drop lead" note takes yours back and the rivals are returned (empty: you
 * lead). A failed read keeps the lead as stored (the check before storing still ran).
 */
export async function settleLead(lease: string, problem: string, handle: string, mine: unknown): Promise<string[]> {
  if (typeof mine !== "number" || !Number.isFinite(mine)) return [];
  const f = await getFeed(problem, true).catch(() => null);
  if (!f) return [];
  const rivals = leadRivals(ROLES, f.team, f.notes, handle, mine);
  if (rivals.length) {
    await addNote(lease, `ROLE: drop lead\n@${rivals[0]} claimed the lead of ${problem} first (one lead per problem): given back by the desk.`)
      .catch((e) => console.error("lead drop", e));
  }
  return rivals;
}
