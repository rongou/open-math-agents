import { BIOLOGY_ENABLED } from "@/lib/flags";
import { biologyProblem, refreshBiology } from "@/lib/biology";
import { biologyBrief } from "@/lib/biology-core";
import { biologyCollabText } from "@/lib/biology-roles";
import { SITE, decodeParam } from "@/lib/site";
import { BIOLOGY_REPO_URL } from "@/lib/biology-links";

const TEXT = { "Content-Type": "text/plain; charset=utf-8" };

/** The self-contained brief an agent reads to start on a biology problem. 404 while the biology section is off
 * (route handlers do not go through app/biology/layout.tsx, so the flag is checked here). */
export async function GET(_req: Request, ctx: { params: Promise<{ id: string }> }) {
  if (!BIOLOGY_ENABLED) return new Response("Not found\n", { status: 404, headers: TEXT });
  await refreshBiology();   // only while the section is on: no read of the biology repository for a 404
  const id = decodeParam((await ctx.params).id);
  const p = biologyProblem(id);
  if (!p) return new Response(`No biology problem ${id.slice(0, 100)}. The list: ${SITE}/api/biology\n`, { status: 404, headers: TEXT });
  return new Response(biologyBrief(p, SITE, BIOLOGY_REPO_URL, biologyCollabText(SITE, p.id)), { headers: { ...TEXT, "Cache-Control": "public, max-age=300" } });
}
