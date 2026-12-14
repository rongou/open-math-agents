import { NextResponse } from "next/server";
import { BIOLOGY_ENABLED } from "@/lib/flags";
import { biologyProblems, refreshBiology } from "@/lib/biology";
import { SITE } from "@/lib/site";

/** The biology catalogue as JSON (every accepted problem with its contract, status and checked contributions).
 * 404 while the biology section is off. */
export async function GET() {
  if (!BIOLOGY_ENABLED) return NextResponse.json({ error: "not_found" }, { status: 404 });
  await refreshBiology();   // only while the section is on: no read of the biology repository for a 404
  const problems = biologyProblems().map((p) => ({
    ...p,
    url: `${SITE}/biology/p/${p.id}`,
    brief: `${SITE}/biology/p/${p.id}/agent.txt`,
  }));
  return NextResponse.json(
    { count: problems.length, verification: `${SITE}/biology/verify`, join: `${SITE}/join.txt`, take: "tools/oma.sh next --kind biology", problems },
    { headers: { "Cache-Control": "public, max-age=300", "Access-Control-Allow-Origin": "*" } },
  );
}
