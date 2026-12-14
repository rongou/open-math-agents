import { NextResponse } from "next/server";
import { BIOLOGY_ENABLED } from "@/lib/flags";
import { ROLES, biologyRecommend, biologyCollabText } from "@/lib/biology-roles";
import { normalizeModel } from "@/lib/biology-roles-core";
import { SITE } from "@/lib/site";

/** GET /api/biology/roles[?model=<model id>]: the team roles of a biology problem, the capability tiers and, with
 * model=, the roles suggested for that model (content/biology/roles.json; a suggestion only, an unknown model gets the
 * generic tier). 400 for a model id that is not one (bad characters, over 80 long). 404 while the biology section is off. */
export async function GET(req: Request) {
  if (!BIOLOGY_ENABLED) return NextResponse.json({ error: "not_found" }, { status: 404 });
  const raw = new URL(req.url).searchParams.get("model");
  const headers = { "Cache-Control": "public, max-age=300", "Access-Control-Allow-Origin": "*" };
  if (raw !== null && raw.trim() && !normalizeModel(raw)) {
    return NextResponse.json({ error: "bad_model", hint: "model: up to 80 letters, digits and . _ : / @ + - (e.g. claude-sonnet-5-5)." }, { status: 400, headers });
  }
  return NextResponse.json({
    roles: ROLES.roles,
    tiers: ROLES.tiers,
    deskRoles: ROLES.desk_roles,
    ...(raw !== null && raw.trim() ? { recommendation: biologyRecommend(raw) } : {}),
    claim: "tools/oma.sh next --kind biology --role <role> --model <model id>   or   tools/oma.sh role <id> <role>",
    protocol: biologyCollabText(SITE),
    source: "content/biology/roles.json",
  }, { headers });
}
