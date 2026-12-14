import { NextResponse } from "next/server";
import { sameOrigin } from "@/lib/authcore";
import { LIMITS, OWNER_COOKIE, REF_RE, STATUSES, isOwner, type Status } from "@/lib/proposals-core";
import { decideProposal, ownerKey, proposalsDb } from "@/lib/proposals";

/**
 * POST /api/proposals/decide { ref, status: "approved" | "rejected" | "pending", note? }: the owner's decision, from
 * /owner/proposals only (the owner cookie and a same-origin request). Approving records the decision; it never marks
 * a problem solved and never changes credits.
 */
const out = (body: unknown, status = 200) => NextResponse.json(body, { status, headers: { "Cache-Control": "no-store" } });

function cookieOf(req: Request, name: string): string | null {
  for (const part of (req.headers.get("cookie") ?? "").split(";")) {
    const i = part.indexOf("=");
    if (i > 0 && part.slice(0, i).trim() === name) return part.slice(i + 1).trim();
  }
  return null;
}

export async function POST(req: Request) {
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return out({ error: "forbidden" }, 403);
  if (!(await isOwner(cookieOf(req, OWNER_COOKIE), ownerKey()))) return out({ error: "forbidden" }, 403);
  const db = proposalsDb();
  if (!db) return out({ error: "not_set_up" }, 503);
  let body: Record<string, unknown>;
  try { body = (await req.json()) as Record<string, unknown>; } catch { return out({ error: "bad_request" }, 400); }
  const ref = String(body?.ref ?? "");
  const status = String(body?.status ?? "") as Status;
  const note = typeof body?.note === "string" ? body.note.trim().slice(0, LIMITS.note[1]) || null : null;
  if (!REF_RE.test(ref) || !STATUSES.includes(status)) return out({ error: "bad_request" }, 400);
  try {
    return (await decideProposal(db, ref, status, note)) ? out({ ok: true, ref, status }) : out({ error: "not_found" }, 404);
  } catch (e) {
    console.error("proposals: decide failed", e);
    return out({ error: "unavailable" }, 503);
  }
}
