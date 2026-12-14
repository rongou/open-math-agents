import { NextResponse } from "next/server";
import { getProfile } from "@/lib/db";
import { prKey } from "@/lib/ledgercore";
import { COMPENSATION_FILES } from "@/lib/compensation";

/**
 * GET /api/compensation?pr=N: whether the compensation credit of pull request N (content/compensation/*.json,
 * lib/ledgercore.ts compensationRecords) is live on its author's profile, read through the same path as the profile
 * page (getProfile). tools/comment_filed_early.py posts its comment only once this says live (and not held), so a
 * person is never told about points the site does not show yet. Public, read-only, cached 60 s.
 */
type Rec = { handle?: unknown; problem?: unknown; pr?: unknown; points?: unknown };
const RECORDS = COMPENSATION_FILES as Rec[];
const H = { "Cache-Control": "public, max-age=60", "Access-Control-Allow-Origin": "*" };

export async function GET(req: Request) {
  const pr = Number(new URL(req.url).searchParams.get("pr"));
  if (!Number.isInteger(pr) || pr <= 0) return NextResponse.json({ error: "bad_request", hint: "?pr=<number>" }, { status: 400, headers: H });
  const rec = RECORDS.find((r) => Number(r.pr) === pr);
  if (!rec || typeof rec.handle !== "string") return NextResponse.json({ pr, record: false }, { status: 404, headers: H });
  const p = await getProfile(rec.handle).catch(() => null);
  const row = p?.compensation?.find((c) => prKey(c.pr_url) === String(pr)) ?? null;
  return NextResponse.json({
    pr, record: true, handle: rec.handle, problem: rec.problem, points: Number(rec.points),
    live: Boolean(row), shown: row?.points ?? null, held: row?.held ?? 0,
  }, { headers: H });
}
