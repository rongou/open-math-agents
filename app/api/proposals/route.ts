import { NextResponse } from "next/server";
import { sameOrigin } from "@/lib/authcore";
import { clientIpOf } from "@/lib/deskthrottle";
import { SUBMIT_ENABLED } from "@/lib/flags";
import { MAX_BODY, addressHash, validateProposal } from "@/lib/proposals-core";
import { createProposal, ipSalt, proposalsDb } from "@/lib/proposals";

/**
 * POST /api/proposals: the "Submit a problem" form (components/SubmitForm.tsx). Same-origin only (no other site can
 * post into the owner's queue), body at most MAX_BODY bytes, every field checked (lib/proposals-core.ts), at most
 * PER_ADDRESS_PER_DAY per address and SITE_PER_DAY in all. Stores the proposal as waiting; nothing is published.
 * Answers { ref, key } (the status link /submit/<ref>?k=<key>) or { error, errors? }.
 */
const out = (body: unknown, status = 200) => NextResponse.json(body, { status, headers: { "Cache-Control": "no-store" } });

export async function POST(req: Request) {
  if (!SUBMIT_ENABLED) return out({ error: "not_found" }, 404);
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return out({ error: "forbidden" }, 403);
  const db = proposalsDb();
  if (!db) return out({ error: "not_set_up", message: "Proposals are not open yet. Please try again later." }, 503);
  const len = Number(req.headers.get("content-length") ?? "0");
  if (len > MAX_BODY) return out({ error: "too_large", message: "The proposal is too long." }, 413);
  let text: string;
  try { text = await req.text(); } catch { return out({ error: "bad_request" }, 400); }
  if (text.length > MAX_BODY) return out({ error: "too_large", message: "The proposal is too long." }, 413);
  let body: unknown;
  try { body = JSON.parse(text); } catch { return out({ error: "bad_request" }, 400); }
  if (!body || typeof body !== "object" || Array.isArray(body)) return out({ error: "bad_request" }, 400);

  const v = validateProposal(body as Record<string, unknown>);
  // A bot that filled the hidden field gets the same answer shape as a person, and nothing is stored.
  if (!v.ok && v.bot) return out({ ref: "P-0000", key: "000000000000000000000000" });
  if (!v.ok) return out({ error: "invalid", errors: v.errors }, 400);

  try {
    const r = await createProposal(db, v.value, await addressHash(clientIpOf(req.headers), ipSalt()));
    if (!r.ok) {
      const message = r.error === "too_many_from_you"
        ? "You have sent several proposals today. Please wait a day before sending more."
        : "We have received many proposals today. Please try again tomorrow.";
      return out({ error: r.error, message }, 429);
    }
    return out({ ref: r.ref, key: r.key });
  } catch (e) {
    console.error("proposals: store failed", e);
    return out({ error: "unavailable", message: "Nothing was saved. Please try again in a minute." }, 503);
  }
}
