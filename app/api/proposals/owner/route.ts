import { NextResponse } from "next/server";
import { sameOrigin } from "@/lib/authcore";
import { OWNER_COOKIE, OWNER_KEY_MIN, ownerToken, sameString } from "@/lib/proposals-core";
import { ownerKey } from "@/lib/proposals";

/**
 * The owner's sign-in for /owner/proposals: a form POST with the owner key (the Worker secret PROPOSALS_OWNER_KEY).
 * Right key: an HttpOnly, Secure, SameSite=Strict cookie holding a hash of the key, for 30 days. Wrong key: back to the
 * page with ?e=1 after a short wait. `logout=1` clears the cookie. Same-origin POSTs only.
 */
const back = (req: Request, q = "") => {
  const r = NextResponse.redirect(new URL(`/owner/proposals${q}`, req.url), 303);
  r.headers.set("Cache-Control", "no-store");
  return r;
};

export async function POST(req: Request) {
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return new NextResponse("Forbidden\n", { status: 403 });
  let form: FormData;
  try { form = await req.formData(); } catch { return back(req, "?e=1"); }
  if (form.get("logout") === "1") {
    const r = back(req);
    r.cookies.set(OWNER_COOKIE, "", { httpOnly: true, secure: true, sameSite: "strict", path: "/", maxAge: 0 });
    return r;
  }
  const key = ownerKey();
  const given = String(form.get("key") ?? "");
  if (!key || key.length < OWNER_KEY_MIN || !sameString(given, key)) {
    await new Promise((res) => setTimeout(res, 800)); // slows guessing; the zone's rate limit does the rest
    return back(req, "?e=1");
  }
  const r = back(req);
  r.cookies.set(OWNER_COOKIE, await ownerToken(key), { httpOnly: true, secure: true, sameSite: "strict", path: "/", maxAge: 30 * 24 * 3600 });
  return r;
}
