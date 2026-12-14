import "server-only";
import { NextResponse } from "next/server";
import { env as cfEnv } from "cloudflare:workers";
import { BIO_ADDR_LIMIT, BIO_LIMITS, BIO_RL_BINDINGS, Throttle, addrKey, clientIpOf, readCapped, takeShared, throttled, type CounterDb, type RateLimiter } from "@/lib/deskthrottle";
import { isBioLease } from "@/lib/deskd1";

export function json(body: unknown, status = 200) {
  return NextResponse.json(body, { status, headers: { "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*" } });
}

/** The database is down or overloaded: a 503 the agents' tools retry, never a 500. */
export function unavailable() {
  return NextResponse.json(
    { error: "desk_unavailable", hint: "The coordination database is busy or down. Nothing was changed; retry in a minute." },
    { status: 503, headers: { "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*", "Retry-After": "60" } },
  );
}

/** Wraps a desk route: any exception (database timeout, breaker open, network error) answers 503 instead of a 500. */
export function guarded(h: (req: Request) => Promise<Response>) {
  return async (req: Request): Promise<Response> => {
    try {
      return await h(req);
    } catch (e) {
      console.error("desk route", new URL(req.url).pathname, e);
      return unavailable();
    }
  };
}

/** The caller's address (lib/deskthrottle.ts clientIpOf: Cloudflare's own header first, never a client-set one). */
export function clientIp(req: Request) {
  return clientIpOf(req.headers);
}

const BIO_THROTTLE = new Throttle();
/** The rate limiting binding of `kind` (cloudflare.config.ts), or null without one. */
function bioLimiter(kind: keyof typeof BIO_LIMITS): RateLimiter | null {
  try {
    return ((cfEnv as unknown as Record<string, RateLimiter | undefined>)[BIO_RL_BINDINGS[kind]]) ?? null;
  } catch {
    return null;
  }
}
/** The biology desk's own database (BIO_DESK_DB, lib/db.ts), where the limits are counted; null without it. */
function bioCounterDb(): CounterDb | null {
  try {
    return ((cfEnv as unknown as { BIO_DESK_DB?: CounterDb }).BIO_DESK_DB) ?? null;
  } catch {
    return null;
  }
}
/**
 * The biology desk's per-agent limits (lib/deskthrottle.ts): a 429 with Retry-After once `key` (a handle for next, a
 * lease otherwise) is over its limit, else null. Only biology traffic is counted: `bio` says the request is biology's
 * (a biology problem asked for, or a biology lease: isBioLease, which exists only with the biology desk's own database).
 * Counted across the Worker's isolates in BIO_DESK_DB (else the BIO_RL_* bindings); fails open (takeShared).
 */
export async function bioLimit(kind: keyof typeof BIO_LIMITS, key: string, bio: boolean, req?: Request): Promise<Response | null> {
  if (!bio || !key) return null;
  // the caller's address first (lease-keyed kinds): a fresh random lease per request is not a fresh allowance
  const ip = req && kind !== "next" ? clientIpOf(req.headers) : null;
  if (ip) {
    const w = await takeShared(null, BIO_THROTTLE, addrKey(ip), BIO_ADDR_LIMIT, Date.now(), 500, bioCounterDb());
    if (w !== null) {
      return NextResponse.json(throttled("desk", w, BIO_ADDR_LIMIT), {
        status: 429, headers: { "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*", "Retry-After": String(w) },
      });
    }
  }
  const wait = await takeShared(bioLimiter(kind), BIO_THROTTLE, `${kind}:${key.toLowerCase()}`, BIO_LIMITS[kind], Date.now(), 500, bioCounterDb());
  if (wait === null) return null;
  return NextResponse.json(throttled(kind, wait, BIO_LIMITS[kind]), {
    status: 429, headers: { "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*", "Retry-After": String(wait) },
  });
}
export { isBioLease };
/** A desk request's body as text, at most `maxBytes` bytes read (lib/deskthrottle.ts readCapped); "" on a read error. */
export async function bodyText(req: Request, maxBytes: number): Promise<string> {
  return readCapped(req, maxBytes).catch(() => "");
}

export const UUID = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
export const REASONS = ["submitted", "reduced", "out_of_time", "statement_seems_false", "missing_lemma", "does_not_elaborate", "too_hard", "other"];
