import { guarded, json } from "@/lib/desk";
import { verifyWorkflowToken } from "@/lib/ghoidc";
import { getPrList } from "@/lib/submissions";
import { cachedJSON } from "@/lib/edgecache";
import { EARLIEST_TTL, PATH_SHAPE_RE, HANDLE_RE, QUEUE_BODY_MAX, earliestCacheKey, earliestView, parseCredits, parseResults, readLimited, restoreGate } from "@/lib/submitcore";
import { submitLive, submitRestoreGuard, submitStore } from "@/lib/submitenv";

/** A receipt is claimed only once the merger's list of open pull requests is this much newer than it: the batch job then
 * sees every pull request opened before the receipt (the filing order between the two; the listing takes minutes). */
const ORDER_MARGIN_MS = 30 * 60_000;
const LEASE_SECONDS = 3600;     // a claim's files return to the queue if the job neither lands nor rejects them by then
const MAX_FILES = 200, MAX_BYTES = 8_000_000;

/**
 * GET /api/queue: whether the site is live and how many receipts stand where (public; the counts are at most a minute
 * old, per isolate: D1SubmitStore.counts).
 * GET /api/queue?view=earliest&paths=<file>,...&by=<author>: for each file, the earliest receipt not yet landed or
 * rejected from another author (the batch job's filing order: an earlier receipt goes before a later pull request);
 * without by=, the earliest and ("other") the earliest from another handle, for any author (the merger asks for up to
 * 200 files at once); nothing while the site is not live (lib/submitcore.ts earliestView). Cached 20 s per set of files
 * and author (lib/submitcore.ts earliestCacheKey).
 */
async function get(req: Request) {
  const store = submitStore();
  const sp = new URL(req.url).searchParams;
  if (sp.get("view") === "earliest") {
    // by= omitted: one answer for every author (per path the earliest and the earliest from another handle)
    const paths = (sp.get("paths") ?? "").split(",").filter(Boolean), by = sp.get("by") ?? "";
    if (!paths.length || paths.length > 200 || !paths.every((p) => PATH_SHAPE_RE.test(p)) || (by !== "" && !HANDLE_RE.test(by))) return json({ error: "bad_request" }, 400);
    const live = store ? await submitLive() : false;
    if (!store || !live) return json(await earliestView(store, live, paths, by));   // (no read at all)
    // Public and unauthenticated: the same set of paths and author is answered from a cache for EARLIEST_TTL seconds
    // (this isolate, then the data centre's), so repeating a request costs no D1 read; a request is at most 200 paths,
    // read 90 at a time (3 queries). A receipt received or decided in the last 20 s may not show yet: the merger asks
    // about pull requests whose checks took minutes, and asks again before it merges a held one.
    return json(await cachedJSON(await earliestCacheKey(paths, by), EARLIEST_TTL, () => earliestView(store, true, paths, by)));
  }
  if (!store) return json({ enabled: false, live: false });
  return json({ enabled: true, live: await submitLive(), counts: await store.counts() });
}

/**
 * The batch job's side of the queue (tools/site_batch.sh), only from .github/workflows/batch-pr.yml on main, proved by
 * its GitHub OIDC token: {oidc, action, ...}
 *   claim  {n, claim}: up to n files (oldest receipt first, whole submissions), this claim's for an hour; none while
 *          the receipt log is closed or behind its checkpoint (lib/submitcore.ts restoreGate)
 *   renew  {claim}: the claim's lease extended; the receipts it still holds (only those may be landed)
 *   report {claim, results: [{seq, outcome: landed|rejected|fault|defer, sha?, reason?, retryAt?}]}
 *   credit {results: [{seq, credit: ok|held|withheld|owed|refused, due?}]}
 *   owed   {limit}: landed files whose credit is still owed (the sweep)
 *   release {seq}: a MAINTAINER's action (tools/site_batch.sh --release, run by batch-pr.yml's site_release input):
 *          the quarantined receipt (its submission's quarantined receipts) back to the queue; the receipts released
 */
async function post(req: Request) {
  const store = submitStore();
  if (!store) return json({ error: "submissions_not_enabled" }, 503);
  // (read before the token can be checked, which it carries: so no more than a report's worth)
  const text = await readLimited(req, QUEUE_BODY_MAX);
  if (text === null) return json({ error: "too_large" }, 413);
  let b: Record<string, unknown> | null = null;
  try { b = JSON.parse(text) as Record<string, unknown> | null; } catch { b = null; }
  if (!b || typeof b !== "object" || Array.isArray(b)) return json({ error: "bad_request" }, 400);
  const claims = await verifyWorkflowToken(b.oidc);
  if (!claims || claims.workflow_ref !== `${claims.repository}/.github/workflows/batch-pr.yml@refs/heads/main`) {
    return json({ error: "unauthorized" }, 401);
  }
  const now = new Date();
  switch (b.action) {
    case "claim": {
      if (!(await submitLive())) return json({ live: false, files: [] });
      // while the receipt log is closed or behind its checkpoint (a restore: docs/site-submissions.md), nothing is claimed
      const gate = await restoreGate(store, await submitRestoreGuard());
      if (gate) return json({ live: true, files: [], note: `nothing is claimed while receipts are refused (${gate.error})` });
      if (typeof b.claim !== "string" || !/^[A-Za-z0-9_-]{8,64}$/.test(b.claim)) return json({ error: "bad_request", hint: "claim: 8-64 [A-Za-z0-9_-]" }, 400);
      const list = await getPrList().catch(() => null);
      const at = list ? Date.parse(list.at) : NaN;
      if (!Number.isFinite(at)) return json({ live: true, files: [], note: "no list of open pull requests: nothing is claimed (filing order)" });
      const n = Math.min(MAX_FILES, Math.max(1, Math.floor(Number(b.n) || 100)));
      // receipts received before the listing began (when the merger says), else 30 minutes before it was published
      const from = list?.listedFrom ? Date.parse(list.listedFrom) : NaN;
      const cutoff = Number.isFinite(from) && from <= at ? from : at - ORDER_MARGIN_MS;
      const files = await store.claim(n, MAX_BYTES, b.claim, LEASE_SECONDS, now, new Date(cutoff).toISOString());
      return json({ live: true, claim: b.claim, leaseSeconds: LEASE_SECONDS, listAt: list!.at, files });
    }
    case "renew": {
      if (typeof b.claim !== "string") return json({ error: "bad_request" }, 400);
      return json({ ok: true, held: await store.renew(b.claim, LEASE_SECONDS, now) });
    }
    case "report": {
      if (typeof b.claim !== "string") return json({ error: "bad_request" }, 400);
      return json({ ok: true, results: await store.report(b.claim, parseResults(b.results), now) });
    }
    case "credit":
      return json({ ok: true, updated: await store.credit(parseCredits(b.results), now) });
    case "release": {
      if (!Number.isSafeInteger(b.seq) || (b.seq as number) <= 0) return json({ error: "bad_request", hint: "seq: a receipt number" }, 400);
      const released = await store.releaseQuarantine(b.seq as number, now);
      return json({ ok: true, released, ...(released.length ? {} : { note: "that receipt is not quarantined" }) });
    }
    case "owed":
      return json({ ok: true, files: await store.owed(now, Math.min(200, Math.max(1, Math.floor(Number(b.limit) || 100)))) });
    default:
      return json({ error: "bad_request", hint: "action: claim | renew | report | credit | owed | release" }, 400);
  }
}
export const GET = guarded(get);
export const POST = guarded(post);
