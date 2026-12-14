import { guarded, json } from "@/lib/desk";
import { verifyWorkflowToken } from "@/lib/ghoidc";
import { getPrList } from "@/lib/submissions";
import { cachedJSON } from "@/lib/edgecache";
import { BLOCKERS_MAX, BLOCKERS_TTL, EARLIEST_TTL, PATH_SHAPE_RE, HANDLE_RE, QUEUE_BODY_MAX, earliestCacheKey, earliestView, openPrSet, parseCredits, parseResults, readLimited, restoreGate } from "@/lib/submitcore";
import { mainIndexMaxAgeMs, submitLive, submitLiveStrict, submitRestoreGuard, submitRestoreGuardStrict, submitSeqMark, submitStore } from "@/lib/submitenv";
import { isShorter, mainInvalidateAction, mainStateAction, mainSyncAction, normLen } from "@/lib/mainindex";
import { purgeCandidatesAction, purgeConfirmAction, purgeGate } from "@/lib/mainpurge";

/** A receipt is claimed only once the merger's list of open pull requests is this much newer than it: the batch job then
 * sees every pull request opened before the receipt (the filing order between the two; the listing takes minutes). */
const ORDER_MARGIN_MS = 30 * 60_000;
const LEASE_SECONDS = 3600;     // a claim's files return to the queue if the job neither lands nor rejects them by then
const MAX_FILES = 200, MAX_BYTES = 8_000_000;

/**
 * GET /api/queue: whether the site is live and how many receipts stand where (public; the counts are at most a minute
 * old: up to 30 s in D1SubmitStore.counts and 30 s in the shared cache).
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
  // Only the aggregate is shared. The live switch, restore guard and all claim decisions stay independent.
  const [live, counts] = await Promise.all([submitLive(), cachedJSON("submit-counts-v1", 30, () => store.counts())]);
  return json({ enabled: true, live, counts });
}

/**
 * The batch job's side of the queue (tools/site_batch.sh), only from .github/workflows/batch-pr.yml on main, proved by
 * its GitHub OIDC token: {oidc, action, ...}
 *   claim  {n, claim, main?, noLocal?, needsLocalOnly?}: up to n files (oldest receipt first, whole submissions), this claim's for an hour; none while
 *          the receipt log is closed or behind its checkpoint (lib/submitcore.ts restoreGate)
 *   renew  {claim, detail?}: the claim's lease extended; the receipts it still holds (only those may be landed); with
 *          detail: true, also each one's path, gitBlob, needsLocal and claims (the give-back's read)
 *   report {claim, results: [{seq, outcome: landed|rejected|fault|defer, sha?, reason?, retryAt?, keep?, slow?, runnerFault?, slowPassed?, needsLocal?}]} (on a defer only: slow, its check ran over its time limit, counted for its second try; runnerFault, the checker gave no verdict, counted without spending an attempt; slowPassed, it passed, its counts cleared; needsLocal, it needs a check with Lean on a runner the job may not run, so a claim with noLocal leaves its submission out until a deferral without it)
 *   credit {results: [{seq, credit: ok|held|withheld|owed|refused, due?}]}
 *   owed   {limit}: landed files whose credit is still owed (the sweep)
 *   release {seq}: a MAINTAINER's action (tools/site_batch.sh --release, run by batch-pr.yml's site_release input):
 *          the quarantined receipt (its submission's quarantined receipts) back to the queue; the receipts released
 *   main_state: the record of the site's index of main (lib/mainindex.ts), for the batch job's next sync: {ok, state}
 *          (state.unknownLens: proofs whose normLen is unknown, for the job to read again); 503 when it cannot be read
 *          (never an empty record: the job would send a full load)
 *   main_sync {commit, base, expect?, expectSync?, syncId, seq, observedAt, added: [{path, blob, normLen, addedAt|null}],
 *          removed: [path], reset?, more?}: one chunk of a sync of the site's index of main from base (the
 *          commit it records; null: a full load) to commit, at most MAIN_SYNC_MAX entries a call (more: further chunks
 *          follow); {ok, result: ok|base_mismatch, state} (tools/site_batch.sh main_sync, tools/main_sync.py)
 *   purge_candidates {paths?}: queued receipts the site's index of main says can no longer land, OFFERED to the job
 *          (never rejected on the site's index alone): {ok, candidates: [{seq, path, gitBlob, normLen|null, reason}],
 *          commit, cursor, tail, scanned, bytes, skipped?} (lib/mainpurge.ts; tools/site_batch.sh --main-sync)
 *   purge_confirm {commit?, observedAt?, confirmed: [{seq, path, reason, len?, mainLen?}], cursor?, tail?}: those the job
 *          confirmed on main as it fetched it, rejected if still never claimed, and the offer's cursors stored with them:
 *          {ok, rejected, already_on_main, not_shorter}
 * (purge_*: nothing while the site is not live or its receipt log is being restored: skipped "closed")
 *   main_invalidate {commit, gen, main, observedAt}: the index of that generation made unusable (main rolled back below
 *          it, observed strictly after the record's observation); {ok, result: ok|base_mismatch, state}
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
      // main: the commit of main the job fetched (optional): only an index of exactly that commit rejects a proof as filed
      // early at the claim (lib/submitstore.ts PREREQ_HOLD_MAX_HOURS); anything else, the job decides
      const main = typeof b.main === "string" && /^[0-9a-f]{40}$/.test(b.main) ? b.main : undefined;
      // noLocal (a job that runs no Lean: tools/site_batch.sh SITE_NO_LOCAL_LEAN): the submissions with a file a job gave
      // back for a hosted runner (needsLocal) are left out; echoed, so the job knows they are
      const noLocal = b.noLocal === true;
      // needsLocalOnly (a job with Lean whose checking server is down or full): only the submissions with a file marked
      // needsLocal, checked there; echoed too. Both at once ask for nothing: refused
      const needsLocalOnly = b.needsLocalOnly === true;
      if (noLocal && needsLocalOnly) return json({ error: "bad_request", hint: "noLocal and needsLocalOnly" }, 400);
      // openPrs: every open pull request, [batch] ones included, not rejected, from the merger's list (fresh: getPrList;
      // its `open`, published by /api/pending; none on a list from before it: nothing held), so files deferred behind
      // one still open are not claimed only to be deferred again (lib/submitstore.ts ORDER_HOLD_SECONDS)
      const openPrs = openPrSet(list!.open);
      const started = Date.now();
      let replay = false;
      const files = await store.claim(n, MAX_BYTES, b.claim, LEASE_SECONDS, now, new Date(cutoff).toISOString(),
        { main, noLocal, needsLocalOnly, openPrs, onReplay: () => { replay = true; } }).catch((e: unknown) => {
        // Keep payloads, tokens, file names and raw D1 errors out of this diagnostic.
        const message = String(e);
        const reason = /time.?out|timed out/i.test(message) ? "timeout" : /overload|busy/i.test(message) ? "busy"
          : /too many|limit/i.test(message) ? "limit" : /D1_ERROR/i.test(message) ? "d1" : "other";
        console.error({ event: "queue_claim_failed", reason, replay, elapsedMs: Date.now() - started });
        throw e;
      });
      // A repeated id with no current files can also mean an interrupted or still running
      // request. Never tell the lane that the entire queue is empty in that case.
      const state = files.length ? "assigned" : replay ? "unconfirmed" : "empty";
      return json({ live: true, claim: b.claim, leaseSeconds: LEASE_SECONDS, listAt: list!.at, files,
        claimState: state, claimMs: Date.now() - started,
        ...(state === "unconfirmed" ? { note: "Repeated claim has no confirmed files. Preserve its lease and retry with a fresh id." } : {}),
        ...(noLocal ? { noLocal: true } : {}), ...(needsLocalOnly ? { needsLocalOnly: true } : {}) });
    }
    case "renew": {
      if (typeof b.claim !== "string") return json({ error: "bad_request" }, 400);
      const held = await store.renew(b.claim, LEASE_SECONDS, now);
      // (detail: the give-back's read, tools/site_split.sh split_release: never gated as a claim is (live, restore, list))
      return json({ ok: true, held, ...(b.detail === true ? { detail: await store.heldDetail(b.claim, now) } : {}) });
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
    case "main_state": {
      const r = await mainStateAction(store);
      return json(r.body, r.status);
    }
    case "main_sync": {
      // (whether or not the site is live: the index is main's, and only read by the door while it is fresh)
      const r = await mainSyncAction(store, b, now);
      return json(r.body, r.status);
    }
    case "purge_candidates":
    case "purge_confirm": {
      // the queue's purge, job-confirmed (lib/mainpurge.ts): only while the site is live and its receipt log whole (a
      // restored D1 shows receipts that landed after its snapshot as queued: never offered nor rejected), each read
      // afresh (strict readers: unreadable is not absent); any doubt, nothing. Candidates only from an index observed at
      // most 5 minutes ago (or MAIN_INDEX_MAX_AGE_MS if shorter)
      const whole = purgeGate({ store, live: submitLiveStrict, guard: submitRestoreGuardStrict, seqMark: submitSeqMark, restoreGate });
      const r = b.action === "purge_candidates"
        ? await purgeCandidatesAction(store, b, now, { normLen, isShorter, maxAgeMs: mainIndexMaxAgeMs() }, whole)
        : await purgeConfirmAction(store, b, now, { isShorter }, whole);
      return json(r.body, r.status);
    }
    case "blockers": {
      // the open batches queued receipts wait behind (their filing-order deferral), with how many authors and receipts
      // wait on each, most first: tools/batch_pr.sh --loop takes them first. Cached BLOCKERS_TTL seconds (stale up to
      // 600 s more while one isolate refreshes it); nothing while the site is not live
      if (!(await submitLive())) return json({ live: false, blockers: [] });
      return json(await cachedJSON("queue-blockers-v2", BLOCKERS_TTL, async () =>
        ({ live: true, blockers: await store.blockingBatches(BLOCKERS_MAX) }), { staleFor: 600 }));
    }
    case "main_invalidate": {
      const r = await mainInvalidateAction(store, b, now);
      return json(r.body, r.status);
    }
    default:
      return json({ error: "bad_request", hint: "action: claim | renew | report | credit | owed | release | blockers | main_state | main_sync | main_invalidate | purge_candidates | purge_confirm" }, 400);
  }
}
export const GET = guarded(get);
export const POST = guarded(post);
