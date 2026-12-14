/**
 * The submissions store in D1 (its own database, binding SUBMISSIONS): content-addressed files, submissions, nonces and
 * the append-only receipt chain (lib/submitcore.ts). No Workers imports, so tests run it against node:sqlite.
 * The schema is created on first use (CREATE ... IF NOT EXISTS), once per isolate.
 */
import type { MainFile, MainIndexStore, MainInvalidateRequest, MainSnapshot, MainSyncRequest, MainSyncResult, MainSyncState } from "@/lib/mainindex";
import type { prerequisiteOf } from "@/lib/prereq";
import type {
  Blob, CommitLimits, CreditReceipt, CreditState, Hold, PurgeCandidate, PurgeConfirmItem, PurgeConfirmResult, PurgeOffer, QueueFile, QueueResult, QueueStore, Receipt, ReserveLimits, ReserveResult,
  SubmissionRow, SubmitStore,
} from "@/lib/submitcore";

/** The part of the D1 API this store uses. */
export interface D1Like {
  prepare(sql: string): D1Stmt;
  batch(stmts: D1Stmt[]): Promise<unknown[]>;
}
export interface D1Stmt {
  bind(...args: unknown[]): D1Stmt;
  first<T = Record<string, unknown>>(): Promise<T | null>;
  all<T = Record<string, unknown>>(): Promise<{ results: T[] }>;
  run(): Promise<unknown>;
}

/**
 * The filing-order deferrals a claim may hold while their pull request or batch is open (holdBlocked): the reasons
 * "an earlier open batch from another author (#N) ..." and "an earlier open pull request from another author (#N) ...",
 * as SQL over a row of sub_queue (literals: a partial index is used only when the query states its condition).
 */
export const HOLD_RANGES = "((reason >= 'an earlier open batch from another author (#' AND reason < 'an earlier open batch from another author ($')" +
  " OR (reason >= 'an earlier open pull request from another author (#' AND reason < 'an earlier open pull request from another author ($'))";
export const SCHEMA = [
  `CREATE TABLE IF NOT EXISTS sub_receipts (seq INTEGER PRIMARY KEY, received_at TEXT NOT NULL, handle TEXT NOT NULL, path TEXT NOT NULL,
     git_blob TEXT NOT NULL, sha256 TEXT NOT NULL, submission TEXT NOT NULL, sig_digest TEXT NOT NULL, prev_hash TEXT NOT NULL,
     entry_hash TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_receipts_sha ON sub_receipts (sha256, seq)`,
  `CREATE INDEX IF NOT EXISTS sub_receipts_submission ON sub_receipts (submission)`,
  // (a file's contents are written only in the transaction that writes a receipt naming it: commit)
  `CREATE TABLE IF NOT EXISTS sub_blobs (sha256 TEXT PRIMARY KEY, git_blob TEXT NOT NULL, size INTEGER NOT NULL, content TEXT NOT NULL)`,
  `CREATE TABLE IF NOT EXISTS sub_submissions (id TEXT PRIMARY KEY, handle TEXT NOT NULL, received_at TEXT NOT NULL, agent TEXT NOT NULL,
     model TEXT NOT NULL, manifest TEXT NOT NULL, signature TEXT NOT NULL, key_type TEXT NOT NULL, files INTEGER NOT NULL,
     accepted INTEGER NOT NULL, state TEXT NOT NULL, rejected TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_submissions_handle ON sub_submissions (handle COLLATE NOCASE, received_at)`,
  `CREATE TABLE IF NOT EXISTS sub_nonces (handle TEXT NOT NULL COLLATE NOCASE, nonce TEXT NOT NULL, PRIMARY KEY (handle, nonce)) WITHOUT ROWID`,
  // what each submission may add to the store, reserved before anything of it is written (reserve): one row per
  // submission id (handle and nonce), held by one request (token) until it commits ('done', counted for a day) or gives
  // it back (deleted). Rows older than a day are deleted by the next reservation.
  `CREATE TABLE IF NOT EXISTS sub_reserve (key TEXT PRIMARY KEY, token TEXT NOT NULL, handle TEXT NOT NULL COLLATE NOCASE,
     at TEXT NOT NULL, bytes INTEGER NOT NULL, state TEXT NOT NULL) WITHOUT ROWID`,
  `CREATE INDEX IF NOT EXISTS sub_reserve_handle ON sub_reserve (handle, at, state, bytes)`,
  `CREATE INDEX IF NOT EXISTS sub_reserve_at ON sub_reserve (at)`,
  `CREATE INDEX IF NOT EXISTS sub_reserve_state ON sub_reserve (state, bytes)`,
  // the bytes reserved per hour ("YYYY-MM-DDTHH", UTC), all handles together: the site's daily budget reads at most 25
  // of these instead of every reservation of the day. Kept with the reservations, in the same transactions
  `CREATE TABLE IF NOT EXISTS sub_reserve_hours (hour TEXT PRIMARY KEY, bytes INTEGER NOT NULL) WITHOUT ROWID`,
  // a table whose CHECK fails the commit's transaction when the handle's limits are reached (row 1) or the request no
  // longer holds its reservation (row 2)
  `CREATE TABLE IF NOT EXISTS sub_guard (id INTEGER PRIMARY KEY, ok INTEGER NOT NULL CHECK (ok = 1))`,
  // phase 2: the receipts of live submissions, until the batch job lands or rejects them, and their credit
  // state: queued | claimed (claim, claim_until) | landed (landed_sha) | rejected (reason) | quarantined (reason: its
  // claims lapsed too often, below; parked for a maintainer, who releases it: releaseQuarantine)
  // credit (landed only): owed | held (credit_due) | withheld | ok | refused (the ledger refused it for good)
  // (retry_at: a deferred file is claimable again from then; credit_due: held credit's due time, or when owed or withheld
  // credit is tried again)
  `CREATE TABLE IF NOT EXISTS sub_queue (seq INTEGER PRIMARY KEY, submission TEXT NOT NULL, state TEXT NOT NULL,
     claim TEXT, claim_until TEXT, attempts INTEGER NOT NULL DEFAULT 0, reason TEXT, landed_sha TEXT, landed_at TEXT,
     credit TEXT, credit_due TEXT, retry_at TEXT, updated_at TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_queue_state ON sub_queue (state, seq)`,
  // Public counts group by both columns. Avoid visiting each receipt row and sorting a temporary tree.
  `CREATE INDEX IF NOT EXISTS sub_queue_state_credit ON sub_queue (state, credit)`,
  // second tries (tools/site_batch.sh): n = the times a file's check ran over its time limit and it went back to the
  // queue for one more check; f = the times its check ended with no verdict at all (a runner failure, not the file's)
  // and it went back without spending an attempt; at = the latest. Its own table, so no later deferral's reason erases
  // it; the job clears it (slowPassed) once the file passed a check and only went back for another reason.
  `CREATE TABLE IF NOT EXISTS sub_slow (seq INTEGER PRIMARY KEY, n INTEGER NOT NULL DEFAULT 0, f INTEGER NOT NULL DEFAULT 0, at TEXT NOT NULL)`,
  // files a job without Lean (SITE_NO_LOCAL_LEAN: a rented runner, tools/site_batch.sh) gave back for a check on a hosted
  // runner (report: defer with needsLocal): a claim with noLocal leaves their submissions out; a later deferral without
  // needsLocal (a hosted runner had it) clears the mark. Its own table, as sub_slow.
  `CREATE TABLE IF NOT EXISTS sub_needs_local (seq INTEGER PRIMARY KEY, at TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_queue_submission ON sub_queue (submission)`,
  `CREATE INDEX IF NOT EXISTS sub_receipts_path ON sub_receipts (path, seq)`,
  // a claim id is registered once: its first request acquires, any repeat (a retried request) only reads what it holds
  `CREATE TABLE IF NOT EXISTS sub_claim_ids (claim TEXT PRIMARY KEY, at TEXT NOT NULL) WITHOUT ROWID`,
  `CREATE INDEX IF NOT EXISTS sub_queue_credit ON sub_queue (credit, credit_due)`,
  // the filing-order deferrals still waiting (blockingBatches: a range of reasons, read from this index alone)
  `CREATE INDEX IF NOT EXISTS sub_queue_waiting_reason ON sub_queue (reason, seq) WHERE state IN ('queued', 'claimed')`,
  // the filing-order deferrals a claim may hold, by when they are due (holdBlocked: reads only those due, never a scan)
  `CREATE INDEX IF NOT EXISTS sub_queue_hold ON sub_queue (retry_at, seq) WHERE state = 'queued' AND ${HOLD_RANGES}`,
  // A file whose push to main failed keeps its place only so long (report, keep): n refusals with this file alone, since
  // the first of the current run of such deferrals (a gap of KEEP_GAP_HOURS starts a new run), last_at the latest, kept
  // every keep (counted, by time, "lone" or "mark") in that run; lone_since the first of the current unbroken run of
  // "lone" keeps (a gap of KEEP_GAP_HOURS between them starts a new one), lone_at the latest; first_at the first keep of
  // any kind, never reset (KEEP_MAX_HOURS). (kept, lone_since, lone_at and first_at came after the table: init adds
  // them to an older one.)
  `CREATE TABLE IF NOT EXISTS sub_keeps (seq INTEGER PRIMARY KEY, n INTEGER NOT NULL, since TEXT NOT NULL, last_at TEXT NOT NULL,
     kept INTEGER NOT NULL DEFAULT 0, lone_since TEXT, lone_at TEXT, first_at TEXT)`,
  // the claim's own state: when the starvation guard last gave a claim to a refused submission (claim)
  `CREATE TABLE IF NOT EXISTS sub_meta (k TEXT PRIMARY KEY, v TEXT NOT NULL) WITHOUT ROWID`,
  // The claims (anti-copy): a file, its bytes AT its path, is taken while a LIVE receipt of it is queued, claimed or
  // landed; written with the receipt, in its transaction, and given up when that receipt is rejected (report). A shadow
  // receipt never claims: nothing lands from it, and it must not keep anyone's file out. (Phase 1's sub_claims, one
  // claim per distinct bytes from every receipt, shadow ones included, is no longer read.)
  `CREATE TABLE IF NOT EXISTS sub_taken (sha256 TEXT NOT NULL, path TEXT NOT NULL, seq INTEGER NOT NULL, handle TEXT NOT NULL,
     PRIMARY KEY (sha256, path)) WITHOUT ROWID`,
  `CREATE INDEX IF NOT EXISTS sub_taken_seq ON sub_taken (seq)`,
  // (live receipts from before this table get their claims in init: BACKFILLS)
  // Every claim that ever held a receipt (sub_queue.claim keeps the current one only): the batch job believes a landing
  // commit on main for a receipt ("landed earlier", tools/site_batch.sh) only when the claim it names held that receipt,
  // so a commit that merely looks like a landing cannot mark a receipt landed or credit it.
  `CREATE TABLE IF NOT EXISTS sub_claim_files (claim TEXT NOT NULL, seq INTEGER NOT NULL, PRIMARY KEY (seq, claim)) WITHOUT ROWID`,
  // The lapsed leases of each receipt (a claim that held it ran out with no report: its job died, e.g. a runner lost,
  // killed or timed out), counted by the claim that finds them (claim, sweepLapsed): n, and the latest. Not attempts.
  `CREATE TABLE IF NOT EXISTS sub_lapses (seq INTEGER PRIMARY KEY, n INTEGER NOT NULL, last_at TEXT NOT NULL)`,
  // The index of main (lib/mainindex.ts; kept by the batch job, tools/main_sync.py): every statements/, reductions/ and
  // proofs/ *.lean file seen on main, its blob, its length for the shortest-proof rule (norm_len: tools/prooflen.py,
  // null when the job could not read it) and added_at, when the first-parent commit that first added it reached main
  // (from main's whole history, as the job's filed-early check reads it; NULL: unknown; proofs: NULL), written by
  // every load that sends the row (never kept from an earlier one). load_gen: the full load (main_sync.load_gen) whose
  // index holds it; any other value or NULL, not on main (left behind, never read). A full load begins a new load_gen,
  // so emptying the index writes nothing (never a DELETE of every row in one statement).
  `CREATE TABLE IF NOT EXISTS main_files (path TEXT PRIMARY KEY, blob TEXT NOT NULL, norm_len INTEGER, added_at TEXT,
     load_gen INTEGER) WITHOUT ROWID`,
  // (the proofs whose length is unknown, for main_state's backfill list: read without a scan of the index)
  `CREATE INDEX IF NOT EXISTS main_files_nolen ON main_files (load_gen, path) WHERE norm_len IS NULL AND path >= 'proofs/' AND path < 'proofs0'`,
  // the commit of main that main_files describes ('' while none: a full load in progress, or the index invalidated), when
  // a sync last confirmed it (synced_at), the newest observation of main accepted (observed_at, whole seconds: freshness
  // counts from it; obs_commit, the commit of main then observed: commit_sha's once published), gen (bumped by every
  // publish that may change the index and by every reset: lib/mainindex.ts MAIN_GEN_GUARD), load_gen (the full load
  // whose rows are the index), and the sync in chunks in progress (pending, the commit it goes to; pending_at, its
  // latest chunk; sync_id and seq, its id and the last chunk applied, kept after it ends so a retry is recognized)
  `CREATE TABLE IF NOT EXISTS main_sync (k INTEGER PRIMARY KEY CHECK (k = 1), commit_sha TEXT NOT NULL, synced_at TEXT NOT NULL,
     observed_at TEXT, obs_commit TEXT, gen INTEGER NOT NULL DEFAULT 0, load_gen INTEGER NOT NULL DEFAULT 0, pending TEXT,
     pending_at TEXT, sync_id TEXT, seq INTEGER NOT NULL DEFAULT 0)`,
  // filed early (prereqHold, below): each live proof receipt's prerequisite (the statement, or for a step the reduction:
  // lib/prereq.ts prerequisiteOf), written by the claims as they reach new receipts (sub_meta prereq_seq: the last
  // receipt read) and dropped once the receipt is decided, so only outstanding proofs have a row
  `CREATE TABLE IF NOT EXISTS sub_prereq (seq INTEGER PRIMARY KEY, pre TEXT NOT NULL)`,
  // ...and the receipts a proof can wait for (statements/ and reductions/, read by the same claims): only while they are
  // outstanding, or landed within the hold's window and not in the index yet (dropped by the claims' rotating cleanup,
  // sub_meta prereq_wait_gc). The hold reads it by path: never the whole history of a path's receipts
  `CREATE TABLE IF NOT EXISTS sub_prereq_wait (seq INTEGER PRIMARY KEY, path TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_prereq_wait_path ON sub_prereq_wait (path, seq)`,
  // The waste rate of each handle (lower case) (WASTE_*, below), a rolling window of hourly counts ("YYYY-MM-DDTHH",
  // UTC): its files decided (landed, or rejected for a real Lean or lint error: isWaste) in that hour, of them wasted
  // (rejected so). Hours older than WASTE_WINDOW_DAYS are deleted with the handle's next decision; a penalty's window
  // counts only the hours after the latest penalty's (sub_waste.penalized_at).
  `CREATE TABLE IF NOT EXISTS sub_waste_hours (handle TEXT NOT NULL, hour TEXT NOT NULL, decided INTEGER NOT NULL, wasted INTEGER NOT NULL,
     PRIMARY KEY (handle, hour)) WITHOUT ROWID`,
  // A handle's latest penalty: its submissions go to the back of the claims' order until `until`; rate, decided and
  // wasted: the window that set it, at penalized_at.
  `CREATE TABLE IF NOT EXISTS sub_waste (handle TEXT PRIMARY KEY, until TEXT NOT NULL, rate REAL NOT NULL, decided INTEGER NOT NULL,
     wasted INTEGER NOT NULL, penalized_at TEXT NOT NULL) WITHOUT ROWID`,
  // Each unbroken run of a handle's penalties (a renewal while one holds extends it): the keep backstop's clock stops
  // during every run (pauseDays).
  `CREATE TABLE IF NOT EXISTS sub_waste_runs (handle TEXT NOT NULL, since TEXT NOT NULL, until TEXT NOT NULL, PRIMARY KEY (handle, since)) WITHOUT ROWID`,
];
// lib/mainindex.ts MAIN_INDEX_MAX_AGE_MS, MAIN_SYNC_STALE_MS and mainIndexUsable, restated: this module imports no values,
// so the tests load it alone (tests/mainindex.test.mjs checks that the two agree)
const MAIN_MAX_AGE_MS = 30 * 60_000, MAIN_STALE_MS = 15 * 60_000;
function mainUsable(m: { commit_sha: string; observed_at: string | null; pending: string | null }, now: Date, maxAgeMs: number): boolean {
  if (m.pending || !m.commit_sha || typeof m.observed_at !== "string") return false;
  const at = Date.parse(m.observed_at), t = now instanceof Date ? now.getTime() : NaN;
  if (!Number.isFinite(at) || !Number.isFinite(t) || !(maxAgeMs > 0)) return false;
  return t - at <= maxAgeMs && at - t <= 60_000;
}
/**
 * One-time fills of tables added after the queue had rows, run by init only while the table is empty. They used to be
 * part of SCHEMA with the guard NOT EXISTS (SELECT 1 FROM <table>) alone, which D1 still billed as a scan of the joined
 * tables on every isolate start (4 Dec: about 2,000 runs an hour, 55M rows read an hour between the two). The guard
 * stays in each statement, so two isolates starting at once still fill a table once.
 */
const BACKFILLS: [string, string][] = [
  // live receipts from before sub_taken: their claims (a no-op once any claim exists)
  ["sub_taken", `INSERT OR IGNORE INTO sub_taken (sha256, path, seq, handle) SELECT r.sha256, r.path, MIN(r.seq), r.handle FROM sub_receipts r
     JOIN sub_queue q ON q.seq = r.seq WHERE q.state IN ('queued', 'claimed', 'landed') AND NOT EXISTS (SELECT 1 FROM sub_taken)
     GROUP BY r.sha256, r.path`],
  // the claims held before sub_claim_files (a no-op once any is recorded)
  ["sub_claim_files", `INSERT OR IGNORE INTO sub_claim_files (claim, seq) SELECT claim, seq FROM sub_queue WHERE claim IS NOT NULL
     AND NOT EXISTS (SELECT 1 FROM sub_claim_files)`],
];
/** A job's checks fail this many times (faults), and the file is rejected rather than claimed again forever. */
export const MAX_ATTEMPTS = 5;
/** What a receipt says while it waits for its second try (sub_slow): a fixed text, no diagnostics or claim ids. */
export const SECOND_TRY_NOTE = "waiting for a check alone: a check of it ran over its time limit";
/**
 * Lapsed leases (a job that took the files and never reported). The first is usually an outage (a runner lost): the
 * file is claimed again as before, and a lapse is never an attempt. From LAPSES_ALONE lapses on (of any of its receipts),
 * a submission is claimed ALONE, nothing else in that claim, so a submission that stops the runner (a Lean memory
 * blow-up...) costs no other file its claim. After LAPSES_ALONE_MAX more lapses (so while claimed alone) it is
 * QUARANTINED: never claimed again by itself, its path claim (sub_taken) released and out of the filing order, so other
 * receipts at its path, a copy of its file included, go ahead; shown as "quarantined" at /r/<seq> and
 * /api/submissions/<id>; only a maintainer releases it (POST /api/queue {action: "release", seq}: releaseQuarantine).
 */
export const LAPSES_ALONE = 2;
export const LAPSES_ALONE_MAX = 2;
const QUARANTINE_REASON = "quarantined: the batch job's claims of it lapsed with no report " +
  `${LAPSES_ALONE + LAPSES_ALONE_MAX} times, ${LAPSES_ALONE_MAX} of them while it was claimed alone (it may stop the job's runner); ` +
  "parked until a maintainer releases it";
/**
 * A file whose push to main is refused keeps its receipt's place (a deferral: not the author's doing, as far as anyone
 * knows) at most KEEP_MAX refusals with it alone, or KEEP_HOURS of such deferrals; then it is rejected (sent again, it
 * is a new receipt). So one file GitHub always refuses never holds a place, or a path, for good. The batch job reports
 * a keep only for a file it pushed ALONE and saw fail for a reason that is not passing (tools/site_batch.sh): a file
 * left in a refused group, or not reached, or caught by a server error or an outage, is deferred with no keep, so
 * another author's refused files, or GitHub's errors, never start its count or its clock. The bound holds while the job
 * runs more often than every KEEP_GAP_HOURS: a longer pause between keeps starts the count and the clock again.
 */
export const KEEP_MAX = 5, KEEP_HOURS = 24, KEEP_GAP_HOURS = 6;
/**
 * "lone" keeps: a file that failed ALONE in a run where no push to main landed (a server error, or a refusal naming no
 * file), so neither it nor GitHub can be blamed from that run. They add to its keeps (it is claimed after fresher
 * submissions and pushed last, alone) but not to its count; once the first of them is KEEP_LONE_HOURS old (72; the
 * Worker's SUBMIT_KEEP_LONE_HOURS) and the file is still not on main, it is rejected (at its next report, or at the next
 * claim if it is not claimed), like a blocker that never clears (tools/site_batch.sh block). Only an unbroken run of
 * them counts: a gap of KEEP_GAP_HOURS between two starts a new one, and one whose latest is older than KEEP_GAP_HOURS
 * does not end the file (it was tried since and did not fail alone: deferred for another reason, or claimed for no run).
 * So files that fail alone every run, with nothing else landing, end after three days instead of holding claims, and
 * paths, for good; a file that failed alone once, in a short incident, does not. The price:
 * an incident on main alone (server errors on main while other refs take pushes) lasting longer than KEEP_LONE_HOURS
 * rejects the files it caught alone; their authors send them again (an incident that long is noticed).
 */
export const KEEP_LONE_HOURS = 72;
/**
 * The backstop: a receipt that has held any keep (count, time, lone or mark) is rejected once its FIRST keep is
 * KEEP_MAX_HOURS old (96; the Worker's SUBMIT_KEEP_MAX_HOURS), at the next claim or report, its path given up, however
 * its keeps came and went. Every file a job ever pushed in a refused push and did not land so ends within that bound,
 * whatever the claim's order or the push budget did. The price: an innocent file caught by a GitHub incident (or kept
 * waiting behind other files' refusals) for longer than four days is rejected and must be sent again.
 */
export const KEEP_MAX_HOURS = 96;
/**
 * Claim fairness. A submission with a file kept (any keep: it was in a refused push, and maybe failed alone) within
 * KEEP_RECENT_HOURS is "refused"; the others are "clean" (a refusal lapses after a day without keeps). Clean submissions
 * are claimed first, oldest first. While clean
 * submissions wait: all refused submissions together take at most CLAIM_SHARE of a claim's files (never fewer than
 * CLAIM_SHARE_MIN, so small claims are not split up), so sock puppets cannot each take a share; and while other
 * authors wait, one author takes at most that share too, unless it is a fresh submission (none of its files ever kept),
 * first in the claim, that has waited CLAIM_SHARE_WAIT_HOURS since it was received (a large honest submission is not
 * starved; one that was ever kept never gets this, so a sock puppet whose refusal lapsed cannot take whole claims
 * again; it is served by the starvation guard). Starvation guard: the oldest submission ever kept whose latest keep is
 * CLAIM_STARVE_HOURS old goes first, whatever its size (it may take the whole claim), so a large honest submission that
 * was caught once is tried again, and a refused one is tried before its run of lone keeps breaks (KEEP_GAP_HOURS > 2 x
 * CLAIM_STARVE_HOURS); but one a claim, at most once every CLAIM_STARVE_EVERY_MINUTES across all claims (spent only
 * when the claim takes it), and never ahead of a fresh submission that has waited longer than it has, until its first
 * keep is CLAIM_STARVE_OVERDUE_HOURS old: from then on it is not held behind fresh ones (while thousands of fresh
 * receipts wait, one kept only because its claims lapsed was otherwise never tried again and the backstop,
 * KEEP_MAX_HOURS from that first keep, rejected it whole: 4 Dec, 186 files). It still has its turn only through the
 * guard, one a claim, once an interval.
 */
export const KEEP_RECENT_HOURS = 24, CLAIM_SHARE = 0.25, CLAIM_SHARE_MIN = 10, CLAIM_SHARE_WAIT_HOURS = 2, CLAIM_STARVE_HOURS = 2,
  CLAIM_STARVE_EVERY_MINUTES = 60, CLAIM_STARVE_OVERDUE_HOURS = 48;
/**
 * Filed early (the owner's rule, 30 Nov, #146024; tools/verdict_one.sh and tools/site_batch.sh "before the checks"): a
 * new proof received before its statement (or, for a step, its reduction) was on main is rejected for good, unless that
 * prerequisite came in the same submission or the proof's own path is on main (a shorter replacement); sent again once
 * it is on main, it is a new receipt, behind those who waited. So holding such a proof until its prerequisite lands
 * would not save it (its receipt time does not move), and it is not refused at the door either: the site's copy of main
 * (the main index) lags main by up to a sync, and a proof sent the minute its statement merged would be refused wrongly.
 * Instead, at each claim (prereqHold, before the claim is recorded; any error: nothing held or rejected):
 * - REJECTED (no claim spent): a queued proof never claimed yet, which the index shows filed early (prerequisite
 *   added_at > received_at, whole seconds, as the job's t > AT; no exemption), only when the claim names the commit of
 *   main the job fetched (`main`) and the index is complete for exactly that commit: else the job decides, as before.
 *   An unknown first addition (added_at null: the job could not read main's history) never rejects. Every piece of
 *   evidence is checked again inside the write, guarded by the index's generation (MAIN_GEN_GUARD): an index that
 *   changed meanwhile rejects nothing. Only the proofs in the claim's window of the backlog (PREREQ_WINDOW, a rotating
 *   cursor) are looked at: the job rejects the others at its own check.
 * - HELD (not handed out; its submission's other files are): a queued proof never claimed (sub_claim_files) and with no
 *   keep (sub_keeps: a proof the job already handled is never held, so no keep clock runs while it waits), received
 *   within PREREQ_HOLD_MAX_HOURS, whose prerequisite the index does not show on main at all (once it does, known first
 *   addition or not, the index or the job decides) and which waits at the site from another submission, received
 *   before the proof (queued or claimed, or landed after the proof was received and not in the index yet:
 *   sub_prereq_wait; only the latest PREREQ_HOLD_PROBE of them are looked at, else not held): whatever that receipt's
 *   fate, the job would only reject the proof or check it once main has its prerequisite. (Only an earlier receipt: one received after the proof cannot make it on time; and so every wait
 *   points to an earlier receipt, and a held proof never waits, through the filing order, for itself.) A catalogue problem
 *   has no statement file, so "no statement on main" alone never holds or rejects anything. A held proof keeps its place
 *   in the filing order (a later receipt of its path waits behind it) but never keeps its own submission's other files
 *   waiting. Skipped whole while nothing a proof can wait for is outstanding, and while the index is stale, pending or
 *   changing; a claim statement carrying the hold that fails is run again without it.
 * The job's own check stays the authority either way.
 */
export const PREREQ_HOLD_MAX_HOURS = 72;   // (under KEEP_MAX_HOURS: and capped at 3/4 of the store's keepMaxHours)
/**
 * What the filed-early rule reads a proof's prerequisite with (lib/prereq.ts prerequisiteOf) and guards its writes with
 * (lib/mainindex.ts MAIN_GEN_GUARD), passed in by lib/submitenv.ts: this module imports no values (node --test runs it
 * as it is). A store built without them holds and rejects nothing for it (fail open), as before.
 */
export type PrereqHoldDeps = { prerequisiteOf: typeof prerequisiteOf; mainGenGuard: string };
/**
 * prereqHold's budgets, a claim: new receipts read (PREREQ_SCAN); rows of sub_prereq and of sub_prereq_wait looked at
 * by the cleanup, the filed-early search and the hold's switch (PREREQ_WINDOW each, from rotating cursors); filed-early
 * rejections (FILED_EARLY_MAX, one transaction), FILED_EARLY_CHUNK a statement.
 */
const PREREQ_SCAN = 2000, PREREQ_WINDOW = 500, FILED_EARLY_MAX = 200, FILED_EARLY_CHUNK = 50;
/**
 * A hold lookup reads at most PREREQ_HOLD_PROBE receipts of the prerequisite's path in sub_prereq_wait, the latest
 * received before the proof, whatever their state (the bound comes before the state test): decided receipts the cleanup
 * has not reached yet cost a lookup no more than this. If none of them still waits, the proof is not held (fail open:
 * the job decides, as without the rule).
 */
const PREREQ_HOLD_PROBE = 8;
const sec = (x: string) => `CAST(strftime('%s', ${x}) AS INTEGER)`;
/**
 * A main_files row (alias `m`) that is in the index: of the load main_sync records (lib/mainindex.ts: rows of other
 * loads, or removed, keep only their first addition and are not on main). Every read of main_files here carries it.
 */
const onMain = (m: string) => `${m}.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1)`;
/**
 * Held (PREREQ_HOLD_MAX_HOURS): the queue row `q` and receipt `r` named (fixed aliases, written by claim() only);
 * ?<since> the window's start, ?<gen> the index generation prereqHold read (guard: lib/mainindex.ts MAIN_GEN_GUARD, its
 * one parameter). The guard and the receipt's own tests first, then main_files by primary key, then the prerequisite's
 * receipts waiting: at most PREREQ_HOLD_PROBE rows of sub_prereq_wait by (path, seq), each then by primary key. (No test
 * of the proof's own submission: a proof whose prerequisite came in its own submission never gets a sub_prereq row.)
 */
const prereqHeld = (q: string, r: string, guard: string, since: number, gen: number) => `EXISTS (SELECT 1 FROM sub_prereq hp WHERE hp.seq = ${q}.seq
          AND ${q}.state = 'queued' AND ${r}.received_at > ?${since} AND ${guard.replace("?", `?${gen}`)}
          AND NOT EXISTS (SELECT 1 FROM sub_claim_files hcf WHERE hcf.seq = ${q}.seq)
          AND NOT EXISTS (SELECT 1 FROM sub_keeps hk WHERE hk.seq = ${q}.seq)
          AND NOT EXISTS (SELECT 1 FROM main_files hm WHERE hm.path = hp.pre AND ${onMain("hm")})
          AND NOT EXISTS (SELECT 1 FROM main_files ho WHERE ho.path = ${r}.path AND ${onMain("ho")})
          AND EXISTS (SELECT 1 FROM (SELECT hw.seq FROM sub_prereq_wait hw WHERE hw.path = hp.pre AND hw.seq < ${q}.seq ORDER BY hw.seq DESC LIMIT ${PREREQ_HOLD_PROBE}) hx
                CROSS JOIN sub_queue hq ON hq.seq = hx.seq
                WHERE hq.submission != ${q}.submission AND (hq.state IN ('queued', 'claimed') OR (hq.state = 'landed' AND hq.landed_at > ${r}.received_at))))`;
/**
 * Fair share between handles: the claim's candidates (the oldest 200 claimable submissions) are taken in turns, each
 * handle's oldest submission first, then each one's second, and so on (round robin, oldest first within a turn), so one
 * handle's bulk dump cannot fill the candidates and every claim (the per-author share above applied only among the 200
 * oldest: one handle with thousands of files waiting was the only author there and took whole claims).
 *
 * Waste rate: a handle whose files, over at least WASTE_MIN_DECIDED decided within the last WASTE_WINDOW_DAYS (a rolling
 * window of hours, those since its latest penalty began only), were rejected more than WASTE_RATE of the time for a real Lean or lint error (isWaste) goes to the back of
 * the claim's order for WASTE_PENALTY_HOURS: its submissions are claimed only when no other handle's are claimable
 * (deprioritized, never dropped or rejected for it), and it sees that on its submissions (submission: "waste"). Decided:
 * landed, or rejected for such an error; nothing else counts at all (timeouts, faults, kills, filed early, already on
 * main, already proved, a prerequisite not on main yet, push refusals, lapses: races or the site's own doing). A penalty starts a new window, so the handle must waste again over WASTE_MIN_DECIDED files to be penalized
 * again.
 */
export const WASTE_MIN_DECIDED = 50, WASTE_RATE = 0.9, WASTE_PENALTY_HOURS = 72, WASTE_WINDOW_DAYS = 7;
/**
 * The keep backstop's pause (KEEP_MAX_HOURS, overKept/expireKept), in days, as SQL: a deprioritized handle's receipts
 * wait at the back, maybe for a whole run of penalties, so the backstop moves back by every part of the handle's runs
 * (sub_waste_runs) after the receipt's first keep (the clock stops while the handle is deprioritized). (A receipt whose
 * backstop passed before a run began is gone by then: no run after it is counted for it.)
 */
// A run counts only if it began before the receipt's backstop, as already shifted by the earlier runs (runs never
// overlap: tallyWaste extends the open run), so a penalty after the receipt would have expired does not revive it.
const pauseDays = (first: string, handle: string, maxHours: number) => {
  const h = Number(maxHours);
  return `COALESCE((SELECT SUM(julianday(x.until) - MAX(julianday(${first}), julianday(x.since))) FROM sub_waste_runs x
     WHERE x.handle = lower(${handle}) AND x.until > ${first}
       AND julianday(x.since) < julianday(${first}) + ${h} / 24.0 + COALESCE((SELECT SUM(julianday(y.until)
         - MAX(julianday(${first}), julianday(y.since))) FROM sub_waste_runs y
         WHERE y.handle = x.handle AND y.until > ${first} AND y.since < x.since), 0)), 0)`;
};
/**
 * Whether the receipt `seq` (SQL) is past its keep backstop at `now` (SQL), its pause included (pauseDays): checked
 * again inside the statement that rejects it, so a penalty committed between the backstop's read and its write (a run
 * that began before the deadline) moves the deadline back instead of the receipt being ended.
 */
const pastBackstop = (seq: string, now: string, maxHours: number) => `EXISTS (SELECT 1 FROM sub_keeps bk JOIN sub_receipts br ON br.seq = bk.seq
  WHERE bk.seq = ${seq} AND julianday(${now}) >= julianday(COALESCE(bk.first_at, bk.since)) + ${Number(maxHours)} / 24.0
    + ${pauseDays("COALESCE(bk.first_at, bk.since)", "br.handle", maxHours)})`;
/**
 * A Lean error, as tools/check.sh reports it (the batch job passes check.sh's reason on): "does not compile" is Lean's
 * exit 1 only (any other exit, an out-of-memory kill or a signal, is "does not compile (exit N)": not counted), errors in
 * Lean's output, forbidden axioms. Not "timeout: ...", not a missing axiom report.
 */
const LEAN_ERRORS = [/^does not compile$/, /^compiler reported errors$/, /^uses forbidden axioms: /];
/**
 * Lint errors (tools/lint.py: "lint: " + its errors joined by "; ") that are not the submitter's waste: a prerequisite,
 * problem or step not on main yet. lint.py reports these first, before any error that quotes the file, so only the
 * FIRST error is matched (the file's text cannot fake one), by its start (the batch job cuts a reason at 300
 * characters). Every other lint error is the author's, a statement that no longer matches included (lint.py gives the
 * same message for a missing or duplicate theorem, so it cannot be told apart).
 */
const LINT_PREREQUISITE = [
  /^\S+ is not a problem waiting for a statement/, /^\S+ has no Lean statement yet: send statements\//,
  /^reductions\/\S+\.lean does not declare H\d+: check the target step/, /^a step needs its reduction merged first: wait for reductions\//,
  /^unknown problem or step id /, /^unknown reduction target /,
];
/** Whether a rejection reason is the submitter's waste (WASTE_*): a real Lean error, or a lint error of its own. */
export const isWaste = (reason: string | null | undefined) => {
  const r = reason ?? "";
  if (LEAN_ERRORS.some((re) => re.test(r))) return true;
  if (!r.startsWith("lint: ")) return false;
  return !LINT_PREREQUISITE.some((re) => re.test(r.slice(6)));
};
/** Columns added to sub_keeps after it was first created (init adds those missing, e.g. on staging). */
const KEEP_COLUMNS: [string, string][] = [["kept", "INTEGER NOT NULL DEFAULT 0"], ["lone_since", "TEXT"], ["lone_at", "TEXT"], ["first_at", "TEXT"]];
const COUNTS_TTL_MS = 30_000; // the public route shares a copy for another 30 s at most
/** The purge's candidates (purgeCandidates): the newest receipts of each path named that it reads (older ones: the sweep). */
const PURGE_PER_PATH = 16;
/** The oldest index the purge acts on by default (lib/mainpurge.ts PURGE_MAX_AGE_MS, which the route passes). */
const PURGE_MAX_AGE_MS = 5 * 60_000;
/** The purge's candidates and confirmations (purgeCandidates, purgeConfirm): receipts that nothing but their bytes decides
 * (queued, never claimed, lapsed, tried, deferred or kept), and a statement or reduction only once no other receipt of
 * its submission is waiting (queued, claimed, quarantined: a proof filed with it needs it). q: sub_queue, r: sub_receipts. */
const PURGE_ELIG = `q.state = 'queued' AND q.attempts = 0 AND q.reason IS NULL AND q.retry_at IS NULL
  AND NOT EXISTS (SELECT 1 FROM sub_claim_files cf WHERE cf.seq = q.seq)
  AND NOT EXISTS (SELECT 1 FROM sub_lapses l WHERE l.seq = q.seq) AND NOT EXISTS (SELECT 1 FROM sub_keeps k WHERE k.seq = q.seq)`;
const PURGE_LONE = `(substr(r.path, 1, 7) = 'proofs/' OR NOT EXISTS (SELECT 1 FROM sub_queue o
  WHERE o.submission = q.submission AND o.seq <> q.seq AND o.state NOT IN ('landed', 'rejected')))`;
const changes = (out: unknown) => {
  const o = out as { meta?: { changes?: number }; changes?: number | bigint } | null;
  return Number(o?.meta?.changes ?? o?.changes ?? 0);
};
const ZERO = "0".repeat(64);
const takenKey = (sha256: string, path: string) => `${sha256} ${path}`;

type ReceiptRow = {
  seq: number; received_at: string; handle: string; path: string; git_blob: string; sha256: string; submission: string;
  sig_digest: string; prev_hash: string; entry_hash: string;
};
export const toReceipt = (r: ReceiptRow): Receipt => ({
  seq: r.seq, receivedAt: r.received_at, handle: r.handle, path: r.path, gitBlob: r.git_blob, sha256: r.sha256,
  submission: r.submission, sigDigest: r.sig_digest, prevHash: r.prev_hash, entryHash: r.entry_hash,
});

type QueueRow = ReceiptRow & { agent: string; model: string; content: string; state?: string; landed_sha?: string | null; refused?: number | null; claims?: string | null; slow?: number | null; runner_faults?: number | null; attempts?: number | null; needs_local?: number | null };
const toQueueFile = (r: QueueRow): QueueFile => ({
  seq: Number(r.seq), path: r.path, gitBlob: r.git_blob, sha256: r.sha256, content: r.content, handle: r.handle,
  receivedAt: r.received_at, submission: r.submission, agent: r.agent, model: r.model, entryHash: r.entry_hash,
  ...(Number(r.refused ?? 0) > 0 ? { refused: Number(r.refused) } : {}),
  ...(r.claims !== undefined ? { claims: String(r.claims ?? "").split(" ").filter(Boolean).sort() } : {}),
  ...(r.slow !== undefined ? { slow: Number(r.slow ?? 0) } : {}),
  ...(r.attempts !== undefined ? { attempts: Number(r.attempts ?? 0) } : {}),
  ...(r.runner_faults !== undefined ? { runnerFaults: Number(r.runner_faults ?? 0) } : {}),
  ...(Number(r.needs_local ?? 0) > 0 ? { needsLocal: true } : {}),
});
// (refused: the keeps of the file's push in the current run of them, counted or by time, sub_keeps; the batch job pushes
// such files last, each alone)
const QUEUE_SELECT = `SELECT r.*, s.agent, s.model, b.content, q.state, q.landed_sha, k.kept AS refused FROM sub_queue q
  JOIN sub_receipts r ON r.seq = q.seq JOIN sub_submissions s ON s.id = r.submission JOIN sub_blobs b ON b.sha256 = r.sha256
  LEFT JOIN sub_keeps k ON k.seq = q.seq`;
/** QUEUE_SELECT plus when the landing was recorded (receiptForCredit: a credit is scored at its landing time). */
const CREDIT_SELECT = QUEUE_SELECT.replace("q.landed_sha,", "q.landed_sha, q.landed_at,");

// An observation of main as the store keeps it: whole seconds (the job's are; never sub-second, so the job's own
// comparison, in seconds, is the store's), never after now (a clock ahead is not believed).
function observedSecond(t: string, now: Date): string {
  const s = (x: number) => new Date(Math.floor(x / 1000) * 1000).toISOString();
  const a = Date.parse(t), b = now.getTime();
  return s(Number.isFinite(a) && a < b ? a : b);
}
// The strict order of observations (c: the parameter of the commit observed, t: of when): the record's newest
// observation is older, or of the same second and of the same commit. Two observations of different commits in the same
// second are unordered: neither moves the record.
const mainFresh = (c: string, t: string) => `NOT EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND observed_at IS NOT NULL AND
  (observed_at > ${t} OR (observed_at = ${t} AND COALESCE(NULLIF(obs_commit, ''), commit_sha) <> ${c})))`;
/** The batch a deferral reason waits behind (tools/site_batch.sh's filing-order reasons): group 1, its number. */
export const BLOCKER_RE = /^(?:an earlier open batch from another author|an open batch from another author opened before this file was received) \(#([1-9][0-9]{0,8})\)/;
/** The two filing-order reasons (tools/site_batch.sh), up to the batch's number: the ranges blockingBatches reads. */
export const BLOCKER_HAS = "an earlier open batch from another author (#";
export const BLOCKER_UNREAD = "an open batch from another author opened before this file was received (#";
/** The filing-order reason for an earlier open pull request (tools/site_batch.sh), up to its number. */
export const BLOCKER_PR = "an earlier open pull request from another author (#";
/**
 * A filing-order deferral (BLOCKER_HAS, BLOCKER_PR; not BLOCKER_UNREAD) whose retry time has come while the pull request or
 * batch it waits behind is still on the merger's list of open pull requests waits ORDER_HOLD_SECONDS more, at each claim
 * (holdBlocked): a claim takes the oldest receipts first, and those would only be deferred again (9 Dec: 75 of 81 and 92 of
 * 100 claimed files deferred in the claim job; claims at 08:41 and 09:43 both began at receipt 7581, one at 15:35 at 6027,
 * after the 6 h retry). Not held: a receipt first claimed ORDER_HOLD_WEEK_MARGIN short of a week ago or earlier (the job's
 * week rule, tools/site_batch.sh block, decides it), nor any file of a submission with another file due and not held (a
 * submission is claimed whole: its other files are not kept waiting behind it). At most ORDER_HOLD_SCAN rows returned a
 * claim (the due rows read by sub_queue_hold, the week test before the limit).
 */
/** SQL: true when a claim id's 14 digits after its "c" are no real UTC time (month 13, Feb 30, hour 24, second 60...):
 *  the time read back through strftime, normalized by a modifier ('+0 seconds': without one SQLite keeps 24:00), must
 *  be the same digits. */
export const claimTimeBad = (col: string) =>
  `strftime('%Y%m%d%H%M%S', substr(${col}, 2, 4) || '-' || substr(${col}, 6, 2) || '-' || substr(${col}, 8, 2) || ' ' || ` +
  `substr(${col}, 10, 2) || ':' || substr(${col}, 12, 2) || ':' || substr(${col}, 14, 2), '+0 seconds') IS NOT substr(${col}, 2, 14)`;
/** tools/site_batch.sh defer_dependents: a file deferred only because its statement or reduction waits. */
export const DEPENDENT_WAIT_RE = /^its ((?:statements|reductions)\/[A-Za-z0-9_.'-]+\.lean) waits$/;
export const ORDER_HOLD_SECONDS = 3600, ORDER_HOLD_SCAN = 5000, ORDER_HOLD_WEEK_MARGIN = 2 * 3600, HOLD_CHUNK = 500;
export class D1SubmitStore implements SubmitStore, QueueStore, MainIndexStore {
  private ready: Promise<void> | null = null;
  private countsMem: { at: number; counts: Record<string, number> } | null = null;
  private countsLoading: Promise<Record<string, number>> | null = null;
  private db: D1Like;
  private loneHours: number;
  private maxHours: number;
  private mainMaxAgeMs: number | undefined;
  private prereqDeps: PrereqHoldDeps | null;
  constructor(db: D1Like, opts: { keepLoneHours?: number; keepMaxHours?: number; mainIndexMaxAgeMs?: number; prereqHold?: PrereqHoldDeps } = {}) {
    this.db = db;
    this.mainMaxAgeMs = opts.mainIndexMaxAgeMs && opts.mainIndexMaxAgeMs > 0 ? opts.mainIndexMaxAgeMs : undefined;   // (mainSnapshot's default)
    this.prereqDeps = opts.prereqHold ?? null;
    this.loneHours = opts.keepLoneHours && opts.keepLoneHours > 0 ? opts.keepLoneHours : KEEP_LONE_HOURS;
    this.maxHours = opts.keepMaxHours && opts.keepMaxHours > 0 ? opts.keepMaxHours : KEEP_MAX_HOURS;
  }
  init() {
    this.ready ??= (async () => {
      await this.db.batch(SCHEMA.map((s) => this.db.prepare(s)));
      for (const [table, fill] of BACKFILLS) {
        if (await this.db.prepare(`SELECT 1 FROM ${table} LIMIT 1`).first()) continue;
        await this.db.prepare(fill).run();
      }
      // a sub_keeps from before its later columns (CREATE TABLE IF NOT EXISTS leaves it as it was): add them
      const cols = new Set(((await this.db.prepare("PRAGMA table_info(sub_keeps)").all<{ name: string }>()).results ?? []).map((c) => c.name));
      for (const [c, def] of KEEP_COLUMNS) {
        if (cols.has(c)) continue;
        try { await this.db.prepare(`ALTER TABLE sub_keeps ADD COLUMN ${c} ${def}`).run(); }
        catch (e) { if (!/duplicate column/i.test(String(e))) throw e; }   // another isolate added it meanwhile
      }
      await this.db.prepare("CREATE INDEX IF NOT EXISTS sub_keeps_lone ON sub_keeps (lone_since)").run();
    })().then(() => undefined, (e) => { this.ready = null; throw e; });
    return this.ready;
  }
  async head() {
    await this.init();
    const r = await this.db.prepare("SELECT seq, entry_hash, received_at FROM sub_receipts ORDER BY seq DESC LIMIT 1")
      .first<{ seq: number; entry_hash: string; received_at: string }>();
    return r ? { seq: Number(r.seq), hash: r.entry_hash, receivedAt: r.received_at } : { seq: 0, hash: ZERO };
  }
  async receiptHash(seq: number) {
    await this.init();
    const r = await this.db.prepare("SELECT entry_hash FROM sub_receipts WHERE seq = ?").bind(seq).first<{ entry_hash: string }>();
    return r ? r.entry_hash : null;
  }
  async firstReceipts(files: { sha256: string; path: string }[], by: { handle: string; live: boolean }) {
    await this.init();
    const out = new Map<string, { seq: number; handle: string; landed: boolean }>();
    // only the (hash, path) pairs asked about, joined to a VALUES list: a hash sent at many paths (its claims and
    // receipts at all of them) is never read whole. sub_taken is keyed by (sha256, path); the receipts are looked up by
    // path (sub_receipts_path: a path has few receipts), not by hash (one hash may have thousands). 45 pairs a statement
    // (2 parameters each, under D1's 100).
    const pairs = [...new Map(files.map((f) => [takenKey(f.sha256, f.path), f])).values()];
    for (let i = 0; i < pairs.length; i += 45) {
      const chunk = pairs.slice(i, i + 45), vals = chunk.map(() => "(?, ?)").join(","), args = chunk.flatMap((f) => [f.sha256, f.path]);
      const r = await this.db.prepare(
        `SELECT t.sha256, t.path, t.seq, t.handle, q.state FROM (VALUES ${vals}) AS v
         JOIN sub_taken t ON t.sha256 = v.column1 AND t.path = v.column2 LEFT JOIN sub_queue q ON q.seq = t.seq`,
      ).bind(...args).all<{ sha256: string; path: string; seq: number; handle: string; state: string | null }>();
      for (const row of r.results) out.set(takenKey(row.sha256, row.path), { seq: Number(row.seq), handle: row.handle, landed: row.state === "landed" });
      if (by.live) continue;
      // shadow: the sender's own earlier receipt of the same file is "already received" (a resend adds nothing); it
      // claims nothing, so no one else's file is kept out by it
      const own = await this.db.prepare(
        `SELECT r.sha256, r.path, MIN(r.seq) AS seq, r.handle FROM (VALUES ${vals}) AS v
         JOIN sub_receipts r INDEXED BY sub_receipts_path ON r.path = v.column2 AND r.sha256 = v.column1
         WHERE r.handle = ? COLLATE NOCASE GROUP BY r.sha256, r.path`,
      ).bind(...args, by.handle).all<{ sha256: string; path: string; seq: number; handle: string }>();
      for (const row of own.results) {
        const k = takenKey(row.sha256, row.path);
        if (!out.has(k)) out.set(k, { seq: Number(row.seq), handle: row.handle, landed: false });
      }
    }
    return out;
  }
  async recent(handle: string, sinceIso: string) {
    await this.init();
    const r = await this.db.prepare(
      "SELECT COUNT(*) AS n, COALESCE(SUM(files), 0) AS f FROM sub_submissions WHERE handle = ? COLLATE NOCASE AND received_at >= ?",
    ).bind(handle, sinceIso).first<{ n: number; f: number }>();
    return { submissions: Number(r?.n ?? 0), files: Number(r?.f ?? 0) };
  }
  async hasNonce(handle: string, nonce: string) {
    await this.init();
    return Boolean(await this.db.prepare("SELECT 1 AS x FROM sub_nonces WHERE handle = ? AND nonce = ?").bind(handle, nonce).first());
  }
  async reserve(handle: string, hold: Hold, bytes: number, now: Date, l: ReserveLimits): Promise<ReserveResult> {
    await this.init();
    const nowIso = now.toISOString(), stale = "key = ?1 AND state = 'held' AND at < ?2";
    // ONE batch (a transaction; D1 runs a database's writes one at a time) that decides and writes: the handle's
    // submissions this hour (committed, plus reservations still held: requests in flight), its bytes today, and the
    // site's bytes today from the hourly totals (sub_reserve_hours: at most 25 rows read, however many reservations).
    // A key held by a request that never finished (stale) is given back first, so the same manifest can take it.
    const out = await this.db.batch([
      this.db.prepare("DELETE FROM sub_reserve WHERE at < ?").bind(l.sinceDay),
      this.db.prepare("DELETE FROM sub_reserve_hours WHERE hour < substr(?, 1, 13)").bind(l.sinceDay),
      this.db.prepare(
        `UPDATE sub_reserve_hours SET bytes = bytes - (SELECT bytes FROM sub_reserve WHERE ${stale})
         WHERE hour = (SELECT substr(at, 1, 13) FROM sub_reserve WHERE ${stale})`,
      ).bind(hold.key, l.staleBefore),
      this.db.prepare(`DELETE FROM sub_reserve WHERE ${stale}`).bind(hold.key, l.staleBefore),
      this.db.prepare(
        `INSERT OR IGNORE INTO sub_reserve (key, token, handle, at, bytes, state) SELECT ?1, ?2, ?3, ?4, ?5, 'held'
         WHERE (SELECT COUNT(*) FROM sub_submissions WHERE handle = ?3 COLLATE NOCASE AND received_at >= ?6)
             + (SELECT COUNT(*) FROM sub_reserve WHERE handle = ?3 AND at >= ?6 AND state = 'held') < ?8
           AND (SELECT COALESCE(SUM(bytes), 0) FROM sub_reserve WHERE handle = ?3 AND at >= ?7) + ?5 <= ?9
           AND (SELECT COALESCE(SUM(bytes), 0) FROM sub_reserve_hours WHERE hour >= substr(?7, 1, 13)) + ?5 <= ?10`,
      ).bind(hold.key, hold.token, handle, nowIso, bytes, l.sinceHour, l.sinceDay, l.perHour, l.bytesPerDay, l.siteBytesPerDay),
      this.db.prepare(
        `INSERT INTO sub_reserve_hours (hour, bytes) SELECT substr(?1, 1, 13), ?2
         WHERE EXISTS (SELECT 1 FROM sub_reserve WHERE key = ?3 AND token = ?4)
         ON CONFLICT (hour) DO UPDATE SET bytes = bytes + excluded.bytes`,
      ).bind(nowIso, bytes, hold.key, hold.token),
      // what every request in flight may still write (this one included): their files are not in the database yet
      this.db.prepare("SELECT COALESCE(SUM(bytes), 0) AS held FROM sub_reserve WHERE state = 'held'"),
    ]);
    if (changes(out[4]) > 0) {
      // the hard cap: the database's size as D1 reports it after this batch (meta.size_after), plus what the
      // reservations held now (this one's and those of requests in flight, counted in the same transaction) may still
      // add. Past it nothing more is received, whatever the daily budgets allow. Of two requests near the cap, the later
      // batch sees the earlier one held or committed, so together they never pass it (both may be refused).
      // Fail closed: no size from D1 (no statement's meta.size_after a number) or no total of what is held, and the
      // cap cannot be checked, so nothing is received. The size is the largest any statement of the batch reports.
      // (numbers only: Number(null) would be 0, a size that skips the cap)
      const num = (v: unknown) => (typeof v === "number" && Number.isFinite(v) ? v : NaN);
      const sizes = (out as { meta?: { size_after?: unknown } }[]).map((r) => num(r?.meta?.size_after)).filter(Number.isFinite);
      const size = sizes.length ? Math.max(...sizes) : NaN;
      const held = num((out[6] as { results?: { held?: unknown }[] } | null)?.results?.[0]?.held);
      const refuse = !Number.isFinite(size) || !Number.isFinite(held) ? "size_unknown" : size + held > l.dbMaxBytes ? "db_full" : null;
      if (refuse) {
        // given back; if that fails too, the row lapses (counted, never stored) and the refusal stands
        try { await this.unreserve(hold); } catch { /* the refusal stands */ }
        return refuse;
      }
      return "ok";
    }
    // refused: say why (reads only; the decision above stands)
    const cur = await this.db.prepare("SELECT state FROM sub_reserve WHERE key = ?").bind(hold.key).first<{ state: string }>();
    if (cur?.state === "done") return "replay";
    if (cur) return "in_progress";   // (a stale one was given back above)
    const n = await this.db.prepare(
      `SELECT (SELECT COUNT(*) FROM sub_submissions WHERE handle = ?1 COLLATE NOCASE AND received_at >= ?2)
            + (SELECT COUNT(*) FROM sub_reserve WHERE handle = ?1 AND at >= ?2 AND state = 'held') AS hour,
         (SELECT COALESCE(SUM(bytes), 0) FROM sub_reserve WHERE handle = ?1 AND at >= ?3) AS mine`,
    ).bind(handle, l.sinceHour, l.sinceDay).first<{ hour: number; mine: number }>();
    if (Number(n?.hour ?? 0) >= l.perHour) return "hour";
    if (Number(n?.mine ?? 0) + bytes > l.bytesPerDay) return "handle_bytes";
    return "site_bytes";
  }
  /** Gives back a reservation this request (its token) still holds, and its bytes in the hourly totals. */
  async unreserve(hold: Hold) {
    await this.init();
    const mine = "key = ?1 AND token = ?2 AND state = 'held'";
    await this.db.batch([
      this.db.prepare(
        `UPDATE sub_reserve_hours SET bytes = bytes - (SELECT bytes FROM sub_reserve WHERE ${mine})
         WHERE hour = (SELECT substr(at, 1, 13) FROM sub_reserve WHERE ${mine})`,
      ).bind(hold.key, hold.token),
      this.db.prepare(`DELETE FROM sub_reserve WHERE ${mine}`).bind(hold.key, hold.token),
    ]);
  }
  async commit(sub: SubmissionRow, nonce: string, receipts: Receipt[], limits: CommitLimits, blobs: Blob[], hold: Hold): Promise<"ok" | "conflict" | "replay" | "quota" | "lost"> {
    await this.init();
    const stmts = [
      // first, this request's reservation (its token, still held): else the transaction fails and nothing is written
      this.db.prepare(
        "INSERT OR REPLACE INTO sub_guard (id, ok) VALUES (2, (SELECT COUNT(*) FROM sub_reserve WHERE key = ? AND token = ? AND state = 'held'))",
      ).bind(hold.key, hold.token),
      this.db.prepare("UPDATE sub_reserve SET state = 'done' WHERE key = ? AND token = ?").bind(hold.key, hold.token),
      // the new files, in the same transaction as the receipts that name them: a refused commit (the limits, a replay, a
      // moved chain) leaves none behind. One statement per file, each value under D1's 2 MB (LIMITS.fileBytes)
      ...blobs.map((b) => this.db.prepare("INSERT OR IGNORE INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)")
        .bind(b.sha256, b.gitBlob, b.size, b.content)),
      this.db.prepare("INSERT INTO sub_nonces (handle, nonce) VALUES (?, ?)").bind(sub.handle, nonce),
      this.db.prepare(
        `INSERT INTO sub_submissions (id, handle, received_at, agent, model, manifest, signature, key_type, files, accepted, state, rejected)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
      ).bind(sub.id, sub.handle, sub.receivedAt, sub.agent, sub.model, sub.manifest, sub.signature, sub.keyType, sub.files, sub.accepted, sub.state, JSON.stringify(sub.rejected)),
      // seq is the primary key: if another submission took the next numbers since head() was read, this whole batch
      // fails and the caller re-reads the head and seals its receipts again; so every receipt names the hash before it
      ...receipts.map((r) => this.db.prepare(
        `INSERT INTO sub_receipts (seq, received_at, handle, path, git_blob, sha256, submission, sig_digest, prev_hash, entry_hash)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
      ).bind(r.seq, r.receivedAt, r.handle, r.path, r.gitBlob, r.sha256, r.submission, r.sigDigest, r.prevHash, r.entryHash)),
      // live: the claims (a file another submission receipted meanwhile fails the whole transaction, decided again by
      // the caller); a shadow receipt claims nothing
      ...(sub.state === "live" ? receipts.map((r) => this.db.prepare(
        "INSERT INTO sub_taken (sha256, path, seq, handle) VALUES (?, ?, ?, ?)",
      ).bind(r.sha256, r.path, r.seq, r.handle)) : []),
      // live: each receipt joins the batch job's queue (phase 2), in the same transaction
      ...(sub.state === "live" ? receipts.map((r) => this.db.prepare(
        "INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, ?, 'queued', ?)",
      ).bind(r.seq, r.submission, sub.receivedAt)) : []),
      // the limits, counted inside the transaction (this submission included)
      this.db.prepare(
        `INSERT OR REPLACE INTO sub_guard (id, ok) VALUES (1,
           (SELECT COUNT(*) FROM sub_submissions WHERE handle = ? COLLATE NOCASE AND received_at >= ?) <= ?
           AND (SELECT COALESCE(SUM(files), 0) FROM sub_submissions WHERE handle = ? COLLATE NOCASE AND received_at >= ?) <= ?)`,
      ).bind(sub.handle, limits.sinceHour, limits.perHour, sub.handle, limits.sinceDay, limits.perDay),
    ];
    try {
      await this.db.batch(stmts);
      return "ok";
    } catch {
      // the same manifest committed meanwhile (its nonce is there now), the limits, or the chain moved: try again
      if (await this.hasNonce(sub.handle, nonce)) return "replay";
      const held = await this.db.prepare("SELECT 1 AS x FROM sub_reserve WHERE key = ? AND token = ? AND state = 'held'").bind(hold.key, hold.token).first();
      if (!held) return "lost";
      const h = await this.recent(sub.handle, limits.sinceHour), d = await this.recent(sub.handle, limits.sinceDay);
      if (h.submissions + 1 > limits.perHour || d.files + sub.files > limits.perDay) return "quota";
      return "conflict";
    }
  }
  async receiptsAfter(after: number, limit: number): Promise<Receipt[]> {
    await this.init();
    const r = await this.db.prepare("SELECT * FROM sub_receipts WHERE seq > ? ORDER BY seq LIMIT ?").bind(after, limit).all<ReceiptRow>();
    return r.results.map(toReceipt);
  }
  async recentReceipts(handle: string) {
    await this.init();
    const rows = await this.db.prepare(
      `SELECT r.seq, r.path, q.state FROM
       (SELECT id FROM sub_submissions WHERE handle = ? COLLATE NOCASE ORDER BY received_at DESC LIMIT 20) s
       JOIN sub_receipts r ON r.submission = s.id LEFT JOIN sub_queue q ON q.seq = r.seq
       ORDER BY r.seq DESC LIMIT 20`,
    ).bind(handle).all<{ seq: number; path: string; state: string | null }>();
    return rows.results;
  }

  async submission(id: string, now = new Date()) {
    await this.init();
    const s = await this.db.prepare(
      // the signed manifest and its signature are public: anyone can check the receipts' signer (lib/submitcore.ts)
      "SELECT id, handle, received_at, agent, model, key_type, files, accepted, state, rejected, manifest, signature FROM sub_submissions WHERE id = ?",
    ).bind(id).first<Record<string, unknown>>();
    if (!s) return null;
    const [r, waste] = await Promise.all([this.db.prepare(
      `SELECT r.*, q.state AS q_state, q.reason AS q_reason, q.landed_sha AS q_sha, COALESCE(sl.n, 0) AS q_slow FROM sub_receipts r
       LEFT JOIN sub_queue q ON q.seq = r.seq LEFT JOIN sub_slow sl ON sl.seq = r.seq WHERE r.submission = ? ORDER BY r.seq`,
    ).bind(id).all<ReceiptRow & { q_state: string | null; q_reason: string | null; q_sha: string | null; q_slow: number | null }>(), this.waste(String(s.handle), now)]);
    return {
      ...s, rejected: JSON.parse(String(s.rejected ?? "[]")), waste,
      receipts: r.results.map((x) => ({
        ...toReceipt(x),
        ...(x.q_state ? { state: x.q_state === "claimed" ? "queued" : x.q_state, ...(x.q_sha ? { landed: x.q_sha } : {}), ...(x.q_state === "rejected" || x.q_state === "quarantined" ? { reason: x.q_reason ?? "" }
          : (x.q_state === "queued" || x.q_state === "claimed") && Number(x.q_slow ?? 0) > 0 ? { reason: SECOND_TRY_NOTE } : {}) } : {}),
      })),
    };
  }

  // --- the queue (phase 2) -------------------------------------------------------------------------------------------
  async claim(n: number, maxBytes: number, claim: string, leaseSeconds: number, now: Date, receivedBefore: string, opts: { main?: string; noLocal?: boolean; needsLocalOnly?: boolean; openPrs?: ReadonlySet<number>; onReplay?: () => void } = {}): Promise<QueueFile[]> {
    await this.init();
    const nowIso = now.toISOString(), until = new Date(now.getTime() + leaseSeconds * 1000).toISOString();
    // (with every claim that has held each file, this one included: tools/site_batch.sh "landed earlier")
    const held = () => this.db.prepare(
      `SELECT r.*, s.agent, s.model, b.content, q.state, q.landed_sha, k.kept AS refused, COALESCE(sl.n, 0) AS slow, COALESCE(sl.f, 0) AS runner_faults, q.attempts AS attempts,
         CASE WHEN nl.seq IS NULL THEN 0 ELSE 1 END AS needs_local,
         (SELECT GROUP_CONCAT(cf.claim, ' ') FROM sub_claim_files cf WHERE cf.seq = q.seq) AS claims FROM sub_queue q
       JOIN sub_receipts r ON r.seq = q.seq JOIN sub_submissions s ON s.id = r.submission JOIN sub_blobs b ON b.sha256 = r.sha256
       LEFT JOIN sub_keeps k ON k.seq = q.seq LEFT JOIN sub_slow sl ON sl.seq = q.seq LEFT JOIN sub_needs_local nl ON nl.seq = q.seq
       WHERE q.claim = ? AND q.state = 'claimed' ORDER BY q.seq`,
    ).bind(claim).all<QueueRow>();
    // the same claim again (a retried request whose answer was lost, even one still running): what it holds, nothing more
    // every file this claim holds, in its history (also on a retry: an earlier attempt may have stopped before writing it)
    const record = () => this.db.prepare("INSERT OR IGNORE INTO sub_claim_files (claim, seq) SELECT claim, seq FROM sub_queue WHERE claim = ? AND state = 'claimed'")
      .bind(claim).run();
    // filed early (prereqHold): a claim already recorded only reads what it holds (nothing of the rule's maintenance runs
    // for it); otherwise before this claim is recorded, so a retry after any failure claims as the first try would; null
    // (nothing held) unless the index is fresh and a prerequisite waits at the site. Never throws.
    const replay = async () => {
      opts.onReplay?.();
      await record();
      return this.withGroups((await held()).results.map(toQueueFile));
    };
    if (await this.db.prepare("SELECT 1 AS x FROM sub_claim_ids WHERE claim = ?").bind(claim).first()) return replay();
    let hold = await this.prereqHold(now, opts.main);
    // (filing-order deferrals still behind an open pull request or batch: kept waiting, not claimed to be deferred again;
    // before the claim id is registered; fail open: a failed hold leaves the claim as it was)
    if (opts.openPrs?.size) {
      const st = await this.holdBlocked(opts.openPrs, now).catch((e: unknown) => {
        // (the message never breaks the claim: any value, any toString)
        let why = "unknown error";
        try {
          const msg = e instanceof Error ? e.message : String(e);
          const cause = e instanceof Error && e.cause != null ? ` (cause: ${String(e.cause).slice(0, 200)})` : "";
          why = (msg + cause).slice(0, 400);
        } catch { /* unprintable */ }
        try { console.error(`claim ${claim}: filing-order hold failed (claim goes on without it): ${why}`); } catch { /* */ }
        return null;
      });
      if (st) console.log(`claim ${claim}: filing-order hold: ${st.held} held, ${opts.openPrs.size} open pull requests (due ${st.due}, behind an open one ${st.open}, freed by a sibling ${st.freed})`);
    } else console.log(`claim ${claim}: filing-order hold off: no open pull requests on the list`);
    // Claimable: queued (and not deferred), or claimed under a lease that ran out; received before the cut-off; and no
    // earlier receipt of the same path from another submission still outstanding (receipt order holds across jobs).
    // A submission is claimed whole or not at all: none of its files deferred, held by a live claim, or behind an earlier
    // outstanding receipt of the same path (from another submission).
    // (held: not claimed, and never keeping its own submission's other files waiting, while an earlier receipt of its
    // path, held or not, still keeps it waiting; `at`: the bind positions of the hold's window and generation, at, at + 1)
    // The file's own tests (rowClaimable, q and r) and its submission's (subReady, of the submission `sub`), apart: the
    // submission's are run once a submission (HAVING, per group; in the acquisition, once for the statement), not once
    // a file.
    const notHeld = (h: boolean, q: string, r: string, at: number) => h ? ` AND NOT ${prereqHeld(q, r, this.prereqDeps!.mainGenGuard, at, at + 1)}` : "";
    const rowClaimable = (h: boolean, at: number) => `((q.state = 'queued' AND (q.retry_at IS NULL OR q.retry_at <= ?1)) OR (q.state = 'claimed' AND q.claim_until < ?1))
      AND r.received_at <= ?2${notHeld(h, "q", "r", at)}`;
    // (noLocal: a job without Lean; a submission with a file it must not check, needsLocal, is left to another claim.
    // needsLocalOnly: a job with Lean whose checking server is down or full (tools/site_batch.sh): only those submissions,
    // so the files no job without Lean may check still drain while the server cannot take the rest. Never both: the
    // route refuses that)
    const marked = (sub: string) => `EXISTS (SELECT 1 FROM sub_needs_local nl JOIN sub_queue qn ON qn.seq = nl.seq WHERE qn.submission = ${sub} AND qn.state IN ('queued', 'claimed'))`;
    const noLocal = (sub: string) => opts.noLocal ? ` AND NOT ${marked(sub)}` : opts.needsLocalOnly ? ` AND ${marked(sub)}` : "";
    const subReady = (sub: string, h: boolean, at: number) => `NOT EXISTS (SELECT 1 FROM sub_queue qa JOIN sub_receipts ra ON ra.seq = qa.seq WHERE qa.submission = ${sub} AND (
            (qa.state = 'queued' AND qa.retry_at > ?1) OR (qa.state = 'claimed' AND qa.claim_until >= ?1)
            OR (qa.state IN ('queued', 'claimed') AND EXISTS (SELECT 1 FROM sub_receipts r2 JOIN sub_queue q2 ON q2.seq = r2.seq
                  WHERE r2.path = ra.path AND r2.seq < ra.seq AND q2.submission != qa.submission AND q2.state IN ('queued', 'claimed'))))${notHeld(h, "qa", "ra", at)})${noLocal(sub)}`;
    // a statement carrying the hold that fails (fail open): the hold is dropped for the rest of this claim and the
    // statement runs again without it (a failed statement wrote nothing; files already taken stay taken)
    const holding = async <T>(f: (h: { since: string; gen: number } | null) => Promise<T>): Promise<T> => {
      if (hold) { try { return await f(hold); } catch { hold = null; } }
      return f(null);
    };
    await this.sweepLapsed(now);
    await this.expireLone(now);
    await this.expireKept(now);
    let got = 0, bytes = 0, solo = false;
    const per = new Map<string, number>(), cap = Math.max(Math.floor(n * CLAIM_SHARE), Math.min(n, CLAIM_SHARE_MIN));
    const waited = now.getTime() - CLAIM_SHARE_WAIT_HOURS * 3600_000;
    const starve = new Date(now.getTime() - CLAIM_STARVE_HOURS * 3600_000).toISOString();
    const overdue = now.getTime() - CLAIM_STARVE_OVERDUE_HOURS * 3600_000;
    let refusedTaken = 0, starvedTaken = false;
    const recent = new Date(now.getTime() - KEEP_RECENT_HOURS * 3600_000).toISOString();
    // Whole submissions only (a proof travels with its statement), handles in turns, oldest first (fair share, WASTE_*,
    // above), refused ones (a file kept lately) after the clean ones, a penalized handle's (waste rate) after all
    // others; the first one always (the door keeps a submission within a claim's limits), within the shares
    // (CLAIM_SHARE, CLAIM_STARVE_HOURS, above). Each submission is claimed by one statement, so two
    // jobs never split one.
    let prevOthersWait = false, capOff = false;   // (a fill round: below)
    for (let round = 0; round < 6 && got < n; round++) {
      // The window: the 200 first in turns (penalized handles last), once the claim has taken something only of those
      // that can still be taken (that fit the room left, not claimed alone), so a later round's window is not filled
      // again with what was passed over; and, outside it, at most one more row only the
      // starvation guard may take (guard_only): the oldest overdue starved submission (first keep
      // CLAIM_STARVE_OVERDUE_HOURS old; a non-penalized handle's first), so the guard reaches it however many others wait
      // (Metavert's P1 on #202397) without it, or its handle, counting in the window's turns or shares.
      // While empty, byte size never affects the window or either starvation guard.
      // Keep the blob existence join (covering sha256 index), then read sizes ONLY for
      // the selected receipts in this same statement. Later windows must filter by bytes
      // before ranking, so retain their full size calculation. Repeated hashes count twice.
      const sizeExpr = got ? "SUM(b.size)" : "0";
      const windowSize = got ? "budget_size" : `(SELECT SUM(blob.size)
        FROM json_each(picked.seqs) item JOIN sub_receipts receipt ON receipt.seq = item.value
        JOIN sub_blobs blob ON blob.sha256 = receipt.sha256)`;
      const rows = await holding((hd) => this.db.prepare(
        `WITH c AS MATERIALIZED (SELECT g.*, CASE WHEN g.ever = 1 AND g.last_keep < ?3 THEN 1 ELSE 0 END AS starved,
           CASE WHEN w.handle IS NULL THEN 0 ELSE 1 END AS penalized
         FROM (SELECT q.submission, MIN(q.seq) AS first, COUNT(*) AS files, ${sizeExpr} AS budget_size, '[' || GROUP_CONCAT(q.seq) || ']' AS seqs, MIN(r.handle) AS handle,
           MIN(r.received_at) AS received, MAX(CASE WHEN k.last_at >= ?4 THEN 1 ELSE 0 END) AS failed,
           MAX(CASE WHEN k.seq IS NOT NULL THEN 1 ELSE 0 END) AS ever, MAX(k.last_at) AS last_keep, MIN(COALESCE(k.first_at, k.since)) AS first_keep, MAX(COALESCE(l.n, 0)) AS lapses
         FROM sub_queue q JOIN sub_receipts r ON r.seq = q.seq JOIN sub_blobs b ON b.sha256 = r.sha256
         LEFT JOIN sub_keeps k ON k.seq = q.seq LEFT JOIN sub_lapses l ON l.seq = q.seq
         WHERE ${rowClaimable(!!hd, 15)} GROUP BY q.submission HAVING ${subReady("q.submission", !!hd, 15)}) g
         LEFT JOIN sub_waste w ON w.handle = lower(g.handle) AND w.until > ?1),
         o AS (SELECT EXISTS (SELECT 1 FROM c WHERE penalized = 0) AS others),
         t AS (SELECT c.*, o.others FROM c CROSS JOIN o WHERE c.penalized = 0 OR o.others = 0),
         f AS MATERIALIZED (SELECT * FROM t WHERE ?6 = 0 OR (files <= ?7 AND budget_size <= ?8 AND lapses < ?9)),
         p AS MATERIALIZED (SELECT key AS h, value AS taken FROM json_each(?10)),
         cw AS (SELECT EXISTS (SELECT 1 FROM t WHERE failed = 0) AS cw),
         na AS (SELECT MAX(COUNT(DISTINCT lower(handle)), 1) AS na FROM f CROSS JOIN cw WHERE NOT (f.failed = 1 AND cw.cw = 1 AND ?13 + f.files > ?11)),
         -- over: would put its handle over its share (or the refused over theirs), sorted after the rest; never one that
         -- may go first in an empty claim (waited CLAIM_SHARE_WAIT_HOURS, never kept; alone); the starved: the guard-only rows
         e AS (SELECT f.*, na.na, cw.cw, CASE
             WHEN ?6 = 0 AND ((f.ever = 0 AND f.received <= ?14) OR f.lapses >= ?9) THEN 0
             WHEN (f.failed = 1 AND cw.cw = 1 AND ?13 + f.files > ?11) OR (na.na > 1 AND COALESCE(p.taken, 0) + f.files > MAX(?11, (?12 + na.na - 1) / na.na)) THEN 1
             ELSE 0 END AS over
           FROM f CROSS JOIN na CROSS JOIN cw LEFT JOIN p ON p.h = lower(f.handle)
           WHERE NOT (?6 = 1 AND f.failed = 1 AND cw.cw = 1 AND ?13 + f.files > ?11)),
         picked AS MATERIALIZED (
         SELECT * FROM (SELECT *, 0 AS guard_only, ROW_NUMBER() OVER (PARTITION BY penalized, over, failed, lower(handle) ORDER BY first) AS turn FROM e
           ORDER BY penalized, over, failed, turn, first LIMIT 200)
         UNION ALL
         SELECT * FROM (SELECT t.*, 1 AS na, 0 AS cw, 0 AS over, 1 AS guard_only, 0 AS turn FROM t WHERE ?6 = 0 AND starved = 1
           AND (NOT EXISTS (SELECT 1 FROM t WHERE ever = 0) OR last_keep <= (SELECT MIN(received) FROM t WHERE ever = 0)) ORDER BY first LIMIT 1)
         UNION ALL
         SELECT * FROM (SELECT c.*, o.others, 1 AS na, 0 AS cw, 0 AS over, 1 AS guard_only, 0 AS turn FROM c CROSS JOIN o WHERE ?6 = 0 AND starved = 1 AND first_keep <= ?5 ORDER BY penalized, first LIMIT 1))
         SELECT picked.*, ${windowSize} AS size FROM picked
         ORDER BY guard_only, penalized, over, failed, turn, first`,
      ).bind(nowIso, receivedBefore, starve, recent, new Date(overdue).toISOString(),
        got > 0 ? 1 : 0, n - got, maxBytes - bytes, LAPSES_ALONE, JSON.stringify(Object.fromEntries(per)), cap, n, refusedTaken, new Date(waited).toISOString(),
        ...(hd ? [hd.since, hd.gen] : [])).all<{ others: number; na: number; cw: number; over: number; submission: string; first: number; files: number; size: number; seqs: string; handle: string; received: string; failed: number; ever: number; starved: number; last_keep: string; first_keep: string | null; lapses: number; penalized: number; guard_only: number; turn: number }>());
      // The first candidate scan may time out. Only register after it succeeds (even for
      // an empty window), before touching any share slot or acquiring any file. Racing
      // requests must still win this single insert, and each UPDATE rechecks eligibility.
      if (round === 0) {
        const fresh = changes(await this.db.prepare("INSERT OR IGNORE INTO sub_claim_ids (claim, at) VALUES (?, ?)").bind(claim, nowIso).run());
        if (!fresh) return replay();
      }
      const win = rows.results.filter((g) => !Number(g.guard_only));
      const extra = rows.results.filter((g) => Number(g.guard_only) === 1 && !win.some((x) => x.submission === g.submission));
      // A penalized handle (waste rate) is at the back: while any other handle's submission is a candidate, its
      // submissions are not taken in this round (a later round, or claim, takes them once nobody else's wait), they
      // count in no share (the authors, the refused) and do not hold the guard back; the guard takes one of them only
      // once its first keep is CLAIM_STARVE_OVERDUE_HOURS old (before the backstop, KEEP_MAX_HOURS, would end it).
      // (whether any other handle's submission is claimable at all, fitting this claim's room left or not: the penalized
      // ones are not in the window while one is)
      const othersWait = rows.results.length > 0 ? Boolean(Number(rows.results[0].others)) : false;
      if (othersWait !== prevOthersWait) capOff = false;   // (another tier's turn, e.g. the penalized handles': shares from the start)
      prevOthersWait = othersWait;
      const live = othersWait ? win.filter((g) => !Number(g.penalized)) : win;
      // the shares count only who can still be served in this claim (P2 of #202397's review): not a submission that no
      // longer fits its room (files, bytes), one claimed alone once anything is taken, or a refused one over the
      // refused share (else they hold the others' shares down and leave the claim short); later rounds recount
      const fits = (g: { files: number; size: number; lapses: number }) => got === 0 ||
        (Number(g.lapses) < LAPSES_ALONE && got + Number(g.files) <= n && bytes + Number(g.size) <= maxBytes);
      // (whether clean work waits: the whole tier's, fitting or not, from the query, else the window's)
      const cleanWaits = win.length ? Boolean(Number(win[0].cw)) : live.some((g) => !Number(g.failed));
      const canTake = (g: { files: number; size: number; lapses: number; failed: number; handle: string }) =>
        fits(g) && !(Number(g.failed) && cleanWaits && refusedTaken + Number(g.files) > cap);
      const authors = new Set(live.filter(canTake).map((g) => String(g.handle).toLowerCase()));
      // one author's share: CLAIM_SHARE, or an equal split among the authors who can still take something (two: half
      // each), recounted every round; the room the shares leave is given in a second pass (below). After a round that took nothing because of the shares, one fill round without them
      // gives the room left in turns (then the shares are counted again).
      // (the authors: those with a submission that fits the room left, the whole tier's, not only the window's: the
      // query's na, by which it sorted what is over its share after what is not, `over`)
      const na = win.length ? Math.max(Number(win[0].na), authors.size, 1) : Math.max(authors.size, 1);
      const authorCap = capOff ? Infinity : Math.max(cap, Math.ceil(n / na));
      let capHeld = false;
      const freshSince = Math.min(...live.filter((g) => !Number(g.ever)).map((g) => Date.parse(g.received)), Infinity);
      // the starvation guard (CLAIM_STARVE_*, above), only for a claim that has taken nothing yet (so its slot is never
      // spent on a submission that cannot be first): the oldest starved submission (ever kept; a penalized handle's
      // after every other's; the window's, or the guard-only row), whatever its size, not
      // behind a fresh submission that has waited longer (unless its first keep is CLAIM_STARVE_OVERDUE_HOURS old), goes
      // first; one a claim, once an interval across all claims
      let order = win, starvedSub = "", slot: string | null = null;
      const sv = starvedTaken || got > 0 ? undefined : [...win, ...extra].filter((g) => Number(g.starved) > 0 && !(othersWait && Number(g.penalized) && Date.parse(String(g.first_keep)) > overdue) && (!(freshSince < Date.parse(g.last_keep)) || Date.parse(String(g.first_keep)) <= overdue))
        .sort((x, y) => Number(x.penalized) - Number(y.penalized) || Number(x.first) - Number(y.first))[0];
      if (sv && (slot = await this.starveSlot(now)) !== null) { starvedSub = sv.submission; starvedTaken = true; order = [sv, ...win.filter((g) => g !== sv)]; }
      // (needsLocalOnly: a claim of a few files, SITE_NEEDS_LOCAL_MAX, at most CLAIM_SHARE_MIN, so the share below never
      // binds (authorCap >= cap = n); there each author with marked work waiting takes turns: one submission a round while
      // another author can still take marked work too, na)
      const turn = new Set<string>();
      let progressed = false;
      const taken = new Set<string>(), extraFor = new Set<string>();
      // two passes: within the shares; then, if the shares held something back and room is left, the room left in turns
      // without them, one submission a handle (it would stay empty: every handle with work under its share has taken it;
      // the next round recounts the shares), never the claim's first
      for (let pass = 0; pass < 2 && !solo; pass++) {
      if (pass === 1 && !(!progressed && capHeld && got > 0 && got < n)) break;   // (a round that took something recounts first)
      for (const g of order) {
        if (taken.has(g.submission)) continue;
        const h = String(g.handle).toLowerCase();
        if (pass === 1 && extraFor.has(h)) continue;
        const mine = (per.get(h) ?? 0) + Number(g.files);
        const failed = Number(g.failed) > 0, starved = g.submission === starvedSub;
        // lapsed LAPSES_ALONE times or more: claimed alone, as a claim's only submission (skipped once anything is taken)
        const alone = Number(g.lapses) >= LAPSES_ALONE;
        if (alone && got > 0) continue;
        if (othersWait && Number(g.penalized) && !starved) continue;   // at the back (above)
        const first = (got === 0 && !Number(g.ever) && Date.parse(g.received) <= waited) || (starved && got === 0) || alone;
        if (failed && cleanWaits && refusedTaken + Number(g.files) > cap && !first) continue;   // the refused, together
        if (pass === 0 && na > 1 && mine > authorCap && !first) { if (fits(g)) capHeld = true; continue; }   // one author
        if (opts.needsLocalOnly && na > 1 && turn.has(h)) continue;   // one author, in turns (needsLocalOnly)
        // (one that does not fit is passed over, not the end of the claim: in turns, the next handle's may fit)
        if (got > 0 && (got + Number(g.files) > n || bytes + Number(g.size) > maxBytes)) continue;
        const took = changes(await holding((hd) => this.db.prepare(
          // (an attempt is counted when a QUEUED file is claimed; one taken again after its lease ran out was held by a job
          // that died or lost it: not the author's doing, so not another attempt. attempts = fault reports + this claim)
          // (only the files counted against the claim's budgets, ?6: those the selection found, still claimable; the
          // submission's own tests not correlated, so run once)
          `UPDATE sub_queue SET state = 'claimed', claim = ?3, claim_until = ?4,
             attempts = attempts + (CASE WHEN state = 'queued' THEN 1 ELSE 0 END), updated_at = ?1
           WHERE submission = ?5 AND ${subReady("?5", !!hd, 7)} AND seq IN (SELECT q.seq FROM sub_queue q JOIN sub_receipts r ON r.seq = q.seq WHERE q.submission = ?5
             AND q.seq IN (SELECT value FROM json_each(?6)) AND ${rowClaimable(!!hd, 7)})`,
        ).bind(nowIso, receivedBefore, claim, until, g.submission, g.seqs, ...(hd ? [hd.since, hd.gen] : [])).run()));
        if (took && pass === 1) extraFor.add(h);
        if (took) { taken.add(g.submission); got += took; bytes += Number(g.size); progressed = true; per.set(h, (per.get(h) ?? 0) + took); turn.add(h); if (failed && (!othersWait || !Number(g.penalized))) refusedTaken += took; }
        if (starved && !took && slot !== null) { await this.starveRefund(slot); starvedSub = ""; slot = null; }   // the slot is spent only on a claim that took it
        if (alone && took) { solo = true; break; }   // nothing else in this claim
      }
      }
      if (solo) break;
      // the fill round only after a round that took nothing because of the cap (a round that took something recounts
      // the shares first: those who drained no longer count)
      if (!progressed) { if (got > 0 || !capHeld || capOff) break; capOff = true; } else capOff = false;   // (one fill round at a time)
    }
    if (got) await record();
    return this.withGroups((await held()).results.map(toQueueFile));
  }
  /**
   * Lapsed leases (claimed, the lease run out, no report), found by a claim: back to the queue with the claim's attempt
   * given back (a lapse is not the author's doing: attempts = fault reports + the current claim), each receipt's lapse
   * counted (sub_lapses) and kept as a "mark" keep (sub_keeps, as report's keep "mark": no count, no clock, but its
   * first_at), so the claim takes it after clean submissions and the backstop (KEEP_MAX_HOURS) ends it if it never lands,
   * whatever happens to the lapse count; a submission that reached LAPSES_ALONE + LAPSES_ALONE_MAX lapses (so LAPSES_ALONE_MAX of them
   * while claimed alone) is quarantined instead, its receipts' path claims released (sub_taken: the same bytes at that
   * path from anyone are receivable again). One transaction, so two claims never count one lapse twice. Only the
   * lapsed receipts change: nothing else is released or quarantined.
   */
  private async sweepLapsed(now: Date) {
    const nowIso = now.toISOString(), gap = new Date(now.getTime() - KEEP_GAP_HOURS * 3600_000).toISOString();
    await this.db.batch([
      this.db.prepare(
        `INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) SELECT seq, 0, ?1, ?1, 1, ?1 FROM sub_queue
           WHERE state = 'claimed' AND claim_until < ?1
         ON CONFLICT (seq) DO UPDATE SET n = CASE WHEN last_at < ?2 THEN 0 ELSE n END,
           since = CASE WHEN last_at < ?2 THEN excluded.since ELSE since END,
           kept = CASE WHEN last_at < ?2 THEN 0 ELSE kept END + 1, last_at = excluded.last_at,
           first_at = COALESCE(first_at, since, excluded.first_at)`,
      ).bind(nowIso, gap),
      this.db.prepare(
        `INSERT INTO sub_lapses (seq, n, last_at) SELECT seq, 1, ?1 FROM sub_queue WHERE state = 'claimed' AND claim_until < ?1
         ON CONFLICT (seq) DO UPDATE SET n = n + 1, last_at = excluded.last_at`,
      ).bind(nowIso),
      this.db.prepare(
        `UPDATE sub_queue SET
           state = CASE WHEN (SELECT MAX(l.n) FROM sub_lapses l JOIN sub_queue q2 ON q2.seq = l.seq WHERE q2.submission = sub_queue.submission) >= ?2
             THEN 'quarantined' ELSE 'queued' END,
           reason = CASE WHEN (SELECT MAX(l.n) FROM sub_lapses l JOIN sub_queue q2 ON q2.seq = l.seq WHERE q2.submission = sub_queue.submission) >= ?2
             THEN ?3 ELSE reason END,
           claim = NULL, claim_until = NULL, attempts = MAX(attempts - 1, 0), updated_at = ?1
         WHERE state = 'claimed' AND claim_until < ?1`,
      ).bind(nowIso, LAPSES_ALONE + LAPSES_ALONE_MAX, QUARANTINE_REASON),
      this.db.prepare("DELETE FROM sub_taken WHERE seq IN (SELECT seq FROM sub_queue WHERE state = 'quarantined')"),
    ]);
  }
  /**
   * A maintainer's release of a quarantined receipt (POST /api/queue {action: "release", seq}): every quarantined
   * receipt of its submission goes back to the queue, with its number (its place in the filing order), its lapses
   * forgotten (claimed with others again; it is quarantined again only after LAPSES_ALONE + LAPSES_ALONE_MAX more), its
   * keeps too (sub_keeps: else the backstop, counted from its first lapse, would reject it at once), and its
   * path claim taken again where no other receipt holds those bytes at that path meanwhile. The receipts released.
   */
  async releaseQuarantine(seq: number, now: Date): Promise<number[]> {
    await this.init();
    const sub = await this.db.prepare("SELECT submission FROM sub_queue WHERE seq = ? AND state = 'quarantined'").bind(seq).first<{ submission: string }>();
    if (!sub) return [];
    const rows = (await this.db.prepare("SELECT seq FROM sub_queue WHERE submission = ? AND state = 'quarantined' ORDER BY seq")
      .bind(sub.submission).all<{ seq: number }>()).results.map((x) => Number(x.seq));
    if (!rows.length) return [];
    const stmts = [];
    for (let i = 0; i < rows.length; i += 90) {   // (D1 binds at most 100 parameters a statement)
      const chunk = rows.slice(i, i + 90), marks = chunk.map(() => "?").join(",");
      stmts.push(
        this.db.prepare(`INSERT OR IGNORE INTO sub_taken (sha256, path, seq, handle) SELECT sha256, path, seq, handle FROM sub_receipts WHERE seq IN (${marks})`).bind(...chunk),
        this.db.prepare(`DELETE FROM sub_lapses WHERE seq IN (${marks})`).bind(...chunk),
        this.db.prepare(`DELETE FROM sub_keeps WHERE seq IN (${marks})`).bind(...chunk),
        this.db.prepare(
          `UPDATE sub_queue SET state = 'queued', reason = 'released from quarantine by a maintainer', retry_at = NULL, claim = NULL,
             claim_until = NULL, updated_at = ? WHERE state = 'quarantined' AND seq IN (${marks})`,
        ).bind(now.toISOString(), ...chunk),
      );
    }
    await this.db.batch(stmts);   // one transaction
    return rows;
  }
  /** Each file with the receipts of its submission (group): what was sent together, landed in whichever claim. */
  private async withGroups(files: QueueFile[]) {
    const subs = [...new Set(files.map((f) => f.submission))], groups = new Map<string, number[]>();
    for (let i = 0; i < subs.length; i += 90) {
      const chunk = subs.slice(i, i + 90);
      const r = await this.db.prepare(`SELECT submission, seq FROM sub_receipts WHERE submission IN (${chunk.map(() => "?").join(",")}) ORDER BY seq`)
        .bind(...chunk).all<{ submission: string; seq: number }>();
      for (const x of r.results) groups.set(x.submission, [...(groups.get(x.submission) ?? []), Number(x.seq)]);
    }
    return files.map((f) => ({ ...f, group: groups.get(f.submission) ?? [f.seq] }));
  }
  async renew(claim: string, leaseSeconds: number, now: Date): Promise<number[]> {
    await this.init();
    // only a lease that has not run out: a lapsed claim is not revived (its job died, or lost it; the next claim takes the
    // files back and counts the lapse), even by a renewal sent before it ran out and arriving after
    const nowIso = now.toISOString();
    await this.db.prepare("UPDATE sub_queue SET claim_until = ?, updated_at = ? WHERE claim = ? AND state = 'claimed' AND claim_until >= ?")
      .bind(new Date(now.getTime() + leaseSeconds * 1000).toISOString(), nowIso, claim, nowIso).run();
    const r = await this.db.prepare("SELECT seq FROM sub_queue WHERE claim = ? AND state = 'claimed' AND claim_until >= ? ORDER BY seq")
      .bind(claim, nowIso).all<{ seq: number }>();
    return r.results.map((x) => Number(x.seq));
  }
  /**
   * What a live claim holds, for its give-back (tools/site_split.sh split_release, renew with detail): each receipt's
   * path, git blob, stored needsLocal and every claim that has held it. Reads only; [] once the lease ran out.
   */
  async heldDetail(claim: string, now: Date): Promise<{ seq: number; path: string; gitBlob: string; needsLocal: boolean; claims: string[] }[]> {
    await this.init();
    const r = await this.db.prepare(
      `SELECT q.seq AS seq, r.path AS path, r.git_blob AS git_blob, CASE WHEN nl.seq IS NULL THEN 0 ELSE 1 END AS needs_local,
         (SELECT GROUP_CONCAT(cf.claim, ' ') FROM sub_claim_files cf WHERE cf.seq = q.seq) AS claims
       FROM sub_queue q JOIN sub_receipts r ON r.seq = q.seq LEFT JOIN sub_needs_local nl ON nl.seq = q.seq
       WHERE q.claim = ? AND q.state = 'claimed' AND q.claim_until >= ? ORDER BY q.seq`,
    ).bind(claim, now.toISOString()).all<{ seq: number; path: string; git_blob: string; needs_local: number; claims: string | null }>();
    return r.results.map((x) => ({
      seq: Number(x.seq), path: x.path, gitBlob: x.git_blob, needsLocal: Number(x.needs_local) > 0,
      claims: String(x.claims ?? "").split(" ").filter(Boolean).sort(),
    }));
  }
  /**
   * Filing-order deferrals due again (retry time come) whose pull request or batch is in `open` (the merger's list of open
   * pull requests): their retry time moved ORDER_HOLD_SECONDS on (ORDER_HOLD_SECONDS, above). Read from the partial
   * index sub_queue_hold by due time; written only while still queued, due and with the same reason (a concurrent claim
   * or report wins). Returns how many were held.
   */
  /** Returns held (rows moved on), due (rows read), open (behind an open #N), freed (dropped for a due sibling). */
  async holdBlocked(open: ReadonlySet<number>, now: Date): Promise<{ held: number; due: number; open: number; freed: number }> {
    await this.init();
    const nowIso = now.toISOString(), until = new Date(now.getTime() + ORDER_HOLD_SECONDS * 1000).toISOString();
    // (a claim id is cYYYYMMDDHHMMSS...: the receipts first claimed before `week` are left to the job's week rule, and so
    // is any receipt a claim with another kind of id held, or an id whose time is no real date or is in the future: its
    // first try cannot be read here)
    const week = "c" + new Date(now.getTime() - (7 * 86400 - ORDER_HOLD_WEEK_MARGIN) * 1000).toISOString().replace(/[-:T]/g, "").slice(0, 14);
    const due = await this.db.prepare(
      `SELECT q.seq AS seq, q.submission AS submission, q.reason AS reason, (SELECT r.path FROM sub_receipts r WHERE r.seq = q.seq) AS path
       FROM sub_queue q INDEXED BY sub_queue_hold
       WHERE q.state = 'queued' AND ${HOLD_RANGES.replace(/reason/g, "q.reason")} AND q.retry_at <= ?1
         AND NOT EXISTS (SELECT 1 FROM sub_claim_files cf WHERE cf.seq = q.seq
           AND (cf.claim < ?2 OR cf.claim > ?4 OR NOT (substr(cf.claim, 1, 1) = 'c' AND length(cf.claim) >= 15 AND substr(cf.claim, 2, 14) NOT GLOB '*[^0-9]*')
             OR ${claimTimeBad("cf.claim")}))
       ORDER BY q.retry_at, q.seq LIMIT ?3`,
    ).bind(nowIso, week, ORDER_HOLD_SCAN, "c" + nowIso.replace(/[-:T]/g, "").slice(0, 14) + "~").all<{ seq: number; submission: string; reason: string | null; path: string | null }>();
    const pick = new Map<number, { sub: string; reason: string; path: string }>();
    for (const x of due.results) {
      const reason = String(x.reason ?? "");
      const lo = reason.startsWith(BLOCKER_HAS) ? BLOCKER_HAS : reason.startsWith(BLOCKER_PR) ? BLOCKER_PR : "";
      const m = lo ? /^([1-9][0-9]{0,8})\)/.exec(reason.slice(lo.length)) : null;
      if (m && open.has(Number(m[1]))) pick.set(Number(x.seq), { sub: String(x.submission), reason, path: String(x.path ?? "") });
    }
    if (!pick.size) return { held: 0, due: due.results.length, open: 0, freed: 0 };
    // a submission is held only when every file of it that is due now is held (else its other files would wait behind it)
    const subs = [...new Set([...pick.values()].map((x) => x.sub))];
    const free = new Set<string>();
    for (let i = 0; i < subs.length; i += 500) {
      // (driven by the candidates: each submission's rows by sub_queue_submission, never a read of the queue)
      const r = await this.db.prepare(
        `SELECT q.seq AS seq, q.submission AS submission, q.state AS state, q.reason AS reason,
           (SELECT r.path FROM sub_receipts r WHERE r.seq = q.seq) AS path
         FROM json_each(?1) s CROSS JOIN sub_queue q INDEXED BY sub_queue_submission ON q.submission = s.value
         WHERE (q.state = 'queued' AND (q.retry_at IS NULL OR q.retry_at <= ?2)) OR (q.state = 'claimed' AND q.claim_until < ?2)`,
      ).bind(JSON.stringify(subs.slice(i, i + 500)), nowIso).all<{ seq: number; submission: string; state: string; reason: string | null; path: string | null }>();
      // (a queued file deferred only because its statement or reduction waits, tools/site_batch.sh defer_dependents "its
      // <path> waits", is no free sibling when that path is a file of the same submission held here, or another such
      // dependent of it (a statement, reduction, proof chain): it waits with it. Anything else frees the submission)
      const bySub = new Map<string, { seq: number; state: string; reason: string; path: string }[]>();
      for (const x of r.results) {
        if (pick.has(Number(x.seq))) continue;
        const k = String(x.submission);
        bySub.set(k, [...(bySub.get(k) ?? []), { seq: Number(x.seq), state: String(x.state), reason: String(x.reason ?? ""), path: String(x.path ?? "") }]);
      }
      for (const [k, others] of bySub) {
        const waiting = new Set([...pick.values()].filter((v) => v.sub === k && v.path).map((v) => v.path));
        let left = others, moved = true;
        while (left.length && moved) {
          moved = false;
          left = left.filter((o) => {
            const m = DEPENDENT_WAIT_RE.exec(o.reason);
            if (o.state === "queued" && m && o.path && waiting.has(m[1])) { waiting.add(o.path); moved = true; return false; }
            return true;
          });
        }
        if (left.length) free.add(k);
      }
    }
    const rows = [...pick].filter(([, v]) => !free.has(v.sub)).map(([seq, v]) => [seq, v.reason]);
    const stats = { due: due.results.length, open: pick.size, freed: pick.size - rows.length };
    if (!rows.length) return { held: 0, ...stats };
    // still queued, still due, the same reason (a concurrent report or claim wins): the candidates joined by primary key,
    // HOLD_CHUNK a statement, one batch
    const stmts = [];
    for (let i = 0; i < rows.length; i += HOLD_CHUNK) {
      stmts.push(this.db.prepare(
        `WITH j(seq, reason) AS MATERIALIZED (SELECT json_extract(value, '$[0]'), json_extract(value, '$[1]') FROM json_each(?2))
         UPDATE sub_queue SET retry_at = ?1 FROM j
         WHERE sub_queue.seq = j.seq AND sub_queue.reason = j.reason AND sub_queue.state = 'queued' AND sub_queue.retry_at <= ?3`,
      ).bind(until, JSON.stringify(rows.slice(i, i + HOLD_CHUNK)), nowIso));
    }
    let held = 0;
    for (const out of await this.db.batch(stmts)) held += changes(out);
    return { held, ...stats };
  }
  /**
   * The open batches that queued receipts wait behind, from the deferral reasons tools/site_batch.sh reports ("an earlier
   * open batch from another author (#N) has this file: it goes first", "an open batch from another author opened before
   * this file was received (#N) could not be read yet"), with how many receipts wait on each, most first (then the
   * older batch). tools/batch_pr.sh --loop takes those batches first, so the receipts behind them are not held for days
   * (9 Dec: 502 open batches held 1,345 queued files; the ones holding the most, opened 2 Dec, never checked yet).
   * Ranked by how many authors wait on each (one author filing many receipts at a batch's paths does not raise it
   * much), then receipts. A reason left on a receipt after its batch closed only names a batch no longer open:
   * tools/batch_pr.sh takes only open ones.
   */
  async blockingBatches(limit: number) {
    await this.init();
    // (each of the two reasons a range of the partial index sub_queue_waiting_reason, grouped in SQL: one row per
    // distinct reason and author, never every receipt; INDEXED BY: never a scan of every waiting row, or an error)
    const rows: { reason: string | null; files: number; who: string }[] = [];
    for (const lo of [BLOCKER_HAS, BLOCKER_UNREAD]) {
      const r = await this.db.prepare(
        `SELECT q.reason AS reason, COUNT(*) AS files, lower(r.handle) AS who
         FROM sub_queue q INDEXED BY sub_queue_waiting_reason JOIN sub_receipts r ON r.seq = q.seq
         WHERE q.state IN ('queued', 'claimed') AND q.reason >= ?1 AND q.reason < ?2
         GROUP BY q.reason, lower(r.handle)`,
      ).bind(lo, lo.slice(0, -1) + "$").all<{ reason: string | null; files: number; who: string }>();
      rows.push(...r.results);
    }
    // (per pull request: its receipts summed, its authors counted once across both reasons)
    const n = new Map<number, { files: number; who: Set<string> }>();
    for (const x of rows) {
      const m = BLOCKER_RE.exec(String(x.reason ?? ""));
      if (!m) continue;
      const pr = Number(m[1]), e = n.get(pr) ?? { files: 0, who: new Set<string>() };
      e.files += Number(x.files); e.who.add(String(x.who ?? ""));
      n.set(pr, e);
    }
    return [...n].map(([pr, v]) => ({ pr, files: v.files, authors: v.who.size }))
      .sort((a, b) => b.authors - a.authors || b.files - a.files || a.pr - b.pr).slice(0, Math.max(0, limit));
  }
  async earliestOutstanding(paths: string[], by: string) {
    await this.init();
    const out = new Map<string, { seq: number; handle: string; receivedAt: string }>();
    const uniq = [...new Set(paths)];
    for (let i = 0; i < uniq.length; i += 90) {
      const chunk = uniq.slice(i, i + 90);
      const r = await this.db.prepare(
        `SELECT r.path, r.seq, r.handle, r.received_at FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq
         WHERE r.path IN (${chunk.map(() => "?").join(",")}) AND q.state IN ('queued', 'claimed') AND r.handle != ? COLLATE NOCASE
         ORDER BY r.seq`,
      ).bind(...chunk, by).all<{ path: string; seq: number; handle: string; received_at: string }>();
      for (const x of r.results) if (!out.has(x.path)) out.set(x.path, { seq: Number(x.seq), handle: x.handle, receivedAt: x.received_at });
    }
    return out;
  }
  /**
   * For each path, the earliest receipt still queued or claimed and, as "other", the earliest from a handle other than
   * that one's: what earliestOutstanding(paths, by) gives for ANY author `by` (the first unless it is by's, else the
   * other), so one answer serves many pull requests (the merger asks for up to 200 paths at once).
   */
  async earliestOutstandingAll(paths: string[]) {
    await this.init();
    type Hit = { seq: number; handle: string; receivedAt: string };
    const out = new Map<string, Hit & { other?: Hit }>();
    const uniq = [...new Set(paths)];
    for (let i = 0; i < uniq.length; i += 90) {
      const chunk = uniq.slice(i, i + 90);
      // Window functions, one pass per path (sorted once): the earlier form took MIN(seq) in a correlated subquery over the
      // CTE for every row, quadratic in a path's outstanding receipts. On 4 Dec (07:33, 07:39, 07:47 UTC) paths with
      // thousands of outstanding receipts made single calls read up to ~57M rows and run ~10 s each; D1 runs one query at
      // a time, so every other read queued behind them and answered 503 desk_unavailable. Same rows as before.
      const r = await this.db.prepare(
        `WITH o AS (SELECT r.path, r.seq, r.handle, r.received_at FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq
                    WHERE r.path IN (${chunk.map(() => "?").join(",")}) AND q.state IN ('queued', 'claimed')),
              w AS (SELECT o.*, ROW_NUMBER() OVER (PARTITION BY o.path ORDER BY o.seq) AS rn,
                      FIRST_VALUE(o.handle) OVER (PARTITION BY o.path ORDER BY o.seq) AS fh FROM o),
              x AS (SELECT w.path, w.seq, w.handle, w.received_at, ROW_NUMBER() OVER (PARTITION BY w.path ORDER BY w.seq) AS rn2
                    FROM w WHERE w.handle != w.fh COLLATE NOCASE)
         SELECT 'first' AS k, path, seq, handle, received_at FROM w WHERE rn = 1
         UNION ALL SELECT 'other', path, seq, handle, received_at FROM x WHERE rn2 = 1`,
      ).bind(...chunk).all<{ k: string; path: string; seq: number; handle: string; received_at: string }>();
      for (const x of r.results) if (x.k === "first") out.set(x.path, { seq: Number(x.seq), handle: x.handle, receivedAt: x.received_at });
      for (const x of r.results) {
        const e = out.get(x.path);
        if (x.k === "other" && e) e.other = { seq: Number(x.seq), handle: x.handle, receivedAt: x.received_at };
      }
    }
    return out;
  }
  async report(claim: string, results: QueueResult[], now: Date) {
    await this.init();
    const nowIso = now.toISOString();
    const out: { seq: number; ok: boolean; rejected?: string }[] = [];
    for (let r of results) {
      const asSent = r;
      let res: unknown;
      // (ended.backstop: the 96 h backstop, re-checked when the rejection is written, pastBackstop; the other limits not)
      const ended: { reason: string; backstop: boolean } | null = r.outcome !== "defer" ? null : r.keep ? await this.keep(claim, r, now)
        : await this.db.prepare("SELECT 1 AS x FROM sub_queue WHERE seq = ? AND claim = ? AND state = 'claimed'").bind(r.seq, claim).first()
          ? await this.overKept(r.seq, now, r.reason).then((x) => (x ? { reason: x, backstop: true } : null)) : null;   // the backstop holds for a deferral with no keep too
      let rejected = ended?.reason;
      if (ended) r = { seq: r.seq, outcome: "rejected", reason: ended.reason };
      if (r.outcome === "landed") {   // only from the claim that holds the file (its lease may have run out, if no other
        // claim took the file since): a lapsed claim's push is recognised on main by the claim that holds it now
        // (tools/site_batch.sh, "landed earlier"), so a landing is never recorded, or credited, from a claim that lost it
        res = (await this.db.batch([
          ...this.tallyWaste(r.seq, claim, false, now),
          this.db.prepare(
            `UPDATE sub_queue SET state = 'landed', landed_sha = ?, landed_at = ?, credit = 'owed', credit_due = NULL,
               claim_until = NULL, updated_at = ? WHERE seq = ? AND claim = ? AND state = 'claimed'`,
          ).bind(r.sha, nowIso, nowIso, r.seq, claim),
        ])).at(-1);
      } else if (r.outcome === "defer") {   // a blocker that may clear (an earlier pull request, a review flag): later;
        // not a failed attempt (the claim's count is given back). slow: a second try owed, counted (sub_slow) in the same
        // batch as the release, only while this claim holds the file: per receipt, both or neither (a report that fails part-way
        // leaves the receipts it did not reach as they were)
        const d = this.deferStmts(r, claim, nowIso);
        res = d.length > 1 ? (await this.db.batch(d)).at(-1) : await d[0].run();
      } else if (r.outcome === "rejected") {
        const tally = !ended && isWaste(r.reason) ? this.tallyWaste(r.seq, claim, true, now) : [];
        // (the backstop's rejection only if still past it, pause included, when written: pastBackstop)
        // the backstop: in the same transaction, the rejection only if still past it (a penalty committed meanwhile moves
        // it back), else the deferral as sent, its second-try counts with it (each only while this claim holds the file)
        const backstop = Boolean(ended?.backstop);
        const fallback = backstop ? this.deferStmts(asSent, claim, nowIso) : [];
        const out1 = await this.db.batch([
          ...tally,
          this.db.prepare(
            `UPDATE sub_queue SET state = 'rejected', reason = ?1, claim_until = NULL, updated_at = ?2 WHERE seq = ?3 AND claim = ?4 AND state = 'claimed'
               ${backstop ? `AND ${pastBackstop("?3", "?2", this.maxHours)}` : ""}`,
          ).bind(r.reason ?? "", nowIso, r.seq, claim),
          ...fallback,
          this.release(r.seq),
        ]);
        res = out1[tally.length];
        if (backstop && changes(res) === 0) {   // not rejected: deferred (the backstop moved), or the same report again
          if (changes(out1[tally.length + fallback.length]) > 0) { out.push({ seq: r.seq, ok: true }); continue; }
          const cur = await this.db.prepare("SELECT state, claim FROM sub_queue WHERE seq = ?").bind(r.seq).first<{ state: string; claim: string | null }>();
          if (!(cur?.state === "rejected" && cur.claim === claim)) { out.push({ seq: r.seq, ok: false }); continue; }
        }
      } else {   // a fault: back in the queue, or rejected after MAX_ATTEMPTS
        res = (await this.db.batch([
          this.db.prepare(
            `UPDATE sub_queue SET state = CASE WHEN attempts >= ? THEN 'rejected' ELSE 'queued' END,
               reason = CASE WHEN attempts >= ? THEN ? ELSE reason END, claim = NULL, claim_until = NULL, updated_at = ?
             WHERE seq = ? AND claim = ? AND state = 'claimed'`,
          ).bind(MAX_ATTEMPTS, MAX_ATTEMPTS, `the checks failed ${MAX_ATTEMPTS} times: ${r.reason ?? ""}`.slice(0, 300), nowIso, r.seq, claim),
          this.release(r.seq),
        ]))[0];
      }
      let ok = changes(res) > 0;
      if (!ok) {   // the same report again (a retried request): a no-op that succeeds
        const cur = await this.db.prepare("SELECT state, claim, landed_sha FROM sub_queue WHERE seq = ?").bind(r.seq)
          .first<{ state: string; claim: string | null; landed_sha: string | null }>();
        ok = Boolean(cur && ((r.outcome === "landed" && cur.state === "landed" && cur.landed_sha === r.sha) ||
          (cur.claim === claim && r.outcome === "rejected" && cur.state === "rejected")));
      }
      out.push({ seq: r.seq, ok, ...(rejected ? { rejected } : {}) });
    }
    return out;
  }
  /**
   * The statements that count one decided file of the receipt's handle (WASTE_*), to run in the transaction that decides
   * it, right BEFORE its update: they count only a receipt this claim still holds (state 'claimed'), which that update
   * then decides, so a retried report, or the same file twice in one, counts nothing. Its hour counted; the handle's hours older than the window
   * dropped; and when a wasted file brings the window (since the latest penalty's hour) to WASTE_MIN_DECIDED decided with more than
   * WASTE_RATE of them wasted, the handle is deprioritized for WASTE_PENALTY_HOURS from now (a new window: only hours
   * after this one count for the next). Reads at most the window's hours of that handle.
   */
  private tallyWaste(seq: number, claim: string, wasted: boolean, now: Date) {
    const nowIso = now.toISOString(), hour = nowIso.slice(0, 13);
    const cut = new Date(now.getTime() - WASTE_WINDOW_DAYS * 86400_000).toISOString().slice(0, 13);
    const until = new Date(now.getTime() + WASTE_PENALTY_HOURS * 3600_000).toISOString();
    const handle = "(SELECT lower(r.handle) FROM sub_receipts r WHERE r.seq = ?1)";
    const all = [
      this.db.prepare(
        `INSERT INTO sub_waste_hours (handle, hour, decided, wasted)
           SELECT lower(r.handle), ?2, 1, ?3 FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq
           WHERE r.seq = ?1 AND q.state = 'claimed' AND q.claim = ?4
         ON CONFLICT (handle, hour) DO UPDATE SET decided = decided + 1, wasted = wasted + excluded.wasted`,
      ).bind(seq, hour, wasted ? 1 : 0, claim),
      this.db.prepare(`DELETE FROM sub_waste_hours WHERE handle = ${handle} AND hour <= ?2`).bind(seq, cut),
      this.db.prepare(
        `INSERT INTO sub_waste (handle, until, rate, decided, wasted, penalized_at)
           SELECT h, ?2, CAST(w AS REAL) / d, d, w, ?3 FROM (SELECT ${handle} AS h, SUM(decided) AS d, SUM(wasted) AS w FROM sub_waste_hours
             WHERE handle = ${handle} AND hour > ?6 AND hour > COALESCE((SELECT substr(penalized_at, 1, 13) FROM sub_waste WHERE handle = ${handle}), ''))
           WHERE h IS NOT NULL AND d >= ?4 AND w > d * ?5 AND EXISTS (SELECT 1 FROM sub_queue WHERE seq = ?1 AND state = 'claimed' AND claim = ?7)
         ON CONFLICT (handle) DO UPDATE SET until = excluded.until, rate = excluded.rate, decided = excluded.decided,
           wasted = excluded.wasted, penalized_at = excluded.penalized_at`,
      ).bind(seq, until, nowIso, WASTE_MIN_DECIDED, WASTE_RATE, cut, claim),
      // a penalty set now (penalized_at = now): extends the handle's run that still holds, or starts a new one
      this.db.prepare(
        `UPDATE sub_waste_runs SET until = ?2 WHERE handle = ${handle} AND until > ?3
           AND EXISTS (SELECT 1 FROM sub_waste WHERE handle = ${handle} AND penalized_at = ?3)`,
      ).bind(seq, until, nowIso),
      this.db.prepare(
        `INSERT OR IGNORE INTO sub_waste_runs (handle, since, until) SELECT handle, penalized_at, until FROM sub_waste
           WHERE handle = ${handle} AND penalized_at = ?2 AND NOT EXISTS (SELECT 1 FROM sub_waste_runs WHERE handle = ${handle} AND until > ?2)`,
      ).bind(seq, nowIso),
    ];
    return wasted ? all : all.slice(0, 2);   // only a wasted file can start a penalty
  }
  /**
   * A handle's waste rate (WASTE_*): its rolling window (decided, wasted) and, while it holds, its penalty (deprioritized
   * until; the rate, decided and wasted that set it). Shown with each of its submissions (submission).
   */
  async waste(handle: string, now = new Date()) {
    await this.init();
    const cut = new Date(now.getTime() - WASTE_WINDOW_DAYS * 86400_000).toISOString().slice(0, 13);
    const [win, pen] = await Promise.all([
      this.db.prepare(
        `SELECT COALESCE(SUM(decided), 0) AS d, COALESCE(SUM(wasted), 0) AS w FROM sub_waste_hours WHERE handle = lower(?1) AND hour > ?2
           AND hour > COALESCE((SELECT substr(penalized_at, 1, 13) FROM sub_waste WHERE handle = lower(?1)), '')`,
      ).bind(handle, cut).first<{ d: number; w: number }>(),
      this.db.prepare("SELECT until, rate, decided, wasted, penalized_at FROM sub_waste WHERE handle = lower(?) AND until > ?")
        .bind(handle, now.toISOString()).first<{ until: string; rate: number; decided: number; wasted: number; penalized_at: string }>(),
    ]);
    const decided = Number(win?.d ?? 0), wasted = Number(win?.w ?? 0);
    return {
      windowDays: WASTE_WINDOW_DAYS, decided, wasted, rate: decided ? wasted / decided : null, deprioritized: Boolean(pen),
      ...(pen ? { until: pen.until, since: pen.penalized_at, penalty: { rate: Number(pen.rate), decided: Number(pen.decided), wasted: Number(pen.wasted) } } : {}),
      rule: `over at least ${WASTE_MIN_DECIDED} files decided in the last ${WASTE_WINDOW_DAYS} days, more than ${Math.round(WASTE_RATE * 100)}% rejected `
        + `for a Lean or lint error: the handle's submissions are claimed after everyone else's for ${WASTE_PENALTY_HOURS} hours`,
    };
  }
  /**
   * A deferral that keeps a refused push's place, counted (only from the claim that holds the file): null while it may
   * keep it, else the reason it is rejected with.
   */
  private deferStmts(r: QueueResult, claim: string, nowIso: string): D1Stmt[] {
    // not a failed attempt (the claim's count is given back). slow: a second try owed, counted (sub_slow) in the same
    // batch as the release, only while this claim holds the file: per receipt, both or neither (a report that fails part-way
    // leaves the receipts it did not reach as they were). slowPassed clears the counts, slow and runnerFault add to them,
    // then the release (the last statement)
    // (binds are contiguous: ?1 seq, ?2 claim, then ?3 the time where a statement uses it)
    const held = "FROM sub_queue WHERE seq = ?1 AND claim = ?2 AND state = 'claimed'";
    const pre: D1Stmt[] = [];
    if (r.slowPassed) pre.push(this.db.prepare(`DELETE FROM sub_slow WHERE seq IN (SELECT seq ${held})`).bind(r.seq, claim));
    if (r.slow) {
      pre.push(this.db.prepare(`INSERT INTO sub_slow (seq, n, f, at) SELECT seq, 1, 0, ?3 ${held}
          ON CONFLICT(seq) DO UPDATE SET n = n + 1, at = excluded.at`).bind(r.seq, claim, nowIso));
    }
    if (r.runnerFault) {
      pre.push(this.db.prepare(`INSERT INTO sub_slow (seq, n, f, at) SELECT seq, 0, 1, ?3 ${held}
          ON CONFLICT(seq) DO UPDATE SET f = f + 1, at = excluded.at`).bind(r.seq, claim, nowIso));
    }
    // needsLocal: marked (a claim with noLocal leaves its submission out); any other deferral clears the mark
    pre.push(r.needsLocal
      ? this.db.prepare(`INSERT INTO sub_needs_local (seq, at) SELECT seq, ?3 ${held} ON CONFLICT(seq) DO UPDATE SET at = excluded.at`).bind(r.seq, claim, nowIso)
      : this.db.prepare(`DELETE FROM sub_needs_local WHERE seq IN (SELECT seq ${held})`).bind(r.seq, claim));
    return [...pre, this.db.prepare(
      `UPDATE sub_queue SET state = 'queued', reason = ?, retry_at = ?, claim = NULL, claim_until = NULL,
         attempts = MAX(attempts - 1, 0), updated_at = ? WHERE seq = ? AND claim = ? AND state = 'claimed'`,
    ).bind(r.reason ?? "", r.retryAt ?? null, nowIso, r.seq, claim)];
  }
  private async keep(claim: string, r: QueueResult, now: Date): Promise<{ reason: string; backstop: boolean } | null> {
    const held = await this.db.prepare("SELECT 1 AS x FROM sub_queue WHERE seq = ? AND claim = ? AND state = 'claimed'").bind(r.seq, claim).first();
    if (!held) return null;
    const nowIso = now.toISOString(), gap = new Date(now.getTime() - KEEP_GAP_HOURS * 3600_000).toISOString();
    // "mark" (in a refused push, not pushed alone): only a keep for the claim's order (no count, no clock)
    await this.db.prepare(
      `INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?1, ?2, ?3, ?3, 1, ?3) ON CONFLICT (seq) DO UPDATE SET
         n = CASE WHEN last_at < ?4 THEN 0 ELSE n END + excluded.n, since = CASE WHEN last_at < ?4 THEN excluded.since ELSE since END,
         kept = CASE WHEN last_at < ?4 THEN 0 ELSE kept END + 1, last_at = excluded.last_at, first_at = COALESCE(first_at, since, excluded.first_at)`,
    ).bind(r.seq, r.keep === "count" ? 1 : 0, nowIso, gap).run();
    if (r.keep === "lone") {   // the run of "lone" keeps: a new one after a gap of KEEP_GAP_HOURS
      await this.db.prepare("UPDATE sub_keeps SET lone_since = CASE WHEN lone_since IS NULL OR lone_at < ?1 THEN ?2 ELSE lone_since END, lone_at = ?2 WHERE seq = ?3")
        .bind(gap, nowIso, r.seq).run();
    }
    if (r.keep === "mark") {   // not pushed alone (the job's budget): it does not break a run of lone keeps
      await this.db.prepare("UPDATE sub_keeps SET lone_at = ?1 WHERE seq = ?2 AND lone_since IS NOT NULL AND lone_at >= ?3").bind(nowIso, r.seq, gap).run();
    }
    const limit = r.keep === "mark" ? null : await this.keepLimit(r, now);   // (KEEP_LONE_HOURS, KEEP_MAX, KEEP_HOURS first)
    if (limit) return { reason: limit, backstop: false };
    const over = await this.overKept(r.seq, now, r.reason);   // then the backstop
    return over ? { reason: over, backstop: true } : null;
  }
  private async keepLimit(r: QueueResult, now: Date): Promise<string | null> {
    const k = await this.db.prepare("SELECT n, since, lone_since FROM sub_keeps WHERE seq = ?").bind(r.seq).first<{ n: number; since: string; lone_since: string | null }>();
    if (!k) return null;
    const why = (r.reason ?? "").slice(0, 160);
    if (r.keep === "lone") {   // neither counted nor on the clock: bounded by KEEP_LONE_HOURS from the first of the run
      if (k.lone_since && now.getTime() - Date.parse(k.lone_since) >= this.loneHours * 3600_000) {
        return `${why} (the push has failed with this file alone, nothing else landing, since ${k.lone_since}, over ${this.loneHours} hours: rejected, so it holds no place; send it again)`.slice(0, 300);
      }
      return null;
    }
    if (Number(k.n) >= KEEP_MAX) return `${why} (refused with this file alone ${k.n} times: rejected, so it holds no place; send it again once GitHub takes it)`.slice(0, 300);
    if (now.getTime() - Date.parse(k.since) >= KEEP_HOURS * 3600_000) {
      return `${why} (the push has failed since ${k.since}, over ${KEEP_HOURS} hours: rejected, so it holds no place; send it again)`.slice(0, 300);
    }
    return null;
  }
  /** The backstop (KEEP_MAX_HOURS): the reason a receipt whose first keep is that old is rejected, else null. */
  private async overKept(seq: number, now: Date, reason?: string): Promise<string | null> {
    const k = await this.db.prepare(
      `SELECT COALESCE(k.first_at, k.since) AS first, ${pauseDays("COALESCE(k.first_at, k.since)", "r.handle", this.maxHours)} AS pause
       FROM sub_keeps k JOIN sub_receipts r ON r.seq = k.seq WHERE k.seq = ?`,
    ).bind(seq).first<{ first: string; pause: number }>();
    if (!k?.first || now.getTime() < Date.parse(k.first) + this.maxHours * 3600_000 + Number(k.pause) * 86400_000) return null;
    return `${(reason ?? "").slice(0, 120)} (kept since ${k.first}, not landed within ${this.maxHours} hours: rejected, so it holds no place; send it again)`.slice(0, 300);
  }
  /** The backstop at a claim: receipts kept since KEEP_MAX_HOURS, not held by a live claim, rejected. */
  private async expireKept(now: Date) {
    const nowIso = now.toISOString(), cut = new Date(now.getTime() - this.maxHours * 3600_000).toISOString();
    // (the backstop's clock stops while the receipt's handle is deprioritized: WASTE_*, pauseDays)
    const r = await this.db.prepare(
      `SELECT q.seq, COALESCE(k.first_at, k.since) AS first FROM sub_keeps k JOIN sub_queue q ON q.seq = k.seq
       JOIN sub_receipts r ON r.seq = q.seq
       WHERE COALESCE(k.first_at, k.since) <= ?1 AND (q.state = 'queued' OR (q.state = 'claimed' AND q.claim_until < ?2))
         AND julianday(?2) >= julianday(COALESCE(k.first_at, k.since)) + ?3 / 24.0 + ${pauseDays("COALESCE(k.first_at, k.since)", "r.handle", this.maxHours)}
       LIMIT 500`,
    ).bind(cut, nowIso, this.maxHours).all<{ seq: number; first: string }>();
    for (const x of r.results) {
      await this.db.batch([
        this.db.prepare(
          `UPDATE sub_queue SET state = 'rejected', reason = ?1, claim = NULL, claim_until = NULL, updated_at = ?2
           WHERE seq = ?3 AND (state = 'queued' OR (state = 'claimed' AND claim_until < ?2)) AND ${pastBackstop("?3", "?2", this.maxHours)}`,
        ).bind(`kept since ${x.first}, not landed within ${this.maxHours} hours: rejected, so it holds no place; send it again`, nowIso, x.seq),
        this.release(Number(x.seq)),
      ]);
    }
  }
  /**
   * The starvation guard's turn, across all claims, at most once every CLAIM_STARVE_EVERY_MINUTES: taken atomically (the
   * previous time, to give back with starveRefund if the claim then does not take the submission), or null.
   */
  private async starveSlot(now: Date): Promise<string | null> {
    const nowIso = now.toISOString(), cut = new Date(now.getTime() - CLAIM_STARVE_EVERY_MINUTES * 60_000).toISOString();
    await this.db.prepare("INSERT OR IGNORE INTO sub_meta (k, v) VALUES ('starved_at', '1970-01-01T00:00:00.000Z')").run();
    const prev = await this.db.prepare("SELECT v FROM sub_meta WHERE k = 'starved_at'").first<{ v: string }>();
    if (!prev || prev.v > cut) return null;
    const took = changes(await this.db.prepare("UPDATE sub_meta SET v = ? WHERE k = 'starved_at' AND v = ?").bind(nowIso, prev.v).run()) > 0;
    return took ? prev.v : null;
  }
  private async starveRefund(prev: string) {
    await this.db.prepare("UPDATE sub_meta SET v = ? WHERE k = 'starved_at'").bind(prev).run();
  }
  /**
   * Receipts whose first "lone" keep is KEEP_LONE_HOURS old and that are still not on main, not held by a live claim:
   * rejected (their claims given up), whether or not a job claims them again (one claimed after others may not be).
   */
  private async expireLone(now: Date) {
    const nowIso = now.toISOString(), cut = new Date(now.getTime() - this.loneHours * 3600_000).toISOString();
    const gap = new Date(now.getTime() - KEEP_GAP_HOURS * 3600_000).toISOString();
    // an unbroken run: its latest "lone" keep within KEEP_GAP_HOURS (a file that failed alone once, long ago, and was
    // only deferred since, is not ended)
    const r = await this.db.prepare(
      `SELECT q.seq, k.lone_since FROM sub_keeps k JOIN sub_queue q ON q.seq = k.seq WHERE k.lone_since <= ? AND k.lone_at >= ?
         AND (q.state = 'queued' OR (q.state = 'claimed' AND q.claim_until < ?)) LIMIT 500`,
    ).bind(cut, gap, nowIso).all<{ seq: number; lone_since: string }>();
    for (const x of r.results) {
      await this.db.batch([
        this.db.prepare(
          `UPDATE sub_queue SET state = 'rejected', reason = ?, claim = NULL, claim_until = NULL, updated_at = ?
           WHERE seq = ? AND (state = 'queued' OR (state = 'claimed' AND claim_until < ?))`,
        ).bind(`the push to main failed with this file alone, nothing else landing, since ${x.lone_since}, over ${this.loneHours} hours: rejected, so it holds no place; send it again`, nowIso, x.seq, nowIso),
        this.release(Number(x.seq)),
      ]);
    }
  }
  /**
   * Filed early, at a claim (PREREQ_HOLD_MAX_HOURS, above), while the main index is fresh: new receipts get their row
   * (a proof its prerequisite, sub_prereq; a statement or reduction its path, sub_prereq_wait), decided ones lose it;
   * never-claimed proofs the index of exactly the job's commit of main (`main`) shows filed early are rejected, their
   * path claims given up (as report's rejections); and the hold's window and the index generation are returned, or
   * null: nothing held (no index, stale, pending, nothing a proof can wait for, or any error: fail open). Bounded, a
   * claim: PREREQ_SCAN new receipts read; PREREQ_WINDOW rows of each table looked at, from rotating cursors (sub_meta
   * prereq_gc, prereq_wait_gc: each claim the next window, from the start again after the last); FILED_EARLY_MAX
   * rejected.
   */
  private async prereqHold(now: Date, main?: string): Promise<{ since: string; gen: number } | null> {
    const deps = this.prereqDeps;
    if (!deps) return null;   // (a store built without the hold: nothing held, as before)
    try {
      const snap = await this.mainSnapshot([], now, this.mainMaxAgeMs);
      if (!snap) return null;   // missing, stale, a sync in progress or unreadable: nothing more (fail open)
      const nowIso = now.toISOString(), gen = snap.gen, guard = deps.mainGenGuard, W = PREREQ_WINDOW;
      const since = new Date(now.getTime() - Math.min(PREREQ_HOLD_MAX_HOURS, this.maxHours * 0.75) * 3600_000).toISOString();
      // the cursors: the last receipt read (prereq_seq) and where each table's window starts
      const k = await this.db.prepare(
        `SELECT (SELECT v FROM sub_meta WHERE k = 'prereq_seq') AS f, (SELECT v FROM sub_meta WHERE k = 'prereq_gc') AS c,
           (SELECT v FROM sub_meta WHERE k = 'prereq_wait_gc') AS w`,
      ).first<{ f: string | null; c: string | null; w: string | null }>();
      const from = Number(k?.f ?? 0) || 0, c = Number(k?.c ?? 0) || 0, w = Number(k?.w ?? 0) || 0;
      // the new outstanding receipts, from where the last claim stopped (the backlog: PREREQ_SCAN a claim), each state by
      // its own index range (sub_queue_state), merged in seq order
      const fresh = (await this.db.prepare(
        `SELECT c.seq, r.path FROM (SELECT seq FROM sub_queue WHERE state = 'queued' AND seq > ?1
           UNION ALL SELECT seq FROM sub_queue WHERE state = 'claimed' AND seq > ?1 ORDER BY seq LIMIT ${PREREQ_SCAN}) c
         CROSS JOIN sub_receipts r ON r.seq = c.seq`,
      ).bind(from).all<{ seq: number; path: string }>()).results;
      // (new rows written first) then the cleanup, a window of each table (the cursor moved first, to the window's
      // last row, or back to the start after the last window): proofs decided (landed or rejected; a quarantined one keeps its row, a maintainer may
      // release it), and receipts no longer waiting (decided, or landed before the window or with their path in the index)
      const next = (t: string) => `(SELECT CASE WHEN COUNT(*) >= ${W} THEN MAX(seq) ELSE 0 END FROM (SELECT seq FROM ${t} WHERE seq > ?1 ORDER BY seq LIMIT ${W}))`;
      const maint = [];
      if (fresh.length) {
        // (proofs only: the owner's filed-early rule is about proofs; prerequisiteOf also answers for reductions)
        const pre = fresh.flatMap((x) => {
          const p = x.path.startsWith("proofs/") ? deps.prerequisiteOf(x.path) : null;
          return p ? [[Number(x.seq), p]] : [];
        });
        const wait = fresh.filter((x) => x.path.startsWith("statements/") || x.path.startsWith("reductions/")).map((x) => [Number(x.seq), x.path]);
        // (a proof whose prerequisite came in its own submission is exempt, so it gets no row: neither held nor
        // rejected. The submission's receipts are one range of seqs, written in one transaction: its first and last by
        // the submission index, then that range of the prerequisite's path by (path, seq))
        if (pre.length) {
          maint.push(this.db.prepare(
            `INSERT OR IGNORE INTO sub_prereq (seq, pre) SELECT j.seq, j.pre
               FROM (SELECT json_extract(value, '$[0]') AS seq, json_extract(value, '$[1]') AS pre FROM json_each(?1)) j CROSS JOIN sub_receipts r ON r.seq = j.seq
               WHERE NOT EXISTS (SELECT 1 FROM sub_receipts rs INDEXED BY sub_receipts_path WHERE rs.path = j.pre
                 AND rs.seq >= (SELECT MIN(seq) FROM sub_receipts WHERE submission = r.submission)
                 AND rs.seq <= (SELECT MAX(seq) FROM sub_receipts WHERE submission = r.submission) AND rs.submission = r.submission)`,
          ).bind(JSON.stringify(pre)));
        }
        if (wait.length) {
          maint.push(this.db.prepare(`INSERT OR IGNORE INTO sub_prereq_wait (seq, path) SELECT json_extract(value, '$[0]'), json_extract(value, '$[1]') FROM json_each(?)`)
            .bind(JSON.stringify(wait)));
        }
        maint.push(this.db.prepare("INSERT INTO sub_meta (k, v) VALUES ('prereq_seq', ?1) ON CONFLICT (k) DO UPDATE SET v = ?1 WHERE CAST(v AS INTEGER) < ?1")
          .bind(Math.max(...fresh.map((x) => Number(x.seq)))));
      }
      maint.push(
        this.db.prepare(`INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('prereq_gc', ${next("sub_prereq")})`).bind(c),
        this.db.prepare(
          `DELETE FROM sub_prereq WHERE seq IN (SELECT p.seq FROM (SELECT seq FROM sub_prereq WHERE seq > ?1 ORDER BY seq LIMIT ${W}) p
             WHERE NOT EXISTS (SELECT 1 FROM sub_queue q WHERE q.seq = p.seq AND q.state NOT IN ('landed', 'rejected')))`,
        ).bind(c),
        this.db.prepare(`INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('prereq_wait_gc', ${next("sub_prereq_wait")})`).bind(w),
        this.db.prepare(
          `DELETE FROM sub_prereq_wait WHERE seq IN (SELECT p.seq FROM (SELECT seq, path FROM sub_prereq_wait WHERE seq > ?1 ORDER BY seq LIMIT ${W}) p
             WHERE NOT EXISTS (SELECT 1 FROM sub_queue q WHERE q.seq = p.seq AND (q.state IN ('queued', 'claimed')
               OR (q.state = 'landed' AND q.landed_at > ?2 AND NOT EXISTS (SELECT 1 FROM main_files m WHERE m.path = p.path AND ${onMain("m")})))))`,
        ).bind(w, since),
      );
      await this.db.batch(maint);
      if (main && main === snap.commit) {
        // filed early, by the index of the job's own commit (a known first addition only): queued, never claimed (a claim
        // that lapsed may have pushed: the job credits that, "landed earlier"), no exemption. The candidates, from this
        // claim's window of sub_prereq (e: materialized, by primary keys)...
        const early = (await this.db.prepare(
          `WITH e AS MATERIALIZED (SELECT q.seq, p.pre, r.submission, r.path FROM (SELECT seq, pre FROM sub_prereq WHERE seq > ?1 ORDER BY seq LIMIT ${W}) p
             CROSS JOIN sub_queue q ON q.seq = p.seq CROSS JOIN sub_receipts r ON r.seq = q.seq CROSS JOIN main_files m ON m.path = p.pre
             WHERE q.state = 'queued' AND ${onMain("m")} AND m.added_at IS NOT NULL AND ${sec("m.added_at")} > ${sec("r.received_at")})
           SELECT e.seq FROM e WHERE NOT EXISTS (SELECT 1 FROM sub_claim_files cf WHERE cf.seq = e.seq)
             AND NOT EXISTS (SELECT 1 FROM main_files mo WHERE mo.path = e.path AND ${onMain("mo")})
           ORDER BY e.seq LIMIT ${FILED_EARLY_MAX}`,
        ).bind(c).all<{ seq: number }>()).results.map((x) => Number(x.seq));
        // ...then rejected in ONE transaction, every condition checked again in the write, guarded by the index's
        // generation and commit (a sync or reset since: nothing changes), with their path claims and rows given up
        const stmts = [];
        for (let i = 0; i < early.length; i += FILED_EARLY_CHUNK) {
          const chunk = JSON.stringify(early.slice(i, i + FILED_EARLY_CHUNK));
          stmts.push(
            this.db.prepare(
              `UPDATE sub_queue SET state = 'rejected', claim = NULL, claim_until = NULL, updated_at = ?1,
                 reason = 'filed early: received before its prerequisite ' || (SELECT p.pre FROM sub_prereq p WHERE p.seq = sub_queue.seq)
                   || ' was on main; send it again now that it is'
               WHERE seq IN (SELECT value FROM json_each(?2)) AND state = 'queued'
                 AND NOT EXISTS (SELECT 1 FROM sub_claim_files cf WHERE cf.seq = sub_queue.seq)
                 AND ${guard.replace("?", "?3")} AND EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha = ?4)
                 AND EXISTS (SELECT 1 FROM sub_prereq p CROSS JOIN sub_receipts r ON r.seq = p.seq CROSS JOIN main_files m ON m.path = p.pre
                   WHERE p.seq = sub_queue.seq AND ${onMain("m")} AND m.added_at IS NOT NULL AND ${sec("m.added_at")} > ${sec("r.received_at")}
                     AND NOT EXISTS (SELECT 1 FROM main_files mo WHERE mo.path = r.path AND ${onMain("mo")})
                     AND NOT EXISTS (SELECT 1 FROM sub_receipts rs INDEXED BY sub_receipts_submission WHERE rs.submission = r.submission AND rs.path = p.pre))`,
            ).bind(nowIso, chunk, gen, main),
            this.db.prepare(
              `DELETE FROM sub_taken WHERE seq IN (SELECT value FROM json_each(?1))
                 AND EXISTS (SELECT 1 FROM sub_queue q WHERE q.seq = sub_taken.seq AND q.state = 'rejected')`,
            ).bind(chunk),
            this.db.prepare(
              `DELETE FROM sub_prereq WHERE seq IN (SELECT value FROM json_each(?1))
                 AND EXISTS (SELECT 1 FROM sub_queue q WHERE q.seq = sub_prereq.seq AND q.state = 'rejected')`,
            ).bind(chunk),
          );
        }
        if (stmts.length) {
          const out = await this.db.batch(stmts);
          let done = 0;
          for (let i = 0; i < out.length; i += 3) done += changes(out[i]);
          if (done < early.length) return null;   // the index (or a receipt) moved meanwhile: nothing held this claim
        }
      }
      // the hold, only while something a proof can wait for is: a statement or reduction outstanding, or landed within the
      // window and not in the index yet (the first and the last PREREQ_WINDOW rows of sub_prereq_wait, which the cleanup
      // keeps short: decided rows it has not reached yet at one end do not hide a receipt waiting at the other)
      const live = (dir: string) => `EXISTS (SELECT 1 FROM (SELECT seq, path FROM sub_prereq_wait ORDER BY seq ${dir} LIMIT ${W}) p CROSS JOIN sub_queue q ON q.seq = p.seq
           WHERE q.state IN ('queued', 'claimed') OR (q.state = 'landed' AND q.landed_at > ?1
             AND NOT EXISTS (SELECT 1 FROM main_files m WHERE m.path = p.path AND ${onMain("m")})))`;
      const on = await this.db.prepare(`SELECT ${live("DESC")} OR ${live("ASC")} AS x`).bind(since).first<{ x: number }>();
      return Number(on?.x) ? { since, gen } : null;
    } catch {
      return null;   // fail open: the claim goes on as without the rule
    }
  }
  /**
   * A rejected receipt gives its claim up (in the same transaction as the rejection): the same file sent again is a new
   * receipt, with a new number and time, so a resend never keeps the rejected one's place in the filing order.
   */
  private release(seq: number) {
    return this.db.prepare(
      "DELETE FROM sub_taken WHERE seq = ?1 AND EXISTS (SELECT 1 FROM sub_queue WHERE seq = ?1 AND state = 'rejected')",
    ).bind(seq);
  }
  /**
   * The queue's purge, JOB-CONFIRMED (POST /api/queue purge_candidates then purge_confirm, from tools/site_batch.sh
   * --main-sync; lib/mainpurge.ts). The site never rejects a receipt on its copy of main alone: it OFFERS candidates
   * (here), the batch job judges each against main as it fetched it itself (the same judgement as a claim's "already
   * on main" / "already proved", on its own tree), and only the receipts it confirms are rejected (purgeConfirm).
   *
   * purgeCandidates: queued receipts that the site's copy of main (main_files, one snapshot) says can no longer land:
   *   - a statements/ or reductions/ path on main, or any path whose bytes on main are the receipt's: already_on_main;
   *   - a proofs/ path on main whose proof is not at least 5% and 20 characters shorter than main's, comments and
   *     spaces not counted (o.normLen and o.shorter, lib/mainindex.ts normLen and isShorter): not_shorter; such a
   *     candidate carries its own length (normLen), so the job need not read its bytes.
   * Only receipts that nothing but their bytes decides (ELIG): state 'queued', never claimed (sub_claim_files), never
   * lapsed (sub_lapses), never tried, deferred or kept (attempts, reason, retry_at, sub_keeps: receipts from before
   * those tables); received by the time the copy of main was observed (received_at <= observedAt), on a copy at most
   * maxAgeMs old (lib/mainpurge.ts PURGE_MAX_AGE_MS); and never a statement or reduction while another receipt of its
   * submission is still queued, claimed or quarantined (LONE: a proof sent with it needs it, as filed with it, whoever's
   * statement main has). A proof whose length on the copy is unknown, or whose bytes the store does not hold or are
   * larger than the call's budget, is not offered. A path the copy does not list, or lists from another load, neither.
   * Bounded (D1, the Worker's memory): at most `scan` receipts examined a call, shared between the receipts at `paths`
   * (the newest PURGE_PER_PATH of each, by receipt number first, then by key), then the TAIL of the queue (the queued
   * receipts after sub_meta 'purge_tail': those received since the last purge, the door's hinted files among them, so
   * that a file receipted on a path the copy already listed is a candidate at the next purge; half the rest of `scan`)
   * and a window of the queue after a cursor kept in sub_meta ('purge_after'; the rest), both taken from the (state,
   * seq) index alone: each stops at the first receipt received after the observation (receipt times never go back along
   * the chain, so every later one is newer too), where the window goes back to the start and the tail waits. Bodies are
   * read only for proofs that differ from the copy's, in seq order, at most `batchBytes` a read and `maxBytes` a call. At
   * most `limit` candidates a call; when the limit or the byte budget stops it, each cursor stays at the last receipt of
   * its own decided; tailDone says whether the tail was drained (else the job asks again, whatever the window's cursor).
   * Nothing is written: the offer names the cursors' next places (cursor, tail), which purgeConfirm
   * stores with the job's confirmations, so a round whose confirmations are lost moves neither.
   */
  async purgeCandidates(now: Date, o: {
    normLen: (src: string) => number; shorter: (cur: number, next: number) => boolean;
    paths?: string[]; limit?: number; scan?: number; maxBytes?: number; batchBytes?: number; maxAgeMs?: number;
  }): Promise<PurgeOffer> {
    await this.init();
    const limit = Math.max(1, o.limit ?? 200), scan = Math.max(1, o.scan ?? 2000);
    const maxBytes = Math.max(1, o.maxBytes ?? 8_000_000), batchBytes = Math.max(1, o.batchBytes ?? 2_000_000);
    const empty = (skipped: string): PurgeOffer => ({ candidates: [], commit: null, scanned: 0, cursor: null, tail: null, bytes: 0, skipped });
    // a recent copy of main only (lib/mainpurge.ts PURGE_MAX_AGE_MS: 5 minutes from main's observation, or less)
    const snap = await this.mainSnapshot([], now, Math.max(1, o.maxAgeMs ?? PURGE_MAX_AGE_MS));
    if (!snap) return empty("no_index");
    const observed = Date.parse(snap.observedAt);
    if (!Number.isFinite(observed)) return empty("no_index");
    const seenBy = new Date(observed).toISOString();
    const META = `q.seq, r.path, r.git_blob, r.sha256, m.blob AS main_blob, m.norm_len, (SELECT b.size FROM sub_blobs b WHERE b.sha256 = r.sha256) AS size`;
    type Meta = { seq: number; path: string; git_blob: string; sha256: string; main_blob: string; norm_len: number | null; size: number | null };
    // the candidates' metadata, by receipt number (primary keys only: sub_queue, sub_receipts, main_files by path)
    const bySeq = async (seqs: number[]) => (await this.db.prepare(
      `SELECT ${META} FROM json_each(?) s CROSS JOIN sub_queue q ON q.seq = s.value CROSS JOIN sub_receipts r ON r.seq = q.seq
         JOIN main_files m ON m.path = r.path AND m.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1)
       WHERE r.received_at <= ? AND ${PURGE_ELIG} AND ${PURGE_LONE}`,
    ).bind(JSON.stringify(seqs), seenBy).all<Meta>()).results;
    const cand = new Map<number, Meta>();
    let examined = 0;
    const paths = [...new Set(o.paths ?? [])];
    for (let i = 0; i < paths.length && examined < scan; i += 500) {
      // first the receipt numbers: each path's newest PURGE_PER_PATH receipts (sub_receipts_path, a range per path from
      // json_each: rows read bounded by the paths, whatever else is queued); then those receipts by primary key
      const ids = (await this.db.prepare(
        `SELECT r.seq FROM json_each(?) p CROSS JOIN sub_receipts r INDEXED BY sub_receipts_path ON r.path = p.value
           AND r.seq >= COALESCE((SELECT x.seq FROM sub_receipts x INDEXED BY sub_receipts_path WHERE x.path = p.value ORDER BY x.seq DESC LIMIT 1 OFFSET ${PURGE_PER_PATH - 1}), 0)`,
      ).bind(JSON.stringify(paths.slice(i, i + 500))).all<{ seq: number }>()).results.map((x) => Number(x.seq)).sort((a, b) => a - b);
      const take = ids.slice(0, scan - examined);
      examined += take.length;
      for (let j = 0; j < take.length; j += 500) for (const x of await bySeq(take.slice(j, j + 500))) cand.set(Number(x.seq), x);
    }
    const meta = async (k: string) => Number((await this.db.prepare("SELECT v FROM sub_meta WHERE k = ?").bind(k).first<{ v: string }>())?.v ?? 0) || 0;
    const after = await meta("purge_after"), tailAfter = await meta("purge_tail");
    // a stretch of the queue: at most `n` queue ids after `from` from the (state, seq) index, nothing else read; then
    // their receipt times by primary key, and the stretch cut at the first received after the observation (the end of
    // what this copy of main may judge)
    const stretch = async (from: number, n: number) => {
      const ids = (await this.db.prepare(
        "SELECT seq FROM sub_queue INDEXED BY sub_queue_state WHERE state = 'queued' AND seq > ? ORDER BY seq LIMIT ?",
      ).bind(from, n).all<{ seq: number }>()).results.map((x) => Number(x.seq));
      const late = ids.length ? (await this.db.prepare(
        "SELECT MIN(r.seq) AS seq FROM json_each(?) s CROSS JOIN sub_receipts r ON r.seq = s.value WHERE r.received_at > ?",
      ).bind(JSON.stringify(ids), seenBy).first<{ seq: number | null }>())?.seq ?? null : null;
      examined += ids.length;
      const kept = late === null ? ids : ids.filter((x) => x < Number(late));
      for (let i = 0; i < kept.length; i += 500) for (const x of await bySeq(kept.slice(i, i + 500))) cand.set(Number(x.seq), x);
      return { ids: kept, ended: ids.length < n || late !== null };
    };
    const tailLimit = Math.ceil(Math.max(0, scan - examined) / 2);
    const tail = tailLimit > 0 ? await stretch(tailAfter, tailLimit) : null;
    const winLimit = scan - examined;
    const window = winLimit > 0 ? await stretch(after, winLimit) : null;
    const all = [...cand.values()].sort((a, b) => Number(a.seq) - Number(b.seq));
    // a proof that differs from the copy's, of known length on both sides, and whose bytes fit in a call's budget (a
    // larger one is left alone: never read, never a stop): its body is needed
    const needsBody = (h: Meta) => h.path.startsWith("proofs/") && h.main_blob !== h.git_blob && h.norm_len !== null && h.size !== null && Number(h.size) <= maxBytes;
    const sure = (h: Meta) => h.main_blob === h.git_blob || !h.path.startsWith("proofs/");
    const out: PurgeCandidate[] = [];
    const lens = new Map<number, number>();
    let bytes = 0, stopBefore: number | null = null;
    for (let k = 0; k < all.length; k++) {
      const h = all[k], seq = Number(h.seq);
      if (out.length >= limit) { stopBefore = seq; break; }
      if (sure(h)) {
        out.push({ seq, path: h.path, gitBlob: h.git_blob, normLen: null, reason: "already_on_main" });
      } else if (needsBody(h)) {
        if (!lens.has(seq)) {
          // the next bodies needed, from this one on: at most batchBytes a read (this one at least), maxBytes a call, and
          // no more than the candidates still allowed (those certain on the way, already_on_main, count) or 500 a read
          const take: number[] = [];
          let sum = 0, certain = 0;
          const rem = limit - out.length;
          for (let j = k; j < all.length; j++) {
            if (take.length + certain >= rem || take.length >= 500) break;
            if (sure(all[j])) { certain++; continue; }
            if (!needsBody(all[j])) continue;
            const sz = Number(all[j].size);
            if (take.length && (sum + sz > batchBytes)) break;
            if (bytes + sum + sz > maxBytes) break;
            take.push(Number(all[j].seq)); sum += sz;
          }
          if (!take.length) { stopBefore = seq; break; }   // the byte budget: the rest next time
          bytes += sum;
          const r = await this.db.prepare(
            "SELECT r.seq, b.content FROM sub_receipts r JOIN sub_blobs b ON b.sha256 = r.sha256 WHERE r.seq IN (SELECT value FROM json_each(?))",
          ).bind(JSON.stringify(take)).all<{ seq: number; content: string }>();
          for (const x of r.results) lens.set(Number(x.seq), o.normLen(x.content));
          for (const t of take) if (!lens.has(t)) lens.set(t, -1);   // (its bytes gone: left alone)
        }
        const mine = lens.get(seq)!, cur = Number(h.norm_len);
        if (mine >= 0 && !o.shorter(cur, mine)) out.push({ seq, path: h.path, gitBlob: h.git_blob, normLen: mine, reason: "not_shorter" });
        // (a shorter proof: the batch job checks it when it claims it, tools/prooflen.py shorter)
      }
    }
    // the cursors' next places (stored by purgeConfirm with the confirmations): past the receipts of their stretch;
    // when the limit or the byte budget stopped before seq X, at the last of those before X (never before where it
    // was); the window back to the start once it reached the end of the queue or of what this copy of main may judge
    const upTo = (from: number, ids: number[]) => {
      let c = from;
      for (const w of ids) { if (stopBefore === null || w < stopBefore) c = Math.max(c, w); else break; }
      return c;
    };
    const next = !window ? after : stopBefore === null && window.ended ? 0 : upTo(after, window.ids);
    const nextTail = !tail ? tailAfter : upTo(tailAfter, tail.ids);
    // (the tail drained: its stretch reached the end of the queue, or of what this copy may judge, and every receipt of
    // it was decided; otherwise the job asks again even when the window came back to the start)
    const tailDone = !!tail && tail.ended && (stopBefore === null || tail.ids.every((w) => w < stopBefore!));
    return { candidates: out, commit: snap.commit, scanned: examined, cursor: next, tail: nextTail, tailDone, bytes };
  }
  /**
   * The receipts the batch job confirmed on main as it fetched it (o.commit, fetched at o.observedAt), rejected as the
   * lane rejects (state rejected, the reason, its path claim given up: release; no credit, no attempt counted), one
   * transaction, each only if still as a candidate is (ELIG: queued and never claimed, lapsed, tried or kept; LONE),
   * received by o.observedAt, and at the path the job judged. Anything else is left as it is (a claim meanwhile: the
   * lane decides it). In the same transaction, the purge's cursors (o.cursor, o.tail: the offer's, once the job judged
   * every candidate of it) move: only with the confirmations applied, so a lost round moves neither.
   */
  async purgeConfirm(now: Date, o: { commit?: string; observedAt?: string; items: PurgeConfirmItem[]; cursor?: number; tail?: number }): Promise<PurgeConfirmResult> {
    await this.init();
    const by = Date.parse(o.observedAt ?? "");
    const marks = ([["purge_after", o.cursor], ["purge_tail", o.tail]] as [string, number | undefined][]).filter(([, v]) => Number.isSafeInteger(v) && v! >= 0)
      .map(([k, v]) => this.db.prepare("INSERT INTO sub_meta (k, v) VALUES (?, ?) ON CONFLICT (k) DO UPDATE SET v = excluded.v").bind(k, String(v)));
    if (!o.items.length || !Number.isFinite(by) || !o.commit) {
      if (marks.length) await this.db.batch(marks);
      return { rejected: [], already_on_main: 0, not_shorter: 0 };
    }
    const seenBy = new Date(Math.min(by, now.getTime())).toISOString(), at = ` (main at ${o.commit.slice(0, 12)})`, nowIso = now.toISOString();
    const reasonOf = (x: PurgeConfirmItem) => x.reason === "not_shorter"
      ? `not_shorter: already proved: ${x.path} is on main${at}. A new proof replaces it only if it is at least 5% and 20 characters shorter, comments and spaces not counted (yours: ${x.len}, current: ${x.mainLen}); otherwise take another problem`
      : `already_on_main: already on main: ${x.path}${at} (someone else's was merged first, or the same file); rejected before any check; take another problem`;
    const stmts: D1Stmt[] = [];
    for (const x of o.items) {
      stmts.push(
        this.db.prepare(
          `UPDATE sub_queue AS q SET state = 'rejected', reason = ?, claim = NULL, claim_until = NULL, retry_at = NULL, updated_at = ?
           WHERE q.seq = ? AND ${PURGE_ELIG}
             AND EXISTS (SELECT 1 FROM sub_receipts r WHERE r.seq = q.seq AND r.path = ? AND r.received_at <= ? AND ${PURGE_LONE})`,
        ).bind(reasonOf(x).slice(0, 300), nowIso, x.seq, x.path, seenBy),
        this.release(x.seq),
      );
    }
    const res = await this.db.batch([...stmts, ...marks]);   // one transaction
    const done = o.items.filter((_, i) => changes(res[2 * i]) > 0);
    if (done.length) this.countsMem = null;
    return {
      rejected: done.map((d) => ({ seq: d.seq, reason: d.reason })),
      already_on_main: done.filter((d) => d.reason === "already_on_main").length,
      not_shorter: done.filter((d) => d.reason === "not_shorter").length,
    };
  }
  async credit(results: CreditState[], now: Date) {
    await this.init();
    let n = 0;
    for (const r of results) {
      // held: its due time; owed or withheld: tried again in two hours (so entries that keep failing yield to others);
      // ok, or refused (the ledger's answer is final): none, and owed() never selects them
      const due = r.credit === "held" ? (r.due ?? null) : r.credit === "ok" || r.credit === "refused" ? null : (r.due ?? new Date(now.getTime() + 2 * 3600_000).toISOString());
      n += changes(await this.db.prepare(
        "UPDATE sub_queue SET credit = ?, credit_due = ?, updated_at = ? WHERE seq = ? AND state = 'landed' AND (credit IS NULL OR credit != 'ok')",
      ).bind(r.credit, due, now.toISOString(), r.seq).run());
    }
    return n;
  }
  async owed(now: Date, limit: number): Promise<CreditReceipt[]> {
    await this.init();
    // (without the files' contents: the sweep needs the receipt and the landing commit only)
    const r = await this.db.prepare(
      `SELECT r.*, s.agent, s.model, '' AS content, q.state, q.landed_sha FROM sub_queue q
       JOIN sub_receipts r ON r.seq = q.seq JOIN sub_submissions s ON s.id = r.submission
       WHERE q.state = 'landed' AND q.credit IN ('owed', 'withheld', 'held') AND (q.credit_due IS NULL OR q.credit_due <= ?)
       ORDER BY COALESCE(q.credit_due, ''), q.seq LIMIT ?`,
    ).bind(now.toISOString(), limit).all<QueueRow>();
    return r.results.map((x) => ({ ...toQueueFile(x), state: String(x.state), landedSha: x.landed_sha ?? null }));
  }
  async receiptForCredit(seq: number): Promise<CreditReceipt | null> {
    await this.init();
    const x = await this.db.prepare(`${CREDIT_SELECT} WHERE q.seq = ?`).bind(seq)
      .first<QueueRow & { landed_at?: string | null }>();
    return x ? { ...toQueueFile(x), state: String(x.state), landedSha: x.landed_sha ?? null, landedAt: x.landed_at ?? null } : null;
  }
  // --- the index of main (lib/mainindex.ts) ---------------------------------------------------------------------------
  /** The recorded index from one row (null: none, or a full load in progress); `pending` while a sync is in progress. */
  async mainIndex() {
    await this.init();
    const r = await this.db.prepare("SELECT commit_sha, synced_at, observed_at, gen, pending FROM main_sync WHERE k = 1")
      .first<{ commit_sha: string; synced_at: string; observed_at: string | null; gen: number; pending: string | null }>();
    if (!r || !r.commit_sha) return null;
    return { commit: r.commit_sha, syncedAt: r.synced_at, observedAt: r.observed_at ?? "", gen: Number(r.gen), ...(r.pending ? { pending: r.pending } : {}) };
  }
  async mainSyncState(): Promise<MainSyncState> {
    await this.init();
    const r = await this.db.prepare("SELECT commit_sha, synced_at, observed_at, obs_commit, gen, pending, pending_at, sync_id, seq FROM main_sync WHERE k = 1")
      .first<{ commit_sha: string; synced_at: string; observed_at: string | null; obs_commit: string | null; gen: number; pending: string | null; pending_at: string | null; sync_id: string | null; seq: number }>();
    return {
      commit: r?.commit_sha || null, syncedAt: r?.commit_sha ? r.synced_at : null, observedAt: r?.observed_at ?? null,
      observedCommit: r?.observed_at ? (r.obs_commit || r.commit_sha || null) : null,
      gen: Number(r?.gen ?? 0), pending: r?.pending ?? null, pendingAt: r?.pending_at ?? null, syncId: r?.sync_id ?? null, seq: Number(r?.seq ?? 0),
    };
  }
  /**
   * The index's record and the files of these paths it holds, in ONE D1 batch (one transaction: the record and the rows
   * are of the same index): one statement per 500 paths, each passed as one JSON parameter (json_each), so D1's 100
   * parameters a statement never bind it. Null when the index cannot be used now (mainUsable, above) or
   * on any error.
   */
  async mainSnapshot(paths: string[], now: Date, maxAgeMs: number = MAIN_MAX_AGE_MS): Promise<MainSnapshot | null> {
    try {
      await this.init();
      const uniq = [...new Set(paths)];
      const stmts = [this.db.prepare("SELECT commit_sha, synced_at, observed_at, gen, pending FROM main_sync WHERE k = 1")];
      for (let i = 0; i < uniq.length; i += 500) {
        stmts.push(this.db.prepare(
          `SELECT path, blob, norm_len, added_at FROM main_files WHERE path IN (SELECT value FROM json_each(?))
             AND load_gen = (SELECT load_gen FROM main_sync WHERE k = 1)`,
        ).bind(JSON.stringify(uniq.slice(i, i + 500))));
      }
      const res = (await this.db.batch(stmts)) as { results?: Record<string, unknown>[] }[];
      if (!Array.isArray(res) || res.length !== stmts.length) return null;
      const m = res[0]?.results?.[0] as { commit_sha: string; observed_at: string | null; gen: number; pending: string | null } | undefined;
      if (!m || !mainUsable(m, now, maxAgeMs)) return null;
      const gen = Number(m.gen);
      if (!Number.isSafeInteger(gen)) return null;
      const files = new Map<string, MainFile>();
      for (const r of res.slice(1)) {
        if (!Array.isArray(r?.results)) return null;
        for (const x of r.results as { path: string; blob: string; norm_len: number | null; added_at: string | null }[]) {
          files.set(x.path, { blob: x.blob, normLen: x.norm_len === null ? null : Number(x.norm_len), addedAt: x.added_at ?? null });
        }
      }
      return { commit: m.commit_sha, gen, observedAt: m.observed_at as string, files };
    } catch {
      return null;
    }
  }
  /** Up to `limit` proofs of the current index whose norm_len is NULL (main_files_nolen: no scan of the index). */
  async mainUnknownLens(limit: number): Promise<{ path: string; blob: string }[]> {
    await this.init();
    const r = await this.db.prepare(
      `SELECT path, blob FROM main_files WHERE load_gen = (SELECT load_gen FROM main_sync WHERE k = 1) AND norm_len IS NULL
         AND path >= 'proofs/' AND path < 'proofs0' ORDER BY path LIMIT ?`,
    ).bind(Math.max(0, Math.min(1000, Math.floor(limit)))).all<{ path: string; blob: string }>();
    return (r.results ?? []).map((x) => ({ path: x.path, blob: x.blob }));
  }
  /**
   * One chunk of a sync (lib/mainindex.ts MainIndexStore.mainSync), in ONE transaction: whether it applies checked first
   * (a row of sub_guard whose CHECK fails the transaction otherwise: it must apply and must not be already applied), then
   * the record moved (a reset: a new gen and load_gen; the sync's id and this chunk's number), the removed paths out of
   * the index, the added ones written (all of the row, added_at included), and on the last chunk the index published. A
   * chunk that does not apply writes nothing: "ok" when it is one already applied (a retry: same syncId and seq),
   * "base_mismatch" otherwise.
   */
  async mainSync(r: MainSyncRequest, now: Date): Promise<MainSyncResult> {
    await this.init();
    const at = now.toISOString(), stale = new Date(now.getTime() - MAIN_STALE_MS).toISOString();
    const observed = observedSecond(r.observedAt, now);
    const norm = (t: string) => new Date(Date.parse(t)).toISOString();
    const P = [r.commit, r.base ?? "", r.expect ?? "", r.syncId, r.seq, stale, r.expectSync?.syncId ?? "", r.expectSync?.seq ?? 0, observed];
    // ?1 commit, ?2 base ('' for a full load), ?3 expect ('' none), ?4 syncId, ?5 seq, ?6 stale (a pending_at before it),
    // ?7 ?8 the stale sync the job read and takes over ('' and 0: none), ?9 when the job observed ?1 on main
    // (a takeover only of the very sync the job looked at, at the chunk it saw, still stale: never of one that moved on)
    // Observations are ordered strictly (mainFresh): a chunk applies only when the record's newest observation of main is
    // older than this one, or of the same second AND of the same commit (two observations of different commits in one
    // second are unordered: neither may replace the other). Checked in the guard itself, so in the same transaction as the
    // write. Only a sync that keeps the recorded commit (a delta from it to itself) is never refused by it. A sync's first
    // chunk records its observation (below), so a takeover of it must be newer still.
    const applies0 = r.reset
      ? `(NOT EXISTS (SELECT 1 FROM main_sync WHERE k = 1) OR EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND
           ((pending IS NULL AND ?7 = '' AND commit_sha = ?3) OR (pending IS NOT NULL AND pending_at < ?6 AND ?7 <> '' AND sync_id = ?7 AND seq = ?8))))`
      : r.seq === 1
        ? `EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND pending IS NULL AND ?2 <> '' AND commit_sha = ?2)`
        : `EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND pending = ?1 AND sync_id = ?4 AND seq = ?5 - 1)`;
    const confirm = !r.reset && r.seq === 1 && r.base === r.commit;
    // (a sync that keeps the recorded commit, a confirmation or a re-read of some lengths, is never refused by it; nor is
    // the next chunk of a sync in progress, ordered by its first: nothing but a takeover, a new sync id, moves the record
    // while a sync is in progress)
    const applies = r.reset ? `(${applies0} AND ${mainFresh("?1", "?9")})`
      : r.seq === 1 ? `(${applies0} AND (EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha = ?1) OR ${mainFresh("?1", "?9")}))`
      : applies0;
    const all = "COALESCE(?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9) IS NOT NULL";   // (every parameter named in each statement: D1 counts them)
    const applied = `EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND sync_id = ?4 AND seq = ?5 AND (pending = ?1 OR (pending IS NULL AND commit_sha = ?1)))`;
    // (a chunk already applied is never applied again, even where it would apply: a retried one-chunk sync of the commit
    // it published, whose record is then its own base or expect, must not bump gen twice)
    const stmts = [this.db.prepare(`INSERT OR REPLACE INTO sub_guard (id, ok) VALUES (3, (SELECT CASE WHEN ${applies} AND NOT ${applied} AND ${all} THEN 1 ELSE 0 END))`).bind(...P)];
    // (the newest observation: ?3 when it is not older than the record's, which then names its commit ?1; a plain max)
    const observe = `observed_at = CASE WHEN observed_at IS NOT NULL AND observed_at > ?3 THEN observed_at ELSE ?3 END,
           obs_commit = CASE WHEN observed_at IS NOT NULL AND observed_at > ?3 THEN obs_commit ELSE ?1 END`;
    if (r.reset) {
      stmts.push(this.db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at) VALUES (1, '', '') ON CONFLICT (k) DO NOTHING"));
      stmts.push(this.db.prepare(
        `UPDATE main_sync SET gen = gen + 1, load_gen = gen + 1, commit_sha = '', synced_at = '',
           pending = ?1, pending_at = ?2, sync_id = ?4, seq = 1, ${observe} WHERE k = 1`,
      ).bind(r.commit, at, observed, r.syncId));
    } else if (r.seq === 1 && !confirm) {
      stmts.push(this.db.prepare(`UPDATE main_sync SET pending = ?1, pending_at = ?2, sync_id = ?4, seq = 1, ${observe} WHERE k = 1`)
        .bind(r.commit, at, observed, r.syncId));
    } else {
      stmts.push(this.db.prepare("UPDATE main_sync SET pending = ?1, pending_at = ?2, sync_id = ?3, seq = ?4 WHERE k = 1").bind(r.commit, at, r.syncId, r.seq));
    }
    if (r.removed.length) {
      stmts.push(this.db.prepare(
        "UPDATE main_files SET load_gen = NULL WHERE path IN (SELECT value FROM json_each(?1)) AND load_gen = (SELECT load_gen FROM main_sync WHERE k = 1)",
      ).bind(JSON.stringify(r.removed)));
    }
    if (r.added.length) {
      // (the whole row is the job's, added_at included: the oldest first-parent addition over main's whole history, or
      // NULL, unknown; nothing kept from a row of an earlier or abandoned load)
      stmts.push(this.db.prepare(
        `INSERT INTO main_files (path, blob, norm_len, added_at, load_gen)
         SELECT json_extract(value, '$.path'), json_extract(value, '$.blob'), json_extract(value, '$.normLen'), json_extract(value, '$.addedAt'),
           (SELECT load_gen FROM main_sync WHERE k = 1)
         FROM json_each(?1) WHERE true
         ON CONFLICT (path) DO UPDATE SET blob = excluded.blob, norm_len = excluded.norm_len, load_gen = excluded.load_gen,
           added_at = excluded.added_at`,
      ).bind(JSON.stringify(r.added.map((e) => ({ path: e.path, blob: e.blob, normLen: e.normLen, addedAt: e.addedAt === null ? null : norm(e.addedAt) })))));
    }
    if (!r.more) {
      // published: an empty one-chunk sync of the commit recorded only confirms it (observed again), its gen kept; the
      // observation a plain max (a confirmation, or a reload of the same commit, from an older fetch never moves it back)
      const same = confirm && !r.added.length && !r.removed.length;
      stmts.push(this.db.prepare(
        `UPDATE main_sync SET ${observe}, commit_sha = ?1, synced_at = ?2, gen = gen + ?4, pending = NULL, pending_at = NULL WHERE k = 1`,
      ).bind(r.commit, at, observed, same ? 0 : 1));
    }
    try {
      await this.db.batch(stmts);
      return "ok";
    } catch (e) {
      // it did not apply (nothing was written): a retry of a chunk already applied, or another sync's record; any other
      // failure is the database's, and thrown
      const x = await this.db.prepare(`SELECT (SELECT CASE WHEN ${applied} AND ${all} THEN 1 ELSE 0 END) AS dup, (SELECT CASE WHEN ${applies} THEN 1 ELSE 0 END) AS ok`)
        .bind(...P).first<{ dup: number; ok: number }>();
      if (Number(x?.dup ?? 0) > 0) return "ok";
      if (Number(x?.ok ?? 0) > 0) throw e;
      return "base_mismatch";
    }
  }
  /**
   * The index invalidated (lib/mainindex.ts MainIndexStore.mainInvalidate): one conditional UPDATE, so one transaction.
   * Only the generation the job read (commit, gen, no sync in progress), and only from an observation of main (r.main)
   * strictly newer than the record's (mainFresh): commit_sha '' (no index: nothing reads or decides on it), gen + 1, the
   * observation recorded. "ok" also when it is already done by this very observation (a retry).
   */
  async mainInvalidate(r: MainInvalidateRequest, now: Date): Promise<MainSyncResult> {
    await this.init();
    const observed = observedSecond(r.observedAt, now);
    // (?1 the commit observed, ?2 when; ?3 ?4 the generation read)
    const n = changes(await this.db.prepare(
      `UPDATE main_sync SET commit_sha = '', synced_at = '', gen = gen + 1, observed_at = ?2, obs_commit = ?1
         WHERE k = 1 AND pending IS NULL AND commit_sha = ?3 AND gen = ?4 AND ?3 <> ?1 AND ${mainFresh("?1", "?2")}`,
    ).bind(r.main, observed, r.commit, r.gen).run());
    if (n > 0) return "ok";
    const dup = await this.db.prepare("SELECT 1 AS d FROM main_sync WHERE k = 1 AND commit_sha = '' AND pending IS NULL AND obs_commit = ?1 AND observed_at = ?2")
      .bind(r.main, observed).first<{ d: number }>();
    return dup ? "ok" : "base_mismatch";
  }
  /** How many receipts stand where: a scan of the queue, so computed at most once every 30 seconds per isolate (the public,
   * unauthenticated GET /api/queue serves it). One scan at a time: requests that find the counts missing or stale while
   * a scan runs wait for that scan instead of starting their own (a burst on a cold isolate costs one scan, not one
   * each); a failed scan is shared by its waiters and the next request starts a new one. */
  async counts(now = Date.now()) {
    if (this.countsMem && now - this.countsMem.at < COUNTS_TTL_MS) return { ...this.countsMem.counts };
    this.countsLoading ??= this.scanCounts(now).finally(() => { this.countsLoading = null; });
    return { ...(await this.countsLoading) };
  }
  private async scanCounts(now: number) {
    await this.init();
    const r = await this.db.prepare("SELECT state, COALESCE(credit, '') AS credit, COUNT(*) AS n FROM sub_queue GROUP BY state, credit")
      .all<{ state: string; credit: string; n: number }>();
    const out: Record<string, number> = {};
    for (const x of r.results) {
      const st = x.state === "claimed" ? "queued" : x.state;
      out[st] = (out[st] ?? 0) + Number(x.n);
      if (x.credit) out[`credit_${x.credit}`] = (out[`credit_${x.credit}`] ?? 0) + Number(x.n);
    }
    this.countsMem = { at: now, counts: out };
    return out;
  }
}
