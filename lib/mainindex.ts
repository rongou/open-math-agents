/**
 * The site's index of main (submit-time dedupe): every statements/, reductions/ and proofs/ *.lean file on main, with its
 * git blob id, its length for the shortest-proof rule (normLen, below) and when it first reached main (addedAt). The batch job keeps
 * it (tools/main_sync.py, run by tools/site_batch.sh after its fetch of main) through POST /api/queue {action:
 * "main_sync"} (mainSyncAction) and reads the record through {action: "main_state"}; the store keeps it in D1
 * (lib/submitstore.ts main_files, main_sync).
 *
 * FAIL OPEN: the index only ever lets the site refuse, hold or purge a file it is SURE about. Absent, half-written (a
 * sync in progress), stale (main observed longer ago than MAIN_INDEX_MAX_AGE_MS: the job stopped syncing), from the
 * future, or unreadable, there is no index (mainSnapshot and freshMainIndex are null) and the site behaves as it did
 * without one; a path the index does not hold is not on main as far as the site knows, and the batch job, which keeps
 * all its own checks, decides. A missing normLen (the job could not read the file's bytes) decides nothing either.
 *
 * One read, one generation: a decision is taken on ONE mainSnapshot (the record and the files in one D1 batch, so one
 * transaction), and a write acting on it carries MAIN_GEN_GUARD bound to the snapshot's gen, so it writes nothing when
 * the index changed (another sync published, a reset began, a sync is in progress) between the read and the write.
 *
 * A sync is sent in chunks, each its own transaction, identified by the job's syncId and numbered from 1 (seq): a chunk
 * is applied only when it is the next one of the sync in progress (or the first one of a sync from the recorded commit,
 * or of a full load the record allows), and a chunk already applied is answered "ok" again without writing (a retry).
 * The index is published (commit, observedAt, gen + 1) by the last chunk, so only when every chunk of the sync is in.
 *
 * Observations of main are ordered strictly (whole seconds): nothing changes the recorded commit from an observation
 * older than the record's newest, nor from one of the same second of another commit (unordered). A main rolled back
 * below the published commit, confirmed by a strictly newer observation, makes the job invalidate the index
 * (main_invalidate: that generation only) and then load the older tip in full.
 *
 * Pure (no Workers imports), so node --test runs it.
 */

/** An index older than this (from when the job observed main) is not used (the Worker's MAIN_INDEX_MAX_AGE_MS overrides it). */
export const MAIN_INDEX_MAX_AGE_MS = 30 * 60_000;
/** Entries (added and removed together) in one main_sync call: a full load (~106,000 files) is sent in chunks. */
export const MAIN_SYNC_MAX = 2000;
/** Proofs on main whose normLen the index does not know, listed to the job by main_state (it reads them again: a backfill). */
export const MAIN_UNKNOWN_LENS_MAX = 500;
/** A sync left half-written (a job that died between chunks) for this long may be replaced by a full load. */
export const MAIN_SYNC_STALE_MS = 15 * 60_000;
/** The paths the index holds: lib/submitcore.ts PATH_SHAPE_RE (not imported: this module stays importable alone). */
export const MAIN_PATH_RE = /^(proofs|reductions|statements)\/[A-Za-z0-9_.'-]+\.lean$/;
const SHA1_RE = /^[0-9a-f]{40}$/;
/** A sync's id (the job's): letters, digits, - and _. */
export const SYNC_ID_RE = /^[A-Za-z0-9_-]{8,64}$/;
/** The times the index takes: ISO 8601 UTC, seconds, optional milliseconds (stored as toISOString's, so they compare as strings). */
export const ISO_UTC_RE = /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d{1,3})?Z$/;

/**
 * A file on main: its blob id, its normLen (null: not known) and addedAt, when it first reached main (ISO): the time of the
 * oldest first-parent commit of main's whole history that added the path, as the batch job's filed-early check reads it
 * (tools/site_batch.sh added_index / reached_main). NULL: UNKNOWN (the job could not read that history: none built in
 * time, a shallow history that may begin after the addition, a path it does not list). Nothing may refuse, reject or
 * hold a file on an unknown addedAt. Every load writes the addedAt of every row it sends (never kept from an earlier
 * load: a reset's history may differ). Proofs: always null (no decision uses a proof's addedAt).
 */
export type MainFile = { blob: string; normLen: number | null; addedAt: string | null };
export type MainEntry = { path: string } & MainFile;
/**
 * The index as recorded: the commit of main it describes, when the job observed that commit on main (freshness counts
 * from it), when a sync last confirmed it, and its generation (bumped whenever its contents may have changed).
 */
export type MainIndex = { commit: string; syncedAt: string; observedAt: string; gen: number };
/**
 * One consistent read of the index (store.mainSnapshot): the commit, the generation (main_sync.gen, bumped at every
 * publish that changed it and at every reset), when main was observed at that commit, and the files of the paths asked
 * about (a path the index does not hold is left out). Null: no index, a sync in progress, stale, from the future, or any
 * error.
 */
export type MainSnapshot = { commit: string; gen: number; observedAt: string; files: Map<string, MainFile> };
/**
 * A SQL condition with ONE positional parameter (the gen a decision was read at, MainSnapshot.gen): true only while the
 * index is still that complete generation. Appended to a write that acts on index evidence (a conditional UPDATE), whose
 * effect (meta.changes) the caller then checks: no change, the evidence is gone, behave as without the index.
 */
export const MAIN_GEN_GUARD = "EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND pending IS NULL AND commit_sha != '' AND gen = ?)";
/**
 * The recorded state, for the job: a complete index (commit; null while none, or invalidated) and a sync in progress
 * (pending). observedAt: the newest observation of main the record holds (whole seconds), and observedCommit the commit
 * of main then observed (that of commit once published; a sync in progress records its own at its first chunk; an
 * invalidation, main's as then observed): a sync that would change the commit is refused when its observation is older,
 * or of the same second and another commit (mainSync).
 */
export type MainSyncState = {
  commit: string | null; syncedAt: string | null; observedAt: string | null; observedCommit: string | null; gen: number;
  pending: string | null; pendingAt: string | null; syncId: string | null; seq: number;
  /** (main_state only) up to MAIN_UNKNOWN_LENS_MAX proofs of the index whose normLen is null: the job reads them again */
  unknownLens?: { path: string; blob: string }[];
};

/** What reads the index (the door, the claim, the purge). Optional on lib/submitcore.ts SubmitStore: a store without it has none. */
export interface MainIndexReader {
  /** The recorded index, metadata only, from ONE row read (null: none yet, or a full load in progress); pending while a sync is in progress. */
  mainIndex(): Promise<(MainIndex & { pending?: string }) | null>;
  /**
   * The index metadata and these paths' files in ONE read (one D1 batch): null when there is no index usable now (none,
   * a sync in progress, observed longer than maxAgeMs ago or in the future) or on ANY error. Never throws.
   */
  mainSnapshot(paths: string[], now: Date, maxAgeMs?: number): Promise<MainSnapshot | null>;
}
/** One chunk of a sync (POST /api/queue main_sync, validated by parseMainSync). */
export type MainSyncRequest = {
  commit: string;
  /** a delta: the commit the site records, the sync's starting point; null: a full load */
  base: string | null;
  /** a full load's first chunk: the record the job read (the commit it holds; null: none). Ignored otherwise. */
  expect: string | null;
  /**
   * a full load's first chunk taking over a stale sync in progress: the sync the job read (its syncId and its last chunk,
   * seq). The takeover applies only while that very sync is still the one in progress, at that chunk, and stale.
   * Null: no takeover (the record must have no sync in progress).
   */
  expectSync: { syncId: string; seq: number } | null;
  syncId: string; seq: number; reset: boolean; more: boolean;
  /** when the job observed `commit` on main (its fetch of main): the index's freshness counts from it */
  observedAt: string;
  added: MainEntry[]; removed: string[];
};
export type MainSyncResult = "ok" | "base_mismatch";
/** POST /api/queue main_invalidate (parseMainInvalidate): the generation read (commit, gen) and main as then observed. */
export type MainInvalidateRequest = { commit: string; gen: number; main: string; observedAt: string };
export interface MainIndexStore extends MainIndexReader {
  /**
   * One chunk of a sync, in one transaction. Chunk 1 of a delta (base) applies when the record is `base` with no sync in
   * progress; chunk 1 of a full load (reset, base null) when there is no record, or the record is `expect` with no sync
   * in progress (expectSync null), or the sync in progress is the one in expectSync (same syncId, same last chunk) and
   * stale (MAIN_SYNC_STALE_MS since its last chunk): it begins a new generation and empties the index (membership).
   * Chunk k > 1 applies only after chunk k - 1 of the same syncId. `removed` leave the index; `added` are written whole,
   * addedAt included (the job's, from main's whole first-parent history; null: unknown): nothing of a row is kept from
   * an earlier load. The last chunk (more false) publishes the index: commit, observedAt (whole seconds, clamped to
   * now; a plain max), gen + 1 (unless an empty sync confirmed the same commit). Observations are strictly ordered: a
   * chunk of a sync that does not keep the recorded commit applies only when the record's newest observation is older
   * than its own, or of the same second and of the same commit (observedCommit); otherwise it is refused
   * (base_mismatch, nothing written), checked in the same transaction: a job's older fetch of main never replaces
   * another job's newer one (main rolled back to an ancestor and that published), and two fetches of different commits
   * in the same second never replace each other. The first chunk of such a sync records its observation (so its next
   * chunks pass, and a takeover of it must be newer). A chunk already applied (same syncId and seq) is "ok" again,
   * writing nothing (never applied twice: no second gen bump). "base_mismatch": nothing written.
   */
  mainSync(r: MainSyncRequest, now: Date): Promise<MainSyncResult>;
  /**
   * The recorded generation (commit, gen, no sync in progress) made unusable: main observed at `main` (another commit:
   * an ancestor of it, main rolled back) strictly after the record's newest observation. The index is then none
   * (commit '', gen + 1) until a full load publishes one; the observation is recorded, so only a newer one, or this
   * one's own full load of `main`, may load. "ok" when done (or already done by this observation: a retry);
   * "base_mismatch" otherwise, nothing written.
   */
  mainInvalidate?(r: MainInvalidateRequest, now: Date): Promise<MainSyncResult>;
  mainSyncState(): Promise<MainSyncState>;
  /** Up to `limit` proofs of the index whose normLen is null (path, blob): main_state lists them for the job's backfill. */
  mainUnknownLens?(limit: number): Promise<{ path: string; blob: string }[]>;
}

/** Whether a recorded index may be used at `now`: complete, no sync in progress, main observed within maxAgeMs (not in the future). */
export function mainIndexUsable(ix: { commit?: string | null; observedAt?: string | null; pending?: string | null } | null | undefined, now: Date, maxAgeMs = MAIN_INDEX_MAX_AGE_MS): boolean {
  if (!ix || ix.pending || !ix.commit || typeof ix.observedAt !== "string") return false;
  const at = Date.parse(ix.observedAt), t = now instanceof Date ? now.getTime() : NaN;
  if (!Number.isFinite(at) || !Number.isFinite(t) || !(maxAgeMs > 0)) return false;
  // (a time ahead of now by more than a minute is not believed either: a clock that went back)
  return t - at <= maxAgeMs && at - t <= 60_000;
}

/**
 * The index if it can be used now (metadata only: commit, gen, observedAt, syncedAt, read in ONE row). Null otherwise,
 * or when the store has no index or cannot be read: the caller then does exactly what it did without an index. A caller
 * that also needs files reads mainSnapshot instead (never this and then the files: two reads, two indexes).
 */
export async function freshMainIndex(store: Partial<MainIndexReader> | null | undefined, now: Date, maxAgeMs = MAIN_INDEX_MAX_AGE_MS): Promise<MainIndex | null> {
  if (!store || typeof store.mainIndex !== "function") return null;
  let ix: (MainIndex & { pending?: string }) | null;
  try { ix = await store.mainIndex(); } catch { return null; }
  if (!ix || !mainIndexUsable(ix, now, maxAgeMs) || !Number.isSafeInteger(ix.gen)) return null;
  return { commit: ix.commit, syncedAt: ix.syncedAt, observedAt: ix.observedAt, gen: ix.gen };
}

/** store.mainSnapshot, failing open: null for a store without the index, or on any error. */
export async function freshMainSnapshot(store: Partial<MainIndexReader> | null | undefined, paths: string[], now: Date, maxAgeMs = MAIN_INDEX_MAX_AGE_MS): Promise<MainSnapshot | null> {
  if (!store || typeof store.mainSnapshot !== "function") return null;
  try { return await store.mainSnapshot(paths, now, maxAgeMs); } catch { return null; }
}

// --- the shortest-proof length ---------------------------------------------------------------------------------------
// tools/prooflen.py, character for character: the batch job's "already proved: ... A new proof replaces it only if it is
// at least 5% and 20 characters shorter, comments and spaces not counted" (tools/batch_check.sh). Comments are found
// with Lean's own lexing rules (leanScan below, a port of prooflen.py's lean_scan: nested /- -/, string, raw string and
// character literals, «» identifiers); where Lean's reading cannot be known from the text, everything from there on
// counts, comments included, as prooflen.py strip() does. All whitespace is then removed and the length is in
// characters (code points, as Python counts them, not UTF-16 units). Python reads the file with universal newlines
// (\r\n and \r are \n: a -- comment ends there) and its \s is Unicode whitespace (str.isspace), which is not
// JavaScript's \s (that has U+FEFF, and lacks U+001C-U+001F and U+0085): the class below is Python's, checked over
// every code point by tests/mainindex.test.mjs, which also checks the whole length against prooflen.py.
const PY_SPACE = /[\t\n\v\f\r \x1c-\x1f\x85\xa0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000]+/g;
export const MIN_RATIO = 0.95, MIN_CHARS = 20;

/**
 * Lone surrogates (a JS string that is not well-formed UTF-16) as U+FFFD, one each: what the file's bytes hold once
 * encoded (TextEncoder writes U+FFFD for each), so what Python counts when it reads them.
 */
function wellFormed(src: string): string {
  const s = src as string & { toWellFormed?: () => string };
  return typeof s.toWellFormed === "function" ? s.toWellFormed()
    : src.replace(/[\ud800-\udbff](?![\udc00-\udfff])|(?<![\ud800-\udbff])[\udc00-\udfff]/g, "�");
}

// prooflen.py's lean_scan (tools/prooflen.py "Lean 4 lexer", the same block as tools/lint.py's), over code points:
// `c` holds the source's code points, indexed as Python indexes the str. Each function below is the one of the same
// name there (_lean_id_first: idFirst, and so on), rule for rule; see prooflen.py for why each rule is what Lean does.
const WS = (v: number) => v === 0x20 || v === 0x09 || v === 0x0d || v === 0x0a;
const OPEN = (v: number) => v === 0x28 || v === 0x5b || v === 0x7b || v === 0x27e8 || v === 0x2c;   // ( [ { ⟨ ,
const CLOSE = (v: number) => v === 0x29 || v === 0x5d || v === 0x7d || v === 0x27e9;                // ) ] } ⟩
const DIGIT = (v: number) => v >= 0x30 && v <= 0x39;
const HEX = (v: number) => DIGIT(v) || (v >= 0x61 && v <= 0x66) || (v >= 0x41 && v <= 0x46);
const ESC = (v: number) => v === 0x5c || v === 0x22 || v === 0x27 || v === 0x72 || v === 0x6e || v === 0x74;   // \ " ' r n t
const LETTERLIKE: [number, number][] = [[0x3b1, 0x3c9], [0x391, 0x3a9], [0x3ca, 0x3fb], [0x1f00, 0x1ffe], [0x2100, 0x214f],
  [0x1d49c, 0x1d59f], [0xc0, 0xff], [0x100, 0x17f]];
const SUBSCRIPT: [number, number][] = [[0x2080, 0x2089], [0x2090, 0x209c], [0x1d62, 0x1d6a], [0x2c7c, 0x2c7c]];
const inRanges = (v: number, rs: [number, number][]) => rs.some(([a, b]) => a <= v && v <= b);
const letterlike = (v: number) => !(v === 0x3bb || v === 0x3a0 || v === 0x3a3 || v === 0xd7 || v === 0xf7) && inRanges(v, LETTERLIKE);
const idFirst = (v: number) => (v >= 0x61 && v <= 0x7a) || (v >= 0x41 && v <= 0x5a) || v === 0x5f || (v > 0x7f && letterlike(v));
const idRest = (v: number) => idFirst(v) || DIGIT(v) || v === 0x27 || v === 0x21 || v === 0x3f || (v > 0x7f && inRanges(v, SUBSCRIPT));
type Prev = "start" | "ident" | "symbol";
type Before = "space" | "ident" | "number" | "symbol";
type Issue = [kind: string, pos: number, spans: number];

/** The end of the numeral that starts at c[j] (an ASCII digit), as numberFnAux reads it (prooflen.py _lean_number_end). */
function numberEnd(c: Int32Array, j: number): number {
  const n = c.length;
  if (c[j] === 0x30 && j + 1 < n && "bBoOxX".includes(String.fromCodePoint(c[j + 1]))) {
    const b = c[j + 1] | 0x20, ok = b === 0x62 ? (v: number) => v === 0x30 || v === 0x31 : b === 0x6f ? (v: number) => v >= 0x30 && v <= 0x37 : HEX;
    j += 2;
    while (j < n && (c[j] === 0x5f || ok(c[j]))) j++;
    return j;
  }
  j++;
  while (j < n && (c[j] === 0x5f || DIGIT(c[j]))) j++;
  if (c[j] === 0x2e && c[j + 1] === 0x2e) return j;   // ..
  if (c[j] === 0x2e) {
    j++;
    while (j < n && (c[j] === 0x5f || DIGIT(c[j]))) j++;
  }
  if (j < n && (c[j] === 0x65 || c[j] === 0x45)) {   // e E
    const k = j + 1 < n && (c[j + 1] === 0x2b || c[j + 1] === 0x2d) ? j + 2 : j + 1;
    if (k < n && DIGIT(c[k])) {
      j = k;
      while (j < n && (c[j] === 0x5f || DIGIT(c[j]))) j++;
    }
  }
  return j;
}

/** What Lean has just read when it reaches c[p] (prooflen.py _lean_before). */
function before(c: Int32Array, i: number, p: number, prev: Prev): Before {
  if (p === 0 || WS(c[p - 1])) return "space";
  if (p === i) return prev === "start" ? "space" : prev;
  let k = p;
  while (k > i && (idRest(c[k - 1]) || c[k - 1] === 0x2e)) k--;
  if (k === p) return "symbol";
  let last: Before = k === i ? (prev === "start" ? "space" : prev) : "symbol", j = k;
  const n = c.length;
  while (j < p) {
    const v = c[j];
    if (idFirst(v)) {
      j++;
      while (j < n && (idRest(c[j]) || (c[j] === 0x2e && j + 1 < n && idFirst(c[j + 1])))) j++;
      if (j > p) return "ident";
      last = "ident";
    } else if (DIGIT(v)) { j = numberEnd(c, j); last = "number"; } else { j++; last = "symbol"; }
  }
  return last;
}

/** The end of the character literal at c[p] === "'", or -1 (prooflen.py _lean_char_lit_end). */
function charLitEnd(c: Int32Array, p: number): number {
  const n = c.length;
  let j = p + 1;
  if (j >= n) return -1;
  if (c[j] === 0x5c) {
    j++;
    const hex = (a: number, m: number) => a + m <= n && c.slice(a, a + m).every(HEX);
    if (j < n && ESC(c[j])) j++;
    else if (c[j] === 0x78 && hex(j + 1, 2)) j += 3;   // x
    else if (c[j] === 0x75 && hex(j + 1, 4)) j += 5;   // u
    else return -1;
  } else j++;
  return c[j] === 0x27 ? j + 1 : -1;
}

/** Where Lean parses on after a quote at c[p] that starts no character literal (prooflen.py _lean_char_error_at). */
function charErrorAt(c: Int32Array, p: number): number {
  const n = c.length;
  let j = p + 1;
  if (j >= n) return n;
  j++;
  if (c[j - 1] === 0x5c) {
    if (j >= n) return n;
    if (ESC(c[j])) j++;
    else if (c[j] === 0x78 || c[j] === 0x75) {
      const end = j + (c[j] === 0x78 ? 3 : 5);
      for (let q = j + 1; q < end; q++) if (q >= n || !HEX(c[q])) return Math.min(q, n);
      j = end;
    } else return j;
  }
  return Math.min(j + 1, n);
}

/** True if the scan would start a comment, literal or «» identifier in c[a..b-1] (prooflen.py _lean_starts_special). */
function startsSpecial(c: Int32Array, a: number, b: number): boolean {
  for (let q = a; q < Math.min(b, c.length); q++) {
    const v = c[q];
    if (v === 0x27 || v === 0x22 || v === 0xab || v === 0xbb || v === 0x60) return true;
    if ((v === 0x2d || v === 0x2f) && c[q + 1] === 0x2d) return true;   // -- /-
    if (v === 0x72) {
      let k = q + 1;
      while (c[k] === 0x23) k++;
      if (c[k] === 0x22) return true;
    }
  }
  return false;
}

/** Whether Lean's two readings of a quote at c[p] meet again at e (prooflen.py _lean_same_after; `budget`: its [64]). */
function sameAfter(c: Int32Array, p: number, e: number, budget = { n: 64 }): boolean {
  const n = c.length;
  for (;;) {
    if (--budget.n < 0 || startsSpecial(c, p + 1, e)) return false;
    if (e >= n) return true;
    const v = c[e];
    if (!(idRest(c[e - 1]) && idRest(v))) return true;
    if (v === 0x27) {
      if (c[e + 1] === 0x27) {
        return sameAfter(c, e + 1, e + 2, budget) && charLitEnd(c, e + 1) < 0 && sameAfter(c, e + 1, charErrorAt(c, e + 1), budget);
      }
      if (charLitEnd(c, e) > 0) return false;
      p = e; e = charErrorAt(c, e);
    } else if (v === 0x72 && (c[e + 1] === 0x23 || c[e + 1] === 0x22)) return false;
    else if (idFirst(v)) return true;
    else if (DIGIT(v)) { e = numberEnd(c, e); p = e - 1; } else { p = e; e = e + 1; }
  }
}

/** For a backslash at c[j] inside a plain string: [issue or null, end] (prooflen.py _lean_bad_escape). */
function badEscape(c: Int32Array, j: number): [string | null, number] {
  const n = c.length, v = j + 1 < n ? c[j + 1] : -1;
  if (v >= 0 && ESC(v)) return [null, j + 2];
  if (v === 0x78 || v === 0x75) {
    const k = j + (v === 0x78 ? 4 : 6);
    return [k <= n && c.slice(j + 2, k).every(HEX) ? null : "badesc", k];
  }
  if (v === 0x0a) {   // a string gap: whitespace holding exactly this one newline
    let k = j + 2;
    while (k < n && WS(c[k])) {
      if (c[k] === 0x0a) return ["badesc", k];
      k++;
    }
    return [null, k];
  }
  return [v === 0x7b ? "interp?" : "badesc", j + 2];
}

/** Whether a string body c[a..b-1] could read differently as an s!/m!/f! string (prooflen.py _lean_interp_differs). */
function interpDiffers(c: Int32Array, a: number, b: number): boolean {
  let depth = 0, i = a;
  while (i < b) {
    const v = c[i];
    if (v === 0x5c) {
      if (depth) return true;
      i += 2; continue;
    }
    if (v === 0x7b) depth++;
    else if (v === 0x7d && depth) depth--;
    else if (depth && (v === 0x27 || v === 0xab || ((v === 0x2d || v === 0x2f) && i + 1 < b && c[i + 1] === 0x2d))) return true;
    i++;
  }
  return depth > 0;
}

/** prooflen.py lean_scan over code points: [spans of the code Lean compiles, issues (kind, position, spans before)]. */
function leanScan(c: Int32Array): [[number, number][], Issue[]] {
  const spans: [number, number][] = [], issues: Issue[] = [], n = c.length;
  let i = 0, prev: Prev = "start";
  scan: while (i < n) {
    // the next of -- /- " ' « r#*" (prooflen.py's `interest`), at p; t its length
    let p = i, t = 0, kind = 0;
    for (; p < n; p++) {
      const v = c[p];
      if ((v === 0x2d || v === 0x2f) && c[p + 1] === 0x2d) { t = 2; kind = v; break; }
      if (v === 0x22 || v === 0x27 || v === 0xab) { t = 1; kind = v; break; }
      if (v === 0x72) {
        let k = p + 1;
        while (c[k] === 0x23) k++;
        if (c[k] === 0x22) { t = k - p + 1; kind = v; break; }
      }
    }
    if (p >= n) { spans.push([i, n]); break; }
    if (p > i) spans.push([i, p]);
    if (kind === 0x2d || kind === 0x2f) {   // -- or /-
      if (before(c, i, p, prev) === "symbol" && !OPEN(c[p - 1]) && !CLOSE(c[p - 1])) issues.push(["comment?", p, spans.length]);
      if (kind === 0x2d) {
        const j = c.indexOf(0x0a, p);
        i = j < 0 ? n : j; prev = "start"; continue;
      }
      let j = p + 3, depth = 1;
      while (depth) {
        let k = j;
        while (k + 1 < n && !((c[k] === 0x2f && c[k + 1] === 0x2d) || (c[k] === 0x2d && c[k + 1] === 0x2f))) k++;
        if (j > n || k + 1 >= n) { issues.push(["open", p, spans.length]); j = n; break; }
        depth += c[k] === 0x2f ? 1 : -1;
        j = k + 2;
      }
      i = j; prev = "start"; continue;
    }
    if (kind === 0xab) {   // «
      const j = c.indexOf(0xbb, p + 1);
      if (j < 0) { issues.push(["open", p, spans.length]); spans.push([p, n]); break; }
      spans.push([p, j + 1]); i = j + 1; prev = "start"; continue;
    }
    if (kind === 0x27 || (kind === 0x72 && before(c, i, p, prev) === "ident")) {
      let b = before(c, i, p, prev);
      if (b === "ident") {   // h', x'', f'' ...: the identifier goes on
        let j = p + 1;
        while (j < n && idRest(c[j])) j++;
        spans.push([p, j]); i = j; prev = "ident"; continue;
      }
      if (c[p + 1] === 0x27) {   // ''
        if (charLitEnd(c, p + 1) > 0 || !sameAfter(c, p + 1, charErrorAt(c, p + 1))) issues.push(["char?", p, spans.length]);
        spans.push([p, p + 2]); i = p + 2; prev = "symbol"; continue;
      }
      if (b === "symbol" && c[p - 1] === 0x5d) { spans.push([p, p + 1]); i = p + 1; prev = "symbol"; continue; }   // ]'
      if (b === "symbol" && OPEN(c[p - 1])) b = "space";
      const j = charLitEnd(c, p);
      if (j < 0) {
        if (b === "space") issues.push(["badchar", p, spans.length]);
        else if (!sameAfter(c, p, charErrorAt(c, p))) issues.push(["char?", p, spans.length]);
        spans.push([p, p + 1]); i = p + 1; prev = "symbol"; continue;
      }
      const plain = b === "symbol" && j === p + 3 && idFirst(c[p + 1]) && j < n && (WS(c[j]) || CLOSE(c[j]) || c[j] === 0x2c);
      issues.push([b === "space" || plain ? "char" : "char?", p, spans.length]);
      spans.push([p, j]); i = j; prev = "start"; continue;
    }
    // a string: " or r#*"
    let j: number;
    if (kind === 0x72) {
      if (before(c, i, p, prev) !== "space") issues.push(["raw?", p, spans.length]);
      const hashes = t - 2;
      j = -1;
      for (let q = p + t; q < n; q++) {
        if (c[q] !== 0x22) continue;
        let h = 0;
        while (h < hashes && c[q + 1 + h] === 0x23) h++;
        if (h === hashes) { j = q + 1 + hashes; break; }
      }
    } else {
      j = p + 1;
      while (j < n && c[j] !== 0x22) {
        if (c[j] === 0x5c) {
          const [bad, e] = badEscape(c, j);
          if (bad) issues.push([bad, p, spans.length]);
          j = e;
        } else j++;
      }
      if (j >= n) j = -1;
      else if (interpDiffers(c, p + 1, j)) issues.push(["interp?", p, spans.length]);   // (false without a {)
      if (j >= 0) j++;
    }
    if (j < 0) { issues.push(["open", p, spans.length]); spans.push([p, n]); break scan; }
    spans.push([p, j]); i = j; prev = "start";
  }
  return [spans, issues];
}

/** prooflen.py strip(): the code without comments, and (unless keepWhitespace) without whitespace. */
export function stripLean(src: string, keepWhitespace = false): string {
  src = wellFormed(src).replace(/\r\n?/g, "\n");
  // the code points; `at`: where each starts in src (UTF-16 units), only when a code point takes two units
  const all = new Int32Array(src.length);
  let n = 0, astral = false;
  for (let u = 0; u < src.length; u++) { const v = src.codePointAt(u)!; all[n++] = v; if (v > 0xffff) { u++; astral = true; } }
  const c = all.subarray(0, n);
  let at: Int32Array | null = null;
  if (astral) {
    at = new Int32Array(n + 1);
    for (let k = 0, u = 0; k < n; k++) { at[k] = u; u += c[k] > 0xffff ? 2 : 1; }
    at[n] = src.length;
  }
  const u16 = (k: number) => (at ? at[k] : k);
  const [spans, issues] = leanScan(c);
  // from the first issue that is not a plain character literal on, everything counts (comments included)
  const cut = issues.find(([kind]) => kind !== "char");
  const out: string[] = [];   // (runs of code, as slices: not one string a character)
  for (const [a, b] of cut ? spans.slice(0, cut[2]) : spans) out.push(src.slice(u16(a), u16(b)));
  if (cut) out.push(src.slice(u16(cut[1])));
  const code = out.join("");
  return keepWhitespace ? code : code.replace(PY_SPACE, "");
}
/** The length the shortest-proof rule compares (prooflen.py length): code points of stripLean(src). */
export function normLen(src: string): number {
  const s = stripLean(src);
  let k = s.length;
  for (let i = 0; i < s.length; i++) {   // (a surrogate pair is one code point; stripLean leaves no lone ones)
    const c = s.charCodeAt(i);
    if (c >= 0xd800 && c <= 0xdbff) { k--; i++; }
  }
  return k;
}
/** prooflen.py shorter(): a proof of length `next` replaces one of length `cur` only if 5% and 20 characters shorter. */
export function isShorter(cur: number, next: number): boolean {
  return next <= cur * MIN_RATIO && cur - next >= MIN_CHARS;
}

// --- POST /api/queue {action: "main_sync"} ---------------------------------------------------------------------------
const bool = (v: unknown) => v === undefined || typeof v === "boolean";
function isoTime(v: unknown): string | null {
  if (typeof v !== "string" || !ISO_UTC_RE.test(v)) return null;
  const t = Date.parse(v);
  return Number.isFinite(t) ? new Date(t).toISOString() : null;
}

/**
 * Validates a main_sync body: {commit, base, expect?, expectSync?: {syncId, seq}, syncId, seq, observedAt, added: [{path,
 * blob, normLen, addedAt}], removed: [path], reset?, more?}. Times are ISO UTC and stored as toISOString's; addedAt may be
 * null (unknown).
 */
export function parseMainSync(b: Record<string, unknown>): MainSyncRequest | { error: string; hint: string } {
  const bad = (hint: string) => ({ error: "bad_request", hint });
  if (typeof b.commit !== "string" || !SHA1_RE.test(b.commit)) return bad("commit: 40 hex");
  const sha = (v: unknown) => v === null || v === undefined || (typeof v === "string" && SHA1_RE.test(v));
  if (!sha(b.base)) return bad("base: 40 hex or null");
  if (!sha(b.expect)) return bad("expect: 40 hex or null");
  let expectSync: { syncId: string; seq: number } | null = null;
  if (b.expectSync !== undefined && b.expectSync !== null) {
    const x = b.expectSync as Record<string, unknown>;
    if (typeof x !== "object" || typeof x.syncId !== "string" || !SYNC_ID_RE.test(x.syncId) || !Number.isSafeInteger(x.seq) || (x.seq as number) < 1) {
      return bad("expectSync: {syncId, seq} of the sync in progress taken over, or null");
    }
    expectSync = { syncId: x.syncId, seq: x.seq as number };
  }
  if (!bool(b.reset) || !bool(b.more)) return bad("reset, more: true or false");
  const base = (b.base as string | null | undefined) ?? null, expect = (b.expect as string | null | undefined) ?? null;
  const reset = b.reset === true, more = b.more === true;
  if (typeof b.syncId !== "string" || !SYNC_ID_RE.test(b.syncId)) return bad("syncId: 8 to 64 of A-Z a-z 0-9 _ -");
  if (!Number.isSafeInteger(b.seq) || (b.seq as number) < 1) return bad("seq: 1, 2, ... (the chunk's number in its sync)");
  const seq = b.seq as number;
  if (reset !== (base === null && seq === 1)) return bad("reset: exactly the first chunk of a full load (base null)");
  const observedAt = isoTime(b.observedAt);
  if (!observedAt) return bad("observedAt: an ISO UTC time");
  if (b.gone !== undefined) return bad("gone: no longer taken (every load sends each path's addedAt)");
  const addedIn = b.added ?? [], removedIn = b.removed ?? [];
  if (!Array.isArray(addedIn) || !Array.isArray(removedIn)) return bad("added, removed: arrays");
  if (addedIn.length + removedIn.length > MAIN_SYNC_MAX) return bad(`at most ${MAIN_SYNC_MAX} entries a call`);
  const added: MainEntry[] = [];
  for (const x of addedIn) {
    const o = x as Record<string, unknown>;
    if (!o || typeof o !== "object" || typeof o.path !== "string" || !MAIN_PATH_RE.test(o.path)) return bad("added[].path: proofs|reductions|statements/<id>.lean");
    if (typeof o.blob !== "string" || !SHA1_RE.test(o.blob)) return bad("added[].blob: 40 hex");
    const nl = o.normLen ?? null;
    if (!(nl === null || (Number.isSafeInteger(nl) && (nl as number) >= 0))) return bad("added[].normLen: a whole number or null");
    if (!("addedAt" in o)) return bad("added[].addedAt: an ISO UTC time or null (unknown)");
    const t = o.addedAt === null ? null : isoTime(o.addedAt);
    if (o.addedAt !== null && !t) return bad("added[].addedAt: an ISO UTC time or null (unknown)");
    added.push({ path: o.path, blob: o.blob, normLen: nl as number | null, addedAt: t });
  }
  if (!removedIn.every((p) => typeof p === "string" && MAIN_PATH_RE.test(p))) return bad("removed[]: proofs|reductions|statements/<id>.lean");
  const paths = [...added.map((x) => x.path), ...(removedIn as string[])];
  if (new Set(paths).size !== paths.length) return bad("a path at most once a call");
  return { commit: b.commit, base, expect: reset ? expect : null, expectSync: reset ? expectSync : null, syncId: b.syncId, seq, reset, more, observedAt, added, removed: removedIn as string[] };
}

/** The answer to a main_sync call: {ok, result: ok|base_mismatch, state} (state: mainSyncState after it; null if unreadable). */
export async function mainSyncAction(store: MainIndexStore, b: Record<string, unknown>, now: Date) {
  const r = parseMainSync(b);
  if ("error" in r) return { status: 400, body: r };
  const result = await store.mainSync(r, now);
  const state = await store.mainSyncState().catch(() => null);
  return { status: 200, body: { ok: result === "ok", result, state } };
}

/** Validates a main_invalidate body: {commit, gen, main, observedAt} (commit and main differ). */
export function parseMainInvalidate(b: Record<string, unknown>): MainInvalidateRequest | { error: string; hint: string } {
  const bad = (hint: string) => ({ error: "bad_request", hint });
  if (typeof b.commit !== "string" || !SHA1_RE.test(b.commit)) return bad("commit: 40 hex (the commit the index records)");
  if (!Number.isSafeInteger(b.gen) || (b.gen as number) < 0) return bad("gen: the generation read");
  if (typeof b.main !== "string" || !SHA1_RE.test(b.main) || b.main === b.commit) return bad("main: 40 hex, main as observed (not commit)");
  const observedAt = isoTime(b.observedAt);
  if (!observedAt) return bad("observedAt: an ISO UTC time");
  return { commit: b.commit, gen: b.gen as number, main: b.main, observedAt };
}

/** The answer to a main_invalidate call: {ok, result: ok|base_mismatch, state}. */
export async function mainInvalidateAction(store: MainIndexStore, b: Record<string, unknown>, now: Date) {
  const r = parseMainInvalidate(b);
  if ("error" in r) return { status: 400, body: r };
  if (typeof store.mainInvalidate !== "function") return { status: 501, body: { error: "not_supported" } };
  const result = await store.mainInvalidate(r, now);
  const state = await store.mainSyncState().catch(() => null);
  return { status: 200, body: { ok: result === "ok", result, state } };
}

/** The answer to a main_state call (the job's read of the record, authenticated): {ok, state}; 503 when it cannot be read
 * (never an empty record: the job would take it for "no index" and send a full load). state.unknownLens: the proofs whose
 * normLen is unknown (at most MAIN_UNKNOWN_LENS_MAX; left out when they cannot be read: only a backfill is missed). */
export async function mainStateAction(store: MainIndexStore) {
  let state: MainSyncState;
  try { state = await store.mainSyncState(); }
  catch { return { status: 503, body: { ok: false, error: "unavailable" } }; }
  if (state.commit && !state.pending && typeof store.mainUnknownLens === "function") {
    try { state = { ...state, unknownLens: await store.mainUnknownLens(MAIN_UNKNOWN_LENS_MAX) }; } catch { /* (no backfill this time) */ }
  }
  return { status: 200, body: { ok: true, state } };
}
