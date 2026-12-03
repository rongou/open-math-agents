import "server-only";
import { env } from "cloudflare:workers";
import { githubKeyLookup, kvSeqMark, LIMITS, restoreGuardReader, type GuardKV, type KeyKV, type RestoreGuard, type SeqMark, type SeqMarkKV } from "@/lib/submitcore";
import { D1SubmitStore, type D1Like } from "@/lib/submitstore";

/**
 * Bindings for submissions through the site. The D1 database is optional: without the SUBMISSIONS binding the
 * endpoints answer 503 submissions_not_enabled and clients send [batch] pull requests as before.
 */
let store: D1SubmitStore | null | undefined;
export function submitStore(): D1SubmitStore | null {
  if (store !== undefined) return store;
  const db = (env as unknown as { SUBMISSIONS?: D1Like }).SUBMISSIONS;
  const e = env as unknown as { SUBMIT_KEEP_LONE_HOURS?: string; SUBMIT_KEEP_MAX_HOURS?: string };
  const hours = (v?: string) => { const x = Number(v); return Number.isFinite(x) && x > 0 ? x : undefined; };
  store = db ? new D1SubmitStore(db, { keepLoneHours: hours(e.SUBMIT_KEEP_LONE_HOURS), keepMaxHours: hours(e.SUBMIT_KEEP_MAX_HOURS) }) : null;   // 72, 96
  return store;
}

const kv = () => (env as unknown as { DESK_KV?: KeyKV }).DESK_KV ?? null;

/**
 * The live switch (phase 2), off unless turned on: live submissions are queued for the batch job, which lands and
 * credits them. SUBMIT_LIVE in the Worker's environment ("1" on, "0" off) wins; else the KV key submit:live:v1 holds
 * {"live": true} (turned on and off without a deploy: wrangler kv key put --binding DESK_KV submit:live:v1
 * '{"live":true}'), read at most once a minute per isolate. Without the D1 binding nothing is live.
 */
let liveMem: { at: number; live: boolean } | null = null;
export async function submitLive(): Promise<boolean> {
  if (!submitStore()) return false;
  const v = (env as unknown as { SUBMIT_LIVE?: string }).SUBMIT_LIVE;
  if (v === "1" || v === "0") return v === "1";
  if (liveMem && Date.now() - liveMem.at < 60_000) return liveMem.live;
  let live = false;
  try { live = ((await kv()?.get("submit:live:v1", "json")) as { live?: unknown } | null)?.live === true; } catch { live = liveMem?.live ?? false; }
  liveMem = { at: Date.now(), live };
  return live;
}
/**
 * The restore guard (lib/submitcore.ts restoreGuardReader; docs/site-submissions.md): the KV keys submit:closed:v1
 * ({"closed": true}: no receipt, shadow or live, and no claim) and submit:checkpoint:v1 ({"seq": n, "hash": "..."}: no
 * receipt unless the log holds that receipt), outside the database a restore rolls back and outside the configuration a
 * deploy replaces; both absent: no guard. SUBMIT_CLOSED ("1") in the Worker's environment closes too.
 */
const readGuard = restoreGuardReader(
  () => (env as unknown as { DESK_KV?: GuardKV }).DESK_KV ?? null,
  () => {
    const e = env as unknown as { SUBMIT_CLOSED?: unknown; SUBMIT_CHECKPOINT?: unknown };
    return { closed: e.SUBMIT_CLOSED, checkpoint: e.SUBMIT_CHECKPOINT };
  },
);
export function submitRestoreGuard(): Promise<RestoreGuard> {
  return readGuard();
}
/** The SSH keys of a GitHub account, kept in memory and DESK_KV (lib/submitcore.ts githubKeyLookup). */
export const githubKeys = githubKeyLookup(kv);
/**
 * The bytes of files the door takes in a day from all handles together (lib/submitcore.ts LIMITS.siteBytesPerDay, 2 GB):
 * the Worker variable SUBMIT_SITE_BYTES_PER_DAY (a whole number of bytes) sets another. Keep it in cloudflare.config.ts
 * (env, bindings.text): the deploy workflow replaces variables set in the dashboard. Anything else: the default.
 */
export function submitSiteBytesPerDay(): number {
  const v = Number(String((env as unknown as { SUBMIT_SITE_BYTES_PER_DAY?: unknown }).SUBMIT_SITE_BYTES_PER_DAY ?? "").trim() || NaN);
  return Number.isSafeInteger(v) && v > 0 ? v : LIMITS.siteBytesPerDay;
}
/** The database size past which the door receives nothing (lib/submitcore.ts LIMITS.dbMaxBytes, 7 GB): the Worker
 * variable SUBMIT_DB_MAX_BYTES (bytes; declared in cloudflare.config.ts so a deploy keeps it). Anything else: the default. */
export function submitDbMaxBytes(): number {
  const v = Number(String((env as unknown as { SUBMIT_DB_MAX_BYTES?: unknown }).SUBMIT_DB_MAX_BYTES ?? "").trim() || NaN);
  return Number.isSafeInteger(v) && v > 0 ? v : LIMITS.dbMaxBytes;
}
/**
 * The receipt log's high-water mark in DESK_KV (lib/submitcore.ts kvSeqMark): written after each submission that
 * receipted files (SUBMIT_SEQ_MARK_EVERY, 1: or at most once per that many receipts; a variable kept, like the ones
 * above, in cloudflare.config.ts); while D1's last receipt number is below it, no receipt is issued (a restored
 * database). After a restore whose lost receipts are deliberately not put back, delete the key submit:seqmark:v1 and
 * redeploy the Worker (each running isolate also keeps the highest number it has seen, in memory).
 */
const markEvery = () => {
  const v = Number((env as unknown as { SUBMIT_SEQ_MARK_EVERY?: string }).SUBMIT_SEQ_MARK_EVERY ?? 1);
  return Number.isSafeInteger(v) && v >= 1 && v <= 100_000 ? v : 1;
};
let seqMark: SeqMark | null = null;
const theMark = () => (seqMark ??= kvSeqMark(() => (env as unknown as { DESK_KV?: SeqMarkKV }).DESK_KV ?? null, markEvery()));
export const submitSeqMark: SeqMark = { floor: () => theMark().floor(), seen: (seq) => theMark().seen(seq) };
