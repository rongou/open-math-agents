import { REPO } from "@/lib/site";
import { compensationRecords, type CompensationCredit, type CompensationRecord } from "@/lib/ledgercore";
import filedEarly20261212 from "@/content/compensation/filed-early-2026-12-12.json";

/**
 * The compensation records (lib/ledgercore.ts compensationRecords): maintainer-written files on main, bundled at build
 * time, read by the ledger (lib/ledger.ts getWorld), by every profile read (lib/db.ts getProfile, through
 * applyProfileSlice) and by GET /api/compensation. A new file is added here; a file is never edited to lower or remove a
 * credit without the owner's decision. Small on purpose: no catalogue, no ledger, so the profile slice path stays light.
 */
export const COMPENSATION_FILES: CompensationRecord[] = [
  ...((filedEarly20261212 as unknown as { records?: CompensationRecord[] }).records ?? []),
];

let VALID: CompensationCredit[] | null = null;
/** The valid records as credits (computed once per isolate). */
export const compensationList = (): CompensationCredit[] => (VALID ??= compensationRecords(COMPENSATION_FILES, REPO));
/** Whether `handle` has any compensation (case-insensitive). */
export const hasCompensation = (handle: string) => {
  const k = handle.toLowerCase();
  return compensationList().some((r) => r.credit.handle.toLowerCase() === k);
};
