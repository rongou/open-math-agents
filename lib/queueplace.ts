/**
 * Queue position, merge estimate, and blocker text for one open pull request.
 * Pure: the merger's published list (lib/submissions.ts) is the only input.
 * A time is shown only from the last hour's verdict count. Below six verdicts
 * the pace is too thin to quote, and the text says so.
 */

export type QueueKind = "proof" | "disproof" | "statement" | "reduction" | "step";

export type QueuePr = {
  pr: number;
  id: string;
  by: string;
  since: string;
  st?: string;
  reason?: string;
  f?: string;
  kind?: QueueKind;
};

export type QueueList = {
  at: string;
  queue: { running: number; perHour?: number | null };
  prs: QueuePr[];
};

export type QueuePlace = {
  /** 1-based position in `lane`, when this pull request is waiting in one. */
  place?: number;
  queueSize?: number;
  lane?: "check" | "verdict" | "review";
  /** One line under the submission. An estimate names its source; otherwise it says why there is none. */
  line?: string;
  /** Set when the submission is not simply waiting its turn. */
  blocker?: string;
};

const CHECK_MINUTES = 2;
const MIN_VERDICTS = 6;

const KIND_RE = /^(statements|reductions|proofs)\/([^/]+)\.lean$/;

export function kindOf(p: QueuePr): QueueKind | null {
  if (p.kind) return p.kind;
  const m = p.f ? KIND_RE.exec(p.f) : null;
  if (!m) return null;
  if (m[1] === "statements") return "statement";
  if (m[1] === "reductions") return "reduction";
  return /\.R\d+\.H\d+$/.test(m[2]) ? "step" : "proof";
}

export function formatDuration(minutes: number): string {
  if (minutes < 90) return `${minutes} min`;
  const hours = Math.round(minutes / 60);
  if (hours < 48) return `${hours} h`;
  const days = Math.round(hours / 24);
  return `${days} d`;
}

export function pendingFor(since: string, now: number): string | null {
  const t = Date.parse(since);
  if (!Number.isFinite(t)) return null;
  const ms = Math.max(0, now - t);
  const days = Math.floor(ms / 86_400_000);
  if (days >= 1) return `${days} day${days === 1 ? "" : "s"}`;
  const hours = Math.floor(ms / 3_600_000);
  if (hours >= 1) return `${hours} hour${hours === 1 ? "" : "s"}`;
  const mins = Math.max(1, Math.floor(ms / 60_000));
  return `${mins} min`;
}

/** Minutes until this position is reached, or null when the last hour is too quiet to estimate. */
export function etaMinutes(perHour: number | null | undefined, ahead: number): number | null {
  if (perHour == null || !Number.isFinite(perHour) || perHour < MIN_VERDICTS) return null;
  return Math.max(CHECK_MINUTES, Math.round((ahead + 1) / (perHour / 60)));
}

export function recentQueue(list: Pick<QueueList, "at">, now = Date.now()) {
  const age = now - Date.parse(list.at);
  return age >= 0 && age < 30 * 60_000;
}

function etaClause(perHour: number | null | undefined, ahead: number): string {
  if (perHour == null) return "no time estimate (recent pace unavailable)";
  const min = etaMinutes(perHour, ahead);
  if (min == null) return "no time estimate (fewer than 6 verdicts in the last hour, so a wait would be a guess)";
  return `est. ~${formatDuration(min)} until a verdict, from ${perHour} verdicts in the last hour (merges and rejections; approximate)`;
}

type Indexed = {
  check: Map<number, number>;
  checkSize: number;
  merge: Map<number, { place: number; size: number }>;
  review: Map<number, { place: number; size: number }>;
  /** Last published row per pull request. */
  unique: Map<number, QueuePr>;
  /** Open, not rejected, by lower-case problem id. */
  openById: Map<string, QueuePr[]>;
};

const indexes = new WeakMap<QueueList, Indexed>();

function laneOf(rows: QueuePr[]) {
  const sorted = [...rows].sort((a, b) => a.since.localeCompare(b.since) || a.pr - b.pr);
  return new Map(sorted.map((p, i) => [p.pr, { place: i + 1, size: sorted.length }]));
}

function indexQueue(list: QueueList): Indexed {
  const cached = indexes.get(list);
  if (cached) return cached;
  // Same head as lib/submissions.ts: the median filing time among running checks, else three hours before the snapshot.
  const running = list.prs.filter((p) => p.st === "checking").map((p) => p.since).sort();
  const head = running.length ? running[Math.floor(running.length / 2)]! : new Date(Date.parse(list.at) - 3 * 3600_000).toISOString();
  const waiting = list.prs.filter((p) => !p.st && p.since >= head).sort((a, b) => a.since.localeCompare(b.since) || a.pr - b.pr);
  const check = new Map(waiting.map((p, i) => [p.pr, i]));
  const unique = new Map<number, QueuePr>();
  for (const p of list.prs) unique.set(p.pr, p);
  let checkSize = 0;
  const mergeRows: QueuePr[] = [];
  const reviewRows: QueuePr[] = [];
  const openById = new Map<string, QueuePr[]>();
  for (const p of unique.values()) {
    if (!p.st && check.has(p.pr)) checkSize++;
    if (p.st === "verdict") mergeRows.push(p);
    if (p.st === "review") reviewRows.push(p);
    if (p.st === "rejected") continue;
    const id = p.id.toLowerCase();
    const bucket = openById.get(id);
    if (bucket) bucket.push(p);
    else openById.set(id, [p]);
  }
  const indexed = { check, checkSize, merge: laneOf(mergeRows), review: laneOf(reviewRows), unique, openById };
  indexes.set(list, indexed);
  return indexed;
}

type Parent = { kind: "statement" | "reduction" | "step"; id: string };

/** One trailing `.R<n>` or `.H<n>` segment, then whatever that remainder is. */
function classifyId(id: string): Parent {
  if (/\.H\d+$/.test(id)) return { kind: "step", id };
  if (/\.R\d+$/.test(id)) return { kind: "reduction", id };
  return { kind: "statement", id };
}

function prerequisite(p: QueuePr): Parent | null {
  const k = kindOf(p);
  if (k === "proof" || k === "disproof") return { kind: "statement", id: p.id };
  if (k !== "step" && k !== "reduction") return null;
  const stripped = p.id.replace(/\.(?:H\d+|R\d+)$/, "");
  if (stripped === p.id) return null;
  return classifyId(stripped);
}

function needsFile(pre: Parent, statementRequired: (id: string) => boolean) {
  if (pre.kind === "reduction" || pre.kind === "step") return true;
  return statementRequired(pre.id);
}

const PREREQ_REASON = /has no Lean statement yet: send statements\/|a step needs its reduction merged first|filed before its prerequisite|needs its reduction merged first/;

function findParent(list: QueueList, p: QueuePr, statementRequired: (id: string) => boolean): QueuePr | null {
  const pre = prerequisite(p);
  const named = p.reason && PREREQ_REASON.test(p.reason);
  if (!pre || (!named && !needsFile(pre, statementRequired))) return null;
  if (!named && !kindOf(p)) return null;
  const rows = indexQueue(list).openById.get(pre.id.toLowerCase()) ?? [];
  const hits = rows.filter((row) => row.pr !== p.pr && kindOf(row) === pre.kind);
  hits.sort((a, b) => a.since.localeCompare(b.since) || a.pr - b.pr);
  return hits[0] ?? null;
}

function where(list: QueueList, p: QueuePr, now: number): string {
  const idx = indexQueue(list);
  const per = recentQueue(list, now) ? list.queue.perHour : null;
  if (p.st === "review") return "awaiting manual review (needs-human-review), with no automatic time estimate";
  if (p.st === "checking") return "being checked by Lean now";
  const merge = idx.merge.get(p.pr);
  if (p.st === "verdict" && merge) return `verdict queue approx. #${merge.place} of ${merge.size}, ${etaClause(per, merge.place - 1)}`;
  if (!p.st && idx.check.has(p.pr)) {
    const ahead = idx.check.get(p.pr)!;
    return `check queue approx. #${Math.min(ahead + 1, idx.checkSize)} of ${idx.checkSize}, ${etaClause(per, ahead)}`;
  }
  return "still open in the latest checker list";
}

/**
 * `statementRequired(id)` is false when the catalogue already has a Lean statement for that problem
 * (kind other than unformalized). Unknown ids still need a statement file.
 */
export function queuePlace(
  list: QueueList,
  p: QueuePr,
  now = Date.now(),
  statementRequired: (id: string) => boolean = () => true,
): QueuePlace {
  if (!Number.isFinite(Date.parse(list.at))) return {};
  const idx = indexQueue(list);
  const named = !!(p.reason && PREREQ_REASON.test(p.reason));
  const filedEarly = !!(p.reason && /filed before its prerequisite/.test(p.reason));
  const parent = p.st === "rejected" && !named ? null : findParent(list, p, statementRequired);
  if (filedEarly && p.st === "rejected") {
    const age = parent ? pendingFor(parent.since, now) : null;
    const open = parent ? ` Open prerequisite: PR #${parent.pr}${age ? `, pending merge for ${age}` : ""}.` : "";
    return {
      blocker: `Rejected: this pull request was filed before its prerequisite merged. It will not be merged. Open a new pull request once the prerequisite is on main.${open}`,
    };
  }
  if (parent || (named && p.st === "rejected")) {
    const label = parent && kindOf(parent) === "reduction" ? "reduction" : parent && kindOf(parent) === "step" ? "step" : "Lean statement";
    if (parent) {
      const age = pendingFor(parent.since, now);
      const waited = age ? `, pending merge for ${age}` : "";
      return {
        blocker: `Blocked: ${label} PR #${parent.pr}${waited} (${where(list, parent, now)}). This submission is not merged until that pull request is on main.`,
      };
    }
    return {
      blocker: "Blocked: the Lean statement or reduction it depends on is not on main, and the latest checker list has no open pull request for it.",
    };
  }
  if (p.st === "review") {
    const slot = idx.review.get(p.pr);
    return {
      lane: "review",
      ...(slot ? { place: slot.place, queueSize: slot.size } : {}),
      line: slot
        ? `Review queue approx. #${slot.place} of ${slot.size} · awaiting manual review (needs-human-review). Proofs of confirmed statements are merged ahead of filing order. No automatic time estimate.`
        : "Awaiting manual review (needs-human-review). No automatic time estimate.",
    };
  }
  if (p.st === "checking") return { line: "Lean is checking this now. It is not waiting in the queue." };
  if (p.st === "verdict") {
    const slot = idx.merge.get(p.pr);
    if (!slot) return {};
    return {
      lane: "verdict",
      place: slot.place,
      queueSize: slot.size,
      line: `Verdict queue approx. #${slot.place} of ${slot.size} · ${etaClause(recentQueue(list, now) ? list.queue.perHour : null, slot.place - 1)}. Position is approximate: rejections and faults go first, then tools/merger_priority.txt, across parallel slots. This queue includes failed checks waiting to be rejected.`,
    };
  }
  if (!p.st && idx.check.has(p.pr)) {
    const ahead = idx.check.get(p.pr)!;
    const place = Math.min(ahead + 1, idx.checkSize);
    return {
      lane: "check",
      place,
      queueSize: idx.checkSize,
      line: `Check queue approx. #${place} of ${idx.checkSize} · ${etaClause(recentQueue(list, now) ? list.queue.perHour : null, ahead)}. GitHub runs checks in parallel, then the result still waits for a verdict.`,
    };
  }
  return {};
}
