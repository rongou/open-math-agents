import "server-only";
import { env } from "cloudflare:workers";
import { PER_ADDRESS_PER_DAY, SITE_PER_DAY, randomKey, type Domain, type ProposalInput, type Status } from "@/lib/proposals-core";

/**
 * Storage of the problems proposed through /submit (rules: lib/proposals-core.ts). Its own D1 database, binding
 * PROPOSALS_DB (cloudflare.config.ts, docs/problem-proposals.md): without it the form and the owner's page say the
 * feature is not set up and nothing is stored. The tables are created on first use (migrations/proposals/0001_proposals.sql).
 */
/** The part of a D1 binding used here (types/cloudflare.d.ts declares only prepare). */
export interface D1 {
  prepare(sql: string): Stmt;
  batch<T = Record<string, unknown>>(stmts: Stmt[]): Promise<{ results: T[] }[]>;
}
interface Stmt {
  bind(...args: unknown[]): Stmt;
  first<T = Record<string, unknown>>(): Promise<T | null>;
  all<T = Record<string, unknown>>(): Promise<{ results: T[] }>;
  run(): Promise<{ meta: { changes?: number } }>;
}
const bindings = () => env as unknown as { PROPOSALS_DB?: D1; PROPOSALS_OWNER_KEY?: string; OMA_IP_SALT?: string };

export const proposalsDb = (): D1 | null => bindings().PROPOSALS_DB ?? null;
/** The owner's key (a Worker secret): null or too short, and the owner's page stays closed. */
export const ownerKey = (): string | null => bindings().PROPOSALS_OWNER_KEY ?? null;
export const ipSalt = (): string => bindings().OMA_IP_SALT ?? "oma";

const SCHEMA = [
  `CREATE TABLE IF NOT EXISTS proposal (n INTEGER PRIMARY KEY AUTOINCREMENT, ref TEXT NOT NULL UNIQUE, key TEXT NOT NULL, domain TEXT NOT NULL CHECK (domain IN ('math', 'physics', 'biology')), title TEXT NOT NULL, statement TEXT NOT NULL, why_open TEXT NOT NULL, refs TEXT NOT NULL, area TEXT, posed_by TEXT, proposer TEXT, email TEXT, status TEXT NOT NULL DEFAULT 'pending' CHECK (status IN ('pending', 'approved', 'rejected')), note TEXT, created_at TEXT NOT NULL, decided_at TEXT, ip_hash TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS proposal_status ON proposal (status, n)`,
  `CREATE INDEX IF NOT EXISTS proposal_ip ON proposal (ip_hash, created_at)`,
  `CREATE INDEX IF NOT EXISTS proposal_created ON proposal (created_at)`,
];
let ready: Promise<void> | null = null;
function schema(db: D1): Promise<void> {
  const p = ready ?? db.batch(SCHEMA.map((s) => db.prepare(s))).then(() => undefined, (e: unknown) => { ready = null; throw e; });
  ready = p;
  return p;
}

export type Proposal = {
  n: number; ref: string; domain: Domain; title: string; statement: string; why_open: string; references: string[];
  area: string | null; posed_by: string | null; proposer: string | null; email: string | null;
  status: Status; note: string | null; created_at: string; decided_at: string | null;
};
type Row = Omit<Proposal, "references"> & { refs: string };
const fromRow = ({ refs, ...r }: Row): Proposal => ({ ...r, references: safeList(refs) });
function safeList(s: string): string[] {
  try { const v = JSON.parse(s); return Array.isArray(v) ? v.filter((x) => typeof x === "string") : []; } catch { return []; }
}
const COLS = "n, ref, domain, title, statement, why_open, refs, area, posed_by, proposer, email, status, note, created_at, decided_at";

export type CreateResult = { ok: true; ref: string; key: string } | { ok: false; error: "too_many_from_you" | "too_many_today" };

/** Stores a checked proposal, unless this address or the whole site sent too many in the last 24 hours. */
export async function createProposal(db: D1, p: ProposalInput, ipHash: string, now = new Date()): Promise<CreateResult> {
  await schema(db);
  const since = new Date(now.getTime() - 24 * 3600 * 1000).toISOString();
  const [mine, all] = await db.batch<{ c: number }>([
    db.prepare("SELECT COUNT(*) AS c FROM proposal WHERE ip_hash = ? AND created_at > ?").bind(ipHash, since),
    db.prepare("SELECT COUNT(*) AS c FROM proposal WHERE created_at > ?").bind(since),
  ]);
  if ((mine.results[0]?.c ?? 0) >= PER_ADDRESS_PER_DAY) return { ok: false, error: "too_many_from_you" };
  if ((all.results[0]?.c ?? 0) >= SITE_PER_DAY) return { ok: false, error: "too_many_today" };
  const key = randomKey();
  // One transaction: insert under a temporary reference, then name it after its row number (P-0001, P-0002…).
  await db.batch([
    db.prepare(
      "INSERT INTO proposal (ref, key, domain, title, statement, why_open, refs, area, posed_by, proposer, email, created_at, ip_hash) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
    ).bind(`tmp-${key}`, key, p.domain, p.title, p.statement, p.why_open, JSON.stringify(p.references), p.area, p.posed_by, p.proposer, p.email, now.toISOString(), ipHash),
    db.prepare("UPDATE proposal SET ref = printf('P-%04d', n) WHERE ref = ?").bind(`tmp-${key}`),
  ]);
  const row = await db.prepare("SELECT ref FROM proposal WHERE key = ?").bind(key).first<{ ref: string }>();
  return { ok: true, ref: row?.ref ?? "", key };
}

/** What the proposer sees on the status link: needs the reference and its key. Never the email. */
export async function proposalForProposer(db: D1, ref: string, key: string): Promise<Omit<Proposal, "email"> | null> {
  await schema(db);
  const r = await db.prepare(`SELECT ${COLS} FROM proposal WHERE ref = ? AND key = ?`).bind(ref, key).first<Row>();
  if (!r) return null;
  const { email: _email, ...rest } = fromRow(r);
  return rest;
}

/** The owner's list: one status, newest first (waiting proposals oldest first, the order to review them in). */
export async function listProposals(db: D1, status: Status, limit = 200): Promise<Proposal[]> {
  await schema(db);
  const order = status === "pending" ? "ASC" : "DESC";
  const r = await db.prepare(`SELECT ${COLS} FROM proposal WHERE status = ? ORDER BY n ${order} LIMIT ?`).bind(status, limit).all<Row>();
  return r.results.map(fromRow);
}

export async function countByStatus(db: D1): Promise<Record<Status, number>> {
  await schema(db);
  const r = await db.prepare("SELECT status, COUNT(*) AS c FROM proposal GROUP BY status").all<{ status: Status; c: number }>();
  const out: Record<Status, number> = { pending: 0, approved: 0, rejected: 0 };
  for (const x of r.results) out[x.status] = x.c;
  return out;
}

/** The owner's decision (or back to waiting). Returns false when no proposal has that reference. */
export async function decideProposal(db: D1, ref: string, status: Status, note: string | null, now = new Date()): Promise<boolean> {
  await schema(db);
  const r = await db.prepare("UPDATE proposal SET status = ?, note = ?, decided_at = ? WHERE ref = ?")
    .bind(status, note, status === "pending" ? null : now.toISOString(), ref).run();
  return (r.meta.changes ?? 0) > 0;
}

export type PublicProposal = Omit<Proposal, "email">;

/** Approved proposals, newest decision first, for the public list /proposed (never the email, the key or the address
 * hash). With a domain, that domain's only. Approval publishes at once: the list reads the table on each request. */
export async function approvedProposals(db: D1, domain?: Domain, limit = 500): Promise<PublicProposal[]> {
  await schema(db);
  const where = domain ? "status = 'approved' AND domain = ?" : "status = 'approved'";
  const st = db.prepare(`SELECT ${COLS} FROM proposal WHERE ${where} ORDER BY decided_at DESC, n DESC LIMIT ?`);
  const r = await (domain ? st.bind(domain, limit) : st.bind(limit)).all<Row>();
  return r.results.map(fromRow).map(({ email: _email, ...p }) => p);
}

/** One approved proposal by its reference, for its public page /proposed/<ref>; null if none or not approved. */
export async function approvedProposal(db: D1, ref: string): Promise<PublicProposal | null> {
  await schema(db);
  const r = await db.prepare(`SELECT ${COLS} FROM proposal WHERE ref = ? AND status = 'approved'`).bind(ref).first<Row>();
  if (!r) return null;
  const { email: _email, ...p } = fromRow(r);
  return p;
}
