/**
 * Problems proposed through the site's form (/submit): the rules, with no I/O, so tests can run them alone
 * (tests/proposals.test.mjs). Storage is lib/proposals.ts, the form components/SubmitForm.tsx, the owner's review page
 * app/owner/proposals. docs/problem-proposals.md says how it is switched on.
 *
 * Nothing proposed here is published until the owner approves it, and approving never marks anything solved: it only
 * records the owner's decision (the problem then gets a statement the usual way).
 */

export const DOMAINS = ["math", "physics", "biology"] as const;
export type Domain = (typeof DOMAINS)[number];
export const DOMAIN_LABEL: Record<Domain, string> = { math: "Mathematics", physics: "Physics", biology: "Biology" };

export const STATUSES = ["pending", "approved", "rejected"] as const;
export type Status = (typeof STATUSES)[number];
export const STATUS_LABEL: Record<Status, string> = { pending: "Waiting for review", approved: "Approved", rejected: "Not accepted" };

/** Field limits, in characters (the body is refused above MAX_BODY bytes before it is parsed). */
export const LIMITS = {
  title: [8, 200],
  statement: [40, 8000],
  why_open: [20, 4000],
  references: [1, 10], // links
  reference: [12, 500], // one link
  area: [0, 80],
  posed_by: [0, 200],
  proposer: [0, 80],
  email: [0, 200],
  note: [0, 1000],
} as const;
export const MAX_BODY = 32 * 1024;
/** Per address (hashed) per 24 hours, and for the whole site per 24 hours: past either the form answers 429. */
export const PER_ADDRESS_PER_DAY = 5;
export const SITE_PER_DAY = 300;

export type ProposalInput = {
  domain: Domain;
  title: string;
  statement: string;
  why_open: string;
  references: string[];
  area: string | null;
  posed_by: string | null;
  proposer: string | null;
  email: string | null;
};

export type Invalid = { field: string; message: string };

// Control characters other than tab and newline never belong in a proposal (they hide text in reviews).
const CONTROL = /[\u0000-\u0008\u000B-\u001F\u007F​-‏‪-‮⁦-⁩]/g;
const clean = (v: unknown): string => (typeof v === "string" ? v.replace(/\r\n?/g, "\n").replace(CONTROL, "").trim() : "");
const oneLine = (s: string) => s.replace(/\s+/g, " ");

/** A link a reviewer can open: http(s) only, no credentials in it, a real host. */
export function isReference(s: string): boolean {
  if (s.length < LIMITS.reference[0] || s.length > LIMITS.reference[1]) return false;
  let u: URL;
  try { u = new URL(s); } catch { return false; }
  if (u.protocol !== "https:" && u.protocol !== "http:") return false;
  if (u.username || u.password) return false;
  return /^[a-z0-9.-]+\.[a-z]{2,}$/i.test(u.hostname);
}

const EMAIL = /^[^\s@<>()",;:]{1,64}@[a-z0-9-]+(\.[a-z0-9-]+)+$/i;

/**
 * Checks what the form sent. Returns the cleaned proposal, or every problem found (one per field), so the form can
 * show them all at once. `website` is the hidden honeypot field: a browser never fills it; a filled one is a bot.
 */
export function validateProposal(body: Record<string, unknown>): { ok: true; value: ProposalInput } | { ok: false; errors: Invalid[]; bot?: true } {
  if (clean(body.website)) return { ok: false, errors: [], bot: true };
  const errors: Invalid[] = [];
  const domain = clean(body.domain) as Domain;
  if (!DOMAINS.includes(domain)) errors.push({ field: "domain", message: "Choose mathematics, physics or biology." });

  const text = (field: keyof typeof LIMITS, label: string, single = false): string => {
    const raw = clean(body[field]);
    const v = single ? oneLine(raw) : raw;
    const [min, max] = LIMITS[field];
    if (v.length < min) errors.push({ field, message: min <= 1 ? `${label} is required.` : `${label} needs at least ${min} characters.` });
    else if (v.length > max) errors.push({ field, message: `${label} can have at most ${max} characters.` });
    return v;
  };
  const optional = (field: keyof typeof LIMITS, label: string): string | null => {
    const v = oneLine(clean(body[field]));
    if (!v) return null;
    if (v.length > LIMITS[field][1]) { errors.push({ field, message: `${label} can have at most ${LIMITS[field][1]} characters.` }); return null; }
    return v;
  };

  const title = text("title", "The title", true);
  const statement = text("statement", "The statement");
  const why_open = text("why_open", "Why it is open");

  const rawRefs = Array.isArray(body.references) ? body.references.map(clean).join("\n") : clean(body.references);
  const references = Array.from(new Set(rawRefs.split(/\s+/).map((s) => s.trim()).filter(Boolean)));
  if (references.length < LIMITS.references[0]) errors.push({ field: "references", message: "Give at least one link (a paper, arXiv, a survey or a forum question)." });
  else if (references.length > LIMITS.references[1]) errors.push({ field: "references", message: `Give at most ${LIMITS.references[1]} links.` });
  else {
    const bad = references.filter((r) => !isReference(r));
    if (bad.length) errors.push({ field: "references", message: `Not a link: ${bad[0].slice(0, 80)}` });
  }

  const area = optional("area", "The area");
  const posed_by = optional("posed_by", "Who posed it");
  const proposer = optional("proposer", "Your name");
  const email = optional("email", "The email");
  if (email && !EMAIL.test(email)) errors.push({ field: "email", message: "This email address does not look right." });

  if (body.license !== true && body.license !== "on" && body.license !== "true") {
    errors.push({ field: "license", message: "Please accept the CC BY-SA 4.0 licence for the text." });
  }

  if (errors.length) return { ok: false, errors };
  return { ok: true, value: { domain, title, statement, why_open, references, area, posed_by, proposer, email } };
}

/** The public reference of the n-th proposal: P-0001 … P-9999, then P-10000 and so on. */
export const refOf = (n: number) => `P-${String(n).padStart(4, "0")}`;
export const REF_RE = /^P-\d{4,9}$/;
/** The status link's key: 24 hex characters, so references cannot be walked to read other people's proposals. */
export const KEY_RE = /^[0-9a-f]{24}$/;

export function randomKey(): string {
  const b = new Uint8Array(12);
  crypto.getRandomValues(b);
  return Array.from(b, (x) => x.toString(16).padStart(2, "0")).join("");
}

async function sha256Hex(s: string): Promise<string> {
  const d = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(s));
  return Array.from(new Uint8Array(d), (x) => x.toString(16).padStart(2, "0")).join("");
}

/** Equal strings, compared in time that does not depend on where they differ. */
export function sameString(a: string, b: string): boolean {
  if (a.length !== b.length) return false;
  let d = 0;
  for (let i = 0; i < a.length; i++) d |= a.charCodeAt(i) ^ b.charCodeAt(i);
  return d === 0;
}

/**
 * The owner's cookie: a hash of the owner key (the Worker secret PROPOSALS_OWNER_KEY), never the key itself. Changing
 * the secret signs the owner out everywhere. Keys shorter than 24 characters are refused: the page stays closed.
 */
export const OWNER_COOKIE = "__Host-lts_owner";
export const OWNER_KEY_MIN = 24;
export async function ownerToken(key: string): Promise<string> {
  return sha256Hex(`lts-proposals-owner-v1:${key}`);
}
export async function isOwner(cookieValue: string | null | undefined, key: string | null | undefined): Promise<boolean> {
  if (!key || key.length < OWNER_KEY_MIN || !cookieValue) return false;
  return sameString(cookieValue, await ownerToken(key));
}

/** The address, hashed with the site's salt (same as the desk's), so no address is ever stored. */
export async function addressHash(ip: string | null, salt: string): Promise<string> {
  return (await sha256Hex(`${salt}:proposal:${ip ?? "unknown"}`)).slice(0, 24);
}

/**
 * The file a maths proposal becomes once approved: content/proposals/<id>.json, the format tools/proposal_check.py
 * reads (app/propose). The checker wants `proposer` to be the pull request's author, so it is the login of whoever
 * opens that pull request (the owner), and `fields` to be 1 to 3 of its list, which the owner picks: left empty here.
 * Physics and biology have their own catalogues; their approved proposals are copied by hand.
 */
export function mathProposalFile(p: Pick<ProposalInput, "title" | "statement" | "why_open" | "references" | "posed_by"> & { ref: string }, prAuthor: string) {
  const slug = p.title.toLowerCase().normalize("NFKD").replace(/[^\x00-\x7f]/g, "").replace(/[^a-z0-9]+/g, "-").replace(/^-+|-+$/g, "").slice(0, 60);
  const id = `${slug || "proposal"}-${p.ref.toLowerCase()}`;
  return {
    path: `content/proposals/${id}.json`,
    body: {
      id,
      title: p.title,
      statement: p.statement,
      why_open: p.why_open,
      references: p.references,
      fields: [] as string[],
      ...(p.posed_by ? { authors: [p.posed_by] } : {}),
      proposer: prAuthor,
    },
  };
}
