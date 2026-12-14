/**
 * Duplicate hints for the problems proposed through /submit, shown to the owner on /owner/proposals: the rules, with
 * no I/O, so tests can run them alone (tests/dupes.test.mjs). The lookups (catalogue, other proposals, cache) are in
 * lib/dupes.ts. Nothing here decides anything: it only says "this looks like X", the owner decides.
 *
 * Two kinds of evidence:
 *  - identifier keys taken from the references, the statement and the title: an OEIS sequence, a MathOverflow or
 *    Math.SE question, an arXiv paper, an Erdős problem, a Wikipedia article, or any other link (host + path);
 *  - a word overlap score between two texts (title + statement), for statements that say the same thing.
 */

export type KeyType = "oeis" | "mo" | "mse" | "arxiv" | "erdos" | "wiki" | "mathdb" | "url";
/** A key is "<type>:<value>", e.g. "oeis:45", "mo:12345", "arxiv:2303.01089", "erdos:142", "url:doi.org/10.1/x". */
export type Key = `${KeyType}:${string}`;

const typeOf = (k: Key) => k.slice(0, k.indexOf(":")) as KeyType;
const valueOf = (k: Key) => k.slice(k.indexOf(":") + 1);

/** A generic link counts only with a path of at least this many characters (a bare site is no evidence). */
export const MIN_PATH = 6;

const NEW_ARXIV = /^(\d{4}\.\d{4,5})(?:v\d+)?$/;
const OLD_ARXIV = /^([a-z-]+(?:\.[a-z]{2})?\/\d{7})(?:v\d+)?$/i;

/** The keys of one link, or none when it is not a link. */
export function urlKeys(raw: string): Key[] {
  let u: URL;
  try { u = new URL(raw.trim()); } catch { return []; }
  if (u.protocol !== "https:" && u.protocol !== "http:") return [];
  const host = u.hostname.toLowerCase().replace(/^www\./, "").replace(/^m\./, "").replace(/\.m\.wikipedia\.org$/, ".wikipedia.org");
  let path = u.pathname.replace(/\/+$/, "");
  try { path = decodeURI(path); } catch { /* keep it encoded */ }
  if (host === "oeis.org") {
    const m = /^\/(A\d{1,7})(?:\/|$)/i.exec(path) ?? /^id:(A\d{1,7})$/i.exec(u.searchParams.get("q") ?? "");
    if (m) return [`oeis:${Number(m[1].slice(1))}`];
  }
  if (host === "mathoverflow.net" || host === "math.stackexchange.com") {
    const m = /^\/(?:questions|q)\/(\d+)(?:\/|$)/.exec(path);
    if (m) return [`${host === "mathoverflow.net" ? "mo" : "mse"}:${Number(m[1])}`];
  }
  if (host === "arxiv.org" || host === "export.arxiv.org") {
    const m = /^\/(?:abs|pdf|html|format)\/(.+?)(?:\.pdf)?$/.exec(path);
    const id = m && (NEW_ARXIV.exec(m[1]) ?? OLD_ARXIV.exec(m[1]));
    if (id) return [`arxiv:${id[1].toLowerCase()}`];
  }
  if (host === "erdosproblems.com") {
    const m = /^\/(?:latex\/|forum\/thread\/|problems\/)?(\d{1,4})(?:\/|$)/.exec(path);
    if (m) return [`erdos:${Number(m[1])}`];
  }
  const wiki = /^([a-z-]{2,12})\.wikipedia\.org$/.exec(host);
  if (wiki) {
    const m = /^\/wiki\/(.+)$/.exec(path);
    if (m) return [`wiki:${wiki[1]}:${m[1].replace(/ /g, "_").toLowerCase()}`];
  }
  if (path.length < MIN_PATH) return [];
  // DOIs are case-insensitive; other paths keep their case only for display, keys compare in lower case.
  return [`${host.includes("mathdb") ? "mathdb" : "url"}:${host}${path.toLowerCase()}`];
}

const URL_IN_TEXT = /https?:\/\/[^\s<>"'`)\]}]+/gi;
const OEIS_IN_TEXT = /\bA(\d{6})\b/g;
const ERDOS_IN_TEXT = /\berd(?:ő|ö|o|oe)s(?:'s)?\s+(?:problems?\s*)?(?:#|no\.?\s*|number\s+)\s*(\d{1,4})\b|\berd(?:ő|ö|o|oe)s(?:'s)?\s+problems?\s+(\d{1,4})\b/gi;
const ARXIV_IN_TEXT = /\barxiv:\s*(\d{4}\.\d{4,5}|[a-z-]+(?:\.[a-z]{2})?\/\d{7})(?:v\d+)?/gi;

/** All keys of a proposal: from its references, and from links and identifiers written in its statement or title. */
export function extractKeys(p: { references?: readonly string[]; statement?: string; title?: string }): Key[] {
  const out = new Set<Key>();
  for (const r of p.references ?? []) for (const k of urlKeys(r)) out.add(k);
  const text = `${p.title ?? ""}\n${p.statement ?? ""}`.normalize("NFC");
  for (const m of text.matchAll(URL_IN_TEXT)) for (const k of urlKeys(m[0].replace(/[.,;:!?]+$/, ""))) out.add(k);
  for (const m of text.matchAll(OEIS_IN_TEXT)) out.add(`oeis:${Number(m[1])}`);
  for (const m of text.matchAll(ERDOS_IN_TEXT)) out.add(`erdos:${Number(m[1] ?? m[2])}`);
  for (const m of text.matchAll(ARXIV_IN_TEXT)) out.add(`arxiv:${m[1].toLowerCase()}`);
  return Array.from(out);
}

/** How a key reads on the owner's page: "Same <label> as …". */
export function keyLabel(k: Key): string {
  const v = valueOf(k);
  switch (typeOf(k)) {
    case "oeis": return `OEIS A${v.padStart(6, "0")}`;
    case "mo": return `MathOverflow question ${v}`;
    case "mse": return `Math.SE question ${v}`;
    case "arxiv": return `arXiv ${v}`;
    case "erdos": return `Erdős problem #${v}`;
    case "wiki": {
      const [lang, ...t] = v.split(":");
      return `Wikipedia article ${lang === "en" ? "" : `(${lang}) `}${t.join(":").replace(/_/g, " ")}`;
    }
    case "mathdb": return `MathDB link ${v}`;
    default: return `reference ${v}`;
  }
}

/**
 * Patterns on a catalogue problem's reference URL (`$.ref` in D1) that may name the same thing as the key: GLOB
 * (case-sensitive, with a non-digit boundary after numbers) or LIKE (case-insensitive, `\` escapes). They only narrow
 * the search: each row found is checked again with urlKeys, so a loose pattern never makes a false match.
 */
export function refPatterns(k: Key): { op: "GLOB" | "LIKE"; pattern: string }[] {
  return patterns(k).filter((p) => bytes(p.pattern) <= MAX_PATTERN_BYTES);
}
function patterns(k: Key): { op: "GLOB" | "LIKE"; pattern: string }[] {
  const v = valueOf(k);
  const num = (prefix: string, n: string) => [
    { op: "GLOB" as const, pattern: `*${prefix}${n}` },
    { op: "GLOB" as const, pattern: `*${prefix}${n}[^0-9]*` },
  ];
  switch (typeOf(k)) {
    case "oeis": {
      const pad = v.padStart(6, "0");
      return pad === v ? num("oeis.org/A", v) : [...num("oeis.org/A", pad), ...num("oeis.org/A", v)];
    }
    case "mo": return num("mathoverflow.net/questions/", v);
    case "mse": return num("math.stackexchange.com/questions/", v);
    case "arxiv": return num("arxiv.org/*/", v);
    case "erdos": return num("erdosproblems.com/", v);
    case "wiki": {
      const title = v.split(":").slice(1).join(":");
      return Array.from(new Set([title, encodeURIComponent(title).replace(/%2F/gi, "/")]), (f) => like("wikipedia.org/wiki/", f));
    }
    default: return Array.from(new Set([v, encodeURI(v)]), (f) => like("", f));
  }
}
/** D1 refuses LIKE and GLOB patterns over 50 bytes. */
export const MAX_PATTERN_BYTES = 50;
const bytes = (s: string) => new TextEncoder().encode(s).length;
/** `%<prefix><value>%`, or when too long only the end of the value (the most specific part of a link): looser, never
 * wrong, since every row found is checked again. */
function like(prefix: string, value: string): { op: "LIKE"; pattern: string } {
  const whole = `%${likeEscape(prefix + value)}%`;
  if (bytes(whole) <= MAX_PATTERN_BYTES) return { op: "LIKE", pattern: whole };
  let v = value;
  while (v.length > 1 && bytes(`%${likeEscape(v)}%`) > MAX_PATTERN_BYTES) v = v.slice(1);
  return { op: "LIKE", pattern: `%${likeEscape(v)}%` };
}
const likeEscape = (s: string) => s.replace(/[\\%_]/g, (c) => `\\${c}`);

/**
 * Ids a catalogue problem may have for a key, without reading D1: exact ids ("oeis-a000045", "mo-123", "mse-123",
 * "arxiv-2303.01089") and id prefixes of the formal-conjectures files ("OeisA45.", "Arxiv.2303.01089."). Erdős problems
 * are matched by number instead (Problem.erdos).
 */
export function idCandidates(k: Key): { exact: string[]; prefixes: string[] } {
  const v = valueOf(k);
  switch (typeOf(k)) {
    case "oeis": return { exact: [`oeis-a${v.padStart(6, "0")}`], prefixes: [`OeisA${v}.`, `OeisA${v.padStart(6, "0")}.`] };
    case "mo": return { exact: [`mo-${v}`], prefixes: [] };
    case "mse": return { exact: [`mse-${v}`], prefixes: [] };
    case "arxiv": return { exact: [`arxiv-${v}`], prefixes: [`Arxiv.${v.replace("/", ".")}.`] };
    case "erdos": return { exact: [`erdos-${v}`], prefixes: [] };
    default: return { exact: [], prefixes: [] };
  }
}
export const erdosNumber = (k: Key): number | null => (typeOf(k) === "erdos" ? Number(valueOf(k)) : null);

// ---------------------------------------------------------------------------------------------------------------
// Words

const STOP = new Set((
  "the and for are but not you all any can had has have her his how its may new now our out own per she too use was way who why " +
  "with that this than then them they there their these those what when where which while whom whose will would shall should could " +
  "from into onto upon over under about above after again against before below between both during each few more most other some " +
  "such only same very just also even ever does did doing done been being were is be an a of to in on at by or as if it no so do " +
  "let show prove proof proves proved conjecture conjectured conjectures problem problems question questions open known unknown " +
  "whether true false holds hold exists exist exist there given find determine every case cases one two three first second " +
  "statement state states paper result results theorem lemma claim claims note see thus hence therefore since because however " +
  "well like many much must need needs make made using used via etc way ways yes not none here"
).split(/\s+/));

/** Content words: lower case, accents and LaTeX commands removed, stopwords dropped, at least 3 characters, plurals
 * folded ("primes" → "prime", "properties" → "property"). */
export function words(text: string): string[] {
  return rawWords(text).map(fold);
}
function rawWords(text: string): string[] {
  const t = text
    .normalize("NFKD").replace(/[̀-ͯ]/g, "")
    .replace(/\\[a-zA-Z]+/g, " ")
    .toLowerCase();
  const out: string[] = [];
  for (const w of t.match(/[a-z0-9]+/g) ?? []) {
    if (w.length < 3 || STOP.has(w) || /^\d+$/.test(w)) continue;
    out.push(w);
  }
  return out;
}
function fold(w: string): string {
  if (w.length > 4 && w.endsWith("ies")) return `${w.slice(0, -3)}y`;
  if (w.length > 5 && w.endsWith("sses")) return w.slice(0, -2);
  if (w.length > 3 && w.endsWith("s") && !w.endsWith("ss") && !w.endsWith("us") && !w.endsWith("is")) return w.slice(0, -1);
  return w;
}

/** The words of one text, as compared: the title's alone, and the title's and statement's together. */
export type Words = { title: ReadonlySet<string>; all: ReadonlySet<string> };
export const textWords = (title: string, statement: string): Words => ({ title: new Set(words(title)), all: new Set(words(`${title}\n${statement}`)) });

/** Overlap of two word sets, |A∩B| / sqrt(|A|·|B|): 1 for the same words, 0 for none in common. */
export function similarity(a: ReadonlySet<string>, b: ReadonlySet<string>): number {
  if (a.size === 0 || b.size === 0) return 0;
  const [small, big] = a.size <= b.size ? [a, b] : [b, a];
  let n = 0;
  for (const w of small) if (big.has(w)) n++;
  return n / Math.sqrt(a.size * b.size);
}

/**
 * How close two problems read, 0 to 1: the overlap of all their words, raised when their titles share words too
 * (0.6 × all + 0.4 × titles, never below the first). Measured on the catalogue: the same problem in other words
 * scores 0.64–0.95, related but different problems mostly under 0.55.
 */
export function closeness(a: Words, b: Words): number {
  const all = similarity(a.all, b.all);
  return Math.max(all, 0.6 * all + 0.4 * similarity(a.title, b.title));
}

/** From this score up, two statements are shown as close (it is only a hint: the owner reads both). */
export const CLOSE_AT = 0.55;
/** Too few words make any overlap meaningless. */
export const MIN_WORDS = 3;
export const isClose = (a: Words, b: Words, score = closeness(a, b)) => a.all.size >= MIN_WORDS && b.all.size >= MIN_WORDS && score >= CLOSE_AT;

/**
 * Up to `max` words for a full-text query: the title's first (in order), then the statement's longest (a long word is
 * usually a rare one). Each is an FTS5 prefix term, `"word"*` (a folded "y" is cut so "property" also finds
 * "properties"). Empty when there is nothing to search.
 */
export function searchTerms(title: string, statement: string, max = 10): string[] {
  // The prefix of each word: plural endings cut, so "properties" also finds "property" and "primes" "prime".
  const stem = (w: string) => (w.length > 4 && w.endsWith("ies") ? w.slice(0, -3) : fold(w));
  const seen = new Set<string>();
  const pick = (w: string) => { if (!seen.has(w) && seen.size < max) seen.add(w); };
  for (const w of rawWords(title)) pick(stem(w));
  const rest = Array.from(new Set(rawWords(statement).map(stem))).sort((x, y) => y.length - x.length || (x < y ? -1 : 1));
  for (const w of rest) pick(w);
  return Array.from(seen, (w) => `"${w}"*`);
}
