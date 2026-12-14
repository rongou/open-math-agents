#!/usr/bin/env node
// Copies the biology track's catalogue from a checkout of the biology repository (lefttosolve-bio/left-to-solve-biology,
// the source of truth) into content/biology/, the site's copy that the build bundles:
//
//   <biology>/problems/<id>.json     -> content/biology/problems/<id>.json      (mirrored: files gone there are removed here)
//   <biology>/challenges/<id>.json   -> content/biology/challenges/<id>.json    (mirrored)
//   <biology>/Statements/<id>.lean   -> content/biology/statements/<id>.lean    (mirrored; the accepted formal statements)
//   <biology>/roles.json             -> content/biology/roles.json
//   <biology>/results.json           -> content/biology/results.json           (accepted contributions)
//   <biology>/reviews.json           -> content/biology/reviews.json
//
// Plain-language fields written on the site first (SITE_FIELDS: a challenge's disease view, a problem's plain_statement)
// are kept when the biology repository's file does not have them yet; once it has them, its values win.
// content/biology/README.md is the site's own and is never touched. Every JSON file is parsed before anything is written,
// and nothing is written if one fails. Run by hand while the biology repository is private, from a clone of it:
//   node scripts/sync_biology.mjs --from ../left-to-solve-biology [--check] [--keep-role <id> ...]
// and by the build after launch (a checkout of the public repository, then this script, then the usual build).
//   --check            write nothing; exit 1 if content/biology differs from the biology repository
//   --keep-role <id>   a role the site has and the biology repository does not have yet is kept (with its place in
//                      desk_roles and in the tiers' suggestions), instead of being dropped; reported either way
// The source directory can also be given as BIOLOGY_CHECKOUT. Prints one line per change.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const DEST = path.join(ROOT, "content", "biology");

function parseArgs(argv) {
  const a = { from: process.env.BIOLOGY_CHECKOUT || "", check: false, keep: [] };
  for (let i = 0; i < argv.length; i++) {
    const x = argv[i];
    if (x === "--from") a.from = argv[++i] ?? "";
    else if (x === "--check") a.check = true;
    else if (x === "--keep-role") a.keep.push(argv[++i] ?? "");
    else if (x === "-h" || x === "--help") { console.log(fs.readFileSync(fileURLToPath(import.meta.url), "utf8").split("\n").filter((l) => l.startsWith("//")).map((l) => l.slice(3)).join("\n")); process.exit(0); }
    else throw new Error(`unknown argument ${x}`);
  }
  if (!a.from) throw new Error("--from <checkout of the biology repository> is required (or BIOLOGY_CHECKOUT)");
  if (a.keep.some((k) => !/^[a-z][a-z0-9-]{1,30}$/.test(k))) throw new Error("--keep-role takes a role id");
  return a;
}

const ID = /^[a-z0-9][a-z0-9-]{2,99}$/;
const readJson = (f) => {
  try { return JSON.parse(fs.readFileSync(f, "utf8")); } catch (e) { throw new Error(`${f}: ${e.message}`); }
};

/** The files of one mirrored directory: { name: text }, only names <id>.<ext>. */
function dirFiles(dir, ext, json) {
  if (!fs.existsSync(dir)) return {};
  const out = {};
  for (const name of fs.readdirSync(dir).sort()) {
    if (!name.endsWith(ext) || !ID.test(name.slice(0, -ext.length))) continue;
    const f = path.join(dir, name);
    if (!fs.statSync(f).isFile() || fs.lstatSync(f).isSymbolicLink()) continue;
    const text = fs.readFileSync(f, "utf8");
    if (json) readJson(f);
    out[name] = text;
  }
  return out;
}

/** Fields the site may hold before the biology repository does (see the header), by mirrored directory. */
export const SITE_FIELDS = {
  challenges: ["disease", "headline", "plain", "plain_sources", "order", "agent_tasks"],
  problems: ["plain_statement"],
};

/** The biology repository's file text, with the fields of `keys` that the site's copy has and it lacks put back (at
 * the end, as JSON with two-space indentation, the files' format). Returns { text, kept: [field names] }. */
export function keepSiteFields(srcText, destText, keys) {
  if (destText == null || !keys.length) return { text: srcText, kept: [] };
  let src, dest;
  try { src = JSON.parse(srcText); dest = JSON.parse(destText); } catch { return { text: srcText, kept: [] }; }
  const isObj = (x) => x && typeof x === "object" && !Array.isArray(x);
  if (!isObj(src) || !isObj(dest)) return { text: srcText, kept: [] };
  const kept = keys.filter((k) => k in dest && !(k in src));
  if (!kept.length) return { text: srcText, kept };
  for (const k of kept) src[k] = dest[k];
  return { text: JSON.stringify(src, null, 2) + "\n", kept };
}

/** roles.json from the biology repository, with the site's roles named in `keep` put back when it lacks them. */
export function mergeRoles(src, dest, keep) {
  const out = JSON.parse(JSON.stringify(src));
  const kept = [], dropped = [];
  const srcIds = new Set((src.roles ?? []).map((r) => r.id));
  for (const r of dest?.roles ?? []) {
    if (srcIds.has(r.id)) continue;
    if (!keep.includes(r.id)) { dropped.push(r.id); continue; }
    kept.push(r.id);
    const at = (dest.roles ?? []).findIndex((x) => x.id === r.id);
    out.roles.splice(Math.min(at, out.roles.length), 0, r);
    for (const [k, list] of Object.entries(dest.desk_roles ?? {})) {
      const mine = out.desk_roles?.[k];
      if (Array.isArray(mine) && list.includes(r.id) && !mine.includes(r.id)) mine.splice(Math.min(list.indexOf(r.id), mine.length), 0, r.id);
    }
    for (const t of dest.tiers ?? []) {
      const mine = (out.tiers ?? []).find((x) => x.id === t.id);
      if (mine && Array.isArray(mine.recommended) && (t.recommended ?? []).includes(r.id) && !mine.recommended.includes(r.id)) {
        mine.recommended.splice(Math.min(t.recommended.indexOf(r.id), mine.recommended.length), 0, r.id);
      }
    }
  }
  return { roles: out, kept, dropped };
}

export function plan(from, keep = []) {
  if (!fs.existsSync(path.join(from, "problems"))) throw new Error(`${from} has no problems/: not a checkout of the biology repository`);
  const changes = []; // { file, text|null, what }
  const notes = [];
  const mirror = (sub, destSub, ext, json) => {
    const src = dirFiles(path.join(from, sub), ext, json);
    const dst = dirFiles(path.join(DEST, destSub), ext, false);
    for (const [n, t0] of Object.entries(src)) {
      const { text: t, kept } = keepSiteFields(t0, dst[n], SITE_FIELDS[destSub] ?? []);
      if (kept.length) notes.push(`${destSub}/${n}: kept the site's ${kept.join(", ")} (not in the biology repository yet)`);
      if (dst[n] !== t) changes.push({ file: path.join(destSub, n), text: t, what: n in dst ? "updated" : "added" });
    }
    for (const n of Object.keys(dst)) if (!(n in src)) changes.push({ file: path.join(destSub, n), text: null, what: "removed" });
  };
  mirror("problems", "problems", ".json", true);
  mirror("challenges", "challenges", ".json", true);
  mirror("Statements", "statements", ".lean", false);
  for (const name of ["results.json", "reviews.json"]) {
    const f = path.join(from, name);
    if (!fs.existsSync(f)) { notes.push(`${name}: not in the biology repository, kept as it is`); continue; }
    readJson(f);
    const t = fs.readFileSync(f, "utf8");
    const d = path.join(DEST, name);
    if (!fs.existsSync(d) || fs.readFileSync(d, "utf8") !== t) changes.push({ file: name, text: t, what: fs.existsSync(d) ? "updated" : "added" });
  }
  const rf = path.join(from, "roles.json");
  if (fs.existsSync(rf)) {
    const d = path.join(DEST, "roles.json");
    const dest = fs.existsSync(d) ? readJson(d) : null;
    const { roles, kept, dropped } = mergeRoles(readJson(rf), dest, keep);
    for (const k of kept) notes.push(`roles.json: role "${k}" is not in the biology repository yet; kept from the site's copy (--keep-role)`);
    for (const k of dropped) notes.push(`roles.json: role "${k}" is not in the biology repository: dropped (pass --keep-role ${k} to keep it)`);
    const t = kept.length ? JSON.stringify(roles, null, 2) + "\n" : fs.readFileSync(rf, "utf8");
    if (!fs.existsSync(d) || fs.readFileSync(d, "utf8") !== t) changes.push({ file: "roles.json", text: t, what: dest ? "updated" : "added" });
  } else notes.push("roles.json: not in the biology repository, kept as it is");
  return { changes, notes };
}

function main() {
  const a = parseArgs(process.argv.slice(2));
  const { changes, notes } = plan(path.resolve(a.from), a.keep);
  for (const n of notes) console.log(`note: ${n}`);
  for (const c of changes) console.log(`${c.what.padEnd(8)} content/biology/${c.file}`);
  if (a.check) {
    console.log(changes.length ? `${changes.length} difference(s) with the biology repository` : "content/biology matches the biology repository");
    process.exit(changes.length ? 1 : 0);
  }
  for (const c of changes) {
    const f = path.join(DEST, c.file);
    if (c.text === null) fs.rmSync(f);
    else { fs.mkdirSync(path.dirname(f), { recursive: true }); fs.writeFileSync(f, c.text); }
  }
  console.log(changes.length ? `${changes.length} file(s) changed` : "nothing to change");
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try { main(); } catch (e) { console.error(`sync_biology: ${e.message}`); process.exit(2); }
}
