#!/usr/bin/env node
// Deploy guard of the biology desk (docs/biology-desk-launch.md), run by deploy-cloudflare.yml before the build.
// Biology is shown on the production site (NEXT_PUBLIC_BIOLOGY=1) only when its desk has a database of its own:
//   - cloudflare.config.ts binds BIO_DESK_DB to a D1 database that is none of the site's other databases (the
//     catalogue, the submissions, the preview's); a binding to one of those FAILS the deploy (biology's tables would
//     land in a mathematics database, or production would write to the preview);
//   - with --remote (and CLOUDFLARE_API_TOKEN, CLOUDFLARE_ACCOUNT_ID), that database already has every table and index
//     of migrations/bio-desk/0001_bio_desk.sql (one read-only query on sqlite_master; nothing is written).
// Otherwise the site is built with biology OFF (output biology=0 and a warning): mathematics keeps deploying as before,
// and biology appears with the first deploy after the owner has created and bound its database.
// Output (GITHUB_OUTPUT when set, else stdout): biology=1 or biology=0.
import { readFileSync, appendFileSync } from "node:fs";

const PREVIEW_D1 = "f69f1f14-12b4-45ca-9697-3b7578846ba8";
const args = process.argv.slice(2);
const remote = args.includes("--remote");
const configPath = args.find((a) => !a.startsWith("--")) ?? "cloudflare.config.ts";

function out(biology, why) {
  const line = `biology=${biology ? 1 : 0}`;
  if (process.env.GITHUB_OUTPUT) appendFileSync(process.env.GITHUB_OUTPUT, `${line}\n`);
  console.log(line);
  if (why) console.log(why);
}
function off(why) {
  console.log(`::warning title=Biology stays off::${why}`);
  out(false, `biology off: ${why}`);
  process.exit(0);
}
function fail(why) {
  console.log(`::error title=Biology desk binding::${why}`);
  process.exit(1);
}

if (process.env.NEXT_PUBLIC_BIOLOGY !== "1") {
  out(false, "NEXT_PUBLIC_BIOLOGY is not 1: nothing to check");
  process.exit(0);
}
const src = readFileSync(configPath, "utf8");
const d1 = [...src.matchAll(/(\w+)\s*:\s*bindings\.d1\(\{\s*id:\s*"([0-9a-f-]+)"(?:,\s*name:\s*"([^"]*)")?/g)].map((m) => ({ binding: m[1], id: m[2], name: m[3] ?? "" }));
const bio = d1.find((b) => b.binding === "BIO_DESK_DB");
if (!bio) off("cloudflare.config.ts has no BIO_DESK_DB binding: the biology desk has no database of its own yet (docs/biology-desk-launch.md).");
// (the private preview, Worker lts-bio-preview, keeps everything in its one database on purpose)
const production = /defineWorker\(\{\s*name:\s*"open-math-agents"/.test(src);
const clash = d1.filter((b) => b.binding !== "BIO_DESK_DB" && b.id === bio.id);
if (production && clash.length) fail(`BIO_DESK_DB is the same database as ${clash.map((b) => b.binding).join(", ")}: it needs its own (lts-bio-desk).`);
if (production && bio.id === PREVIEW_D1) fail("the production Worker binds BIO_DESK_DB to the preview database.");

if (remote) {
  const token = process.env.CLOUDFLARE_API_TOKEN, account = process.env.CLOUDFLARE_ACCOUNT_ID;
  if (!token || !account) off("--remote without CLOUDFLARE_API_TOKEN and CLOUDFLARE_ACCOUNT_ID: cannot check the biology database's tables.");
  const migration = readFileSync(new URL("../migrations/bio-desk/0001_bio_desk.sql", import.meta.url), "utf8");
  const want = [...migration.matchAll(/(?:TABLE|INDEX) IF NOT EXISTS (\w+)/g)].map((m) => m[1]);
  let have = [];
  try {
    const res = await fetch(`https://api.cloudflare.com/client/v4/accounts/${account}/d1/database/${bio.id}/query`, {
      method: "POST",
      headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" },
      body: JSON.stringify({ sql: "SELECT name FROM sqlite_master WHERE name LIKE 'oma_desk_%'" }),
      signal: AbortSignal.timeout(20_000),
    });
    const j = await res.json();
    if (!res.ok || !j.success) throw new Error(`HTTP ${res.status}: ${JSON.stringify(j.errors ?? j).slice(0, 300)}`);
    have = (j.result?.[0]?.results ?? []).map((r) => r.name);
  } catch (e) {
    off(`the biology database could not be read (${e.message}).`);
  }
  const missing = want.filter((n) => !have.includes(n));
  if (missing.length) off(`the biology database lacks ${missing.join(", ")}: apply migrations/bio-desk/0001_bio_desk.sql first.`);
}
out(true, `biology desk: BIO_DESK_DB -> ${bio.name || bio.id}${remote ? " (tables checked)" : ""}`);
