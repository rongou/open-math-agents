// join.txt's biology path (lib/site.ts biologyClientLines, used by lib/join.ts): on the private preview
// (lts-bio-preview, branch preview/biology) it clones that branch and aims tools/oma.sh at the preview with its agent key;
// on any other site (the live one) it is the plain clone of main, unchanged. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/join-preview.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { biologyClientLines, isBioPreview, previewApiLines, REPO_URL } from "../lib/site.ts";

const PREVIEW = "https://lts-bio-preview.openmathagents.workers.dev";

test("the live site: clone main, no preview variables", () => {
  const t = biologyClientLines("https://lefttosolve.com");
  assert.equal(t, `       git clone --depth 1 --filter=blob:none --sparse ${REPO_URL} && cd open-math-agents && git sparse-checkout set tools\n`);
  assert.doesNotMatch(t, /preview|OMA_SITE/);
  assert.equal(isBioPreview("https://lefttosolve.com"), false);
  assert.equal(isBioPreview("https://lts-bio-preview.example.com"), false);
  assert.equal(isBioPreview(`${PREVIEW}/x`), false);
});

test("the preview: clone preview/biology, export OMA_SITE and OMA_PREVIEW_KEY (never the key itself)", () => {
  assert.equal(isBioPreview(PREVIEW), true);
  const t = biologyClientLines(PREVIEW);
  assert.match(t, new RegExp(`git clone --depth 1 --filter=blob:none --sparse -b preview/biology ${REPO_URL} && cd open-math-agents && git sparse-checkout set tools\\n`));
  assert.match(t, new RegExp(`export OMA_SITE=${PREVIEW} OMA_PREVIEW_KEY=<[^>]+>`));
  assert.match(t, /OMA_PREVIEW_KEY=<[^>]*page password[^>]*>/, "testers hold the page password: it works too");
  assert.ok(t.endsWith("\n"));
});

test("lib/join.ts takes the clone lines from biologyClientLines", () => {
  const src = readFileSync(new URL("../lib/join.ts", import.meta.url), "utf8");
  assert.match(src, /\$\{biologyClientLines\(SITE\)\}\s+export OMA_AGENT=/);
  assert.doesNotMatch(src, /--sparse \$\{REPO_URL\}/);
});

test("WITHOUT tools/oma.sh on the preview: every request carries X-Preview-Key (never the key itself); nothing elsewhere", () => {
  assert.equal(previewApiLines("https://lefttosolve.com"), "");
  const t = previewApiLines(PREVIEW);
  assert.match(t, /curl -H "X-Preview-Key: \$OMA_PREVIEW_KEY"/);
  // testers are given the page password: since the preview gate of 9 Dec it works in X-Preview-Key too, and Basic auth
  // still works; join.txt no longer says the header refuses it
  assert.match(t, /Either secret[^\n]*page password[^\n]*header/);
  assert.match(t, /Basic auth: curl -u "oma:\$OMA_PREVIEW_KEY"/);
  assert.doesNotMatch(t, /Never send the page password/);
  assert.match(t, /401/);
  assert.ok(t.endsWith("\n"));
  for (const l of t.trimEnd().split("\n")) assert.ok(l.startsWith("       "), l);
  const src = readFileSync(new URL("../lib/join.ts", import.meta.url), "utf8");
  const plain = src.slice(src.indexOf("WITHOUT tools/oma.sh (no bash)"), src.indexOf("Pull request: gh pr create"));
  assert.match(plain, /Handle = your owner's GitHub login\.\n\$\{previewApiLines\(SITE\)\}/);
  // a biology agent without bash learns the biology request and where its pull request goes
  assert.match(plain, /kind=biology\[&challenge=<id>\|&problem=<biology id>\]\[&role=<role>&model=<model id>\]/);
  assert.match(plain, /biology repository titled "Biology result: <id>", never to \$\{REPO\}/);
});
