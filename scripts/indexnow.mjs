// Tell Bing (and the other IndexNow engines: Yandex, Seznam, Naver…) which pages of the site exist or changed, instead
// of waiting for their crawlers to find them. Google does not use IndexNow: it reads the sitemap (robots.txt points to it).
//
// The key is public by design: public/<key>.txt holds it and the engines fetch that file to check the request comes
// from the site. Nothing secret is sent.
//
//   node scripts/indexnow.mjs                    dry run: reads the live sitemap and prints what it would send
//   node scripts/indexnow.mjs --send             sends every URL of the sitemap (10,000 per request, the protocol's limit)
//   node scripts/indexnow.mjs --send --only pages,profiles     only those child sitemaps (names as in /sitemap.xml)
//   node scripts/indexnow.mjs --send --url https://lefttosolve.com/p/X [--url …]   only those pages
//
// Send the whole sitemap once; after that, only what changed (a new paper, a solved problem): the engines throttle
// a site that resubmits the same URLs over and over.
import { readdirSync } from "node:fs";
import { pathToFileURL } from "node:url";

export const INDEXNOW_ENDPOINT = "https://api.indexnow.org/indexnow";
/** URLs per request: the protocol accepts up to 10,000. */
export const INDEXNOW_CHUNK = 10_000;

/** The IndexNow key: the name of the one file of public/ whose name is 8-128 hex characters plus ".txt". */
export function keyFromFiles(names) {
  const keys = names.map((n) => /^([0-9a-f]{8,128})\.txt$/i.exec(n)?.[1]).filter(Boolean);
  if (keys.length !== 1) throw new Error(`expected exactly one IndexNow key file in public/, found ${keys.length}`);
  return keys[0];
}

/** Every <loc> of a sitemap or sitemap index, unescaped. */
export function locs(xml) {
  const un = { amp: "&", lt: "<", gt: ">", quot: '"', apos: "'" };
  return [...xml.matchAll(/<loc>\s*([^<]+?)\s*<\/loc>/g)].map((m) => m[1].replace(/&(amp|lt|gt|quot|apos);/g, (_, e) => un[e]));
}

/**
 * The request bodies: each URL of the site's own host once, in order, at most `chunk` per body. URLs of another host
 * are dropped (the engines refuse a whole request that holds one).
 */
export function payloads(urls, site, key, chunk = INDEXNOW_CHUNK) {
  const origin = new URL(site);
  const seen = new Set();
  const own = [];
  for (const u of urls) {
    let x;
    try { x = new URL(u); } catch { continue; }
    if (x.protocol !== origin.protocol || x.host !== origin.host || seen.has(x.href)) continue;
    seen.add(x.href);
    own.push(u);
  }
  const out = [];
  for (let i = 0; i < own.length; i += chunk) {
    out.push({ host: origin.host, key, keyLocation: `${origin.origin}/${key}.txt`, urlList: own.slice(i, i + chunk) });
  }
  return out;
}

async function get(url) {
  const r = await fetch(url, { headers: { "User-Agent": "lefttosolve-indexnow/1.0" } });
  if (!r.ok) throw new Error(`${url}: HTTP ${r.status}`);
  return r.text();
}

async function main(argv) {
  const site = (process.env.NEXT_PUBLIC_SITE_URL ?? "https://lefttosolve.com").replace(/\/$/, "");
  const send = argv.includes("--send");
  const only = argv.includes("--only") ? argv[argv.indexOf("--only") + 1]?.split(",") ?? [] : null;
  const given = argv.flatMap((a, i) => (a === "--url" && argv[i + 1] ? [argv[i + 1]] : []));
  const key = keyFromFiles(readdirSync(new URL("../public/", import.meta.url)));
  // The engines check the key file before they accept anything: make sure the live site serves it.
  if ((await get(`${site}/${key}.txt`)).trim() !== key) throw new Error(`${site}/${key}.txt does not hold the key`);
  let urls = given;
  if (!given.length) {
    for (const child of locs(await get(`${site}/sitemap.xml`))) {
      const name = /\/sitemaps\/([a-z0-9-]+)\.xml$/.exec(child)?.[1];
      if (only && !only.includes(name)) continue;
      urls = urls.concat(locs(await get(child)));
    }
  }
  const bodies = payloads(urls, site, key);
  console.log(`${urls.length} URLs, ${bodies.length} request(s)${send ? "" : " (dry run: add --send to send them)"}`);
  if (!send) return;
  for (const [i, body] of bodies.entries()) {
    const r = await fetch(INDEXNOW_ENDPOINT, { method: "POST", headers: { "Content-Type": "application/json; charset=utf-8" }, body: JSON.stringify(body) });
    // 200 and 202 are both success (202: key not checked yet). 429: too many requests, try again later.
    console.log(`request ${i + 1}/${bodies.length}: ${body.urlList.length} URLs, HTTP ${r.status}`);
    if (r.status !== 200 && r.status !== 202) process.exitCode = 1;
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  main(process.argv.slice(2)).catch((e) => { console.error(e.message ?? e); process.exitCode = 1; });
}
