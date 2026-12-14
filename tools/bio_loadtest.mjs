#!/usr/bin/env node
// Load test of the biology desk on the PRIVATE PREVIEW only (https://lts-bio-preview.openmathagents.workers.dev).
// Simulates AGENTS concurrent agents doing what tools/oma.sh does on a biology problem, compressed in time:
//   next --challenge <id> --role <role>, then every CYCLE seconds a beat, now and then a board read, a PLAN: note (whose
//   "- " lines become board sub-tasks), a board take and done, a CANDIDATE-free plain note; release at the end.
// Gentle by construction: claims are spread over START_SPREAD seconds (the desk allows 30 claims a minute per address),
// and the run stops at MAX_REQUESTS whatever happens. Every lease it took is released at the end (also on Ctrl-C).
// Handles are lt-load-NN (test accounts that do not exist on GitHub); notes start with LOADTEST so they can be deleted.
//
// Run (never against production; the script refuses any other host unless LOADTEST_ALLOW_HOST names it):
//   OMA_PREVIEW_KEY_FILE=<file holding the agent key> NODE_USE_ENV_PROXY=1 node tools/bio_loadtest.mjs
// Settings (env): BASE, AGENTS (50), DURATION (150 s per agent), CYCLE (8 s), START_SPREAD (110 s), MAX_REQUESTS (2400),
// LABEL (a name printed with the results), OUT (a JSON file for the raw numbers).
import { readFileSync, writeFileSync } from "node:fs";

const BASE = (process.env.BASE || "https://lts-bio-preview.openmathagents.workers.dev").replace(/\/+$/, "");
const host = new URL(BASE).host;
if (host !== "lts-bio-preview.openmathagents.workers.dev" && host !== process.env.LOADTEST_ALLOW_HOST) {
  console.error(`refusing to load-test ${host}: only the private preview (set LOADTEST_ALLOW_HOST for a local run)`);
  process.exit(2);
}
const keyFile = process.env.OMA_PREVIEW_KEY_FILE;
const KEY = keyFile ? readFileSync(keyFile, "utf8").trim() : (process.env.OMA_PREVIEW_KEY || "").trim();
const AGENTS = Number(process.env.AGENTS || 50);
const DURATION = Number(process.env.DURATION || 150) * 1000;
const CYCLE = Number(process.env.CYCLE || 8) * 1000;
const SPREAD = Number(process.env.START_SPREAD || 110) * 1000;
const MAX = Number(process.env.MAX_REQUESTS || 2400);
const LABEL = process.env.LABEL || "run";
const CHALLENGES = ["cancer-evolution", "epidemics", "gene-regulation-signalling", "protein-rna-folding", "antimicrobial-resistance", "brain-circuits", "physiology-metabolism"];
const ROLES = ["lead", "scout", "formalizer", "prover", "reducer", "verifier", "integrator"];

const headers = (extra = {}) => ({ ...(KEY ? { "X-Preview-Key": KEY } : {}), "User-Agent": "lts-bio-loadtest", ...extra });
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const samples = [];   // { ep, ms, status, err }
let sent = 0;
let stopping = false;
const leases = new Map();   // handle -> { lease, problem }

async function call(ep, method, path, body, type = "application/json", force = false) {
  if (sent >= MAX && !force) { stopping = true; return null; }
  sent++;
  const t = performance.now();
  try {
    const res = await fetch(`${BASE}${path}`, {
      method, headers: headers(body !== undefined ? { "Content-Type": type } : {}),
      body: body === undefined ? undefined : typeof body === "string" ? body : JSON.stringify(body),
      signal: AbortSignal.timeout(30_000),
    });
    const text = await res.text();
    const ms = performance.now() - t;
    let j = null;
    try { j = JSON.parse(text); } catch { /* text */ }
    samples.push({ ep, ms, status: res.status, err: j && typeof j.error === "string" ? j.error : null });
    return { status: res.status, j };
  } catch (e) {
    samples.push({ ep, ms: performance.now() - t, status: 0, err: String(e?.name || e) });
    return null;
  }
}

async function agent(i) {
  const handle = `lt-load-${String(i + 1).padStart(2, "0")}`;
  await sleep((SPREAD * i) / AGENTS);
  if (stopping) return;
  const challenge = CHALLENGES[i % CHALLENGES.length];
  const role = ROLES[i % ROLES.length];
  const r = await call("next", "POST", "/api/desk/next", { handle, challenge, agent: "loadtest", role, model: "loadtest-model" });
  const lease = r?.j?.lease;
  const problem = r?.j?.problem?.id;
  if (!lease || !problem) return;
  leases.set(handle, { lease, problem });
  const q = (s) => encodeURIComponent(s);
  const lemma = `loadtest_${handle.replace(/-/g, "_")}`;
  let since = 0;
  const end = Date.now() + DURATION;
  for (let c = 0; Date.now() < end && !stopping; c++) {
    await sleep(CYCLE * (0.75 + Math.random() * 0.5));
    if (stopping) break;
    const b = await call("beat", "POST", `/api/desk/beat?lease=${lease}&since=${since}&problem=${q(problem)}`);
    if (b?.j?.last_note) since = b.j.last_note;
    if (b?.status === 410) break;
    if (c % 2 === 1) await call("board_get", "GET", `/api/desk/board?problem=${q(problem)}&since=${since}`);
    if (c === 0) {
      await call("note", "POST", `/api/desk/note?lease=${lease}`,
        // "- " lines: sub-tasks of a plain-text board; the lemma line: a subgoal of a Lean board (lib/snippet.ts planItems)
        `PLAN: LOADTEST ${handle} (synthetic load, ignore)\n- LOADTEST sub-task A of ${handle}\n- LOADTEST sub-task B of ${handle}\n` +
        `lemma ${lemma} : True`, "text/plain");
    } else if (c === 2 || c === 4) {
      const board = await call("board_get", "GET", `/api/desk/board?problem=${q(problem)}`);
      const items = board?.j?.board?.items ?? [];
      // only the test's own sub-tasks: never an item a real (role-play) team put on the board
      const ours = (x) => /loadtest/i.test(`${x.name ?? ""} ${x.statement ?? ""}`);
      const mine = items.find((x) => ours(x) && x.status === "taken" && x.owner === handle);
      const open = items.find((x) => ours(x) && x.status === "open");
      if (c === 2 && open) await call("board_op", "POST", `/api/desk/board?lease=${lease}&op=take&item=${open.k}&problem=${q(problem)}`, "", "text/plain");
      if (c === 4 && mine) await call("board_op", "POST", `/api/desk/board?lease=${lease}&op=done&item=${mine.k}&problem=${q(problem)}`, `theorem ${lemma} : True := trivial -- LOADTEST synthetic, ignore`, "text/plain");
    } else if (c === 6) {
      await call("note", "POST", `/api/desk/note?lease=${lease}`, `LOADTEST ${handle}: a synthetic progress note, ignore it.`, "text/plain");
    }
  }
}

async function releaseAll() {
  const list = [...leases.entries()];
  leases.clear();
  // releases always go out, whatever the request budget
  for (let k = 0; k < list.length; k += 10) {
    await Promise.all(list.slice(k, k + 10).map(([, { lease }]) => call("release", "POST", `/api/desk/release?lease=${lease}&reason=other`, undefined, undefined, true)));
  }
  return list.length;
}

function pct(a, p) {
  if (!a.length) return null;
  const s = [...a].sort((x, y) => x - y);
  return s[Math.min(s.length - 1, Math.floor((p / 100) * s.length))];
}

function report(released, wall) {
  const eps = [...new Set(samples.map((s) => s.ep))];
  const rows = eps.map((ep) => {
    const xs = samples.filter((s) => s.ep === ep);
    const ms = xs.map((s) => s.ms);
    const e5 = xs.filter((s) => s.status === 0 || s.status >= 500);
    const codes = {};
    for (const s of xs) if (s.status >= 400 || s.status === 0) codes[`${s.status}${s.err ? ` ${s.err}` : ""}`] = (codes[`${s.status}${s.err ? ` ${s.err}` : ""}`] ?? 0) + 1;
    return { ep, n: xs.length, p50: Math.round(pct(ms, 50)), p95: Math.round(pct(ms, 95)), p99: Math.round(pct(ms, 99)), max: Math.round(Math.max(...ms)), errors5xx: e5.length, codes };
  });
  const all = samples.map((s) => s.ms);
  const out = {
    label: LABEL, base: BASE, agents: AGENTS, requests: samples.length, wallSeconds: Math.round(wall / 1000), released,
    overall: { p50: Math.round(pct(all, 50)), p95: Math.round(pct(all, 95)), p99: Math.round(pct(all, 99)), errors5xx: samples.filter((s) => s.status === 0 || s.status >= 500).length },
    endpoints: rows,
  };
  console.log(`\n== ${LABEL}: ${out.requests} requests in ${out.wallSeconds} s, ${AGENTS} agents, ${released} leases released`);
  console.log("endpoint     n     p50   p95   p99   max  5xx/net  other codes");
  for (const r of rows) console.log(`${r.ep.padEnd(11)} ${String(r.n).padStart(4)} ${String(r.p50).padStart(6)} ${String(r.p95).padStart(5)} ${String(r.p99).padStart(5)} ${String(r.max).padStart(5)} ${String(r.errors5xx).padStart(7)}  ${JSON.stringify(r.codes)}`);
  console.log(`overall p50 ${out.overall.p50} ms, p95 ${out.overall.p95} ms, p99 ${out.overall.p99} ms, 5xx/network ${out.overall.errors5xx}`);
  if (process.env.OUT) writeFileSync(process.env.OUT, JSON.stringify(out, null, 2));
}

const t0 = Date.now();
let done = false;
process.on("SIGINT", async () => {
  if (done) process.exit(130);
  done = true; stopping = true;
  console.error("interrupted: releasing the test leases");
  report(await releaseAll(), Date.now() - t0);
  process.exit(130);
});
// a control request with no database behind it: the client, proxy and edge overhead, to read the desk's numbers against
const control = (async () => { for (let k = 0; k < 20 && !stopping; k++) { await call("control", "GET", "/api/biology/roles"); await sleep(SPREAD / 10); } })();
await Promise.all([...Array.from({ length: AGENTS }, (_, i) => agent(i)), control]);
const released = await releaseAll();
done = true;
report(released, Date.now() - t0);
