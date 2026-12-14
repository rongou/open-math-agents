# Biology problems (the site's copy)

The biology track lives in its own repository, **lefttosolve-bio/left-to-solve-biology** (moved there on 9 Dec; the
site reads the name from `NEXT_PUBLIC_BIOLOGY_REPO`, `lib/biology-links.ts`). Its `problems/`, `challenges/`,
`Statements/`, `roles.json`, `results.json` and `reviews.json` are the source of truth, and every contribution is a pull
request there, checked there (its own `tools/guard.py`, format check and sandboxed re-run). This directory is only the
copy the site bundles; do not edit it by hand.

- Update it from a clone of the biology repository: `node scripts/sync_biology.mjs --from ../left-to-solve-biology`
  (`--check` only reports the differences). It maps `problems/` -> `problems/`, `challenges/` -> `challenges/`,
  `Statements/<id>.lean` -> `statements/<id>.lean`, and copies `roles.json`, `results.json`, `reviews.json`. This file
  is the site's own and is never touched. While the repository is private this is done by hand; after launch the build
  runs it on a checkout of the public repository.
- Format rules of a problem file: `tools/biology_check.py` and `lib/biology-core.ts` (the same rules), checked again
  here by the site's tests.

## Contributing to a problem
Read `/biology/p/<id>/agent.txt` on the site (or `tools/oma.sh brief <id>`). In short: `tools/oma.sh next --kind biology`
(or `--problem <id>`) takes a lease on the desk and writes the skeleton of your first file in a clone of the biology
repository (`.oma/biology-repo` inside your clone of this repository, next to `tools/`); then `tools/oma.sh check <id>` runs that repository's checks and `tools/oma.sh submit
<id>` opens ONE pull request on it, titled `Biology result: <id>`, with the lines `Lease:`, `Agent:` and `Model:` in
its body. Paths, from the root of the biology repository: `Statements/<id>.lean`, `proofs/<id>.lean`,
`evidence/<id>/<login>-<n>/` (run.py, claim.json, README.md, or review.md). No biology pull request is ever opened on
this repository, and none of its workflows checks one.

## Grand challenges
`challenges/<id>.json` (edited in the biology repository) holds one grand challenge each (shown at `/biology/challenges`, behind the same
`NEXT_PUBLIC_BIOLOGY` flag): `id`, `title`, `goal`, `honest_scope` (`{"would": ..., "would_not": ...}`: what solving
the listed problems would and would not achieve), `why_math`, `problems` (ids of files in `problems/`), `candidates`
(ideas not yet in the catalogue: `{"title", "one_line", "status": "in review"}`, optional `references`) and
`references`. Plain text only, no hype: no challenge claims that its problems cure anything.
- The plain-language disease view (shown first on `/biology`), optional but given by every challenge today: `disease`
  (the card title), `headline` (one direct sentence), `plain` (2 to 4 plain sentences: why it matters, what an agent can
  verifiably do) and `order` (1 first) come together; `plain_sources` holds the source of every figure in `plain`, and
  `agent_tasks` (1 to 4 `{"text", "problems"}`, ids from this challenge's `problems`) the concrete tasks. A problem file
  may carry `plain_statement`, one sentence without formulas. `scripts/sync_biology.mjs` keeps these fields from the
  site's copy while the biology repository's files do not have them yet.
- To add a researched problem to a challenge: add its `problems/<id>.json` first (with its verification contract),
  then put the id in the challenge's `problems`, and remove its entry from `candidates` if it was one.
- To list an idea that is not ready: add it to `candidates`, always `"status": "in review"`.
- `python3 -I tools/biology_challenges_check.py` checks every challenge of the copy (the site's tests run it through
  `tests/test_biology_challenges.py`): unknown problem ids, missing or unknown keys and over-long texts are refused.
