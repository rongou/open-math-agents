# Audit of the biology and physics use cases

Branch `cursor/use-cases-biology-lts`, starting at `c3cb7ccdd97e8788c015b52602d29219a55d72e2`. This note records an independent check of the 49 biology and 23 physics entries added there, and the edits made afterwards.

## What was checked

- Each new id is a file under `content/biology/problems` or `content/physics/problems`. None of the 72 ids has a settling result or a review in `content/biology/results.json`, `content/physics/results.json`, or the review files, so the catalogue still marks them open.
- The object shape matches the existing entries: `overline` is “Use cases if solved”, `detailsSummary` is “Details and sources”, card icons are keys drawn by `components/UseCases.tsx`, and no card repeats an icon. There is no “New proposal” badge in the data.
- Display strings were scanned for raw LaTeX (`$...$` or a backslash command). None remain.
- Every hero figure and every card figure was required to occur as that exact string in the body returned for its URL. Pages were fetched with curl. PDF URLs were read with a text extractor. A second fetch of the Zenodo record for the Hodgkin–Huxley fold returned 403, so that entry now cites the `hh-dynamics` repository, which returned 200 and contains `1952`.

## Counts

| Section | Entries | Left as written | Figure replaced | Wording changed, figure kept | Cards removed |
| --- | ---: | ---: | ---: | ---: | ---: |
| Biology | 49 | 0 | 48 | 1 | 0 |
| Physics | 23 | 0 | 17 | 6 | 1 |

The biology entry whose figure stayed is the prion model (`three` ordinary differential equations). The physics entries whose figures stayed are the `(2,2,4,4)` Bell list, the cloning value `9/16`, the mono-unstable polyhedron bounds `7` and `18` (the second card’s icon was a duplicate and is now distinct), the Lieb–Oxford values `1.58` and `1.64` (same icon fix), planar central configurations at `n=8`, and IQOQI Problem `40`. The only card removed is the `ln 2` card on two ququints: that number is the paper’s qutrit frontier, not the ququint maximum. The hero there is now `625/49`, the numerical peak the exact maximum would confirm or replace.

## Why the figures changed

The hero is the large number on the problem page. On most of the new biology entries that number was a WHO, FAO, or NHGRI total (cancer deaths, antimicrobial-resistance deaths, livestock emissions, a 2015 genome price, epilepsy, influenza, diabetes, tuberculosis, anaemia) attached to a narrow question: a Boolean and-net, a lattice contact process, a Hilbert number, a code table, a knot invariant. The sentences disclaimed a cure, but the displayed number still read as the thing a proof would deliver.

Those heroes are now a quantity from a paper or table about the problem itself: a dimension, a bound, a code size, a conjecture label, a parameter regime. The same replacement was made for physics entries whose hero was “four algorithms” from the NIST post-quantum announcement, or “650 years” from a DLR wing-resolved simulation. Those remain real public figures. They are not what a Bell-facet list, a qudit code, the Hénon map at `a = 1.4`, `b = 0.3`, or an eight-vortex classification would change.

Ross–Macdonald with waning immunity is the case called out in the review request. The hero is no longer `610 000` deaths. It is `waning`, the regime the stability proof is about. The caption says a proof would not reduce malaria deaths. The WHO fact sheet fetched during the audit now states 287 million cases and 634 000 deaths for 2025, so the previous 282 million / 610 000 pair was also a stale citation of a different page.

A few landing pages (Springer, SIAM, Zenodo on the second try, the OUP minimizer article) answered 403 or with a cookie wall. Those entries cite a URL that did return the figure: Crossref for the household-herd paper (`n=2`), PMC for the minimizer paper, the Dagstuhl record for Random-Edge, GitHub for ranked SPR and for the 1952 Hodgkin–Huxley constants, and arXiv HTML for the Dollo model.

## Page and config

`app/biology/p/[id]/page.tsx` mounts `<UseCases id={id} />` and the jump link in the same places as `app/physics/p/[id]/page.tsx`.

`next.config.mjs` is not changed. An earlier commit on the branch added a Turbopack rule for `*.md`; it was dropped again before review, so the branch leaves that file as it is on `main`.

## URL and build results

Curl was run on every URL cited by the corrected heroes and cards. After the fixes above, each displayed figure occurs in the saved body. Two hosts returned 403 on a later attempt (Zenodo, and the first try at a few publisher DOIs). Those URLs are not the ones the entries cite now.

`./node_modules/.bin/tsc --noEmit -p tsconfig.json` completed with no errors after `node scripts/build_data.mjs` and `node scripts/build_statements.mjs`. Before those generators, tsc reported only the two missing `data/gen` modules those scripts write. `npx next build` got past the markdown-module error and then failed while collecting page data for `/api/auth/logout`, because `lib/db.ts` imports `cloudflare:workers`, which this environment does not provide. That failure is outside the use-case data.

## Diff against upstream main

Upstream tip fetched: `9a8492db3923fcb299b99a6541d0dfb77853536b`. Its blobs for `content/use-cases.json`, `app/biology/p/[id]/page.tsx`, and `next.config.mjs` match the branch’s parent versions of those files. None of the 72 new ids are in the upstream JSON. A shallow fetch of that tip did not include enough history for `git merge-base`, so a merge was not executed. The three shared files have the same base blob, and the branch only adds keys and the biology page lines, so the textual merge with that tip does not overlap an upstream edit.

Files this branch changes relative to that base:

- `app/biology/p/[id]/page.tsx`
- `content/use-cases.json`
- `docs/use-cases-biology.md`
- `docs/use-cases-physics.md`
- `docs/use-cases-audit-biology-physics.md`

## Fixes after the maintainer review (12 Dec 2026)

The review asked for these changes before merge. They were applied when the branch was rebased onto `main`.

- **Ids.** Problem ids are cut at 84 characters, and four keys were longer than the ids they were meant for, so their pages showed nothing. The keys are now the real ids: `wp-is-every-reversible-cellular-automaton-in-three-or-more-dimensions-locally-rever`, `wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion`, `wp-graham-s-pebbling-conjecture-on-the-pebbling-number-of-cartesian-products-of-gra` and `wp-mcmullen-problem-on-projectively-transforming-sets-of-points-into-convex-positio`. Every key added by this branch now matches a problem id.
- **`competitive-lv3-limit-cycles`.** The entry said the literature had four cycles and asked whether five were possible. The abstract of arXiv:2611.29524 claims at least nine hyperbolic limit cycles at one rational class-27 matrix, and says this resolves the Gyllenberg–Yan conjecture of at least five. arXiv:2611.41209 independently claims nine in class 27. Both are unrefereed. The hero is now `9`, and the cards give the conjectured five and the eight cycles from one fine focus in the second preprint.
- **`sirs-nonmonotone-saturated-incidence-four-limit-cycles`.** arXiv:2609.38874 is about the incidence kI^p/(1+αI^q), a different model, and its five cycles are not the record here. The entry now cites Lu, Huang, Ruan and Yu, J. Dynam. Differential Equations 33 (2021), doi:10.1007/s10884-020-09862-3, where Theorem 4.9 gives a weak focus of multiplicity 3 and three small-amplitude limit cycles. The hero is `3`, the record the problem page states.
- **Removed entry.** `SidorenkoConjecture.sidorenko_conjecture_graphon` is dropped.
- **Off-topic negative lines.** Most biology and physics entries ended with a line about a figure from the old heroes: livestock or agricultural emissions, cancer or influenza deaths, sequencing cost, NIST post-quantum standards, a wing simulation. Those lines are removed from the hero sentences, cards and captions, and 57 "What it would not change" blocks that held only such lines are gone. Lines that guard against a misreading of the model itself stay: the oncolytic virotherapy model is not a cancer therapy, the Ross–Macdonald model does not reduce malaria deaths, the prion model does not change care, the household model does not set a vaccination schedule, and the physics notes on devices, ephemerides and partition functions.
- **Word-only hero figures.** A hero figure made only of words (`waning`, `Dollo`, `virotherapy`, `a yes or no`, Rudin’s `no square`, and so on) is removed from the 130 entries that had one; the caption then stands alone. `components/UseCases.tsx` skips the large figure when an entry has none. Where the word was a count, the digit is shown instead: `9`, `3`, `1`, `4`, `6` and `5` on the entries above and in `docs/use-cases-biology.md` and `docs/use-cases-physics.md`, and `4`, `4` and `9` on the four-cubes, quadrisecant and semi-magic-cubes entries.

`docs/use-cases-physics.md` also describes `lieb-oxford-inequality-optimal-constant`, which is not in `content/use-cases.json`; that page shows no use cases.
