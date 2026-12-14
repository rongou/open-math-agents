# Use-case audit, entries 101–200

Date: 2026-12-10. The 100 entries added after `cursor/use-cases-batch-51-62-5a42` were checked against the catalog, `statements/`, `content/physics/problems/`, and `proofs/<id>.lean`. The original 100 entries were not edited. Cited URLs were requested with redirects followed; each returned HTTP 200. After the edits below, the file has 200 entries and 94 distinct URLs in the audited 100, all HTTP 200.

Counts: OK 75, fixed 6, replaced 19.

## Fixed

| Problem id | What changed |
| --- | --- |
| Brocard.brocard_conjecture | The verification range is primes below 2^32 ≈ 4.294×10^9, as in Visser’s abstract. The entry had copied the 2^64 bound from Andrica and Oppermann. |
| ChowlaLiouvilleConjecture.chowla_liouville_conjecture | The card now states Tao’s sum: ∑ λ(a₁n+b₁)λ(a₂n+b₂)/n over x/ω(x) < n ≤ x is o(log ω(x)). |
| shastry-sutherland-dimer-phase-boundary | The lower bound 0.5914 is the 31-site Lanczos bound, and 0.7050 is the exact 32-site upper bound, both for spin 1/2. |
| wpc-jacobi-bound-conjecture | Hero figure shortened to `≤ J`. |
| graham-haggkvist-conjecture | Hero figure shortened to `2m-regular`. |
| Erdos142.erdos_142 | Hero figure shortened to `r_k(N)`. |

## Replaced

Five ids are settled in the repository by a `proofs/<id>.lean` file with no `sorry`: Schur’s theorem for six colors (the entry described the value of S(6), which that file does not state), Smale’s seventh problem, Dixmier’s implication, a vacuous disproof of the local-Langlands formalization, and a vacuous proof of the Hilbert-twelfth formalization.

Fourteen further entries, `Irrational.irrational_e_times_pi` through `Transcendental.rlog_pi_transcendental`, used one Waldschmidt paragraph and the same sentence with the constant swapped. They were replaced by open problems whose partial theorems are in the cited paper.

| Old id | New id | Why |
| --- | --- | --- |
| wpc-schur-number-6 | NavierStokes.navier_stokes_existence_and_smoothness_periodic | The Lean statement is Schur’s existence theorem and is proved in `proofs/`. The new entry is Fefferman’s periodic problem (B). |
| wpc-smale-7-log-energy | Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3 | Proved in `proofs/`. Olson–Sagan prove the 1/3–2/3 conjecture for Boolean lattices and other families. |
| wpc-dixmier-unitarizability | BergeFulkersonConjecture.berge_fulkerson_conjecture | Proved in `proofs/`. The new entry is the six-matching formulation. |
| wpc-local-langlands | AndrewsCurtis.andrews_curtis_conjecture | `proofs/` contains a disproof of the formalization. The new entry records that some proposed Andrews–Curtis counterexamples do reduce. |
| wpc-hilbert-twelfth-problem | wp-weinstein-conjecture | `proofs/` contains a vacuous solution. Taubes’s theorem is the 3-dimensional case of the page. |
| Irrational.irrational_e_times_pi | Hilbert5.hilbert_smith_conjecture | Repeated Schanuel card. Pardon’s theorem is dimension 3. |
| Irrational.irrational_ln_pi | wp-whitehead-conjecture | Repeated card. Mikhovich proves the rational and p-adic analogs. |
| Irrational.irrational_e_to_e | wp-torsion-conjecture | Repeated card. Looper–Yap, as cited by Gao–Gu, is the function-field case. |
| Irrational.irrational_pi_to_e | wp-vojta-s-conjecture | Repeated card. Yasuda’s singular form is equivalent to the conjecture on the page. |
| Irrational.irrational_pi_to_pi | LovaszPlummerConjecture.sheehan_conjecture | Repeated card. Degree set {4} is the case Brinkmann–De Pauw do not construct. |
| Transcendental.exp_add_pi_transcendental | wp-caratheodory-conjecture | Repeated card. Rotationally symmetric surfaces are the settled class. |
| Transcendental.exp_pow_pi_sq_transcendental | wp-volume-conjecture | Repeated card. Murakami states the colored-Jones limit as the volume of the complement. |
| Transcendental.rlog_rlog_two_transcendental | BingBorsuk.bing_borsuk_conjecture | Repeated card. Dimension 3 remains open in the Halverson–Repovš survey. |
| Transcendental.pi_pow_pi_pow_pi_transcendental | wp-novikov-conjecture | Repeated card. Amenable groups and finite asymptotic dimension are the surveyed cases. |
| Transcendental.exp_mul_pi_transcendental | wp-quantum-unique-ergodicity-conjecture | Repeated card. Brooks–Lindenstrauss give positive entropy for Hecke joint eigenfunctions on congruence surfaces. |
| Transcendental.exp_exp_transcendental | wp-baum-connes-conjecture | Repeated card. Mineyev–Yu prove the conjecture for hyperbolic groups and their subgroups. |
| Transcendental.pi_pow_exp_transcendental | wp-hopf-conjecture | Repeated card. Wikipedia: dimensions 2 and 4 are known; dimension 6 and higher is open. |
| Transcendental.pi_pow_pi_transcendental | CernyConjecture.cerny_conjecture | Repeated card. Wikipedia: the conjecture is (n−1)² and the best recorded upper bound is 0.1654 n³. |
| Transcendental.rlog_pi_transcendental | opg-smooth-4-dimensional-schoenflies-problem | Repeated card. Gabai gives a pseudo-isotopy approach and does not prove the diffeomorphism on the page. |

## URL check

94 distinct URLs appear in the 100 audited entries after these edits. Each returned HTTP 200.

## Build

All three exited 0:

- `node scripts/build_data.mjs`
- `./node_modules/.bin/tsc --noEmit`
- `./node_modules/.bin/vite build`
