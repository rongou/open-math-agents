# Use-case audit, entries 201–300

Date: 2026-12-11. Branch `cursor/use-cases-201-300-fcc7`, starting at `2a23d1f2fbd11423ea3b3820d2620a4256d2a481`. Entries 1–200 were not edited. Each of the 100 entries was checked against the problem statement and the cited page. After the edits the file still has 300 entries.

Counts: OK 68, corrected 18, replaced 14.

## Corrected

| Problem id | What changed |
| --- | --- |
| CongruentNumber.Tunnell_odd_converse | Wikipedia records that Tunnell’s count relies on BSD. The card now says the page asks for that sufficient direction with no appeal to BSD. |
| GaussCircleProblem.error_isBigO | The conjecture on Wikipedia is \(O(r^{1/2+\varepsilon})\) for every \(\varepsilon>0\), the same statement as this page’s \(O(r^{1/2+o(1)})\), which arXiv:2305.03549 attributes to Hardy. Huxley’s proved exponent is \(131/208\). The old card cited only the arXiv and did not separate the proved exponent from the conjecture. |
| ErdosMoser.erdos_moser_conjecture | The equation is \(1^k+\cdots+(m-1)^k=m^k\), not a sum through \(m\). Any other solution has \(m>10^{10^9}\). |
| HardyLittlewood.second_hardy_littlewood_conjecture | The inequality is incompatible with the prime-tuples conjecture. The first expected failure is beyond \(1.5\times 10^{174}\). |
| RamseyNumbers.ramsey_number_six_six | The table on the Ramsey theorem page lists \(R(6,6)\) as 102–160. The catalog comment still says 165. |
| Bloch.blochConstant_exact_value | The conjectured value is the Ahlfors–Grunsky upper bound, about 0.4719. |
| Bloch.landauConstant_exact_value | The sharpness conjecture is Ahlfors–Grunsky’s, for \(\Gamma(1/3)\Gamma(5/6)/\Gamma(1/6)\), about 0.5433. The old card attributed that belief to Rademacher. |
| AgrawalConjecture.agrawal_conjecture | A true conjecture would drop AKS from \(\tilde O(\log^6 n)\) to \(\tilde O(\log^3 n)\). |
| opg-kneser-poulsen-conjecture | The Garden states the conjecture for unit balls, with distances non-decreasing. The old card had the reversed monotonicity and omitted “unit”. The planar case is Bezdek–Connelly, 2003. |
| wpc-smale-6-central-configurations | Wikipedia’s partial result is Albouy–Kaloshin for almost all five-body masses, not a finished four-body case presented as the known range. |
| standard-map-no-invariant-circles-above-greene-threshold | The cited paper proves invariant curves up to \(\varepsilon=0.9716\). The card now asks only about parameters above that proved range. |
| quantum-zhang-yeung-inequality-von-neumann-entropy | arXiv:1107.0624 extends other constrained inequalities. The source is now arXiv:2612.06097, which violates Zhang–Yeung only after conditioning on an extra qubit. |
| centered-cocircular-central-configurations-seven-bodies | arXiv:1305.3191 does not state the seven-body question. The source is now arXiv:2211.14820, which proves uniqueness for the Newtonian problem when \(n\le 6\). |
| WeighingMatrix.weighing_matrix_conjecture | Wikipedia’s conjecture for order a multiple of 4 is existence for every weight \(w<n\), not \(w\le n\). Weight \(n\) is Hadamard’s conjecture. |
| opg-c-r-stability-conjecture | The Garden’s conjecture is that structural stability implies hyperbolicity. Mañé proved the \(C^1\) case. The old card cited a Wikipedia page that does not state this. |
| opg-closing-lemma-for-diffeomorphism-dynamical-systems | Same mismatch. Pugh proved \(C^1\); the Garden leaves every smoother class open. |
| opg-which-homology-3-spheres-bound-homology-4-balls | The Garden asks for a computable invariant for rational homology spheres, and records that the Poincaré sphere does not bound because its Rokhlin invariant is nontrivial. |
| opg-what-is-the-homotopy-type-of-the-group-of-diffeomorphisms-of-the-4-sphere | The Garden still lists connectivity of \(\mathrm{Diff}(S^4)\) as unknown. Hatcher settled \(S^3\). |

## Replaced

| Old id | New id | Why |
| --- | --- | --- |
| LychrelNumbers.no_lychrel_numbers_base10 | Mandelbrot.density_of_hyperbolicity | Recreational. A first draft used the Riemann hypothesis; `status_overrides.json` marks that hypothesis solved (Lean FRO, 21 Nov 2026), so the slot is the density of hyperbolic components in the Mandelbrot set. |
| JugglerConjecture.juggler_conjecture | InvariantSubspaceProblem.Invariant_subspace_problem | Recreational. Lindelöf’s hypothesis was the first replacement and is a consequence of the solved Riemann hypothesis, so the slot is the Hilbert-space invariant-subspace problem. Enflo’s counterexample is on a Banach space. |
| Taxicab.taxicab_for_5_2_2 | MeynielConjecture.meyniel_conjecture | A single unknown taxicab number. Meyniel’s conjecture is \(O(\sqrt n)\) cops, and projective planes show the order is sharp. |
| QuasiperfectNumbers.exists_quasiperfect | wp-rota-s-basis-conjecture | A near-duplicate of the odd-perfect page already in the file. |
| AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two | Erdos242.erdos_242 | Another divisor-sum variant. Barnette’s conjecture was tried here and dropped: `proofs/wp-barnette-s-conjecture.lean` has no `sorry`. The slot is the Erdős–Straus equation \(4/n=1/x+1/y+1/z\). |
| DescartesNumber.descartes_number_unique | wp-erdos-faber-lovasz-conjecture-on-coloring-unions-of-cliques | A spoof-perfect number. The large-\(k\) case of Erdős–Faber–Lovász is a theorem; every \(k\) is this page. |
| FortuneConjecture.fortune_conjecture | ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii | Recreational primality. Kakeya was the first replacement and is `claimed` in `status_overrides.json`. The slot is the exact Artin density: Wikipedia gives \((20/19)C\) for the base 5. |
| Lemoine.lemoine_conjecture | Arxiv.math.0110202.banach_mazur_rotation_problem | A weak Goldbach variant. The 2002 paper proves one case of the rotation problem and leaves the general question. |
| EuclidNumbers.infinite_prime_euclid_numbers | Singmaster.singmaster | The cited Wikipedia page defines Euclid numbers as primorials plus one, not the recurrence on this page. Singmaster’s conjecture is \(N(a)=O(1)\), against a proved bound \(O(\log a/\log\log a)\). |
| SnakeInBox.snake_dim_nine | wp-every-bridgeless-graph-has-a-nowhere-zero-5-flow | The length of one snake. Seymour’s theorem is a 6-flow; Tutte’s conjecture is a 5-flow, listed as unsolved as of 2026. |
| wpc-vp-vs-vnp | wp-leopoldt-s-conjecture | `status_overrides.json` marks VP versus VNP as claimed. Leopoldt’s conjecture is that the \(p\)-adic regulator does not vanish. |
| wp-sunflower-conjecture | wp-de-polignac-s-conjecture | The card called the Alweiss–Lovett–Wu–Zhang bound a polynomial improvement; it is \((O(r\log k))^k\). The same Wikipedia page also says a proof was claimed in November 2026. Polignac’s conjecture is every even prime gap. The lead records Maynard’s bound of 600 for some gap, and no single even gap is settled. |
| classical-henon-map-attracting-periodic-orbit | Kaplansky.idempotent_conjecture | The Hénon Wikipedia page says the classical map is chaotic and does not state the sink question. The Galias–Tucker DOI returned HTTP 403 to this client, so it was not used unread. Kaplansky’s idempotent conjecture is open on its page; Gardam disproved the unit conjecture, which is a different statement. |
| ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture | Erdos89.erdos_89 | Wikipedia’s Butson page conjectures \(H(p, mp)\) for prime \(p\ge 3\), and real Hadamard matrices for multiples of 4. It does not state this page’s conjecture \(H(4, 2m)\). The slot is Erdős’s distinct-distances conjecture, \(g(n)=\Theta(n/\sqrt{\log n})\), with his $500 prize. Guth and Katz (2015) hold the best bound on that page. An Erdős–Szekeres card was drafted and dropped: that conjecture is already `opg-erdos-szekeres-conjecture` in entries 1–200. |

Kept, and not in the tables above: the Goormaghtigh and Feit–Thompson prime entries. Their Wikipedia pages state the claims (only 31 and 8191; the divisibility fails for every pair of distinct primes). They are narrower than the replacements, and they were left in place.

## URL check

98 distinct URLs appear in the 100 audited entries after these edits. Each returned HTTP 200 with redirects followed. No bot-block exception remains in the file. The Hénon DOI `10.1063/1.4913945` returned 403 and was dropped with the entry.

## Build

All three exited 0:

- `node scripts/build_data.mjs`
- `./node_modules/.bin/tsc --noEmit`
- `./node_modules/.bin/vite build`
