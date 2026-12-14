import Mathlib

/-!
# Signed sine sums for small polygons with 2^s sides: the fourfold recursion and the product bound

Source: https://arxiv.org/abs/2108.13284, Proposition 3.1 and the product bound derived from it
at the start of the proof of Proposition 3.2 (Fei Xue, Yanlu Lian, Jun Wang and Yuqin Zhang,
"A note on the maximal perimeter and maximal width of a convex small polygon")

For n = 2^s the paper builds convex small n-gons D_n whose perimeter and width are governed by
the quantity M_n, the least absolute value of a signed sum of the n/4 numbers
sin((2k+1)π/n), 0 ≤ k < n/4, over all choices of signs. Proposition 3.1 says that for
n = 2^s ≥ 4 one has M_{4n} ≤ M_n · 4 sin(π/(4n)) sin(π/(2n)). Starting from n = 4 and n = 8
this gives M_{2^s} ≤ 2^{s-2} · sin(π/2) sin(π/4) ⋯ sin(π/2^s) for every s ≥ 2, which is the
bound the paper feeds into Proposition 3.2.

Modelling notes. A sign vector is a function from `Fin (n / 4)` to the units of ℤ, and `M n`
is the minimum over the finite set of all of them. The main theorem is the conjunction of
Proposition 3.1 and the product bound. The later closed form in Proposition 3.2 with real
exponents is not stated. The paper's open problem, the exact maximal perimeter and maximal
width of a convex small polygon with 2^s sides for s ≥ 4, is not what is stated here: these
are proved estimates on the construction D_n.
-/

namespace OMA.S_arxiv_2108_13284

/-- The quantity M_n of the paper: the minimum over all sign vectors b in {1, -1}^(n/4) of
the absolute value of the sum of b_k sin((2k+1)π/n) for 0 ≤ k < n/4. -/
noncomputable def M (n : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun b : Fin (n / 4) → ℤˣ =>
    |∑ k : Fin (n / 4), ((b k : ℤ) : ℝ) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi / n)|

theorem main :
    (∀ s : ℕ, 2 ≤ s →
      M (4 * 2 ^ s) ≤
        M (2 ^ s) * (4 * Real.sin (Real.pi / (4 * 2 ^ s)) * Real.sin (Real.pi / (2 * 2 ^ s)))) ∧
    (∀ s : ℕ, 2 ≤ s →
      M (2 ^ s) ≤ 2 ^ (s - 2) * ∏ k ∈ Finset.Icc 1 s, Real.sin (Real.pi / 2 ^ k)) := by
  sorry

end OMA.S_arxiv_2108_13284
