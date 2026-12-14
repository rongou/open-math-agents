import Mathlib

/-!
# Leftover rectangles when stacking unit-area rectangles in a semicircle
Source: https://mathoverflow.net/questions/447970

A semicircle of area `n` has radius `R` with `R^2 = c = 2n/pi`.  The asker packs area-one rectangles
in a stack symmetric about the vertical axis, each rectangle having its two upper vertices on the arc.
`xs c k` is the sequence `alpha_k` of the question (the abscissa of the upper right vertex of the
`k`-th rectangle from the bottom): `alpha_0 = R`, and `alpha_{k+1}` is the largest positive root of
`2x(sqrt(c - x^2) - sqrt(c - alpha_k^2)) = 1`.  `packed c` is the number of terms of the sequence
that exist (the process stops at the first stage with no root).  The number of leftover rectangles is
`f(n) = n - packed (2n/pi)`.

The asker asks for an exact or asymptotic expression for `f(n)` (guessing `f(n) ~ n^theta`).
The claim below: `f(n)` is of order `log n`, i.e. there are constants `0 < c1, c2` such that
`c1 log n <= f(n) <= c2 log n` for all large `n`.
-/

namespace OMA.S_mo_447970

/-- The sequence `alpha_k` of the question, for a semicircle of radius `sqrt c`. -/
noncomputable def xs (c : ℝ) : ℕ → ℝ
  | 0 => Real.sqrt c
  | k + 1 => sSup {x : ℝ | 0 < x ∧
      2 * x * (Real.sqrt (c - x ^ 2) - Real.sqrt (c - xs c k ^ 2)) = 1}

/-- Number of rectangles packed: the number of terms `alpha_1, alpha_2, ...` that exist. -/
noncomputable def packed (c : ℝ) : ℕ :=
  sSup {k : ℕ | ∀ j < k, ∃ x : ℝ, 0 < x ∧
      2 * x * (Real.sqrt (c - x ^ 2) - Real.sqrt (c - xs c j ^ 2)) = 1}

theorem main : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c₁ * Real.log n ≤ (n : ℝ) - packed (2 * n / Real.pi) ∧
    (n : ℝ) - packed (2 * n / Real.pi) ≤ c₂ * Real.log n := by
  sorry

end OMA.S_mo_447970
