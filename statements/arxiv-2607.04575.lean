import Mathlib

/-!
# The threshold `μ̄(n) = (n² + n + 2)/(n + 2)` between the Strauss and Fujita exponents

Source: arXiv:2607.04575 (global existence of small data solutions to 3-D semilinear
Euler–Poisson–Darboux equations), introduction: the critical exponent
`p_crit(n, μ) = max(p_S(n + μ), p_F(n))` equals the shifted Strauss exponent `p_S(n + μ)` for
`0 < μ ≤ μ̄(n)` and the Fujita exponent `p_F(n) = 1 + 2/n` for `μ ≥ μ̄(n)`, where
`μ̄(n) = (n² + n + 2)/(n + 2)` and `p_S(z) = (z + 1 + √(z² + 10z - 7)) / (2(z - 1))`.
Credit: @yhay81

Formal version: for every natural `n ≥ 1` and real `μ > 0`,
`1 + 2/n ≤ p_S(n + μ) ↔ μ ≤ μ̄(n)`, and consequently
`max (p_S(n + μ)) (1 + 2/n)` is `p_S(n + μ)` when `μ ≤ μ̄(n)` and `1 + 2/n` when `μ̄(n) ≤ μ`.
`p_S` is given by its defining equation.

Not stated here: the blow-up and global existence results for which these exponents are
critical.
-/

namespace OMA.S_arxiv_2607_04575

/-- Comparison of the shifted Strauss exponent with the Fujita exponent. -/
theorem main : ∀ pS : ℝ → ℝ,
    (∀ z, pS z = (z + 1 + Real.sqrt (z ^ 2 + 10 * z - 7)) / (2 * (z - 1))) →
    ∀ n : ℕ, 1 ≤ n → ∀ μ : ℝ, 0 < μ →
      (1 + 2 / (n : ℝ) ≤ pS (n + μ) ↔ μ ≤ ((n : ℝ) ^ 2 + n + 2) / (n + 2)) ∧
      (μ ≤ ((n : ℝ) ^ 2 + n + 2) / (n + 2) → max (pS (n + μ)) (1 + 2 / (n : ℝ)) = pS (n + μ)) ∧
      (((n : ℝ) ^ 2 + n + 2) / (n + 2) ≤ μ → max (pS (n + μ)) (1 + 2 / (n : ℝ)) = 1 + 2 / n) := by
  sorry

end OMA.S_arxiv_2607_04575
