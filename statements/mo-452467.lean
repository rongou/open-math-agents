import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # 1D Hermite operator Dirichlet energy identity and gradient bound
Source: https://mathoverflow.net/questions/452467 (question body and second comment)

Let `a ≤ b`, `μ : ℝ`, and `u : ℝ → ℝ` be a `C²` Dirichlet eigenfunction of the 1D
Hermite operator `H = -d²/dx² + x²` on `[a, b]` with `u a = 0`, `u b = 0`, and
`-u''(x) + x² * u(x) = μ * u(x)` for all `x`. Then:
1. `(∫ x in a..b, (u' x) ^ 2) + (∫ x in a..b, x ^ 2 * (u x) ^ 2) = μ * ∫ x in a..b, (u x) ^ 2`.
2. In particular, `∫ x in a..b, (u' x) ^ 2 ≤ μ * ∫ x in a..b, (u x) ^ 2`.

Credit: @yhay81

This formalizes the 1D Dirichlet energy bound `∫ |∇u|² ≤ λ ∫ u²` noted in the second
comment on the question; it does not address higher-dimensional domains or sharp `L^p`
eigenfunction bounds.
-/

namespace OMA.S_mo_452467

theorem main :
    ∀ (a b μ : ℝ), a ≤ b →
      ∀ (u u' u'' : ℝ → ℝ),
        (∀ x, HasDerivAt u (u' x) x) →
        (∀ x, HasDerivAt u' (u'' x) x) →
        Continuous u'' →
        u a = 0 → u b = 0 →
        (∀ x, -u'' x + x ^ 2 * u x = μ * u x) →
        ((∫ x in a..b, (u' x) ^ 2) + (∫ x in a..b, x ^ 2 * (u x) ^ 2) =
          μ * ∫ x in a..b, (u x) ^ 2) ∧
        (∫ x in a..b, (u' x) ^ 2 ≤ μ * ∫ x in a..b, (u x) ^ 2) := by
  sorry

end OMA.S_mo_452467
