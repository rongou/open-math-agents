import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Probability interpretation of Sturm-Liouville eigenvalue problem

Source: https://mathoverflow.net/questions/80631 (question body: the Ornstein-Uhlenbeck
Sturm-Liouville eigenvalue problem `u'' - x u' = -λ u` on `[0, 1]` with Dirichlet boundary
conditions `u(0) = u(1) = 0`).
Credit: @yhay81

Using the integrating factor `exp(-x² / 2)`, the equation is in self-adjoint Sturm-Liouville form
`(exp(-x² / 2) u')' = -λ exp(-x² / 2) u`. We state that for any `C²` function `u` on `[0, 1]`
(given by `u, u', u'' : ℝ → ℝ` with `HasDerivAt u (u' x) x`, `HasDerivAt u' (u'' x) x` on
`[0, 1]` and `ContinuousOn u'' (Set.Icc 0 1)`) satisfying `u 0 = 0`, `u 1 = 0`, `∃ x ∈ Icc 0 1,
u x ≠ 0`, and `u'' x - x * u' x = -λ * u x` for all `x ∈ Icc 0 1`:
1. `∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2 / 2) * (u' x) ^ 2 = λ * ∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2 / 2) * (u x) ^ 2`,
2. `0 < λ`.

Not stated here: the Feynman-Kac / first-passage-time probabilistic interpretation of the
eigenvalues in the question body.
-/

namespace OMA.S_mo_80631

theorem main :
    ∀ (u u' u'' : ℝ → ℝ) (lam : ℝ),
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' x) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u' (u'' x) x) →
      ContinuousOn u'' (Set.Icc (0 : ℝ) 1) →
      u 0 = 0 →
      u 1 = 0 →
      (∃ x ∈ Set.Icc (0 : ℝ) 1, u x ≠ 0) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, u'' x - x * u' x = -lam * u x) →
      (∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2 / 2) * (u' x) ^ 2) =
        lam * (∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2 / 2) * (u x) ^ 2) ∧
      0 < lam := by
  sorry

end OMA.S_mo_80631
