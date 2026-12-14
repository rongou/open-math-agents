import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Direct H² boundary regularity estimate for the 1D Dirichlet problem -u'' + μ u = f

Source: https://mathoverflow.net/questions/486812
Credit: @yhay81

The question asks for a direct, elementary proof of the `H²` boundary regularity
estimate `‖u‖_{H²} ≤ C ‖f‖_{L²}` for the Dirichlet elliptic problem `-Δu + μu = f`
(`u = 0` on `∂Ω`, `μ > 0`).

In the 1D model on `[0, L]` (`L > 0`), squaring `-u'' + μ u = f` and integrating
by parts once using the Dirichlet boundary conditions `u(0) = u(L) = 0` gives the
exact energy identity
`∫_0^L (u'')² + 2μ ∫_0^L (u')² + μ² ∫_0^L u² = ∫_0^L f²`,
which immediately yields the explicit `H²` estimate
`∫_0^L (u'')² + ∫_0^L (u')² + ∫_0^L u² ≤ (1 + 1 / (2μ) + 1 / μ²) ∫_0^L f²`.
-/

namespace OMA.S_mo_486812

open MeasureTheory

/-- Exact energy identity and explicit `H²` estimate for a `C²` Dirichlet solution of
`-u'' + μ u = f` (`μ > 0`) on `[0, L]`. -/
theorem main :
    ∀ (L μ : ℝ) (f u u' u'' : ℝ → ℝ),
      0 < L → 0 < μ →
      ContinuousOn u'' (Set.Icc 0 L) →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u (u' x) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u' (u'' x) x) →
      u 0 = 0 →
      u L = 0 →
      (∀ x ∈ Set.Icc (0 : ℝ) L, -u'' x + μ * u x = f x) →
      ((∫ x in (0 : ℝ)..L, u'' x ^ 2) + 2 * μ * (∫ x in (0 : ℝ)..L, u' x ^ 2) +
          μ ^ 2 * (∫ x in (0 : ℝ)..L, u x ^ 2) = ∫ x in (0 : ℝ)..L, f x ^ 2) ∧
      ((∫ x in (0 : ℝ)..L, u'' x ^ 2) + (∫ x in (0 : ℝ)..L, u' x ^ 2) +
          (∫ x in (0 : ℝ)..L, u x ^ 2) ≤
        (1 + 1 / (2 * μ) + 1 / μ ^ 2) * (∫ x in (0 : ℝ)..L, f x ^ 2)) := by
  sorry

end OMA.S_mo_486812
