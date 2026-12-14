import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv

/-!
# Basic convexity and growth properties of Young functions

Source: https://mathoverflow.net/questions/424663 (question body, opening sentence).
Credit: @yhay81

The question begins with a Young function `Ψ(t) = ∫₀ᵗ ψ(s) ds`. For any continuous
nondecreasing function `ψ : ℝ → ℝ` with `ψ(0) = 0`, the integral `Ψ(t) = ∫ s in (0 : ℝ)..t, ψ s`
is nonnegative, nondecreasing, and convex on `[0, ∞)`, and satisfies `Ψ(t) ≤ t * ψ(t)` for
all `t ≥ 0`.

Not stated here: the open question on whether the Lorentz-Shimogaki / Orlicz-space
integrability condition (1) holds for the specific piecewise `ψ` and `Φ(t) = ∫₀ᵗ log(1+s) ds`.
-/

namespace OMA.S_mo_424663

theorem main :
    ∀ (ψ : ℝ → ℝ),
      Continuous ψ →
      Monotone ψ →
      ψ 0 = 0 →
      let Ψ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ψ s
      (∀ t : ℝ, 0 ≤ t → 0 ≤ Ψ t) ∧
      MonotoneOn Ψ (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) Ψ ∧
      (∀ t : ℝ, 0 ≤ t → Ψ t ≤ t * ψ t) := by
  sorry

end OMA.S_mo_424663
