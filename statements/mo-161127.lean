import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Equidistant parallel closed geodesics on a surface of revolution with non-vanishing curvature

Source: https://mathoverflow.net/questions/161127
Credit: @yhay81

Addressing Q2 of the question ("Under what conditions is an equidistant curve `γ^+(δ)` from
a simple closed geodesic `γ` again a geodesic?"), the accepted answer observes via
Gauss-Bonnet that the total Gaussian curvature in the strip between `γ` and `γ^+(δ)` must
vanish, but the Gaussian curvature `K` need not vanish identically.

On the explicit surface of revolution `(x, r(x) cos θ, r(x) sin θ)` with profile
`r(x) = 2 + cos x` (`r'(x) = -sin x`, `r''(x) = -cos x`):
1. `r(x) ≥ 1 > 0` for all `x : ℝ`.
2. The geodesic curvature `κ_g(x) = |r'(x)| / (r(x) √(1 + r'(x)^2))` vanishes at `x = 0` and
   `x = π`, so the parallel circles `x = 0` and `x = π` are equidistant closed geodesics.
3. The Gaussian curvature `K(x) = -r''(x) / (r(x) (1 + r'(x)^2)^2)` is strictly positive on
   `(0, π/2)` and strictly negative on `(π/2, π)` (non-vanishing), yet its Gauss-Bonnet
   surface integral over `[0, π]` vanishes identically:
   `∫ x in 0..π, K(x) * (2 π r(x) √(1 + r'(x)^2)) = 0`.
-/

namespace OMA.S_mo_161127

/-- On the surface of revolution `r(x) = 2 + cos x`, the parallel circles `x = 0` and `x = π`
have zero geodesic curvature, the Gaussian curvature `K(x)` is non-vanishing on `(0, π/2)`
and `(π/2, π)`, and the total Gauss-Bonnet integral over `[0, π]` is `0`. -/
theorem main :
    let r : ℝ → ℝ := fun x => 2 + Real.cos x
    let r' : ℝ → ℝ := fun x => -Real.sin x
    let r'' : ℝ → ℝ := fun x => -Real.cos x
    let κ_g : ℝ → ℝ := fun x => |r' x| / (r x * Real.sqrt (1 + (r' x) ^ 2))
    let K : ℝ → ℝ := fun x => -r'' x / (r x * (1 + (r' x) ^ 2) ^ 2)
    (∀ x : ℝ, 1 ≤ r x) ∧
    κ_g 0 = 0 ∧
    κ_g Real.pi = 0 ∧
    (∀ x : ℝ, 0 < x → x < Real.pi / 2 → 0 < K x) ∧
    (∀ x : ℝ, Real.pi / 2 < x → x < Real.pi → K x < 0) ∧
    (∫ x in (0 : ℝ)..Real.pi, K x * (2 * Real.pi * r x * Real.sqrt (1 + (r' x) ^ 2)) = 0) := by
  sorry

end OMA.S_mo_161127
