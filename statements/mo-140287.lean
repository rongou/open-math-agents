import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Unique strict global minimum of a strictly convex differentiable function

Source: https://mathoverflow.net/questions/140287 (question body).
The question considers a strictly convex function `h : ℝ → ℝ` satisfying `h(0) = h'(0) = 0`
defining a convex curve `η = h(ξ)` in the plane. We formalize the fundamental geometric property
of such functions: if `h : ℝ → ℝ` is strictly convex on `Set.univ` (`StrictConvexOn ℝ Set.univ h`),
differentiable at `0` with derivative `0` (`HasDerivAt h 0 0`), and satisfies `h 0 = 0`, then
`h x > 0` for every `x ≠ 0` (so `0` is the unique strict global minimum of `h`).
Credit: @yhay81

Not stated here: `L^p`-boundedness of the Fourier multiplier with principal-value singularity
`v.p. Φ(ξ, η) / (sign(η - h(ξ)) |η - h(ξ)|^δ)` along the curve `η = h(ξ)`.
-/

namespace OMA.S_mo_140287

theorem main :
    ∀ h : ℝ → ℝ,
      StrictConvexOn ℝ Set.univ h →
      HasDerivAt h 0 0 →
      h 0 = 0 →
      ∀ x : ℝ, x ≠ 0 → 0 < h x := by
  sorry

end OMA.S_mo_140287
