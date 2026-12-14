import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Disproof of geodesic parallel / Gauss-Bonnet violation on the Beltrami pseudosphere

Source: https://mathoverflow.net/questions/306825
Credit: @yhay81

The question claims a violation of the Gauss-Bonnet theorem on the `K = -1`
pseudosphere by treating a parallel circle as a geodesic (`k_g = 0`) because
Clairaut's product `r sin ψ` is constant along it, and asks (comment 6) to
point out where the error is.

For the Beltrami pseudosphere of revolution with unit-speed meridian
`r(u) = exp(-u)` (`r'(u)² + z'(u)² = 1` for `u ≥ 0`), the Gaussian curvature
is `K(u) = -r''(u) / r(u) = -1`, while the geodesic curvature of the parallel
circle at `u` is `k_g(u) = -r'(u) / r(u) = 1 ≠ 0`. Thus no parallel circle
is a geodesic (Clairaut's relation is necessary, not sufficient, for parallels,
which are geodesics only when `r'(u) = 0`), and the omitted geodesic curvature
integral `∫ k_g ds = θ` cancels `-Area = -θ` in Gauss-Bonnet.

We formalize the claim that the `K = -1` Beltrami pseudosphere meridian
`r(u) = exp(-u)` has a geodesic parallel (`k_g(u₀) = 0`) and disprove it via
`OMA.disproof`.
-/

namespace OMA.S_mo_306825

/-- Unit-speed meridian radius profile `r(u) = exp(-u)` of the `K = -1` Beltrami pseudosphere. -/
noncomputable def pseudosphereRadius (u : ℝ) : ℝ :=
  Real.exp (-u)

/-- Gaussian curvature `K(u) = -r''(u) / r(u)` of a surface of revolution with unit-speed meridian. -/
noncomputable def gaussianCurvature (r : ℝ → ℝ) (u : ℝ) : ℝ :=
  -deriv (deriv r) u / r u

/-- Geodesic curvature `k_g(u) = -r'(u) / r(u)` of the parallel circle at meridian parameter `u`. -/
noncomputable def parallelGeodesicCurvature (r : ℝ → ℝ) (u : ℝ) : ℝ :=
  -deriv r u / r u

theorem main :
    ∃ u₀ : ℝ,
      gaussianCurvature pseudosphereRadius u₀ = -1 ∧
      parallelGeodesicCurvature pseudosphereRadius u₀ = 0 := by
  sorry

end OMA.S_mo_306825
