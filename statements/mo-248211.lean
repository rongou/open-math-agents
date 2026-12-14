import Mathlib

/-!
# Improved Hardy Inequality when orthogonal to radial functions?

Source: https://mathoverflow.net/questions/248211
Credit: @Eloitor

The question asks for the admissible exponents at s = 1. We take the usual
norm range 1 ≤ p ≤ ∞ and read |∇| as the square root of the negative Laplacian.
We conjecture that the estimate holds exactly for 1 ≤ p < ∞. The distinction
between |∇|u and the gradient in the posted answer matters at the endpoints.
-/

namespace OMA.S_mo_248211

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- For a Schwartz function, P⊥u = u exactly when every spherical average
vanishes. The surface area factor cancels in this zero integral. -/
def ZeroSphericalMean {d : ℕ} (u : SchwartzMap (Space d) ℂ) : Prop :=
  ∀ r : ℝ, 0 < r →
    (∫ θ : Metric.sphere (0 : Space d) 1, u (r • (θ : Space d))
      ∂(volume : Measure (Space d)).toSphere) = 0

/-- The multiplier |∇| has symbol 2π‖ξ‖ in Mathlib's Fourier convention. -/
noncomputable def absNabla {d : ℕ} (u : SchwartzMap (Space d) ℂ) : Space d → ℂ :=
  𝓕⁻ (fun ξ : Space d => (2 * Real.pi * ‖ξ‖) • 𝓕 (u : Space d → ℂ) ξ)

/-- The constant may depend on the dimension and exponent alone. -/
theorem main :
    ∀ (d : ℕ) (_hd : 3 ≤ d) (p : ℝ≥0∞) (_hp : 1 ≤ p),
      (∃ C : ℝ≥0, ∀ u : SchwartzMap (Space d) ℂ, ZeroSphericalMean u →
        eLpNorm (fun x : Space d => u x / (‖x‖ : ℂ)) p volume ≤
          (C : ℝ≥0∞) * eLpNorm (absNabla u) p volume) ↔ p < ⊤ := by
  sorry

end OMA.S_mo_248211

