import Mathlib

/-!
# Gaussian mollification in three dimensions

LL 3.14 asks how to estimate the error in heat smoothing, specifically the
constant in (1). At time t the heat operator averages translations by a
centered Gaussian of covariance 2t times the identity. The first identity
below verifies the Fourier normalization. Both subsequent estimates give
the explicit admissible constant 2, including the homogeneous Sobolev
completion in its L³ realization.

Source: LL 3.14, MathOverflow, question 435422, 27 November 2022.
https://mathoverflow.net/questions/435422/approximation-by-gaussian-mollification-in-sobolev-spaces
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace OMA.S_mo_435422

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def heat (t : ℝ) (f : Space → ℝ) (x : Space) : ℝ :=
  ∫ y, f (x + Real.sqrt (2*t) • y) ∂stdGaussian Space

/-- Borel representatives in the closure of the compactly supported C¹ graph,
with the function in L³ and its gradient in L³ᐟ². -/
def homogeneousGradient (f : Space → ℝ) (G : Space → StrongDual ℝ Space) : Prop :=
  Measurable f ∧ Measurable G ∧ MemLp f 3 volume ∧ MemLp G (3/2) volume ∧
  ∃ u : ℕ → Space → ℝ, (∀ n, ContDiff ℝ 1 (u n)) ∧ (∀ n, HasCompactSupport (u n)) ∧
    Tendsto (fun n ↦ eLpNorm (u n - f) 3 volume) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ eLpNorm' (fderiv ℝ (u n) - G) (3/2) volume) atTop (𝓝 0)

theorem main :
    (∀ (t : ℝ), 0 ≤ t → ∀ ξ : Space,
      charFun ((stdGaussian Space).map (Real.sqrt (2*t) • ·)) ξ =
        Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ)^2)) ∧
    (∀ (f : Space → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      ∀ (t : ℝ), 0 ≤ t →
      eLpNorm' (heat t f - f) (5/3) volume ≤
        2 * (ENNReal.ofReal t) ^ (2/5 : ℝ) * eLpNorm' (fderiv ℝ f) (3/2) volume) ∧
    (∀ (f : Space → ℝ) (G : Space → StrongDual ℝ Space), homogeneousGradient f G →
      ∀ (t : ℝ), 0 ≤ t →
      eLpNorm' (heat t f - f) (5/3) volume ≤
        2 * (ENNReal.ofReal t) ^ (2/5 : ℝ) * eLpNorm' G (3/2) volume) := by
  sorry

end OMA.S_mo_435422
