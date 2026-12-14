import Mathlib

/-!
# Failure of the asserted Dirichlet isomorphism on the model domain

Source: https://mathoverflow.net/questions/444307

For the real parameters explicitly allowed in the question, the left endpoint
of the half-strip is negative whenever `α < 1` and `a > 0`. In this case its
interior contains the line on which the displayed coefficients are singular.
A smooth function compactly supported in the strip is an admissible
Dirichlet Sobolev function. If the displayed expression fails to take even
such a function into `L^p`, it cannot define the proposed isomorphism.
-/

namespace OMA.S_mo_444307

open Set MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

/-- The half-strip in the question. -/
def modelDomain (α a : ℝ) : Set (ℝ × ℝ) :=
  Ioi ((1 / (α - 1)) * a ^ (1 - α)) ×ˢ Ioo 0 1

/-- The Cartesian directional derivative in the first coordinate. -/
def dx (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ u z (1, 0)

/-- The Cartesian directional derivative in the second coordinate. -/
def dy (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ u z (0, 1)

/-- The full differential expression printed in the question, including the Laplacian.
Only its values away from the singular line enter the obstruction. -/
def perturbed (α β γ c : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  let x := z.1
  let y := z.2
  dx (dx u) z + dy (dy u) z
    + ((-2 * γ) / x * dx u z + γ * (γ + 1) / x ^ 2 * u z
      + 2 * α * c ^ (-1 / β) *
          (y / x * dx (dy u) z - γ * y / x ^ 2 * dy u z)
      + α ^ 2 * c ^ (-2 / β) * y ^ 2 / x ^ 2 * dy (dy u) z
      + α * c ^ (-1 / β) * (dx u z / x - γ / x * u z)
      + α * (α + 1) * c ^ (-2 / β) * y / x ^ 2 * dy u z)

/-- On an open range of the allowed parameters the printed operator fails to
map the smooth compactly supported Dirichlet test functions into `L^p`. -/
theorem main :
    ∀ (α β γ c a : ℝ), α < 1 → β ≠ 0 → γ ≠ 0 → γ ≠ -1 → 0 < c → 0 < a →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∃ u : ℝ × ℝ → ℝ,
        ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ modelDomain α a ∧
          ¬ MemLp (perturbed α β γ c u) p (volume.restrict (modelDomain α a)) := by sorry

end
end OMA.S_mo_444307
