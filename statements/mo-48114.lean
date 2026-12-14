import Mathlib
/-! # Change of space-time in Walsh's stochastic integral
https://mathoverflow.net/questions/48114

Necessary rectangle test of the proposed formula for space-time white noise.
For the elementary integrand constant c on (0,a] × (0,b], the Walsh integral
is c times the white-noise mass of the rectangle, whose law is centered normal
with variance its area. Only this marginal law enters the second moment.
-/
namespace OMA.S_mo_48114
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable def rectangleMoment (a b : ℝ≥0) (c : ℝ) : ℝ :=
  ∫ z : ℝ, (c * z)^2 ∂gaussianReal 0 (a*b)

/-- Specialization to positive rectangles, integrand one, and the invertible
linear change (x,t) ↦ (k x,t), of absolute determinant k. -/
theorem main : ∀ a b k : ℝ≥0, 0 < a → 0 < b → 0 < k →
    rectangleMoment (k*a) b 1 = rectangleMoment a b k := by sorry
end OMA.S_mo_48114
