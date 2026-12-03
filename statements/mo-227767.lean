import Mathlib

/-! Source: https://mathoverflow.net/questions/227767 -/

namespace OMA.S_mo_227767

open MeasureTheory Set
open scoped unitInterval

/-- The closed unit interval already fails the proposed uniform reverse
doubling inequality for radii strictly below half the diameter. It is
a one-dimensional Alexandrov space of curvature bounded below by zero:
its geodesics are the affine segments, and their comparison triangles in
the Euclidean plane are collinear and give equality. Its volume is length. -/
theorem main :
    ¬ ∃ c : ℝ, 1 < c ∧ ∀ x : I, ∀ r : ℝ,
      0 < r → r < Metric.diam (Icc (0 : ℝ) 1) / 2 →
      c * (volume (Metric.ball x r)).toReal ≤
        (volume (Metric.ball x (2 * r))).toReal := by sorry

end OMA.S_mo_227767
