import Mathlib

/-!
# The boundary integral of a harmonic function

Source: https://mathoverflow.net/questions/287905
Credit: @marcusbuffett

The interval ((0,1)) is a smooth bounded one-dimensional domain and
its surface measure is the zero-dimensional Hausdorff measure. The
distance-to-boundary comparison is required on a strip whose width
may depend on the exponent. Constant harmonic functions then have
arbitrarily large boundary norm while meeting every integral bound.
-/

namespace OMA.S_mo_287905

open Set MeasureTheory MeasureTheory.Measure Filter Topology InnerProductSpace

/-- Distance to the boundary inside the interval. -/
noncomputable def boundaryDistance (x : ℝ) : ℝ := min x (1 - x)

/-- The inner parallel boundary at distance `ε`. -/
def innerBoundary (ε : ℝ) : Set ℝ := {x ∈ Ioo 0 1 | boundaryDistance x = ε}

theorem main :
    ∀ M : ℝ, ∃ (f : ℝ → ℝ) (L : ℝ),
      HarmonicOnNhd f (Ioo 0 1) ∧ M < L ∧
      Tendsto (fun ε => ∫ x in innerBoundary ε, |f x| ^ 2 ∂hausdorffMeasure 0)
        (𝓝[>] 0) (𝓝 L) ∧
      ∀ r : ℝ, 0 < r → r < 1 → ∃ (ρ : ℝ → ℝ) (ε : ℝ),
        Measurable ρ ∧ 0 < ε ∧
        (∀ x ∈ Ioo 0 1, 0 < ρ x) ∧
        (∀ x ∈ Ioo 0 1, boundaryDistance x < ε →
          boundaryDistance x ≤ ρ x ∧ ρ x ≤ 2 * boundaryDistance x) ∧
        (1 - r) * (∫ x in Ioo (0 : ℝ) 1, |f x| ^ 2 * ρ x ^ (-r)) < 1 := by
  sorry

end OMA.S_mo_287905
