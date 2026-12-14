import Mathlib

/-!
# Radial upcrossings of nonnegative subharmonic functions

Source: https://mathoverflow.net/questions/464399

The boundary-integral estimate fails even for a continuous, globally subharmonic function
with exactly one interior upcrossing in every direction. An estimate for the original radial count
uses the angular integral of the total variation along the radii.
-/

namespace OMA.S_mo_464399

open Set MeasureTheory Real
open scoped ENNReal

/-- Local sub-mean characterization of continuous subharmonic functions on the plane. -/
def ContinuousSubharmonic (f : ℂ → ℝ) : Prop :=
  Continuous f ∧ ∀ z : ℂ, ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < δ → f z ≤ circleAverage f z r

noncomputable def radial (f : ℂ → ℝ) (θ r : ℝ) : ℝ := f (circleMap 0 r θ)

/-- There are at least `n` completed crossings of the interval `[0, level]`. -/
def HasUpcrossings (g : ℝ → ℝ) (level : ℝ) (n : ℕ) : Prop :=
  ∃ u : ℕ → ℝ, StrictMonoOn u (Iio (2 * n)) ∧
    (∀ i < 2 * n, u i ∈ Ico 0 1) ∧
    ∀ i < n, g (u (2 * i)) = 0 ∧ level ≤ g (u (2 * i + 1))

noncomputable def count (g : ℝ → ℝ) (level : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : HasUpcrossings g level n), (n : ℝ≥0∞)

noncomputable def angularMeasure : Measure ℝ := volume.restrict (Ioc 0 (2 * π))

/-- The boundary integral is insufficient. The variation integral gives a radial estimate. -/
theorem main :
    (∃ (f : ℂ → ℝ) (level : ℝ), ContinuousSubharmonic f ∧ (∀ z, 0 ≤ f z) ∧ 0 < level ∧
      (∀ θ, count (radial f θ) level = 1) ∧
      ENNReal.ofReal (2 * π * circleAverage f 0 1) <
        ENNReal.ofReal level * (∫⁻ θ, count (radial f θ) level ∂angularMeasure)) ∧
    (∀ (f : ℂ → ℝ) (level : ℝ), 0 < level →
      ENNReal.ofReal level * (∫⁻ θ, count (radial f θ) level ∂angularMeasure) ≤
        ∫⁻ θ, eVariationOn (radial f θ) (Icc 0 1) ∂angularMeasure) := by
  sorry

end OMA.S_mo_464399
