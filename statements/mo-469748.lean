import Mathlib

/-! Source: https://mathoverflow.net/questions/469748 -/

namespace OMA.S_mo_469748

open MeasureTheory Set
open scoped ENNReal

def leftBand : Set ℝ := Icc 0 1
def rightBand : Set ℝ := Icc 2 3

noncomputable def bandWeight (t : ℝ) : ℝ := (1 + Real.exp t)⁻¹

/-- Density of the two-band law with respect to Lebesgue measure. -/
noncomputable def density (t x : ℝ) : ℝ := by
  classical
  exact if x ∈ leftBand then bandWeight t else if x ∈ rightBand then 1 - bandWeight t else 0

/-- The normalized density proportional to 1 on [0,1] and exp(t) on [2,3]. -/
noncomputable def interpolant (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (bandWeight t) • volume.restrict leftBand +
    ENNReal.ofReal (1 - bandWeight t) • volume.restrict rightBand

/-- Squared Wasserstein distance as the infimum of the costs of all couplings. -/
noncomputable def transportSq (μ ν : Measure ℝ) : ℝ≥0∞ :=
  sInf {c | ∃ π : Measure (ℝ × ℝ), π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
    c = ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π}

/-- A geometric interpolation on two separated intervals has finite second moments but admits no integrable Wasserstein-2 speed bound. -/
theorem main : (∀ t x : ℝ, 0 < t → t < 1 →
  bandWeight t * (density 0 x ^ (1 - t) * density 1 x ^ t) =
    (bandWeight 0 ^ (1 - t) * bandWeight 1 ^ t) * density t x) ∧
(∀ t, IsProbabilityMeasure (interpolant t) ∧ interpolant t (Icc 0 3)ᶜ = 0) ∧
(∀ s t, s ≤ t → ENNReal.ofReal (bandWeight s - bandWeight t) ≤
  transportSq (interpolant s) (interpolant t)) ∧
¬ ∃ m : ℝ → ℝ, IntervalIntegrable m volume 0 1 ∧
  ∀ s t, 0 < s → s < t → t < 1 →
    0 ≤ (∫ u in s..t, m u) ∧
    transportSq (interpolant s) (interpolant t) ≤
      ENNReal.ofReal ((∫ u in s..t, m u) ^ 2) := by sorry

end OMA.S_mo_469748
