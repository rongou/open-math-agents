import Mathlib

/-! Source: https://mathoverflow.net/questions/394018 -/

namespace OMA.S_mo_394018

open MeasureTheory

/-- The localized change per area of a nonnegative perturbation recovers the continuous density of the first variation. -/
theorem main : ∀ (J : (ℝ → ℝ) → ℝ) (y k : ℝ → ℝ) (x₀ : ℝ),
    ContinuousAt k x₀ →
    (∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ h : ℝ → ℝ, Integrable h →
      (∫ x, |h x|) < δ →
      |J (y + h) - J y - ∫ x, k x * h x| ≤ ε * (∫ x, |h x|)) →
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ h : ℝ → ℝ,
      Integrable h → Integrable (fun x => k x * h x) → (∀ x, 0 ≤ h x) →
      (∀ x, δ ≤ |x - x₀| → h x = 0) →
      0 < (∫ x, h x) → (∫ x, h x) < δ →
      |(J (y + h) - J y) / (∫ x, h x) - k x₀| ≤ ε := by sorry

end OMA.S_mo_394018
