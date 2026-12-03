import Mathlib
/-!
# Equal gaps in measurable sets with mass on both sides
For the question's measurable-set case, suppose Y has positive Lebesgue
measure on each side of some cut t. Then Y contains four strictly increasing
points with the first gap equal to the last. This is a special case of the
positive-measure observation in the question.
Source: https://mathoverflow.net/questions/266771
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_266771
open MeasureTheory

theorem main : ∀ (Y : Set ℝ) (t : ℝ), MeasurableSet Y →
    0 < volume (Y ∩ Set.Iio t) → 0 < volume (Y ∩ Set.Ioi t) →
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ∃ y₃ ∈ Y, ∃ y₄ ∈ Y, y₁ < y₂ ∧ y₂ < y₃ ∧ y₃ < y₄ ∧ y₂-y₁ = y₄-y₃ := by sorry
end OMA.S_mo_266771