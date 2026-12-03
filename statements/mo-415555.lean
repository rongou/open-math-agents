import Mathlib

/-! Source: https://mathoverflow.net/questions/415555 -/

namespace OMA.S_mo_415555

open MeasureTheory TopologicalSpace
universe u

/-- Strong measurability of Banach-valued random elements is expressible
by a single target sigma algebra for every probability space exactly
when the Banach space is separable. -/
theorem main : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    (∃ m : MeasurableSpace E, ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω),
      ∀ (P : @Measure Ω mΩ), @IsProbabilityMeasure Ω mΩ P →
        ∀ X : Ω → E, @StronglyMeasurable Ω E _ mΩ X ↔ @Measurable Ω E mΩ m X) ↔
      SeparableSpace E := by sorry

end OMA.S_mo_415555
