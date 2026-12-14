import Mathlib

/-! Source: https://mathoverflow.net/questions/352928 -/

namespace OMA.S_mo_352928

open MeasureTheory
open scoped ENNReal

/-- A common finite invariant set yields a common invariant probability for circle homeomorphisms and exactly characterizes when such a probability can have an atom. -/
theorem main : ∀ {ι : Type} (f : ι → AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)),
  (∃ s : Set (AddCircle (1 : ℝ)), s.Finite ∧ s.Nonempty ∧ ∀ i, f i '' s = s) ↔
  (∃ μ : Measure (AddCircle (1 : ℝ)), IsProbabilityMeasure μ ∧
    (∀ i, Measure.map (f i) μ = μ) ∧ ∃ x, 0 < μ {x}) := by sorry

end OMA.S_mo_352928
