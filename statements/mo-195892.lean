import Mathlib
/-! # Assumptions on local Rademacher complexities
Source: https://mathoverflow.net/questions/195892

The measurability obstruction to extending the ordinary-probability formulation
from countable to arbitrary classes: on any atomless probability space with
measurable singletons, a nonmeasurable set indexes bounded, measurable,
mean-zero functions whose one-observation empirical supremum, and its positive
tail event, are not measurable. The supremum is specified by its least-upper-bound
property, independently of any convention for empty suprema.
-/
namespace OMA.S_mo_195892
open MeasureTheory Set
 theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ]
      (V : Set Ω), ¬ MeasurableSet V →
    ∃ (f : V → Ω → ℝ) (Z : Ω → ℝ),
      (∀ v, Measurable (f v)) ∧
      (∀ v x, 0 ≤ f v x ∧ f v x ≤ 1) ∧
      (∀ v, ∫ x, f v x ∂μ = 0) ∧
      (∀ x, IsLUB (Set.range (fun v => f v x)) (Z x)) ∧
      ¬ Measurable Z ∧ ¬ MeasurableSet {x | 0 < Z x} := by sorry
end OMA.S_mo_195892
