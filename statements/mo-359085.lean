import Mathlib

/-!
# Absolute values and mass of the coefficients of a positive current
Source: https://mathoverflow.net/questions/359085

Demailly's quoted proposition already identifies each coefficient distribution
with a complex measure. Work on a relatively compact coordinate patch, indexing
the coefficients by the finite set of pairs (I,J). The formulas hold for any
such family, independently of positivity. Restriction compatibility allows the
same interpretation on smaller patches without assuming finite global mass.

The first equivalence specifies the supremum by its upper bounds. Disjoint
measurable pieces need not exhaust the set since the remainder can be added.
Singleton values describe atoms. Even a positive point mass on the complex
line (a current acting on test functions by evaluation) has no volume density.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_359085

theorem main :
    (∀ (X ι : Type*) [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype ι]
        (T : ι → ComplexMeasure X),
      let M := Measure.sum (fun i => (T i).variation)
      (∀ E : Set X, MeasurableSet E →
        (∀ i b, (T i).variation E ≤ b ↔
          ∀ P : Finset (Set X), (∀ A ∈ P, A ⊆ E) →
            (P : Set (Set X)).PairwiseDisjoint id → (∀ A ∈ P, MeasurableSet A) →
            ∑ A ∈ P, ‖T i A‖ₑ ≤ b) ∧
        M E = ∑ i, (T i).variation E ∧
        (M E = 0 ↔ ∀ i, ∀ A ⊆ E, MeasurableSet A → T i A = 0) ∧
        Measure.sum (fun i => ((T i).restrict E).variation) = M.restrict E) ∧
      (∀ x : X, (∀ i, (T i).variation {x} = ‖T i {x}‖ₑ) ∧
        M {x} = ∑ i, ‖T i {x}‖ₑ)) ∧
    (∀ z : ℂ, ¬ ∃ f : ℂ → ℝ≥0∞,
      (VectorMeasure.dirac z (1 : ℂ)).variation = volume.withDensity f) := by
  sorry

end OMA.S_mo_359085
