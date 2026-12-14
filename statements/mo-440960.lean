import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Marginals, conditioning, and symmetry of the conditional coupling rectangle function

Source: https://mathoverflow.net/questions/440960 (question body: the
conditional coupling `E_𝒢(ℙ)(A × B) = ∫_A ℙ(B | 𝒢) dℙ`).

For a probability measure `μ` on a measurable space `(X, m₀)` and a
sub-σ-algebra `m ≤ m₀`, define the rectangle function
`condCouplingRect m μ A B := ∫ x in A, (μ[B.indicator (fun _ => (1 : ℝ)) | m]) x ∂μ`.
We prove that for all `m₀`-measurable sets `A, B : Set X`:
1. `condCouplingRect m μ A Set.univ = (μ A).toReal` and
   `condCouplingRect m μ Set.univ B = (μ B).toReal` (both marginals equal `μ`);
2. if `MeasurableSet[m] A`, then `condCouplingRect m μ A B = (μ (A ∩ B)).toReal`;
3. `condCouplingRect m μ A B = condCouplingRect m μ B A` (symmetry).

Credit: @yhay81

Not stated: weak-topology measurability of `ℙ ↦ E_𝒢(ℙ)` on `𝒫([0, 1])` or
characterizations of sub-σ-algebras `𝒢` for which it is Borel measurable.
-/

open MeasureTheory

namespace OMA.S_mo_440960

/-- The rectangle function `E_m(μ)(A × B) = ∫_A μ[1_B | m] dμ`. -/
noncomputable def condCouplingRect {X : Type} (m : MeasurableSpace X) [MeasurableSpace X]
    (μ : Measure X) (A B : Set X) : ℝ :=
  ∫ x in A, (μ[B.indicator (fun _ => (1 : ℝ)) | m]) x ∂μ

/-- Marginals, `m`-measurable restriction, and symmetry of `condCouplingRect`. -/
theorem main :
    ∀ (X : Type) (m : MeasurableSpace X) [m₀ : MeasurableSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ],
      m ≤ m₀ →
      ∀ (A B : Set X), MeasurableSet A → MeasurableSet B →
        condCouplingRect m μ A Set.univ = (μ A).toReal ∧
        condCouplingRect m μ Set.univ B = (μ B).toReal ∧
        (MeasurableSet[m] A → condCouplingRect m μ A B = (μ (A ∩ B)).toReal) ∧
        condCouplingRect m μ A B = condCouplingRect m μ B A := by
  sorry

end OMA.S_mo_440960
