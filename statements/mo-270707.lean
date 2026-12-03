import Mathlib

/-! Source: https://mathoverflow.net/questions/270707 -/

namespace OMA.S_mo_270707

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- For the center nD/2 as asked, pairwise independence suffices for a
bound with denominator n. The true mean for a uniform variable on
{0,...,D-1} is (D-1)/2, so the target is n/2 above the mean.
Uniform marginals alone can give probability one half at the exact target. -/
theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n D : ℕ), 0 < n → 0 < D →
      ∀ (X : Fin n → Ω → Fin D) (ε : ℝ), 0 ≤ ε →
        (∀ i, HasLaw (X i) (uniformOn Set.univ) P) →
        (∀ i j, i ≠ j → IndepFun (X i) (X j) P) →
        P {ω | |(∑ i, ((X i ω).val : ℝ)) - (n : ℝ) * D / 2| ≤ ε} ≤
          ENNReal.ofReal (16 * (ε + (D : ℝ)^2) / n)) ∧
    (∀ n : ℕ, 0 < n →
      let P : Measure (Fin 2) := uniformOn Set.univ
      ∃ X : Fin n → Fin 2 → Fin 2,
        (∀ i, HasLaw (X i) (uniformOn Set.univ) P) ∧
        P {ω | (∑ i, ((X i ω).val : ℝ)) = (n : ℝ) * 2 / 2} = 1/2) := by sorry

end OMA.S_mo_270707
