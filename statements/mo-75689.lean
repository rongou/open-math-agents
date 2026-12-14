import Mathlib

/-!
# Uniform distribution with respect to Hausdorff measure

Source: https://mathoverflow.net/questions/75689
Credit: @pankajarm

What is stated:
This formalizes the first question of MathOverflow 75689: given a Borel subset `A` of
Euclidean space `ℝ^n` whose `s`-dimensional Hausdorff measure `μH[s]` is strictly positive
and finite, it asks whether a uniform probability distribution on `A` with respect to `μH[s]`
is well-defined (despite Hausdorff measure being constructed as an outer measure).
We state the affirmative answer: there exists a Borel probability measure `μ` on `ℝ^n`
concentrated on `A` (`μ Aᶜ = 0`), proportional to `μH[s]` on all Borel subsets of `A`, and
invariant under every ambient isometry preserving `A`.

Not stated here: the second question, asking for algorithms to generate uniform random
variates on specific fractals such as the von Koch snowflake or limit sets of Kleinian groups.
-/

namespace OMA.S_mo_75689

open MeasureTheory
open scoped ENNReal

/-- Any Borel subset of `ℝ^n` with positive finite `s`-dimensional Hausdorff measure supports
a Borel probability measure proportional to `μH[s]` on Borel subsets of `A` and invariant
under all ambient isometries preserving `A`. -/
theorem main :
    ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
        0 < Measure.hausdorffMeasure s A → Measure.hausdorffMeasure s A ≠ ⊤ →
        ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
          IsProbabilityMeasure μ ∧
          μ Aᶜ = 0 ∧
          (∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B → B ⊆ A →
            μ B = (Measure.hausdorffMeasure s A)⁻¹ * Measure.hausdorffMeasure s B) ∧
          (∀ f : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
            f '' A = A → ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
              μ (f '' B) = μ B) := by
  sorry

end OMA.S_mo_75689
