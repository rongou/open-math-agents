import Mathlib

open Function

namespace OMA.S_mo_333512

/-- In the setting of MathOverflow 333512, a pairwise disjoint family of
closed subsets of `ℝⁿ` has only countably many members of positive
Lebesgue measure. Consequently, an uncountable indexed partition has
uncountably many null indices. The stronger claim that there are continuum
many null members is not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (n : ℕ) (ι : Type*) (s : ι → Set (EuclideanSpace ℝ (Fin n))),
    (∀ i, IsClosed (s i)) → Pairwise (Disjoint on s) →
    Set.Countable {i | 0 < MeasureTheory.volume (s i)} ∧
    (¬ Set.Countable (Set.univ : Set ι) → ¬ Set.Countable {i | MeasureTheory.volume (s i) = 0}) := by
  sorry

end OMA.S_mo_333512