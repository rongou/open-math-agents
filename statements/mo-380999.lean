import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Instances.Rat

/-!
# Borel complexity of special unions of Polish spaces

Source: https://mathoverflow.net/questions/380999 (question body, unanswered).
Credit: @yhay81

The question considers a family `(A_q)_{q ∈ ℚ}` of subsets of a topological space `X` such that
for every compact subset `K ⊆ ℚ`, the union `⋃ q ∈ K, A q` is a `G_δ` subset of `X`, and notes
that this first condition implies `⋃ q : ℚ, A q` is of type `G_{δσ}` in `X` (and hence Borel
measurable).

We state this directly for any Borel topological space `X`: if `⋃ q ∈ K, A q` is `G_δ`
(`IsGδ`) for every compact `K : Set ℚ`, then `⋃ q : ℚ, A q` is a countable union of `G_δ` sets
(`G_{δσ}`) and is Borel measurable (`MeasurableSet`).

Not stated here: the additional conditions on discrete and Polish subspaces of `ℚ`, or the open
question of whether `⋃ q : ℚ, A q` is also `F_{σδ}`.
-/

namespace OMA.S_mo_380999

/-- If `⋃ q ∈ K, A q` is `G_δ` for every compact subset `K ⊆ ℚ`, then `⋃ q : ℚ, A q` is a
countable union of `G_δ` sets (`G_{δσ}`) and is Borel measurable. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (A : ℚ → Set X),
      (∀ K : Set ℚ, IsCompact K → IsGδ (⋃ q ∈ K, A q)) →
      (∃ S : ℕ → Set X, (∀ n : ℕ, IsGδ (S n)) ∧ (⋃ q : ℚ, A q) = ⋃ n : ℕ, S n) ∧
        MeasurableSet (⋃ q : ℚ, A q) := by
  sorry

end OMA.S_mo_380999
