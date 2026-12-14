import Mathlib.Data.Set.Finite.Basic

/-!
# No Countably Infinite Almost Disjoint Family on ℕ Is Completely Separable

Source: https://mathoverflow.net/questions/378139 (question body).
The question defines an almost disjoint family `𝒜` of infinite subsets of `ω` (distinct
members have finite intersection) and calls `𝒜` completely separable if for every `B ⊆ ω`
meeting infinitely many members of `𝒜` in an infinite set, some `a ∈ 𝒜` satisfies `a ⊆ B`.
Here we prove the basic structural fact that no countably infinite almost disjoint family
`{A_n}_{n ∈ ℕ}` is completely separable: there always exists `B ⊆ ℕ` meeting every `A_n` in an
infinite set yet containing no `A_n`.

Conventions: a countably infinite almost disjoint family is an indexed family `A : ℕ → Set ℕ`
with `(A n).Infinite` for all `n` and `(A i ∩ A j).Finite` for all `i ≠ j` (which also forces
injectivity of `A`).

Credit: @yhay81

Not stated here: historical attribution for the definition of almost disjoint families of true
cardinality `𝔠`.
-/

namespace OMA.S_mo_378139

/-- For every countably infinite almost disjoint family `A : ℕ → Set ℕ`, there exists `B ⊆ ℕ`
such that `(A n ∩ B).Infinite` for all `n` while `¬ A n ⊆ B` for all `n`. -/
theorem main :
    ∀ A : ℕ → Set ℕ,
      (∀ n, (A n).Infinite) →
      (∀ i j, i ≠ j → (A i ∩ A j).Finite) →
        ∃ B : Set ℕ, (∀ n, (A n ∩ B).Infinite) ∧ (∀ n, ¬ A n ⊆ B) := by
  sorry

end OMA.S_mo_378139
