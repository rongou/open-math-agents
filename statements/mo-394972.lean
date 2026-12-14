import Mathlib.SetTheory.Cardinal.Basic

/-!
# Spreading relation on classes of subsets of Baire space and cardinal characteristics

Source: https://mathoverflow.net/questions/394972 (question body).

For classes `A, B ⊆ P(ω^ω)` of subsets of Baire space `ℕ → ℕ`, the question defines `A` spreads
onto `B` (`Spreads A B`) if there is a function `F : (ℕ → ℕ) → (ℕ → ℕ)` such that `F '' X ∈ B`
whenever `X ∈ A`, and defines the cardinal characteristic of a class `X` as the smallest
cardinality of an element of `X`.

This formalization states two fundamental properties of this spreading relation:
1. `Spreads` is a preorder (reflexive and transitive) on `Set (Set (ℕ → ℕ))`.
2. If `Spreads A B` and `A` is nonempty, then the smallest cardinality of an element of `B` is at
   most the smallest cardinality of an element of `A`.

Credit: @yhay81

Not stated here: the open questions comparing `ZFC`-provable inequalities in Cichoń's diagram
with `ZF+DC+AD`-provable spreading relations.
-/

namespace OMA.S_mo_394972

open scoped Cardinal

/-- `A` spreads onto `B` if there exists `F : (ℕ → ℕ) → (ℕ → ℕ)` mapping every `X ∈ A` into `B`. -/
def Spreads (A B : Set (Set (ℕ → ℕ))) : Prop :=
  ∃ F : (ℕ → ℕ) → (ℕ → ℕ), ∀ X ∈ A, F '' X ∈ B

/-- The smallest cardinality of an element of a class `A` of subsets of Baire space. -/
noncomputable def minCard (A : Set (Set (ℕ → ℕ))) : Cardinal :=
  sInf ((fun X : Set (ℕ → ℕ) => #X) '' A)

/-- Spreading is reflexive and transitive, and reverses the order on `minCard` for nonempty
classes. -/
theorem main :
    (∀ A : Set (Set (ℕ → ℕ)), Spreads A A) ∧
    (∀ A B C : Set (Set (ℕ → ℕ)), Spreads A B → Spreads B C → Spreads A C) ∧
    (∀ A B : Set (Set (ℕ → ℕ)), Spreads A B → A.Nonempty → minCard B ≤ minCard A) := by
  sorry

end OMA.S_mo_394972
