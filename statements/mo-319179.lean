import Mathlib.Data.Set.Countable

/-!
# Reflection principle for intuitionistic Zermelo–Fraenkel?

Source: https://mathoverflow.net/questions/319179 (comment by Ingo Blechschmidt on unanswered
question).
Credit: @yhay81

In the comments, Ingo Blechschmidt introduces the binary Relation Reflection Scheme `RRS_2`:
given a total ternary relation `R ⊆ X × X × X` (`∀ x x' ∈ X, ∃ y ∈ X, R x x' y`) and a subset
`A ⊆ X`, there exists `B` with `A ⊆ B ⊆ X` closed under `R` (`∀ x x' ∈ B, ∃ y ∈ B, R x x' y`).

We state the countable version of `RRS_2` in Lean (with `Classical.choice`): for any type `X`,
any total ternary relation `R : X → X → X → Prop`, and any countable subset `A : Set X`, there
exists a countable subset `B : Set X` such that `A ⊆ B` and
`∀ x ∈ B, ∀ x' ∈ B, ∃ y ∈ B, R x x' y`.

Not stated here: intuitionistic Zermelo–Fraenkel (`IZF`), `CZF`, relativized dependent choice,
or the open question of whether the reflection principle holds in `IZF`.
-/

namespace OMA.S_mo_319179

/-- Countable `RRS_2` (Skolem closure): every countable subset `A` of a type `X` with a total
ternary relation `R` extends to a countable `R`-closed subset `B`. -/
theorem main :
    ∀ (X : Type) (R : X → X → X → Prop),
      (∀ x x' : X, ∃ y : X, R x x' y) →
      ∀ A : Set X, A.Countable →
        ∃ B : Set X, B.Countable ∧ A ⊆ B ∧ ∀ x ∈ B, ∀ x' ∈ B, ∃ y ∈ B, R x x' y := by
  sorry

end OMA.S_mo_319179
