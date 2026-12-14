import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Existence of universal coherence structures in higher-dimensional categories

Source: https://mathoverflow.net/questions/477384 (second comment on the question).
Credit: @yhay81

In the second comment on the question, the commenter observes that in any poset viewed as a
category, morphisms between any two objects are unique (at most one morphism exists), so an
initial ("universal") object in the category is simply a least element of the poset.

We state this for any preorder `P` equipped with its canonical thin category structure
(`Preorder.smallCategory`):
1. Between any two objects `x, y : P`, there is at most one morphism (`Subsingleton (x ⟶ y)`).
2. An object `x₀ : P` is initial (`Nonempty (CategoryTheory.Limits.IsInitial x₀)`) if and
   only if `x₀` is a least element (`∀ y : P, x₀ ≤ y`).
3. Dually, `x₁ : P` is terminal (`Nonempty (CategoryTheory.Limits.IsTerminal x₁)`) if and
   only if `x₁` is a greatest element (`∀ y : P, y ≤ x₁`).

Not stated here: defining coherence structures on weak `n`-categories or constructing a
2-functor `U : nCat → Cat`.
-/

namespace OMA.S_mo_477384

open CategoryTheory CategoryTheory.Limits

/-- In any preorder `P` viewed as a category, hom-sets are subsingletons, initial objects
coincide with least elements, and terminal objects coincide with greatest elements. -/
theorem main :
    ∀ (P : Type) [Preorder P],
      (∀ x y : P, Subsingleton (x ⟶ y)) ∧
      (∀ x₀ : P, Nonempty (IsInitial x₀) ↔ ∀ y : P, x₀ ≤ y) ∧
      (∀ x₁ : P, Nonempty (IsTerminal x₁) ↔ ∀ y : P, y ≤ x₁) := by
  sorry

end OMA.S_mo_477384
