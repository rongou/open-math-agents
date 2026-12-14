import Mathlib.SetTheory.Ordinal.Basic

/-!
# Prewellordering induced by an ordinal-valued map

Source: https://mathoverflow.net/questions/489291 (question body parenthetical remark that
for a map `f` into the ordinals, the relation `{(x, y) | f(x) ≤ f(y)}` is a prewellorder
and is a well-order / antisymmetric if and only if `f` is injective).
Credit: @yhay81

For any type `α : Type` and ordinal-valued map `f : α → Ordinal.{0}`, we define the induced
relation `prele f x y := f x ≤ f y` and its strict part `prelt f x y := f x < f y`. We state
that:
1. `prele f` is a total preorder (reflexive, transitive, and total);
2. `prelt f` is well-founded (`WellFounded (prelt f)`) and agrees with the strict part
   `prele f x y ∧ ¬ prele f y x`;
3. `prele f` is antisymmetric if and only if `Function.Injective f`.

Not stated here: descriptive set-theoretic definability (`Δ¹_n` subsets of `ℝ²`), projective
ordinals `δ¹_n`, and their behavior in ZF / AD / forcing extensions (the question's open
inquiry).
-/

namespace OMA.S_mo_489291

/-- The preorder `x ≼ y ↔ f x ≤ f y` induced by an ordinal-valued map `f`. -/
def prele {α : Type} (f : α → Ordinal.{0}) (x y : α) : Prop :=
  f x ≤ f y

/-- The strict relation `x ≺ y ↔ f x < f y` induced by an ordinal-valued map `f`. -/
def prelt {α : Type} (f : α → Ordinal.{0}) (x y : α) : Prop :=
  f x < f y

theorem main :
    ∀ (α : Type) (f : α → Ordinal.{0}),
      (∀ x, prele f x x) ∧
      (∀ x y z, prele f x y → prele f y z → prele f x z) ∧
      (∀ x y, prele f x y ∨ prele f y x) ∧
      WellFounded (prelt f) ∧
      (∀ x y, prelt f x y ↔ prele f x y ∧ ¬ prele f y x) ∧
      ((∀ x y, prele f x y → prele f y x → x = y) ↔ Function.Injective f) := by
  sorry

end OMA.S_mo_489291
