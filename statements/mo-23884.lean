import Mathlib

/-! # Non-degenerate tools to calculate a derived functor on a model category which is a poset?
Source: https://mathoverflow.net/questions/23884 -/

namespace OMA.S_mo_23884

/-- The generators for the order in the homotopy preorder: ordinary arrows and
formally reversed weak equivalences. -/
def Step {P : Type*} [Preorder P] (W : P → P → Prop) (x y : P) : Prop :=
  x ≤ y ∨ W y x

/-- The reachability formula gives a right Kan extension along localization
(and hence a total left derived functor). This applies to the weak equivalences
of any model preorder, and in fact needs no model axioms. -/
theorem main : ∀ {P L : Type*} [Preorder P] [CompleteLattice L]
    (W : P → P → Prop) (F : P → L), Monotone F →
    let R := Relation.ReflTransGen (Step W)
    let D : P → L := fun x => sInf {z | ∃ y, R x y ∧ z = F y}
    (∀ x y, R x y → D x ≤ D y) ∧ (∀ x, D x ≤ F x) ∧
    (∀ G : P → L, Monotone G → (∀ x y, W x y → G x = G y) →
      (∀ x, G x ≤ F x) → ∀ x, G x ≤ D x) := by sorry

end OMA.S_mo_23884
