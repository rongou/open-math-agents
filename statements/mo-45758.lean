import Mathlib
/-! # When is a category of groupoid schemes fibred over schemes?
https://mathoverflow.net/questions/45758

Example: closed equivalence relations (thin groupoids with closed joint source-target map).
Using generalized points, a functor between thin groupoids is determined by its object map.
-/
namespace OMA.S_mo_45758
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
structure Rel (X : Scheme.{0}) where
  arrows : Scheme.{0}
  endpoints : arrows ⟶ X ⨯ X
  closed : IsClosedImmersion endpoints
  laws : ∀ T : Scheme.{0}, Equivalence (fun (a b : T ⟶ X) => ∃ u : T ⟶ arrows, u ≫ endpoints = prod.lift a b)

def Preserves {X Y : Scheme.{0}} (R : Rel X) (S : Rel Y) (f : X ⟶ Y) : Prop :=
  ∀ (T : Scheme.{0}) (a b : T ⟶ X), (∃ u : T ⟶ R.arrows, u ≫ R.endpoints = prod.lift a b) → ∃ v : T ⟶ S.arrows, v ≫ S.endpoints = prod.lift (a ≫ f) (b ≫ f)

theorem main : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (S : Rel Y), ∃ R : Rel X,
    Preserves R S f ∧ ∀ {Z : Scheme.{0}} (Q : Rel Z) (g : Z ⟶ X), Preserves Q S (g ≫ f) → Preserves Q R g := by sorry
end OMA.S_mo_45758
