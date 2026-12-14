import Mathlib
/-! # Topos Theory, internal Heyting Algebra
Source: https://mathoverflow.net/questions/224312

We formalize the generalized-element characterization of the object of
Lawvere--Tierney nuclei. -/
namespace OMA.S_mo_224312
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] (Ω : C)
variable [∀ X : C, HeytingAlgebra (X ⟶ Ω)]
structure InternalNucleus (X : C) where
  op : ∀ {Y : C}, (Y ⟶ X) → (Y ⟶ Ω) → (Y ⟶ Ω)
  naturality : ∀ {Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (q : Y ⟶ Ω),
    g ≫ op f q = op (g ≫ f) (g ≫ q)
  inflation : ∀ {Y : C} (f : Y ⟶ X) (q : Y ⟶ Ω), q ≤ op f q
  idempotence : ∀ {Y : C} (f : Y ⟶ X) (q : Y ⟶ Ω), op f (op f q) = op f q
  meet : ∀ {Y : C} (f : Y ⟶ X) (q r : Y ⟶ Ω), op f (q ⊓ r) = op f q ⊓ op f r

def InternalNucleus.restrict {X Y : C} (n : InternalNucleus Ω X) (f : Y ⟶ X) :
    InternalNucleus Ω Y where
  op g q := n.op (g ≫ f) q
  naturality g h q := by simpa only [Category.assoc] using n.naturality (g ≫ f) h q
  inflation g q := n.inflation (g ≫ f) q
  idempotence g q := n.idempotence (g ≫ f) q
  meet g q r := n.meet (g ≫ f) q r

/-- The closed nucleus p ↦ (q ↦ p ∨ q) represents a morphism Ω → N. -/
theorem main :
    ∀ (hsup : ∀ {X Y : C} (f : X ⟶ Y) (p q : Y ⟶ Ω),
      f ≫ (p ⊔ q) = (f ≫ p) ⊔ (f ≫ q))
    (N : C)
    (repr : ∀ X : C, (X ⟶ N) ≃ InternalNucleus Ω X)
    (repr_natural : ∀ {X Y : C} (f : Y ⟶ X) (a : X ⟶ N),
      repr Y (f ≫ a) = InternalNucleus.restrict (Ω := Ω) (repr X a) f),
    ∃ j : Ω ⟶ N, ∀ (X Y : C) (p : X ⟶ Ω) (f : Y ⟶ X) (q : Y ⟶ Ω),
      (repr X (p ≫ j)).op f q = (f ≫ p) ⊔ q := by sorry
end OMA.S_mo_224312
