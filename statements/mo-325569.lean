import Mathlib

/-! # Orthogonality and 2-filtered 2-categories
Source: https://mathoverflow.net/questions/325569

The test maps are specified by generators and relations of strict 2-categories.
Their sources are the empty 2-category, two discrete objects, the walking parallel
pair of arrows, and the walking parallel pair of 2-cells. Each inclusion retains
all source generators and freely adjoins the vertex and legs of a pseudocone.
`Diagram` and `Cone` give the interpretations of these presentations: a strict
2-functor out of a presented 2-category is an assignment of its generators
satisfying its relations.
-/
open CategoryTheory Bicategory
universe u
namespace OMA.S_mo_325569
inductive Shape where | empty | objects | arrows | cells
variable (C : Type u) [Bicategory.{u,u} C]
def Diagram : Shape → Type u
  | .empty => PUnit
  | .objects => C × C
  | .arrows => Σ a b : C, (a ⟶ b) × (a ⟶ b)
  | .cells => Σ (a b : C) (f g : a ⟶ b), (f ⟶ g) × (f ⟶ g)
def Cone : (s : Shape) → Diagram C s → Type u
  | .empty, _ => C
  | .objects, ⟨a,b⟩ => Σ z : C, (a ⟶ z) × (b ⟶ z)
  | .arrows, ⟨a,b,f,g⟩ => Σ (z : C) (p : a ⟶ z) (q : b ⟶ z),
      (f ≫ q ≅ p) × (g ≫ q ≅ p)
  | .cells, ⟨a,b,f,g,α,β⟩ => Σ (z : C) (p : a ⟶ z) (q : b ⟶ z)
      (i : f ≫ q ≅ p) (j : g ≫ q ≅ p),
      PLift ((α ▷ q) ≫ j.hom = i.hom ∧
        (β ▷ q) ≫ j.hom = i.hom)
/-- Precomposition with the test inclusion forgets the new generators. -/
def restrict (s : Shape) : (Σ d : Diagram C s, Cone C s d) → Diagram C s := Sigma.fst
def TwoFiltered : Prop :=
  Nonempty C ∧
  (∀ a b : C, ∃ z : C, Nonempty ((a ⟶ z) × (b ⟶ z))) ∧
  (∀ (a b : C) (f g : a ⟶ b), ∃ (z : C) (q : b ⟶ z), Nonempty (f ≫ q ≅ g ≫ q)) ∧
  (∀ (a b : C) (f g : a ⟶ b) (α β : f ⟶ g),
    ∃ (z : C) (q : b ⟶ z), α ▷ q = β ▷ q)
theorem main : ∀ (C : Type u) [Bicategory.{u,u} C] [Bicategory.Strict C],
    TwoFiltered C ↔ ∀ s : Shape, Function.Surjective (restrict C s) := by sorry
end OMA.S_mo_325569
