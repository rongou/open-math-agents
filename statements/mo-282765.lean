import Mathlib

/-!
# Iterating the hierarchy of collections
Source: https://mathoverflow.net/questions/282765

We give a model in classical dependent type theory. Collections at level u
are types in Type u, with change of level up to bijection. This is a
universe-polymorphic successor construction, usable at every finite stage,
not a claim that ZFC proves the existence of inaccessible cardinals.
The author confirms in the comments that the operations must persist.
Dependent sums and products include indexed disjoint unions and function
spaces. Subsets, power sets and quotients are also included explicitly.
-/

open CategoryTheory
namespace OMA.S_mo_282765
universe u

/-- Passage to the next level, including comprehension over the entire old level. -/
def Operations : Prop :=
  (∀ X : Type u, ∃ Y : Type (u+1), Nonempty (X ≃ Y)) ∧
  (∀ P : Type u → Prop, ∃ Y : Type (u+1), ∃ i : Y → Type u,
    Function.Injective i ∧ ∀ X, (∃ y, i y = X) ↔ P X) ∧
  (∀ (X : Type (u+1)) (P : X → Prop) (F : X → Type (u+1)) (r : Setoid X),
    Small.{u+1} (Subtype P) ∧ Small.{u+1} (Set X) ∧
    Small.{u+1} (Sigma F) ∧ Small.{u+1} ((x : X) → F x) ∧
    Small.{u+1} (Quotient r)) ∧
  (∀ (X Y : Type (u+1)) (f : X → Y), Function.Surjective f →
    ∃ g : Y → X, Function.Injective g ∧ f ∘ g = id)

/-- All arrows with their source and target, not just individual hom types. -/
abbrev Arrows := Σ C D : Cat.{u,u}, C ⟶ D

/-- The actual category of all level-u categories, with functors as arrows,
can itself be bundled at the next level. Neither total collection fits below. -/
def AllCategories : Prop :=
  (∀ (X : Type u) [Category.{u} X], ∃ C : Cat.{u,u}, (C : Type u) = X) ∧
  (∀ C D : Cat.{u,u}, Function.Bijective
    (fun f : C ⟶ D => f.toFunctor)) ∧
  (∀ C : Cat.{u,u}, Cat.Hom.toFunctor (𝟙 C) = 𝟭 C) ∧
  (∀ (C D E : Cat.{u,u}) (f : C ⟶ D) (g : D ⟶ E),
    Cat.Hom.toFunctor (f ≫ g) = f.toFunctor ⋙ g.toFunctor) ∧
  (∃ B : Cat.{u+1,u+1}, Nonempty (Cat.{u,u} ≌ B)) ∧
  (Small.{u+1} Cat.{u,u} ∧ ¬ Small.{u} Cat.{u,u}) ∧
  (Small.{u+1} Arrows.{u} ∧ ¬ Small.{u} Arrows.{u})

theorem main : Operations.{u} ∧ AllCategories.{u} := by sorry

end OMA.S_mo_282765
