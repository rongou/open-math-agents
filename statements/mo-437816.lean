import Mathlib
/-! # Cat as a bicategory of monads over another category
https://mathoverflow.net/questions/437816

We state the negative answer in the stronger, local form: the hom category from the terminal category to the walking arrow is not equivalent to any hom category arising from monads in a locally discrete category. -/
namespace OMA.S_mo_437816
open CategoryTheory
universe u v
structure Ana where
  cover : Type u
  inhabitedCover : Nonempty cover
  val : cover → Bool
  action : ∀ i j, val i ≤ val j
structure Trans (a b : Ana.{u}) where
  tag : PUnit
  component : ∀ i j, a.val i ≤ b.val j
instance : Category Ana.{u} where
  Hom := Trans
  id a := ⟨PUnit.unit, a.action⟩
  comp {a b c} f g := ⟨PUnit.unit, fun i k => b.inhabitedCover.elim fun j => le_trans (f.component i j) (g.component j k)⟩
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl
structure M (C : Type v) [SmallCategory C] where
  obj : C
  t : obj ⟶ obj
  unit : 𝟙 obj = t
  mul : t ≫ t = t
abbrev MH {C : Type v} [SmallCategory C] (a b : M C) := Discrete {f : a.obj ⟶ b.obj // a.t ≫ f = f ≫ b.t}

theorem main : ¬ ∃ (C : Type v) (cat : SmallCategory C) (a b : @M C cat), Nonempty (Ana.{u} ≌ @MH C cat a b) := by sorry
end OMA.S_mo_437816
