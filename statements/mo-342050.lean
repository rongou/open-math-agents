import Mathlib

/-! # The co-Eilenberg-Moore category of an Eilenberg-Moore category
https://mathoverflow.net/questions/342050 -/
namespace OMA.S_mo_342050
open CategoryTheory
universe u v

theorem main : ∀ (C : Type u) [Category.{v} C] (T : CategoryTheory.Monad C),
    ∃! L : C ⥤ T.adj.toComonad.Coalgebra,
      (∀ X, (L.obj X).A = T.free.obj X) ∧
      (∀ X, HEq (L.obj X).a (T.free.map (T.η.app X))) ∧
      (∀ {X Y} (f : X ⟶ Y), HEq (L.map f).f (T.free.map f)) := by sorry
end OMA.S_mo_342050
