import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Order.Fin.Basic

/-!
# Relations for a von Neumann regular pair in a category and contractibility of the two-element poset

Source: https://mathoverflow.net/questions/137201 (question body and comment 1).

The question considers adjoining, for selected morphisms `f : X ⟶ Y` in a finite poset
category `C`, an opposite morphism `g : Y ⟶ X` subject to the von Neumann regularity relations
`f ≫ g ≫ f = f` and `g ≫ f ≫ g = g`. Comment 1 takes as the simplest test case the two-element
poset `0 < 1` (`Fin 2`), noting that its classifying space is contractible.

Here we formalize two basic categorical facts from this setup:
1. In any category `C`, if `f : X ⟶ Y` and `g : Y ⟶ X` satisfy `f ≫ g ≫ f = f` and
   `g ≫ f ≫ g = g`, then `e_X := f ≫ g : X ⟶ X` and `e_Y := g ≫ f : Y ⟶ Y` are idempotents
   satisfying `e_X ≫ f = f`, `f ≫ e_Y = f`, `e_Y ≫ g = g`, and `g ≫ e_X = g`.
2. In the preorder category on `Fin 2`, `0` is an initial object and `1` is a terminal object
   (hence the nerve / classifying space of `Fin 2` is contractible).

Credit: @yhay81

Not stated here: the classifying space `BC[μ]` of the enhanced category or whether `BC ≃ BC[μ]`
in general.
-/

open CategoryTheory

namespace OMA.S_mo_137201

theorem main :
    (∀ (C : Type) [Category C] (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
      f ≫ g ≫ f = f → g ≫ f ≫ g = g →
      (f ≫ g) ≫ (f ≫ g) = f ≫ g ∧
      (g ≫ f) ≫ (g ≫ f) = g ≫ f ∧
      (f ≫ g) ≫ f = f ∧ f ≫ (g ≫ f) = f ∧
      (g ≫ f) ≫ g = g ∧ g ≫ (f ≫ g) = g) ∧
    Nonempty (@Limits.IsInitial (Fin 2) (Preorder.smallCategory (Fin 2)) 0) ∧
    Nonempty (@Limits.IsTerminal (Fin 2) (Preorder.smallCategory (Fin 2)) 1) := by
  sorry

end OMA.S_mo_137201
