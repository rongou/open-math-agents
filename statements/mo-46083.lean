import Mathlib
/-! # Controlling Reflective Subcategories and Localizations
https://mathoverflow.net/questions/46083

A nonempty category has a proper reflective extension by a single new
object. The nonemptiness proviso is unavoidable. Finite chains, regarded as
thin categories, give examples whose entire posets of reflective full
subcategories can be computed: the adjunction in a thin category is the
Galois connection with the inclusion of the chosen objects.
-/
open CategoryTheory
namespace OMA.S_mo_46083
universe u v

def Reflective {α : Type*} [Preorder α] (s : Set α) : Prop :=
  ∃ r : α → s, GaloisConnection r Subtype.val

theorem main :
    (∀ (C : Type u) [Category.{v} C], Nonempty C ↔
      ∃ (D : Type u) (_ : Category.{v} D) (i : C ⥤ D) (r : D ⥤ C) (p : D),
        Nonempty i.FullyFaithful ∧ Nonempty (r ⊣ i) ∧
        (∀ x : C, IsEmpty (i.obj x ≅ p)) ∧
        (∀ y : D, IsEmpty (y ≅ p) → ∃ x : C, i.obj x = y)) ∧
    (∀ (α : Type) [LinearOrder α] [Fintype α] [OrderTop α],
      (∀ s : Set α, Reflective s ↔ ⊤ ∈ s) ∧
      Nonempty ({s : Set α // Reflective s} ≃o Set {x : α // x ≠ ⊤})) := by sorry
end OMA.S_mo_46083
