import Mathlib
/-! # How to extract an indiscernible sequence from a set in a stable theory?
https://mathoverflow.net/questions/303295

Specialization to the complete stable theory of an equivalence relation with infinitely many infinite classes. In the models below the relation is equality of first coordinates.
-/
namespace OMA.S_mo_303295
open FirstOrder
abbrev L : Language := ⟨fun _ => Empty, fun n => PLift (n = 2)⟩
instance interp (X : Type) : L.Structure (ℕ × X) where
  funMap f := nomatch f
  RelMap := fun {n} r v => (v (Fin.cast r.down.symm 0)).1 = (v (Fin.cast r.down.symm 1)).1

def Indisc {X I : Type} [LinearOrder I] (s : I → ℕ × X) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)) (u v : Fin n → I), StrictMono u → StrictMono v →
    (φ.Realize (s ∘ u) ↔ φ.Realize (s ∘ v))

theorem main : ∃ K : Type, ∀ (X : Type) [Infinite X] (A : Set (ℕ × X)),
    Nonempty (K ↪ A) → ∃ (I : Type) (_ : LinearOrder I) (s : I ↪ ℕ × X),
      Set.range s ⊆ A ∧ Nonempty (A ≃ I) ∧ Indisc s := by sorry
end OMA.S_mo_303295
