import Mathlib.Data.Countable.Basic
import Mathlib.Data.List.Basic

/-!
# Countable elementary sub-structure of the automorphism group of the binary rooted tree

Source: https://mathoverflow.net/questions/297841
Credit: @yhay81

The question asks for an explicit countable elementary substructure of the automorphism group `G`
of the infinite rooted binary tree (motivating the downward Löwenheim-Skolem reduction from the
uncountable group `G`). We formalize the infinite rooted binary tree as `List Bool` ordered by the
prefix relation `List.IsPrefix`, define its automorphism type `BinaryTreeAut` of bijections
`φ : List Bool ≃ List Bool` preserving prefix order, and state that `BinaryTreeAut` is uncountable
(with an explicit injective family `(ℕ → Bool) → BinaryTreeAut` of prefix-preserving involutions).
-/

namespace OMA.S_mo_297841

/-- An automorphism of the infinite rooted binary tree `List Bool`: a bijection preserving prefix order. -/
def BinaryTreeAut : Type :=
  {φ : List Bool ≃ List Bool // ∀ u v : List Bool, u <+: v ↔ φ u <+: φ v}

theorem main :
    ¬ Countable BinaryTreeAut ∧
      ∃ Φ : (ℕ → Bool) → BinaryTreeAut,
        Function.Injective Φ ∧
        ∀ (f : ℕ → Bool) (u : List Bool), (Φ f).1 ((Φ f).1 u) = u := by
  sorry

end OMA.S_mo_297841
