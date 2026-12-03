import Mathlib

/-!
Source: https://mathoverflow.net/questions/91850
Formalization: AI-generated with Codex, submitted by @Genbox.

For p = 7, the primitive roots in {1,...,6} are exactly 3 and 5; each of the intervals [1,3] and [4,6] contains one. The finite predicate tests whether the first six powers cover all nonzero residues modulo 7.
-/
namespace OMA.S_mo_91850

theorem main :
    let generator := fun a : ℕ => ∀ b : Fin 7, 0 < b.val → ∃ k : Fin 6, a ^ k.val % 7 = b.val
    (Finset.Icc 1 6).filter generator = {3, 5} ∧
    ((Finset.Icc 1 3).filter generator).card = 1 ∧
    ((Finset.Icc 4 6).filter generator).card = 1 := by sorry

end OMA.S_mo_91850