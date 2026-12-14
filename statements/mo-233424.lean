import Mathlib

/-!
Title: A question on the consistency of a (seemingly) very weak set theory
Source: https://mathoverflow.net/questions/233424

The universal-set and unrestricted comprehension fragments of SU are already
inconsistent by the Russell argument.
-/
namespace OMA.S_mo_233424

theorem main :
    ∀ (S : Type) (mem : S → S → Prop) (U : S)
      (comp : (S → Prop) → S),
      (∀ x : S, mem x U) →
      (∀ (p : S → Prop) (x : S), mem x (comp p) ↔ p x) →
      False := by
  sorry

end OMA.S_mo_233424
