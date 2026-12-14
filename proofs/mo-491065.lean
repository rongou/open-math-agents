import OMAStatements.S_mo_491065
import Mathlib

namespace OMA.P_mo_491065
open OMA.S_mo_491065

def Ex : Consequence := fun Γ a => (if (3 : Value) ∈ Γ ∧ (0 : Value) ∉ Γ then (1 : Value) else 0) ≤ a

theorem r1 : ∀ (Γ : Finset Value) a, a ∈ Γ → Ex Γ a := by unfold Ex; decide +kernel
theorem r2 : ∀ (Γ : Finset Value), Ex Γ 3 := by unfold Ex; decide +kernel
theorem r3 : ∀ (Γ : Finset Value) a, Ex Γ 0 → Ex Γ a := by unfold Ex; decide +kernel
theorem r4 : ∀ (Γ : Finset Value) a b, Ex Γ (min a b) ↔ Ex Γ a ∧ Ex Γ b := by
  unfold Ex; decide +kernel
theorem r5 : ∀ (Γ : Finset Value) a b, Ex Γ a → Ex Γ (max a b) := by unfold Ex; decide +kernel
theorem r6 : ∀ (Γ : Finset Value) a b, Ex Γ b → Ex Γ (max a b) := by unfold Ex; decide +kernel
theorem r7 : ∀ (Γ : Finset Value) a b c, Ex Γ (max a b) → Ex (insert a Γ) c →
    Ex (insert b Γ) c → Ex Γ c := by unfold Ex; decide +kernel
theorem r8 : ∀ (Γ : Finset Value) a b, Ex (insert a Γ) b → Ex Γ (implication a b) := by
  unfold Ex implication; decide +kernel
theorem r9 : ∀ (Γ : Finset Value) a b, Ex Γ a → Ex Γ (implication a b) → Ex Γ b := by
  unfold Ex implication; decide +kernel

end OMA.P_mo_491065

open OMA.S_mo_491065 OMA.P_mo_491065 in
theorem OMA.solution : type_of% @OMA.S_mo_491065.main := by
  refine ⟨Ex, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩, ⟨∅, 3, 0, ?_, ?_⟩, ⟨3, 1, 0, ?_, ?_, ?_⟩⟩ <;>
    (unfold Ex; decide +kernel)
