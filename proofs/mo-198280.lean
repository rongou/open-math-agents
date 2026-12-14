import OMAStatements.S_mo_198280
import Mathlib

open OMA.S_mo_198280

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in

theorem OMA.solution : type_of% @OMA.S_mo_198280.main := by
  constructor
  · intro rows width _ _ _ _
    apply Fintype.card_eq.mp
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _),
      ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), Nat.mul_comm]
  · intro h
    obtain ⟨k, ⟨e⟩⟩ := h [2, 1] 2 (by simp) (by decide) (by decide) (by simp)
    have hc := Fintype.card_congr e
    have h2 : Fintype.card (tableaux [2, 1]) = 2 := by decide +kernel
    have h5 : Fintype.card (tableaux [2, 2, 1]) = 5 := by decide +kernel
    simp only [Fintype.card_prod, Fintype.card_fin, h2, h5] at hc
    omega
