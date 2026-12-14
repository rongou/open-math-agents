import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1
import Mathlib

open Finset
open scoped Classical

/- Insert e trailing zero digits. A carry at boundary j in m+m then
becomes a carry at boundary e+j, with the same inequality scaled by p^e. -/
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1.H2 := by
  intro p e m hp S carry
  let n := p^e*m
  let b := Nat.log p (n+n)+1+e+S.sup id
  have bound : Nat.log p (n+n)<b := by dsimp [b]; omega
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr
  rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp bound]
  let f := fun j => e+j
  have inject : Function.Injective f := fun _ _ h => Nat.add_left_cancel h
  rw [← card_image_of_injective S inject]
  apply card_le_card
  intro t ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  have h := carry j hj
  have pos : 0 < j := by
    by_contra! hn
    have : j=0 := by omega
    simp [this,Nat.mod_one] at h
  have le : j ≤ S.sup id := le_sup (f:=id) hj
  refine mem_filter.mpr ⟨mem_Ico.mpr (by dsimp [b,f];omega),?_⟩
  dsimp [n,f]
  rw [pow_add,Nat.mul_mod_mul_left,← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)
