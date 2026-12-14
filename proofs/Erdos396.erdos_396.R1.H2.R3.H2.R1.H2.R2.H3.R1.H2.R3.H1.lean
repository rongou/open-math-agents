import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R3.H1 := by
  intro m p hp hd hm
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := by rintro rfl; simp at hm
  haveI := Fact.mk hp
  rw [padicValNat.mul hp.ne_zero hq, Nat.mul_div_cancel_left _ hp.pos, padicValNat_self]
  omega
