import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1_H3_R1.H1 := by
  intro c S h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[c, 0], !₂[0, 1], fun p hp => ⟨p 1, ?_⟩⟩
  ext i
  fin_cases i <;> simp [h p hp]
