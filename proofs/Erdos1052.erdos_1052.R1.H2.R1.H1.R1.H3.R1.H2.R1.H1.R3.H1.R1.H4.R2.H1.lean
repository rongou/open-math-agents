import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R2.H1
  intro n hn
  obtain ⟨hsum, hpos⟩ := hn
  by_contra h
  push_neg at h
  interval_cases n <;> revert hsum <;> decide
