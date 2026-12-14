import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2.H2 := by
  intro I f k hk
  simpa [Finset.sum_const, Nat.mul_comm] using Finset.sum_le_sum hk
