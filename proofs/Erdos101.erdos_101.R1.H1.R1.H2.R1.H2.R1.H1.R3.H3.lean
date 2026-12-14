import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3

/-! Cancel the common summand, then use that a nonzero scalar cannot annihilate a nonzero vector. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro a b hab c hc
  simp [add_eq_left, hc, sub_eq_zero, Ne.symm hab]
