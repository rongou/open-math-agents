import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3

-- Removing the remainder preserves the quotient, including the zero-divisor case.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3.H2 := by
  intro n p i h
  subst i
  exact Nat.div_eq_sub_mod_div.symm
