import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H2.R1.H1 (identical hypothesis statement).
-- Removing the remainder preserves the quotient, including the zero-divisor case.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2.H1 := by
  intro n p i h
  subst i
  exact Nat.div_eq_sub_mod_div.symm
