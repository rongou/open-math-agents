import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3

/-!
If doubling a number gives more than twice its original quotient, then twice
its remainder is at least the divisor.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3.H2 := by
  intro c p j _ hjump
  simp only [two_mul] at hjump ⊢
  exact le_of_not_gt fun hsmall => (ne_of_gt hjump) (Nat.add_div_eq_of_add_mod_lt hsmall)

