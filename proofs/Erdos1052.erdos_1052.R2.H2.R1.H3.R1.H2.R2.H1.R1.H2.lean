import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1.H2 :=
  fun _ h => Nat.factorization_prod_pow_eq_self h.ne'
