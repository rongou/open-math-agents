import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2.H1 :=
  fun p n hp => by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    simp [two_mul, Finset.Ico_add_one_right_eq_Icc]
