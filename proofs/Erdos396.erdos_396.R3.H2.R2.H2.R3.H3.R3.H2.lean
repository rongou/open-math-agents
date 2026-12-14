import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3.H2 := fun m p hm hp _ =>
  Nat.factorization_eq_zero_of_not_dvd fun h => by
    have := hp.dvd_factorial.1 (h.trans (Dvd.intro_left _ (Nat.factorial_mul_descFactorial hm))); omega
