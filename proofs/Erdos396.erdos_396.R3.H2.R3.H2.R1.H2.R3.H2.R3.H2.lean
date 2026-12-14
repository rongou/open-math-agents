import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3

-- Catalan divisibility gives every required prime-power divisor directly.
-- Credit: @samyycX

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3.H2 := by
  intro p a n hp hdvd
  exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
    (hdvd.trans (Nat.succ_dvd_centralBinom n))
