import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2

/-! Previous proof credited @Oceanswave; shortened by @P46V using Codex.
Catalan integrality gives the divisibility; Kummer counts its prime-power carries. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2.H1 := by
  intro p n L hp _ hd
  have h := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
    (hd.trans (Nat.succ_dvd_centralBinom n))
  have hc := Nat.factorization_choose' (n := n) (k := n) hp
    (Nat.lt_succ_self (Nat.log p (n + n)))
  simpa only [Nat.centralBinom, two_mul, hc, Nat.succ_eq_add_one,
    Finset.Ico_add_one_right_eq_Icc] using h
