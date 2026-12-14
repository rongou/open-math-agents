import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H3_R1.H1 := by
  intro n q hn hq hne he
  have hp := Nat.prime_of_mem_primeFactors hq
  have hodd := hp.odd_of_ne_two hne
  obtain ⟨k, hk⟩ := hodd
  have hdouble : 2 * ((q + 1) / 2) = q + 1 := by omega
  have hsum : q + 1 ∣ 1 + q ^ n.factorization q := by
    simpa only [one_pow, Nat.add_comm 1] using he.nat_add_dvd_pow_add_pow q 1
  have hdiv : q + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact hsum.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq)
  rw [← hdouble] at hdiv
  have hhalf := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdiv)
  have hcop : q.Coprime ((q + 1) / 2) := by
    apply hp.coprime_iff_not_dvd.mpr
    apply Nat.not_dvd_of_pos_of_lt <;> have := hp.two_le <;> omega
  exact (hcop.symm.pow_right _).mul_dvd_of_dvd_of_dvd hhalf (Nat.ordProj_dvd _ _)
