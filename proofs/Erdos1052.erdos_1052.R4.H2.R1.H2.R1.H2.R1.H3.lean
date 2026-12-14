import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1.H3 := by
  intro n p hn hp hp2 T hT hdvd
  have hprod : p ^ T.card ∣ ∏ q ∈ T, (1 + q ^ n.factorization q) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hdvd
  have hbalance : p ^ T.card ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact hprod.trans (Finset.prod_dvd_prod_of_subset _ _ _ hT)
  have hcop : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  exact (hp.pow_dvd_iff_le_factorization hn.2.ne').mp
    ((hcop.pow_left T.card).dvd_of_dvd_mul_left hbalance)
