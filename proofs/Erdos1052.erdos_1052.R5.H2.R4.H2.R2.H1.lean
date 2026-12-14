import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2.H1 := by
  intro n hn q hq
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) :=
    Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
  apply hcop.dvd_of_dvd_mul_left
  rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hq,
    OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn]
  exact dvd_mul_of_dvd_right (Nat.ordProj_dvd n q) 2
