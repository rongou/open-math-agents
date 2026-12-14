import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1_H1_R3.H2 := by
  intro c a S hc ha _ heq
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero]
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p)
    (Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c,
      by positivity⟩)
  simp only [h2] at hd
  refine ((Nat.coprime_two_right.2 (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one).pow_right
    (a + 1)).dvd_of_dvd_mul_left ?_
  rw [show 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = 2 * (2 ^ a * c) * ∏ p ∈ S, p by ring, ← heq, add_comm]
  exact dvd_mul_of_dvd_left hd _
