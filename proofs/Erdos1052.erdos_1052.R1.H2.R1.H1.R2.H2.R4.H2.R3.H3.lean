import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R3

/-!
# Proof of Cross-Divisibility Decomposition (`H3`) for Unitary Perfect Numbers
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R3.H3 := by
  intro n hn q hq
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  have hqm : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hqm] at hsum
  have hQdvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  have h2n : 2 * n = q ^ n.factorization q * (2 * (n / q ^ n.factorization q)) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hQdvd]
    ring
  rw [h2n] at hsum
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
    rw [add_comm]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  refine ⟨?_, ?_⟩
  · exact hcop.dvd_of_dvd_mul_left ⟨2 * (n / q ^ n.factorization q), hsum⟩
  · exact hcop.symm.dvd_of_dvd_mul_left
      ⟨∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p), hsum.symm⟩
