import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R2.H2 := by
  intro n hn
  obtain ⟨hpos, heq⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at heq
  have hv := congrArg (fun m : ℕ => m.factorization 2) heq
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 = (2 * n).factorization 2 at hv
  rw [Nat.factorization_prod_apply (fun p _ => by omega),
    Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_same] at hv
  let S := n.primeFactors.erase 2
  have h : S.card ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    calc
      S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
        have ho : Odd (p ^ n.factorization p) := ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne).pow
        apply (Nat.prime_two.pow_dvd_iff_le_factorization (show 1 + p ^ n.factorization p ≠ 0 by omega)).mp
        simpa [pow_one, Nat.even_iff] using (show Even (1 + p ^ n.factorization p) from Odd.add_odd (odd_one : Odd (1 : ℕ)) ho).two_dvd
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  have hc : n.primeFactors.card ≤ S.card + 1 := by
    by_cases ht : 2 ∈ n.primeFactors
    · have : S.card + 1 = n.primeFactors.card := Finset.card_erase_add_one ht
      omega
    · simp [S, Finset.erase_eq_of_notMem ht]
  omega
