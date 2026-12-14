import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H1_R2.H2 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  let S := n.primeFactors.filter (fun p => p ≠ 2)
  have hev : ∀ p ∈ S, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
    rw [add_comm, ← even_iff_two_dvd]
    exact ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne).pow.add_one
  have hd : 2 ^ S.card ∣ 2 * n := by
    rw [← hsum, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hb := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero (by decide : 2 ≠ 0) hpos.ne')).mp hd
  rw [Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply] at hb
  simp [Nat.Prime.factorization_self Nat.prime_two] at hb
  have hsub : n.primeFactors ⊆ insert 2 S := by
    intro p hp
    by_cases h : p = 2
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, h⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le 2 S)
  omega
