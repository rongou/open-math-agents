import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R3

/- The only proper unitary divisor of p ^ k is 1, so the sum is at most 1 < p ^ k (k ≥ 1),
and for k = 0 the sum is empty. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R3.H3 := by
  rintro n ⟨hsum, hpos⟩ p k hp rfl
  have hsub : Erdos1052.properUnitaryDivisors (p ^ k) ⊆ {1} := by
    intro d hd
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at hd
    obtain ⟨⟨-, hlt⟩, hdvd, hcop⟩ := hd
    obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    have hjk' : j < k := (Nat.pow_lt_pow_iff_right hp.one_lt).1 hlt
    rw [Nat.pow_div hjk hp.pos] at hcop
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exfalso
      rw [Nat.coprime_pow_left_iff hj, Nat.coprime_pow_right_iff (by omega)] at hcop
      exact hp.one_lt.ne' ((Nat.coprime_self _).1 hcop)
  have hle : p ^ k ≤ 1 := by
    have := Finset.sum_le_sum_of_subset (f := id) hsub
    simp only [id, Finset.sum_singleton] at this
    omega
  have hk : k = 0 := by
    by_contra hk
    have := Nat.one_lt_pow hk hp.one_lt
    omega
  subst hk
  simp [Erdos1052.properUnitaryDivisors] at hsum
