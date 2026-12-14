import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2.H1 := by
  intro c a T hmin primes hd
  have cop (p : ℕ) (hp : p.Prime) (hle : p ≤ 3) : c.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.minFac_le_of_dvd hp.two_le h
    omega
  have h2 := (cop 2 Nat.prime_two (by decide)).pow_right a
  have h3 := (cop 3 Nat.prime_three (by decide)).pow_right 9
  have hc : c.Coprime (2^a * 19683) := h2.mul_right h3
  have d := hc.dvd_of_dvd_mul_left hd
  have sq : Squarefree (∏ p ∈ T, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes p hp) (primes q hq)).mpr hne)
    · exact fun p hp => (primes p hp).squarefree
  refine ⟨c.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd d)⟩
  simpa only [Nat.primeFactors_prod primes] using Nat.primeFactors_mono d sq.ne_zero
