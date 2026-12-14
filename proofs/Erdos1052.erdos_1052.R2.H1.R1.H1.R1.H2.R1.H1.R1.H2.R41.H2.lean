import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R41

/-! If the least odd prime factor of a unitary perfect number has exponent one,
its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  obtain ⟨hnpos, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hprod
  have hfactor := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  change 1 + p ^ n.factorization p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) at hfactor
  rw [hprod, hexp, pow_one, Nat.add_comm 1 p] at hfactor
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hrd, hodd⟩
  · exact hpow
  · exfalso
    have hr2 : r ≠ 2 := by
      obtain ⟨j, hj⟩ := hodd
      omega
    have hrnd : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    have hrn := (hr.dvd_mul.mp (hrd.trans hfactor)).resolve_left hrnd
    have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hnpos.ne'⟩) hr2
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
    rw [show p + 1 = 2 * (k + 1) by omega] at hrd
    have hrle := Nat.le_of_dvd (Nat.succ_pos k) ((hr.dvd_mul.mp hrd).resolve_left hrnd)
    have hpge := hprime.two_le
    omega
