import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R3

/-! A uniform bound for smooth divisors of one plus a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R3.H1 := by
  intro B
  let M := 2 * B.factorial
  have hM : 0 < M := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  let x := 2 ^ M
  have hx : 1 < x := Nat.one_lt_pow (by omega) (by decide)
  refine ⟨x - 1, ?_⟩
  intro a d ha hd hs
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hbig : d ∣ x ^ a - 1 := by
    have hsq : 1 + 2 ^ a ∣ 2 ^ (2 * a) - 1 := by
      rw [Nat.mul_comm 2 a, pow_mul]
      refine ⟨2 ^ a - 1, ?_⟩
      have hpos : 0 < 2 ^ a := by positivity
      have hsub := Nat.sub_add_cancel (show 1 ≤ 2 ^ a by omega)
      have hpow : 1 ≤ (2 ^ a) ^ 2 := pow_pos hpos _
      have := Nat.sub_add_cancel hpow
      nlinarith
    apply hd.trans (hsq.trans ?_)
    change 2 ^ (2 * a) - 1 ∣ (2 ^ M) ^ a - 1
    rw [← pow_mul]
    apply Nat.pow_sub_one_dvd_pow_sub_one
    exact Nat.mul_dvd_mul_right (show 2 ∣ M from dvd_mul_right 2 _) a
  apply Nat.le_of_dvd (Nat.mul_pos (by omega) ha)
  apply (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero (by omega) ha.ne')).mp
  intro p
  by_cases hm : p ∈ d.primeFactors
  · have hp := Nat.prime_of_mem_primeFactors hm
    have hpd := (Nat.dvd_of_mem_primeFactors hm).trans hd
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hdiv : 2 ∣ 2 ^ a := dvd_pow_self _ ha.ne'
      omega
    have hodd := hp.odd_of_ne_two hp2
    have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat)
    have hfer := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at hfer
    have hbase := (Nat.modEq_iff_dvd' (show 1 ≤ 2 ^ (p - 1) from pow_pos (by decide : 0 < (2 : ℕ)) _)).mp hfer.symm
    have hfac := Nat.dvd_factorial (show 0 < p - 1 by have := hp.two_le; omega)
      (show p - 1 ≤ B by have := hs p hm; omega)
    have hpx : p ∣ x - 1 := hbase.trans (Nat.pow_sub_one_dvd_pow_sub_one 2
      (hfac.trans (dvd_mul_left _ _)))
    have hnx : ¬p ∣ x := hp.coprime_iff_not_dvd.mp (hcop.symm.pow_right M)
    letI : Fact p.Prime := ⟨hp⟩
    have hval := padicValNat.pow_sub_pow hodd hx hpx hnx ha.ne'
    simp only [one_pow] at hval
    have hlt : 1 < x ^ a := Nat.one_lt_pow ha.ne' hx
    have hle := (Nat.factorization_le_iff_dvd hd0 (by omega : x ^ a - 1 ≠ 0)).mpr hbig p
    rw [Nat.factorization_mul (by omega) ha.ne', Finsupp.add_apply]
    simpa only [Nat.factorization_def _ hp, hval] using hle
  · have hz : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hm
    simp [hz]
