import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1

/-! The prime-power factors of the unitary divisor sum bound the two prime counts in H2. -/

open OMA.R_Erdos1052_erdos_1052_R2
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hexcess
  exfalso
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  let marked := fun p : ℕ => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p)
  let weight := fun p : ℕ => (if p ≠ 2 then 1 else 0) + (if marked p then 1 else 0 : ℕ)
  have hcount : ∑ p ∈ n.primeFactors, weight p =
      (n.primeFactors.erase 2).card + (n.primeFactors.filter marked).card := by
    simp only [weight, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_ne',
      Nat.cast_id]
  have hdvd : 2 ^ (∑ p ∈ n.primeFactors, weight p) ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    by_cases hm : marked p
    · have ⟨hp2, hmod, hodd⟩ := hm
      have hfour : 4 ∣ 1 + p := by omega
      have hpow : 1 + p ∣ 1 + p ^ n.factorization p := by
        simpa using hodd.nat_add_dvd_pow_add_pow 1 p
      simpa [weight, hm, hp2] using hfour.trans hpow
    · by_cases hp2 : p ≠ 2
      · have hodd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
        simpa [weight, hm, hp2] using (odd_one.add_odd (hodd.pow (n := n.factorization p))).two_dvd
      · simp [weight, hm, hp2]
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero two_ne_zero hpos.ne')).mp hdvd
  rw [hcount, Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm 1] at hle
  exact (Nat.not_lt_of_ge hle) hexcess
