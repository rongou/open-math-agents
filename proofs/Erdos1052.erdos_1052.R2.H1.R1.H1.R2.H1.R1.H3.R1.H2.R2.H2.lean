import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R2

/-! Counting factors of two in the unitary-divisor product rules out the excess hypothesis. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hexcess
  exfalso
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have htotal := congrArg (fun m : ℕ => m.factorization 2) hprod
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at htotal
  let marked := fun p : ℕ => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p)
  have hterm (p : ℕ) (hp : p ∈ n.primeFactors) :
      (if p ≠ 2 then 1 else 0) + (if marked p then 1 else 0) ≤
        (1 + p ^ n.factorization p).factorization 2 := by
    by_cases hm : marked p
    · rw [if_pos hm.1, if_pos hm]
      obtain ⟨_, hmod, hodd⟩ := hm
      have hfour : 4 ∣ 1 + p := by omega
      have hshift : 1 + p ∣ 1 + p ^ n.factorization p := by
        simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow 1 p
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp
        (hfour.trans hshift)
    · rw [if_neg hm, add_zero]
      by_cases hne : p ≠ 2
      · rw [if_pos hne]
        have hodd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hne
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp
          (odd_one.add_odd hodd.pow).two_dvd
      · simp [hne]
  have hbound := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
    Finset.filter_ne', htotal] at hbound
  apply (Nat.not_lt_of_ge ?_) hexcess
  simpa [marked, Nat.add_comm 1] using hbound
