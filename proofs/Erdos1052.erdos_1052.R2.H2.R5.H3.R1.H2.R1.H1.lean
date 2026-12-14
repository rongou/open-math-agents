import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1

/-! The odd part of the first factor collects precisely the support primes absent from the second. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1.H1 := by
  classical
  intro S a c x y hx hc hs he cop
  have nz (q : ℕ) (hq : q ∈ S) := (hs q hq).1.ne_zero
  have prodNZ := Finset.prod_ne_zero_iff.mpr nz
  have rhsNZ : 2 ^ a * c * (∏ q ∈ S, q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) hc.ne') prodNZ
  have hy : y ≠ 0 := by rintro rfl; simp_all
  have count (T : Finset ℕ) (sub : T ⊆ S) (p : ℕ) :
      (∏ q ∈ T, q).factorization p = if p ∈ T then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun q hq => nz q (sub hq))]
    calc
      _ = ∑ q ∈ T, (if q = p then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro q hq
        simp [(hs q (sub hq)).1.factorization, Finsupp.single_apply]
      _ = _ := by simp
  let T := S.filter (fun q => ¬ q ∣ y)
  have sub : T ⊆ S := Finset.filter_subset _ _
  apply Nat.eq_of_factorization_eq (Nat.ordCompl_pos 2 hx.ne').ne'
    (Finset.prod_ne_zero_iff.mpr (fun q hq => nz q (sub hq)))
  intro p
  rw [count T sub]
  by_cases h2 : 2 = p
  · subst p
    have h : 2 ∉ T := fun h => (hs 2 (sub h)).2 (dvd_mul_right 2 c)
    simp [Nat.factorization_ordCompl, h]
  by_cases hp : p ∈ S
  · have pc : ¬ p ∣ c := fun h => (hs p hp).2 (h.trans (dvd_mul_left c 2))
    have bal := congrArg (fun n : ℕ => n.factorization p) he
    simp only [Nat.factorization_mul hx.ne' hy,
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hc.ne') prodNZ,
      Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hc.ne',
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_apply,
      if_neg h2, Nat.factorization_eq_zero_of_not_dvd pc, count S (fun _ h => h),
      if_pos hp, zero_add] at bal
    by_cases hd : p ∣ y
    · have := (hs p hp).1.factorization_pos_of_dvd hy hd
      simp [Nat.factorization_ordCompl, Ne.symm h2, T, hd]
      omega
    · have := Nat.factorization_eq_zero_of_not_dvd hd
      simp [Nat.factorization_ordCompl, Ne.symm h2, T, hp, hd]
      omega
  · have ht : p ∉ T := fun h => hp (sub h)
    rw [if_neg ht]
    by_cases pc : p ∣ c
    · by_cases prime : p.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        exact fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, prime, h, pc⟩) cop
      · exact Nat.factorization_eq_zero_of_not_prime _ prime
    · have bal := congrArg (fun n : ℕ => n.factorization p) he
      simp only [Nat.factorization_mul hx.ne' hy,
        Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hc.ne') prodNZ,
        Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hc.ne',
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_apply,
        if_neg h2, Nat.factorization_eq_zero_of_not_dvd pc, count S (fun _ h => h),
        if_neg hp, zero_add] at bal
      simp [Nat.factorization_ordCompl, Ne.symm h2]
      omega
