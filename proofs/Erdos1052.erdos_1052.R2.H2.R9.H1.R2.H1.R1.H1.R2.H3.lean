import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2

/-! Bound the number of shifts divisible by an odd prime by comparing its exponents. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2.H3 := by
  classical
  intro c a U S hc hU primes eqn r hr odd
  have shifted : ∀ p ∈ S, 1 + p ≠ 0 := by intros; omega
  have nonzero : ∀ p ∈ S, p ≠ 0 := fun p hp => (primes p hp).ne_zero
  have count : (S.filter (fun p => r ∣ 1+p)).card ≤ ∑ p ∈ S, (1+p).factorization r := by
    calc
      _ = ∑ p ∈ S, (if r ∣ 1+p then 1 else 0 : ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        split_ifs with h
        · exact hr.factorization_pos_of_dvd (shifted p hp) h
        · exact Nat.zero_le _
  have single : (∑ p ∈ S, p.factorization r) ≤ 1 := by
    calc
      _ = ∑ p ∈ S, (if p = r then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [(primes p hp).factorization, Finsupp.single_apply]
      _ ≤ 1 := by by_cases h : r ∈ S <;> simp [h]
  have ne : 2 ≠ r := by obtain ⟨k,hk⟩ := odd; omega
  have two : (2:ℕ).factorization r = 0 := by
    simp [Nat.prime_two.factorization, ne]
  have e := congrArg (fun n : ℕ => n.factorization r) eqn
  rw [Nat.factorization_mul hU.ne' (Finset.prod_ne_zero_iff.mpr shifted),
    Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr nonzero),
    Nat.factorization_mul (by decide) (by positivity),
    Nat.factorization_mul (by positivity) hc.ne', Nat.factorization_pow] at e
  simp only [Finsupp.add_apply, Finsupp.smul_apply, two, smul_zero, zero_add,
    Nat.factorization_prod_apply shifted, Nat.factorization_prod_apply nonzero] at e
  have := Nat.factorization_lt r hc.ne'
  omega
