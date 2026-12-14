import OMAStatements.S_oeis_a071011

theorem OMA.solution : type_of% @OMA.S_oeis_a071011.main := by
  intro m hm
  have hm0 : m ≠ 0 := by rintro rfl; exact hm ⟨0, 0, rfl⟩
  rw [Nat.eq_sq_add_sq_iff] at hm
  push Not at hm
  obtain ⟨p, hp, hpmod, hpodd⟩ := hm
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hpodd
  have h : ∀ k, 4 ∣ ∑ i ∈ Finset.range (2 * k), p ^ i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        add_assoc, pow_succ, ← mul_one_add]
      exact dvd_add ih (dvd_mul_of_dvd_right (by omega) _)
  apply Nat.mod_eq_zero_of_dvd
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm0]
  simp only [mul_one]
  refine (h (k + 1)).trans ?_
  rw [show 2 * (k + 1) = m.factorization p + 1 by
    rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]; omega]
  exact Finset.dvd_prod_of_mem _ hp
