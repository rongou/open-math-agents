import OMAStatements.S_oeis_a322327

open Finset ArithmeticFunction OMA.S_oeis_a322327

theorem OMA.solution : type_of% @OMA.S_oeis_a322327.main := by
  intro k
  have key (a b : ℕ) (h : a.Coprime b) : ∏ p ∈ a.primeFactors, ((a * b).factorization p : ℤ)
      = ∏ p ∈ a.primeFactors, (a.factorization p : ℤ) := prod_congr rfl fun p hp => by
    rw [Nat.factorization_mul_of_coprime h, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd
      ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.1
        (h.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))), add_zero]
  refine ⟨by simp [a], fun m n hm hn h => ?_, fun p e hp he => ?_⟩
  · rw [a, Nat.primeFactors_mul hm.ne' hn.ne', prod_union h.disjoint_primeFactors,
      cardDistinctFactors_mul h, pow_add, key m n h, mul_comm m, key n m h.symm, a, a]
    ring
  · rw [a, Nat.primeFactors_prime_pow he.ne' hp, prod_singleton,
      cardDistinctFactors_apply_prime_pow hp he.ne', hp.factorization_pow]
    simp
    ring
