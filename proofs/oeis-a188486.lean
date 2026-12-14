import OMAStatements.S_oeis_a188486

open ArithmeticFunction in
-- A188486 already lists 550564. Evaluate its divisor sum using its prime powers.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188486.main) := by
  intro h
  refine h 550564 (by decide) 203 (by decide) ⟨101, rfl⟩ ?_
  rw [show (550564 : ℕ) = 2 ^ 2 * 7 ^ 2 * 53 ^ 2 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide),
    isMultiplicative_sigma.map_mul_of_coprime (by decide),
    sigma_one_apply_prime_pow Nat.prime_two,
    sigma_one_apply_prime_pow (by decide),
    sigma_one_apply_prime_pow (by decide)]
  norm_num [Finset.sum_range_succ]
