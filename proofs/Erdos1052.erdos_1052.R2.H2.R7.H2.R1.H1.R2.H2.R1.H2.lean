import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2_H2_R1

-- Credit: @longvvy

/-! Evaluate the shifted prime-power product for the three distinct base primes. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2_H2_R1.H2 := by
  intro a h ha hh
  dsimp only
  have p2 : Nat.Prime 2 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p181 : Nat.Prime 181 := by norm_num
  have n2 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have n19 : (19 : ℕ) ^ 2 ≠ 0 := by positivity
  have n181 : (181 : ℕ) ^ h ≠ 0 := by positivity
  rw [Nat.primeFactors_mul n2 (mul_ne_zero n19 n181), Nat.primeFactors_mul n19 n181,
    Nat.primeFactors_prime_pow ha.ne' p2,
    Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) p19,
    Nat.primeFactors_prime_pow hh.ne' p181,
    Nat.factorization_mul n2 (mul_ne_zero n19 n181), Nat.factorization_mul n19 n181,
    p2.factorization_pow, p19.factorization_pow, p181.factorization_pow]
  have hs : ({2} : Finset ℕ) ∪ ({19} ∪ {181}) = {2, 19, 181} := by decide
  rw [hs, Finset.prod_insert (by decide : (2 : ℕ) ∉ ({19, 181} : Finset ℕ)),
    Finset.prod_insert (by decide : (19 : ℕ) ∉ ({181} : Finset ℕ)), Finset.prod_singleton]
  simp [Finsupp.add_apply, mul_assoc]
