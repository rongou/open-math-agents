import OMAReductions.R_oeis_a340539_R1

-- Step oeis-a340539.R1.H1: hypothesis H1 of reduction oeis-a340539.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := ∃ p q : ℕ, Good 1 p q

theorem OMA.solution : OMA.R_oeis_a340539_R1.H1 := by
  have h_main : ∃ (p q : ℕ), OMA.S_oeis_a340539.Good 1 p q := by
    use 3, 7
    constructor
    · -- Prove that 3 is a prime number.
      decide
    constructor
    · -- Prove that 7 is a prime number.
      decide
    constructor
    · -- Prove that 10 ^ (1 - 1) ≤ 3.
      norm_num [Nat.pow_succ, Nat.mul_succ]
    constructor
    · -- Prove that 3 < 10 ^ 1.
      norm_num [Nat.pow_succ, Nat.mul_succ]
    constructor
    · -- Prove that 10 ^ (1 - 1) ≤ 7.
      norm_num [Nat.pow_succ, Nat.mul_succ]
    constructor
    · -- Prove that 7 < 10 ^ 1.
      norm_num [Nat.pow_succ, Nat.mul_succ]
    constructor
    · -- Prove that (3 * 10 ^ 1 + 7).Prime.
      norm_num [Nat.prime_iff]
      <;> decide
    · -- Prove that (7 * 10 ^ 1 + 3).Prime.
      norm_num [Nat.prime_iff]
      <;> decide
  
  -- The main goal is directly derived from the existence statement.
  simpa [OMA.R_oeis_a340539_R1.H1] using h_main
