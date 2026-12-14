import OMAReductions.R_Erdos945_erdos_945_variants_constant_R1

-- Shorter proof: ported from the twin step Erdos945.erdos_945.R1.H2 (identical hypothesis statement).

/-! The prime factorization of a squarefree integer has only exponents one. -/
-- Credit: 
theorem OMA.solution : OMA.R_Erdos945_erdos_945_variants_constant_R1.H2 := by
  intro n hn
  rw [Erdos945.τ, Nat.card_divisors hn.ne_zero]
  apply Finset.prod_eq_pow_card
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
