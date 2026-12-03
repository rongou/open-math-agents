import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R3.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R3.H3.R3
-- Credit: @ProprietorIvan
-- H1 := ∀ p n r : ℕ, p.Prime → 1 ≤ r → p ≤ 2 * ((n / p ^ r) % p) →     ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R3.H1 := by
  intro p n r _ hr h
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  have := Nat.mul_le_mul_left (p ^ r) h
  nlinarith [Nat.zero_le (n % p ^ r)]

