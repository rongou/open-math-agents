import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R2_H3_R1

/- Same statement as a step proved earlier (reuse-library: e396-carry-of-digit). -/

/-- A base-`p` digit of `n` that is at least `p / 2` gives a carry at the next position. -/
lemma carry_of_digit : ∀ p n : ℕ, p.Prime → (∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)) →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  intro p n hp hr
  obtain ⟨r, h⟩ := hr
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  have := Nat.mul_le_mul_left (p ^ r) h
  nlinarith [Nat.zero_le (n % p ^ r)]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R2_H3_R1.H1 := carry_of_digit
