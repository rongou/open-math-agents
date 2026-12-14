import OMAStatements.S_oeis_a306615

/-! Reduction of A306615 (for n at least 4 some prime divisor p of some n^k - 1 has 2n - p prime) to the finite range n at most 300 and the open tail n greater than 300. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a306615_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 4 ≤ n → ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ p ∣ n ^ k - 1 ∧ (2 * n - p).Prime

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 4 ≤ n → ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ p ∣ n ^ k - 1 ∧ (2 * n - p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306615.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a306615_R1
