import OMAReductions.R_oeis_a292084_R2

-- Reduction oeis-a292084.R2.H2.R1 of the existence half of A292084.
-- Credit: @eilamc14
-- q = 3 gives the witness p = 3n - 2 whenever that number is prime. The remaining n are those for which 3n - 2 is composite.

namespace OMA.R_oeis_a292084_R2_H2_R1

open OMA.S_oeis_a292084

def H1 : Prop := ∀ n : ℕ, 1 < n → (3 * n - 2).Prime →
  ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ (3 * n - 2).Prime →
  ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

theorem main : H1 → H2 → OMA.R_oeis_a292084_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : (3 * n - 2).Prime
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a292084_R2_H2_R1

-- ci recheck

-- ci recheck 2
