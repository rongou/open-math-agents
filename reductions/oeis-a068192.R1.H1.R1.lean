import OMAReductions.R_oeis_a068192_R1

-- Reduction oeis-a068192.R1.H1.R1 of step oeis-a068192.R1.H1
-- Credit: @dreadloop

namespace OMA.R_oeis_a068192_R1_H1_R1

open OMA.S_oeis_a068192

/-- The lower half of the finite range: every term below `500` is prime. -/
def H1 : Prop := ∀ n : ℕ, n < 500 → (aSeq n).Prime

/-- The upper half of the finite range: every term from `500` below `1000` is prime. -/
def H2 : Prop := ∀ n : ℕ, 500 ≤ n → n < 1000 → (aSeq n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a068192_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n < 500
  · exact h1 n h
  · exact h2 n (Nat.le_of_not_lt h) hn

end OMA.R_oeis_a068192_R1_H1_R1
