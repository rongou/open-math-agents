import OMAStatements.S_oeis_a301601

-- Reduction oeis-a301601.R1 of A301601: Numbers k such that k^6 can be written as a sum of 11 positive 6th powers.
-- Credit: @corentingenton
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! `H1` is the exceptional value 35 (a finite search: every entry lies in [1, 34]; an exhaustive
search finds no representation, also confirmed by an independent meet-in-the-middle enumeration).
`H2` is the finite range 35 < k ≤ 82, where explicit eleven-term certificates exist for every k.
`H3` is the open tail k > 82. -/

namespace OMA.R_oeis_a301601_R1

def H1 : Prop := ¬ OMA.S_oeis_a301601.IsTerm 35

def H2 : Prop := ∀ k : ℕ, 35 < k → k ≤ 82 → OMA.S_oeis_a301601.IsTerm k

def H3 : Prop := ∀ k : ℕ, 82 < k → OMA.S_oeis_a301601.IsTerm k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a301601.main := by
  intro h1 h2 h3
  refine ⟨h1, fun k hk => ?_⟩
  rcases Nat.lt_or_ge 82 k with h | h
  · exact h3 k h
  · exact h2 k hk h

end OMA.R_oeis_a301601_R1
