import OMAStatements.S_oeis_a098700

-- Reduction oeis-a098700.R1 of A098700: every even k > 2 is an arithmetic derivative.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `12`. `H1` is the finite range, with witnesses `x = 4, 9, 15, 21, 35` for `k = 4, 6, 8, 10, 12`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a098700_R1

open OMA.S_oeis_a098700

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ k : ℕ, 2 < k → k ≤ 12 → Even k → ∃ x : ℕ, arithDeriv x = k

/-- The open tail. -/
def H2 : Prop := ∀ k : ℕ, 12 < k → Even k → ∃ x : ℕ, arithDeriv x = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a098700.main := by
  intro h1 h2 k hk he
  by_cases h : k ≤ 12
  · exact h1 k hk h he
  · exact h2 k (by omega) he

end OMA.R_oeis_a098700_R1
