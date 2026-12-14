import OMAStatements.S_oeis_a352298

-- Reduction oeis-a352298.R1 of A352298: every n ≥ 2 is the number of odd-prime representations of some m.
-- Credit: @corentingenton
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! `H1` is the finite range `2 ≤ n ≤ 60` (an explicit `m ≤ 1518` with exactly `n` representations
exists for every such `n`); `H2` is the open tail `n > 60`. -/

namespace OMA.R_oeis_a352298_R1

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 60 → ∃ m : ℕ, OMA.S_oeis_a352298.oddPrimeWays m = n

def H2 : Prop := ∀ n : ℕ, 60 < n → ∃ m : ℕ, OMA.S_oeis_a352298.oddPrimeWays m = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352298.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 60 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a352298_R1
