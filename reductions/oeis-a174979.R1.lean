import OMAStatements.S_oeis_a174979

-- Reduction oeis-a174979.R1 of A174979: for every n ≥ 1, n^3 padded on both sides by cubic digits (0, 1, 8) gives a prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `6`. `H1` is the finite range, with witnesses `11, 811, 271, 641, 12511, 2161`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a174979_R1

open OMA.S_oeis_a174979

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∃ u v : List ℕ, CubicDigits u ∧ CubicDigits v ∧ (concat u n v).Prime

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 6 < n → ∃ u v : List ℕ, CubicDigits u ∧ CubicDigits v ∧ (concat u n v).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174979.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 6
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a174979_R1
