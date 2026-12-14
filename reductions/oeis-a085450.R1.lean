import OMAStatements.S_oeis_a085450

-- Reduction oeis-a085450.R1 of A085450: for every n ≥ 1 some m > 1 divides prime(1)^n + ... + prime(m)^n.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `3`. `H1` is the finite range, with witnesses `m = 23, 19, 25` for `n = 1, 2, 3` (the next value, `a(4) = 2951`, is left to the tail).
`H2` is the open tail.
-/

namespace OMA.R_oeis_a085450_R1

open OMA.S_oeis_a085450

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Finset.Icc 1 m, pr k ^ n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Finset.Icc 1 m, pr k ^ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085450.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a085450_R1
