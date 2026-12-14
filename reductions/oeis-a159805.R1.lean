import OMAStatements.S_oeis_a159805

-- Reduction oeis-a159805.R1 of A159805: for every m ≥ 1 there is a prime p with (2m)^2 - (2m-1) ≤ p < (2m)^2.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `200`. `H1` is the finite range, with an explicit prime witness in the window for each `m ≤ 200` (the largest prime below `(2m)^2`).
`H2` is the open tail.
-/

namespace OMA.R_oeis_a159805_R1

open OMA.S_oeis_a159805

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 200 → 1 ≤ a m

/-- The open tail. -/
def H2 : Prop := ∀ m : ℕ, 200 < m → 1 ≤ a m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159805.main := by
  intro h1 h2 m hm
  by_cases h : m ≤ 200
  · exact h1 m hm h
  · exact h2 m (by omega)

end OMA.R_oeis_a159805_R1
