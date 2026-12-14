import OMAStatements.S_oeis_a066065

-- Reduction oeis-a066065.R1 of A066065: for every prime p ≥ 5 some prime q < p makes the concatenation pq prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `31`. `H1` is the finite range, with least witnesses `q = 3, 3, 3, 7, 3, 3, 3, 3, 3` for `p = 5, ..., 31`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a066065_R1

open OMA.S_oeis_a066065

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 31 → ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime

/-- The open tail. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 31 < p → ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066065.main := by
  intro h1 h2 p hp h5
  by_cases h : p ≤ 31
  · exact h1 p hp h5 h
  · exact h2 p hp (by omega)

end OMA.R_oeis_a066065_R1
