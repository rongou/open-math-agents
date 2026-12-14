import OMAStatements.S_oeis_a162417

-- Reduction oeis-a162417.R1 of A162417: for n ≥ 2 the gap from the largest prime below n^2 to the next prime is less than 2n.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `100`. `H1` is the finite range, with the explicit primes on both sides of each square `n^2`, `2 ≤ n ≤ 100`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a162417_R1

open OMA.S_oeis_a162417

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n p q : ℕ, 2 ≤ n → n ≤ 100 → IsGreatest {r : ℕ | r.Prime ∧ r < n ^ 2} p → IsLeast {r : ℕ | r.Prime ∧ p < r} q → q - p < 2 * n

/-- The open tail. -/
def H2 : Prop := ∀ n p q : ℕ, 100 < n → IsGreatest {r : ℕ | r.Prime ∧ r < n ^ 2} p → IsLeast {r : ℕ | r.Prime ∧ p < r} q → q - p < 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a162417.main := by
  intro h1 h2 n p q hn hp hq
  by_cases h : n ≤ 100
  · exact h1 n p q hn h hp hq
  · exact h2 n p q (by omega) hp hq

end OMA.R_oeis_a162417_R1
