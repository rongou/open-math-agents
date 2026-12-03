import OMAStatements.S_oeis_a330077

-- Reduction oeis-a330077.R1 of oeis-a330077.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (5040 < n, n ≤ 20000); H2 is the open tail n > 20000.
-- Search (kit/search/b30.py): holds for 5041 ≤ n ≤ 30000 (float64, min margin d(n) − H(n) ≈ 0.46 at n = 7560; exact Fraction recheck below margin 1e-6, never triggered).
-- H1 is the finite range n ≤ 20000; H2 (n > 20000) is the open tail.

namespace OMA.R_oeis_a330077_R1

open OMA.S_oeis_a330077

/-- Finite range: the statement for `5040 < n` and `n ≤ 20000`. -/
def H1 : Prop := ∀ n : ℕ, 5040 < n → n ≤ 20000 → H n < (n.divisors.card : ℚ)

/-- Open tail: the statement for every `n > 20000`. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → H n < (n.divisors.card : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330077.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a330077_R1
