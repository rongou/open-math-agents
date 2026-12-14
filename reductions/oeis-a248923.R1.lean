import OMAStatements.S_oeis_a248923

-- Reduction oeis-a248923.R1 of oeis-a248923.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 400); H2 is the open tail n > 400.
-- Search (kit/search/b24.py, exact integers): a witness k < 10^6 exists for n ≤ 433; n = 434 is the first n with no witness below 10^6 (unresolved, not a counterexample).
-- H1 is the finite range n ≤ 400; H2 (n > 400) is the open tail.

namespace OMA.R_oeis_a248923_R1

open OMA.S_oeis_a248923

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 400`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 400 → ∃ k : ℕ, n ≤ k ∧ IsSquare ((pr n : ℤ) * (pr k : ℤ) - (pr (n + k) : ℤ))

/-- Open tail: the statement for every `n > 400`. -/
def H2 : Prop := ∀ n : ℕ, 400 < n → ∃ k : ℕ, n ≤ k ∧ IsSquare ((pr n : ℤ) * (pr k : ℤ) - (pr (n + k) : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248923.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 400
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a248923_R1
