import OMAStatements.S_oeis_a295741

-- Reduction oeis-a295741.R1 of oeis-a295741.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 100); H2 is the open tail n > 100.
-- Search (kit/search/b29.py): holds for n ≤ 300 using gmpy2 probable-prime tests on d + p#/d (min witness d ≤ p^2/4); witnesses are probable primes, not certified.
-- H1 is the finite range n ≤ 100; H2 (n > 100) is the open tail.

namespace OMA.R_oeis_a295741_R1

open OMA.S_oeis_a295741

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ d : ℕ, d ∣ primorial (pr n) ∧ (d + primorial (pr n) / d).Prime ∧ d < pr n ^ 2

/-- Open tail: the statement for every `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ d : ℕ, d ∣ primorial (pr n) ∧ (d + primorial (pr n) / d).Prime ∧ d < pr n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295741.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a295741_R1
