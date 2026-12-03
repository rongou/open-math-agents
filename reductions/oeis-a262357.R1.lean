import OMAStatements.S_oeis_a262357

-- Reduction oeis-a262357.R1 of oeis-a262357.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 500); H2 is the open tail n > 500.
-- Search (kit/search/b27.py, exact integers): both parts hold for n ≤ 1500 (exact counts).
-- H1 is the finite range n ≤ 500; H2 (n > 500) is the open tail.

namespace OMA.R_oeis_a262357_R1

open OMA.S_oeis_a262357

/-- Finite range: the statement for `0 < n` and `n ≤ 500`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 500 → (0 < a n ∧ (a n = 1 → (∃ k m : ℕ, m ∈ ({1, 3, 11, 43, 547, 763, 1739, 6783} : Finset ℕ) ∧ n = 4 ^ k * m)))

/-- Open tail: the statement for every `n > 500`. -/
def H2 : Prop := ∀ n : ℕ, 500 < n → (0 < a n ∧ (a n = 1 → (∃ k m : ℕ, m ∈ ({1, 3, 11, 43, 547, 763, 1739, 6783} : Finset ℕ) ∧ n = 4 ^ k * m)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262357.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 500
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a262357_R1
