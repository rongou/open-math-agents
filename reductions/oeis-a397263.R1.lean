import OMAStatements.S_oeis_a397263

-- Reduction oeis-a397263.R1 of oeis-a397263.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/b31.py): holds for n ≤ 10^6 (gmpy2 BPSW, deterministic below 2^64).
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a397263_R1

open OMA.S_oeis_a397263

/-- Finite range: the statement for `0 < n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 10000 → min (nextprime (n * n) - n * n) ((n + 1) * (n + 1) - prevprime ((n + 1) * (n + 1))) ≤ n

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → min (nextprime (n * n) - n * n) ((n + 1) * (n + 1) - prevprime ((n + 1) * (n + 1))) ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397263.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a397263_R1
