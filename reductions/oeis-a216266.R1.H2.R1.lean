import OMAReductions.R_oeis_a216266_R1

-- Reduction oeis-a216266.R1.H2.R1 of step oeis-a216266.R1.H2.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite part n ≤ 1000; H2 is the open tail n > 1000.
-- Search (kit/search/a216266.py, gmpy2 next_prime): [n^3, n^3+n] holds a prime for every 23 < n ≤ 10^6.
-- H1 is the finite range 300 < n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a216266_R1_H2_R1



/-- Finite part: the step for `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1000 → 300 < n → ∃ p : ℕ, p.Prime ∧ n ^ 3 ≤ p ∧ p ≤ n ^ 3 + n

/-- Open tail: the step for `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → 300 < n → ∃ p : ℕ, p.Prime ∧ n ^ 3 ≤ p ∧ p ≤ n ^ 3 + n

theorem main : H1 → H2 → OMA.R_oeis_a216266_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 1000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a216266_R1_H2_R1
