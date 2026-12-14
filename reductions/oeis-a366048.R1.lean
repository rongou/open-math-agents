import OMAStatements.S_oeis_a366048

-- Reduction oeis-a366048.R1 of A366048: For n >= 1, a(n) is the least k >= 1 such that 1/d(k) + ... + 1/d(k + n - 1) is an integer, d(i) = A000005(i).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Separate the finite range `n ≤ 50` from the open tail.

* `H1` is the conjecture for `1 ≤ n ≤ 50`. It is a finite check with explicit windows (the least
  `k` is at most 8392 in this range), each divisor count certified from a factorization.
* `H2` is the open core: every window length `n > 50` admits an integral sum. That needs control
  of exact divisor counts on long blocks of consecutive integers.
-/

namespace OMA.R_oeis_a366048_R1

/-- The conjecture for window lengths `1 ≤ n ≤ 50`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 50 → ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ,
    ∑ i ∈ Finset.range n, (1 : ℚ) / (Nat.divisors (k + i)).card = C

/-- The open tail: window lengths `n > 50`. -/
def H2 : Prop :=
  ∀ n : ℕ, 50 < n → ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ,
    ∑ i ∈ Finset.range n, (1 : ℚ) / (Nat.divisors (k + i)).card = C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366048.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 50
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a366048_R1
