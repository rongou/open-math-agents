import OMAReductions.R_oeis_a109326_R1

/-!
# Climbing `oeis-a109326.R1.H1`: split its set membership into its two conjuncts

The step asserts that the closed-form number
`(∑ k ∈ range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82` lies in
`{m | 0 < m ∧ numPal m = n}`.  That is a conjunction: positivity of the
proposed number, and the greedy palindrome count of that number being `n`.

The first conjunct is arithmetic (the sum of powers of ten is at least `100`
and the `n - 82` correction is truncated at zero); the second is the content of
the conjecture.  Splitting the conjunction is the same shape as the accepted
split of a membership `0 ≤ r ∧ 100 ≤ ncard r`.
-/

namespace OMA.R_oeis_a109326_R1_H1_R1

open OMA.S_oeis_a109326

/-- The proposed number is positive. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → 0 < (∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82

/-- The proposed number needs exactly `n` greedy palindromes. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    numPal ((∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82) = n

theorem main : H1 → H2 → OMA.R_oeis_a109326_R1.H1 := by
  rintro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a109326_R1_H1_R1
