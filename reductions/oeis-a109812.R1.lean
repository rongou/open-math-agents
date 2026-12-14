import OMAStatements.S_oeis_a109812
import Mathlib.Tactic

-- Reduction oeis-a109812.R1 of A109812: a(1)=1; thereafter a(n) = smallest positive integer not among the earlier terms of the sequence such that a(n) and a(n-1) have no
-- Credit: @Maticfu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A109812: splitting the two recorded observations

The entry (David Broadhurst, 2022) makes two separate statements about the greedy sequence
`a(n)` = least positive integer not used before and bit-disjoint from `a(n-1)`:

* `a(n)/n` is bounded ("it is probably less than 4 for all n"),
* `n/a(n)` is unbounded.

They are logically independent: boundedness from above governs how far the sequence can stray to
the right of the diagonal, unboundedness of `n/a(n)` says it returns to the diagonal infinitely
often. `main` is only the observation that the two halves of the recorded statement are exactly
these two propositions, so closing both closes A109812.

Data note: over the first 10^4 terms of the b-file the ratio `a(n)/n` stays below 3.54, so the
sharper reading `a n ≤ 4 * n` is consistent with the data, but the reduction keeps the entry's
existential form as the hypothesis.

*References:*
- [A109812](https://oeis.org/A109812)
-/

namespace OMA.R_oeis_a109812_R1

open OMA.S_oeis_a109812

/-- The sequence does not escape to the right of the diagonal linearly: `a(n) = O(n)`. -/
def H1 : Prop := ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ C * n

/-- The sequence returns to the diagonal infinitely often: `n / a(n)` is unbounded. -/
def H2 : Prop := ∀ C : ℝ, 0 < C → ∃ n : ℕ, 1 ≤ n ∧ C * a n < n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109812.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a109812_R1
