import Mathlib

/-!
# A227281: first primes of arithmetic progressions of 5 primes with common difference 30

Source: https://oeis.org/A227281
Credit: @MechaVanguard

The OEIS entry carries the comment this statement formalises:

  The minimal possible difference in an AP-k is conjectured to be k# for all k > 7.

Here `k#` is the primorial, the product of all primes at most `k`, and an AP-k with
common difference `d` is a sequence `p, p + d, ..., p + (k - 1) * d` of `k` primes
(allowing the degenerate case where the progression starts at a small prime).

Saying that `k#` is the minimal possible difference means exactly two things:
it is attained (there is an AP-k of primes with difference `k#`), and no AP-k of
primes has a smaller common difference.
-/

namespace OMA.S_oeis_a227281

/-- The primorial `k#`: the product of all primes at most `k`. -/
def primorial (k : ℕ) : ℕ := ((Finset.range (k + 1)).filter Nat.Prime).prod id

/-- There is an arithmetic progression of `k` primes with common difference `d`. -/
def HasAPDifference (k d : ℕ) : Prop :=
  ∃ p : ℕ, ∀ i : ℕ, i < k → Nat.Prime (p + i * d)

/-- A227281: the minimal possible difference in an AP-k is conjectured to be `k#` for all
`k > 7`: the value `k#` is attained, and every AP-k of primes has difference at least `k#`. -/
theorem main :
    ∀ k : ℕ, 7 < k →
      HasAPDifference k (primorial k) ∧ ∀ d : ℕ, HasAPDifference k d → primorial k ≤ d := by
  sorry

end OMA.S_oeis_a227281
