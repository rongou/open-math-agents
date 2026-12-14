import OMAStatements.S_oeis_a390352

-- Reduction oeis-a390352.R1 of A390352: Least positive integer m such that (2*n-1)*(prime(m)+prime(m+1)+prime(m+2)) = prime(k)+prime(k+1)+prime(k+2) for some k > 0.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The conjecture is the conjunction of two claims indexed by `m > 1`, one for even `m` and one for odd
`m`. They are attacked by different means and neither implies the other, so the first split is the
one the source itself makes.

The even case is then split once more, at `m = 2`. `P 2` is the only family whose elements are a
single prime gap apart (`P (m+1)` is built from `P m` by adding one more consecutive prime), so the
`m = 2` claim is the base case of the induction on `m` in the even branch, and it is the case the
OEIS entry itself needs: `a(n)` is defined through three consecutive primes, and `P 3` is odd `m`,
so it sits in `H3`.

`main` is the case split: `m = 2`, then even `m >= 4`, then odd `m`.
-/

open OMA.S_oeis_a390352

namespace OMA.R_oeis_a390352_R1

/-- The even case at `m = 2`: every positive rational is a ratio of two sums of two consecutive
primes. -/
def H1 : Prop :=
  ∀ r : ℚ, 0 < r → ∃ p ∈ P 2, ∃ q ∈ P 2, r = (p : ℚ) / q

/-- The even case for `m >= 4`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Even m → 2 < m →
    ∀ r : ℚ, 0 < r → ∃ p ∈ P m, ∃ q ∈ P m, r = (p : ℚ) / q

/-- The odd case: every ratio of two positive odd integers is a ratio of two elements of `P m`. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ∀ a b : ℕ, Odd a → Odd b →
    ∃ p ∈ P m, ∃ q ∈ P m, (a : ℚ) / b = (p : ℚ) / q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a390352.main := by
  intro h1 h2 h3 m hm
  constructor
  · intro hev r hr
    rcases eq_or_lt_of_le (show 2 ≤ m by omega) with h | h
    · rw [← h]
      exact h1 r hr
    · exact h2 m hm hev h r hr
  · intro hod a b ha hb
    exact h3 m hm hod a b ha hb

end OMA.R_oeis_a390352_R1
