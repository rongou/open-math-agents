import OMAStatements.S_oeis_a137938

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a137938.R1: McRae's census of the 6- and 7-diagonal points in the regular 30k-gon

A137938 counts the interior intersection points of the diagonals of a regular `n`-gon by the
number of diagonals through them.  Graeme McRae's comment of Feb 23 2008 states, for `n = 30k`,
the total number of points where 6 or 7 diagonals meet, the two parity cases of that split, and
the absence of any more crowded interior point away from the centre.  The four assertions are the
four conjuncts of `main`:

* `H1`: `count6 (30k) + count7 (30k) = 5 * (30k)`.
* `H2`: for odd `k`, 6 diagonals meet at `4 * (30k)` points and 7 at `30k` points.
* `H3`: for even `k`, no point has exactly 6 diagonals and `5 * (30k)` points have exactly 7.
* `H4`: every interior point other than the centre lies on at most 7 diagonals.

`H1` is the total; `H2` and `H3` are the two parity cases it splits into; `H4` is the separate
bound.  Nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a137938_R1

open OMA.S_oeis_a137938

/-- Step H1: the 5n points where 6 or 7 diagonals meet -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → count6 (30 * k) + count7 (30 * k) = 5 * (30 * k))

/-- Step H2: k odd: 6 diagonals at 4n points and 7 at n points -/
def H2 : Prop :=
  (∀ k : ℕ, 1 ≤ k → Odd k → count6 (30 * k) = 4 * (30 * k) ∧ count7 (30 * k) = 30 * k)

/-- Step H3: k even: no 6-diagonal points and 7 diagonals at 5n points -/
def H3 : Prop :=
  (∀ k : ℕ, 1 ≤ k → Even k → count6 (30 * k) = 0 ∧ count7 (30 * k) = 5 * (30 * k))

/-- Step H4: no interior point other than the centre has more than 7 diagonals -/
def H4 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ p ∈ pts (30 * k), p ≠ 0 → mult (30 * k) p ≤ 7)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a137938.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a137938_R1
