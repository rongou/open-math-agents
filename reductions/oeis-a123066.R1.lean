import OMAStatements.S_oeis_a123066

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a123066.R1: sign changes of the Liouville-type difference split into the two sides

A123066: `a n = #{2 ≤ k ≤ n : omega(k) odd} - #{2 ≤ k ≤ n : omega(k) even}`, a walk whose steps are
`+1` for an odd number of distinct prime factors and `-1` for an even one. The conjecture is that the
sign changes infinitely often, stated as
`(∀ N, ∃ n ≥ N, a n < 0) ∧ (∀ N, ∃ n ≥ N, 0 < a n)`.

The two directions are different mathematics, and neither implies the other:

* `H1` (negative side): the walk is negative above every bound. The steps are governed by the
  parity of `omega`, whose mean is `1/2`; the negative excursions correspond to the ranges where the
  odd-`omega` numbers are scarce.
* `H2` (positive side): the walk is positive above every bound — the mirror statement, with the
  scarce side being the even-`omega` numbers. The recorded first sign change at `n = 52` and the
  second at `n = 7954` show how thin the control is.

`main` pairs the two, since the target is their conjunction.

-/

namespace OMA.R_oeis_a123066_R1

open OMA.S_oeis_a123066

/-- The sequence is negative above every bound. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ a n < 0

/-- The sequence is positive above every bound. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a123066.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a123066_R1
