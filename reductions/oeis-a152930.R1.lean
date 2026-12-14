import OMAStatements.S_oeis_a152930

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a152930.R1: Barker's recurrence and generating function for the chained polygonal sets of A152930

A152930 counts the sets at each location between two sets of the Hausdorff metric geometry defined by
`k` chained 4-gonal polygonal components.  Colin Barker's conjectures of Jul 09 2020, whose
definition here is the entry's own Maple program over the reals, are the two conjuncts of `main`:

* `H1`: `a(n) = 25a(n-1) - a(n-2)` for `n >= 3`.
* `H2`: `(Sum a(n) X^n) * (1 - 25X + X^2) = X(7 + X)` as formal power series over `R`.

`H1` is the recurrence at the range where all three indices are terms of the offset-`1` sequence;
`H2` is the generating function with the denominator cleared.  The recurrence alone and the series
identity are separate statements about the same terms.
-/

namespace OMA.R_oeis_a152930_R1

open OMA.S_oeis_a152930

/-- Step H1: the recurrence from n >= 3 -/
def H1 : Prop :=
  (∀ n : ℕ, 3 ≤ n → a n = 25 * a (n - 1) - a (n - 2))

/-- Step H2: the generating function over the reals -/
def H2 : Prop :=
  PowerSeries.mk a * (1 - 25 * PowerSeries.X + PowerSeries.X ^ 2) = PowerSeries.X * (7 + PowerSeries.X)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152930.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a152930_R1
