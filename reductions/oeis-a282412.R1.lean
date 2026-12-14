import OMAStatements.S_oeis_a282412

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a282412.R1: Barker's closed form, recurrence and generating function for the Rule 467 x-axis reading

A282412 reads the x-axis of the Rule 467 cellular automaton from the origin to the right edge, in
base 10.  Colin Barker's conjectures of Feb 15 2017 are the three conjuncts of `main`:

* `H1`: `a(n) = (1 + (-1)^n)(10^(1+n) - 1) / 18` for `n > 1`.
* `H2`: `a(n) = 101a(n-2) - 100a(n-4)` for `n > 3`.
* `H3`: the generating function with the denominator cleared in `PowerSeries Z`.

`H1` is the closed form with the integer division left exact as the entry states it, `H2` the
recurrence in steps of two, and `H3` the generating function.  The three ranges are the entry's own.
-/

namespace OMA.R_oeis_a282412_R1

open PowerSeries

open OMA.S_oeis_a282412

/-- Step H1: the closed form for n > 1 -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → (a n : ℤ) = (1 + (-1 : ℤ) ^ n) * (10 ^ (1 + n) - 1) / 18)

/-- Step H2: the step-two recurrence for n > 3 -/
def H2 : Prop :=
  (∀ n : ℕ, 3 < n → (a n : ℤ) = 101 * a (n - 2) - 100 * a (n - 4))

/-- Step H3: the generating function in PowerSeries Z -/
def H3 : Prop :=
  PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) = 1 + 10 * X + 10 * X ^ 2 - 1010 * X ^ 3 + 1000 * X ^ 5

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a282412.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a282412_R1
