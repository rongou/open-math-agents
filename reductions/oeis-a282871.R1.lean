import OMAStatements.S_oeis_a282871

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a282871.R1: Barker's generating function, closed form and recurrence for the Rule 617 x-axis reading

A282871 reads the x-axis of the Rule 617 cellular automaton from the left edge to the origin, in
base 10.  Colin Barker's conjectures of Mar 06 2017 are the three conjuncts of `main`:

* `H1`: the generating function with the denominator cleared in `PowerSeries Z`.
* `H2`: `a(n) = (-2000 + 99(-10)^n + 101 * 10^n) / 1800` for `n > 3`.
* `H3`: `a(n) = a(n-1) + 100a(n-2) - 100a(n-3)` for `n > 4`.

`H1` is the series, `H2` the closed form with the exact division by 1800, and `H3` the order-three
recurrence.  The entry numbers the generating function first, so the steps keep that order.
-/

namespace OMA.R_oeis_a282871_R1

open PowerSeries

open OMA.S_oeis_a282871

/-- Step H1: the generating function in PowerSeries Z -/
def H1 : Prop :=
  PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 10 * X) * (1 + 10 * X)) = 1 - X - 89 * X ^ 2 + 90 * X ^ 3 + 9 * X ^ 4 + 100 * X ^ 6

/-- Step H2: the closed form for n > 3 -/
def H2 : Prop :=
  (∀ n : ℕ, 3 < n → (a n : ℤ) = (-2000 + 99 * (-10 : ℤ) ^ n + 101 * 10 ^ n) / 1800)

/-- Step H3: the order-three recurrence for n > 4 -/
def H3 : Prop :=
  (∀ n : ℕ, 4 < n → (a n : ℤ) = a (n - 1) + 100 * a (n - 2) - 100 * a (n - 3))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a282871.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a282871_R1
