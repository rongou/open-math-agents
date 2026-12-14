import OMAStatements.S_oeis_a239367

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a239367.R1: the closed form, recurrence and generating function of the odd bisection of A238315

A239367 is the odd-indexed bisection `a(n) = b(2n - 1)` of the oscillating sequence A238315.  Colin
Barker's conjectures of Dec 30 2014 are the three conjuncts of `main`:

* `H1`: `27 a(n) = -1 + 4^n - 12n + 36n^2` for `n >= 1`, the closed form with the division cleared.
* `H2`: `a(n) = 6a(n-1) - 8a(n-2) - 2a(n-3) + 9a(n-4) - 4a(n-5)` for `n >= 6`.
* `H3`: the generating function, stated as `(Sum a(n) x^n) * (x-1)^3 (4x-1) = -x(7x^2 + 2x - 1)` in
  the formal power series over `Z`.

`H1` is the closed form, `H2` the recurrence where all five earlier indices are at least the offset
`1`, and `H3` the generating function with the denominator cleared.
-/

namespace OMA.R_oeis_a239367_R1

open PowerSeries

open OMA.S_oeis_a239367

/-- Step H1: the closed form with the division by 27 cleared -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → 27 * a n = -1 + 4 ^ n - 12 * n + 36 * (n : ℤ) ^ 2)

/-- Step H2: the order-five recurrence from n >= 6 -/
def H2 : Prop :=
  (∀ n : ℕ, 6 ≤ n → a n = 6 * a (n - 1) - 8 * a (n - 2) - 2 * a (n - 3) + 9 * a (n - 4) - 4 * a (n - 5))

/-- Step H3: the generating function in PowerSeries Z -/
def H3 : Prop :=
  mk (fun n => if n = 0 then 0 else a n) * ((X - 1) ^ 3 * (4 * X - 1)) = (-X * (7 * X ^ 2 + 2 * X - 1) : PowerSeries ℤ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a239367.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a239367_R1
