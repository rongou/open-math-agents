import OMAStatements.S_oeis_a281146

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a281146.R1: Barker's four formulas for the Rule 515 x-axis reading

A281146 reads the x-axis of the Rule 515 cellular automaton from the origin to the right edge, in
base 10 with the origin most significant.  Colin Barker's four conjectures of Feb 22 2017 are the
four conjuncts of `main`:

* `H1`: for even `n > 1`, `a(n) = 100 (10^n - 1) / 99`.
* `H2`: for odd `n > 1`, `a(n) = 100 (10^n - 10) / 99`.
* `H3`: `a(n) = 10a(n-1) + a(n-2) - 10a(n-3)` for `n > 2`.
* `H4`: the generating function with the denominator cleared.

`H1` and `H2` are the closed forms on the two parities; `H3` is the recurrence that carries the
sequence and `H4` the generating function as a series over `Z`.  Nothing is weakened and no range is
shortened.
-/

namespace OMA.R_oeis_a281146_R1

open PowerSeries

open OMA.S_oeis_a281146

/-- Step H1: the closed form on even n > 1 -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = 100 * (10 ^ n - 1) / 99)

/-- Step H2: the closed form on odd n > 1 -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = 100 * (10 ^ n - 10) / 99)

/-- Step H3: the recurrence from n > 2 -/
def H3 : Prop :=
  (∀ n : ℕ, 2 < n → a n = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3))

/-- Step H4: the generating function in PowerSeries Z -/
def H4 : Prop :=
  (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X)) = (1 - X ^ 2 + 100 * X ^ 4 : PowerSeries ℤ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a281146.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a281146_R1
