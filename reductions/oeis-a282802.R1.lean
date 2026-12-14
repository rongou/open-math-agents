import OMAStatements.S_oeis_a282802

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a282802.R1: Barker's four formulas for the Rule 507 x-axis reading

A282802 reads the x-axis of the Rule 507 cellular automaton from the left edge to the origin, in
base 2.  Colin Barker's conjectures of Feb 22 2017 are the four conjuncts of `main`:

* `H1`: for even `n > 1`, `a(n) = 2^(n+1) - 1`.
* `H2`: for odd `n > 1`, `a(n) = 2 (2^n - 2) / 3`.
* `H3`: `a(n) = 5a(n-2) - 4a(n-4)` for `n > 3`.
* `H4`: the generating function with the denominator cleared in `PowerSeries Z`.

`H1` and `H2` are the two parity cases of the closed form, `H3` the recurrence in steps of two and
`H4` the generating function.  Each range is the one the entry states.
-/

namespace OMA.R_oeis_a282802_R1

open PowerSeries

open OMA.S_oeis_a282802

/-- Step H1: the closed form on even n > 1 -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℤ) = 2 ^ (n + 1) - 1)

/-- Step H2: the closed form on odd n > 1 -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℤ) = 2 * (2 ^ n - 2) / 3)

/-- Step H3: the step-two recurrence for n > 3 -/
def H3 : Prop :=
  (∀ n : ℕ, 3 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4))

/-- Step H4: the generating function in PowerSeries Z -/
def H4 : Prop :=
  PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) = 1 + X + 2 * X ^ 2 - X ^ 3 + 4 * X ^ 5

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a282802.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a282802_R1
