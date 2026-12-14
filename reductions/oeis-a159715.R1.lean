import OMAStatements.S_oeis_a159715

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a159715.R1: Barker's generating function, closed form and recurrence for A159715

A159715 counts the permutations of two indistinguishable copies of `1..n` in a circle with exactly
one local maximum.  Colin Barker's three conjectures of Mar 23 2018 are the three conjuncts of
`main`:

* `H1`: `(Sum_n a(n) x^n) * (1 - 3x)^2 = 2x^2 (2 - 3x)` as formal power series over `Q`.
* `H2`: `a(n) = 2 * 3^(n-2) * n` for `n > 1`.
* `H3`: `a(n) = 6a(n-1) - 9a(n-2)` for `n > 3`.

`H1` is the generating function with the denominator cleared; `H2` is the closed form it expands to
and `H3` is the linear recurrence with constant coefficients.  The three are stated with the ranges
the entry gives.
-/

namespace OMA.R_oeis_a159715_R1

open PowerSeries

open OMA.S_oeis_a159715

/-- Step H1: the denominator-cleared generating function -/
def H1 : Prop :=
  (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 3 * X) ^ 2 = 2 * X ^ 2 * (2 - 3 * X))

/-- Step H2: the closed form 2 * 3^(n-2) * n -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → a n = 2 * 3 ^ (n - 2) * (n : ℤ))

/-- Step H3: the recurrence from n > 3 -/
def H3 : Prop :=
  (∀ n : ℕ, 3 < n → a n = 6 * a (n - 1) - 9 * a (n - 2))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a159715.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a159715_R1
