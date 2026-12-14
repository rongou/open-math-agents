import OMAStatements.S_oeis_a223907

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a223907.R1: Barker's closed form and generating function for the poly-Cauchy numbers of A223907

A223907 is the poly-Cauchy number `hat c_4^(-n)` of the second kind, in the offset `1` of the
entry.  Colin Barker's conjecture of Mar 31 2013 has two parts, the two conjuncts of `main`:

* `H1`: `a(n) = 3 * 2^(1+n) + 3 * 2^(1+2n) + 11 * 3^n + 5^n` for `n >= 1`.
* `H2`: the generating function with the denominator cleared,
  `A * (2x-1)(3x-1)(4x-1)(5x-1) = -2x(1440x^3 - 1346x^2 + 396x - 37)` in `PowerSeries Z`.

`H1` is the closed form as a sum of four powers with the coefficients of the entry, `H2` the
generating function whose denominators are the four linear factors.  Both are stated for the whole
range of the entry.
-/

namespace OMA.R_oeis_a223907_R1

open PowerSeries

open OMA.S_oeis_a223907

/-- Step H1: the closed form as a sum of four powers -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → a n = 3 * 2 ^ (1 + n) + 3 * 2 ^ (1 + 2 * n) + 11 * 3 ^ n + 5 ^ n)

/-- Step H2: the generating function with the four linear factors -/
def H2 : Prop :=
  A * ((2 * X - 1) * (3 * X - 1) * (4 * X - 1) * (5 * X - 1)) = -2 * X * (1440 * X ^ 3 - 1346 * X ^ 2 + 396 * X - 37)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223907.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a223907_R1
