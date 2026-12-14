import OMAStatements.S_oeis_a133710

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a133710.R1: Barker's recurrence and generating function for column 3 of A133709

A133710 is column `l = 3` of the triangle A133709 of labelled covers.  Colin Barker's two
conjectures of Apr 03 2020 are the two conjuncts of `main`:

* `H1`: `a(n) = 7a(n-1) - 21a(n-2) + 35a(n-3) - 35a(n-4) + 21a(n-5) - 7a(n-6) + a(n-7)` for
  `n >= 8`.
* `H2`: the generating function
  `(Sum a(n) x^n) * (1 - x)^7 = x^2 (3 + 14x - 51x^2 + 60x^3 - 31x^4 + 6x^5)` over `Q`.

`H1` is the recurrence with the binomial coefficients of a seventh difference, and `H2` is the
generating function with the denominator cleared.  The sequence has offset `1`; the range `n >= 8`
of the recurrence is the first one where all seven earlier terms exist.
-/

namespace OMA.R_oeis_a133710_R1

open OMA.S_oeis_a133710

/-- Step H1: the order-seven recurrence from n >= 8 -/
def H1 : Prop :=
  (∀ n : ℕ, 8 ≤ n → a n = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7))

/-- Step H2: the generating function with the denominator (1-x)^7 -/
def H2 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ)) * (1 - PowerSeries.X) ^ 7 = PowerSeries.X ^ 2 * (3 + 14 * PowerSeries.X - 51 * PowerSeries.X ^ 2 + 60 * PowerSeries.X ^ 3 - 31 * PowerSeries.X ^ 4 + 6 * PowerSeries.X ^ 5)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133710.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a133710_R1
