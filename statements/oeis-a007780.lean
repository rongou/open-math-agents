import Mathlib

/-!
# A007780: Losing initial configurations in 2-hole Tchuka Ruma.

Source: https://oeis.org/A007780
Credit: @vivanpoddar

The sequence (offset 1) begins 1, 2, 3, 6, 9, 11, 18, 20, 27, 30, 54, 81, 162, 168, ...
The entry records the following conjectures (Colin Barker, Jan 25 2018):
  (F1) a(n) = 3*a(n-2) for n>16.
  (F2) G.f.: x*(1 + 2*x - 7*x^5 - 9*x^6 - 13*x^7 - 27*x^8 - 30*x^9 - 27*x^10 - 9*x^11 - 75*x^13 - 243*x^14 - 18*x^15) / (1 - 3*x^2).

Reading: the sequence is taken to be the one given by the terms a(1), ..., a(16) of the
DATA section and the conjectured recurrence (F1) for n >= 17 (with a(n) = 0 below the offset),
and the theorem states that the conjectured generating function (F2) is the generating function
of this sequence. The identity is stated after multiplying by the denominator of (F2).

Numerical check (Python): the recurrence with these initial terms reproduces all 38 terms
of the DATA section, and the expansion of (F2) agrees with it for the first 200 coefficients.
-/

namespace OMA.S_oeis_a007780

open PowerSeries

/-- A007780: the initial terms of the entry and the conjectured recurrence (F1) for `n ≥ 17`. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 6
  | 5 => 9
  | 6 => 11
  | 7 => 18
  | 8 => 20
  | 9 => 27
  | 10 => 30
  | 11 => 54
  | 12 => 81
  | 13 => 162
  | 14 => 168
  | 15 => 243
  | 16 => 486
  | n + 17 => 3 * a (n + 15)

/-- The conjectured generating function (F2). -/
theorem main :
    PowerSeries.mk a * (1 - 3 * X ^ 2) = (X * (1 + 2 * X - 7 * X ^ 5 - 9 * X ^ 6 - 13 * X ^ 7 - 27 * X ^ 8 - 30 * X ^ 9 - 27 * X ^ 10 - 9 * X ^ 11 - 75 * X ^ 13 - 243 * X ^ 14 - 18 * X ^ 15) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a007780
