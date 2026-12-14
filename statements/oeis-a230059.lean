import Mathlib

/-!
# A230059: Conjectural number of irreducible zeta values of weight 2n+1 and depth three

Source: https://oeis.org/A230059
Credit: @ValueMoonLab

The OEIS entry records Broadhurst–Kreimer's conjectured forms:
`a(n) = [((n-1)^2 - 1)/12]` for `n > 1` (with `a(1) = 0`) and the equivalent
ordinary generating function `x^5*(1+x-x^2)/((1-x)*(1-x^2)*(1-x^3))`.
Mathlib has no notion of "irreducible multiple zeta value", so the sequence
is stated through the two conjectured forms: `a` is defined by the closed
form, and `main` asserts that its ordinary generating function equals the
rational function given in the OEIS entry (denominator cleared). A person
reviews the translation before merging.
-/

namespace OMA.S_oeis_a230059

/-- The conjectured Broadhurst–Kreimer closed form `floor(((n-1)^2 - 1)/12)`,
with the natural value `a 0 = 0` matching the constant term of the generating
function. -/
def a (n : ℕ) : ℕ :=
  (((n - 1) ^ 2 - 1) / 12)

/-- The conjectured generating function from the OEIS entry, with the
denominator cleared so the equality lives in `PowerSeries ℤ`. -/
theorem main :
    ((1 - PowerSeries.X) * (1 - PowerSeries.X^2) * (1 - PowerSeries.X^3) *
      (PowerSeries.mk (fun n => (a n : ℤ)) : PowerSeries ℤ)) =
      PowerSeries.X^5 * (1 + PowerSeries.X - PowerSeries.X^2) := by
  sorry

end OMA.S_oeis_a230059
