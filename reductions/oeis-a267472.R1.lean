import OMAStatements.S_oeis_a267472

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a267472.R1: Barker's two identities for A267472

A267472 counts the four-letter words on `0..n` in which, after the first adjacent repeat, the
remaining letters stay below the repeated one.  Colin Barker's identities of Feb 05 2018 are the
two conjuncts of `main`:

* `H1`: `(1-x)^5 A(x)` has the numerator `12, 2, 14, -5, 1` on the coefficients where it is
  supported.
* `H2`: `coeff (t+6) = 5 coeff (t+5) - 10 coeff (t+4) + 10 coeff (t+3) - 5 coeff (t+2) +
  coeff (t+1)` for every `t`.

`H1` is the series after clearing the denominator; `H2` is the order-five recurrence it gives in
the positive indexing of the sequence.
-/

namespace OMA.R_oeis_a267472_R1

open OMA.S_oeis_a267472

/-- Step H1: the identity (1-x)^5 A(x) = numerator -/
def H1 : Prop :=
  (∀ m, coeff m - 5*shift coeff 1 m + 10*shift coeff 2 m - 10*shift coeff 3 m + 5*shift coeff 4 m - shift coeff 5 m = numerator m)

/-- Step H2: the order-5 recurrence in positive indexing -/
def H2 : Prop :=
  (∀ t, coeff (t+6) = 5*coeff (t+5) - 10*coeff (t+4) + 10*coeff (t+3) - 5*coeff (t+2) + coeff (t+1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267472.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a267472_R1
