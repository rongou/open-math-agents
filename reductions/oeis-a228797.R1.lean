import OMAStatements.S_oeis_a228797

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a228797.R1: Barker's coefficient identity and closed form for A228797

A228797 counts the two-row binary arrays with top left entry one whose horizontally adjacent or
northwest-to-southeast adjacent entries are never both one.  Colin Barker's two conjectures of
Sep 13 2018 are the two conjuncts of `main`:

* `H1`: `(1-x-3x^2-x^3) A(x)` has the coefficients `0, 2, 0, 0, ...`, i.e. `productCoeff n` is 2
  at `n = 1` and 0 elsewhere.
* `H2`: `a(n) = (-2(-1)^n + (1-sqrt 2)^n + (1+sqrt 2)^n) / 2` for every `n >= 1`.

`H1` is the generating function after clearing its denominator; `H2` is the closed form it
implies.  The first is a statement about the series, the second about the terms.
-/

namespace OMA.R_oeis_a228797_R1

open OMA.S_oeis_a228797

/-- Step H1: the denominator-cleared generating function -/
def H1 : Prop :=
  (∀ n : Nat, productCoeff n = (if n = 1 then 2 else 0))

/-- Step H2: the closed form with the two powers of 1 +- sqrt 2 -/
def H2 : Prop :=
  (∀ n : Nat, 1 ≤ n → (a n : ℝ) = closedForm n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228797.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a228797_R1
