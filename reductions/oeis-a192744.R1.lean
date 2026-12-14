import OMAStatements.S_oeis_a192744

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a192744.R1: Mathar's two recurrences for A192744

A192744 is the constant term of the reduction of the recursively defined polynomial `p(n,x)` by
`x^2 -> x + 1`.  R. J. Mathar recorded two linear recurrences with polynomial coefficients, the
two conjuncts of `main`:

* `H1`: the four-term recurrence of May 04 2014, from `n >= 4`.
* `H2`: the three-term recurrence of Dec 16 2015, from `n >= 3`.

Each range starts where every term of the recurrence exists.  The two recurrences have different
orders and different coefficient polynomials; neither follows from the other.
-/

namespace OMA.R_oeis_a192744_R1

open Polynomial

open OMA.S_oeis_a192744

/-- Step H1: the recurrence of May 2014, from n >= 4 -/
def H1 : Prop :=
  (∀ n : ℕ, 4 ≤ n → a n + (-(n : ℤ) - 2) * a (n - 1) + 2 * ((n : ℤ) - 1) * a (n - 2) + 3 * a (n - 3) + (-(n : ℤ) + 2) * a (n - 4) = 0)

/-- Step H2: the recurrence of December 2015, from n >= 3 -/
def H2 : Prop :=
  (∀ n : ℕ, 3 ≤ n → (-(n : ℤ) + 2) * a n + ((n : ℤ) ^ 2 - (n : ℤ) - 1) * a (n - 1) + (-(n : ℤ) ^ 2 + 3 * (n : ℤ) - 3) * a (n - 2) - ((n : ℤ) - 1) ^ 2 * a (n - 3) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192744.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a192744_R1
