import OMAStatements.S_oeis_a328279

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a328279.R1: Barker's denominator-cleared series and recurrence for A328279

A328279 lists the least positive member of each cycle of the digit-sum map of A329623.  Barker's
generating function, stated coefficientwise after multiplying by `(1-x)(1+x^4)(1-10x^4)`, and the
recurrence it gives are the two conjuncts of `main`:

* `H1`: the denominator-cleared series equals the numerator.
* `H2`: `a(n) = a(n-1) + 9a(n-4) - 9a(n-5) + 10a(n-8) - 10a(n-9)` for `n > 17`.

`H1` is the identity on the coefficients; `H2` is the order-nine recurrence in the positive
indexing.  The index `17` is where the entry's data begin to satisfy it.
-/

namespace OMA.R_oeis_a328279_R1

open OMA.S_oeis_a328279

/-- Step H1: the denominator-cleared generating function -/
def H1 : Prop :=
  (∀ n : ℕ, lag n 0 - lag n 1 - 9*lag n 4 + 9*lag n 5 - 10*lag n 8 + 10*lag n 9 = numerator n)

/-- Step H2: the recurrence for n > 17 -/
def H2 : Prop :=
  (∀ n : ℕ, 17 < n → a n = a (n-1) + 9*a (n-4) - 9*a (n-5) + 10*a (n-8) - 10*a (n-9))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328279.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a328279_R1
