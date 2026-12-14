import OMAStatements.S_oeis_a218086

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a218086.R1: the completeness of the Mersenne exponents 2, 3, 5, 17, 127 split into the two inclusions

A218086 lists the exponents `n` for which `2^n - 1` and `2^pi(n) - 1` both have at most two
divisors (i.e. are 1 or prime), with `pi` the prime counting function; the data are
`2, 3, 5, 17, 127` and the entry conjectures that this list is complete.

Splitting the set equality gives two independent claims:

* `H1` (exhaustiveness): every `n` in the set is one of `2, 3, 5, 17, 127`. Passing the test forces
  both `n` and the index `pi(n)` to be Mersenne exponents, and no other such pair is known below
  `24036584`; covering all `n` is the open half.
* `H2` (the five witnesses): `2, 3, 5, 17, 127` satisfy both divisibility conditions, a finite
  computation with `2^n - 1` at these small values (`3, 7, 31, 131071, 2^127 - 1`).

`main` is `Set.Subset.antisymm`.

-/

namespace OMA.R_oeis_a218086_R1

open OMA.S_oeis_a218086

/-- Any exponent passing the divisor test is in the list: the exhaustive half. -/
def H1 : Prop :=
  {n : ℕ | IsTerm n} ⊆ ({2, 3, 5, 17, 127} : Set ℕ)

/-- The five listed exponents pass the divisor test: the finite verification. -/
def H2 : Prop :=
  ({2, 3, 5, 17, 127} : Set ℕ) ⊆ {n : ℕ | IsTerm n}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a218086.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a218086_R1
