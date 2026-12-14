import OMAStatements.S_oeis_a124352

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a124352.R1: the three conjectured recurrences for the directed Hamiltonian paths on the n-antiprism

A124352 counts the directed Hamiltonian paths on the n-antiprism graph.  The entry's formula section
records three conjectures, the three conjuncts of `main`:

* `H1`: the order-9 linear recurrence, for `n > 11`.
* `H2`: the denominator-cleared identity, `a n - 5a(n-1) + 6a(n-2) + 4a(n-3) - 7a(n-4) -
  5a(n-5) + 5a(n-6) + 3a(n-7) - a(n-8) - a(n-9) = numerator n`, for every `n`.
* `H3`: the inhomogeneous recurrence with the quadratic term, for `n >= 9`.

`H1` is homogeneous and `H3` carries a polynomial in `n`; they have different orders and neither
follows from the other.  `H2` is the coefficient identity the entry states next to them.  Each range
starts where every term of its recurrence is defined.
-/

namespace OMA.R_oeis_a124352_R1

open OMA.S_oeis_a124352

/-- Step H1: the order-9 recurrence for n > 11 -/
def H1 : Prop :=
  (∀ n : Nat, 11 < n → a n = 5 * a (n-1) - 6 * a (n-2) - 4 * a (n-3) + 7 * a (n-4) + 5 * a (n-5) - 5 * a (n-6) - 3 * a (n-7) + a (n-8) + a (n-9))

/-- Step H2: the numerator identity for the cleared generating function -/
def H2 : Prop :=
  (∀ n : Nat, a n - 5*a (n-1) + 6*a (n-2) + 4*a (n-3) - 7*a (n-4) - 5*a (n-5) + 5*a (n-6) + 3*a (n-7) - a (n-8) - a (n-9) = numerator n)

/-- Step H3: the inhomogeneous recurrence with the quadratic term, for n >= 9 -/
def H3 : Prop :=
  (∀ n : Nat, 9 ≤ n → a n = 2 * a (n-1) + 3 * a (n-2) - 2 * a (n-3) - 6 * a (n-4) - 4 * a (n-5) - a (n-6) + 672 * (n : Int) - 1376 - 72 * (n : Int)^2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a124352.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a124352_R1
