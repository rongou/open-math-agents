import OMAStatements.S_oeis_a238879

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a238879.R1: Stephan's Catalan and A002054 split of the row sums of A238762

A238879 is the sequence of row sums of the generalized ballot triangle A238762.  Ralf Stephan's
conjecture of Mar 14 2014 splits the sequence on its parity, the two conjuncts of `main`:

* `H1`: `a(2n) = catalan n` for every `n`.
* `H2`: `a(2n + 1) = A002054 n` for `n >= 1`.

`H1` is the even part, which is the Catalan numbers with the offset `0` of A000108; `H2` is the odd
part, which is `binomial(2n+1, n-1)` with the offset `1` of A002054, so it is stated from `n >= 1`.
Together they give every index exactly once.
-/

namespace OMA.R_oeis_a238879_R1

open OMA.S_oeis_a238879

/-- Step H1: the even part a(2n) is the n-th Catalan number -/
def H1 : Prop :=
  (∀ n : ℕ, a (2 * n) = catalan n)

/-- Step H2: the odd part a(2n+1) is A002054(n) for n >= 1 -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → a (2 * n + 1) = A002054 n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238879.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238879_R1
