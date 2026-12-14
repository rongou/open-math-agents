import OMAStatements.S_oeis_a090315

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a090315.R1: the nonzero and the zero terms split into the two infinitude claims

A090315: `a n` is the least `k` such that `k` and its digit reversal both have exactly `n`
divisors, or `0` when there is none. The conjecture is that there are infinitely many nonzero terms
and infinitely many zeros, stated as the conjunction of
`Set.Infinite {n | 0 < n ∧ hasReversibleDivisorCount n}` and
`Set.Infinite {n | 0 < n ∧ ¬ hasReversibleDivisorCount n}`.

The two halves are opposed in nature and neither helps the other:

* `H1` (infinitely many solved `n`): for infinitely many divisor counts `n` some `k` and its reversal
  both have `n` divisors. The construction here is arithmetic (products of primes with controlled
  exponents, plus a palindrome trick), and it is not known to reach every `n`.
* `H2` (infinitely many `n` with no such `k`): for infinitely many `n` no number and its reversal
  share the divisor count `n`. Ruling out a whole class of integers is a different kind of argument,
  and the entry gives no mechanism for it.

`main` pairs the two halves of the conjunction.

-/

namespace OMA.R_oeis_a090315_R1

open OMA.S_oeis_a090315

/-- Infinitely many divisor counts are attained by some k and its reversal. -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | 0 < n ∧ hasReversibleDivisorCount n}

/-- Infinitely many divisor counts are attained by no k and its reversal. -/
def H2 : Prop :=
  Set.Infinite {n : ℕ | 0 < n ∧ ¬ hasReversibleDivisorCount n}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090315.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a090315_R1
