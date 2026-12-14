import Mathlib

/-!
# A081053: Sum of a prime and the square of a prime

Source: https://oeis.org/A081053 , https://oeis.org/A109136
Credit: @markbentzjr

The OEIS entry consists of the integers representable as `p + q ^ 2` with `p` and `q` prime.
Its only comment is the phrase "Suggested by a Goldbach-type conjecture"; that phrase does not
itself supply quantifiers. The classical Goldbach-type conjecture for this representation concerns
large even integers outside the residue class `1` modulo `3`. The related entry A109136 records
its coherent disjunctive form explicitly: every sufficiently large even integer is congruent to
`1` modulo `3`, is a perfect square, or is a sum of a prime and the square of a prime. We adopt
that standard corrected reading. The perfect-square alternative is necessary because when
`n = m ^ 2` and `n = p + q ^ 2`, the additive prime factors as `p = (m - q) * (m + q)`, so
primality of `p` forces the exceptional factorization `m - q = 1`.

Conventions:
- `IsPrimePlusPrimeSquare n` uses `p` for the additive prime and `q` for the squared prime. The
  two primes are not required to be distinct: neither the OEIS formula nor the standard
  representation imposes distinctness.
- "Sufficiently large" is encoded in the standard way as `∃ N, ∀ n ≥ N`. No explicit threshold
  is supplied by the source.
- The theorem keeps the source's three-way disjunction rather than contraposing it into an
  implication for non-squares outside the exceptional residue class.
- A109136 also says that its thirteen displayed nonsquare exceptions are believed to be the only
  exceptions. That stronger finite-exception refinement is not part of the theorem here; the
  theorem is the eventual Goldbach-type assertion suggested by A081053.
- Odd integers are outside the eventual conjecture: in an odd representation one of the two
  primes must be `2`, so those representations form only sparse exceptional families. They are
  still part of the OEIS sequence when they occur.
- A finite Python enumeration of `IsPrimePlusPrimeSquare` reproduces the A081053 data exactly
  through `108` (all 68 displayed terms and no others up to that bound). The same enumeration
  reproduces the thirteen displayed A109136 nonsquare exceptions through `100000`.
-/

namespace OMA.S_oeis_a081053

/-- `n` is a sum of a prime `p` and the square of a prime `q`. -/
def IsPrimePlusPrimeSquare (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q ^ 2

/-- The corrected Goldbach-type disjunction for sums of a prime and the square of a prime. -/
theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    n % 3 = 1 ∨ IsSquare n ∨ IsPrimePlusPrimeSquare n := by
  sorry

end OMA.S_oeis_a081053
