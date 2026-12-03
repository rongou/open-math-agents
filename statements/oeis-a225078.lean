import Mathlib

/-!
# A225078: Numbers n such that n^2+1 and (n+1)^2-2 are both prime.

Source: https://oeis.org/A225078
Credit: @CrimsonSithria

The entry calls these integers "prime limits of the Legendré conjecture": the two polynomials are
the endpoints adjacent to the interval `(n², (n+1)²)` in Legendre's conjecture. Its data begins
`1, 2, 4, 6, 14, 20, 26, 36, 54, 74, ...`.

The entry does not record a proved finiteness or infinitude theorem. The open assertion implicit
in the sequence is therefore stated here in the standard way for such OEIS prime-filter entries:
there are infinitely many positive integers `n` for which both `n² + 1` and `(n+1)² - 2` are
prime.

Conventions:
* `n` ranges over natural numbers. The sequence has offset `1`, and requiring `n² + 1` prime
  already excludes `n = 0`.
* The subtraction in `(n+1)² - 2` is natural-number subtraction, exactly as written in the
  decimal computations of the entry. For positive `n` it is ordinary integer subtraction because
  `(n+1)² ≥ 4`.
-/

namespace OMA.S_oeis_a225078

/-- The conjecture implicit in OEIS A225078: infinitely many integers have both endpoint
expressions prime. -/
theorem main : Set.Infinite {n : ℕ | (n ^ 2 + 1).Prime ∧ ((n + 1) ^ 2 - 2).Prime} := by
  sorry

end OMA.S_oeis_a225078
