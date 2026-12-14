import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors

/-!
# How to know if a random natural number is a probable semiprime?

Source: https://mathoverflow.net/questions/466919
Credit: @yhay81

The question asks about recognizing semiprimes `n = p * q` (products of two
primes) and their divisor structure. We formalize the exact divisor set,
divisor count, and Euler totient of a squarefree semiprime `p * q`:
for any two distinct prime numbers `p ≠ q`,
1. `(p * q).divisors = {1, p, q, p * q}`,
2. `(p * q).divisors.card = 4`,
3. `Nat.totient (p * q) = (p - 1) * (q - 1)`.
-/

namespace OMA.S_mo_466919

theorem main :
    ∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → p ≠ q →
      (p * q).divisors = {1, p, q, p * q} ∧
      (p * q).divisors.card = 4 ∧
      Nat.totient (p * q) = (p - 1) * (q - 1) := by
  sorry

end OMA.S_mo_466919
