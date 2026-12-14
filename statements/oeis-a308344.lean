import Mathlib

/-!
# A308344: a(n) = (A001359(n+1)^2 - 1)/24, where A001359 = lesser of twin primes; or: pentagonal numbers (A000326) whose indices are twin ranks (A002822).

Source: https://oeis.org/A308344
Credit: @jagraj28

Source (OEIS A308344, entry by M. F. Hasler and A. Dinculescu, Jul 04 2019):
  Name: a(n) = (A001359(n+1)^2 - 1)/24, where A001359 = lesser of twin primes; or: pentagonal
  numbers (A000326) whose indices are twin ranks (A002822).
  Formula: a(n) = (A001359(n+1)^2 - 1)/24 = A000326(A002822(n)).
  Comment: This sequence seems to play an important role in studying the twin prime conjecture.

The comment is an informal remark with no precise mathematical claim; the statement formalizes
the claim the entry makes, namely that its two descriptions agree:
(A001359(n+1)^2 - 1)/24 = A000326(A002822(n)) for every n >= 1.

Interpretation choices:
- Offset 1, as in the entry: n >= 1. A001359 and A002822 also have offset 1, so their k-th term
  (k >= 1) is `Nat.nth _ (k - 1)` (Mathlib's `Nat.nth` is 0-indexed).
- A001359 (lesser of twin primes): primes p such that p + 2 is prime, in increasing order.
- A002822: numbers m such that 6m-1, 6m+1 are twin primes, i.e. both prime (m >= 1 is required
  explicitly; for m = 0 the truncated subtraction would not give 6m - 1 = -1).
- A000326(k) = k(3k-1)/2.
- The division by 24 is natural-number division, as written in the entry (it is exact here).
-/

namespace OMA.S_oeis_a308344

/-- `p` is a lesser twin prime: `p` and `p + 2` are both prime. -/
def IsLesserTwinPrime (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

/-- A001359(k) for k >= 1: the k-th lesser twin prime. -/
noncomputable def A001359 (k : ℕ) : ℕ := Nat.nth IsLesserTwinPrime (k - 1)

/-- `m` is a twin rank (A002822): `6m-1` and `6m+1` are both prime. -/
def IsTwinRank (m : ℕ) : Prop := 1 ≤ m ∧ (6 * m - 1).Prime ∧ (6 * m + 1).Prime

/-- A002822(k) for k >= 1: the k-th number m such that 6m-1, 6m+1 are twin primes. -/
noncomputable def A002822 (k : ℕ) : ℕ := Nat.nth IsTwinRank (k - 1)

/-- A000326: pentagonal numbers k(3k-1)/2. -/
def A000326 (k : ℕ) : ℕ := k * (3 * k - 1) / 2

/-- For every n >= 1, (A001359(n+1)^2 - 1)/24 = A000326(A002822(n)). -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → (A001359 (n + 1) ^ 2 - 1) / 24 = A000326 (A002822 n) := by
  sorry

end OMA.S_oeis_a308344
