import Mathlib

/-!
# A252838: Halved final even terms after Yellowstone primes

Source: https://oeis.org/A252838
-- Credit: @julianibarz

Statement:
If the conjecture in OEIS A252837 is true, then for every n >= 25, a(n) = prime(n + 1).
Here A252838 (offset 1) is defined from the Yellowstone permutation c = A098550 as follows:
for each position k >= 1 where c(k) is prime (ordered by increasing k), if c(k + 1) is even
and c(k + 1), c(k + 3), ..., c(k + (2 * r - 1)) are even while c(k + (2 * r + 1)) is odd,
then the corresponding term is c(k + (2 * r - 1)) / 2; if c(k + 1) is odd, the term is 0.
The conjecture in A252837 states that for every prime term c(k) >= 43 of A098550:
(1) c(k + 1) is even;
(2) c(k + (2 * r - 1)) = 2 * q for a prime q > c(k), where r is the maximal run length above;
(3) if c(k) >= 97, then q is the next prime after c(k).

Conventions:
- A098550 (the Yellowstone permutation) has offset 1: c(1) = 1, c(2) = 2, c(3) = 3, and for
  k >= 4, c(k) is the least positive integer not yet used with gcd(c(k), c(k - 2)) > 1 and
  gcd(c(k), c(k - 1)) = 1. We build prefixes of length k + 3 via sInf; yellowstone 0 = 0 is a
  placeholder outside the domain.
- A252838 has offset 1 (%O 1,2). The published terms and Reinhard Zumkeller's Haskell program
  in A252837 use Yellowstone order. The n-th term (n >= 1) corresponds to the n-th index k >= 1
  where A098550(k) is prime. We use k for the Yellowstone position in the term definition and
  the A252837 comments, and n for its rank among prime positions in the A252838 formula.
  The a(n) in clause (2) of A252837 denotes the run count at k.
- The run ends at the first odd term among c(k + 1), c(k + 3), and subsequent odd offsets.
  isEvenRunLen k r records the preceding r even terms and the odd terminator. The A252837
  hypothesis supplies a terminator at each prime value at least 43. The 13 prime values below
  43 have finite runs by direct computation. The infimum is 0 when c(k + 1) is odd and
  defaults to 0 for an empty set.
- prime n = Nat.nth Nat.Prime (n - 1) is the 1-indexed n-th prime, so prime 1 = 2 and
  prime (n + 1) = Nat.nth Nat.Prime n (e.g. prime 26 = 101 at n = 25).
-/

namespace OMA.S_oeis_a252838

/-- The next term of the Yellowstone permutation A098550 after the prefix `L` (in index order). -/
noncomputable def nextYellowstone (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧
    1 < Nat.gcd m (L.getD (L.length - 2) 0) ∧
    Nat.gcd m (L.getD (L.length - 1) 0) = 1}

/-- The first `k + 3` terms of the Yellowstone permutation A098550. -/
noncomputable def yellowstonePrefix : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | k + 1 => yellowstonePrefix k ++ [nextYellowstone (yellowstonePrefix k)]

/-- The `n`-th term of the Yellowstone permutation A098550 (offset 1; `0` at `n = 0`). -/
noncomputable def yellowstone (n : ℕ) : ℕ :=
  if n = 0 then 0 else (yellowstonePrefix (n - 3)).getD (n - 1) 0

/-- `isEvenRunLen k r` holds when `r` is the maximal count of consecutive even terms
`A098550(k + 1), A098550(k + 3), ..., A098550(k + (2 * r - 1))`, i.e., those `r` terms are even
and `A098550(k + (2 * r + 1))` is odd. -/
def isEvenRunLen (k r : ℕ) : Prop :=
  (∀ j < r, Even (yellowstone (k + 2 * j + 1))) ∧ Odd (yellowstone (k + 2 * r + 1))

/-- The number of terms before the first odd term among `A098550(k + 1), A098550(k + 3), ...`.
The infimum of the empty set defaults to `0`. -/
noncomputable def evenRunLen (k : ℕ) : ℕ :=
  sInf {r : ℕ | Odd (yellowstone (k + 2 * r + 1))}

/-- The `n`-th position `k ≥ 1` (1-indexed) at which `A098550(k)` is prime. -/
noncomputable def primePos (n : ℕ) : ℕ :=
  Nat.nth (fun k => 1 ≤ k ∧ Nat.Prime (yellowstone k)) (n - 1)

/-- The A252838 value associated with a prime position `k` in A098550. -/
noncomputable def a252838At (k : ℕ) : ℕ :=
  let r := evenRunLen k
  if r = 0 then 0 else yellowstone (k + (2 * r - 1)) / 2

/-- OEIS A252838(n), offset 1 (`n ≥ 1`; `0` at `n = 0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else a252838At (primePos n)

/-- The `n`-th prime number (1-indexed: `prime 1 = 2`, `prime 2 = 3`, ...). -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- The conjecture in the comments of OEIS A252837. -/
def conjectureA252837 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Nat.Prime (yellowstone k) → 43 ≤ yellowstone k →
    Even (yellowstone (k + 1)) ∧
    ∃ r q : ℕ, isEvenRunLen k r ∧ Nat.Prime q ∧ yellowstone k < q ∧
      yellowstone (k + (2 * r - 1)) = 2 * q ∧
      (97 ≤ yellowstone k → ∀ p : ℕ, Nat.Prime p → yellowstone k < p → q ≤ p)

theorem main : conjectureA252837 → ∀ n : ℕ, 25 ≤ n → a n = prime (n + 1) := by
  sorry

end OMA.S_oeis_a252838
