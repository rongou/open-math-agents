import Mathlib

/-!
# A341516: the reduced Collatz map conjugated by unary-binary encoding

Source: https://oeis.org/A341516 , https://oeis.org/A014682 , https://oeis.org/A156552 ,
https://oeis.org/A005940
Credit: @markbentzjr

The OEIS page states: "Collatz-conjecture can be formulated via this sequence by postulating
that all iterations of a(n), starting from any n > 1, will eventually end reach the cycle
[2, 3]."

Conventions:
- `collatzT` is A014682, the reduced Collatz map `m ↦ m / 2` for even `m` and
  `m ↦ (3 * m + 1) / 2` for odd `m`.
- `Nat.primeFactorsList n` is the increasing list of prime factors of `n`, with multiplicity.
  In A156552, the `i`-th entry `p` of that list (with `i` counted from zero) contributes
  `2 ^ (π'(p) + i)`, where `π'(p) = Nat.primeCounting' p` is the number of primes strictly
  below `p`.
- A005940 is the Doudna sequence. To evaluate it at `n`, the binary digits of `n - 1` are read
  from least to most significant: a zero advances the current prime index, while a one multiplies
  the accumulator by the current prime. The index is zero-based, so the first prime is
  `Nat.nth Nat.Prime 0 = 2`.
- A341516 is exactly `A005940(1 + A014682(A156552(n)))`, the second formula on the OEIS page.
- The target cycle `[2, 3]` is written as membership in the finite set `{2, 3}`. The quantifier
  `2 ≤ n` is the source's `n > 1`.
-/

namespace OMA.S_oeis_a341516

/-- The `j`-th prime, counted from zero: `kthPrime 0 = 2`, `kthPrime 1 = 3`. -/
noncomputable def kthPrime (j : ℕ) : ℕ :=
  Nat.nth Nat.Prime j

/-- Decode binary digits, least significant digit first, for the Doudna sequence. A zero advances
the prime index; a nonzero digit multiplies the accumulator by the current prime. -/
noncomputable def doudnaDecode : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | b :: rest, j, acc =>
      if b = 0 then doudnaDecode rest (j + 1) acc else doudnaDecode rest j (acc * kthPrime j)

/-- A005940, the Doudna sequence: decode the binary expansion of `n - 1`. -/
noncomputable def a005940 (n : ℕ) : ℕ :=
  doudnaDecode (Nat.digits 2 (n - 1)) 0 1

/-- A156552: unary-encoded compressed prime factorization. -/
def a156552 (n : ℕ) : ℕ :=
  (n.primeFactorsList.mapIdx fun i p => 2 ^ (Nat.primeCounting' p + i)).sum

/-- A014682: the reduced Collatz or `3x + 1` function. -/
def collatzT (m : ℕ) : ℕ :=
  if m % 2 = 0 then m / 2 else (3 * m + 1) / 2

/-- A341516: the reduced Collatz map conjugated by the unary-binary encoding. -/
noncomputable def a (n : ℕ) : ℕ :=
  a005940 (1 + collatzT (a156552 n))

/-- The OEIS formulation of the Collatz conjecture through this conjugated map. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, (a^[k]) n ∈ ({2, 3} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a341516
