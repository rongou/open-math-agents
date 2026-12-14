import Mathlib

/-!
# A104772: Goldbach encoding of positive integers

Source: https://oeis.org/A104772 , https://oeis.org/A104774 , https://oeis.org/A020481 ,
https://oeis.org/A020482
Credit: @markbentzjr

The OEIS page states: "Encoding of positive integers based on the Goldbach conjecture, see
A104774 for decoding: A104774(A104772(n))=n;".

Conventions:
- The Goldbach pair used for `2 * k` is the one in the OEIS formula:
  `A020481(k)` is the least prime `p` for which `2 * k - p` is prime, and `A020482(k)` is the
  greatest such prime. We select the greatest prime summand directly as `a020482 k`; when a
  Goldbach pair exists, its complement `a020481 k` is the least prime summand. The product is
  unchanged by writing the pair in this order.
- `a020482` is implemented with the total function `Nat.findGreatest`. If no Goldbach
  pair exists it returns `0`, making the product zero. Thus the encoder is a total function
  without presupposing the Goldbach conjecture, and the round-trip assertion below is the
  conjectural correctness of the encoding.
- For odd `n > 2`, the defining recursion says `a(n) = 2 * a(n + 1)`. Since `n + 1` is even,
  we unfold that single recursion step and use the Goldbach product for `(n + 1) / 2` directly.
  At `0` (outside the positive-indexed source sequence) the encoder is arbitrarily but harmlessly
  extended by `0`.
- A104774 treats an odd semiprime `p * q` by returning `p + q`. Here `p` is recovered as
  `Nat.minFac n` and `q` as `n / Nat.minFac n`; this also covers squares of primes.
- The halving recursion in A104774 is written with fuel. Starting with fuel `n` is enough because
  every recursive even step halves the input; the zero-fuel fallback is not reached on the
  intended recursion. The base values at `0, 1, 2, 3, 4` are `0, 1, 2, 0, 4`, extending the
  positive-indexed OEIS definition at `0` by zero.
-/

namespace OMA.S_oeis_a104772

/-- A020482: the greatest prime `q ≤ 2 * k` such that `2 * k - q` is also prime,
or `0` if no such prime exists. -/
def a020482 (k : ℕ) : ℕ :=
  Nat.findGreatest (fun p => p.Prime ∧ (2 * k - p).Prime) (2 * k)

/-- A020481: the complementary smaller Goldbach summand when a pair exists. -/
def a020481 (k : ℕ) : ℕ :=
  2 * k - a020482 k

/-- A104772, with the single odd-index recursion step unfolded as described above. -/
def a104772 (n : ℕ) : ℕ :=
  if n ≤ 2 then n
  else if n % 2 = 1 then
    let k := (n + 1) / 2
    2 * (a020481 k * a020482 k)
  else
    let k := n / 2
    a020481 k * a020482 k

/-- For an odd semiprime, the sum of its two prime factors; otherwise zero. -/
def oddSemiprimeSum (n : ℕ) : ℕ :=
  if n % 2 = 1 ∧ (n.factorization.sum fun _ e => e) = 2 then n.minFac + n / n.minFac else 0

/-- The even-branch adjustment in A104774: subtract one from a nonzero recursive value,
but keep zero zero. -/
def evenDecodeStep (h : ℕ) : ℕ :=
  if h = 0 then 0 else h - 1

/-- A104774 with explicit fuel for the halving recursion. -/
def a104774Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
      if n ≤ 4 then
        if n = 1 then 1 else if n = 2 then 2 else if n = 4 then 4 else 0
      else if n % 2 = 0 then
        evenDecodeStep (a104774Aux fuel (n / 2))
      else
        oddSemiprimeSum n

/-- A104774: the decoding sequence. -/
def a104774 (n : ℕ) : ℕ :=
  a104774Aux n n

/-- The encoding assertion stated on the OEIS page, for positive integers. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a104774 (a104772 n) = n := by
  sorry

end OMA.S_oeis_a104772
