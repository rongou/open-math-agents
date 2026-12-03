import Mathlib

/-!
# A379505: splitting the divisors of n (plus an extra 1) into two parts of equal sum

Source: https://oeis.org/A379505 (Antti Karttunen, 2025).
Credit: @derdennis123

OEIS A379505: `a(n)` is the number of ways of partitioning the divisors of `n` into two
disjoint sets with equal sum, when an extra 1-divisor is added to the divisor set, and the
two 1-divisors are considered indistinguishable.

Encoding of such a split.  The multiset that is split is the divisor set of `n` together
with one extra copy of `1`; its total is `sigma n + 1`.  Every divisor other than `1`
occurs in it exactly once, so for `n >= 2` the value `n` occurs exactly once and hence lies
in exactly one of the two parts: that part is a canonical representative of the unordered
pair of parts, and counting splits amounts to counting such parts.  A part is described by
the number `k` of copies of `1` it uses (`0 <= k <= 2`, the two `1`s being indistinguishable
means that `k` alone is what matters), by the divisor `n`, and by a set `S` of divisors of
`n` different from `1` and from `n`.  Its sum is `n + k + sum S`, and the two parts have
equal sums exactly when twice that sum is the total `sigma n + 1`.

For `n = 1` the multiset is `{1, 1}`, whose only split into two equal halves is `{1} | {1}`,
so `a(1) = 1`.  This is the only case in which no value of the multiset occurs exactly once,
so the canonical choice above is unavailable there and the case is treated separately.

Conjecture 2 of the entry, stated below, is said there to be equivalent to the assertion
that there are no quasiperfect numbers and no almost perfect numbers besides the powers of
two.
-/

namespace OMA.S_oeis_a379505

/-- The divisors of `n` other than `1` and `n`, i.e. the part of the divisor multiset that
is neither the distinguished largest divisor nor one of the two `1`s. -/
def freeDivisors (n : ℕ) : Finset ℕ := (n.divisors.erase 1).erase n

/-- The number of ways of splitting the divisor multiset of `n` (the divisors of `n` plus one
extra copy of `1`, the two `1`s indistinguishable) into two disjoint parts with equal sum. -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 1
  else
    (Finset.filter (fun q : ℕ × Finset ℕ =>
        2 * (q.1 + n + q.2.sum id) = n.divisors.sum id + 1)
      (Finset.product (Finset.range 3) (freeDivisors n).powerset)).card

/-- Conjecture 2 of OEIS A379505: the divisor multiset of `n` (with an extra `1`) can be split
into two parts of equal sum in exactly one way if and only if `n` is a power of two. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ ∃ k : ℕ, n = 2 ^ k) := by
  sorry

end OMA.S_oeis_a379505
