import Mathlib

/-!
# A Gordon-type identity with exactly m parts

Source: https://arxiv.org/abs/2006.09216, Theorem 4.1 (Pooneh Afsharijoo, "Looking for a new
version of Gordon's identities")

Let n, m ≥ 0 and k ≥ 1 be integers and i ∈ {1, 2}. Let c^k_{2,i}(m, n) be the number of
partitions of n into exactly m parts λ_1 ≥ ... ≥ λ_m with smallest part λ_m > m + k - i, and let
b^k_{2,i}(m, n) be the number of partitions of n into exactly m parts, all at least k, with at
most i - 1 parts equal to k, and without equal or consecutive parts. Then
c^k_{2,i}(m, n) = b^k_{2,i}(m, n).

Modelling notes: partitions are Mathlib's `Nat.Partition n` (a multiset of positive parts summing
to n); having exactly m parts means the multiset has cardinality m. The condition on the smallest
part is stated as a condition on every part. No equal parts means the multiset of parts has no
duplicates, and no consecutive parts means that x + 1 is not a part whenever x is a part. The
printed conclusion of the theorem omits the superscript k; as in its proof and in Remark 4.2 of
the paper, the identity is between the counts with the same k.
-/

namespace OMA.S_arxiv_2006_09216

/-- `c k i m n`: the number of partitions of `n` into exactly `m` parts, each part (equivalently
the smallest part) greater than `m + k - i`. -/
def c (k i m n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : n.Partition =>
    Multiset.card p.parts = m ∧ ∀ x ∈ p.parts, m + k - i < x)).card

/-- `b k i m n`: the number of partitions of `n` into exactly `m` parts, all parts at least `k`,
at most `i - 1` parts equal to `k`, and no two parts equal or consecutive. -/
def b (k i m n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : n.Partition =>
    Multiset.card p.parts = m ∧ (∀ x ∈ p.parts, k ≤ x) ∧ p.parts.count k ≤ i - 1 ∧
      p.parts.Nodup ∧ ∀ x ∈ p.parts, x + 1 ∉ p.parts)).card

theorem main : ∀ n m k i : ℕ, 1 ≤ k → (i = 1 ∨ i = 2) → c k i m n = b k i m n := by
  sorry

end OMA.S_arxiv_2006_09216
