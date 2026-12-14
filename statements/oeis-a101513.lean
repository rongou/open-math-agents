import Mathlib

/-!
# A101513: a triangle of numbers sharing a prime divisor with the previous row

Source: https://oeis.org/A101513

Credit: @jsnider3

A101513: a(1) = 1, a(2) = 2, a(3) = 3; triangle where the n-th row has the lowest n positive
integers not yet in the sequence such that each of them has a prime divisor in common with at least
one element of the (n-1)-th row. Rows: `1; 2, 3; 4, 6, 8; 9, 10, 12, 14; 5, 7, 15, 16, 18; ...`.
The entry asks: is this a permutation of the positive integers? Its comments list conjectures
(1)-(5) of N. J. A. Sloane (2005); this file states conjecture (2), every number appears, in the
form of the entry's question (the triangle read by rows is a permutation of the positive integers).
Conjectures (1), (3), (4) and (5), about which numbers are postponed, the order of the primes and
the last entry of each row, are not stated here.

Conventions: `st k = (row k+1, set of all terms in rows 1..k+1)` with rows numbered from 1 as in
the entry, so `st 0 = ({1}, {1})` and `st 1 = ({2, 3}, {1, 2, 3})`. For `k ≥ 0`, row `k + 3` is
the set of the `k + 3` smallest elements of the set `eligible` of positive integers that are not in
rows `1..k+2` and have a common prime divisor with some element of row `k + 2` (that is, `gcd > 1`);
`Nat.nth eligible i` is its `i`-th smallest element. Reading the triangle by rows gives a
permutation of the positive integers exactly when all entries are positive, row `k + 1` has `k + 1`
elements, distinct rows are disjoint, and every positive integer lies in some row.
-/

namespace OMA.S_oeis_a101513

/-- `st k = (row k+1, union of rows 1..k+1)`. -/
noncomputable def st : ℕ → Finset ℕ × Finset ℕ
  | 0 => ({1}, {1})
  | 1 => ({2, 3}, {1, 2, 3})
  | k + 2 =>
    let cur := (st (k + 1)).1
    let used := (st (k + 1)).2
    let r := (Finset.range (k + 3)).image
      (Nat.nth fun m => 0 < m ∧ m ∉ used ∧ ∃ x ∈ cur, 1 < Nat.gcd m x)
    (r, used ∪ r)

/-- Row `k + 1` of the triangle. -/
noncomputable def row (k : ℕ) : Finset ℕ := (st k).1

/-- The triangle read by rows is a permutation of the positive integers. -/
theorem main :
    (∀ k, ∀ m ∈ row k, 0 < m) ∧
    (∀ k, (row k).card = k + 1) ∧
    (∀ k l, k ≠ l → Disjoint (row k) (row l)) ∧
    (∀ m : ℕ, 0 < m → ∃ k, m ∈ row k) := by
  sorry

end OMA.S_oeis_a101513
