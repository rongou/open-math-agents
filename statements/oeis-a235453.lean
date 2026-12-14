import Mathlib

/-!
# A235453: the no-three-in-line bound 2n is not reached for large n

Source: https://oeis.org/A235453
Credit: @Jakeybakeypants

The entry is the triangle T(n, k) of the number of non-equivalent (mod D_4)
ways to arrange k indistinguishable points on an n X n square grid so that no
three points are collinear at any angle. Comments section:
  2n is an upper bound on the number of points that can be placed on the grid.
  For large n, it is conjectured that this bound is not reached (see MathWorld
  link).

Formalization.
* The n X n grid is the set of integer points (x, y) with 0 <= x, y < n.
* `NoThreeInLine S` says that no three distinct points of S lie on a common
  line (of any slope): for distinct p, q, r the vectors q - p and r - p are not
  parallel, i.e. their cross product is nonzero.
* `main`: there is N such that for every n >= N no set of 2n points of the
  n X n grid has the no-three-in-line property.
-/

namespace OMA.S_oeis_a235453

/-- No three distinct points of `S` are collinear. -/
def NoThreeInLine (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
    (q.1 - p.1) * (r.2 - p.2) ≠ (r.1 - p.1) * (q.2 - p.2)

theorem main :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ¬ ∃ S : Finset (ℤ × ℤ),
        (∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n) ∧
          NoThreeInLine S ∧ S.card = 2 * n := by
  sorry

end OMA.S_oeis_a235453
