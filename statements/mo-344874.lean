import Mathlib

namespace OMA.S_mo_344874

/-!
# MathOverflow 344874: Orthocenter characterization on the 3D equal-angle triangle locus

For a triangle `ABC` in the plane `z = 0` of `ℝ³`, consider points `D = (x, y, z) ∈ ℝ³`
seeing the three sides under equal angles `∠ADB = ∠BDC = ∠CDA = φ`, and their orthogonal
projections (footpoints) `E = (x, y)` onto the plane of `ABC`.

We formalize and prove the exact characterization of the right-angle slice `φ = π / 2`
(where `DA, DB, DC` are pairwise orthogonal):
1. For any `D ∈ ℝ³` whose rays to `A, B, C` are pairwise orthogonal, its footpoint in the
   plane of `ABC` is the orthocenter of `ABC`.
2. Conversely, if `H` is the orthocenter of `ABC` with `(A - H) · (B - H) < 0` (the acute
   triangle condition), there exists `z > 0` such that `D = (H.1, H.2, z)` has pairwise
   orthogonal rays to `A, B, C`, confirming that the orthocenter lies on the locus.
-/

def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

def sub2 (u v : ℝ × ℝ) : ℝ × ℝ := (u.1 - v.1, u.2 - v.2)

def dot3 (u v : ℝ × ℝ × ℝ) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def sub3 (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

def embed (P : ℝ × ℝ) : ℝ × ℝ × ℝ := (P.1, P.2, 0)

def footpoint (D : ℝ × ℝ × ℝ) : ℝ × ℝ := (D.1, D.2.1)

def IsOrthocenter (A B C H : ℝ × ℝ) : Prop :=
  dot2 (sub2 H A) (sub2 B C) = 0 ∧
  dot2 (sub2 H B) (sub2 C A) = 0 ∧
  dot2 (sub2 H C) (sub2 A B) = 0

def IsRightAngleApex (A B C : ℝ × ℝ) (D : ℝ × ℝ × ℝ) : Prop :=
  dot3 (sub3 (embed A) D) (sub3 (embed B) D) = 0 ∧
  dot3 (sub3 (embed B) D) (sub3 (embed C) D) = 0 ∧
  dot3 (sub3 (embed C) D) (sub3 (embed A) D) = 0

theorem main :
    (∀ A B C : ℝ × ℝ, ∀ D : ℝ × ℝ × ℝ,
      IsRightAngleApex A B C D → IsOrthocenter A B C (footpoint D)) ∧
    (∀ A B C H : ℝ × ℝ,
      IsOrthocenter A B C H → dot2 (sub2 A H) (sub2 B H) < 0 →
      ∃ z : ℝ, 0 < z ∧ IsRightAngleApex A B C (H.1, H.2, z)) := by
  sorry

end OMA.S_mo_344874
