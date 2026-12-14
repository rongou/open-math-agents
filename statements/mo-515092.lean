import Mathlib

/-!
# A polygon with no obtuse ear need not be rectilinear

Source: https://mathoverflow.net/questions/515092
Credit: @t1c1

The question's Further Remark cuts obtuse ears off a simple polygon until none is left and says the
remainder, if any, seems to be either an acute triangle or a rectilinear polygon. `main` states this
for remainders with at least 4 vertices: a simple polygon with n >= 4 vertices and no obtuse ear is
rectilinear (consecutive edges perpendicular). The polygon is `v : ℕ → ℝ × ℝ` of period n, listed
counterclockwise with no straight angle; vertex v (i+1) is an ear when it is convex and its closed
triangle with v i and v (i+2) contains no other vertex.
-/

namespace OMA.S_mo_515092

/-- Cross product of `b - a` and `c - a`; positive when `a, b, c` turn left. -/
def cross (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Dot product of `b - a` and `c - a`; negative when the angle at `a` is obtuse. -/
def dot (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)

/-- The triangle `a b c` has an obtuse angle. -/
def Obtuse (a b c : ℝ × ℝ) : Prop := dot a b c < 0 ∨ dot b a c < 0 ∨ dot c a b < 0

/-- `v 0, ..., v (n-1)` is a simple counterclockwise polygon with no straight angle: edges
`[v i, v (i+1)]` meet only when adjacent, and then only in their common vertex. -/
def SimplePolygon (n : ℕ) (v : ℕ → ℝ × ℝ) : Prop :=
  (∀ i, v (i + n) = v i) ∧
  (∀ i j, i + 1 < j → j < n → (i = 0 → j + 1 < n) →
    Disjoint (segment ℝ (v i) (v (i + 1))) (segment ℝ (v j) (v (j + 1)))) ∧
  (∀ i < n, segment ℝ (v i) (v (i + 1)) ∩ segment ℝ (v (i + 1)) (v (i + 2)) ⊆ {v (i + 1)}) ∧
  (∀ i < n, cross (v i) (v (i + 1)) (v (i + 2)) ≠ 0) ∧
  0 < ∑ i ∈ Finset.range n, ((v i).1 * (v (i + 1)).2 - (v (i + 1)).1 * (v i).2)

/-- The vertex `v (i+1)` is an ear: convex, and no other vertex lies in its closed triangle. -/
def Ear (n : ℕ) (v : ℕ → ℝ × ℝ) (i : ℕ) : Prop :=
  0 < cross (v i) (v (i + 1)) (v (i + 2)) ∧
  ∀ j < n, v j ∈ convexHull ℝ {v i, v (i + 1), v (i + 2)} →
    v j = v i ∨ v j = v (i + 1) ∨ v j = v (i + 2)

theorem main : ∀ (n : ℕ) (v : ℕ → ℝ × ℝ), 4 ≤ n → SimplePolygon n v →
    (∀ i < n, Ear n v i → ¬ Obtuse (v i) (v (i + 1)) (v (i + 2))) →
    ∀ i < n, dot (v (i + 1)) (v i) (v (i + 2)) = 0 := by
  sorry

end OMA.S_mo_515092
