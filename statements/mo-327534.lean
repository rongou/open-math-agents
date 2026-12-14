import Mathlib
/-! # Types of triangles admitting periodic billiard orbits
https://mathoverflow.net/questions/327534

Up to similarity an acute triangle has vertices (0,0),(1,0),(x,y) as below.
The orthic orbit is described by positive travel times and velocities. Reflection
preserves the tangential component and negates the normal component.
-/
namespace OMA.S_mo_327534
abbrev V := ℝ × ℝ
def travel (p q v : V) (t : ℝ) := q.1-p.1 = t*v.1 ∧ q.2-p.2 = t*v.2
def bounce (u v s : V) := (v.1-u.1)*s.1 + (v.2-u.2)*s.2 = 0 ∧ (v.2+u.2)*s.1 - (v.1+u.1)*s.2 = 0

theorem main : ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → x < x^2+y^2 →
  ∃ a b c : ℝ, 0<a ∧ a<1 ∧ 0<b ∧ b<1 ∧ 0<c ∧ c<1 ∧
  let p : V := (a,0)
  let q : V := (b*x,b*y)
  let r : V := (1+c*(x-1),c*y)
  ∃ u v w : V, ∃ t₁ t₂ t₃ : ℝ, 0<t₁ ∧ 0<t₂ ∧ 0<t₃ ∧
    travel r p u t₁ ∧ travel p q v t₂ ∧ travel q r w t₃ ∧
    bounce u v (1,0) ∧ bounce v w (x,y) ∧ bounce w u (x-1,y) := by sorry
end OMA.S_mo_327534
