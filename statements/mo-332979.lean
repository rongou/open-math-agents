import Mathlib
/-! # Irrational closed orbits of vector fields on S²
https://mathoverflow.net/questions/332979

Use angular coordinates modulo 2π on the equator and separately on the two
circles of its Hopf preimage (the Clifford torus). For the Hopf map
(2 z conj w, |z|²-|w|²) the equatorial angle is the difference of angles.
The round metric on this torus is half the flat product metric, and the unit
vertical generator is (1,1). The planar degree-one rotation has no time
rescaling in Poincaré compactification: its homogeneous extension (F,0)
is projected orthogonally onto the tangent plane at the unit vector p.
-/
namespace OMA.S_mo_332979
abbrev V := ℝ × ℝ × ℝ
def dot (u v : V) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def planar (k x y : ℝ) := (-k*y,k*x)
def compactField (k : ℝ) (p : V) : V :=
  let f := planar k p.1 p.2.1
  let v : V := (f.1,f.2,0)
  v - dot p v • p
def sameAngle (a b : ℝ) : Prop := ∃ n : ℤ, a-b = n*(2*Real.pi)
theorem main : ∃ k : ℝ, k ≠ 0 ∧
  (∀ p : V, dot p p = 1 → compactField k p = (-k*p.2.1,k*p.1,0)) ∧
  (∃ T : ℝ, 0 < T ∧ ∀ θ : ℝ, sameAngle (θ+k*T) θ) ∧
  ∃ u v : ℝ, u-v=k ∧ (u-1)+(v-1)=0 ∧
    ∀ α β t : ℝ, 0 < t → ¬ (sameAngle (α+u*t) α ∧ sameAngle (β+v*t) β) := by sorry
end OMA.S_mo_332979
