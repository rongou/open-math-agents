import Mathlib
/-! # Sectional curvatures under simple maps
https://mathoverflow.net/questions/314345

Use entire quadratic graph surfaces (u,v) ↦ (u,v,a*u²/2,b*v²/2),
and shear the third coordinate by subtracting s times the fourth. The
following Gauss-equation computation uses the first fundamental matrix
[E F; F G] and subtracts the tangential pairing using its inverse.
-/
namespace OMA.S_mo_314345
abbrev V := Fin 4 → ℝ
noncomputable def graph (a b u v : ℝ) : V := ![u,v,a*u^2/2,b*v^2/2]
noncomputable def shear (s : ℝ) : V ≃ₗ[ℝ] V where
  toFun p := ![p 0,p 1,p 2-s*p 3,p 3]
  invFun p := ![p 0,p 1,p 2+s*p 3,p 3]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring
noncomputable def dot (p q : V) : ℝ := ∑ i, p i*q i
/-- Sectional curvature via Gauss for an affinely transformed graph.
The mixed second derivative vanishes. x,y are coordinate tangents,
h,k are the pure second derivatives. -/
noncomputable def curvature (L : V →ₗ[ℝ] V) (a b u v : ℝ) : ℝ :=
  let x := L ![1,0,a*u,0]; let y := L ![0,1,0,b*v]
  let h := L ![0,0,a,0]; let k := L ![0,0,0,b]
  let E := dot x x; let F := dot x y; let G := dot y y
  let D := E*G-F^2
  (dot h k - ((dot h x*G-dot h y*F)*dot x k + (dot h y*E-dot h x*F)*dot y k)/D)/D

theorem main : ∀ B : ℝ, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    (∀ u v, curvature LinearMap.id a b u v = 0) ∧
    curvature (shear 1).toLinearMap a b 0 0 < B := by sorry
end OMA.S_mo_314345
