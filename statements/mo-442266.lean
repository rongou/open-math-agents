import Mathlib

/-!
Title: Explicit parameterizations of complicated unlinks?
Source: https://mathoverflow.net/questions/442266

Corrugate a stack of horizontal circles by a sinusoidal vertical shear.
R controls the number of oscillations. Coordinates in the formula for the
normal offset are in physical units. The two free coefficients multiply
(p.x,p.y,0) and (-20 cos(R p.x),0,1), a basis of the normal plane.
-/
namespace OMA.S_mo_442266
abbrev P := ℝ × ℝ × ℝ
abbrev C := {p : ℝ × ℝ // p.1^2 + p.2^2 = 1}
noncomputable def bend (v : P) : P := (v.1,v.2.1,v.2.2 + 20000 * Real.sin (v.1/1000))
def flat (R : ℝ) (k : Fin 10) (p : C) : P := (1000*(R*p.1.1),1000*(R*p.1.2),1000*(k:ℝ))
noncomputable def curve (R : ℝ) (k : Fin 10) (p : C) : P := bend (flat R k p)
noncomputable def off (R : ℝ) (p : C) (u v : ℝ) : P := (u*p.1.1-20*Real.cos (R*p.1.1)*v,u*p.1.2,v)
def sqLen (v : P) : ℝ := v.1^2 + v.2.1^2 + v.2.2^2
abbrev Tube (R : ℝ) := {x : Fin 10 × C × ℝ × ℝ // sqLen (off R x.2.1 x.2.2.1 x.2.2.2) ≤ 1}
noncomputable def place (R : ℝ) (x : Tube R) : P := curve R x.1.1 x.1.2.1 + off R x.1.2.1 x.1.2.2.1 x.1.2.2.2

theorem main : (∃ H : P ≃ₜ P, ∀ x, H x = bend x) ∧ ∀ R : ℝ, 1 ≤ R → Topology.IsClosedEmbedding (place R) := by sorry
end OMA.S_mo_442266