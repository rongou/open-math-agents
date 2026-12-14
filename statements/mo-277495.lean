import Mathlib
/-! # Limit cycles as closed geodesics(2)
https://mathoverflow.net/questions/277495 -/
namespace OMA.S_mo_277495
abbrev Pt := ℝ × ℝ
structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
def Quad.val (p : Quad) (x y : ℝ) := p.a*x+p.b*y+p.c*x^2+p.d*x*y+p.e*y^2
def Quad.dx (p : Quad) (x y : ℝ) := p.a+2*p.c*x+p.d*y
def Quad.dy (p : Quad) (x y : ℝ) := p.b+p.d*x+2*p.e*y
def Quad.full (p : Quad) := p.c ≠ 0 ∨ p.d ≠ 0 ∨ p.e ≠ 0
def field (p q : Quad) (z : Pt) : Pt := (p.val z.1 z.2,q.val z.1 z.2)
def detF (p q : Quad) (z : Pt) := z.2*(field p q z).1-z.1*(field p q z).2
noncomputable def E (p q : Quad) (z : Pt) : Pt := ((z.1^2+z.2^2)/detF p q z) • field p q z
/-- Coefficient of E₂ in [E₁,E₂]: since the frame has determinant one and its dual first form is closed, this is minus the Euclidean divergence of E₁. -/
noncomputable def coeff (p q : Quad) (z : Pt) :=
  let x := z.1; let y := z.2; let u := p.val x y; let v := q.val x y
  let D := detF p q z; let R := x^2+y^2
  (R*(u*(y*p.dx x y-v-x*q.dx x y)+v*(u+y*p.dy x y-x*q.dy x y)) - (2*x*u+2*y*v+R*(p.dx x y+q.dy x y))*D) / D^2
/-- Cartan's frame formula: if [E₁,E₂]=c E₂ then K=E₁(c)-c². -/
noncomputable def curv (p q : Quad) (z : Pt) := deriv (fun t : ℝ => coeff p q (z+t • E p q z)) 0 - coeff p q z ^ 2
def orbit (p q : Quad) (z : Pt) := ∃ γ : ℝ → Pt, γ 0 = z ∧ (∀ t, HasDerivAt γ (field p q (γ t)) t) ∧ (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ (∀ t, field p q (γ t) ≠ 0)
def center (p q : Quad) (z : Pt) := field p q z = 0 ∧ ∃ U : Set Pt, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U, w ≠ z → orbit p q w
/-- A transverse curve locally has a regular defining function whose derivative along V is nonzero. -/
theorem main : ∀ p q : Quad, p.full → q.full → (¬ ∃ z, center p q z) → ∀ z, detF p q z ≠ 0 → curv p q z = 0 → ∃ f : Pt → ℝ, ContDiff ℝ 1 f ∧ (∀ᶠ w in nhds z, f w = 0 ↔ curv p q w = 0) ∧ fderiv ℝ f z (field p q z) ≠ 0 := by sorry
end OMA.S_mo_277495
