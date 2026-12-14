import Mathlib
/-! # Change of curvature by parallel transport
https://mathoverflow.net/questions/223016

Coordinate specialization to Riemannian metrics `f(t,x,y)^2 dt² + dx² + dy²` on ℝ³.
The axis is parametrized by arclength; the vanishing transverse gradient makes all coordinate vectors parallel there (all Christoffel symbols vanish there). The only possibly nonzero curvature components there are `R(∂t,∂i,∂j,∂t) = -f fᵢⱼ` for transverse indices, up to curvature symmetries. Thus sectional curvature for an orthonormal pair is minus the transverse Hessian on its mixed minors. A parallel vector field along this axis is exactly a constant coordinate vector. The question's conclusion is tested for this class of smooth positive metrics and smooth minimizing fields.
-/
noncomputable section
namespace OMA.S_mo_223016
abbrev V := ℝ × ℝ × ℝ
def dot (a b : V) := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def frame (a b : V) := dot a a = 1 ∧ dot b b = 1 ∧ dot a b = 0
def axis : V := (1,0,0)
def K (f : V → ℝ) (t : ℝ) (a b : V) : ℝ := -deriv (deriv (fun s : ℝ => f (t,s*(a.1*b.2.1-b.1*a.2.1),s*(a.1*b.2.2-b.1*a.2.2)))) 0
def least (f : V → ℝ) (t : ℝ) (v : V) := frame axis v ∧ ∀ a b, frame a b → K f t axis v ≤ K f t a b
 theorem main : ∀ f : V → ℝ, ContDiff ℝ ⊤ f → (∀ p, 0 < f p) → (∀ t : ℝ, f (t,0,0) = 1) → (∀ t x y : ℝ, deriv (fun s : ℝ => f (t,s*x,s*y)) 0 = 0) → (∃ v : ℝ → V, ContDiff ℝ ⊤ v ∧ ∀ t, least f t (v t)) → ∃ v, ∀ t, least f t v := by sorry
end OMA.S_mo_223016
