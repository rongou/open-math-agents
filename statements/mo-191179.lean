import Mathlib
/-!
# A global quadratic solution for constant elliptic coefficients
For constant A,B,C with A≠0, the polynomial u(x,y)=Cx²−Ay²
is nonlinear and satisfies A uₓₓ+2B uₓᵧ+C uᵧᵧ=0 everywhere.
In particular, the existence question has a positive answer for constant
elliptic coefficients, with a continuous solution on the entire plane.
Source: https://mathoverflow.net/questions/191179
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_191179

noncomputable def u (A C x y : ℝ) : ℝ := C*x^2-A*y^2

theorem main : ∀ A B C : ℝ, A ≠ 0 →
  Continuous (fun z : ℝ × ℝ => u A C z.1 z.2) ∧
  (∀ x y, HasDerivAt (fun t => u A C t y) (2*C*x) x ∧
           HasDerivAt (fun t => u A C x t) (-2*A*y) y) ∧
  (∀ x y, HasDerivAt (fun t : ℝ => 2*C*t) (2*C) x ∧
           HasDerivAt (fun _ : ℝ => (2*C*x)) 0 y ∧
           HasDerivAt (fun t : ℝ => -2*A*t) (-2*A) y) ∧
  A*(2*C)+2*B*0+C*(-2*A)=0 ∧
  u A C 0 0 + u A C 0 2 ≠ 2*u A C 0 1 := by sorry
end OMA.S_mo_191179