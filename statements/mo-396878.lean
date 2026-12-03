import Mathlib
/-!
# Complex zeros of the displayed quaternionic polynomial
The example in the MathOverflow question is p(x₀,x₁) = jx₁j − x₁x₀ + ix₀i + kx₀.
For complex x₀,x₁ inside the quaternion algebra, its only zero is (0,0).
This is the example as written, which mixes degree-one and degree-two terms.
Source: https://mathoverflow.net/questions/396878
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_396878
open Quaternion
abbrev H := Quaternion ℝ

def cplx (a b : ℝ) : H := ⟨a,b,0,0⟩
def qi : H := ⟨0,1,0,0⟩
def qj : H := ⟨0,0,1,0⟩
def qk : H := ⟨0,0,0,1⟩
noncomputable def qmul (x y : H) : H :=
  ⟨x.re*y.re + (-1)*x.imI*y.imI + (-1)*x.imJ*y.imJ + 0*(-1)*x.imJ*y.imK - (-1)*(-1)*x.imK*y.imK,
   x.re*y.imI + x.imI*y.re + 0*x.imI*y.imI - (-1)*x.imJ*y.imK + (-1)*x.imK*y.imJ,
   x.re*y.imJ + (-1)*x.imI*y.imK + x.imJ*y.re + 0*x.imJ*y.imI - (-1)*x.imK*y.imI,
   x.re*y.imK + x.imI*y.imJ + 0*x.imI*y.imK - x.imJ*y.imI + x.imK*y.re⟩
noncomputable def examplePoly (x y : H) : H := qmul (qmul qj y) qj - qmul y x + qmul (qmul qi x) qi + qmul qk x

theorem main : (∀ x y : H, qmul x y = x*y) ∧ ∀ a b c d : ℝ,
  examplePoly (cplx a b) (cplx c d) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by sorry
end OMA.S_mo_396878