import Mathlib
/-!
# The conic in the tangent cone of the A₁ blowdown
For the (−2)-curve example in the question, use the affine chart of the
standard A₁ resolution, F(u,t)=(u,ut,ut²). The exceptional locus u=0
is contracted, its normal derivative is (1,t,t²), and these directions lie
on the quadratic cone XZ=Y² and span all of ℂ³. The determinant below
exhibits coefficients spanning all directions.
Source: https://mathoverflow.net/questions/176020
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_176020

def F (u t : ℂ) : Fin 3 → ℂ := ![u, u*t, u*t^2]

theorem main :
  (∀ t : ℂ, F 0 t = 0 ∧
    HasDerivAt (fun u => F u t 0) 1 0 ∧
    HasDerivAt (fun u => F u t 1) t 0 ∧
    HasDerivAt (fun u => F u t 2) (t^2) 0) ∧
  (∀ u t : ℂ, F u t 0 * F u t 2 = (F u t 1)^2) ∧
  (∀ x y z : ℂ, ∃ a b c : ℂ, x = a+b+c ∧ y = -a+c ∧ z = a+c) := by sorry
end OMA.S_mo_176020