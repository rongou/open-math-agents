import Mathlib
/-! # A smooth surface without the Rolle or Jacobian property

https://mathoverflow.net/questions/397061

For Q1 take the principal open complement of the hyperbola 1 + xy = 0.
We test RP even just on polynomial endomorphisms preserving the first coordinate.
The Jacobian determinant of (x,p(x,y)) is its lower right entry.
-/
namespace OMA.S_mo_397061
open MvPolynomial
abbrev P := MvPolynomial (Fin 2) ℂ
def U : Set (ℂ × ℂ) := {z | 1 + z.1 * z.2 ≠ 0}
noncomputable def value (p : P) (z : ℂ × ℂ) : ℂ := eval ![z.1, z.2] p
noncomputable def morph (p : P) (z : ℂ × ℂ) := (z.1, value p z)
theorem main : ∀ p : P, Set.MapsTo (morph p) U U →
    (∀ z ∈ U, value (pderiv 1 p) z ≠ 0) → Set.InjOn (morph p) U := by sorry
end OMA.S_mo_397061
