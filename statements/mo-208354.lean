import Mathlib

/-! # Polynomials invariant with respect to a nilpotent Lie algebra
Source: https://mathoverflow.net/questions/208354

We test the proposed equality on the nilradical of the standard Borel of
sl₃(ℂ). In the ordered basis e₀=E₁₂, e₁=E₂₃, e₂=E₁₃ its sole nonzero
basic bracket is [e₀,e₁]=e₂. The grading has degrees (1,1,2).
We use the symmetric-algebra (polynomials on the dual) convention for the
coadjoint action. For a=(a₀,a₁,a₂), the infinitesimal action is
X₂ (a₀ ∂₁ - a₁ ∂₀); changing the global sign does not change invariants.
Thus the definitions below specify the full coadjoint invariant condition,
not merely invariance under a selected element. The conjectured general
identity would in particular imply the equality asserted here.
-/
namespace OMA.S_mo_208354
abbrev P := MvPolynomial (Fin 3) ℂ

noncomputable def coadjoint (a : Fin 3 → ℂ) (p : P) : P :=
  MvPolynomial.X 2 * (MvPolynomial.C (a 0) * MvPolynomial.pderiv 1 p -
    MvPolynomial.C (a 1) * MvPolynomial.pderiv 0 p)

def invariants : Set P := {p | ∀ a, coadjoint a p = 0}

noncomputable def degreeOne : Subalgebra ℂ P :=
  Algebra.adjoin ℂ {p | p = MvPolynomial.X 0 ∨ p = MvPolynomial.X 1}

/-- The proposed identity, specialized to the graded Borel nilradical in sl₃. -/
theorem main : invariants = (degreeOne : Set P) := by sorry
end OMA.S_mo_208354
