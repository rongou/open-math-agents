import Mathlib
/-! # Strict transform under resolution along a singular Q-Cartier divisor
https://mathoverflow.net/questions/283398

We use the monomial presentation of the Veronese ring (ordered pairs give
redundant copies of the symmetric generators). A pivot chart writes every
quadratic as T times a product of ratios. On the z² chart, T=z² is the
reduced exceptional parameter. On the x² chart the coordinates are T=x²,
u=y/x,v=z/x. Where T is invertible this is an open set of the original
cone and E has reduced parameter v=xz/x². Reordering variables so that
v is the univariate indeterminate gives its order via natTrailingDegree.
The exceptional coefficient is the ratio of the two orders of the same
Cartier equation for a multiple of E.
-/
namespace OMA.S_mo_283398
open MvPolynomial Polynomial
noncomputable section
abbrev R := MvPolynomial (Fin 2) ℂ
abbrev A := MvPolynomial (Fin 3) ℂ
abbrev Q := MvPolynomial (Fin 3 × Fin 3) ℂ
def cone : Q →ₐ[ℂ] A := MvPolynomial.aeval (fun p => MvPolynomial.X p.1 * MvPolynomial.X p.2)
def pivot (r : Fin 3 → R) : Q →ₐ[ℂ] R[X] := MvPolynomial.aeval (fun p => Polynomial.X * Polynomial.C (r p.1 * r p.2))
def exceptionalChart := pivot ![MvPolynomial.X 0, MvPolynomial.X 1, 1]
def divisorChart (F : Q) : R[X] :=
  (pivot ![1, MvPolynomial.X 0, MvPolynomial.X 1] F).eval₂ (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 1 : R), (Polynomial.X : R[X])]).toRingHom (Polynomial.C (MvPolynomial.X 0 : R))
theorem main : ∀ F : Q, cone F = MvPolynomial.X 2 ^ 2 →
    (divisorChart F).natTrailingDegree = 2 ∧ (exceptionalChart F).natTrailingDegree = 1 ∧
    ((exceptionalChart F).natTrailingDegree : ℚ) / (divisorChart F).natTrailingDegree = 1 / 2 := by sorry
end
end OMA.S_mo_283398
