import Mathlib

/-!
# A quintic with a Gorenstein singular curve
https://mathoverflow.net/questions/142009

The last sentence explicitly requests even one example other than the elliptic
secant. We give a cone whose singular scheme is supported on a line.
We use the Artinian reduction criterion for the stronger property of being
arithmetically Gorenstein. In a standard graded coordinate ring a regular
sequence of two linear forms with nonzero finite-dimensional quotient gives
a Cohen-Macaulay ring of dimension two, hence a projective curve. Type one
means exactly that the socle of that quotient is a line over the ground field.
All conditions below are written directly as ideal membership in the ambient
polynomial ring. Powers of every variable in the final ideal ensure finiteness.
-/

namespace OMA.S_mo_142009
open MvPolynomial
abbrev R := MvPolynomial (Fin 5) ℂ

/-- Homogeneous equations of the scheme-theoretic singular locus. -/
noncomputable def jac (F : R) : Ideal R :=
  Ideal.span (insert F (Set.range fun i => pderiv i F))

theorem main :
    ∃ F : R, F ≠ 0 ∧ F.IsHomogeneous 5 ∧
      (∀ a : Fin 5 → ℂ, (∀ f ∈ jac F, eval a f = 0) ↔
        a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0) ∧
      (let I := jac F
       let J := I ⊔ Ideal.span {X 3}
       let K := J ⊔ Ideal.span {X 4}
       (∀ f : R, f * X 3 ∈ I → f ∈ I) ∧
       (∀ f : R, f * X 4 ∈ J → f ∈ J) ∧
       (∀ i : Fin 5, (X i : R) ^ 4 ∈ K) ∧
       ∃ s : R, s ∉ K ∧ ∀ f : R, (∀ i, f * X i ∈ K) ↔
         ∃ c : ℂ, f - c • s ∈ K) := by
  sorry

end OMA.S_mo_142009
