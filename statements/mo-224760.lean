import Mathlib

/-!
# Smooth algebraic curves through smooth points

Source: https://mathoverflow.net/questions/224760
Asked by user27328.
Credit: @evnsnclr

Every complex point of a positive-dimensional smooth projective variety over
the complex numbers lies on a smooth algebraic curve contained in the variety.

The first question specifies a smooth, projective algebraic variety over the
complex numbers. A variety here is integral, and projectivity means admitting
a closed immersion over the base into some finite-dimensional projective space.
Smoothness is relative to the spectrum of the complex numbers. A point in
that question is a complex-valued point, represented by a section of the
structure morphism. A smooth algebraic curve through the point is an integral
scheme of Krull dimension one, smooth over the same base, with a closed
immersion into the variety through which the point factors.
The closed-curve convention comes from the comment's use of hyperplane sections.

The positive-dimension convention follows Jason Starr's induction comment,
which starts with dimension one, where the variety itself is the curve.
The comment gives the hyperplane-section argument.
https://mathoverflow.net/questions/224760#comment554576_224760

Not stated here: the parenthetical question about a smooth point on an arbitrary
projective variety, since the first question already gives a separate claim.

Controls: In the projective plane, exact integer arithmetic checked the points
`[1:2:3]`, `[0:1:4]` and `[0:0:1]` against lines with coefficients
`(-2, 1, 0)`, `(0, -4, 1)` and `(1, 0, 0)`, respectively. Each linear form
evaluated to zero at its point and had a nonzero partial derivative in the
chart of the first nonzero coordinate. Lean checked the dimension-one witness
using the identity immersion and the given point. It also checked that
projective space satisfies the projectivity predicate by the identity immersion
and that its degree-zero coefficient map sends each scalar to the corresponding
constant polynomial.
-/

namespace OMA.S_mo_224760

open AlgebraicGeometry CategoryTheory

noncomputable abbrev complexBase : Scheme :=
  Spec (CommRingCat.of ℂ)

noncomputable abbrev projectiveSpace (n : ℕ) : Scheme :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

noncomputable def projectiveSpaceToBase (n : ℕ) : projectiveSpace n ⟶ complexBase :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))

def IsProjectiveOverComplex {X : Scheme} (f : X ⟶ complexBase) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ projectiveSpace n),
    IsClosedImmersion j ∧ j ≫ projectiveSpaceToBase n = f

theorem main :
    ∀ (X : Scheme) (f : X ⟶ complexBase),
      IsIntegral X → IsProjectiveOverComplex f → Smooth f → 0 < topologicalKrullDim X →
      ∀ (p : complexBase ⟶ X), p ≫ f = 𝟙 complexBase →
        ∃ (Y : Scheme) (i : Y ⟶ X) (q : complexBase ⟶ Y),
          IsIntegral Y ∧ topologicalKrullDim Y = 1 ∧ Smooth (i ≫ f) ∧
            IsClosedImmersion i ∧ q ≫ i = p := by
  sorry

end OMA.S_mo_224760
