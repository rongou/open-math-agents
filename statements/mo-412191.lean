import Mathlib

/-!
# Homogeneous space and rational section

Source: https://mathoverflow.net/questions/412191
Asker: prochet
Credit: @evnsnclr

Does the projection from the general linear group onto its homogeneous space
by the standard special orthogonal subgroup admit a rational section?

The standard representation in the first sentence embeds the determinant-one
stabilizer of the sum-of-squares quadratic form into the general linear group.
We use the usual setting for that form, over a field of characteristic different
from two. The source leaves the field unspecified, and Starr discusses the
algebraically closed characteristic-zero case as a case of the question.
The size is unrestricted, as in the question.

For the right cosets in the displayed projection, the quotient variety is
represented by the oriented Gram data `(A * Aᵀ, det A)`. For invertible
matrices `A` and `B`, equality of these data says that `A⁻¹ * B` preserves
the standard form and has determinant one. In positive size, oriented
nondegenerate symmetric forms have such Gram presentations locally in the
étale topology, by diagonalizing the form and adjoining square roots of the
diagonal units. The determinant coordinate implements the distinction between
the special orthogonal and orthogonal quotients raised by prochet in comment
1056388. A rational section has right inverse identity on a dense open, as
expressed by equality with the identity rational map.

Starr gives the negative resolution in comment 1056283 and addresses the
special orthogonal quotient in comment 1056418.

Numerical controls used exact integer arithmetic for sizes one and two.
For five nonzero scalar matrices the determinant recovers the original entry.
For all 2304 ordered pairs of invertible two-by-two matrices with entries in
{-1, 0, 1}, equality of the oriented Gram data agreed with membership of
`A⁻¹ * B` in the special orthogonal group. Of the pairs with the same Gram
matrix, 192 had equal determinants and 192 had opposite determinants.
At size three, the complex matrix with diagonal `(i, -i, 1)` gives Gram
diagonal `(-1, -1, 1)` and determinant one. Its first Gram entry was
compared with the nonnegative squared norm of any real first row.
-/

namespace OMA.S_mo_412191

open AlgebraicGeometry

universe u

abbrev MatrixCoordinates (K : Type u) [Field K] (n : ℕ) :=
  MvPolynomial (Fin n × Fin n) K

noncomputable def coordinateMatrix (K : Type u) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MatrixCoordinates K n) :=
  fun i j => MvPolynomial.X (i, j)

abbrev GeneralLinearCoordinateRing (K : Type u) [Field K] (n : ℕ) :=
  Localization.Away (coordinateMatrix K n).det

noncomputable def universalInvertibleMatrix (K : Type u) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (GeneralLinearCoordinateRing K n) :=
  (coordinateMatrix K n).map (algebraMap _ _)

noncomputable def quotientCoordinateRing (K : Type u) [Field K] (n : ℕ) :
    Subalgebra K (GeneralLinearCoordinateRing K n) :=
  let A := universalInvertibleMatrix K n
  Algebra.adjoin K
    (Set.range (fun ij : Fin n × Fin n => (A * A.transpose) ij.1 ij.2) ∪
      {A.det, IsLocalization.Away.invSelf (S := GeneralLinearCoordinateRing K n)
        (coordinateMatrix K n).det})

noncomputable def generalLinearVariety (K : Type u) [Field K] (n : ℕ) : Scheme :=
  Spec (.of (GeneralLinearCoordinateRing K n))

noncomputable def specialOrthogonalQuotient (K : Type u) [Field K] (n : ℕ) : Scheme :=
  Spec (.of (quotientCoordinateRing K n))

noncomputable def quotientProjection (K : Type u) [Field K] (n : ℕ) :
    (generalLinearVariety K n).Hom (specialOrthogonalQuotient K n) :=
  Spec.map (CommRingCat.ofHom (quotientCoordinateRing K n).val.toRingHom)

theorem main :
    ∀ (K : Type u) [Field K] [NeZero (2 : K)] (n : ℕ),
      ∃ s : (specialOrthogonalQuotient K n).RationalMap (generalLinearVariety K n),
        s.compHom (quotientProjection K n) = Scheme.RationalMap.id (specialOrthogonalQuotient K n) := by
  sorry

end OMA.S_mo_412191
