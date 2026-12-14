import Mathlib

namespace OMA.S_mo_153263

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable instance polynomialGrading (k : Type u) [Field k] (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveSpaceMap (k : Type u) [Field k] (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ⟶ Spec (CommRingCat.of k) :=
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' grading).comp MvPolynomial.C))

def ProjectiveOverField {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)),
    IsClosedImmersion j ∧ j ≫ projectiveSpaceMap k n = p

def PureDimension (T : Type u) [TopologicalSpace T] (n : ℕ) : Prop :=
  Nonempty T ∧ ∀ Z ∈ irreducibleComponents T, topologicalKrullDim Z = n

def Contractible {B S : Scheme.{u}} (p : S ⟶ B) (C : Set S) : Prop :=
  ∃ (T : Scheme.{u}) (q : T ⟶ B) (π : S ⟶ T) (U : T.Opens),
    π ≫ q = p ∧
    PureDimension T 2 ∧ LocallyOfFiniteType q ∧ QuasiCompact q ∧ IsSeparated q ∧
    IsProper π ∧ Function.Surjective (fun x => π x) ∧
    (↑U : Set T)ᶜ.Finite ∧
    C = (↑(π ⁻¹ᵁ U) : Set S)ᶜ ∧
    IsIso (π ∣_ U)

/--
MathOverflow question 153263 by user43198.
https://mathoverflow.net/questions/153263

If the inverse image of a curve in an infinitesimal deformation of a smooth projective
surface is contractible in the original surface, does the curve contract in the deformation?

The opening sentence uses smooth projective surfaces over a field, with arbitrary
characteristic and pure dimension two. An infinitesimal deformation is a flat scheme
over an augmented local Artinian algebra over that field. The sentence naming the
natural closed immersion is expressed by the Cartesian square of the special fiber.
The curve in the third sentence is represented by its closed support, of pure dimension
one, since the edit tests only its image as a set and the restriction to its open complement.

The edit's surface targets are separated finite type schemes of pure dimension two
over the respective bases. The projectivity in the opening sentence is expressed by
a closed immersion into projective space over the field. The edit's isomorphism is
the restriction over the complement of the finite image. The edit allows a possibly
nonreduced target and places no flatness condition on it.

As a control for the contraction predicate, the blowup of the origin in an affine chart
of the projective plane was enumerated over the fields with 2, 3, and 5 elements and over
their dual numbers. Each point of the open complement had one preimage. The numbers
over the origin agreed with the projective line counts, respectively 3, 4, 6 over the
fields and 6, 12, 30 over the dual numbers.

Not stated here: The follow-up asks for sufficient conditions if the implication fails.
The formal statement is the preceding yes-or-no implication.
-/
theorem main :
    ∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A]
      [IsLocalRing A] [IsArtinianRing A] (e : A →ₐ[k] k)
      (X X' : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
      (p' : X' ⟶ Spec (CommRingCat.of A)) (f : X ⟶ X'),
      IsPullback f p p' (Spec.map (CommRingCat.ofHom e.toRingHom)) →
      Flat p' → Smooth p → ProjectiveOverField p → PureDimension X 2 →
      ∀ (C' : Set X'), IsClosed C' → PureDimension C' 1 →
      Contractible p ((fun x => f x) ⁻¹' C') → Contractible p' C' := by
  sorry

end OMA.S_mo_153263
