import Mathlib

namespace OMA.S_mo_335997

open CategoryTheory AlgebraicGeometry

universe u

noncomputable local instance (R : Type u) [CommRing R] (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  MvPolynomial.gradedAlgebra

/-- The structure morphism of projective n-space with its total degree grading. -/
noncomputable def projectiveSpaceToSpec (R : CommRingCat.{u}) (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ⟶ Spec R :=
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  Proj.toSpecZero grading ≫
    Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' grading).comp MvPolynomial.C))

/-- Projectivity over a field via a closed immersion into finite dimensional projective space. -/
def ProjectiveOverField {K : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec K) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceToSpec K n = p

/-- The variety conditions on the structure map over the given field. -/
def IsVarietyOver {K : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec K) : Prop :=
  IsIntegral X ∧ IsSeparated p ∧ LocallyOfFiniteType p ∧ QuasiCompact p

/--
https://mathoverflow.net/questions/335997, asked by user142965.

For a surjective morphism of varieties over an algebraically closed field, if the target
is smooth and projective and every fiber is connected, smooth and projective, then the
source is smooth over the base field.

The opening sentence defines varieties as integral separated schemes of finite type over
an algebraically closed field. Both structure maps are separated and of finite type,
expressed as locally of finite type and quasi-compact. A morphism of these varieties
commutes with the structure maps. Surjectivity is on scheme points.
The same sentence says all the fibers, so the hypotheses concern the scheme-theoretic
fiber over every point of the target, over the residue field of that point. Connectedness
refers to the underlying topological space. Smoothness and projectivity of the target
are over the base field, and those of each fiber are over its residue field. Projectivity
means a closed immersion over the relevant field into finite dimensional projective
space. The final sentence allows non-flat morphisms, so flatness is unrestricted.

For a numerical check of Starr's example, enumerating the rational points over
the field with five elements gives 30 fibers with one rational point each and
one fiber with six, matching the counts for projective zero-space and the
projective line. In the chart u = x = 1 the Jacobian of s² + t²y vanishes at
all five rational points with s = t = 0.
-/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
      (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k))
      (f : X ⟶ Y),
      IsVarietyOver pX → IsVarietyOver pY → f ≫ pY = pX → Surjective f →
      Smooth pY → ProjectiveOverField pY →
      (∀ y : Y, ConnectedSpace (f.fiber y) ∧
        Smooth (f.fiberToSpecResidueField y) ∧
        ProjectiveOverField (f.fiberToSpecResidueField y)) →
      Smooth pX := by
  sorry

end OMA.S_mo_335997
