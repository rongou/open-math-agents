import Mathlib

/-!
# Blow-up and normal crossings

Source: https://mathoverflow.net/questions/125519
Asker: bupncd

On the blow-up of the given smooth projective variety along the given center,
the line bundle of the pulled-back divisor is isomorphic to the pullback of
the line bundle of the original divisor.

In the opening sentence, variety means an integral scheme over the given
characteristic-zero field and projective means admitting a closed immersion
over that field into projective space. Normal crossings uses the reduced
effective Cartier divisor convention, with a product of distinct coordinate
functions in étale charts. The irreducible components have their reduced
scheme structures. The smooth subvariety is treated as a nonempty closed
center of pure codimension two. In the asker's clarification, each
scheme-theoretic intersection with the indicated components is empty
or smooth of dimension dim Z minus the number of components.
https://stacks.math.columbia.edu/tag/0CBN

The blow-up in the question is specified by its universal property among
maps for which the inverse image of the center is effective Cartier.
The divisor on the blow-up is the scheme-theoretic inverse image.
The notation for the line bundle of a divisor is represented by a locally
trivial sheaf with its canonical section, whose local equations generate
the divisor ideal and are non-zero-divisors. Equality of the line bundles
in Jason Starr's final comment on the answer is expressed as isomorphism.
https://stacks.math.columbia.edu/tag/0806
https://stacks.math.columbia.edu/tag/0C4S

Not stated here: the comparison on the exceptional divisor with the
line bundle on Z, the restriction identification on Z and the exact
sequences are separate comparisons. The normal crossings assertion for
the pullback is a separate geometric assertion.

Control: over the rationals, take projective three-space with homogeneous
coordinates w, x, y, z, center y = z = 0 and divisor x + y + z = 0.
At 250 rational chart samples, including points above the center, the local
divisor equations agreed with their substitutions in the two blow-up charts
over w = 1. On overlaps the equations agreed after changing blow-up
coordinates and after rescaling from w = 1 to x = 1.
-/

namespace OMA.S_mo_125519

open AlgebraicGeometry CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

noncomputable instance (k : Type u) [Field k] (n : ℕ) :
    GradedRing (MvPolynomial.homogeneousSubmodule (Fin n) k) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveSpaceMap (k : Type u) [Field k] (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ⟶ Spec (.of k) :=
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' grading).comp MvPolynomial.C))

def IsProjectiveOver {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceMap k n = p

def IsCartier {X : Scheme.{u}} (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (r : Γ(X, U.1)),
    x ∈ U.1 ∧ r ∈ nonZeroDivisors Γ(X, U.1) ∧ D.ideal U = Ideal.span {r}

noncomputable def coordinateDivisor (S : Scheme.{u}) (n : ℕ) (J : Finset (Fin n)) :
    (AffineSpace (ULift.{u} (Fin n)) S).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ j ∈ J, AffineSpace.coord S (ULift.up j)})

def IsNormalCrossings {S X : Scheme.{u}} (p : X ⟶ S) (D : X.IdealSheafData) : Prop :=
  IsCartier D ∧ ∀ x : X, ∃ (U : Scheme.{u}) (e : U ⟶ X) (n : ℕ)
    (h : U ⟶ AffineSpace (ULift.{u} (Fin n)) S) (J : Finset (Fin n)),
    Etale e ∧ x ∈ Set.range e ∧ Etale h ∧
      h ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S) = e ≫ p ∧
      D.comap e = (coordinateDivisor S n J).comap h

def IsComponentFamily {X : Scheme.{u}} (D : X.IdealSheafData) {I : Type u}
    (C : I → X.IdealSheafData) : Prop :=
  (∀ i, (C i).radical = C i) ∧
  Function.Injective (fun i ↦ ((C i).support : Set X)) ∧
  Set.range (fun i ↦ ((C i).support : Set X)) =
    (fun A : Set D.support ↦ Subtype.val '' A) '' irreducibleComponents D.support

def HasCodimensionTwo {X : Scheme.{u}} (Z : X.IdealSheafData) : Prop :=
  Nonempty Z.subscheme ∧ ∀ A ∈ irreducibleComponents Z.subscheme,
    topologicalKrullDim A + 2 = topologicalKrullDim X

def MeetsTransversally {S X : Scheme.{u}} (p : X ⟶ S) (Z : X.IdealSheafData)
    {I : Type u} (C : I → X.IdealSheafData) : Prop :=
  ∀ J : Finset I,
    let W := (⨆ j ∈ J, C j).comap Z.subschemeι
    IsEmpty W.subscheme ∨
      (Smooth (W.subschemeι ≫ Z.subschemeι ≫ p) ∧
        topologicalKrullDim W.subscheme + J.card = topologicalKrullDim Z.subscheme)

def IsBlowup {X Y : Scheme.{u}} (Z : X.IdealSheafData) (φ : Y ⟶ X) : Prop :=
  IsCartier (Z.comap φ) ∧
  ∀ (T : Scheme.{u}) (f : T ⟶ X), IsCartier (Z.comap f) →
    ∃! g : T ⟶ Y, g ≫ φ = f

noncomputable def structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

noncomputable def sectionEquation {X : Scheme.{u}} {L : X.Modules}
    (s : structureModule X ⟶ L) (U : X.Opens)
    (e : L.restrict U.ι ≅ structureModule U.toScheme) : Γ(U.toScheme, ⊤) :=
  let sU := (Scheme.Modules.restrictUnitIso U.ι).inv ≫
    (Scheme.Modules.restrictFunctor U.ι).map s ≫ e.hom
  (sU.app ⊤) (1 : Γ(U.toScheme, ⊤))

structure DivisorLineBundle {X : Scheme.{u}} (D : X.IdealSheafData) where
  bundle : X.Modules
  sectionMap : structureModule X ⟶ bundle
  localEquation : ∀ x : X, ∃ (U : X.Opens) (hU : IsAffineOpen U)
    (e : bundle.restrict U.ι ≅ structureModule U.toScheme),
    x ∈ U ∧
    let r := sectionEquation sectionMap U e
    r ∈ nonZeroDivisors Γ(U.toScheme, ⊤) ∧
      D.ideal ⟨U, hU⟩ = Ideal.span {U.topIso.hom r}

theorem main :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) [IsIntegral X]
    (p : X ⟶ Spec (.of k)) (hp : IsProjectiveOver p) (hs : Smooth p)
    (D Z : X.IdealSheafData) (hD : IsNormalCrossings p D)
    (hZ : Smooth (Z.subschemeι ≫ p)) (hcodim : HasCodimensionTwo Z)
    (I : Type u) [Finite I] (C : I → X.IdealSheafData) (hC : IsComponentFamily D C)
    (htrans : MeetsTransversally p Z C)
    (Y : Scheme.{u}) (φ : Y ⟶ X) (hφ : IsBlowup Z φ)
    (L : DivisorLineBundle D),
    ∃ M : DivisorLineBundle (D.comap φ),
      Nonempty (M.bundle ≅ (Scheme.Modules.pullback φ).obj L.bundle) := by
  sorry

end OMA.S_mo_125519
