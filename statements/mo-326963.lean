import Mathlib

/-!
# When is a locally bounded complex of sheaves globally bounded

Source https://mathoverflow.net/questions/326963, asked by STCJ.

For complex projective varieties X and Y with Y smooth, take an unbounded
complex of coherent sheaves on their product. If the derived restrictions to
the fibers over the closed points of X have cohomology in one common finite
interval, then the complex has bounded cohomology.

The opening sentence specifies complex projective varieties and a smooth Y.
We use the integral scheme convention for varieties and express projectivity
by a closed immersion over ℂ into projective space. The same paragraph uses
the unbounded derived category of coherent sheaves, so we quantify over
unbounded cochain representatives with coherent terms. Finite presentation
expresses coherence on the Noetherian schemes here. Bounded cohomology
expresses membership in the bounded derived category by good truncation.

The first paragraph specifies closed x. Over ℂ they are represented by
ℂ-points of X. The map from Y into the pullback over Spec ℂ is the inclusion
along that point. On an affine open of the product its inverse image is
affine, so derived restriction there is derived extension of scalars on
the complexes of sections. This is computed with a projective-model
cofibrant replacement. Finiteness of the resulting cohomology over the
fiber coordinate ring expresses coherence, as in the assumption that the
fiber is in Dᵇ(Y). The sentence specifying [m,n] uses one inclusive integer
interval for every closed point.

As a numerical control, on the affine cusp chart of a projective cubic
with Y a point, we computed the ranks of the fiber differential given by
multiplication by the first coordinate, in degrees −1 and 0. At (0,0) the
cohomology dimensions are (1,1), and at (1,1) and (4,8) they are (0,0).
This matches the fiber vanishing test for the common interval [−1,0].
We also checked the inclusive endpoints and the singleton interval [0,0].

Not stated here: The preceding example without a uniform bound and the
subsequent version for arbitrary W. This is the product question with its
explicit closed-point quantifier.
-/

namespace OMA.S_mo_326963

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable abbrev ComplexSpec : Scheme.{0} := Spec (CommRingCat.of ℂ)

noncomputable def projectiveSpace (n : ℕ) : Scheme.{0} :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

noncomputable def projectiveSpaceMap (n : ℕ) : projectiveSpace n ⟶ ComplexSpec :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  Proj.toSpecZero grading ≫
    Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' grading).comp MvPolynomial.C))

def IsProjectiveVariety {X : Scheme.{0}} (p : X ⟶ ComplexSpec) : Prop :=
  IsIntegral X ∧ ∃ (n : ℕ) (e : X ⟶ projectiveSpace n),
    IsClosedImmersion e ∧ e ≫ projectiveSpaceMap n = p

noncomputable def fiberInclusion {X Y : Scheme.{0}} {pX : X ⟶ ComplexSpec}
    (pY : Y ⟶ ComplexSpec) {x : ComplexSpec ⟶ X} (hx : x ≫ pX = 𝟙 ComplexSpec) :
    Y ⟶ pullback pX pY :=
  pullback.lift (pY ≫ x) (𝟙 Y) (by simp [Category.assoc, hx])

noncomputable def sectionsComplex {Z : Scheme.{0}} (U : Z.Opens)
    (F : CochainComplex Z.Modules ℤ) : CochainComplex (ModuleCat.{0} Γ(Z, U)) ℤ :=
  let G := SheafOfModules.evaluation (R := Z.ringCatSheaf) (Opposite.op U)
  letI : G.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj F

def DGProjective {A : Type} [CommRing A] (P : CochainComplex (ModuleCat.{0} A) ℤ) : Prop :=
  ∀ ⦃K L : CochainComplex (ModuleCat.{0} A) ℤ⦄ (q : K ⟶ L),
    QuasiIso q → (∀ j, Epi (q.f j)) →
      HasLiftingProperty (0 : HomologicalComplex.zero ⟶ P) q

def DerivedRestrictionInRange {Y Z : Scheme.{0}} (i : Y ⟶ Z)
    (F : CochainComplex Z.Modules ℤ) (m n : ℤ) : Prop :=
  ∀ (U : Z.Opens), IsAffineOpen U →
    ∃ (P : CochainComplex (ModuleCat.{0} Γ(Z, U)) ℤ) (q : P ⟶ sectionsComplex U F),
      QuasiIso q ∧ DGProjective P ∧
        let C := ((ModuleCat.extendScalars (i.app U).hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P
        (∀ j : ℤ, Module.Finite Γ(Y, i ⁻¹ᵁ U) (C.homology j)) ∧
          ∀ j : ℤ, j < m ∨ n < j → IsZero (C.homology j)

theorem main :
    ∀ {X Y : Scheme.{0}} (pX : X ⟶ ComplexSpec) (pY : Y ⟶ ComplexSpec),
    IsProjectiveVariety pX → IsProjectiveVariety pY → Smooth pY →
    ∀ (F : CochainComplex (pullback pX pY).Modules ℤ),
    (∀ j : ℤ, (F.X j).IsFinitePresentation) →
    (∃ m n : ℤ, ∀ (x : ComplexSpec ⟶ X) (hx : x ≫ pX = 𝟙 ComplexSpec),
      DerivedRestrictionInRange (fiberInclusion pY hx) F m n) →
    ∃ a b : ℤ, ∀ j : ℤ, j < a ∨ b < j → IsZero (F.homology j) := by
  sorry

end OMA.S_mo_326963
