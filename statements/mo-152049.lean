import Mathlib

namespace OMA.S_mo_152049

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe u

noncomputable abbrev fieldSpectrum (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

def ProjectiveOver {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ fieldSpectrum k) :
    Prop :=
  ∃ n : ℕ,
    let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
    let constants : k →+* grading 0 :=
      (GradedRing.projZeroRingHom' grading).comp MvPolynomial.C
    ∃ j : X ⟶ Proj grading, IsClosedImmersion j ∧
      j ≫ Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom constants) = p

noncomputable instance (X : Scheme.{u}) : HasDerivedCategory X.Modules :=
  HasDerivedCategory.standard X.Modules

def BoundedCoherent {X : Scheme.{u}} (K : CochainComplex X.Modules ℤ) : Prop :=
  (∀ i : ℤ, SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) (K.X i)) ∧
  ∃ lo hi : ℤ, ∀ i : ℤ, i < lo ∨ hi < i → IsZero (K.X i)

def BoundedCoherentObjects (X : Scheme.{u}) : ObjectProperty (DerivedCategory X.Modules) :=
  fun T => ∃ K : CochainComplex X.Modules ℤ, BoundedCoherent K ∧
    Nonempty (DerivedCategory.Q.obj K ≅ T)

abbrev CoherentDerived (X : Scheme.{u}) := (BoundedCoherentObjects X).FullSubcategory

instance (X : Scheme.{u}) : (BoundedCoherentObjects X).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := by
    constructor
    intro T hT
    obtain ⟨K, ⟨hcoh, lo, hi, hbounded⟩, ⟨e⟩⟩ := hT
    refine ⟨(shiftFunctor _ n).obj K, ⟨?_, lo - n, hi - n, ?_⟩, ⟨?_⟩⟩
    · intro i
      exact hcoh (i + n)
    · intro i hi'
      exact hbounded (i + n) (by omega)
    · exact ((DerivedCategory.Q.commShiftIso n).app K) ≪≫ (shiftFunctor _ n).mapIso e

def PreservesDistinguishedTriangles {X Y : Scheme.{u}}
    (F : CoherentDerived X ⥤ CoherentDerived Y) [F.CommShift ℤ] : Prop :=
  ∀ T : Triangle (CoherentDerived X),
    (BoundedCoherentObjects X).ι.mapTriangle.obj T ∈ distTriang (DerivedCategory X.Modules) →
      (BoundedCoherentObjects Y).ι.mapTriangle.obj (F.mapTriangle.obj T) ∈
        distTriang (DerivedCategory Y.Modules)

def Descends {X Z : Scheme.{u}} (π : Z ⟶ X) (T : CoherentDerived Z) : Prop :=
  ∃ K : CochainComplex X.Modules ℤ, BoundedCoherent K ∧
    Nonempty (DerivedCategory.Q.obj
      (((Scheme.Modules.pullback π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅ T.obj)

noncomputable abbrev fieldProjection (k L : Type u) [Field k] [Field L] [Algebra k L] :
    fieldSpectrum L ⟶ fieldSpectrum k :=
  Spec.map (CommRingCat.ofHom (algebraMap k L))

/--
Aleksa, descent data under derived equivalence.
https://mathoverflow.net/questions/152049

The question asks whether an exact equivalence of the bounded derived categories over a finite
Galois extension sends every object that descends to the base field to one that descends.

The smooth projective varieties over k in the opening sentence are taken to be integral
schemes with smooth structure maps that admit closed immersions over k into finite-dimensional
projective spaces, using the variety convention in https://stacks.math.columbia.edu/tag/020C.
Projective space is the Proj of the polynomial ring with its total-degree grading. Base
extension in the first paragraph is the fibre product over Spec k.
The equivalence of derived categories in that paragraph is understood in the triangulated
sense. Shifts and distinguished triangles are inherited from the ambient derived categories.

The question defines D^b using coherent sheaves. On these Noetherian schemes it is realized
inside the derived category of all modules over the structure sheaf as the full subcategory
of objects isomorphic to bounded complexes of finitely presented sheaves. See Stacks Project,
Section 36.11, https://stacks.math.columbia.edu/tag/08E0. In the second paragraph, the projection
from the base extension is flat, so pullback is represented by applying sheaf pullback to
each term of such a complex. The isomorphism in the descent condition is in the derived category.

Not stated here: the follow-up in Aleksa’s comment about the derived McKay correspondence.
The post asks about a general equivalence, while the comment specifies a separate setting.

Rickard's counterexample uses a skyscraper sheaf on the projective line.
https://mathoverflow.net/questions/152049/descent-data-under-derived-equivalence/152055#152055
The arithmetic control used the nine pairs of residues modulo 3, representing the field
with an element i satisfying i² = -1. Translation by i and translation by -i were checked
to be inverse on the affine chart. Cubing fixed exactly the three base-field coordinates.
The translate of 0 was i, and its cube was -i, giving distinct conjugate supports.
An object pulled back from the base must be isomorphic to its Galois conjugate.
-/
theorem main :
    ∀ (k L : Type u) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    (X Y : Scheme.{u}) (pX : X ⟶ fieldSpectrum k) (pY : Y ⟶ fieldSpectrum k)
    [IsIntegral X] [IsIntegral Y] [Smooth pX] [Smooth pY],
    ProjectiveOver pX → ProjectiveOver pY →
    ∀ (F : CoherentDerived (pullback pX (fieldProjection k L)) ≌
      CoherentDerived (pullback pY (fieldProjection k L)))
    [F.functor.CommShift ℤ]
    (T : CoherentDerived (pullback pX (fieldProjection k L))),
    PreservesDistinguishedTriangles F.functor →
    Descends (pullback.fst pX (fieldProjection k L)) T →
      Descends (pullback.fst pY (fieldProjection k L)) (F.functor.obj T) := by
  sorry

end OMA.S_mo_152049
