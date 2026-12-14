import Mathlib

namespace OMA.S_mo_80039

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

abbrev Cochains (X : Scheme.{u}) := CochainComplex X.Modules ℤ

noncomputable def pushedStructure {A X : Scheme.{u}} (i : A ⟶ X) : X.Modules :=
  (Scheme.Modules.pushforward i).obj (SheafOfModules.unit A.ringCatSheaf)

def StalkwiseFlat {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ x : X,
    let M₀ : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      (M : SheafOfModules X.ringCatSheaf).val
    let N : Ab := TopCat.Presheaf.stalk M₀.presheaf x
    letI : Module (X.presheaf.stalk x) N := inferInstance
    Module.Flat (X.presheaf.stalk x) N

structure FlatResolution {A X : Scheme.{u}} (i : A ⟶ X) where
  complex : Cochains X
  boundedAbove : complex.IsStrictlyLE 0
  flat (n : ℤ) : StalkwiseFlat (complex.X n)
  augmentation : complex ⟶
    (HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj (pushedStructure i)
  quasiIso : QuasiIso augmentation

noncomputable def pushComplex {Y X : Scheme.{u}} (i : Y ⟶ X) (K : Cochains Y) :
    Cochains X :=
  ((Scheme.Modules.pushforward i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

noncomputable def tensorRepresentative {A B X : Scheme.{u}} {iA : A ⟶ X}
    (iB : B ⟶ X) (P : FlatResolution iA) : Cochains X :=
  pushComplex iB
    (((Scheme.Modules.pullback iB).mapHomologicalComplex (ComplexShape.up ℤ)).obj P.complex)

def HasBoundedCoherentCohomology {Y : Scheme.{u}} (K : Cochains Y) : Prop :=
  (∃ lo hi : ℤ, ∀ n : ℤ, n < lo ∨ hi < n → IsZero (K.homology n)) ∧
    ∀ n : ℤ,
      SheafOfModules.IsQuasicoherent (K.homology n : SheafOfModules Y.ringCatSheaf) ∧
      SheafOfModules.IsFiniteType (K.homology n : SheafOfModules Y.ringCatSheaf)

def IsomorphicInDerivedCategory {X : Scheme.{u}} (K L : Cochains X) : Prop :=
  letI := HasDerivedCategory.standard X.Modules
  Nonempty (DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L)

/--
Richard Thomas, Tensor product of structure sheaves.
https://mathoverflow.net/questions/80039

For two closed subschemes of a smooth variety, is the derived tensor product of
their structure sheaves isomorphic to the pushforward of an object of the bounded
derived category of their scheme-theoretic intersection?

The opening phrase smooth ambient variety is interpreted as a smooth integral
separated scheme of finite type over a field. The opening leaves the field
unspecified and the update specializes to the complex numbers.
See https://stacks.math.columbia.edu/tag/020D.

The structure sheaves on X are read as the direct images from closed subschemes,
as in the opening pushforward description and the zero loci in the update.
The Ext calculation over the ordinary tensor product of the two structure
sheaves identifies the intersection as the scheme-theoretic fiber product.
The notation D^b(X) is read as the bounded derived category with coherent
cohomology. On these Noetherian schemes, coherent cohomology sheaves are
quasi-coherent and of finite type.

The model for the tensor product follows the description in the question as
the pushforward from B of the derived pullback of O_A. Any flat resolution
in nonpositive cohomological degrees computes that pullback termwise.
Pushforward along a closed immersion is exact, so its derived pushforward is
computed termwise.
See https://stacks.math.columbia.edu/tag/06YI and
https://stacks.math.columbia.edu/tag/01AW.

As a control, with f = x and g = y in the update, evaluating the generators
of (f, g, h) at the origin gave (0, 0, 0) for h = x + y, so the class of 1
in the ambient Ext quotient is nonzero. The two divisors are distinct and
proper and share the line x + y = 0. The update gives zero for the
corresponding Ext group on the intersection. With h = 1 the values are (0, 0, 1),
the ideal contains 1, and the ambient Ext quotient is zero, agreeing with
the transverse case.

Not stated here: the explanatory questions about derived algebraic geometry and
the Ext generator, which are separate from the yes-or-no pushforward question.
-/
theorem main :
    ∀ (k : Type u) [Field k] (X A B : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
      [IsIntegral X] (iA : A ⟶ X) (iB : B ⟶ X)
      [IsClosedImmersion iA] [IsClosedImmersion iB] (P : FlatResolution iA),
    ∃ K : Cochains (pullback iA iB),
      HasBoundedCoherentCohomology K ∧
        IsomorphicInDerivedCategory (tensorRepresentative iB P)
          (pushComplex (pullback.fst iA iB ≫ iA) K) := by
  sorry

end OMA.S_mo_80039
