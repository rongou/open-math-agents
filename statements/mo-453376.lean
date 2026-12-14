import Mathlib

/-!
# Characterization of morphisms of finite Tor-dimension by the hypertor functor

MathOverflow question by Boris, https://mathoverflow.net/questions/453376.
Credit: @evnsnclr

For an arbitrary morphism of schemes, finite cohomological dimension of module
pullback in Hartshorne’s sense is equivalent to finite Tor-dimension of the
source structure sheaf as a module over the inverse image of the target
structure sheaf, in Quillen’s sense.

The opening paragraph specifies all sheaves of modules via `Mod(O_Y)` and
`Mod(O_X)`. The closing two sentences specify the two definitions to compare.
The question's vanishing formulation uses one nonnegative integer bound
for all inputs. Conditions 1 and 3 of the answer test sheaves of modules
placed in degree zero. The answer identifies Tor in degree `i` with derived
cohomology in degree `-i`. Here that cohomology is computed with nonpositive
flat resolutions. Flatness of a sheaf is defined on all stalks. For Quillen’s
condition, scalar extension along the structure map followed by restriction
of scalars computes the tensor product with the source structure sheaf.

Not stated here: the earlier bound for arbitrary derived-category inputs,
which is separate from the closing equivalence and allows arbitrary shifts,
and the proposed stalkwise test, which the question gives as an application.

Over the one-point schemes used for the numerical controls, the two
computations reduce to tensoring the same complex of modules. I checked the
homology dimensions in degrees 0 through 5 over the field with two elements.
The identity of its spectrum gives dimensions 1, 0, 0, 0, 0, 0 on the field
module and has bound 0 by exactness. For the inclusion of the closed point of
the spectrum of the dual numbers, the residue field has a free resolution
with differentials multiplication by the square-zero generator. Tensoring
with the residue field gives dimensions 1, 1, 1, 1, 1, 1. The same
differential repeats in every positive degree, so both conditions fail.
-/

namespace OMA.S_mo_453376

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

abbrev ringSheaf {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) : T.Sheaf RingCat.{u} :=
  (sheafCompose (Opens.grothendieckTopology T) (forget₂ CommRingCat RingCat)).obj R

abbrev Modules {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) :=
  SheafOfModules.{u} (ringSheaf R)

def FlatSheaf {T : TopCat.{u}} {R : T.Sheaf CommRingCat.{u}} (M : Modules R) : Prop :=
  ∀ x : T,
    @Module.Flat (R.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := T) M.val.presheaf x) _ _
      (PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (X := T) (R := R.presheaf) M.val x)

instance modulePushforwardIsRightAdjoint {D E : Type u} [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology D} {K : GrothendieckTopology E} {F : D ⥤ E}
    [F.IsContinuous J K] [HasWeakSheafify K AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J RingCat.{u}} {A : Sheaf K RingCat.{u}}
    (φ : R ⟶ (F.sheafPushforwardContinuous RingCat J K).obj A) :
    (SheafOfModules.pushforward.{u} (F := F) φ).IsRightAdjoint := by
  have : (PresheafOfModules.pushforward.{u} (F := F) (S := R.obj) (R := A.obj)
      φ.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := F)
        (show R.obj ⟶ F.op ⋙ A.obj from φ.hom))
  exact (SheafOfModules.PullbackConstruction.adjunction.{u} φ).isRightAdjoint

instance modulePullbackAdditive {D E : Type u} [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology D} {K : GrothendieckTopology E} {F : D ⥤ E}
    [F.IsContinuous J K] [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J RingCat.{u}} {A : Sheaf K RingCat.{u}}
    (φ : R ⟶ (F.sheafPushforwardContinuous RingCat J K).obj A) :
    (SheafOfModules.pullback.{u} (F := F) φ).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (SheafOfModules.pullback.{u} (F := F) φ)
  exact Functor.additive_of_preservesBinaryBiproducts _

noncomputable def schemePullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Modules Y.sheaf ⥤ Modules X.sheaf :=
  SheafOfModules.pullback.{u} (F := Opens.map f.base)
    (S := ringSheaf Y.sheaf) (R := ringSheaf X.sheaf)
    (ObjectProperty.homMk (Functor.whiskerRight f.c (forget₂ CommRingCat RingCat)))

instance {X Y : Scheme.{u}} (f : X ⟶ Y) : (schemePullback f).Additive :=
  modulePullbackAdditive (F := Opens.map f.base) (R := ringSheaf Y.sheaf)
    (A := ringSheaf X.sheaf)
    (ObjectProperty.homMk (Functor.whiskerRight f.c (forget₂ CommRingCat RingCat)))

noncomputable def inverseImageRing {X Y : Scheme.{u}} (f : X ⟶ Y) :
    X.toTopCat.Sheaf CommRingCat.{u} :=
  (TopCat.Sheaf.pullback CommRingCat f.base).obj Y.sheaf

noncomputable def structureMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    inverseImageRing f ⟶ X.sheaf :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.base).homEquiv
    Y.sheaf X.sheaf |>.symm (ObjectProperty.homMk f.c)

noncomputable def structureMapForModules {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ringSheaf (inverseImageRing f) ⟶ ringSheaf X.sheaf :=
  ObjectProperty.homMk (Functor.whiskerRight (structureMap f).hom
    (forget₂ CommRingCat RingCat))

noncomputable def tensorWithStructureSheaf {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Modules (inverseImageRing f) ⥤ Modules (inverseImageRing f) :=
  SheafOfModules.pullback.{u} (F := 𝟭 (Opens X.toTopCat))
      (S := ringSheaf (inverseImageRing f)) (R := ringSheaf X.sheaf)
      (ObjectProperty.homMk (structureMapForModules f).hom) ⋙
    SheafOfModules.restrictScalars (structureMapForModules f)

instance {X Y : Scheme.{u}} (f : X ⟶ Y) : (tensorWithStructureSheaf f).Additive := by
  have hExtend := modulePullbackAdditive (F := 𝟭 (Opens X.toTopCat))
    (R := ringSheaf (inverseImageRing f)) (A := ringSheaf X.sheaf)
    (ObjectProperty.homMk (structureMapForModules f).hom)
  have hRestrict : (SheafOfModules.restrictScalars.{u} (structureMapForModules f)).Additive :=
    SheafOfModules.instAdditiveRestrictScalars (structureMapForModules f)
  refine ⟨fun {_ _ _ _} => ?_⟩
  simp only [tensorWithStructureSheaf, Functor.comp_map, hExtend.map_add, hRestrict.map_add]
  rfl

def HasFiniteLeftDerivedDimension {T : TopCat.{u}} {R : T.Sheaf CommRingCat.{u}}
    {C : Type*} [Category* C] [Abelian C] (F : Modules R ⥤ C) [F.Additive] : Prop :=
  ∃ n : ℤ, 0 ≤ n ∧ ∀ M : Modules R,
    ∃ (P : CochainComplex (Modules R) ℤ)
      (p : P ⟶ (CochainComplex.singleFunctor (Modules R) 0).obj M),
      QuasiIso p ∧
      (∀ j : ℤ, FlatSheaf (P.X j)) ∧
      (∀ j : ℤ, 0 < j → IsZero (P.X j)) ∧
      ∀ i : ℤ, n < i → IsZero (((F.mapHomologicalComplex (.up ℤ)).obj P).homology (-i))

theorem main :
  ∀ (X Y : Scheme.{u}) (f : X ⟶ Y),
    HasFiniteLeftDerivedDimension (schemePullback f) ↔
      HasFiniteLeftDerivedDimension (tensorWithStructureSheaf f) := by
  sorry

end OMA.S_mo_453376
