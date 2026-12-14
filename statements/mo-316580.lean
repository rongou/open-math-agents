import Mathlib

/-!
# Can étale–analytic comparison hold when étale–Čech comparison doesn't?

MathOverflow question 316580, asked by misha.
https://mathoverflow.net/questions/316580

The question asks for a scheme over ℂ and a constructible sheaf whose canonical
étale-to-analytic comparison is an isomorphism of graded cohomology groups and
whose canonical Čech-to-étale comparison fails to be an isomorphism.

* The opening sentence is interpreted using constructible sheaves of abelian
  groups on the small étale site. On every affine open there is a finite
  partition into locally closed constructible strata on which the inverse
  image is étale locally constant with finite fibers, as in Stacks Project
  Definition 59.71.1. https://stacks.math.columbia.edu/tag/05BE
* The first displayed map uses the ordinary complex topology on the ℂ-points.
  On an affine this is the topology of evaluation of its ring elements in ℂ,
  and the final topology from all maps out of affines agrees with gluing
  the affine opens. The inverse image takes the left Kan extension along
  the functor sending an étale object to its space of complex points over
  X(ℂ), evaluating on open subsets of X(ℂ), and sheafifying. Derived global
  sections are Ext from the constant sheaf ℤ. The exactness and constant-sheaf
  identification in the definition give the induced map on Ext. Its
  bijectivity is independent of the choice of constant-sheaf isomorphism.
  https://grothendiecksga.com/read/sga4/en/XI-4.html
* The second displayed map uses ordinary Čech cohomology over all étale
  covers. A family can be represented by the surjective étale map from its
  disjoint union. Cochains are maps from the alternating chains of its Čech
  nerve, with each term the free abelian sheaf on the corresponding fiber
  product. The free abelian sheaf on the terminal object is the constant
  integer sheaf. The augmentation is a quasi-isomorphism for a cover.
  Surjectivity means every derived class is represented on some cover.
  Injectivity means every Čech class mapping to zero becomes null-homotopic
  on some refinement.
* Both displays use unindexed cohomology. Accordingly the first comparison
  is required in every nonnegative degree, and the second fails in some
  nonnegative degree. The opening sentence quantifies over schemes over ℂ.
  Finite type appears in the postscript as a way to find examples.

As a numerical control, the two-chart Čech complex over the field with two
elements was tested with one copy of the field for each nonempty ordered
intersection, including repetitions. The alternating face matrices in
degrees zero through three had ranks 1, 3, 5, 11 and gave cohomology dimensions
1, 0, 0, 0, agreeing with the simplex contraction. This models the connected
intersections in the doubled trait, formed from two copies of Spec ℂ[[t]]
glued along Spec ℂ((t)). A separate mathematical check uses the line with
doubled origin and the Mayer–Vietoris boundary of the square-root Kummer
class of its coordinate on the overlap. On pulling back to the doubled
trait, the boundary remains nonzero since the coordinate has odd valuation
and the two strictly henselian charts have zero first cohomology.
Every étale cover of the doubled trait is refined by those charts, so the
computed vanishing rules out a Čech representative for the pulled-back
class. Artin's comparison on the two affine charts of the doubled line and
their intersection gives the analytic comparison by Mayer–Vietoris.
https://mathoverflow.net/questions/250596/etale-cohomology-can-not-be-computed-by-cech/314796
https://stacks.math.columbia.edu/tag/03Q3
https://grothendiecksga.com/read/sga4/en/XVI-4.html

The Lean statement was checked with the runner's statement checker.
-/

namespace OMA.S_mo_316580

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable abbrev ComplexSpec : Scheme.{0} := Spec (CommRingCat.of ℂ)

abbrev ComplexPoints {X : Scheme.{0}} (f : X ⟶ ComplexSpec) :=
  ULift.{1, 0} {p : ComplexSpec ⟶ X // p ≫ f = 𝟙 ComplexSpec}

noncomputable def pointsMap {X Y : Scheme.{0}} {f : X ⟶ ComplexSpec} {g : Y ⟶ ComplexSpec}
    (a : X ⟶ Y) (h : a ≫ g = f) : ComplexPoints f → ComplexPoints g :=
  fun p => ⟨⟨p.down.1 ≫ a, by rw [Category.assoc, h, p.down.2]⟩⟩

noncomputable abbrev affinePointTopology {R : CommRingCat.{0}} (f : Spec R ⟶ ComplexSpec) :
    TopologicalSpace (ComplexPoints f) :=
  ⨅ r : R, TopologicalSpace.induced
    (fun p : ComplexPoints f =>
      (p.down.1.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)
        ((Scheme.ΓSpecIso R).inv r)) inferInstance

noncomputable abbrev complexPointTopology {X : Scheme.{0}} (f : X ⟶ ComplexSpec) :
    TopologicalSpace (ComplexPoints f) :=
  ⨆ (R : CommRingCat.{0}) (r : Spec R ⟶ ComplexSpec) (a : Spec R ⟶ X)
    (h : a ≫ f = r), TopologicalSpace.coinduced (pointsMap a h) (affinePointTopology r)

noncomputable def complexSpace (X : Over ComplexSpec) : TopCat.{1} :=
  @TopCat.of (ComplexPoints X.hom) (complexPointTopology X.hom)

noncomputable def complexSpaces : Over ComplexSpec ⥤ TopCat.{1} where
  obj := complexSpace
  map {X Y} a := by
    letI := complexPointTopology X.hom
    letI := complexPointTopology Y.hom
    refine TopCat.ofHom ⟨pointsMap a.left (Over.w a), ?_⟩
    unfold complexPointTopology
    apply continuous_iSup_dom.mpr
    intro R
    apply continuous_iSup_dom.mpr
    intro r
    apply continuous_iSup_dom.mpr
    intro b
    apply continuous_iSup_dom.mpr
    intro hb
    apply continuous_coinduced_dom.mpr
    have hba : (b ≫ a.left) ≫ Y.hom = r := by
      rw [Category.assoc, Over.w a, hb]
    have h : (pointsMap a.left (Over.w a)) ∘ (pointsMap b hb) =
        pointsMap (b ≫ a.left) hba := by
      funext p
      apply ULift.ext
      apply Subtype.ext
      exact Category.assoc _ _ _
    rw [h]
    apply continuous_iff_coinduced_le.mpr
    refine le_iSup_of_le R (le_iSup_of_le r (le_iSup_of_le (b ≫ a.left) ?_))
    exact le_iSup (fun h : (b ≫ a.left) ≫ Y.hom = r =>
      TopologicalSpace.coinduced (pointsMap (b ≫ a.left) h) (affinePointTopology r)) hba
  map_id X := by
    apply TopCat.ext
    intro p
    apply ULift.ext
    apply Subtype.ext
    exact Category.comp_id _
  map_comp a b := by
    apply TopCat.ext
    intro p
    apply ULift.ext
    apply Subtype.ext
    exact (Category.assoc _ _ _).symm

noncomputable def opensOver (T : TopCat.{1}) : Opens T ⥤ Over T where
  obj U := Over.mk (Opens.inclusion' U)
  map a := Over.homMk ((Opens.toTopCat T).map a) (by ext x; rfl)
  map_id U := by ext x; rfl
  map_comp a b := by ext x; rfl

abbrev EtaleAb (X : Scheme.{0}) :=
  Sheaf X.smallEtaleTopology AddCommGrpCat.{1}

abbrev AnalyticAb {X : Scheme.{0}} (f : X ⟶ ComplexSpec) :=
  Sheaf (Opens.grothendieckTopology (complexSpace (Over.mk f))) AddCommGrpCat.{1}

/-- The inverse image from the small étale site to the open subsets of the complex points. -/
noncomputable def analyticPullback {X : Scheme.{0}} (f : X ⟶ ComplexSpec) :
    EtaleAb X ⥤ AnalyticAb f :=
  let q := Scheme.Etale.forget X ⋙
    Over.iteratedSliceBackward (Over.mk f) ⋙ Over.post complexSpaces
  sheafToPresheaf _ _ ⋙ q.op.lan ⋙
    (Functor.whiskeringLeft _ _ _).obj (opensOver (complexSpace (Over.mk f))).op ⋙
    presheafToSheaf _ _

noncomputable def constantIntegers {C : Type*} [Category C] (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat.{1}] : Sheaf J AddCommGrpCat.{1} :=
  (constantSheaf J _).obj (AddCommGrpCat.of (ULift.{1, 0} ℤ))

def AnalyticComparison {X : Scheme.{0}} (f : X ⟶ ComplexSpec) (F : EtaleAb X) : Prop :=
  ∃ (ha : (analyticPullback f).Additive)
    (hl : PreservesFiniteLimits (analyticPullback f))
    (hc : PreservesFiniteColimits (analyticPullback f))
    (e : constantIntegers _ ≅ (analyticPullback f).obj (constantIntegers _)),
    letI := ha
    letI := hl
    letI := hc
    letI : HasExt.{2} (EtaleAb X) := HasExt.standard _
    letI : HasExt.{2} (AnalyticAb f) := HasExt.standard _
    ∀ n : ℕ, Function.Bijective
      ((Abelian.Ext.mk₀ e.hom).precomp ((analyticPullback f).obj F) (Nat.zero_add n) ∘
        (analyticPullback f).mapExtAddHom (constantIntegers _) F n)

noncomputable def etalePullback {X Y : Scheme.{0}} (f : Y ⟶ X) :
    EtaleAb X ⥤ EtaleAb Y :=
  letI : MorphismProperty.HasPullbacksAlong (@Etale.{0}) f :=
    ⟨fun g _ => inferInstanceAs (HasPullback g f)⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale.{0}) f :=
    ⟨Etale.etale_isStableUnderBaseChange.of_isPullback⟩
  let q : X.Etale ⥤ Y.Etale := MorphismProperty.Over.pullback @Etale.{0} ⊤ f
  sheafToPresheaf _ _ ⋙ q.op.lan ⋙ presheafToSheaf _ _

def FiniteLocallyConstant {X : Scheme.{0}} (F : EtaleAb X) : Prop :=
  ∀ x : X, ∃ U : X.Etale, x ∈ Set.range U.hom ∧
    ∃ A : AddCommGrpCat.{1}, Finite A ∧
      Nonempty (F.over U ≅ (constantSheaf (X.smallEtaleTopology.over U) _).obj A)

def Constructible {X : Scheme.{0}} (F : EtaleAb X) : Prop :=
  ∀ (U : Scheme.{0}) (i : U ⟶ X), IsAffine U → IsOpenImmersion i →
    ∃ (k : ℕ) (S : Fin k → Scheme.{0}) (j : ∀ a, S a ⟶ U),
      (∀ a, IsImmersion (j a) ∧ Topology.IsConstructible (Set.range (j a)) ∧
        FiniteLocallyConstant ((etalePullback (j a ≫ i)).obj F)) ∧
      Pairwise (fun a b => Disjoint (Set.range (j a)) (Set.range (j b))) ∧
      (⋃ a, Set.range (j a)) = Set.univ

noncomputable def freeEtaleSheaf (X : Scheme.{0}) : X.Etale ⥤ EtaleAb X :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (uliftFunctor.{1, 0} ⋙ AddCommGrpCat.free) ⋙
    presheafToSheaf _ _

noncomputable def cechArrow {X : Scheme.{0}} (U : X.Etale) : Arrow X.Etale :=
  Arrow.mk (MorphismProperty.Over.homMk (B := Scheme.Etale.mk (𝟙 X)) U.hom (Category.comp_id U.hom))

noncomputable def cechAugmented {X : Scheme.{0}} (U : X.Etale) :
    SimplicialObject.Augmented (EtaleAb X) :=
  (SimplicialObject.Augmented.whiskeringObj _ _ (freeEtaleSheaf X)).obj
    (cechArrow U).augmentedCechNerve

noncomputable def cechChains {X : Scheme.{0}} (U : X.Etale) : CochainComplex (EtaleAb X) ℤ :=
  ((AlgebraicTopology.alternatingFaceMapComplex _).obj (cechAugmented U).left).extend
    ComplexShape.embeddingDownNat

noncomputable def cechAugmentation {X : Scheme.{0}} (U : X.Etale) :
    cechChains U ⟶
      ((ChainComplex.single₀ (EtaleAb X)).obj (freeEtaleSheaf X |>.obj (Scheme.Etale.mk (𝟙 X)))).extend
        ComplexShape.embeddingDownNat :=
  HomologicalComplex.extendMap
    ((AlgebraicTopology.AlternatingFaceMapComplex.ε (C := EtaleAb X)).app (cechAugmented U))
    ComplexShape.embeddingDownNat

noncomputable def cechRefinement {X : Scheme.{0}} {V U : X.Etale} (r : V ⟶ U) :
    cechChains V ⟶ cechChains U :=
  HomologicalComplex.extendMap
    ((AlgebraicTopology.alternatingFaceMapComplex _).map
      (((SimplicialObject.Augmented.whiskeringObj _ _ (freeEtaleSheaf X)).map
        (Arrow.mapAugmentedCechNerve
          (Arrow.homMk (f := cechArrow V) (g := cechArrow U) r (𝟙 _) (by
            apply MorphismProperty.Over.Hom.ext
            change r.left ≫ U.hom = V.hom ≫ 𝟙 X
            exact (MorphismProperty.Over.w r).trans (Category.comp_id (obj := Scheme.{0}) V.hom).symm)))).left))
    ComplexShape.embeddingDownNat

noncomputable instance (X : Scheme.{0}) : HasDerivedCategory.{2} (EtaleAb X) :=
  HasDerivedCategory.standard _

noncomputable def singleAt {X : Scheme.{0}} (F : EtaleAb X) (n : ℤ) :
    CochainComplex (EtaleAb X) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj F

/-- Bijectivity of the augmentation-induced map from Čech cohomology to derived cohomology. -/
def CechComparison {X : Scheme.{0}} (F : EtaleAb X) (n : ℕ) : Prop :=
  let Q := DerivedCategory.Q (C := EtaleAb X)
  let Z := freeEtaleSheaf X |>.obj (Scheme.Etale.mk (𝟙 X))
  let A := ((ChainComplex.single₀ (EtaleAb X)).obj Z).extend ComplexShape.embeddingDownNat
  let B := singleAt F (-(n : ℤ))
  (∀ h : Q.obj A ⟶ Q.obj B,
    ∃ (U : X.Etale), Function.Surjective U.hom ∧
      ∃ c : cechChains U ⟶ B, Q.map (cechAugmentation U) ≫ h = Q.map c) ∧
  (∀ (U : X.Etale), Function.Surjective U.hom →
    ∀ c : cechChains U ⟶ B, Q.map c = 0 →
      ∃ (V : X.Etale), Function.Surjective V.hom ∧
        ∃ r : V ⟶ U, Nonempty (Homotopy (cechRefinement r ≫ c) 0))

theorem main :
    ∃ (X : Scheme.{0}) (f : X ⟶ ComplexSpec) (F : EtaleAb X),
      Constructible F ∧ AnalyticComparison f F ∧ ¬ (∀ n : ℕ, CechComparison F n) := by
  sorry

end OMA.S_mo_316580
