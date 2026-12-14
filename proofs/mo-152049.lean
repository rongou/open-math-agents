import OMAStatements.S_mo_152049

/-
Crux. For every universe u,
  ∀ (X Y Z : Scheme.{u}) (i : X ⟶ Z) (j : Y ⟶ Z)
    [IsOpenImmersion i] [IsOpenImmersion j],
    IsCompl i.opensRange j.opensRange →
    ∃ (F : CoherentDerived Z ≌ CoherentDerived Z) (_ : F.functor.CommShift ℤ),
      PreservesDistinguishedTriangles F.functor ∧
      ∀ T : CoherentDerived Z,
        Nonempty ((restrictFunctor i).mapDerivedCategory.obj (F.functor.obj T).obj ≅
          (shiftFunctor (DerivedCategory X.Modules) (2 : ℤ)).obj
            ((restrictFunctor i).mapDerivedCategory.obj T.obj)) ∧
        Nonempty ((restrictFunctor j).mapDerivedCategory.obj (F.functor.obj T).obj ≅
          (restrictFunctor j).mapDerivedCategory.obj T.obj)
-/

noncomputable section


section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules

universe u

namespace SplitModules

variable {X Y Z : Scheme.{u}} (i : X ⟶ Z) (j : Y ⟶ Z)
    [IsOpenImmersion i] [IsOpenImmersion j]

def restrictions : Z.Modules ⥤ X.Modules × Y.Modules :=
  (restrictFunctor i).prod' (restrictFunctor j)

def assemble : X.Modules × Y.Modules ⥤ Z.Modules where
  obj M := (pushforward i).obj M.1 ⨯ (pushforward j).obj M.2
  map f := prod.map ((pushforward i).map f.1) ((pushforward j).map f.2)
  map_id M := by ext <;> simp
  map_comp f g := by ext <;> simp

def unit : 𝟭 Z.Modules ⟶ restrictions i j ⋙ assemble i j where
  app M := prod.lift ((restrictAdjunction i).unit.app M) ((restrictAdjunction j).unit.app M)
  naturality {M N} f := by
    change f ≫ prod.lift ((restrictAdjunction i).unit.app N) ((restrictAdjunction j).unit.app N) =
      prod.lift ((restrictAdjunction i).unit.app M) ((restrictAdjunction j).unit.app M) ≫
        prod.map ((pushforward i).map ((restrictFunctor i).map f))
          ((pushforward j).map ((restrictFunctor j).map f))
    rw [prod.comp_lift, prod.lift_map]
    exact congrArg₂ (fun a b => prod.lift a b)
      ((restrictAdjunction i).unit.naturality f) ((restrictAdjunction j).unit.naturality f)

lemma unit_isIso (hc : IsCompl i.opensRange j.opensRange) (M : Z.Modules) :
    IsIso ((unit i j).app M) := by
  apply Hom.isIso_iff_isIso_app.mpr
  intro U
  let U₁ := i ''ᵁ i ⁻¹ᵁ U
  let U₂ := j ''ᵁ j ⁻¹ᵁ U
  have h₁ : U₁ ⊔ U₂ = U := by
    dsimp [U₁, U₂]
    simp_rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    rw [← inf_sup_right, hc.sup_eq_top, top_inf_eq]
  have h₂ : U₁ ⊓ U₂ = ⊥ := by
    dsimp [U₁, U₂]
    simp_rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    rw [← inf_inf_distrib_right, hc.inf_eq_bot, bot_inf_eq]
  let E := toPresheaf Z ⋙ (evaluation Z.Opensᵒᵖ Ab.{u}).obj (Opposite.op U)
  let A := (pushforward i).obj ((restrictFunctor i).obj M)
  let B := (pushforward j).obj ((restrictFunctor j).obj M)
  let c := prodComparison E A B
  let F : TopCat.Sheaf Ab Z := ⟨M.presheaf, M.isSheaf⟩
  let hlim := F.isProductOfDisjoint U₁ U₂ h₂
  let hp := limit.isLimit (pair (F.1.obj (Opposite.op U₁)) (F.1.obj (Opposite.op U₂)))
  let e' := hlim.conePointUniqueUpToIso hp
  let e := M.presheaf.mapIso (eqToIso h₁).op ≪≫ e'
  let p : M ⟶ A ⨯ B := prod.lift ((restrictAdjunction i).unit.app M)
    ((restrictAdjunction j).unit.app M)
  have h : E.map p ≫ c = e.hom := by
    apply Limits.prod.hom_ext
    · change (E.map p ≫ c) ≫ prod.fst = e.hom ≫ prod.fst
      calc
        _ = E.map p ≫ (c ≫ prod.fst) := Category.assoc _ _ _
        _ = E.map p ≫ E.map (prod.fst : A ⨯ B ⟶ A) :=
          congrArg (E.map p ≫ ·) (prodComparison_fst E A B)
        _ = E.map (p ≫ prod.fst) := (E.map_comp _ _).symm
        _ = E.map ((restrictAdjunction i).unit.app M) :=
          congrArg E.map (prod.lift_fst _ _)
        _ = _ := by
          have hf : e'.hom ≫ prod.fst = M.presheaf.map
              (homOfLE (show U₁ ≤ U₁ ⊔ U₂ from le_sup_left)).op :=
            hlim.conePointUniqueUpToIso_hom_comp hp ⟨WalkingPair.left⟩
          change ((restrictAdjunction i).unit.app M).app U =
            (M.presheaf.map (eqToIso h₁).op.hom ≫ e'.hom) ≫ prod.fst
          rw [Category.assoc, hf, ← M.presheaf.map_comp, restrictAdjunction_unit_app_app] <;>
            exact congrArg M.presheaf.map (Subsingleton.elim _ _)
    · change (E.map p ≫ c) ≫ prod.snd = e.hom ≫ prod.snd
      calc
        _ = E.map p ≫ (c ≫ prod.snd) := Category.assoc _ _ _
        _ = E.map p ≫ E.map (prod.snd : A ⨯ B ⟶ B) :=
          congrArg (E.map p ≫ ·) (prodComparison_snd E A B)
        _ = E.map (p ≫ prod.snd) := (E.map_comp _ _).symm
        _ = E.map ((restrictAdjunction j).unit.app M) :=
          congrArg E.map (prod.lift_snd _ _)
        _ = _ := by
          have hf : e'.hom ≫ prod.snd = M.presheaf.map
              (homOfLE (show U₂ ≤ U₁ ⊔ U₂ from le_sup_right)).op :=
            hlim.conePointUniqueUpToIso_hom_comp hp ⟨WalkingPair.right⟩
          change ((restrictAdjunction j).unit.app M).app U =
            (M.presheaf.map (eqToIso h₁).op.hom ≫ e'.hom) ≫ prod.snd
          rw [Category.assoc, hf, ← M.presheaf.map_comp, restrictAdjunction_unit_app_app] <;>
            exact congrArg M.presheaf.map (Subsingleton.elim _ _)
  haveI : PreservesLimitsOfShape (Discrete WalkingPair) E := by
    dsimp [E]
    haveI : HasLimitsOfShape (Discrete WalkingPair) Ab.{u} :=
      hasLimitsOfShape_of_hasFiniteLimits _ _
    haveI : PreservesLimitsOfShape (Discrete WalkingPair)
        ((evaluation Z.Opensᵒᵖ Ab.{u}).obj (Opposite.op U)) :=
      evaluation_preservesLimitsOfShape _
    exact comp_preservesLimitsOfShape _ _
  haveI : IsIso c := by dsimp only [c]; infer_instance
  haveI : IsIso (E.map p ≫ c) := h ▸ e.isIso_hom
  change IsIso (E.map p)
  exact IsIso.of_isIso_comp_right (E.map p) c

instance restriction_limits : PreservesFiniteLimits (restrictFunctor i) := by
  haveI : ReflectsLimits (toPresheaf X) := reflectsLimits_of_reflectsIsomorphisms
  constructor
  intro J _ _
  haveI : HasLimitsOfShape J Ab.{u} := hasLimitsOfShape_of_hasFiniteLimits _ _
  haveI : PreservesLimitsOfShape J (restrictFunctor i ⋙ toPresheaf X) := by
    change PreservesLimitsOfShape J (toPresheaf Z ⋙ ((Functor.whiskeringLeft _ _ Ab).obj i.opensFunctor.op))
    haveI := whiskeringLeft_preservesLimitsOfShape (D := Ab.{u}) J i.opensFunctor.op
    exact comp_preservesLimitsOfShape _ _
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (toPresheaf X)

instance restriction_additive : (restrictFunctor i).Additive :=
  Functor.additive_of_iso (restrictFunctorIsoPullback i).symm

lemma crossZero (hc : Disjoint i.opensRange j.opensRange) (M : Y.Modules) :
    IsZero ((restrictFunctor i).obj ((pushforward j).obj M)) := by
  rw [IsZero.iff_id_eq_zero]
  apply AlgebraicGeometry.Scheme.Modules.hom_ext
  intro U
  rw [Hom.id_app, Hom.zero_app]
  have hempty : j ⁻¹ᵁ (i ''ᵁ U) = ⊥ := by
    apply bot_unique
    intro t ht
    have htj : j t ∈ j.opensRange := ⟨t, rfl⟩
    have hti : j t ∈ i.opensRange := by
      obtain ⟨x, hx, h⟩ := ht
      exact ⟨x, h⟩
    exact hc.le_bot (show j t ∈ i.opensRange ⊓ j.opensRange from ⟨hti, htj⟩)
  let F : TopCat.Sheaf Ab Y := ⟨M.presheaf, M.isSheaf⟩
  have hF : IsZero (Γ(M, j ⁻¹ᵁ (i ''ᵁ U))) :=
    (isZero_zero Ab).of_iso ((F.isTerminalOfEqEmpty hempty).uniqueUpToIso (isZero_zero Ab).isTerminal)
  exact (IsZero.iff_id_eq_zero _).mp (hF.of_iso (((pushforward j).obj M).restrictAppIso i U))

def counit : assemble i j ⋙ restrictions i j ⟶ 𝟭 (X.Modules × Y.Modules) where
  app M := ⟨(restrictFunctor i).map prod.fst ≫ (restrictFunctorAdjCounitIso i).hom.app M.1,
    (restrictFunctor j).map prod.snd ≫ (restrictFunctorAdjCounitIso j).hom.app M.2⟩
  naturality {M N} f := by
    apply CategoryTheory.Prod.hom_ext
    · change (restrictFunctor i).map (prod.map ((pushforward i).map f.1) ((pushforward j).map f.2)) ≫
        (restrictFunctor i).map prod.fst ≫ (restrictFunctorAdjCounitIso i).hom.app N.1 =
        ((restrictFunctor i).map prod.fst ≫ (restrictFunctorAdjCounitIso i).hom.app M.1) ≫ f.1
      rw [← Functor.map_comp_assoc, prod.map_fst, Functor.map_comp, Category.assoc]
      exact congrArg ((restrictFunctor i).map prod.fst ≫ ·) ((restrictFunctorAdjCounitIso i).hom.naturality f.1)
    · change (restrictFunctor j).map (prod.map ((pushforward i).map f.1) ((pushforward j).map f.2)) ≫
        (restrictFunctor j).map prod.snd ≫ (restrictFunctorAdjCounitIso j).hom.app N.2 =
        ((restrictFunctor j).map prod.snd ≫ (restrictFunctorAdjCounitIso j).hom.app M.2) ≫ f.2
      rw [← Functor.map_comp_assoc, prod.map_snd, Functor.map_comp, Category.assoc]
      exact congrArg ((restrictFunctor j).map prod.snd ≫ ·) ((restrictFunctorAdjCounitIso j).hom.naturality f.2)

lemma fst_isIso_of_isZero {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasBinaryProducts C] (A B : C) (h : IsZero B) :
    IsIso (Limits.prod.fst : A ⨯ B ⟶ A) := by
  refine ⟨⟨prod.lift (𝟙 A) 0, ?_, prod.lift_fst _ _⟩⟩
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp]
  · exact h.eq_of_tgt _ _

lemma snd_isIso_of_isZero {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasBinaryProducts C] (A B : C) (h : IsZero A) :
    IsIso (Limits.prod.snd : A ⨯ B ⟶ B) := by
  refine ⟨⟨prod.lift 0 (𝟙 B), ?_, prod.lift_snd _ _⟩⟩
  apply Limits.prod.hom_ext
  · exact h.eq_of_tgt _ _
  · simp only [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]

lemma counit_isIso (hc : IsCompl i.opensRange j.opensRange) (M : X.Modules × Y.Modules) :
    IsIso ((counit i j).app M) := by
  let A := (pushforward i).obj M.1
  let B := (pushforward j).obj M.2
  let I := restrictFunctor i
  let J := restrictFunctor j
  haveI := fst_isIso_of_isZero (I.obj A) (I.obj B) (crossZero i j hc.disjoint M.2)
  haveI := snd_isIso_of_isZero (J.obj A) (J.obj B) (crossZero j i hc.disjoint.symm M.1)
  have hi : IsIso (I.map (Limits.prod.fst : A ⨯ B ⟶ A)) := by
    rw [← prodComparison_fst]
    dsimp [I]
    infer_instance
  have hj : IsIso (J.map (Limits.prod.snd : A ⨯ B ⟶ B)) := by
    rw [← prodComparison_snd]
    dsimp [J]
    infer_instance
  apply (isIso_prod_iff _ _).mpr
  constructor
  · change IsIso (I.map prod.fst ≫ (restrictFunctorAdjCounitIso i).hom.app M.1)
    infer_instance
  · change IsIso (J.map prod.snd ≫ (restrictFunctorAdjCounitIso j).hom.app M.2)
    infer_instance

def equiv (hc : IsCompl i.opensRange j.opensRange) : Z.Modules ≌ X.Modules × Y.Modules :=
  CategoryTheory.Equivalence.mk (restrictions i j) (assemble i j)
    (by haveI (M : Z.Modules) := unit_isIso i j hc M
        haveI := NatIso.isIso_of_isIso_app (unit i j)
        exact asIso (unit i j))
    (by haveI (M : X.Modules × Y.Modules) := counit_isIso i j hc M
        haveI := NatIso.isIso_of_isIso_app (counit i j)
        exact asIso (counit i j))

end SplitModules

end

section


open CategoryTheory CategoryTheory.Limits


universe u v

namespace DerivedPair


local instance prodZero {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] : HasZeroMorphisms (C × D) where
  zero _ _ := ⟨(0, 0)⟩
  comp_zero f Z := CategoryTheory.Prod.hom_ext (comp_zero (f := f.1)) (comp_zero (f := f.2))
  zero_comp X {Y Z} f := CategoryTheory.Prod.hom_ext (zero_comp (f := f.1)) (zero_comp (f := f.2))

local instance fstZero {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] :
    (CategoryTheory.Prod.fst C D).PreservesZeroMorphisms where
  map_zero _ _ := rfl

local instance sndZero {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] :
    (CategoryTheory.Prod.snd C D).PreservesZeroMorphisms where
  map_zero _ _ := rfl

private abbrev shape := ComplexShape.up ℤ

section Complexes
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]

def complexSections : CochainComplex (C × D) ℤ ⥤ CochainComplex C ℤ × CochainComplex D ℤ :=
  ((CategoryTheory.Prod.fst C D).mapHomologicalComplex shape).prod'
    ((CategoryTheory.Prod.snd C D).mapHomologicalComplex shape)

def complexGlue : CochainComplex C ℤ × CochainComplex D ℤ ⥤ CochainComplex (C × D) ℤ where
  obj K :=
    { X := fun n => (K.1.X n, K.2.X n)
      d := fun a b => (K.1.d a b, K.2.d a b)
      shape := fun a b h => CategoryTheory.Prod.hom_ext (K.1.shape _ _ h) (K.2.shape _ _ h)
      d_comp_d' := fun a b c _ _ => CategoryTheory.Prod.hom_ext (K.1.d_comp_d _ _ _) (K.2.d_comp_d _ _ _) }
  map f :=
    { f := fun n => (f.1.f n, f.2.f n)
      comm' := fun a b _ => CategoryTheory.Prod.hom_ext (f.1.comm a b) (f.2.comm a b) }

def complexEquiv : CochainComplex (C × D) ℤ ≌ CochainComplex C ℤ × CochainComplex D ℤ :=
  CategoryTheory.Equivalence.mk complexSections complexGlue
    (NatIso.ofComponents
      (fun K => by
        change K ≅ complexGlue.obj (complexSections.obj K)
        refine HomologicalComplex.Hom.isoOfComponents (fun n => (prod.etaIso (K.X n)).symm) ?_
        intro a b _
        apply CategoryTheory.Prod.hom_ext
        · change 𝟙 _ ≫ (K.d a b).1 = (K.d a b).1 ≫ 𝟙 _
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        · change 𝟙 _ ≫ (K.d a b).2 = (K.d a b).2 ≫ 𝟙 _
          exact (Category.id_comp _).trans (Category.comp_id _).symm)
      (fun f => by
        ext n
        · change (f.f n).1 ≫ 𝟙 _ = 𝟙 _ ≫ (f.f n).1
          simp
        · change (f.f n).2 ≫ 𝟙 _ = 𝟙 _ ≫ (f.f n).2
          simp))
    (NatIso.ofComponents
      (fun K => by
        change complexSections.obj (complexGlue.obj K) ≅ K
        exact ((HomologicalComplex.Hom.isoOfComponents (fun n => Iso.refl (K.1.X n))
          (fun a b _ => by change 𝟙 _ ≫ K.1.d a b = K.1.d a b ≫ 𝟙 _; simp)).prod
        (HomologicalComplex.Hom.isoOfComponents (fun n => Iso.refl (K.2.X n))
          (fun a b _ => by change 𝟙 _ ≫ K.2.d a b = K.2.d a b ≫ 𝟙 _; simp))) ≪≫ prod.etaIso K)
      (fun f => by
        ext n
        · change f.1.f n ≫ (𝟙 _ ≫ 𝟙 _) = (𝟙 _ ≫ 𝟙 _) ≫ f.1.f n
          simp only [Category.comp_id, Category.id_comp]
        · change f.2.f n ≫ (𝟙 _ ≫ 𝟙 _) = (𝟙 _ ≫ 𝟙 _) ≫ f.2.f n
          simp only [Category.comp_id, Category.id_comp]))

end Complexes

section Derived
variable {A C D : Type u} [Category.{v} A] [Category.{v} C] [Category.{v} D]
  [Abelian A] [Abelian C] [Abelian D]
  [HasDerivedCategory.{u} A] [HasDerivedCategory.{u} C] [HasDerivedCategory.{u} D]
  (I : A ⥤ C) (J : A ⥤ D) [I.Additive] [J.Additive]
  [PreservesFiniteLimits I] [PreservesFiniteColimits I] [PreservesFiniteLimits J] [PreservesFiniteColimits J]
  [(I.prod' J).IsEquivalence]

def sectionsEquiv :
    CochainComplex A ℤ ≌ (CochainComplex C ℤ × CochainComplex D ℤ) := by
  haveI : (I.prod' J).PreservesZeroMorphisms := ⟨fun X Y => CategoryTheory.Prod.hom_ext
     (I.map_zero X Y) (J.map_zero X Y)⟩
  exact ((I.prod' J).asEquivalence.mapHomologicalComplex shape).trans complexEquiv

lemma isIso_map_homologyMap {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℤ)
    (hi : QuasiIso ((I.mapHomologicalComplex shape).map f)) :
    IsIso (I.map (HomologicalComplex.homologyMap f n)) := by
  haveI := hi
  let φ := (HomologicalComplex.shortComplexFunctor A shape n).map f
  haveI : IsIso (ShortComplex.homologyMap (I.mapShortComplex.map φ)) := by
    letI hψ := (quasiIsoAt_iff ((I.mapHomologicalComplex shape).map f) n).mp
      (inferInstanceAs (QuasiIsoAt ((I.mapHomologicalComplex shape).map f) n))
    letI : ShortComplex.QuasiIso (I.mapShortComplex.map φ) := hψ
    infer_instance
  have h := ShortComplex.mapHomologyIso_hom_naturality φ I
  have hcomp : IsIso (ShortComplex.homologyMap (I.mapShortComplex.map φ) ≫
      (((HomologicalComplex.shortComplexFunctor A shape n).obj L).mapHomologyIso I).hom) := by
    exact IsIso.comp_isIso' (by assumption) (Iso.isIso_hom _)
  have hlast : IsIso ((((HomologicalComplex.shortComplexFunctor A shape n).obj K).mapHomologyIso I).hom ≫
      I.map (HomologicalComplex.homologyMap f n)) := h ▸ hcomp
  exact @IsIso.of_isIso_comp_left C _ _ _ _
    (((HomologicalComplex.shortComplexFunctor A shape n).obj K).mapHomologyIso I).hom
    (I.map (HomologicalComplex.homologyMap f n)) (Iso.isIso_hom _) hlast

lemma jointQuasiIso {K L : CochainComplex A ℤ} (f : K ⟶ L)
    (hi : QuasiIso ((I.mapHomologicalComplex shape).map f))
    (hj : QuasiIso ((J.mapHomologicalComplex shape).map f)) : QuasiIso f := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI : IsIso ((I.prod' J).map (HomologicalComplex.homologyMap f n)) :=
    (isIso_prod_iff _ _).mpr ⟨isIso_map_homologyMap I f n hi, isIso_map_homologyMap J f n hj⟩
  exact isIso_of_reflects_iso _ (I.prod' J)

lemma mapDerivedPairIsEquivalence : (I.mapDerivedCategory.prod' J.mapDerivedCategory).IsEquivalence := by
  let Q := DerivedCategory.Q (C := A)
  let Q' := (DerivedCategory.Q (C := C)).prod (DerivedCategory.Q (C := D))
  let W := HomologicalComplex.quasiIso A shape
  let W' := (HomologicalComplex.quasiIso C shape).prod (HomologicalComplex.quasiIso D shape)
  let E := sectionsEquiv I J
  let L := E.functor ⋙ Q'
  have hQ' : Q'.IsLocalization W' := by dsimp [Q', W']; infer_instance
  have hL : L.IsLocalization W := by
    apply Functor.IsLocalization.of_equivalence_source Q' W' L W E.symm
    · intro K M f hf
      apply MorphismProperty.le_isoClosure
      apply jointQuasiIso I J
      · haveI : QuasiIso f.1 := hf.1
        let P := CategoryTheory.Prod.fst (CochainComplex C ℤ) (CochainComplex D ℤ)
        change QuasiIso ((P.map (E.functor.map (E.inverse.map f))))
        exact (quasiIso_iff_of_arrow_mk_iso _ f.1
          (Arrow.isoMk (P.mapIso (E.counitIso.app K)) (P.mapIso (E.counitIso.app M))
            (congrArg (fun g => g.1) (E.counitIso.hom.naturality f)).symm)).mpr inferInstance
      · haveI : QuasiIso f.2 := hf.2
        let P := CategoryTheory.Prod.snd (CochainComplex C ℤ) (CochainComplex D ℤ)
        change QuasiIso ((P.map (E.functor.map (E.inverse.map f))))
        exact (quasiIso_iff_of_arrow_mk_iso _ f.2
          (Arrow.isoMk (P.mapIso (E.counitIso.app K)) (P.mapIso (E.counitIso.app M))
            (congrArg (fun g => g.2) (E.counitIso.hom.naturality f)).symm)).mpr inferInstance
    · intro K M f hf
      haveI : QuasiIso f := hf
      apply Localization.inverts Q' W'
      exact ⟨inferInstanceAs (QuasiIso ((I.mapHomologicalComplex shape).map f)),
        inferInstanceAs (QuasiIso ((J.mapHomologicalComplex shape).map f))⟩
    · exact (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight E.counitIso _ ≪≫ Functor.leftUnitor _
  apply Functor.isEquivalence_of_iso (Localization.isoUniqFunctor Q L W _ ?_).symm
  exact NatIso.ofComponents (fun K => (I.mapDerivedCategoryFactors.app K).prod
    (J.mapDerivedCategoryFactors.app K)) (fun f => CategoryTheory.Prod.hom_ext
      (I.mapDerivedCategoryFactors.hom.naturality f) (J.mapDerivedCategoryFactors.hom.naturality f))

end Derived
end DerivedPair

end

section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open SheafOfModules

universe u v

namespace FiniteSchemeModules

instance mappedFinite {C D : Type u} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{u}} {S : Sheaf K RingCat.{u}}
    [HasSheafify J Ab.{u}] [HasSheafify K Ab.{u}]
    [J.WEqualsLocallyBijective Ab.{u}] [K.WEqualsLocallyBijective Ab.{u}]
    {M : SheafOfModules R} (P : M.Presentation) [P.IsFinite]
    (F : SheafOfModules R ⥤ SheafOfModules S) [PreservesColimitsOfSize.{u,u} F]
    (η : SheafOfModules.unit S ≅ F.obj (SheafOfModules.unit R)) : (P.map F η).IsFinite where
  isFiniteType_generators := ⟨by rw [Presentation.map_generators_I]; infer_instance⟩
  isFiniteType_relations := ⟨by rw [Presentation.map_relations_I]; infer_instance⟩

lemma fpOfPresentation {X : Scheme.{u}} {M : X.Modules}
    (P : M.Presentation) [P.IsFinite] : M.IsFinitePresentation := by
  constructor
  let Q : M.QuasicoherentData := P.quasicoherentData
  have hQ : Q.IsFinitePresentation := by
    constructor
    intro a
    dsimp [Q, Presentation.quasicoherentData]
    let V : X.Opens := a
    haveI : (SheafOfModules.pushforward.{u} (F := Over.forget V)
        (𝟙 (X.ringCatSheaf.over V))).IsLeftAdjoint :=
      isLeftAdjoint_pushforward_of_isIso _
    exact mappedFinite _ (SheafOfModules.pushforward.{u} (F := Over.forget V)
      (𝟙 (X.ringCatSheaf.over V))) _
  exact ⟨Q, hQ⟩

lemma fpZero (X : Scheme.{u}) {M : X.Modules} (hM : IsZero M) : M.IsFinitePresentation := by
  let A : X.Modules := free (R := X.ringCatSheaf) PEmpty.{u+1}
  let f : A ⟶ A := 𝟙 A
  let g : A ⟶ M := 0
  let h : f ≫ g = 0 := comp_zero
  let p := presentationOfIsCokernelFree f g h
    (CokernelCofork.IsColimit.ofEpiOfIsZero _ (by dsimp [f]; infer_instance) hM)
  haveI : p.IsFinite := ⟨⟨inferInstanceAs (Finite PEmpty.{u+1})⟩,
    ⟨inferInstanceAs (Finite PEmpty.{u+1})⟩⟩
  exact fpOfPresentation p

lemma fpUnit (X : Scheme.{u}) : (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation := by
  let M := SheafOfModules.unit X.ringCatSheaf
  let A := free (R := X.ringCatSheaf) PUnit.{u+1}
  let B := free (R := X.ringCatSheaf) PEmpty.{u+1}
  let f : B ⟶ A := 0
  let g : A ⟶ M := Sigma.desc (fun _ => 𝟙 M)
  let h : f ≫ g = 0 := zero_comp
  let q : M ⟶ A := Sigma.ι (fun (_ : PUnit.{u+1}) => M) PUnit.unit
  have e₁ : q ≫ g = 𝟙 M := Sigma.ι_desc _ _
  have e₂ : g ≫ q = 𝟙 A := by
    apply Sigma.hom_ext
    intro i
    cases i
    change q ≫ g ≫ q = q ≫ 𝟙 A
    rw [← Category.assoc, e₁, Category.id_comp, Category.comp_id]
  let p := presentationOfIsCokernelFree f g h
    (CokernelCofork.IsColimit.ofπ _ _ (fun x _ => q ≫ x)
      (fun x _ => by rw [← Category.assoc, e₂, Category.id_comp])
      (fun x _ b hb => by rw [← Category.id_comp b, ← e₁, Category.assoc, hb]))
  haveI : p.IsFinite := ⟨⟨inferInstanceAs (Finite PUnit.{u+1})⟩,
    ⟨inferInstanceAs (Finite PEmpty.{u+1})⟩⟩
  exact fpOfPresentation p

lemma fpPushforward {C D : Type u} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{u}} {S : Sheaf K RingCat.{u}}
    [HasPullbacks C] [HasPullbacks D]
    [∀ V, HasSheafify (J.over V) Ab.{u}] [∀ U, HasSheafify (K.over U) Ab.{u}]
    [∀ V, (J.over V).WEqualsLocallyBijective Ab.{u}]
    [∀ U, (K.over U).WEqualsLocallyBijective Ab.{u}]
    (G : D ⥤ C) [G.IsLeftAdjoint] [G.IsContinuous K J] [G.IsCocontinuous K J]
    [∀ U, (Over.post (X := U) G).IsContinuous (K.over U) (J.over _)]
    (φ : S ⟶ (G.sheafPushforwardContinuous _ _ _).obj R) [IsIso φ]
    (η : (SheafOfModules.pushforward.{u} φ).obj (SheafOfModules.unit R) ≅
      SheafOfModules.unit S) (M : SheafOfModules.{u} R) [M.IsFinitePresentation] :
    ((SheafOfModules.pushforward.{u} φ).obj M).IsFinitePresentation := by
  obtain ⟨P, hP⟩ := IsFinitePresentation.exists_quasicoherentData M
  haveI h (U : D) (V : C) (a : G.obj U ⟶ V) :
      PreservesColimitsOfSize.{u,u} <|
      SheafOfModules.pushforward.{u} (R := R.over V)
        (F := Over.post (X := U) G ⋙ Over.map a)
        (((Over.forget U).sheafPushforwardContinuous RingCat.{u} (K.over U) K).map φ) := by
    let G' := Over.post (X := U) G ⋙ Over.map a
    have : G'.IsContinuous (K.over U) (J.over V) := Functor.isContinuous_comp _ _ _ (J.over _) _
    have : G'.IsCocontinuous (K.over U) (J.over V) := isCocontinuous_comp _ _ _ (J.over _)
    let b : S.over U ⟶
        (G'.sheafPushforwardContinuous RingCat.{u} (K.over U) (J.over V)).obj (R.over V) :=
      ((Over.forget U).sheafPushforwardContinuous RingCat.{u} (K.over U) K).map φ
    haveI : IsIso b := by
      change IsIso (((Over.forget U).sheafPushforwardContinuous RingCat.{u} (K.over U) K).map φ)
      infer_instance
    haveI : (SheafOfModules.pushforward.{u} b).IsLeftAdjoint := isLeftAdjoint_pushforward_of_isIso b
    change PreservesColimitsOfSize.{u,u} (SheafOfModules.pushforward.{u} b)
    infer_instance
  constructor
  let Q : ((SheafOfModules.pushforward.{u} φ).obj M).QuasicoherentData := P.pushforward G φ η h
  have hQ : Q.IsFinitePresentation := by
    constructor
    intro a
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · exact (hP.isFinite_presentation a.2.1).isFiniteType_generators.finite
    · exact (hP.isFinite_presentation a.2.1).isFiniteType_relations.finite
  exact ⟨Q, hQ⟩

lemma fpRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules)
    [M.IsFinitePresentation] : (M.restrict f).IsFinitePresentation := by
  let α : X.presheaf ⟶ f.opensFunctor.op ⋙ Y.presheaf := { app U := (f.appIso U.unop).inv }
  haveI (U : X.Opensᵒᵖ) : IsIso (α.app U) := (f.appIso U.unop).isIso_inv
  haveI : IsIso α := NatIso.isIso_of_isIso_app α
  let S : Sheaf (Opens.grothendieckTopology X) RingCat.{u} := X.ringCatSheaf
  let R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u} := Y.ringCatSheaf
  let φ : S ⟶ (f.opensFunctor.sheafPushforwardContinuous _ _ _).obj R :=
    ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩
  haveI : IsIso φ := by
    rw [← isIso_iff_of_reflects_iso _ (ObjectProperty.ι _)]
    change IsIso (Functor.whiskerRight α (forget₂ CommRingCat RingCat))
    infer_instance
  exact fpPushforward f.opensFunctor φ (restrictUnitIso f) M

lemma fpOver {Z X : Scheme.{u}} (i : X ⟶ Z) [IsOpenImmersion i] (M : Z.Modules)
    [hM : (M.restrict i).IsFinitePresentation] :
    (M.over i.opensRange).IsFinitePresentation := by
  let U := i.opensRange
  let e := overEquiv U
  let N := (M.restrict i).restrict i.isoOpensRange.inv
  haveI : N.IsFinitePresentation := fpRestrict i.isoOpensRange.inv (M.restrict i)
  let t : e.functor.obj (M.over U) ≅ N :=
    (overFunctorEquiv U).app M ≪≫
    (restrictFunctorCongr i.isoOpensRange_inv_comp.symm).app M ≪≫
    (restrictFunctorComp i.isoOpensRange.inv i).app M
  haveI h : (e.functor.obj (M.over U)).IsFinitePresentation :=
    (isFinitePresentation (U : Scheme.{u}).ringCatSheaf).prop_of_iso t.symm
      (show N.IsFinitePresentation from inferInstance)
  let G := U.overEquivalence.functor
  haveI : G.PreservesOneHypercovers.{u} ((Opens.grothendieckTopology Z).over U)
      (Opens.grothendieckTopology (↥U)) :=
    Functor.PreservesOneHypercovers.of_coverPreserving (CoverPreserving.of_isContinuous G _ _)
  let φ := (U.sheafRestrictSheafEquivOver.app Z.ringCatSheaf).inv
  have hφ : IsIso φ := (U.sheafRestrictSheafEquivOver.app Z.ringCatSheaf).isIso_inv
  haveI h' : (e.inverse.obj (e.functor.obj (M.over U))).IsFinitePresentation := by
    change ((SheafOfModules.pushforward.{u} φ).obj _).IsFinitePresentation
    exact @fpPushforward _ _ _ _ _ _ _ _ _ _ _ _ _ _ G _ _ _ _ φ hφ
      (U.sheafOfModulesEquivOverInverseUnit Z.ringCatSheaf) (e.functor.obj (M.over U)) h
  exact (isFinitePresentation (Z.ringCatSheaf.over U)).prop_of_iso
    (e.unitIso.app (M.over U)).symm h'

lemma fpOfComplementaryRestrictions {X Y Z : Scheme.{u}} (i : X ⟶ Z) (j : Y ⟶ Z)
    [IsOpenImmersion i] [IsOpenImmersion j] (hc : IsCompl i.opensRange j.opensRange)
    (M : Z.Modules) [(M.restrict i).IsFinitePresentation] [(M.restrict j).IsFinitePresentation] :
    M.IsFinitePresentation := by
  let U : ULift.{u} Bool → Z.Opens := fun b => if b.down then i.opensRange else j.opensRange
  have hU : (Opens.grothendieckTopology Z).CoversTop U := by
    apply (Opens.coversTop_iff Z U).mpr
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    intro z _
    rw [TopologicalSpace.Opens.mem_iSup]
    have hz : z ∈ i.opensRange ⊔ j.opensRange := by rw [hc.sup_eq_top]; trivial
    rcases hz with hz | hz
    · exact ⟨ULift.up true, hz⟩
    · exact ⟨ULift.up false, hz⟩
  haveI h (b : ULift.{u} Bool) : (M.over (U b)).IsFinitePresentation := by
    rcases b with ⟨b⟩
    cases b
    · exact fpOver j M
    · exact fpOver i M
  let P (b : ULift.{u} Bool) := (IsFinitePresentation.exists_quasicoherentData (M.over (U b))).choose
  haveI hP (b : ULift.{u} Bool) : (P b).IsFinitePresentation :=
    (IsFinitePresentation.exists_quasicoherentData (M.over (U b))).choose_spec
  constructor
  let Q : M.QuasicoherentData := QuasicoherentData.bind M U hU P
  have hQ : Q.IsFinitePresentation := by
    constructor
    intro a
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · exact ((hP a.1).isFinite_presentation a.2).isFiniteType_generators.finite
    · exact ((hP a.1).isFinite_presentation a.2).isFiniteType_relations.finite
  exact ⟨Q, hQ⟩

end FiniteSchemeModules

end

section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open OMA.S_mo_152049

universe u

namespace SplitDescent

private abbrev shape := ComplexShape.up ℤ

variable {X Z : Scheme.{u}} (π : Z ⟶ X) (i j : X ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j]

def termwiseRestrictionIso (hi : i ≫ π = 𝟙 X) :
    Scheme.Modules.pullback π ⋙ restrictFunctor i ≅ 𝟭 X.Modules :=
  Functor.isoWhiskerLeft _ (restrictFunctorIsoPullback i) ≪≫
    pullbackComp i π ≪≫ pullbackCongr hi ≪≫ pullbackId X

lemma descendsIsomorphic [PreservesFiniteLimits (restrictFunctor i)]
    [PreservesFiniteLimits (restrictFunctor j)]
    [(restrictFunctor i).Additive] [(restrictFunctor j).Additive]
    (hi : i ≫ π = 𝟙 X) (hj : j ≫ π = 𝟙 X)
    {T : CoherentDerived Z} (hT : Descends π T) :
    Nonempty ((restrictFunctor i).mapDerivedCategory.obj T.obj ≅
      (restrictFunctor j).mapDerivedCategory.obj T.obj) := by
  obtain ⟨K, _, ⟨e⟩⟩ := hT
  let P := Scheme.Modules.pullback π
  have iso (s : X ⟶ Z) [IsOpenImmersion s] [PreservesFiniteLimits (restrictFunctor s)]
      [(restrictFunctor s).Additive] (hs : s ≫ π = 𝟙 X) :
      (restrictFunctor s).mapDerivedCategory.obj T.obj ≅ DerivedCategory.Q.obj K := by
    let R := restrictFunctor s
    exact (R.mapDerivedCategory.mapIso e).symm ≪≫
      R.mapDerivedCategoryFactors.app ((P.mapHomologicalComplex shape).obj K) ≪≫
      DerivedCategory.Q.mapIso ((Functor.mapHomologicalComplexCompIso
        (termwiseRestrictionIso π s hs) shape).app K) ≪≫
      DerivedCategory.Q.mapIso ((Functor.mapHomologicalComplexIdIso X.Modules shape).app K)
  exact ⟨iso i hi ≪≫ (iso j hj).symm⟩

lemma singleTwoShiftNotIso {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (M : C) (hM : ¬ IsZero M) :
    ¬ Nonempty ((shiftFunctor (DerivedCategory C) (2 : ℤ)).obj
      ((DerivedCategory.singleFunctor C 0).obj M) ≅ (DerivedCategory.singleFunctor C 0).obj M) := by
  rintro ⟨e⟩
  let H := DerivedCategory.homologyFunctor C 0
  let K := (CochainComplex.singleFunctor C 0).obj M
  let A := (shiftFunctor (CochainComplex C ℤ) (2 : ℤ)).obj K
  have hA : IsZero (A.X 0) := HomologicalComplex.isZero_single_obj_X shape 0 M 2 (by omega)
  have hz : IsZero ((HomologicalComplex.homologyFunctor C shape 0).obj A) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ hA
  have ziso : H.obj ((shiftFunctor (DerivedCategory C) (2 : ℤ)).obj
      ((DerivedCategory.singleFunctor C 0).obj M)) ≅
      (HomologicalComplex.homologyFunctor C shape 0).obj A :=
    H.mapIso ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app K).symm ≪≫
      (DerivedCategory.homologyFunctorFactors C 0).app A
  exact hM (hz.of_iso (((DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app M).symm ≪≫
    (H.mapIso e).symm ≪≫ ziso))

private abbrev unitModule (X : Scheme.{u}) := SheafOfModules.unit X.ringCatSheaf

private abbrev unitComplex (X : Scheme.{u}) :=
  (CochainComplex.singleFunctor X.Modules 0).obj (unitModule X)

lemma unitComplexBounded (X : Scheme.{u})
    (hUnit : (unitModule X).IsFinitePresentation)
    (hZero : ∀ M : X.Modules, IsZero M → M.IsFinitePresentation) :
    BoundedCoherent (unitComplex X) := by
  have hZ (n : ℤ) (hn : n ≠ 0) : IsZero ((unitComplex X).X n) :=
    HomologicalComplex.isZero_single_obj_X shape 0 (unitModule X) n hn
  refine ⟨?_, 0, 0, fun n hn => hZ n (by omega)⟩
  intro n
  by_cases hn : n = 0
  · subst n
    exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      (HomologicalComplex.singleObjXSelf shape 0 (unitModule X)).symm hUnit
  · exact hZero _ (hZ _ hn)

def unitObject (X : Scheme.{u}) (hX : BoundedCoherent (unitComplex X)) : CoherentDerived X :=
  ⟨DerivedCategory.Q.obj (unitComplex X), ⟨unitComplex X, hX, ⟨Iso.refl _⟩⟩⟩

private def unitPullbackIso {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    [Functor.IsContinuous F J K] [F.Final]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] :
    (SheafOfModules.pullback.{u} φ).obj (SheafOfModules.unit S) ≅ SheafOfModules.unit R :=
  asIso (SheafOfModules.pullbackObjUnitToUnit φ)

lemma unitDescends (hX : BoundedCoherent (unitComplex X))
    (hZ : BoundedCoherent (unitComplex Z)) : Descends π (unitObject Z hZ) := by
  let G := TopologicalSpace.Opens.map π.base
  haveI : PreservesLimit (Functor.empty.{0} X.Opens) G :=
    preservesTerminal_of_iso G
      (G.mapIso (terminalIsTerminal.uniqueUpToIso Limits.isTerminalTop) ≪≫
      eqToIso (TopologicalSpace.Opens.map_top π.base) ≪≫
      Limits.isTerminalTop.uniqueUpToIso terminalIsTerminal)
  haveI : (TopologicalSpace.Opens.map π.base).Final := inferInstanceAs G.Final
  haveI : (SheafOfModules.pushforward.{u} π.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs ((Scheme.Modules.pushforward π).IsRightAdjoint)
  let φ : X.ringCatSheaf ⟶
      ((TopologicalSpace.Opens.map π.base).sheafPushforwardContinuous RingCat.{u} _ _).obj
        Z.ringCatSheaf := π.toRingCatSheafHom
  haveI : (SheafOfModules.pushforward.{u} φ).IsRightAdjoint :=
    inferInstanceAs ((Scheme.Modules.pushforward π).IsRightAdjoint)
  let e : (Scheme.Modules.pullback π).obj (unitModule X) ≅ unitModule Z := unitPullbackIso φ
  exact ⟨unitComplex X, hX, ⟨DerivedCategory.Q.mapIso
    (((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback π) shape 0).app (unitModule X)) ≪≫
    (CochainComplex.singleFunctor Z.Modules 0).mapIso e)⟩⟩

def unitRestrict (hZ : BoundedCoherent (unitComplex Z))
    [PreservesFiniteLimits (restrictFunctor i)] [(restrictFunctor i).Additive] :
    (restrictFunctor i).mapDerivedCategory.obj (unitObject Z hZ).obj ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (unitModule X) :=
  (restrictFunctor i).mapDerivedCategory.mapIso
    ((DerivedCategory.singleFunctorIsoCompQ Z.Modules 0).app (unitModule Z)).symm ≪≫
  ((restrictFunctor i).mapDerivedCategorySingleFunctor 0).app (unitModule Z) ≪≫
  (DerivedCategory.singleFunctor X.Modules 0).mapIso (restrictUnitIso i)

lemma unitNotZero (k : Type u) [Field k] : ¬ IsZero (unitModule (fieldSpectrum k)) := by
  intro h
  let X := fieldSpectrum k
  let U : X.Opens := ⊤
  have h' := congrArg (fun f : unitModule X ⟶ unitModule X => f.val.app (Opposite.op U))
    (h.eq_of_src (𝟙 _) 0)
  have h'' : (1 : Γ(X, U)) = 0 := ConcreteCategory.congr_hom h' (1 : Γ(X, U))
  exact one_ne_zero (α := k) (by
    have h''' := congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom h''
    simpa [U, X] using h''')

end SplitDescent

end

section


open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated


namespace SplitShift


section Product
variable (C D : Type*) [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]

def productCore : ShiftMkCore (C × D) ℤ where
  F n := (shiftFunctor C n).prod (shiftFunctor D n)
  zero := NatIso.ofComponents
    (fun X => ((shiftFunctorZero C ℤ).app X.1).prod ((shiftFunctorZero D ℤ).app X.2))
    (fun f => CategoryTheory.Prod.hom_ext
      ((shiftFunctorZero C ℤ).hom.naturality f.1) ((shiftFunctorZero D ℤ).hom.naturality f.2))
  add a b := NatIso.ofComponents
    (fun X => ((shiftFunctorAdd C a b).app X.1).prod ((shiftFunctorAdd D a b).app X.2))
    (fun f => CategoryTheory.Prod.hom_ext
      ((shiftFunctorAdd C a b).hom.naturality f.1) ((shiftFunctorAdd D a b).hom.naturality f.2))
  assoc_hom_app a b c X := by
    apply CategoryTheory.Prod.hom_ext
    · simpa [shiftFunctorAdd', ← eqToHom_map (CategoryTheory.Prod.fst C D)] using
        shiftFunctorAdd_assoc_hom_app (C := C) a b c X.1
    · simpa [shiftFunctorAdd', ← eqToHom_map (CategoryTheory.Prod.snd C D)] using
        shiftFunctorAdd_assoc_hom_app (C := D) a b c X.2
  zero_add_hom_app n X := by
    apply CategoryTheory.Prod.hom_ext
    · simpa [← eqToHom_map (CategoryTheory.Prod.fst C D)] using
        shiftFunctorAdd_zero_add_hom_app (C := C) n X.1
    · simpa [← eqToHom_map (CategoryTheory.Prod.snd C D)] using
        shiftFunctorAdd_zero_add_hom_app (C := D) n X.2
  add_zero_hom_app n X := by
    apply CategoryTheory.Prod.hom_ext
    · simpa [← eqToHom_map (CategoryTheory.Prod.fst C D)] using
        shiftFunctorAdd_add_zero_hom_app (C := C) n X.1
    · simpa [← eqToHom_map (CategoryTheory.Prod.snd C D)] using
        shiftFunctorAdd_add_zero_hom_app (C := D) n X.2

instance productShift : HasShift (C × D) ℤ := hasShiftMk _ _ (productCore C D)

instance prodFstShift : (CategoryTheory.Prod.fst C D).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by
    ext X
    simp only [Functor.CommShift.isoZero_hom_app, Iso.refl_hom, NatTrans.id_app]
    exact ((shiftFunctorZero C ℤ).app X.1).hom_inv_id.symm
  commShiftIso_add a b := by
    ext X
    let P := CategoryTheory.Prod.fst C D
    let ea : shiftFunctor (C × D) a ⋙ P ≅ P ⋙ shiftFunctor C a := Iso.refl _
    let eb : shiftFunctor (C × D) b ⋙ P ≅ P ⋙ shiftFunctor C b := Iso.refl _
    change 𝟙 _ = (Functor.CommShift.isoAdd ea eb).hom.app X
    rw [Functor.CommShift.isoAdd_hom_app ea eb]
    change 𝟙 _ = (shiftFunctorAdd C a b).hom.app X.1 ≫ 𝟙 _ ≫
      (shiftFunctor C b).map (𝟙 _) ≫ (shiftFunctorAdd C a b).inv.app X.1
    simp

instance prodSndShift : (CategoryTheory.Prod.snd C D).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by
    ext X
    simp only [Functor.CommShift.isoZero_hom_app, Iso.refl_hom, NatTrans.id_app]
    exact ((shiftFunctorZero D ℤ).app X.2).hom_inv_id.symm
  commShiftIso_add a b := by
    ext X
    let P := CategoryTheory.Prod.snd C D
    let ea : shiftFunctor (C × D) a ⋙ P ≅ P ⋙ shiftFunctor D a := Iso.refl _
    let eb : shiftFunctor (C × D) b ⋙ P ≅ P ⋙ shiftFunctor D b := Iso.refl _
    change 𝟙 _ = (Functor.CommShift.isoAdd ea eb).hom.app X
    rw [Functor.CommShift.isoAdd_hom_app ea eb]
    change 𝟙 _ = (shiftFunctorAdd D a b).hom.app X.2 ≫ 𝟙 _ ≫
      (shiftFunctor D b).map (𝟙 _) ≫ (shiftFunctorAdd D a b).inv.app X.2
    simp

instance prodPairShift {A : Type*} [Category* A] [HasShift A ℤ]
    (I : A ⥤ C) (J : A ⥤ D) [I.CommShift ℤ] [J.CommShift ℤ] :
    (I.prod' J).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun X => ((I.commShiftIso n).app X).prod ((J.commShiftIso n).app X))
    (fun f => CategoryTheory.Prod.hom_ext
      ((I.commShiftIso n).hom.naturality f) ((J.commShiftIso n).hom.naturality f))
  commShiftIso_zero := by
    apply Iso.ext
    apply NatTrans.ext
    funext X
    apply CategoryTheory.Prod.hom_ext
    · exact NatTrans.congr_app (congrArg Iso.hom (I.commShiftIso_zero ℤ)) X
    · exact NatTrans.congr_app (congrArg Iso.hom (J.commShiftIso_zero ℤ)) X
  commShiftIso_add a b := by
    apply Iso.ext
    apply NatTrans.ext
    funext X
    apply CategoryTheory.Prod.hom_ext
    · exact NatTrans.congr_app (congrArg Iso.hom (I.commShiftIso_add a b)) X
    · exact NatTrans.congr_app (congrArg Iso.hom (J.commShiftIso_add a b)) X

instance prodFunctorShift {A B : Type*} [Category* A] [Category* B]
    [HasShift A ℤ] [HasShift B ℤ] (I : A ⥤ C) (J : B ⥤ D) [I.CommShift ℤ] [J.CommShift ℤ] :
    (I.prod J).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun X => ((I.commShiftIso n).app X.1).prod ((J.commShiftIso n).app X.2))
    (fun f => CategoryTheory.Prod.hom_ext
      ((I.commShiftIso n).hom.naturality f.1) ((J.commShiftIso n).hom.naturality f.2))
  commShiftIso_zero := by
    apply Iso.ext
    apply NatTrans.ext
    funext X
    apply CategoryTheory.Prod.hom_ext
    · exact NatTrans.congr_app (congrArg Iso.hom (I.commShiftIso_zero ℤ)) X.1
    · exact NatTrans.congr_app (congrArg Iso.hom (J.commShiftIso_zero ℤ)) X.2
  commShiftIso_add a b := by
    apply Iso.ext
    apply NatTrans.ext
    funext X
    apply CategoryTheory.Prod.hom_ext
    · exact NatTrans.congr_app (congrArg Iso.hom (I.commShiftIso_add a b)) X.1
    · exact NatTrans.congr_app (congrArg Iso.hom (J.commShiftIso_add a b)) X.2

end Product

section EvenShift
variable (C : Type*) [Category* C] [HasShift C ℤ]

instance shiftComm (n : ℤ) : (shiftFunctor C n).CommShift ℤ where
  commShiftIso a := shiftFunctorComm C a n
  commShiftIso_zero := by
    ext X
    simp only [Functor.CommShift.isoZero_hom_app]
    rw [← shiftFunctorComm_symm C n 0, Iso.symm_hom,
      ← cancel_epi ((shiftFunctorComm C n 0).hom.app X), Iso.hom_inv_id_app]
    dsimp
    rw [← Category.assoc, ← shiftFunctorZero_hom_app_shift, Iso.hom_inv_id_app]
  commShiftIso_add a b := by
    ext X
    simp only [Functor.CommShift.isoAdd_hom_app]
    rw [← cancel_mono ((shiftFunctorAdd C a b).hom.app (X⟦n⟧)), Category.assoc,
      Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    dsimp
    simp only [Category.comp_id]
    rw [← cancel_epi ((shiftFunctorComm C n (a + b)).hom.app X), ← Category.assoc,
      ← shiftFunctorComm_symm C n (a + b), Iso.symm_hom, Iso.hom_inv_id_app, Category.id_comp]
    rw [← Category.assoc, shiftFunctorComm_hom_app_comp_shift_shiftFunctorAdd_hom_app]
    simp only [Category.assoc, ← shiftFunctorComm_symm C n a, ← shiftFunctorComm_symm C n b,
      Iso.symm_hom, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
      Functor.map_id, Category.comp_id]
    change _ = _ ≫ (shiftFunctor C b).map (𝟙 ((shiftFunctor C a).obj ((shiftFunctor C n).obj X)))
    calc
      _ = _ ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = _ := congrArg (_ ≫ ·) ((shiftFunctor C b).map_id _).symm

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

instance shiftTwoExact : (shiftFunctor C (2 : ℤ)).IsTriangulated where
  map_distinguished T hT := by
    have h : Int.negOnePow 2 = 1 := Int.negOnePow_even _ ⟨1, by decide⟩
    have eq : (shiftFunctor C (2 : ℤ)).mapTriangle.obj T = (Triangle.shiftFunctor C 2).obj T := by
      cases T
      simp [Functor.mapTriangle, Triangle.shiftFunctor, Functor.commShiftIso, h]
    rw [eq]
    exact Triangle.shift_distinguished T hT 2

end EvenShift

end SplitShift

end

section


open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated


namespace SplitShift


variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive A] [Preadditive C] [Preadditive D]
  [HasZeroObject A] [HasZeroObject C] [HasZeroObject D]
  [HasShift A ℤ] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor A n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated A] [Pretriangulated C] [Pretriangulated D]

private lemma compareCones (T S : Triangle A)
    (h₁ : T.obj₁ = S.obj₁) (h₂ : T.obj₂ = S.obj₂)
    (hm : T.mor₁ ≫ eqToHom h₂ = eqToHom h₁ ≫ S.mor₁)
    (I : A ⥤ C) [I.CommShift ℤ]
    (hT : I.mapTriangle.obj T ∈ distTriang C)
    (hS : I.mapTriangle.obj S ∈ distTriang C) :
    ∃ e : I.obj T.obj₃ ≅ I.obj S.obj₃,
      I.map T.mor₂ ≫ e.hom = I.map (eqToHom h₂) ≫ I.map S.mor₂ ∧
      I.map T.mor₃ ≫ I.map ((shiftFunctor A 1).map (eqToHom h₁)) = e.hom ≫ I.map S.mor₃ := by
  have hm' : (I.mapTriangle.obj T).mor₁ ≫ I.map (eqToHom h₂) =
      I.map (eqToHom h₁) ≫ (I.mapTriangle.obj S).mor₁ := by
    change I.map T.mor₁ ≫ I.map (eqToHom h₂) = I.map (eqToHom h₁) ≫ I.map S.mor₁
    rw [← I.map_comp, ← I.map_comp, hm]
  obtain ⟨a, ha, hb⟩ := complete_distinguished_triangle_morphism _ _ hT hS
    (I.map (eqToHom h₁)) (I.map (eqToHom h₂))
    hm'
  let φ : I.mapTriangle.obj T ⟶ I.mapTriangle.obj S :=
    ⟨I.map (eqToHom h₁), I.map (eqToHom h₂), a,
      hm', ha, hb⟩
  have haIso : IsIso a := isIso₃_of_isIso₁₂ φ hT hS
    (show IsIso (I.map (eqToHom h₁)) from inferInstance)
    (show IsIso (I.map (eqToHom h₂)) from inferInstance)
  let a' : I.obj T.obj₃ ⟶ I.obj S.obj₃ := a
  refine ⟨@asIso C _ _ _ a haIso, ha, ?_⟩
  rw [← cancel_mono ((I.commShiftIso (1 : ℤ)).hom.app S.obj₁)]
  change (I.map T.mor₃ ≫ (I.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
      (shiftFunctor C (1 : ℤ)).map (I.map (eqToHom h₁)) =
      a' ≫ (I.map S.mor₃ ≫ (I.commShiftIso (1 : ℤ)).hom.app S.obj₁) at hb
  change (I.map T.mor₃ ≫ I.map ((shiftFunctor A 1).map (eqToHom h₁))) ≫
      (I.commShiftIso (1 : ℤ)).hom.app S.obj₁ =
      (a' ≫ I.map S.mor₃) ≫ (I.commShiftIso (1 : ℤ)).hom.app S.obj₁
  have hnat := (I.commShiftIso (1 : ℤ)).hom.naturality (eqToHom h₁)
  change I.map ((shiftFunctor A 1).map (eqToHom h₁)) ≫ (I.commShiftIso (1 : ℤ)).hom.app S.obj₁ =
    (I.commShiftIso (1 : ℤ)).hom.app T.obj₁ ≫ (shiftFunctor C 1).map (I.map (eqToHom h₁)) at hnat
  rw [Category.assoc, Category.assoc, hnat, ← Category.assoc, hb]

lemma reflectsDistinguished (I : A ⥤ C) (J : A ⥤ D)
    [I.CommShift ℤ] [J.CommShift ℤ] [I.IsTriangulated] [J.IsTriangulated]
    [(I.prod' J).IsEquivalence]
    (T : Triangle A) (hI : I.mapTriangle.obj T ∈ distTriang C)
    (hJ : J.mapTriangle.obj T ∈ distTriang D) :
    T ∈ distTriang A := by
  obtain ⟨W, g, h, hS⟩ := distinguished_cocone_triangle T.mor₁
  let S := Triangle.mk T.mor₁ g h
  have hmor : T.mor₁ ≫ 𝟙 T.obj₂ = 𝟙 T.obj₁ ≫ T.mor₁ :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have ha := compareCones T S rfl rfl (by change _ = _; exact hmor) I hI (I.map_distinguished _ hS)
  have hb := compareCones T S rfl rfl (by change _ = _; exact hmor) J hJ (J.map_distinguished _ hS)
  obtain ⟨ei, hi₂, hi₃⟩ := ha
  obtain ⟨ej, hj₂, hj₃⟩ := hb
  let E := (I.prod' J).asEquivalence
  let e : T.obj₃ ≅ S.obj₃ := E.fullyFaithfulFunctor.preimageIso (ei.prod ej)
  have he : E.functor.map e.hom = (ei.prod ej).hom := E.fullyFaithfulFunctor.map_preimage _
  apply isomorphic_distinguished _ hS
  refine Triangle.isoMk T S (Iso.refl _) (Iso.refl _) e hmor ?_ ?_
  · apply E.functor.map_injective
    rw [Functor.map_comp, Functor.map_comp, he]
    exact CategoryTheory.Prod.hom_ext hi₂ hj₂
  · apply E.functor.map_injective
    rw [Functor.map_comp, Functor.map_comp, he]
    exact CategoryTheory.Prod.hom_ext hi₃ hj₃

end SplitShift

end

section


open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated


namespace SplitShift


section IsoOperations
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [HasShift A ℤ] [HasShift B ℤ] [HasShift C ℤ]

instance transShift {F G H : A ⥤ B} [F.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ]
    (e : F ≅ G) (f : G ≅ H) [NatTrans.CommShift e.hom ℤ] [NatTrans.CommShift f.hom ℤ] :
    NatTrans.CommShift (e ≪≫ f).hom ℤ := by
  change NatTrans.CommShift (e.hom ≫ f.hom) ℤ
  infer_instance

instance whiskerLeftShift (F : A ⥤ B) {G H : B ⥤ C}
    [F.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ]
    (e : G ≅ H) [NatTrans.CommShift e.hom ℤ] :
    NatTrans.CommShift (Functor.isoWhiskerLeft F e).hom ℤ := by
  change NatTrans.CommShift (Functor.whiskerLeft F e.hom) ℤ
  infer_instance

instance whiskerRightShift {F G : A ⥤ B} (H : B ⥤ C)
    [F.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ]
    (e : F ≅ G) [NatTrans.CommShift e.hom ℤ] :
    NatTrans.CommShift (Functor.isoWhiskerRight e H).hom ℤ := by
  change NatTrans.CommShift (Functor.whiskerRight e.hom H) ℤ
  infer_instance

end IsoOperations

section Conjugation
variable {A B : Type*} [Category* A] [Category* B]

def conjugated (R : A ≌ B) (S : B ≌ B) : A ≌ A :=
  (R.trans S).trans R.symm

def conjugatedFactors (R : A ≌ B) (S : B ≌ B) :
    (conjugated R S).functor ⋙ R.functor ≅ R.functor ⋙ S.functor :=
  let H := R.functor ⋙ S.functor
  Functor.associator H R.inverse R.functor ≪≫
    Functor.isoWhiskerLeft H R.counitIso ≪≫ Functor.rightUnitor H

def inverseConjugated (R : A ≌ B) (S : B ≌ B) :
    (conjugated R S).inverse ≅ (conjugated R S.symm).functor :=
  (Functor.associator _ _ _).symm

variable [HasShift A ℤ] [HasShift B ℤ] (R : A ≌ B) (S : B ≌ B)
    [R.functor.CommShift ℤ] [R.inverse.CommShift ℤ] [R.CommShift ℤ] [S.functor.CommShift ℤ]

instance conjugatedShift : (conjugated R S).functor.CommShift ℤ := by
  change (((R.functor ⋙ S.functor) ⋙ R.inverse)).CommShift ℤ
  infer_instance

instance conjugatedFactorsShift : NatTrans.CommShift (conjugatedFactors R S).hom ℤ := by
  dsimp only [conjugatedFactors, Iso.trans, Functor.isoWhiskerLeft]
  repeat' first | infer_instance | apply +allowSynthFailures NatTrans.CommShift.comp |
    apply +allowSynthFailures NatTrans.CommShift.associator
  haveI : NatTrans.CommShift R.counitIso.hom ℤ := inferInstance
  exact whiskerLeftShift (R.functor ⋙ S.functor) R.counitIso


end Conjugation

section ProductProjections
variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
    [HasShift A ℤ] [HasShift C ℤ] [HasShift D ℤ]
    (I : A ⥤ C) (J : A ⥤ D) [I.CommShift ℤ] [J.CommShift ℤ]

abbrev PF := CategoryTheory.Prod.fst C D
abbrev PS := CategoryTheory.Prod.snd C D

instance pairFstShift : NatTrans.CommShift (Functor.prod'CompFst I J).hom ℤ := by
  constructor
  intro n
  ext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.commShiftIso_comp_hom_app]
  change ((I.commShiftIso n).hom.app X ≫ 𝟙 _) ≫ (shiftFunctor C n).map (𝟙 (I.obj X)) =
    𝟙 _ ≫ (I.commShiftIso n).hom.app X
  simp only [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id] <;> exact Category.comp_id _

instance pairSndShift : NatTrans.CommShift (Functor.prod'CompSnd I J).hom ℤ := by
  constructor
  intro n
  ext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.commShiftIso_comp_hom_app]
  change ((J.commShiftIso n).hom.app X ≫ 𝟙 _) ≫ (shiftFunctor D n).map (𝟙 (J.obj X)) =
    𝟙 _ ≫ (J.commShiftIso n).hom.app X
  simp only [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id] <;> exact Category.comp_id _

abbrev firstModification (n : ℤ) : C × D ≌ C × D :=
  (shiftEquiv C n).prod (CategoryTheory.Equivalence.refl (C := D))

instance firstModificationShift (n : ℤ) : (firstModification (C := C) (D := D) n).functor.CommShift ℤ := by
  change ((shiftFunctor C n).prod (𝟭 D)).CommShift ℤ
  infer_instance

def firstModificationFst (n : ℤ) :
    (firstModification (C := C) (D := D) n).functor ⋙ PF ≅ PF ⋙ shiftFunctor C n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    change (shiftFunctor C n).map f.1 ≫ 𝟙 _ = 𝟙 _ ≫ (shiftFunctor C n).map f.1
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

def firstModificationSnd (n : ℤ) :
    (firstModification (C := C) (D := D) n).functor ⋙ PS ≅ PS :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    change f.2 ≫ 𝟙 _ = 𝟙 _ ≫ f.2
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

instance firstModificationFstShift (n : ℤ) :
    NatTrans.CommShift (firstModificationFst (C := C) (D := D) n).hom ℤ := by
  constructor
  intro a
  ext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.commShiftIso_comp_hom_app]
  change ((shiftFunctorComm C a n).hom.app X.1 ≫ 𝟙 _) ≫ (shiftFunctor C a).map (𝟙 _) =
    𝟙 _ ≫ (shiftFunctor C n).map (𝟙 _) ≫ (shiftFunctorComm C a n).hom.app X.1
  simp only [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id] <;> exact Category.comp_id _

instance firstModificationSndShift (n : ℤ) :
    NatTrans.CommShift (firstModificationSnd (C := C) (D := D) n).hom ℤ := by
  constructor
  intro a
  ext X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.commShiftIso_comp_hom_app]
  change ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ (shiftFunctor D a).map (𝟙 X.2) =
    𝟙 ((shiftFunctor D a).obj X.2) ≫ 𝟙 _
  simp only [Category.comp_id, CategoryTheory.Functor.map_id]

variable [(I.prod' J).IsEquivalence]

def modification (n : ℤ) : A ≌ A :=
  conjugated (I.prod' J).asEquivalence (firstModification n)

def modificationFst (n : ℤ) : (modification I J n).functor ⋙ I ≅ I ⋙ shiftFunctor C n := by
  let R := (I.prod' J).asEquivalence
  let S := firstModification (C := C) (D := D) n
  let G := (conjugated R S).functor
  exact Functor.isoWhiskerLeft G (Functor.prod'CompFst I J).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (conjugatedFactors R S) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft R.functor (firstModificationFst n) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Functor.prod'CompFst I J) _

def modificationSnd (n : ℤ) : (modification I J n).functor ⋙ J ≅ J := by
  let R := (I.prod' J).asEquivalence
  let S := firstModification (C := C) (D := D) n
  let G := (conjugated R S).functor
  exact Functor.isoWhiskerLeft G (Functor.prod'CompSnd I J).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (conjugatedFactors R S) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft R.functor (firstModificationSnd n) ≪≫
    Functor.prod'CompSnd I J

instance pairEquivFunctorShift : (I.prod' J).asEquivalence.functor.CommShift ℤ :=
  prodPairShift C D I J

noncomputable instance pairInverseShift : (I.prod' J).asEquivalence.inverse.CommShift ℤ :=
  (I.prod' J).asEquivalence.commShiftInverse ℤ

instance pairEquivShift : (I.prod' J).asEquivalence.CommShift ℤ :=
  (I.prod' J).asEquivalence.commShift_of_functor ℤ

instance modificationShift (n : ℤ) : (modification I J n).functor.CommShift ℤ := by
  unfold modification
  infer_instance

instance modificationFstShift (n : ℤ) : NatTrans.CommShift (modificationFst I J n).hom ℤ := by
  dsimp only [modificationFst, Iso.trans, Functor.isoWhiskerLeft, Functor.isoWhiskerRight]
  repeat' first | infer_instance | apply +allowSynthFailures NatTrans.CommShift.comp |
    apply +allowSynthFailures whiskerLeftShift | apply +allowSynthFailures whiskerRightShift |
    apply +allowSynthFailures NatTrans.CommShift.of_iso_symm |
    apply +allowSynthFailures NatTrans.CommShift.associator
  exact pairFstShift I J


instance modificationSndShift (n : ℤ) : NatTrans.CommShift (modificationSnd I J n).hom ℤ := by
  dsimp only [modificationSnd, Iso.trans, Functor.isoWhiskerLeft, Functor.isoWhiskerRight]
  repeat' first | infer_instance | apply +allowSynthFailures NatTrans.CommShift.comp |
    apply +allowSynthFailures whiskerLeftShift | apply +allowSynthFailures whiskerRightShift |
    apply +allowSynthFailures NatTrans.CommShift.of_iso_symm |
    apply +allowSynthFailures NatTrans.CommShift.associator
  exact pairSndShift I J


def inverseModification (n : ℤ) : (modification I J n).inverse ≅
    (modification I J (-n)).functor :=
  inverseConjugated (I.prod' J).asEquivalence (firstModification n)

variable [Preadditive A] [Preadditive C] [Preadditive D]
    [HasZeroObject A] [HasZeroObject C] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor A n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated A] [Pretriangulated C] [Pretriangulated D]
    [I.IsTriangulated] [J.IsTriangulated]

instance modificationExact : (modification I J 2).functor.IsTriangulated where
  map_distinguished T hT := by
    let F := (modification I J 2).functor
    haveI : (F ⋙ I).IsTriangulated := Functor.isTriangulated_of_iso (modificationFst I J 2).symm
    haveI : (F ⋙ J).IsTriangulated := Functor.isTriangulated_of_iso (modificationSnd I J 2).symm
    apply reflectsDistinguished I J
    · exact isomorphic_distinguished _ ((F ⋙ I).map_distinguished T hT) _
        ((Functor.mapTriangleCompIso F I).symm.app T)
    · exact isomorphic_distinguished _ ((F ⋙ J).map_distinguished T hT) _
        ((Functor.mapTriangleCompIso F J).symm.app T)

end ProductProjections

end SplitShift

end

section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules OMA.S_mo_152049


universe u

namespace SplitCoherent


instance boundedCoherentIso (X : Scheme.{u}) :
    (BoundedCoherentObjects X).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨K, hK, ⟨e'⟩⟩
    exact ⟨K, hK, ⟨e' ≪≫ e⟩⟩

variable {X Y Z : Scheme.{u}} (i : X ⟶ Z) (j : Y ⟶ Z)
    [IsOpenImmersion i] [IsOpenImmersion j]

private abbrev shp := ComplexShape.up ℤ
private abbrev I := restrictFunctor i
private abbrev J := restrictFunctor j

lemma boundedRestriction (K : CochainComplex Z.Modules ℤ) (hK : BoundedCoherent K) :
    BoundedCoherent (((I i).mapHomologicalComplex shp).obj K) := by
  obtain ⟨hc, lo, hi, hb⟩ := hK
  refine ⟨fun n => ?_, lo, hi, fun n hn => (I i).map_isZero (hb n hn)⟩
  letI := hc n
  exact FiniteSchemeModules.fpRestrict i (K.X n)

lemma coherentRestriction (T : DerivedCategory Z.Modules) (hT : BoundedCoherentObjects Z T) :
    BoundedCoherentObjects X ((I i).mapDerivedCategory.obj T) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hT
  exact ⟨_, boundedRestriction i K hK,
    ⟨((I i).mapDerivedCategoryFactors.app K).symm ≪≫ (I i).mapDerivedCategory.mapIso e⟩⟩

lemma reflectsCoherent (hc : IsCompl i.opensRange j.opensRange)
    (T : DerivedCategory Z.Modules)
    (hI : BoundedCoherentObjects X ((I i).mapDerivedCategory.obj T))
    (hJ : BoundedCoherentObjects Y ((J j).mapDerivedCategory.obj T)) :
    BoundedCoherentObjects Z T := by
  haveI : ((I i).prod' (J j)).IsEquivalence := (SplitModules.equiv i j hc).isEquivalence_functor
  haveI : ((I i).mapDerivedCategory.prod' (J j).mapDerivedCategory).IsEquivalence :=
    DerivedPair.mapDerivedPairIsEquivalence (I i) (J j)
  let L := DerivedPair.sectionsEquiv (I i) (J j)
  obtain ⟨U, ⟨hU, loU, hiU, hbU⟩, ⟨eU⟩⟩ := hI
  obtain ⟨V, ⟨hV, loV, hiV, hbV⟩, ⟨eV⟩⟩ := hJ
  let K := L.inverse.obj (U, V)
  let s := L.counitIso.app (U, V)
  let sX : ((I i).mapHomologicalComplex shp).obj K ≅ U :=
    (CategoryTheory.Prod.fst _ _).mapIso s
  let sY : ((J j).mapHomologicalComplex shp).obj K ≅ V :=
    (CategoryTheory.Prod.snd _ _).mapIso s
  refine ⟨K, ⟨fun n => ?_, min loU loV, max hiU hiV, ?_⟩, ⟨?_⟩⟩
  · haveI : ((I i).obj (K.X n)).IsFinitePresentation :=
      (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
        (((HomologicalComplex.eval _ shp n).mapIso sX).symm) (hU n)
    haveI : ((J j).obj (K.X n)).IsFinitePresentation :=
      (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso
        (((HomologicalComplex.eval _ shp n).mapIso sY).symm) (hV n)
    exact FiniteSchemeModules.fpOfComplementaryRestrictions i j hc (K.X n)
  · intro n hn
    have h₁ := (hbU n (by omega)).of_iso ((HomologicalComplex.eval _ shp n).mapIso sX)
    have h₂ := (hbV n (by omega)).of_iso ((HomologicalComplex.eval _ shp n).mapIso sY)
    rw [IsZero.iff_id_eq_zero]
    apply ((I i).prod' (J j)).map_injective
    apply CategoryTheory.Prod.hom_ext
    · change (I i).map (𝟙 _) = (I i).map 0
      rw [(I i).map_id, (I i).map_zero]
      exact h₁.eq_of_src _ _
    · change (J j).map (𝟙 _) = (J j).map 0
      rw [(J j).map_id, (J j).map_zero]
      exact h₂.eq_of_src _ _
  · let R := ((I i).mapDerivedCategory.prod' (J j).mapDerivedCategory).asEquivalence
    apply R.fullyFaithfulFunctor.preimageIso
    exact (((I i).mapDerivedCategoryFactors.app K) ≪≫ DerivedCategory.Q.mapIso sX ≪≫ eU).prod
      (((J j).mapDerivedCategoryFactors.app K) ≪≫ DerivedCategory.Q.mapIso sY ≪≫ eV)

abbrev coherentLift (F : DerivedCategory Z.Modules ⥤ DerivedCategory Z.Modules)
    (hF : ∀ T, BoundedCoherentObjects Z T → BoundedCoherentObjects Z (F.obj T)) :
    CoherentDerived Z ⥤ CoherentDerived Z :=
  (BoundedCoherentObjects Z).lift ((BoundedCoherentObjects Z).ι ⋙ F)
    (fun T => hF T.obj T.property)

def liftEquivalence (G : DerivedCategory Z.Modules ≌ DerivedCategory Z.Modules)
    (hG : ∀ T, BoundedCoherentObjects Z T →
      BoundedCoherentObjects Z (G.functor.obj T))
    (hG' : ∀ T, BoundedCoherentObjects Z T →
      BoundedCoherentObjects Z (G.inverse.obj T)) :
    CoherentDerived Z ≌ CoherentDerived Z :=
  let P := BoundedCoherentObjects Z
  CategoryTheory.Equivalence.mk
    (coherentLift G.functor hG)
    (coherentLift G.inverse hG')
    (NatIso.ofComponents (fun T => P.fullyFaithfulι.preimageIso (G.unitIso.app T.obj))
      (fun f => P.ι.map_injective (G.unit.naturality f.hom)))
    (NatIso.ofComponents (fun T => P.fullyFaithfulι.preimageIso (G.counitIso.app T.obj))
      (fun f => P.ι.map_injective (G.counit.naturality f.hom)))

instance liftEquivalenceCommShift (G : DerivedCategory Z.Modules ≌ DerivedCategory Z.Modules)
    [G.functor.CommShift ℤ] (hG hG') : (liftEquivalence G hG hG').functor.CommShift ℤ := by
  change (coherentLift G.functor hG).CommShift ℤ
  infer_instance

lemma liftEquivalenceExact (G : DerivedCategory Z.Modules ≌ DerivedCategory Z.Modules)
    [G.functor.CommShift ℤ] [G.functor.IsTriangulated] (hG hG') :
    PreservesDistinguishedTriangles (liftEquivalence G hG hG').functor := by
  intro T hT
  let e := (BoundedCoherentObjects Z).liftCompιIso
    ((BoundedCoherentObjects Z).ι ⋙ G.functor) (fun T => hG T.obj T.property)
  letI : NatTrans.CommShift e.hom ℤ :=
    inferInstanceAs (NatTrans.CommShift ((BoundedCoherentObjects Z).liftCompιIso
      ((BoundedCoherentObjects Z).ι ⋙ G.functor) (fun T => hG T.obj T.property)).hom ℤ)
  let e' := (Functor.mapTriangleCompIso (coherentLift G.functor hG)
    (BoundedCoherentObjects Z).ι).symm.app T ≪≫
    (Functor.mapTriangleIso e).app T ≪≫
    (Functor.mapTriangleCompIso (BoundedCoherentObjects Z).ι G.functor).app T
  exact Pretriangulated.isomorphic_distinguished _ (G.functor.map_distinguished _ hT) _ e'

lemma shiftedSplitEquivalence (hc : IsCompl i.opensRange j.opensRange) :
    ∃ (F : CoherentDerived Z ≌ CoherentDerived Z) (_ : F.functor.CommShift ℤ),
      PreservesDistinguishedTriangles F.functor ∧
      ∀ T : CoherentDerived Z,
        Nonempty ((I i).mapDerivedCategory.obj (F.functor.obj T).obj ≅
          (shiftFunctor (DerivedCategory X.Modules) (2 : ℤ)).obj ((I i).mapDerivedCategory.obj T.obj)) ∧
        Nonempty ((J j).mapDerivedCategory.obj (F.functor.obj T).obj ≅
          (J j).mapDerivedCategory.obj T.obj) := by
  haveI : ((I i).prod' (J j)).IsEquivalence := (SplitModules.equiv i j hc).isEquivalence_functor
  let I' := (I i).mapDerivedCategory
  let J' := (J j).mapDerivedCategory
  haveI : (I'.prod' J').IsEquivalence := DerivedPair.mapDerivedPairIsEquivalence (I i) (J j)
  let G := SplitShift.modification I' J' 2
  have h (n : ℤ) (T : DerivedCategory Z.Modules) (hT : BoundedCoherentObjects Z T) :
      BoundedCoherentObjects Z ((SplitShift.modification I' J' n).functor.obj T) := by
    apply reflectsCoherent i j hc
    · exact (BoundedCoherentObjects X).prop_of_iso
        ((SplitShift.modificationFst I' J' n).app T).symm
        ((BoundedCoherentObjects X).le_shift n _ (coherentRestriction i T hT))
    · exact (BoundedCoherentObjects Y).prop_of_iso
        ((SplitShift.modificationSnd I' J' n).app T).symm (coherentRestriction j T hT)
  have h' (T : DerivedCategory Z.Modules) (hT : BoundedCoherentObjects Z T) :
      BoundedCoherentObjects Z (G.inverse.obj T) :=
    (BoundedCoherentObjects Z).prop_of_iso ((SplitShift.inverseModification I' J' 2).app T).symm
      (h (-2) T hT)
  refine ⟨liftEquivalence G (h 2) h', inferInstance, liftEquivalenceExact G (h 2) h', ?_⟩
  intro T
  exact ⟨⟨(SplitShift.modificationFst I' J' 2).app T.obj⟩,
    ⟨(SplitShift.modificationSnd I' J' 2).app T.obj⟩⟩

end SplitCoherent

end

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_152049
open scoped TensorProduct
open HomogeneousLocalization


universe u

private abbrev KReal := ULift.{u} ℝ
private abbrev LComplex := ULift.{u} ℂ

local instance : Algebra KReal.{u} LComplex.{u} := ULift.algebra' ℝ (ULift.{u} ℂ)

local instance : CharZero KReal.{u} :=
  ⟨fun _ _ h => Nat.cast_injective (R := ℝ) (congrArg ULift.down h)⟩

local instance : CharZero LComplex.{u} :=
  ⟨fun _ _ h => Nat.cast_injective (R := ℂ) (congrArg ULift.down h)⟩

private lemma finrankRC : Module.finrank KReal.{u} LComplex.{u} = 2 :=
  (Algebra.finrank_eq_of_equiv_equiv ULift.ringEquiv ULift.ringEquiv rfl).trans
    Complex.finrank_real_complex

local instance : FiniteDimensional KReal.{u} LComplex.{u} :=
  FiniteDimensional.of_finrank_pos (by rw [finrankRC.{u}]; decide)

private abbrev complexI : LComplex.{u} := ULift.up Complex.I

private def conjugation : LComplex.{u} →ₐ[KReal.{u}] LComplex.{u} where
  __ := (ULift.ringEquiv : LComplex.{u} ≃+* ℂ).symm.toRingHom.comp
    (Complex.conjAe.toRingHom.comp (ULift.ringEquiv : LComplex.{u} ≃+* ℂ).toRingHom)
  commutes' r := by
    apply ULift.down_injective
    exact Complex.conjAe.commutes r.down

private lemma conjugation_I : conjugation.{u} complexI.{u} = -complexI.{u} :=
  ULift.down_injective Complex.conj_I

private lemma complexI_ne_zero : complexI.{u} ≠ 0 :=
  fun h => Complex.I_ne_zero (congrArg ULift.down h)

private abbrev XC := fieldSpectrum LComplex.{u}
private abbrev pC := fieldProjection KReal.{u} LComplex.{u}
private abbrev ZC := pullback pC.{u} pC.{u}

set_option synthInstance.maxHeartbeats 200000 in
private lemma galoisRC : IsGalois KReal.{u} LComplex.{u} := by
  letI : Module.Free KReal.{u} LComplex.{u} := Module.Free.of_divisionRing _ _
  letI : Algebra.IsQuadraticExtension KReal.{u} LComplex.{u} := ⟨finrankRC.{u}⟩
  exact Algebra.IsQuadraticExtension.isGalois KReal.{u} LComplex.{u}

private lemma finitePC : IsFinite pC.{u} := by
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

private lemma smoothPC : Smooth pC.{u} := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  change (algebraMap KReal.{u} LComplex.{u}).Smooth
  rw [RingHom.smooth_algebraMap]
  letI : IsGalois KReal.{u} LComplex.{u} := galoisRC
  letI : Algebra.FormallyEtale KReal.{u} LComplex.{u} := Algebra.FormallyEtale.of_isSeparable KReal.{u} LComplex.{u}
  exact ⟨inferInstance, (Algebra.FinitePresentation.of_finiteType).mp inferInstance⟩

private abbrev complexPointGrading := MvPolynomial.homogeneousSubmodule (Fin 2) KReal.{u}
local instance : GradedAlgebra complexPointGrading.{u} := MvPolynomial.gradedAlgebra

private abbrev x0 : MvPolynomial (Fin 2) KReal.{u} := MvPolynomial.X 0
private abbrev x1 : MvPolynomial (Fin 2) KReal.{u} := MvPolynomial.X 1
private abbrev hx0 : x0.{u} ∈ complexPointGrading.{u} 1 := MvPolynomial.isHomogeneous_X _ _
private abbrev ev : MvPolynomial (Fin 2) KReal.{u} →+* LComplex.{u} :=
  MvPolynomial.eval₂Hom (algebraMap KReal.{u} LComplex.{u}) (fun j => if j = 0 then 1 else complexI.{u})

private lemma ev_x0 : ev.{u} x0.{u} = 1 := by simp [ev, x0]
private lemma ev_x1 : ev.{u} x1.{u} = complexI.{u} := by simp [ev, x1]

private def evAway : Localization.Away x0.{u} →+* LComplex.{u} :=
  IsLocalization.Away.lift x0.{u} (g := ev.{u}) (by rw [ev_x0]; exact isUnit_one)

private def evGrade : Away complexPointGrading.{u} x0.{u} →+* LComplex.{u} :=
  evAway.{u}.comp (algebraMap _ _)

private lemma evAway_frac (r : MvPolynomial (Fin 2) KReal.{u})
    (s : Submonoid.powers x0.{u}) (hs : ev.{u} s = 1) :
    evAway.{u} (Localization.mk r s) = ev.{u} r := by
  rw [Localization.mk_eq_mk']
  have h := IsLocalization.mk'_spec (S := Localization.Away x0.{u}) r s
  have h' := congrArg evAway.{u} h
  simpa only [map_mul, evAway, IsLocalization.Away.lift_eq, hs, mul_one] using h'

private def constants : KReal.{u} →+* complexPointGrading.{u} 0 :=
  (GradedRing.projZeroRingHom' complexPointGrading.{u}).comp MvPolynomial.C

private lemma evGrade_const (r : KReal.{u}) :
    evGrade.{u} (fromZeroRingHom complexPointGrading.{u} _ (constants.{u} r)) = algebraMap KReal.{u} LComplex.{u} r := by
  change evAway.{u} (Localization.mk (constants.{u} r).val ⟨1, one_mem _⟩) = _
  rw [evAway_frac]
  · have hc : (constants.{u} r).val = MvPolynomial.C r := by
      change ((GradedRing.projZeroRingHom' complexPointGrading.{u}) (MvPolynomial.C r)).val = _
      exact congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe complexPointGrading.{u}
        ⟨_, MvPolynomial.isHomogeneous_C _ _⟩)
    simp [hc, ev]
  · exact map_one ev.{u}

private def coord : Away complexPointGrading.{u} x0.{u} :=
  Away.mk complexPointGrading.{u} hx0.{u} 1 x1.{u} (by simpa using (MvPolynomial.isHomogeneous_X KReal.{u} (1 : Fin 2)))

private lemma evGrade_coord : evGrade.{u} coord.{u} = complexI.{u} := by
  change evAway.{u} (Localization.mk x1.{u} ⟨x0.{u} ^ 1, ⟨1, rfl⟩⟩) = _
  rw [evAway_frac, ev_x1]
  simpa using ev_x0

private lemma evGrade_surj : Function.Surjective evGrade.{u} := by
  intro z
  refine ⟨fromZeroRingHom complexPointGrading.{u} _ (constants.{u} (ULift.up z.down.re)) +
    fromZeroRingHom complexPointGrading.{u} _ (constants.{u} (ULift.up z.down.im)) * coord.{u}, ?_⟩
  rw [map_add, map_mul, evGrade_const, evGrade_const, evGrade_coord]
  exact ULift.down_injective (Complex.re_add_im z.down)

private lemma projectivePC : ProjectiveOver pC.{u} := by
  let j₁ := Spec.map (CommRingCat.ofHom evGrade.{u})
  let j₂ := Proj.awayι complexPointGrading.{u} x0.{u} hx0.{u} (by decide)
  let g := Proj.toSpecZero complexPointGrading.{u} ≫ Spec.map (CommRingCat.ofHom constants.{u})
  have hj : (j₁ ≫ j₂) ≫ g = pC.{u} := by
    dsimp only [g]
    rw [Category.assoc, ← Category.assoc j₂, Proj.awayι_toSpecZero]
    dsimp only [j₁]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : KReal.{u} →+* LComplex.{u} => Spec.map (CommRingCat.ofHom f)) (RingHom.ext evGrade_const)
  letI : IsClosedImmersion j₁ := IsClosedImmersion.spec_of_surjective _ evGrade_surj
  letI : IsPreimmersion (j₁ ≫ j₂) := by infer_instance
  letI : IsSeparated g := by dsimp [g]; infer_instance
  letI : IsProper ((j₁ ≫ j₂) ≫ g) := by
    rw [hj]
    letI := finitePC
    infer_instance
  letI : IsProper (j₁ ≫ j₂) := IsProper.of_comp _ g
  refine ⟨1, j₁ ≫ j₂, IsClosedImmersion.of_isPreimmersion _ ?_, hj⟩
  rw [← Set.image_univ]
  exact (j₁ ≫ j₂).isClosedMap _ isClosed_univ

private def splitAlg : (LComplex.{u} ⊗[KReal.{u}] LComplex.{u}) →ₐ[KReal.{u}] LComplex.{u} × LComplex.{u} :=
  Algebra.TensorProduct.lift ((AlgHom.id KReal.{u} LComplex.{u}).prod (AlgHom.id KReal.{u} LComplex.{u}))
    ((AlgHom.id KReal.{u} LComplex.{u}).prod conjugation.{u}) (fun _ _ => Commute.all _ _)

private lemma splitAlg_tmul (a b : LComplex.{u}) :
    splitAlg.{u} (a ⊗ₜ[KReal.{u}] b) = (a * b, a * (conjugation.{u} b)) := by
  simp [splitAlg, Algebra.TensorProduct.lift_tmul]

private lemma splitAlg_surj : Function.Surjective splitAlg.{u} := by
  rintro ⟨x,y⟩
  let a := (x + y) / 2
  let b := (x - y) / (2 * complexI.{u})
  refine ⟨a ⊗ₜ[KReal.{u}] (1 : LComplex.{u}) + b ⊗ₜ[KReal.{u}] complexI.{u}, ?_⟩
  have hI : conjugation.{u} complexI.{u} = -complexI.{u} := conjugation_I.{u}
  rw [map_add, splitAlg_tmul, splitAlg_tmul, map_one, hI]
  have h₂ : (2 : LComplex.{u}) ≠ 0 := two_ne_zero
  apply Prod.ext <;> simp [a, b] <;> field_simp [h₂, complexI_ne_zero.{u}] <;> ring

private def splitRing : (LComplex.{u} ⊗[KReal.{u}] LComplex.{u}) ≃+* LComplex.{u} × LComplex.{u} :=
  RingEquiv.ofBijective splitAlg.{u}.toRingHom ⟨
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := splitAlg.{u}.toLinearMap)
      (by rw [Module.finrank_tensorProduct, Module.finrank_prod, finrankRC])).mpr
      splitAlg_surj, splitAlg_surj⟩

private def splitScheme : XC.{u} ⨿ XC.{u} ≅ ZC.{u} :=
  asIso (coprodSpec LComplex.{u} LComplex.{u}) ≪≫
    Scheme.Spec.mapIso (splitRing.{u}.toCommRingCatIso.op) ≪≫
    (pullbackSpecIso KReal.{u} LComplex.{u} LComplex.{u}).symm

private lemma splitScheme_inl :
    coprod.inl ≫ splitScheme.{u}.hom ≫ pullback.fst pC.{u} pC.{u} = 𝟙 XC.{u} := by
  simp only [splitScheme, Iso.trans_hom, Category.assoc, asIso_hom, Iso.symm_hom,
    pullbackSpecIso_inv_fst]
  rw [← Category.assoc, coprodSpec_inl]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom splitRing.{u}.toRingHom) ≫ Spec.map _ = _
  rw [← Category.assoc]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext r
  change (splitAlg.{u} (r ⊗ₜ[KReal.{u}] 1)).1.down = r.down
  simp [splitAlg_tmul]

private lemma splitScheme_inr :
    coprod.inr ≫ splitScheme.{u}.hom ≫ pullback.fst pC.{u} pC.{u} = 𝟙 XC.{u} := by
  simp only [splitScheme, Iso.trans_hom, Category.assoc, asIso_hom, Iso.symm_hom,
    pullbackSpecIso_inv_fst]
  rw [← Category.assoc, coprodSpec_inr]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom splitRing.{u}.toRingHom) ≫ Spec.map _ = _
  rw [← Category.assoc]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext r
  change (splitAlg.{u} (r ⊗ₜ[KReal.{u}] 1)).2.down = r.down
  simp [splitAlg_tmul]

private abbrev iC : XC.{u} ⟶ ZC.{u} := coprod.inl ≫ splitScheme.{u}.hom
private abbrev jC : XC.{u} ⟶ ZC.{u} := coprod.inr ≫ splitScheme.{u}.hom

private lemma complC : IsCompl iC.{u}.opensRange jC.{u}.opensRange := by
  have h := isCompl_opensRange_inl_inr XC.{u} XC.{u}
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · apply bot_unique
    rintro z ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hxy : (coprod.inl : XC.{u} ⟶ XC.{u} ⨿ XC.{u}) x = (coprod.inr : XC.{u} ⟶ XC.{u} ⨿ XC.{u}) y :=
      splitScheme.{u}.hom.isOpenEmbedding.injective (hx.trans hy.symm)
    exact h.disjoint.le_bot (show (coprod.inl : XC.{u} ⟶ XC.{u} ⨿ XC.{u}) x ∈
        (coprod.inl : XC.{u} ⟶ XC.{u} ⨿ XC.{u}).opensRange ⊓ (coprod.inr : XC.{u} ⟶ XC.{u} ⨿ XC.{u}).opensRange from
      ⟨⟨x, rfl⟩, ⟨y, hxy.symm⟩⟩)
  · apply top_unique
    intro z _
    let w := splitScheme.{u}.inv z
    have hw : splitScheme.{u}.hom w = z := by
      change (splitScheme.{u}.inv ≫ splitScheme.{u}.hom) z = z
      simp
    have hmem : w ∈ (coprod.inl : XC.{u} ⟶ XC.{u} ⨿ XC.{u}).opensRange ⊔
        (coprod.inr : XC.{u} ⟶ XC.{u} ⨿ XC.{u}).opensRange := by
      rw [h.sup_eq_top]
      trivial
    rcases hmem with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact Or.inl ⟨x, (congrArg splitScheme.{u}.hom hx).trans hw⟩
    · exact Or.inr ⟨y, (congrArg splitScheme.{u}.hom hy).trans hw⟩

private lemma shiftedSplitCounterexample
    (hi : iC.{u} ≫ pullback.fst pC.{u} pC.{u} = 𝟙 XC.{u})
    (hj : jC.{u} ≫ pullback.fst pC.{u} pC.{u} = 𝟙 XC.{u}) :
    ∃ (F : CoherentDerived ZC.{u} ≌ CoherentDerived ZC.{u})
      (hF : F.functor.CommShift ℤ) (T : CoherentDerived ZC.{u}),
      PreservesDistinguishedTriangles F.functor ∧
      Descends (pullback.fst pC.{u} pC.{u}) T ∧
      ¬ Descends (pullback.fst pC.{u} pC.{u}) (F.functor.obj T) := by
  let π : ZC.{u} ⟶ XC.{u} := pullback.fst pC.{u} pC.{u}
  have hx := SplitDescent.unitComplexBounded XC.{u}
    (FiniteSchemeModules.fpUnit XC.{u}) (fun _ => FiniteSchemeModules.fpZero XC.{u})
  have hz := SplitDescent.unitComplexBounded ZC.{u}
    (FiniteSchemeModules.fpUnit ZC.{u}) (fun _ => FiniteSchemeModules.fpZero ZC.{u})
  let T := SplitDescent.unitObject ZC.{u} hz
  obtain ⟨F, hF, hExact, hShift⟩ :=
    SplitCoherent.shiftedSplitEquivalence iC.{u} jC.{u} complC.{u}
  letI : F.functor.CommShift ℤ := hF
  refine ⟨F, hF, T, hExact, SplitDescent.unitDescends π hx hz, ?_⟩
  intro h
  obtain ⟨e⟩ := SplitDescent.descendsIsomorphic π iC.{u} jC.{u} hi hj h
  obtain ⟨⟨ei⟩, ⟨ej⟩⟩ := hShift T
  let c := SplitDescent.unitRestrict iC.{u} hz
  let d := SplitDescent.unitRestrict jC.{u} hz
  exact SplitDescent.singleTwoShiftNotIso (C := XC.{u}.Modules)
    (SheafOfModules.unit XC.{u}.ringCatSheaf) (SplitDescent.unitNotZero LComplex.{u})
    ⟨(shiftFunctor _ (2 : ℤ)).mapIso c.symm ≪≫ ei.symm ≪≫ e ≪≫ ej ≪≫ d⟩

set_option maxHeartbeats 1600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152049.main) := by
  intro h
  letI := galoisRC
  letI := smoothPC
  obtain ⟨F, hF, T, hExact, hDesc, hObstruction⟩ :=
    shiftedSplitCounterexample splitScheme_inl splitScheme_inr
  letI : F.functor.CommShift ℤ := hF
  exact hObstruction (h KReal LComplex XC XC pC pC projectivePC projectivePC F T hExact hDesc)
