import OMAStatements.S_mo_15277

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace OMA.S_mo_15277

noncomputable section

private theorem limitFormallyUnramified {I : Type u} [Category.{u} I] {S : Scheme.{u}}
    {D : I ⥤ Scheme.{u}} (t : D ⟶ (Functor.const I).obj S) (c : Cone D)
    (hc : IsLimit c) (f : c.pt ⟶ S) (hf : ∀ i, c.π.app i ≫ t.app i = f)
    (ht : ∀ i, FormallyUnramified (t.app i)) : FormallyUnramified f := by
  apply FormallyUnramified.of_hom_ext
  intro R T φ hφ hsq g₁ g₂ hg hf'
  let ι := Spec.map φ
  have : IsClosedImmersion ι := IsClosedImmersion.spec_of_surjective φ hφ
  have hnil : IsNilpotent ι.ker := by
    refine ⟨2, Scheme.IdealSheafData.ext_of_isAffine ?_⟩
    have hzero : (ι.ker ^ (2 : ℕ)).ideal ⟨⊤, isAffineOpen_top _⟩ =
        RingHom.ker ι.appTop.hom ^ 2 := by
      rw [Scheme.IdealSheafData.ideal_pow, Scheme.ker_of_isAffine]
      simp
    change (ι.ker ^ (2 : ℕ)).ideal ⟨⊤, isAffineOpen_top _⟩ = ⊥
    rw [hzero]
    let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
    have hker : RingHom.ker ι.appTop.hom = (RingHom.ker φ.hom).map e.symm := by
      rw [Ideal.map_symm]
      change RingHom.ker ι.appTop.hom = (RingHom.ker φ.hom).comap e.toRingHom
      rw [RingHom.comap_ker]
      have hcomp : ((Scheme.ΓSpecIso T).hom.hom).comp ι.appTop.hom =
          φ.hom.comp e.toRingHom := congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality φ)
      rw [← hcomp]
      exact (RingHom.ker_equiv_comp ι.appTop.hom
        (Scheme.ΓSpecIso T).commRingCatIsoToRingEquiv).symm
    rw [hker, ← Ideal.map_pow, hsq, Ideal.map_bot]
  apply hc.hom_ext
  intro i
  have := ht i
  exact FormallyUnramified.hom_ext ι hnil (t.app i)
    (by simpa only [Category.assoc] using congrArg (fun h => h ≫ c.π.app i) hg)
    (by simpa only [Category.assoc, hf i] using hf')

private theorem finiteTypeStageSurjective {I : Type u} [Category.{u} I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} (c : Cone D) (hc : IsLimit c)
    [∀ i, IsAffine (D.obj i)] (i : I) (hfin : (c.π.app i).appTop.hom.FiniteType) :
    ∃ j : I, Function.Surjective (c.π.app j).appTop := by
  classical
  let A := Γ(D.obj i, ⊤)
  let B := Γ(c.pt, ⊤)
  let : Algebra A B := (c.π.app i).appTop.hom.toAlgebra
  have : Algebra.FiniteType A B := hfin
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType A B).out
  have hlift (b : s) :
      ∃ i : I, ∃ a : Γ(D.obj i, ⊤), (c.π.app i).appTop a = b.1 :=
    exists_appTop_π_eq_of_isAffine_of_isLimit D c hc b.1
  choose j a ha using hlift
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (insert i (Finset.univ.image j))
  let ki : k ⟶ i := (hk (Finset.mem_insert_self _ _)).some
  let kj (b : s) : k ⟶ j b := (hk (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩))).some
  let C := Γ(D.obj k, ⊤)
  let : Algebra A C := (D.map ki).appTop.hom.toAlgebra
  let ψ : C →ₐ[A] B :=
    ⟨(c.π.app k).appTop.hom, fun x => by
      change (c.π.app k).appTop ((D.map ki).appTop x) = (c.π.app i).appTop x
      simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using
        congrArg (fun h : c.pt ⟶ D.obj i => h.appTop x) (c.w ki)⟩
  refine ⟨k, (AlgHom.range_eq_top ψ).mp ?_⟩
  apply top_unique
  rw [← hs]
  apply Algebra.adjoin_le
  intro b hb
  let b' : s := ⟨b, hb⟩
  refine ⟨(D.map (kj b')).appTop (a b'), ?_⟩
  change (c.π.app k).appTop ((D.map (kj b')).appTop (a b')) = b
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, c.w]
  exact ha b'

private theorem pointCriterion {I : Type u} [Category.{u} I] [IsCofiltered I]
    {S : Scheme.{u}} {D : I ⥤ Scheme.{u}} (t : D ⟶ (Functor.const I).obj S)
    (c : Cone D) (hc : IsLimit c) (f : c.pt ⟶ S) (hf : ∀ i, c.π.app i ≫ t.app i = f)
    (ht : ∀ i, IsFinite (t.app i)) [FormallyUnramified f] (x : c.pt) :
    UnramifiedAt f x ↔ FromFiniteStage c x := by
  let (i : I) : IsFinite (t.app i) := ht i
  let {i j : I} (α : i ⟶ j) : IsAffineHom (D.map α) := by
    have : IsFinite (D.map α ≫ t.app j) := by
      have heq : D.map α ≫ t.app j = t.app i := by
        simp [t.naturality α]
      rw [heq]
      exact ht i
    exact (IsFinite.of_comp (D.map α) (t.app j)).toIsAffineHom
  constructor
  · rintro ⟨U, hxU, _, hU⟩
    obtain ⟨_, ⟨i, V, hV, rfl⟩, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_preimage_isAffineOpen D c hc) hxU
    let W : c.pt.Opens := c.π.app i ⁻¹ᵁ V
    let E := opensDiagram D i V
    let d := opensCone D c i V
    have hd := isLimitOpensCone D c hc i V
    let (j : Over i) : IsAffine (E.obj j) := hV.preimage _
    have haff : IsAffine d.pt := Scheme.isAffine_of_isLimit d hd
    let (j : Over i) : IsAffine (((Functor.const (Over i)).obj d.pt).obj j) := haff
    let j₀ : Over i := Over.mk (𝟙 i)
    let q := d.π.app j₀
    have hqIncl : q ≫ (opensDiagramι D i V).app j₀ = W.ι ≫ c.π.app i := by
      have hle : W ≤ c.π.app j₀.left ⁻¹ᵁ (D.map j₀.hom ⁻¹ᵁ V) := by
        rw [← Scheme.Hom.comp_preimage, c.w]
      exact Scheme.Hom.resLE_comp_ι (c.π.app j₀.left) hle
    have hq : q ≫ ((opensDiagramι D i V).app j₀ ≫ t.app i) = W.ι ≫ f :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (fun k => k ≫ t.app i) hqIncl).trans <|
          (Category.assoc _ _ _).trans (congrArg (fun k => W.ι ≫ k) (hf i))
    have : LocallyOfFiniteType (W.ι ≫ f) := by
      have : LocallyOfFiniteType (U.ι ≫ f) := hU
      have he : W.ι ≫ f = c.pt.homOfLE (show W ≤ U from hVU) ≫ (U.ι ≫ f) := by simp
      rw [he]
      infer_instance
    have : LocallyOfFiniteType (q ≫ ((opensDiagramι D i V).app j₀ ≫ t.app i)) := hq ▸ ‹_›
    have hqfin : LocallyOfFiniteType q := locallyOfFiniteType_of_comp q ((opensDiagramι D i V).app j₀ ≫ t.app i)
    obtain ⟨j, hj⟩ := finiteTypeStageSurjective d hd j₀
      (HasRingHomProperty.appTop (P := @LocallyOfFiniteType) q hqfin)
    let V' := D.map j.hom ⁻¹ᵁ V
    let W' : c.pt.Opens := c.π.app j.left ⁻¹ᵁ V'
    have hWW' : W' = W := by
      change c.π.app j.left ⁻¹ᵁ D.map j.hom ⁻¹ᵁ V = c.π.app i ⁻¹ᵁ V
      rw [← Scheme.Hom.comp_preimage, c.w]
    let qj : (W : Scheme) ⟶ (V' : Scheme) := d.π.app j
    have : IsClosedImmersion qj :=
      IsClosedImmersion.of_surjective_of_isAffine (d.π.app j) hj
    refine ⟨j.left, V', hV.preimage _, ?_, ?_⟩
    · change x ∈ W'
      rwa [hWW']
    · have he : (c.pt.isoOfEq hWW').hom ≫ qj =
          (c.π.app j.left).resLE V' W' le_rfl := by
        rw [← cancel_mono V'.ι]
        rw [Category.assoc]
        change (c.pt.isoOfEq hWW').hom ≫ (c.π.app j.left).resLE V' W _ ≫ V'.ι =
          (c.π.app j.left).resLE V' W' le_rfl ≫ V'.ι
        rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, ← Category.assoc]
        exact congrArg (fun k : (W' : Scheme) ⟶ c.pt => k ≫ c.π.app j.left)
          (Scheme.isoOfEq_hom_ι c.pt hWW')
      rw [← he]
      exact IsClosedImmersion.comp _ qj
  · rintro ⟨i, V, _, hx, hclosed⟩
    let W : c.pt.Opens := c.π.app i ⁻¹ᵁ V
    let q := (c.π.app i).resLE V W le_rfl
    have : IsClosedImmersion q := hclosed
    have he : q ≫ (V.ι ≫ t.app i) = W.ι ≫ f := by
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hf]
    refine ⟨W, hx, ?_, ?_⟩
    · exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    · rw [← he]
      infer_instance

private theorem limitAnswer {I : Type u} [Category.{u} I] [IsCofiltered I]
    {S : Scheme.{u}} {D : I ⥤ Scheme.{u}} (t : D ⟶ (Functor.const I).obj S)
    (c : Cone D) (hc : IsLimit c) (f : c.pt ⟶ S) (hf : ∀ i, c.π.app i ≫ t.app i = f)
    (ht : ∀ i, IsFinite (t.app i) ∧ FormallyUnramified (t.app i)) :
    FormallyUnramified f ∧
    (∀ x : c.pt, (f.stalkMap x).hom.FormallyUnramified) ∧
    (∀ x : c.pt, UnramifiedAt f x ↔ FromFiniteStage c x) := by
  have := limitFormallyUnramified t c hc f hf (fun i => (ht i).2)
  exact ⟨inferInstance, FormallyUnramified.stalkMap f,
    pointCriterion t c hc f hf (fun i => (ht i).1)⟩

section Fields

variable (K L : Type) [Field K] [Field L] [Algebra K L]

private abbrev StageField (s : Finset L) :=
  IntermediateField.adjoin K (s : Set L)

private def fieldInclusion {E F : IntermediateField K L} (h : E ≤ F) :
    CommRingCat.of E ⟶ CommRingCat.of F :=
  CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom

private theorem fieldInclusion_id (E : IntermediateField K L) :
    fieldInclusion K L (le_refl E) = 𝟙 (CommRingCat.of E) := by
  unfold fieldInclusion
  rw [IntermediateField.inclusion_self]
  rfl

private theorem fieldInclusion_comp {E F G : IntermediateField K L} (h : E ≤ F) (k : F ≤ G) :
    fieldInclusion K L (h.trans k) = fieldInclusion K L h ≫ fieldInclusion K L k := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (IntermediateField.inclusion_inclusion h k x).symm

private theorem stageMonotone : Monotone (StageField K L) :=
  fun s t h => IntermediateField.adjoin.mono K (s : Set L) (t : Set L) h

set_option maxHeartbeats 800000 in
private def finiteFields : Finset L ⥤ CommRingCat where
  obj s := .of (StageField K L s)
  map h := fieldInclusion K L (stageMonotone K L (leOfHom h))
  map_id s := fieldInclusion_id K L (StageField K L s)
  map_comp h k := fieldInclusion_comp K L
    (stageMonotone K L (leOfHom h)) (stageMonotone K L (leOfHom k))

private def closureCocone : Cocone (finiteFields K L) where
  pt := .of L
  ι.app s := CommRingCat.ofHom (StageField K L s).val.toRingHom
  ι.naturality _ _ _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl

private def closureColimit : IsColimit (closureCocone K L) := by
  have : ReflectsFilteredColimits (forget CommRingCat) :=
    ⟨fun _ ↦ reflectsColimitsOfShape_of_reflectsIsomorphisms⟩
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    change L at x
    exact ⟨{x}, ⟨x, IntermediateField.subset_adjoin K _ (Finset.mem_singleton_self x)⟩, rfl⟩
  · intro i x y h
    have hxy : x = y := Subtype.ext h
    subst y
    exact ⟨i, 𝟙 i, rfl⟩

private abbrev coverIndex := (Finset L)ᵒᵖ

private abbrev fieldCovers : coverIndex L ⥤ Scheme := (finiteFields K L).op ⋙ Scheme.Spec

private def closureCone : Cone (fieldCovers K L) := Scheme.Spec.mapCone (closureCocone K L).op

private def closureLimit : IsLimit (closureCone K L) :=
  isLimitOfPreserves Scheme.Spec (closureColimit K L).op

private def coverMaps :
    fieldCovers K L ⟶ (Functor.const (coverIndex L)).obj (Spec (.of K)) where
  app i := Spec.map (CommRingCat.ofHom (algebraMap K (StageField K L i.unop)))
  naturality i j h := by
    change Spec.map (fieldInclusion K L (stageMonotone K L (leOfHom h.unop))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (StageField K L j.unop))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (StageField K L i.unop))) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    apply congrArg (fun map => Spec.map map)
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl

private theorem closureCone_comp (i : coverIndex L) :
    (closureCone K L).π.app i ≫ (coverMaps K L).app i =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  change Spec.map (CommRingCat.ofHom (StageField K L i.unop).val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (StageField K L i.unop))) =
    Spec.map (CommRingCat.ofHom (algebraMap K L))
  rw [← Spec.map_comp]
  apply congrArg (fun map => Spec.map map)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  rfl

end Fields

private theorem singletonSpecBijective {K L : Type} [Field K] [Field L] (φ : K →+* L) :
    Function.Bijective (Spec.map (CommRingCat.ofHom φ)) := by
  have : Unique (Spec (.of K)) := inferInstanceAs (Unique (PrimeSpectrum K))
  have : Unique (Spec (.of L)) := inferInstanceAs (Unique (PrimeSpectrum L))
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨default, Subsingleton.elim _ x⟩⟩

private theorem finiteEtaleCovers (i : coverIndex ClosureRing) :
    IsFinite ((coverMaps BaseRing ClosureRing).app i) ∧
      Etale ((coverMaps BaseRing ClosureRing).app i) ∧
      Function.Surjective ((coverMaps BaseRing ClosureRing).app i) := by
  let E := StageField BaseRing ClosureRing i.unop
  have : FiniteDimensional BaseRing E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Algebra.FormallyEtale BaseRing E := Algebra.FormallyEtale.of_isSeparable _ _
  have hE : Algebra.Etale BaseRing E :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap BaseRing E))) ∧
    Etale (Spec.map (CommRingCat.ofHom (algebraMap BaseRing E))) ∧ _
  exact ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance),
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr hE), (singletonSpecBijective _).2⟩

private theorem infiniteDegree : ¬ Module.Finite BaseRing ClosureRing := by
  intro h
  have := h
  let b := Module.finBasis BaseRing ClosureRing
  have : Finite ClosureRing := Finite.of_injective b.repr b.repr.injective
  exact not_finite ClosureRing

private theorem closureNotUnramified (x : Spec (.of ClosureRing)) :
    ¬ UnramifiedAt closureMap x := by
  rintro ⟨U, hx, _, hU⟩
  have : Unique (Spec (.of ClosureRing)) := inferInstanceAs (Unique (PrimeSpectrum ClosureRing))
  have htop : U = ⊤ := by
    ext y
    have hy : y = x := Subsingleton.elim _ _
    simp [hy, hx]
  subst U
  have : LocallyOfFiniteType ((⊤ : (Spec (.of ClosureRing)).Opens).ι ≫ closureMap) := hU
  have hft : LocallyOfFiniteType closureMap := by
    rw [show closureMap = (Spec (.of ClosureRing)).topIso.inv ≫
        ((⊤ : (Spec (.of ClosureRing)).Opens).ι ≫ closureMap) by simp]
    infer_instance
  have : Algebra.FiniteType BaseRing ClosureRing :=
    RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff
      (P := @LocallyOfFiniteType)).mp hft)
  exact infiniteDegree (Algebra.finite_of_essFiniteType_of_isAlgebraic (F := BaseRing) (E := ClosureRing))

end

end OMA.S_mo_15277

open OMA.S_mo_15277 in
theorem OMA.solution : type_of% @OMA.S_mo_15277.main := by
  refine ⟨?_, ?_⟩
  · intro I _ _ S D t c hc f hf ht
    exact limitAnswer t c hc f hf fun i => ⟨(ht i).1, (ht i).2.1⟩
  · refine ⟨coverIndex ClosureRing, inferInstance, inferInstance, fieldCovers BaseRing ClosureRing,
      coverMaps BaseRing ClosureRing, closureCone BaseRing ClosureRing, rfl,
      ⟨closureLimit BaseRing ClosureRing⟩, ?_, finiteEtaleCovers, singletonSpecBijective _, ?_,
      infiniteDegree, closureNotUnramified⟩
    · intro i
      change _ = 𝟙 (Spec (.of ClosureRing)) ≫ closureMap
      exact (closureCone_comp BaseRing ClosureRing i).trans (Category.id_comp _).symm
    · exact limitFormallyUnramified (coverMaps BaseRing ClosureRing)
        (closureCone BaseRing ClosureRing) (closureLimit BaseRing ClosureRing) closureMap
        (closureCone_comp BaseRing ClosureRing)
        (fun i => have := (finiteEtaleCovers i).2.1; inferInstance)
