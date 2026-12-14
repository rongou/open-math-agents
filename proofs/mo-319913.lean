import OMAStatements.S_mo_319913
import Mathlib.Tactic

namespace Mo319913Proof

open OMA.S_mo_319913 TopologicalSpace
open scoped Classical

noncomputable section

private abbrev E (n : ℕ) : Type := Fin n → ℝ
private abbrev I (n : ℕ) : ModelWithCorners ℝ (E n) (E n) := modelWithCornersSelf ℝ (E n)

private lemma smoothMap_ext {M N : SmoothManifold} {f g : SmoothMap M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have hfun : f = g := funext h
      subst hfun
      rfl

/-- Restrict the codomain of a smooth map into an open subset. -/
private def codRestrictOpen {M N : SmoothManifold} (f : SmoothMap M N) (U : Opens N.carrier)
    (hf : ∀ x, f.toFun x ∈ U) : SmoothMap M (openSubmanifold N U) where
  toFun x := ⟨f.toFun x, hf x⟩
  smooth := fun x => by
    change ContMDiffAt (I M.dim) (I N.dim) ⊤ (fun y => (⟨f.toFun y, hf y⟩ : U)) x
    have h1 := f.smooth x
    rw [contMDiffAt_iff] at h1 ⊢
    refine ⟨by rw [ContinuousAt, nhds_induced, Filter.tendsto_comap_iff]; exact h1.1, ?_⟩
    exact h1.2

private lemma openInclusion_comp_codRestrictOpen {M N : SmoothManifold} (f : SmoothMap M N)
    (U : Opens N.carrier) (hf : ∀ x, f.toFun x ∈ U) :
    (SmoothMap.openInclusion N U).comp (codRestrictOpen f U hf) = f :=
  smoothMap_ext fun _ => rfl

/-- Transport an `OpenPartialHomeomorph` along an open embedding `ι : A → B`. -/
private def transportChart {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {n : ℕ}
    {ι : A → B} (hι : Topology.IsOpenEmbedding ι)
    (e : OpenPartialHomeomorph A (E n)) : OpenPartialHomeomorph B (E n) where
  toFun b := if h : b ∈ ι '' e.source then e (Classical.choose h) else 0
  invFun z := ι (e.symm z)
  source := ι '' e.source
  target := e.target
  map_source' b hb := by
    simp only [dif_pos hb]
    exact e.map_source (Classical.choose_spec hb).1
  map_target' z hz := ⟨e.symm z, e.map_target hz, rfl⟩
  left_inv' b hb := by
    simp only [dif_pos hb]
    rw [e.left_inv (Classical.choose_spec hb).1]
    exact (Classical.choose_spec hb).2
  right_inv' z hz := by
    have hmem : ι (e.symm z) ∈ ι '' e.source := ⟨e.symm z, e.map_target hz, rfl⟩
    simp only [dif_pos hmem]
    have hchoose : Classical.choose hmem = e.symm z :=
      hι.injective (Classical.choose_spec hmem).2
    rw [hchoose]
    exact e.right_inv hz
  open_source := hι.isOpenMap _ e.open_source
  open_target := e.open_target
  continuousOn_toFun := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := hb
    have hopen : IsOpen (ι '' e.source) := hι.isOpenMap _ e.open_source
    rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨a, ha, rfl⟩)]
    have hca : ContinuousAt e a := e.continuousOn.continuousAt (e.open_source.mem_nhds ha)
    have hnhds : Filter.Tendsto (fun b' => if h : b' ∈ ι '' e.source then e (Classical.choose h) else 0)
        (nhds (ι a)) (nhds (e a)) := by
      have hmap : Filter.map ι (nhds a) = nhds (ι a) := hι.map_nhds_eq a
      rw [← hmap, Filter.tendsto_map'_iff]
      refine hca.tendsto.congr' ?_
      filter_upwards [e.open_source.mem_nhds ha] with a' ha'
      have hmem : ι a' ∈ ι '' e.source := ⟨a', ha', rfl⟩
      simp only [Function.comp_apply, dif_pos hmem]
      congr 1
      exact (hι.injective (Classical.choose_spec hmem).2).symm
    have hval : (if h : ι a ∈ ι '' e.source then e (Classical.choose h) else 0) = e a := by
      have hmem : ι a ∈ ι '' e.source := ⟨a, ha, rfl⟩
      simp only [dif_pos hmem]
      congr 1
      exact hι.injective (Classical.choose_spec hmem).2
    rw [hval]
    exact hnhds
  continuousOn_invFun := hι.continuous.comp_continuousOn e.continuousOn_invFun

private lemma transportChart_apply {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {n : ℕ}
    {ι : A → B} (hι : Topology.IsOpenEmbedding ι)
    (e : OpenPartialHomeomorph A (E n)) {a : A} (ha : a ∈ e.source) :
    transportChart hι e (ι a) = e a := by
  have hmem : ι a ∈ ι '' e.source := ⟨a, ha, rfl⟩
  change (if h : ι a ∈ ι '' e.source then e (Classical.choose h) else 0) = e a
  simp only [dif_pos hmem]
  congr 1
  exact hι.injective (Classical.choose_spec hmem).2

/-- Bundled gluing data extracted from the local representability hypothesis. -/
private structure GluingData (F : ManifoldSheaf) (X : SmoothManifold)
    (p : SheafMorphism F (representableSheaf X))
    (ι : Type) (U : ι → Opens X.carrier) (n : ℕ) where
  Ycar : ι → Type
  Ytop : ∀ i, TopologicalSpace (Ycar i)
  Yt2 : ∀ i, @T2Space (Ycar i) (Ytop i)
  Ysc : ∀ i, @SecondCountableTopology (Ycar i) (Ytop i)
  Ychart : ∀ i, @ChartedSpace (E n) _ (Ycar i) (Ytop i)
  Ysmooth : ∀ i, @IsManifold ℝ _ (E n) _ _ (E n) _ (I n) ⊤ (Ycar i) (Ytop i) (Ychart i)
  iso : ∀ i, SheafIso (fiberProductSheaf F X p (U i))
    (representableSheaf ⟨n, Ycar i, Ytop i, Yt2 i, Ysc i, Ychart i, Ysmooth i⟩)

namespace GluingData

variable {F : ManifoldSheaf} {X : SmoothManifold}
  {p : SheafMorphism F (representableSheaf X)}
  {ι : Type} {U : ι → Opens X.carrier} {n : ℕ}
  (D : GluingData F X p ι U n)

private abbrev Y (i : ι) : SmoothManifold :=
  ⟨n, D.Ycar i, D.Ytop i, D.Yt2 i, D.Ysc i, D.Ychart i, D.Ysmooth i⟩

private local instance (i : ι) : TopologicalSpace (D.Ycar i) := D.Ytop i
private local instance (i : ι) : T2Space (D.Ycar i) := D.Yt2 i
private local instance (i : ι) : SecondCountableTopology (D.Ycar i) := D.Ysc i
private local instance (i : ι) : ChartedSpace (E n) (D.Ycar i) := D.Ychart i
private local instance (i : ι) : IsManifold (I n) ⊤ (D.Ycar i) := D.Ysmooth i

private def univPair (i : ι) :
    (fiberProductSheaf F X p (U i)).obj (D.Y i) :=
  (D.iso i).inv.app (D.Y i) (SmoothMap.id (D.Y i))

private def s (i : ι) : F.obj (D.Y i) := (D.univPair i).1.1

private def pMap (i : ι) : SmoothMap (D.Y i) (openSubmanifold X (U i)) := (D.univPair i).1.2

private def qMap (i : ι) : SmoothMap (D.Y i) X :=
  (SmoothMap.openInclusion X (U i)).comp (D.pMap i)

private lemma p_s (i : ι) : p.app (D.Y i) (D.s i) = D.qMap i := (D.univPair i).2

private lemma qMap_mem (i : ι) (y : D.Ycar i) : (D.qMap i).toFun y ∈ U i :=
  ((D.pMap i).toFun y).2

private def V (i j : ι) : Opens (D.Ycar i) :=
  ⟨(D.qMap i).toFun ⁻¹' (U j : Set X.carrier), (U j).isOpen.preimage (D.qMap i).smooth.continuous⟩

private def pairIJ (i j : ι) :
    (fiberProductSheaf F X p (U j)).obj (openSubmanifold (D.Y i) (D.V i j)) :=
  ⟨(F.map (SmoothMap.openInclusion (D.Y i) (D.V i j)) (D.s i),
    codRestrictOpen ((D.qMap i).comp (SmoothMap.openInclusion (D.Y i) (D.V i j))) (U j)
      (fun y => y.2)), by
    rw [p.naturality, D.p_s i]
    exact (openInclusion_comp_codRestrictOpen _ _ _).symm⟩

private def g (i j : ι) : SmoothMap (openSubmanifold (D.Y i) (D.V i j)) (D.Y j) :=
  (D.iso j).hom.app (openSubmanifold (D.Y i) (D.V i j)) (D.pairIJ i j)

private lemma univPair_map (j : ι) {M : SmoothManifold} (f : SmoothMap M (D.Y j)) :
    (fiberProductSheaf F X p (U j)).map f (D.univPair j) = (D.iso j).inv.app M f := by
  have h := (D.iso j).inv.naturality f (SmoothMap.id (D.Y j))
  exact h.symm

private lemma g_pullback_s (i j : ι) :
    F.map (D.g i j) (D.s j) = F.map (SmoothMap.openInclusion (D.Y i) (D.V i j)) (D.s i) := by
  have h1 : (fiberProductSheaf F X p (U j)).map (D.g i j) (D.univPair j) = D.pairIJ i j := by
    rw [D.univPair_map j (D.g i j)]
    exact (D.iso j).hom_inv _ _
  exact congr_arg (fun q => q.1.1) h1

private lemma qMap_g (i j : ι) (y : D.V i j) :
    (D.qMap j).toFun ((D.g i j).toFun y) = (D.qMap i).toFun y.1 := by
  have h1 : (fiberProductSheaf F X p (U j)).map (D.g i j) (D.univPair j) = D.pairIJ i j := by
    rw [D.univPair_map j (D.g i j)]
    exact (D.iso j).hom_inv _ _
  have h2 := congr_arg (fun q => (q.1.2.toFun y).1) h1
  exact h2

private lemma g_mem (i j : ι) (y : D.V i j) : (D.g i j).toFun y ∈ D.V j i := by
  change (D.qMap j).toFun ((D.g i j).toFun y) ∈ U i
  rw [D.qMap_g i j y]
  exact D.qMap_mem i y.1

private lemma g_self (i : ι) (y : D.V i i) : (D.g i i).toFun y = y.1 := by
  have hpair : D.pairIJ i i =
      (fiberProductSheaf F X p (U i)).map (SmoothMap.openInclusion (D.Y i) (D.V i i)) (D.univPair i) := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact smoothMap_ext fun z => Subtype.ext rfl
  have h1 : (D.iso i).hom.app (D.Y i) (D.univPair i) = SmoothMap.id (D.Y i) :=
    (D.iso i).inv_hom (D.Y i) (SmoothMap.id (D.Y i))
  have hmap : D.g i i = SmoothMap.openInclusion (D.Y i) (D.V i i) := by
    change (D.iso i).hom.app _ (D.pairIJ i i) = _
    rw [hpair, (D.iso i).hom.naturality, h1]
    exact smoothMap_ext fun _ => rfl
  exact congr_arg (fun f => f.toFun y) hmap

private lemma g_comp (i j k : ι) (y : D.Ycar i) (hyj : y ∈ D.V i j) (hyk : y ∈ D.V i k) :
    (D.g j k).toFun ⟨(D.g i j).toFun ⟨y, hyj⟩, by
      change (D.qMap j).toFun ((D.g i j).toFun ⟨y, hyj⟩) ∈ U k
      rw [D.qMap_g i j ⟨y, hyj⟩]
      exact hyk⟩ = (D.g i k).toFun ⟨y, hyk⟩ := by
  let W : Opens (D.Ycar i) := D.V i j ⊓ D.V i k
  let inclJ : SmoothMap (openSubmanifold (D.Y i) W) (openSubmanifold (D.Y i) (D.V i j)) :=
    SmoothMap.openInclusionLe (D.Y i) inf_le_left
  let inclK : SmoothMap (openSubmanifold (D.Y i) W) (openSubmanifold (D.Y i) (D.V i k)) :=
    SmoothMap.openInclusionLe (D.Y i) inf_le_right
  let mapJ : SmoothMap (openSubmanifold (D.Y i) W) (openSubmanifold (D.Y j) (D.V j k)) :=
    codRestrictOpen ((D.g i j).comp inclJ) (D.V j k) (fun z => by
      change (D.qMap j).toFun ((D.g i j).toFun ⟨z.1, z.2.1⟩) ∈ U k
      rw [D.qMap_g i j ⟨z.1, z.2.1⟩]
      exact z.2.2)
  have hpair : (fiberProductSheaf F X p (U k)).map mapJ (D.pairIJ j k) =
      (fiberProductSheaf F X p (U k)).map inclK (D.pairIJ i k) := by
    apply Subtype.ext
    apply Prod.ext
    · change F.map mapJ (F.map (SmoothMap.openInclusion (D.Y j) (D.V j k)) (D.s j)) =
        F.map inclK (F.map (SmoothMap.openInclusion (D.Y i) (D.V i k)) (D.s i))
      rw [← F.map_comp, ← F.map_comp]
      have h1 : (SmoothMap.openInclusion (D.Y j) (D.V j k)).comp mapJ = (D.g i j).comp inclJ :=
        smoothMap_ext fun _ => rfl
      rw [h1, F.map_comp, D.g_pullback_s i j, ← F.map_comp]
      congr 1
    · exact smoothMap_ext fun z => Subtype.ext (D.qMap_g i j ⟨z.1, z.2.1⟩)
  have hmaps : (D.g j k).comp mapJ = (D.g i k).comp inclK := by
    change (representableSheaf (D.Y k)).map mapJ ((D.iso k).hom.app _ (D.pairIJ j k)) =
      (representableSheaf (D.Y k)).map inclK ((D.iso k).hom.app _ (D.pairIJ i k))
    rw [← (D.iso k).hom.naturality, ← (D.iso k).hom.naturality, hpair]
  exact congr_arg (fun f : SmoothMap (openSubmanifold (D.Y i) W) (D.Y k) =>
    f.toFun ⟨y, ⟨hyj, hyk⟩⟩) hmaps

private def glueRel (a b : Σ i : ι, D.Ycar i) : Prop :=
  ∃ h : a.2 ∈ D.V a.1 b.1, (D.g a.1 b.1).toFun ⟨a.2, h⟩ = b.2

private def glueSetoid : Setoid (Σ i : ι, D.Ycar i) where
  r := D.glueRel
  iseqv :=
    { refl := fun ⟨i, y⟩ => ⟨D.qMap_mem i y, D.g_self i ⟨y, D.qMap_mem i y⟩⟩
      symm := fun {a b} ⟨h, heq⟩ => by
        cases a with | mk i y =>
        cases b with | mk j z =>
        dsimp at h heq
        subst heq
        refine ⟨D.g_mem i j ⟨y, h⟩, ?_⟩
        rw [D.g_comp i j i y h (D.qMap_mem i y), D.g_self i ⟨y, D.qMap_mem i y⟩]
      trans := fun {a b c} ⟨h1, heq1⟩ ⟨h2, heq2⟩ => by
        cases a with | mk i y =>
        cases b with | mk j z =>
        cases c with | mk k w =>
        dsimp at h1 heq1 h2 heq2
        subst heq1
        have hyk : y ∈ D.V i k := by
          change (D.qMap i).toFun y ∈ U k
          rw [← D.qMap_g i j ⟨y, h1⟩]
          exact h2
        refine ⟨hyk, ?_⟩
        rw [← D.g_comp i j k y h1 hyk]
        exact heq2 }

private def GluedCar : Type := Quotient D.glueSetoid

private instance instTopGluedCar : TopologicalSpace D.GluedCar :=
  @instTopologicalSpaceQuotient _ D.glueSetoid (instTopologicalSpaceSigma (t₂ := D.Ytop))

private def ιMap (i : ι) : D.Ycar i → D.GluedCar :=
  fun y => Quotient.mk D.glueSetoid ⟨i, y⟩

private lemma ιMap_eq_iff (i j : ι) (y : D.Ycar i) (z : D.Ycar j) :
    D.ιMap i y = D.ιMap j z ↔ ∃ h : y ∈ D.V i j, (D.g i j).toFun ⟨y, h⟩ = z :=
  Quotient.eq (r := D.glueSetoid)

private lemma ιMap_injective (i : ι) : Function.Injective (D.ιMap i) := by
  intro y₁ y₂ h
  obtain ⟨hmem, heq⟩ := (D.ιMap_eq_iff i i y₁ y₂).mp h
  rw [D.g_self i ⟨y₁, hmem⟩] at heq
  exact heq

private lemma ιMap_continuous (i : ι) :
    @Continuous (D.Ycar i) D.GluedCar (D.Ytop i) D.instTopGluedCar (D.ιMap i) := by
  let _ := D.Ytop
  let _ := D.instTopGluedCar
  exact continuous_quot_mk.comp continuous_sigmaMk

private lemma ιMap_isOpenMap (i : ι) :
    @IsOpenMap (D.Ycar i) D.GluedCar (D.Ytop i) D.instTopGluedCar (D.ιMap i) := by
  let _ := D.Ytop
  let _ := D.instTopGluedCar
  intro W hW
  change IsOpen (Quotient.mk D.glueSetoid ⁻¹' (D.ιMap i '' W))
  rw [isOpen_sigma_iff]
  intro j
  have hpre : Sigma.mk j ⁻¹' (Quotient.mk D.glueSetoid ⁻¹' (D.ιMap i '' W)) =
      Subtype.val '' ((D.g j i).toFun ⁻¹' W) := by
    ext y
    constructor
    · rintro ⟨z, hzW, heq⟩
      obtain ⟨hmem, hg⟩ := (D.ιMap_eq_iff j i y z).mp heq.symm
      exact ⟨⟨y, hmem⟩, by show (D.g j i).toFun ⟨y, hmem⟩ ∈ W; rw [hg]; exact hzW, rfl⟩
    · rintro ⟨⟨y', hmem⟩, hyW, rfl⟩
      exact ⟨(D.g j i).toFun ⟨y', hmem⟩, hyW, ((D.ιMap_eq_iff j i y' _).mpr ⟨hmem, rfl⟩).symm⟩
  rw [hpre]
  exact (D.V j i).isOpen.isOpenMap_subtype_val _ (hW.preimage (D.g j i).smooth.continuous)

private lemma ιMap_isOpenEmbedding (i : ι) :
    @Topology.IsOpenEmbedding (D.Ycar i) D.GluedCar (D.Ytop i) D.instTopGluedCar (D.ιMap i) := by
  let _ := D.Ytop
  let _ := D.instTopGluedCar
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (D.ιMap_continuous i) (D.ιMap_injective i) (D.ιMap_isOpenMap i)

private def projX : D.GluedCar → X.carrier :=
  Quotient.lift (fun a => (D.qMap a.1).toFun a.2) (fun a b ⟨h, heq⟩ => by
    cases a with | mk i y =>
    cases b with | mk j z =>
    dsimp at h heq
    subst heq
    exact (D.qMap_g i j ⟨y, h⟩).symm)

private lemma projX_continuous :
    @Continuous D.GluedCar X.carrier D.instTopGluedCar X.top D.projX := by
  let _ := D.Ytop
  let _ := D.instTopGluedCar
  exact continuous_quot_lift _ (continuous_sigma fun i => (D.qMap i).smooth.continuous)

private instance instT2GluedCar : @T2Space D.GluedCar D.instTopGluedCar := by
  let _ := D.Ytop
  let _ := D.Yt2
  let _ := D.instTopGluedCar
  refine ⟨fun a b hab => ?_⟩
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      cases a with | mk i y₁ =>
      cases b with | mk j y₂ =>
      by_cases hpx : (D.qMap i).toFun y₁ = (D.qMap j).toFun y₂
      · have hy₁ : y₁ ∈ D.V i j := by
          change (D.qMap i).toFun y₁ ∈ U j
          rw [hpx]
          exact D.qMap_mem j y₂
        let y₁' : D.Ycar j := (D.g i j).toFun ⟨y₁, hy₁⟩
        have ha_eq : (⟦⟨i, y₁⟩⟧ : D.GluedCar) = D.ιMap j y₁' :=
          (D.ιMap_eq_iff i j y₁ y₁').mpr ⟨hy₁, rfl⟩
        have hne : y₁' ≠ y₂ := fun heq => hab (ha_eq.trans (congr_arg (D.ιMap j) heq))
        obtain ⟨W₁, W₂, hW₁, hW₂, hy₁'W₁, hy₂W₂, hdisj⟩ := t2_separation hne
        refine ⟨D.ιMap j '' W₁, D.ιMap j '' W₂, D.ιMap_isOpenMap j W₁ hW₁,
          D.ιMap_isOpenMap j W₂ hW₂, ?_, ⟨y₂, hy₂W₂, rfl⟩,
          Set.disjoint_left.mpr fun _ ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ =>
            Set.disjoint_left.mp hdisj ha (D.ιMap_injective j (h1.trans h2.symm) ▸ hb)⟩
        rw [ha_eq]
        exact ⟨y₁', hy₁'W₁, rfl⟩
      · obtain ⟨W₁, W₂, hW₁, hW₂, hx₁, hx₂, hdisj⟩ := t2_separation hpx
        exact ⟨D.projX ⁻¹' W₁, D.projX ⁻¹' W₂, hW₁.preimage D.projX_continuous,
          hW₂.preimage D.projX_continuous, hx₁, hx₂, hdisj.preimage D.projX⟩

private lemma instSCGluedCar (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) :
    @SecondCountableTopology D.GluedCar D.instTopGluedCar := by
  let _ := D.Ytop
  let _ := D.Ysc
  let _ := D.instTopGluedCar
  obtain ⟨T, hT_count, hT_cov⟩ :=
    isOpen_iUnion_countable (fun i => (U i : Set X.carrier)) (fun i => (U i).isOpen)
  rw [hcover] at hT_cov
  have hY_cov : ⋃ i ∈ T, Set.range (D.ιMap i) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    induction y using Quotient.inductionOn with
    | h a =>
      cases a with | mk j z =>
      have hx : (D.qMap j).toFun z ∈ ⋃ i ∈ T, (U i : Set X.carrier) := hT_cov ▸ Set.mem_univ _
      obtain ⟨i, hiT, hxi⟩ := Set.mem_iUnion₂.mp hx
      refine ⟨i, hiT, (D.g j i).toFun ⟨z, hxi⟩, ((D.ιMap_eq_iff j i z _).mpr ⟨hxi, rfl⟩).symm⟩
  have hb_ex : ∀ i : ι, ∃ B : Set (Set (D.Ycar i)), B.Countable ∧ IsTopologicalBasis B := fun i => by
    obtain ⟨B, hBc, _, hBb⟩ := exists_countable_basis (D.Ycar i)
    exact ⟨B, hBc, hBb⟩
  choose B hB_count hB_basis using hb_ex
  let B_all : Set (Set D.GluedCar) := ⋃ i ∈ T, (fun s => D.ιMap i '' s) '' (B i)
  have hBall_count : B_all.Countable :=
    hT_count.biUnion fun i _ => (hB_count i).image _
  have hBall_basis : IsTopologicalBasis B_all := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, ⟨_, ⟨_, rfl⟩, s, hsB, rfl⟩⟩
      exact D.ιMap_isOpenMap i s ((hB_basis i).isOpen hsB)
    · intro y W hyW hW
      have hy_cov : y ∈ ⋃ i ∈ T, Set.range (D.ιMap i) := hY_cov ▸ Set.mem_univ y
      obtain ⟨i, hiT, z, rfl⟩ := Set.mem_iUnion₂.mp hy_cov
      have hz : z ∈ D.ιMap i ⁻¹' W := hyW
      have hpre_open : IsOpen (D.ιMap i ⁻¹' W) := hW.preimage (D.ιMap_continuous i)
      obtain ⟨s, hsB, hzs, hs_sub⟩ := (hB_basis i).isOpen_iff.mp hpre_open z hz
      refine ⟨D.ιMap i '' s, Set.mem_biUnion hiT ⟨s, hsB, rfl⟩, ⟨z, hzs, rfl⟩, ?_⟩
      rintro _ ⟨z', hz's, rfl⟩
      exact hs_sub hz's
  exact ⟨⟨B_all, hBall_count, hBall_basis.eq_generateFrom⟩⟩

private def gluedChart (i : ι) (e : OpenPartialHomeomorph (D.Ycar i) (E n)) :
    OpenPartialHomeomorph D.GluedCar (E n) :=
  @transportChart (D.Ycar i) D.GluedCar (D.Ytop i) D.instTopGluedCar n (D.ιMap i)
    (D.ιMap_isOpenEmbedding i) e

private instance instChartedGluedCar :
    @ChartedSpace (E n) _ D.GluedCar D.instTopGluedCar := by
  let _ := D.Ytop
  let _ := D.Ychart
  let _ := D.instTopGluedCar
  refine
    { atlas := { c | ∃ (i : ι) (e : OpenPartialHomeomorph (D.Ycar i) (E n)),
        e ∈ atlas (E n) (D.Ycar i) ∧ c = D.gluedChart i e }
      chartAt := fun y =>
        let rep := Quotient.out y
        D.gluedChart rep.1 (chartAt (E n) rep.2)
      mem_chart_source := fun y =>
        ⟨(Quotient.out y).2, mem_chart_source (E n) (Quotient.out y).2, Quotient.out_eq y⟩
      chart_mem_atlas := fun y =>
        ⟨(Quotient.out y).1, chartAt (E n) (Quotient.out y).2, chart_mem_atlas _ _, rfl⟩ }

private instance instIsManifoldGluedCar :
    @IsManifold ℝ _ (E n) _ _ (E n) _ (I n) ⊤ D.GluedCar D.instTopGluedCar D.instChartedGluedCar := by
  let _ := D.Ytop
  let _ := D.Ychart
  let _ := D.Ysmooth
  let _ := D.instTopGluedCar
  let _ := D.instChartedGluedCar
  have htrans : ∀ (i j : ι) (e₁ : OpenPartialHomeomorph (D.Ycar i) (E n))
      (e₂ : OpenPartialHomeomorph (D.Ycar j) (E n)),
      e₁ ∈ atlas (E n) (D.Ycar i) → e₂ ∈ atlas (E n) (D.Ycar j) →
      ContDiffOn ℝ ⊤ ((D.gluedChart i e₁).symm.trans (D.gluedChart j e₂))
        ((D.gluedChart i e₁).symm.trans (D.gluedChart j e₂)).source := by
    intro i j e₁ e₂ he₁ he₂ z hz
    have hz1 : z ∈ e₁.target := hz.1
    have hz2 : D.ιMap i (e₁.symm z) ∈ D.ιMap j '' e₂.source := hz.2
    obtain ⟨y₂, hy₂e₂, hy₂eq⟩ := hz2
    obtain ⟨hy₁V, hgy₁⟩ := (D.ιMap_eq_iff i j (e₁.symm z) y₂).mp hy₂eq.symm
    have hVne : Nonempty (D.V i j) := ⟨⟨e₁.symm z, hy₁V⟩⟩
    let e₁V : OpenPartialHomeomorph (D.V i j) (E n) := e₁.subtypeRestr hVne
    have he₁V_max : e₁V ∈ IsManifold.maximalAtlas (I n) ⊤ (D.V i j) :=
      (contDiffGroupoid ⊤ (I n)).subtypeRestr_mem_maximalAtlas he₁ hVne
    have he₂_max : e₂ ∈ IsManifold.maximalAtlas (I n) ⊤ (D.Ycar j) :=
      IsManifold.subset_maximalAtlas he₂
    have hg_at : ContMDiffAt (I n) (I n) ⊤ (fun q : D.V i j => (D.g i j).toFun q) ⟨e₁.symm z, hy₁V⟩ :=
      (D.g i j).smooth ⟨e₁.symm z, hy₁V⟩
    have hy₁V_src : (⟨e₁.symm z, hy₁V⟩ : D.V i j) ∈ e₁V.source := by
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact e₁.map_target hz1
    have hy₂_src : (D.g i j).toFun ⟨e₁.symm z, hy₁V⟩ ∈ e₂.source := hgy₁ ▸ hy₂e₂
    have hdiff := (contMDiffAt_iff_of_mem_maximalAtlas he₁V_max he₂_max hy₁V_src hy₂_src).mp hg_at |>.2
    have hval : (e₁V.extend (I n)) ⟨e₁.symm z, hy₁V⟩ = z := e₁.right_inv hz1
    rw [hval, modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at hdiff
    have hopen_src : IsOpen ((D.gluedChart i e₁).symm.trans (D.gluedChart j e₂)).source :=
      ((D.gluedChart i e₁).symm.trans (D.gluedChart j e₂)).open_source
    have heq : (↑((D.gluedChart i e₁).symm.trans (D.gluedChart j e₂)) : E n → E n) =ᶠ[nhds z]
        (↑(e₂.extend (I n)) ∘ (D.g i j).toFun ∘ ↑(e₁V.extend (I n)).symm) := by
      filter_upwards [hopen_src.mem_nhds hz] with w hw
      have hw1 : w ∈ e₁.target := hw.1
      obtain ⟨w₂, hw₂e₂, hw₂eq⟩ := hw.2
      obtain ⟨hw₁V, hgw₁⟩ := (D.ιMap_eq_iff i j (e₁.symm w) w₂).mp hw₂eq.symm
      change (D.gluedChart j e₂) (D.ιMap i (e₁.symm w)) =
        e₂ ((D.g i j).toFun (e₁V.symm w))
      have hsymm : e₁V.symm w = ⟨e₁.symm w, hw₁V⟩ := by
        have hmem_s : (⟨e₁.symm w, hw₁V⟩ : D.V i j) ∈ e₁V.source := by
          rw [OpenPartialHomeomorph.subtypeRestr_source]
          exact e₁.map_target hw1
        have hw_eq : e₁V ⟨e₁.symm w, hw₁V⟩ = w := e₁.right_inv hw1
        have hleft := e₁V.left_inv hmem_s
        rw [hw_eq] at hleft
        exact hleft
      change D.ιMap j w₂ = D.ιMap i (e₁.symm w) at hw₂eq
      rw [hsymm, ← hw₂eq]
      unfold GluingData.gluedChart
      rw [transportChart_apply (D.ιMap_isOpenEmbedding j) e₂ hw₂e₂, hgw₁]
    exact (hdiff.congr_of_eventuallyEq heq).contDiffWithinAt
  have : HasGroupoid D.GluedCar (contDiffGroupoid ⊤ (I n)) :=
    HasGroupoid.mk fun {c₁ c₂} hc₁ hc₂ => by
      obtain ⟨i, e₁, he₁, rfl⟩ := hc₁
      obtain ⟨j, e₂, he₂, rfl⟩ := hc₂
      constructor
      · simpa [contDiffPregroupoid] using htrans i j e₁ e₂ he₁ he₂
      · simpa [contDiffPregroupoid] using htrans j i e₂ e₁ he₂ he₁
  exact IsManifold.mk

private abbrev Glued (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) : SmoothManifold where
  dim := n
  carrier := D.GluedCar
  top := D.instTopGluedCar
  t2 := D.instT2GluedCar
  sc := D.instSCGluedCar hcover
  charted := D.instChartedGluedCar
  smooth := D.instIsManifoldGluedCar

private def ιSmooth (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) (i : ι) :
    SmoothMap (D.Y i) (D.Glued hcover) where
  toFun := D.ιMap i
  smooth := fun y => by
    let _ := D.Ytop
    let _ := D.Ychart
    let _ := D.Ysmooth
    let _ := D.instTopGluedCar
    let _ := D.instChartedGluedCar
    let _ := D.instIsManifoldGluedCar
    change ContMDiffAt (I n) (I n) ⊤ (D.ιMap i) y
    let e : OpenPartialHomeomorph (D.Ycar i) (E n) := chartAt (E n) (y : D.Ycar i)
    have he_max : e ∈ IsManifold.maximalAtlas (I n) ⊤ (D.Ycar i) :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas _ (y : D.Ycar i))
    have hge_max : D.gluedChart i e ∈ IsManifold.maximalAtlas (I n) ⊤ D.GluedCar :=
      IsManifold.subset_maximalAtlas ⟨i, e, chart_mem_atlas _ (y : D.Ycar i), rfl⟩
    have hy_src : (y : D.Ycar i) ∈ e.source := mem_chart_source _ (y : D.Ycar i)
    have hiy_src : D.ιMap i y ∈ (D.gluedChart i e).source := ⟨y, hy_src, rfl⟩
    rw [contMDiffAt_iff_of_mem_maximalAtlas he_max hge_max hy_src hiy_src]
    refine ⟨(D.ιMap_continuous i).continuousAt, ?_⟩
    rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
    have heq : (↑((D.gluedChart i e).extend (I n)) ∘ D.ιMap i ∘ ↑(e.extend (I n)).symm) =ᶠ[nhds (e y)]
        _root_.id := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hy_src)] with z hz
      change (D.gluedChart i e) (D.ιMap i (e.symm z)) = z
      unfold GluingData.gluedChart
      rw [transportChart_apply (D.ιMap_isOpenEmbedding i) e (e.map_target hz), e.right_inv hz]
    exact contDiffAt_id.congr_of_eventuallyEq heq

private def W (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) (i : ι) :
    Opens (D.Glued hcover).carrier :=
  ⟨Set.range (D.ιMap i), (D.ιMap_isOpenEmbedding i).isOpen_range⟩

private lemma W_cover (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) :
    ⋃ i, ((D.W hcover i : Opens (D.Glued hcover).carrier) : Set (D.Glued hcover).carrier) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  induction y using Quotient.inductionOn with
  | h a =>
    cases a with | mk i z =>
    exact ⟨i, z, rfl⟩

private def ιInv (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) (i : ι) :
    SmoothMap (openSubmanifold (D.Glued hcover) (D.W hcover i)) (D.Y i) where
  toFun y := Classical.choose y.2
  smooth := fun y => by
    let _ := D.Ytop
    let _ := D.Ychart
    let _ := D.Ysmooth
    let _ := D.instTopGluedCar
    let _ := D.instChartedGluedCar
    let _ := D.instIsManifoldGluedCar
    let a : D.Ycar i := Classical.choose y.2
    have ha : D.ιMap i a = y.1 := Classical.choose_spec y.2
    let e : OpenPartialHomeomorph (D.Ycar i) (E n) := chartAt (E n) a
    have hWne : Nonempty (D.W hcover i) := ⟨y⟩
    let eW : OpenPartialHomeomorph (D.W hcover i) (E n) :=
      (D.gluedChart i e).subtypeRestr hWne
    have hge_atlas : D.gluedChart i e ∈ atlas (E n) D.GluedCar :=
      ⟨i, e, chart_mem_atlas _ a, rfl⟩
    have heW_max : eW ∈ IsManifold.maximalAtlas (I n) ⊤ (D.W hcover i) :=
      (contDiffGroupoid ⊤ (I n)).subtypeRestr_mem_maximalAtlas hge_atlas hWne
    have he_max : e ∈ IsManifold.maximalAtlas (I n) ⊤ (D.Ycar i) :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas _ a)
    have ha_src : a ∈ e.source := mem_chart_source _ a
    have hy_src : (y : D.W hcover i) ∈ eW.source := by
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact ⟨a, ha_src, ha⟩
    change ContMDiffAt (I n) (I n) ⊤ (fun z : D.W hcover i => Classical.choose z.2) y
    rw [contMDiffAt_iff_of_mem_maximalAtlas heW_max he_max hy_src ha_src]
    have hcont : ContinuousAt (fun z : D.W hcover i => Classical.choose z.2) y := by
      have hcontAll : Continuous (fun z : D.W hcover i => Classical.choose z.2) := by
        rw [continuous_def]
        intro s hs
        rw [isOpen_induced_iff]
        refine ⟨D.ιMap i '' s, D.ιMap_isOpenMap i s hs, ?_⟩
        ext z
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨a', ha's, ha'eq⟩
          have heq' : Classical.choose z.2 = a' :=
            D.ιMap_injective i ((Classical.choose_spec z.2).trans ha'eq.symm)
          rwa [heq']
        · intro hz
          exact ⟨Classical.choose z.2, hz, Classical.choose_spec z.2⟩
      exact hcontAll.continuousAt
    refine ⟨hcont, ?_⟩
    have hval : (eW.extend (I n)) y = e a := by
      change (D.gluedChart i e) y.1 = e a
      unfold GluingData.gluedChart
      rw [← ha, transportChart_apply (D.ιMap_isOpenEmbedding i) e ha_src]
    rw [hval, modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
    have heq : (↑(e.extend (I n)) ∘ (fun z : D.W hcover i => Classical.choose z.2) ∘ ↑(eW.extend (I n)).symm) =ᶠ[nhds (e a)]
        _root_.id := by
      filter_upwards [e.open_target.mem_nhds (e.map_source ha_src)] with z hz
      have hmem_s : (⟨D.ιMap i (e.symm z), e.symm z, rfl⟩ : D.W hcover i) ∈ eW.source := by
        rw [OpenPartialHomeomorph.subtypeRestr_source]
        exact ⟨e.symm z, e.map_target hz, rfl⟩
      have heW_app : eW ⟨D.ιMap i (e.symm z), e.symm z, rfl⟩ = z := by
        change (D.gluedChart i e) (D.ιMap i (e.symm z)) = z
        unfold GluingData.gluedChart
        rw [transportChart_apply (D.ιMap_isOpenEmbedding i) e (e.map_target hz), e.right_inv hz]
      have hsymm_val : (eW.symm z).1 = D.ιMap i (e.symm z) := by
        have hleft := eW.left_inv hmem_s
        rw [heW_app] at hleft
        exact congr_arg Subtype.val hleft
      have hch : Classical.choose (eW.symm z).2 = e.symm z :=
        D.ιMap_injective i ((Classical.choose_spec (eW.symm z).2).trans hsymm_val)
      change e (Classical.choose (eW.symm z).2) = z
      rw [hch, e.right_inv hz]
    exact contDiffAt_id.congr_of_eventuallyEq heq

private lemma ιInv_comp_ιSmooth (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) (i : ι) :
    (D.ιInv hcover i).comp (codRestrictOpen (D.ιSmooth hcover i) (D.W hcover i) (fun y => ⟨y, rfl⟩)) =
      SmoothMap.id (D.Y i) :=
  smoothMap_ext fun y => D.ιMap_injective i (Classical.choose_spec (show D.ιMap i y ∈ D.W hcover i from ⟨y, rfl⟩))

private lemma ιSmooth_comp_ιInv (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) (i : ι) :
    (D.ιSmooth hcover i).comp (D.ιInv hcover i) =
      SmoothMap.openInclusion (D.Glued hcover) (D.W hcover i) :=
  smoothMap_ext fun y => Classical.choose_spec y.2

private lemma glue_global_section (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) :
    ∃! sY : F.obj (D.Glued hcover),
      ∀ i, F.map (SmoothMap.openInclusion (D.Glued hcover) (D.W hcover i)) sY =
        F.map (D.ιInv hcover i) (D.s i) := by
  refine F.isSheaf (D.Glued hcover) ι (D.W hcover) (D.W_cover hcover)
    (fun i => F.map (D.ιInv hcover i) (D.s i)) (fun i j => ?_)
  rw [← F.map_comp, ← F.map_comp]
  let inclI := SmoothMap.openInclusionLe (D.Glued hcover) (inf_le_left : D.W hcover i ⊓ D.W hcover j ≤ D.W hcover i)
  let inclJ := SmoothMap.openInclusionLe (D.Glued hcover) (inf_le_right : D.W hcover i ⊓ D.W hcover j ≤ D.W hcover j)
  let fI : SmoothMap (openSubmanifold (D.Glued hcover) (D.W hcover i ⊓ D.W hcover j))
      (openSubmanifold (D.Y i) (D.V i j)) :=
    codRestrictOpen ((D.ιInv hcover i).comp inclI) (D.V i j) (fun z => by
      have hi : D.ιMap i (Classical.choose z.2.1) = z.1 := Classical.choose_spec z.2.1
      have hj : D.ιMap j (Classical.choose z.2.2) = z.1 := Classical.choose_spec z.2.2
      obtain ⟨hmem, _⟩ := (D.ιMap_eq_iff i j _ _).mp (hi.trans hj.symm)
      exact hmem)
  have h1 : (D.ιInv hcover i).comp inclI = (SmoothMap.openInclusion (D.Y i) (D.V i j)).comp fI :=
    smoothMap_ext fun _ => rfl
  have h2 : (D.ιInv hcover j).comp inclJ = (D.g i j).comp fI := smoothMap_ext fun z => by
    have hi : D.ιMap i (Classical.choose z.2.1) = z.1 := Classical.choose_spec z.2.1
    have hj : D.ιMap j (Classical.choose z.2.2) = z.1 := Classical.choose_spec z.2.2
    obtain ⟨hmem, heq⟩ := (D.ιMap_eq_iff i j _ _).mp (hi.trans hj.symm)
    exact heq.symm
  rw [h1, h2, F.map_comp, F.map_comp, D.g_pullback_s i j]

private def sGlued (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) :
    F.obj (D.Glued hcover) :=
  Classical.choose (D.glue_global_section hcover)

private lemma sGlued_res (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) (i : ι) :
    F.map (SmoothMap.openInclusion (D.Glued hcover) (D.W hcover i)) (D.sGlued hcover) =
      F.map (D.ιInv hcover i) (D.s i) :=
  (Classical.choose_spec (D.glue_global_section hcover)).1 i

private lemma sGlued_pullback_ι (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) (i : ι) :
    F.map (D.ιSmooth hcover i) (D.sGlued hcover) = D.s i := by
  let c : SmoothMap (D.Y i) (openSubmanifold (D.Glued hcover) (D.W hcover i)) :=
    codRestrictOpen (D.ιSmooth hcover i) (D.W hcover i) (fun y => ⟨y, rfl⟩)
  have h1 : D.ιSmooth hcover i = (SmoothMap.openInclusion (D.Glued hcover) (D.W hcover i)).comp c :=
    smoothMap_ext fun _ => rfl
  rw [h1, F.map_comp, D.sGlued_res hcover i, ← F.map_comp, D.ιInv_comp_ιSmooth hcover i, F.map_id]

private def isoGlued (hcover : ⋃ i, (U i : Set X.carrier) = Set.univ) :
    SheafIso F (representableSheaf (D.Glued hcover)) := by
  let Yg := D.Glued hcover
  let invM : SheafMorphism (representableSheaf Yg) F :=
    { app := fun _ h => F.map h (D.sGlued hcover)
      naturality := fun f g => F.map_comp f g (D.sGlued hcover) }
  have huniq_local : ∀ (M : SmoothManifold) (x : F.obj M),
      ∃! h : SmoothMap M Yg, F.map h (D.sGlued hcover) = x := by
    intro M x
    let fX : SmoothMap M X := p.app M x
    let Vm : ι → Opens M.carrier := fun i =>
      ⟨fX.toFun ⁻¹' (U i : Set X.carrier), (U i).isOpen.preimage fX.smooth.continuous⟩
    have hVm_cov : ⋃ i, (Vm i : Set M.carrier) = Set.univ := by
      ext m
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hm : fX.toFun m ∈ ⋃ i, (U i : Set X.carrier) := hcover ▸ Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
      exact ⟨i, hi⟩
    let pairM : ∀ i, (fiberProductSheaf F X p (U i)).obj (openSubmanifold M (Vm i)) := fun i =>
      ⟨(F.map (SmoothMap.openInclusion M (Vm i)) x,
        codRestrictOpen (fX.comp (SmoothMap.openInclusion M (Vm i))) (U i) (fun m => m.2)), by
        rw [p.naturality]
        exact (openInclusion_comp_codRestrictOpen (fX.comp (SmoothMap.openInclusion M (Vm i))) (U i) (fun m => m.2)).symm⟩
    let hLoc : ∀ i, SmoothMap (openSubmanifold M (Vm i)) (D.Y i) := fun i =>
      (D.iso i).hom.app _ (pairM i)
    let hLocG : ∀ i, SmoothMap (openSubmanifold M (Vm i)) Yg := fun i =>
      (D.ιSmooth hcover i).comp (hLoc i)
    have hLoc_pull : ∀ i, F.map (hLoc i) (D.s i) = F.map (SmoothMap.openInclusion M (Vm i)) x := fun i => by
      have h1 : (fiberProductSheaf F X p (U i)).map (hLoc i) (D.univPair i) = pairM i := by
        rw [D.univPair_map i (hLoc i)]
        exact (D.iso i).hom_inv _ _
      exact congr_arg (fun q => q.1.1) h1
    have hLoc_q : ∀ i (m : Vm i), (D.qMap i).toFun ((hLoc i).toFun m) = fX.toFun m.1 := fun i m => by
      have h1 : (fiberProductSheaf F X p (U i)).map (hLoc i) (D.univPair i) = pairM i := by
        rw [D.univPair_map i (hLoc i)]
        exact (D.iso i).hom_inv _ _
      exact congr_arg (fun q => (q.1.2.toFun m).1) h1
    have hcompat : ∀ i j,
        (representableSheaf Yg).map (SmoothMap.openInclusionLe M (inf_le_left : Vm i ⊓ Vm j ≤ Vm i)) (hLocG i) =
        (representableSheaf Yg).map (SmoothMap.openInclusionLe M (inf_le_right : Vm i ⊓ Vm j ≤ Vm j)) (hLocG j) := by
      intro i j
      let inclI := SmoothMap.openInclusionLe M (inf_le_left : Vm i ⊓ Vm j ≤ Vm i)
      let inclJ := SmoothMap.openInclusionLe M (inf_le_right : Vm i ⊓ Vm j ≤ Vm j)
      let fIJ : SmoothMap (openSubmanifold M (Vm i ⊓ Vm j)) (openSubmanifold (D.Y i) (D.V i j)) :=
        codRestrictOpen ((hLoc i).comp inclI) (D.V i j) (fun m => by
          change (D.qMap i).toFun ((hLoc i).toFun ⟨m.1, m.2.1⟩) ∈ U j
          rw [hLoc_q i ⟨m.1, m.2.1⟩]
          exact m.2.2)
      have hpair_eq : (fiberProductSheaf F X p (U j)).map fIJ (D.pairIJ i j) =
          (fiberProductSheaf F X p (U j)).map inclJ (pairM j) := by
        apply Subtype.ext
        apply Prod.ext
        · change F.map fIJ (F.map (SmoothMap.openInclusion (D.Y i) (D.V i j)) (D.s i)) =
            F.map inclJ (F.map (SmoothMap.openInclusion M (Vm j)) x)
          rw [← F.map_comp, ← F.map_comp]
          have h1 : (SmoothMap.openInclusion (D.Y i) (D.V i j)).comp fIJ = (hLoc i).comp inclI :=
            smoothMap_ext fun _ => rfl
          rw [h1, F.map_comp, hLoc_pull i, ← F.map_comp]
          congr 1
        · exact smoothMap_ext fun m => Subtype.ext (hLoc_q i ⟨m.1, m.2.1⟩)
      have hg_eq : (D.g i j).comp fIJ = (hLoc j).comp inclJ := by
        change (representableSheaf (D.Y j)).map fIJ ((D.iso j).hom.app _ (D.pairIJ i j)) =
          (representableSheaf (D.Y j)).map inclJ ((D.iso j).hom.app _ (pairM j))
        rw [← (D.iso j).hom.naturality, ← (D.iso j).hom.naturality, hpair_eq]
      refine smoothMap_ext fun m => ?_
      change D.ιMap i ((hLoc i).toFun ⟨m.1, m.2.1⟩) = D.ιMap j ((hLoc j).toFun ⟨m.1, m.2.2⟩)
      have hmem : (hLoc i).toFun ⟨m.1, m.2.1⟩ ∈ D.V i j := by
        change (D.qMap i).toFun ((hLoc i).toFun ⟨m.1, m.2.1⟩) ∈ U j
        rw [hLoc_q i ⟨m.1, m.2.1⟩]
        exact m.2.2
      exact (D.ιMap_eq_iff i j _ _).mpr ⟨hmem, congr_arg (fun f => f.toFun m) hg_eq⟩
    obtain ⟨h, hh_res, hh_uniq⟩ :=
      (representableSheaf Yg).isSheaf M ι Vm hVm_cov hLocG hcompat
    have hh_pull : F.map h (D.sGlued hcover) = x := by
      have hcompatF : ∀ i j,
          F.map (SmoothMap.openInclusionLe M (inf_le_left : Vm i ⊓ Vm j ≤ Vm i))
            (F.map (SmoothMap.openInclusion M (Vm i)) x) =
          F.map (SmoothMap.openInclusionLe M (inf_le_right : Vm i ⊓ Vm j ≤ Vm j))
            (F.map (SmoothMap.openInclusion M (Vm j)) x) := fun i j => by
        rw [← F.map_comp, ← F.map_comp]
        congr 1
      obtain ⟨_, _, hF_uniq⟩ := F.isSheaf M ι Vm hVm_cov
        (fun i => F.map (SmoothMap.openInclusion M (Vm i)) x) hcompatF
      let hM : SmoothMap M Yg := h
      have h1 : ∀ i, F.map (SmoothMap.openInclusion M (Vm i)) (F.map hM (D.sGlued hcover)) =
          F.map (SmoothMap.openInclusion M (Vm i)) x := fun i => by
        have hres : hM.comp (SmoothMap.openInclusion M (Vm i)) = hLocG i := hh_res i
        rw [← F.map_comp, hres, F.map_comp, D.sGlued_pullback_ι hcover i, hLoc_pull i]
      exact (hF_uniq _ h1).trans (hF_uniq x (fun _ => rfl)).symm
    refine ⟨h, hh_pull, fun h' hh' => ?_⟩
    apply hh_uniq
    intro i
    have hp_h' : ∀ m : Vm i, h'.toFun m.1 ∈ D.W hcover i := fun m => by
      have hp_eq : p.app M (F.map h' (D.sGlued hcover)) = fX := by rw [hh']
      have hproj : D.projX (h'.toFun m.1) = fX.toFun m.1 := by
        let projSmooth : SmoothMap Yg X := ⟨D.projX, by
          intro y
          induction y using Quotient.inductionOn with
          | h a =>
            cases a with | mk j z =>
            let _ := D.instTopGluedCar
            let _ := D.instChartedGluedCar
            have hloc : ContMDiffAt (I n) (I X.dim) ⊤
                (fun w : D.W hcover j => D.projX w.1) ⟨D.ιMap j z, z, rfl⟩ := by
              have hfun : (fun w : D.W hcover j => D.projX w.1) =
                  (D.qMap j).toFun ∘ (D.ιInv hcover j).toFun := funext fun w => by
                have hw : D.ιMap j (Classical.choose w.2) = w.1 := Classical.choose_spec w.2
                rw [← hw]
                rfl
              rw [hfun]
              exact (D.qMap j).smooth.comp (D.ιInv hcover j).smooth _
            exact contMDiffAt_subtype_iff.mp hloc⟩
        have h2 : p.app Yg (D.sGlued hcover) = projSmooth := by
          have hcompatX : ∀ j k,
              (representableSheaf X).map
                (SmoothMap.openInclusionLe Yg (inf_le_left : D.W hcover j ⊓ D.W hcover k ≤ D.W hcover j))
                (p.app (openSubmanifold Yg (D.W hcover j)) (F.map (D.ιInv hcover j) (D.s j))) =
              (representableSheaf X).map
                (SmoothMap.openInclusionLe Yg (inf_le_right : D.W hcover j ⊓ D.W hcover k ≤ D.W hcover k))
                (p.app (openSubmanifold Yg (D.W hcover k)) (F.map (D.ιInv hcover k) (D.s k))) := fun j k => by
            rw [← p.naturality, ← p.naturality, ← D.sGlued_res hcover j, ← D.sGlued_res hcover k,
              ← F.map_comp, ← F.map_comp]
            congr 1
          obtain ⟨_, _, hX_uniq⟩ := (representableSheaf X).isSheaf Yg ι (D.W hcover) (D.W_cover hcover)
            (fun j => p.app (openSubmanifold Yg (D.W hcover j)) (F.map (D.ιInv hcover j) (D.s j)))
            hcompatX
          have ha : ∀ j, (representableSheaf X).map (SmoothMap.openInclusion Yg (D.W hcover j))
              (p.app Yg (D.sGlued hcover)) =
              p.app (openSubmanifold Yg (D.W hcover j)) (F.map (D.ιInv hcover j) (D.s j)) := fun j => by
            rw [← p.naturality, D.sGlued_res hcover j]
          have hb : ∀ j, (representableSheaf X).map (SmoothMap.openInclusion Yg (D.W hcover j))
              projSmooth =
              p.app (openSubmanifold Yg (D.W hcover j)) (F.map (D.ιInv hcover j) (D.s j)) := fun j => by
            rw [p.naturality, D.p_s j]
            refine smoothMap_ext fun w => ?_
            have hw : D.ιMap j (Classical.choose w.2) = w.1 := Classical.choose_spec w.2
            exact congr_arg D.projX hw.symm
          exact (hX_uniq _ ha).trans (hX_uniq _ hb).symm
        rw [p.naturality, h2] at hp_eq
        exact congr_arg (fun f => f.toFun m.1) hp_eq
      have hm_in : D.projX (h'.toFun m.1) ∈ U i := by rw [hproj]; exact m.2
      generalize hy : h'.toFun m.1 = y at hm_in ⊢
      induction y using Quotient.inductionOn with
      | h a =>
        cases a with | mk j z =>
        exact ⟨(D.g j i).toFun ⟨z, hm_in⟩, ((D.ιMap_eq_iff j i z _).mpr ⟨hm_in, rfl⟩).symm⟩
    let h'W : SmoothMap (openSubmanifold M (Vm i)) (openSubmanifold Yg (D.W hcover i)) :=
      codRestrictOpen (h'.comp (SmoothMap.openInclusion M (Vm i))) (D.W hcover i) hp_h'
    let h'Y : SmoothMap (openSubmanifold M (Vm i)) (D.Y i) := (D.ιInv hcover i).comp h'W
    have h'Y_eq : h'Y = hLoc i := by
      have hpair' : (fiberProductSheaf F X p (U i)).map h'Y (D.univPair i) = pairM i := by
        apply Subtype.ext
        apply Prod.ext
        · change F.map h'Y (D.s i) = F.map (SmoothMap.openInclusion M (Vm i)) x
          have hcomp : (D.ιSmooth hcover i).comp h'Y = h'.comp (SmoothMap.openInclusion M (Vm i)) := by
            change (D.ιSmooth hcover i).comp ((D.ιInv hcover i).comp h'W) = _
            have hassoc : (D.ιSmooth hcover i).comp ((D.ιInv hcover i).comp h'W) =
                ((D.ιSmooth hcover i).comp (D.ιInv hcover i)).comp h'W := smoothMap_ext fun _ => rfl
            rw [hassoc, D.ιSmooth_comp_ιInv hcover i]
            exact openInclusion_comp_codRestrictOpen _ _ _
          rw [← D.sGlued_pullback_ι hcover i, ← F.map_comp, hcomp, F.map_comp, hh']
        · refine smoothMap_ext fun m => Subtype.ext ?_
          have hcomp : (D.ιSmooth hcover i).comp h'Y = h'.comp (SmoothMap.openInclusion M (Vm i)) :=
            smoothMap_ext fun z => Classical.choose_spec (hp_h' z)
          have h3 : p.app (openSubmanifold M (Vm i)) (F.map (SmoothMap.openInclusion M (Vm i)) x) =
              (D.qMap i).comp h'Y := by
            rw [← hh', ← F.map_comp, ← hcomp, F.map_comp, D.sGlued_pullback_ι hcover i,
              p.naturality, D.p_s i]
            rfl
          rw [p.naturality] at h3
          exact (congr_arg (fun f => f.toFun m) h3).symm
      have h1 : (D.iso i).inv.app (openSubmanifold M (Vm i)) h'Y = pairM i :=
        (D.univPair_map i h'Y).symm.trans hpair'
      exact ((D.iso i).inv_hom _ h'Y).symm.trans (congr_arg ((D.iso i).hom.app _) h1)
    refine smoothMap_ext fun m => ?_
    change h'.toFun m.1 = D.ιMap i ((hLoc i).toFun m)
    rw [← h'Y_eq]
    exact (Classical.choose_spec (hp_h' m)).symm
  let homM : SheafMorphism F (representableSheaf Yg) :=
    { app := fun M x => Classical.choose (huniq_local M x)
      naturality := fun {M N} f x => by
        have hx : F.map (Classical.choose (huniq_local N x)) (D.sGlued hcover) = x :=
          (Classical.choose_spec (huniq_local N x)).1
        have hcomp : F.map ((Classical.choose (huniq_local N x)).comp f) (D.sGlued hcover) = F.map f x := by
          rw [F.map_comp, hx]
        exact ((Classical.choose_spec (huniq_local M (F.map f x))).2 _ hcomp).symm }
  exact
    { hom := homM
      inv := invM
      hom_inv := fun M x => (Classical.choose_spec (huniq_local M x)).1
      inv_hom := fun M h => ((Classical.choose_spec (huniq_local M (F.map h (D.sGlued hcover)))).2 h rfl).symm }

end GluingData

private lemma main_proof :
    ∀ (F : ManifoldSheaf) (X : SmoothManifold)
      (p : SheafMorphism F (representableSheaf X))
      (ι : Type) (U : ι → Opens X.carrier),
      (⋃ i, (U i : Set X.carrier) = Set.univ) →
      ∀ (n : ℕ),
      (∀ i, ∃ Y : SmoothManifold, Y.dim = n ∧
        Nonempty (SheafIso (fiberProductSheaf F X p (U i)) (representableSheaf Y))) →
      ∃ Y : SmoothManifold, Y.dim = n ∧ Nonempty (SheafIso F (representableSheaf Y)) := by
  intro F X p ι U hcover n hrep
  have hrep' : ∀ i : ι, ∃ (M : Type) (t : TopologicalSpace M) (ht2 : @T2Space M t)
      (hsc : @SecondCountableTopology M t) (hc : @ChartedSpace (E n) _ M t)
      (hs : @IsManifold ℝ _ (E n) _ _ (E n) _ (I n) ⊤ M t hc),
      Nonempty (SheafIso (fiberProductSheaf F X p (U i))
        (representableSheaf ⟨n, M, t, ht2, hsc, hc, hs⟩)) := fun i => by
    obtain ⟨Yi, hdim, hiso⟩ := hrep i
    cases Yi with
    | mk d car top t2 sc ch sm =>
      dsimp at hdim
      subst hdim
      exact ⟨car, top, t2, sc, ch, sm, hiso⟩
  choose Ycar Ytop Yt2 Ysc Ychart Ysmooth hiso using hrep'
  let D : GluingData F X p ι U n :=
    { Ycar := Ycar
      Ytop := Ytop
      Yt2 := Yt2
      Ysc := Ysc
      Ychart := Ychart
      Ysmooth := Ysmooth
      iso := fun i => Classical.choice (hiso i) }
  exact ⟨D.Glued hcover, rfl, ⟨D.isoGlued hcover⟩⟩

end

end Mo319913Proof

theorem OMA.solution : type_of% @OMA.S_mo_319913.main :=
  Mo319913Proof.main_proof
