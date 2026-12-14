import OMAStatements.S_mo_306953

/-
Crux. For every nX nY nG : ℕ, every Hausdorff second-countable smooth real
manifold X, Y, G modeled on EuclideanModel nX, nY, nG respectively, every
projection π : X → Y, every Bundle.Trivialization G π whose maps on source
and target are smooth, every pair of Borel measures μX and μY with
HasSmoothPositiveDensity, every measurable S ⊆ e.baseSet, and every
measurable K ⊆ G with nonempty interior, the set e.symm '' (S ×ˢ K)
is μX-null if and only if S is μY-null.
-/

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace OMA
namespace PrincipalL2

open S_mo_306953

private theorem null_of_local {A : Type*} [TopologicalSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] (μ : Measure A) {s : Set A}
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, μ (s ∩ U) = 0) : μ s = 0 := by
  classical
  choose U hU hz using h
  obtain ⟨t, ht, hcov⟩ :=
    (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover' U hU
  have hle : s ⊆ ⋃ x ∈ t, s ∩ U x x.2 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨y, hy, hx, hxy⟩
  exact measure_mono_null hle ((measure_biUnion_null_iff ht).mpr fun x _ => hz x x.2)

private theorem chart_aemeasurable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (e : OpenPartialHomeomorph A B) (μ : Measure A) :
    AEMeasurable e (μ.restrict e.source) :=
  aemeasurable_restrict_of_measurable_subtype e.open_source.measurableSet
    (continuousOn_iff_continuous_domRestrict.mp e.continuousOn).measurable

private theorem chart_image_measurable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (e : OpenPartialHomeomorph A B) {s : Set A} (hs : MeasurableSet s) (hsub : s ⊆ e.source) :
    MeasurableSet (e '' s) := by
  rw [e.image_eq_target_inter_inv_preimage hsub]
  have hmeas := (continuousOn_iff_continuous_domRestrict.mp e.symm.continuousOn).measurable hs
  convert (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image' hmeas using 1
  ext z
  simp [Set.MapsTo, and_comm]

private theorem map_chart_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (e : OpenPartialHomeomorph A B) (μ : Measure A) {s : Set A}
    (hs : MeasurableSet s) (hsub : s ⊆ e.source) :
    (Measure.map e (μ.restrict e.source)) (e '' s) = μ s := by
  rw [Measure.map_apply_of_aemeasurable (chart_aemeasurable e μ) (chart_image_measurable e hs hsub)]
  rw [Measure.restrict_apply' e.open_source.measurableSet]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨y, hy, hxy⟩, hx⟩
    exact (e.injOn (hsub hy) hx hxy) ▸ hy
  · exact fun hx => ⟨mem_image_of_mem e hx, hsub hx⟩

private theorem density_chart_null {n : ℕ} {A : Type*} [TopologicalSpace A]
    [ChartedSpace (EuclideanModel n) A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure A} (hμ : HasSmoothPositiveDensity (n := n) μ) (x : A) {s : Set A}
    (hs : MeasurableSet s) (hsub : s ⊆ (chartAt (EuclideanModel n) x).source) :
    μ s = 0 ↔ volume (chartAt (EuclideanModel n) x '' s) = 0 := by
  let e := chartAt (EuclideanModel n) x
  obtain ⟨d, hd, hp, hm⟩ := hμ x
  have hdmeas : AEMeasurable (fun z => ENNReal.ofReal (d z)) (volume.restrict e.target) :=
    aemeasurable_restrict_of_measurable_subtype e.open_target.measurableSet
      (continuousOn_iff_continuous_domRestrict.mp
        (ENNReal.continuous_ofReal.comp_continuousOn hd.continuousOn)).measurable
  have hpos : ∀ᵐ z ∂volume.restrict e.target, 0 < ENNReal.ofReal (d z) :=
    (ae_restrict_mem e.open_target.measurableSet).mono fun z hz =>
      ENNReal.ofReal_pos.mpr (hp z hz)
  have heq : (volume.restrict e.target).withDensity (fun z => ENNReal.ofReal (d z)) ≪
      volume.restrict e.target :=
    withDensity_absolutelyContinuous _ _
  have hev : volume.restrict e.target ≪
      (volume.restrict e.target).withDensity (fun z => ENNReal.ofReal (d z)) :=
    withDensity_absolutelyContinuous' hdmeas (by simpa [pos_iff_ne_zero] using hpos)
  have hS : MeasurableSet (e '' s) := chart_image_measurable e hs hsub
  have hst : e '' s ⊆ e.target := image_subset_iff.mpr fun _ hz => e.map_source (hsub hz)
  change Measure.map e (μ.restrict e.source) = _ at hm
  change μ s = 0 ↔ volume (e '' s) = 0
  rw [← map_chart_image e μ hs hsub, hm]
  exact ⟨fun h => Measure.restrict_eq_self _ hst ▸ hev h,
    fun h => heq (by rwa [Measure.restrict_eq_self _ hst])⟩

private theorem density_finite_compacts {n : ℕ} {A : Type*} [TopologicalSpace A]
    [ChartedSpace (EuclideanModel n) A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure A} (hμ : HasSmoothPositiveDensity (n := n) μ) : IsFiniteMeasureOnCompacts μ := by
  haveI : IsLocallyFiniteMeasure μ := ⟨fun x => by
    let e := chartAt (EuclideanModel n) x
    have hx : x ∈ e.source := mem_chart_source _ _
    obtain ⟨K, hK, hxK, hKt⟩ := exists_compact_subset e.open_target (e.map_source hx)
    let S := e.symm '' K
    have hs : S ⊆ e.source := image_subset_iff.mpr fun _ hz => e.map_target (hKt hz)
    have hS : MeasurableSet S := chart_image_measurable e.symm hK.isClosed.measurableSet hKt
    have hSn : S ∈ 𝓝 x := by
      apply mem_of_superset
        ((e.isOpen_inter_preimage isOpen_interior).mem_nhds (show x ∈ e.source ∩ e ⁻¹' interior K from ⟨hx, hxK⟩))
      rintro z ⟨hz, hzK⟩
      exact ⟨e z, interior_subset hzK, e.left_inv hz⟩
    refine ⟨S, hSn, ?_⟩
    obtain ⟨d, hd, _, hm⟩ := hμ x
    change Measure.map e (μ.restrict e.source) = _ at hm
    have hb := hK.bddAbove_image (hd.continuousOn.mono hKt)
    obtain ⟨M, hM⟩ := hb
    rw [← map_chart_image e μ hS hs, hm]
    have heK : e '' S = K := e.symm.toPartialEquiv.symm_image_image_of_subset_source hKt
    rw [heK, withDensity_apply _ hK.isClosed.measurableSet]
    calc
      (∫⁻ z in K, ENNReal.ofReal (d z) ∂volume.restrict e.target)
        ≤ ∫⁻ _ in K, ENNReal.ofReal M ∂volume.restrict e.target := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz
          exact ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem d hz))
      _ < (⊤ : ℝ≥0∞) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Measure.restrict_eq_self _ hKt]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top⟩
  infer_instance

private theorem volume_null_image_of_smooth {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    [MeasureSpace F] [BorelSpace F] [IsAddHaarMeasure (volume : Measure F)]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : E → F} {U s : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hs : s ⊆ U) (hz : volume s = 0) : volume (f '' s) = 0 := by
  let μ : Measure E := μH[Module.finrank ℝ E]
  let ν : Measure F := μH[Module.finrank ℝ F]
  have hz' : μ s = 0 := (absolutelyContinuous_isAddHaarMeasure μ volume) hz
  apply (absolutelyContinuous_isAddHaarMeasure volume ν)
  choose K T hT hLip using fun x : s =>
    ((hf x (hs x.2)).contDiffAt (hU.mem_nhds (hs x.2))).exists_lipschitzOnWith
  obtain ⟨t, ht, hc⟩ :=
    (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover'
      (fun x hx => T ⟨x, hx⟩) (fun x hx => hT ⟨x, hx⟩)
  have hcov : f '' s ⊆ ⋃ x ∈ t, f '' (s ∩ T x) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc hx)
    exact mem_iUnion₂.mpr ⟨y, hy, mem_image_of_mem f ⟨hx, hxy⟩⟩
  refine measure_mono_null hcov ((measure_biUnion_null_iff ht).mpr fun x _ => ?_)
  have hh := (hLip x).mono (inter_subset_right : s ∩ T x ⊆ T x)
  have hb := hh.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (by positivity)
  rw [show (μH[(Module.finrank ℝ E : ℝ)] : Measure F) = ν by simp [ν, hdim]] at hb
  have hz'' : μ (s ∩ T x) = 0 := measure_mono_null inter_subset_left hz'
  change μH[(Module.finrank ℝ E : ℝ)] (s ∩ T x) = 0 at hz''
  rw [hz'', mul_zero] at hb
  exact le_antisymm hb zero_le

private theorem smoothPartial_dim {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : OpenPartialHomeomorph E F) (he : e.source.Nonempty)
    (hf : ContDiffOn ℝ 1 e e.source) (hg : ContDiffOn ℝ 1 e.symm e.target) :
    Module.finrank ℝ E = Module.finrank ℝ F := by
  obtain ⟨x, hx⟩ := he
  have hy := e.map_source hx
  let y := e x
  have hxy : e.symm y = x := e.left_inv hx
  have hdx := ((hf x hx).contDiffAt (e.open_source.mem_nhds hx)).differentiableAt one_ne_zero
  have hdy := ((hg y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt one_ne_zero
  have hleft : (e.symm : F → E) ∘ (e : E → F) =ᶠ[𝓝 x] id :=
    Filter.Eventually.mono (e.open_source.mem_nhds hx) fun z hz => e.left_inv hz
  have hright : (e : E → F) ∘ (e.symm : F → E) =ᶠ[𝓝 y] id :=
    Filter.Eventually.mono (e.open_target.mem_nhds hy) fun z hz => e.right_inv hz
  have h₁ : (fderiv ℝ e.symm y).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E := by
    calc
      _ = fderiv ℝ ((e.symm : F → E) ∘ (e : E → F)) x := (fderiv_comp x hdy hdx).symm
      _ = _ := hleft.fderiv_eq.trans (fderiv_id (𝕜 := ℝ))
  have h₂ : (fderiv ℝ e x).comp (fderiv ℝ e.symm y) = ContinuousLinearMap.id ℝ F := by
    have hdx' : DifferentiableAt ℝ e (e.symm y) := hxy ▸ hdx
    calc
      _ = (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y) := by rw [hxy]
      _ = fderiv ℝ ((e : E → F) ∘ (e.symm : F → E)) y := (fderiv_comp y hdx' hdy).symm
      _ = _ := hright.fderiv_eq.trans (fderiv_id (𝕜 := ℝ))
  let L : E ≃ₗ[ℝ] F := LinearEquiv.ofLinear (fderiv ℝ e x).toLinearMap
    (fderiv ℝ e.symm y).toLinearMap
    (congrArg ContinuousLinearMap.toLinearMap h₂)
    (congrArg ContinuousLinearMap.toLinearMap h₁)
  exact L.finrank_eq

private theorem smoothPartial_null {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    [MeasureSpace F] [BorelSpace F] [IsAddHaarMeasure (volume : Measure F)]
    (e : OpenPartialHomeomorph E F)
    (hf : ContDiffOn ℝ 1 e e.source) (hg : ContDiffOn ℝ 1 e.symm e.target)
    {s : Set E} (hs : s ⊆ e.source) :
    volume s = 0 ↔ volume (e '' s) = 0 := by
  by_cases h : e.source.Nonempty
  · have hd := smoothPartial_dim e h hf hg
    constructor
    · exact volume_null_image_of_smooth hd e.open_source hf hs
    · intro hz
      have H := volume_null_image_of_smooth hd.symm e.open_target hg
        (image_subset_iff.mpr fun _ hz => e.map_source (hs hz)) hz
      have hI : e.symm '' (e '' s) = s :=
        e.toPartialEquiv.symm_image_image_of_subset_source hs
      rwa [show e.symm '' (fun x => e x) '' s = _ from hI] at H
  · have hempty : s = ∅ := not_nonempty_iff_eq_empty.mp (fun hn => h (hn.mono hs))
    simp [hempty]

private theorem chart_transition_null {nx ny ng : ℕ} {X Y G : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace G]
    [ChartedSpace (EuclideanModel nx) X] [ChartedSpace (EuclideanModel ny) Y]
    [ChartedSpace (EuclideanModel ng) G]
    [IsManifold 𝓘(ℝ, EuclideanModel nx) ∞ X]
    [IsManifold 𝓘(ℝ, EuclideanModel ny) ∞ Y]
    [IsManifold 𝓘(ℝ, EuclideanModel ng) ∞ G]
    [MeasurableSpace X] [BorelSpace X]
    (e : OpenPartialHomeomorph X (Y × G))
    (he : ContMDiffOn 𝓘(ℝ, EuclideanModel nx)
      (𝓘(ℝ, EuclideanModel ny).prod 𝓘(ℝ, EuclideanModel ng)) ∞ e e.source)
    (hev : ContMDiffOn (𝓘(ℝ, EuclideanModel ny).prod 𝓘(ℝ, EuclideanModel ng))
      𝓘(ℝ, EuclideanModel nx) ∞ e.symm e.target)
    {μ : Measure X} (hμ : HasSmoothPositiveDensity (n := nx) μ)
    (x : X) (p : Y × G) {S : Set X} (hS : MeasurableSet S)
    (hsub : S ⊆ (chartAt (EuclideanModel nx) x).source ∩
      (e.trans (chartAt (ModelProd (EuclideanModel ny) (EuclideanModel ng)) p)).source) :
    μ S = 0 ↔ (volume : Measure (EuclideanModel ny × EuclideanModel ng)) ((chartAt (ModelProd (EuclideanModel ny) (EuclideanModel ng)) p : Y × G → EuclideanModel ny × EuclideanModel ng) '' (e '' S)) = 0 := by
  let a := chartAt (EuclideanModel nx) x
  let b : OpenPartialHomeomorph (Y × G) (EuclideanModel ny × EuclideanModel ng) :=
    chartAt (ModelProd (EuclideanModel ny) (EuclideanModel ng)) p
  let c := a.symm.trans (e.trans b)
  let D := a.source ∩ (e.trans b).source
  let D' := b.source ∩ (e.symm.trans a).source
  have hc : c.source = a '' D := by
    rw [OpenPartialHomeomorph.trans_source'']
    rfl
  have hcs : c.symm = b.symm.trans (e.symm.trans a) := by
    simp only [c, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc]
  have hct : c.target = b '' D' := by
    change c.symm.source = _
    rw [hcs, OpenPartialHomeomorph.trans_source'']
    rfl
  have hD : D ⊆ e.source := fun _ hx => hx.2.1
  have hD' : D' ⊆ e.target := fun _ hx => hx.2.1
  have hmap : MapsTo e D b.source := fun _ hx => hx.2.2
  have hmap' : MapsTo e.symm D' a.source := fun _ hx => hx.2.2
  have hle : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact ENat.LEInfty.out
  have hmapid : (Prod.map id id : EuclideanModel ny × EuclideanModel ng → _) = id :=
    funext fun p => by cases p; rfl
  have hc₁ : ContDiffOn ℝ 1 c c.source := by
    have H := (contMDiffOn_iff_of_subset_source (I := 𝓘(ℝ, EuclideanModel nx))
      (I' := (𝓘(ℝ, EuclideanModel ny)).prod 𝓘(ℝ, EuclideanModel ng)) (x := x) (y := p)
      (show D ⊆ a.source from inter_subset_left) hmap).mp (he.mono hD)
    rw [hc]
    change ContDiffOn ℝ 1 ((b : Y × G → EuclideanModel ny × EuclideanModel ng) ∘ e ∘ a.symm) (a '' D)
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, modelWithCorners_prod_coe, modelWithCorners_prod_coe_symm,
      hmapid, Function.id_comp, Function.comp_id] using H.2.of_le hle
  have hc₂ : ContDiffOn ℝ 1 c.symm c.target := by
    have H := (contMDiffOn_iff_of_subset_source
      (I := (𝓘(ℝ, EuclideanModel ny)).prod 𝓘(ℝ, EuclideanModel ng))
      (I' := 𝓘(ℝ, EuclideanModel nx)) (x := p) (y := x)
      (show D' ⊆ b.source from inter_subset_left) hmap').mp (hev.mono hD')
    rw [hcs, hct]
    change ContDiffOn ℝ 1 ((a : X → EuclideanModel nx) ∘ e.symm ∘ b.symm) (b '' D')
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, modelWithCorners_prod_coe, modelWithCorners_prod_coe_symm,
      hmapid, Function.id_comp, Function.comp_id] using H.2.of_le hle
  have haS : a '' S ⊆ c.source := hc.symm ▸ image_mono hsub
  have himage : c '' (a '' S) = b '' (e '' S) := by
    ext z
    constructor
    · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨e w, ⟨w, hw, rfl⟩, ?_⟩
      change b (e w) = b (e (a.symm (a w)))
      rw [a.left_inv (hsub hw).1]
    · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨a w, ⟨w, hw, rfl⟩, ?_⟩
      change b (e (a.symm (a w))) = b (e w)
      rw [a.left_inv (hsub hw).1]
  letI : IsAddHaarMeasure (volume : Measure (EuclideanModel ny × EuclideanModel ng)) := by
    rw [volume_eq_prod]
    exact { toIsFiniteMeasureOnCompacts := inferInstance
            toIsAddLeftInvariant := inferInstance
            toIsOpenPosMeasure := inferInstance }
  exact (density_chart_null hμ x hS (hsub.trans inter_subset_left)).trans
    ((smoothPartial_null c hc₁ hc₂ haS).trans (by rw [himage]))

private theorem bundle_rectangle_null {nx ny ng : ℕ} {X Y G : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace G]
    [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology G]
    [ChartedSpace (EuclideanModel nx) X] [ChartedSpace (EuclideanModel ny) Y]
    [ChartedSpace (EuclideanModel ng) G]
    [IsManifold 𝓘(ℝ, EuclideanModel nx) ∞ X]
    [IsManifold 𝓘(ℝ, EuclideanModel ny) ∞ Y]
    [IsManifold 𝓘(ℝ, EuclideanModel ng) ∞ G]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G]
    [BorelSpace X] [BorelSpace Y] [BorelSpace G]
    (e : OpenPartialHomeomorph X (Y × G))
    (he : ContMDiffOn 𝓘(ℝ, EuclideanModel nx)
      (𝓘(ℝ, EuclideanModel ny).prod 𝓘(ℝ, EuclideanModel ng)) ∞ e e.source)
    (hev : ContMDiffOn (𝓘(ℝ, EuclideanModel ny).prod 𝓘(ℝ, EuclideanModel ng))
      𝓘(ℝ, EuclideanModel nx) ∞ e.symm e.target)
    {μX : Measure X} {μY : Measure Y}
    (hX : HasSmoothPositiveDensity (n := nx) μX) (hY : HasSmoothPositiveDensity (n := ny) μY)
    {S : Set Y} {K : Set G} (hS : MeasurableSet S) (hK : MeasurableSet K)
    (hint : (interior K).Nonempty) (hrect : S ×ˢ K ⊆ e.target) :
    μX (e.symm '' (S ×ˢ K)) = 0 ↔ μY S = 0 := by
  let T := e.symm '' (S ×ˢ K)
  have hTm : MeasurableSet T := chart_image_measurable e.symm (hS.prod hK) hrect
  have hTs : T ⊆ e.source := image_subset_iff.mpr fun q hq => e.map_target (hrect hq)
  have hTimage : e '' T = S ×ˢ K := e.symm.toPartialEquiv.symm_image_image_of_subset_source hrect
  have hprod : ∀ (p : Y × G) (A : Set Y) (B : Set G),
      (chartAt (ModelProd (EuclideanModel ny) (EuclideanModel ng)) p : Y × G → EuclideanModel ny × EuclideanModel ng) '' (A ×ˢ B) =
      (chartAt (EuclideanModel ny) p.1 '' A) ×ˢ (chartAt (EuclideanModel ng) p.2 '' B) := by
    intro p A B
    exact Set.prodMap_image_prod _ _ _ _
  constructor
  · intro hnull
    obtain ⟨g, hg⟩ := hint
    apply null_of_local μY
    intro y hy
    let p : Y × G := (y, g)
    have hp : p ∈ e.target := hrect ⟨hy, interior_subset hg⟩
    let x := e.symm p
    let a := chartAt (EuclideanModel nx) x
    let b := chartAt (ModelProd (EuclideanModel ny) (EuclideanModel ng)) p
    let D := a.source ∩ (e.trans b).source
    have hxD : x ∈ D :=
      ⟨mem_chart_source _ _, e.map_target hp, by
        change e (e.symm p) ∈ b.source
        rw [e.right_inv hp]
        exact mem_chart_source (ModelProd (EuclideanModel ny) (EuclideanModel ng)) p⟩
    have hDsub : D ⊆ e.source := fun _ hz => hz.2.1
    have hDopen : IsOpen D := a.open_source.inter (e.trans b).open_source
    have hpD : p ∈ e '' D := ⟨x, hxD, e.right_inv hp⟩
    have hopen : IsOpen ((e '' D) ∩ (univ ×ˢ interior K)) :=
      (e.isOpen_image_of_subset_source hDopen hDsub).inter (isOpen_univ.prod isOpen_interior)
    obtain ⟨A, B, hAo, hBo, hyA, hgB, hAB⟩ :=
      isOpen_prod_iff.mp hopen y g ⟨hpD, mem_univ _, hg⟩
    have hBsub : B ⊆ K := fun z hz => interior_subset (hAB (show (y,z) ∈ A ×ˢ B from ⟨hyA,hz⟩)).2.2
    have hAr : A ⊆ (chartAt (EuclideanModel ny) y).source := fun z hz => by
      obtain ⟨w, hw, hwz⟩ := (hAB (show (z,g) ∈ A ×ˢ B from ⟨hz,hgB⟩)).1
      have H : e w ∈ b.source := hw.2.2
      exact (hwz ▸ H).1
    have hBr : B ⊆ (chartAt (EuclideanModel ng) g).source := fun z hz => by
      obtain ⟨w, hw, hwz⟩ := (hAB (show (y,z) ∈ A ×ˢ B from ⟨hyA,hz⟩)).1
      have H : e w ∈ b.source := hw.2.2
      exact (hwz ▸ H).2
    let R := (S ∩ A) ×ˢ B
    let W := e.symm '' R
    have hRT : R ⊆ S ×ˢ K := fun _ hz => ⟨hz.1.1, hBsub hz.2⟩
    have hRm : MeasurableSet R := (hS.inter hAo.measurableSet).prod hBo.measurableSet
    have hWD : W ⊆ D := by
      rintro z ⟨q, hq, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (hAB (show q ∈ A ×ˢ B from ⟨hq.1.2,hq.2⟩)).1
      simpa only [e.left_inv (hDsub hw)] using hw
    have hWm : MeasurableSet W := chart_image_measurable e.symm hRm (hRT.trans hrect)
    have hWz : μX W = 0 := measure_mono_null (image_mono hRT) hnull
    have hZ := (chart_transition_null e he hev hX x p hWm hWD).mp hWz
    rw [show e '' W = R from e.symm.toPartialEquiv.symm_image_image_of_subset_source
      (hRT.trans hrect), hprod, volume_eq_prod, Measure.prod_prod] at hZ
    have hBpos : (volume : Measure (EuclideanModel ng))
        (chartAt (EuclideanModel ng) g '' B) ≠ 0 :=
      ((chartAt (EuclideanModel ng) g).isOpen_image_of_subset_source hBo hBr).measure_pos volume
        ((show B.Nonempty from ⟨g,hgB⟩).image _) |>.ne'
    exact ⟨A, hAo.mem_nhds hyA, (density_chart_null hY y
      (hS.inter hAo.measurableSet) (inter_subset_right.trans hAr)).mpr
      ((mul_eq_zero.mp hZ).resolve_right hBpos)⟩
  · intro hnull
    apply null_of_local μX
    intro x hx
    let p := e x
    let a := chartAt (EuclideanModel nx) x
    let b := chartAt (ModelProd (EuclideanModel ny) (EuclideanModel ng)) p
    let D := a.source ∩ (e.trans b).source
    have hDo : IsOpen D := a.open_source.inter (e.trans b).open_source
    have hxD : x ∈ D := ⟨mem_chart_source _ _, hTs hx,
      show e x ∈ b.source from mem_chart_source (ModelProd (EuclideanModel ny) (EuclideanModel ng)) p⟩
    refine ⟨D, hDo.mem_nhds hxD, (chart_transition_null e he hev hX x p
      (hTm.inter hDo.measurableSet) inter_subset_right).mpr ?_⟩
    let A := S ∩ (chartAt (EuclideanModel ny) p.1).source
    let B := K ∩ (chartAt (EuclideanModel ng) p.2).source
    have hsub : e '' (T ∩ D) ⊆ A ×ˢ B := by
      rintro z ⟨w, ⟨hwT,hwD⟩, rfl⟩
      have h₁ : e w ∈ S ×ˢ K := hTimage ▸ mem_image_of_mem e hwT
      have h₂ : e w ∈ b.source := hwD.2.2
      exact ⟨⟨h₁.1,h₂.1⟩,⟨h₁.2,h₂.2⟩⟩
    apply measure_mono_null (image_mono hsub)
    rw [hprod, volume_eq_prod, Measure.prod_prod]
    have hAz : volume (chartAt (EuclideanModel ny) p.1 '' A) = 0 :=
      (density_chart_null hY p.1 (hS.inter
        (chartAt (EuclideanModel ny) p.1).open_source.measurableSet) inter_subset_right).mp
        (measure_mono_null inter_subset_left hnull)
    simp [hAz]

private theorem rightHaar_eq_smul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (η μ : Measure G)
    [η.IsMulRightInvariant] [IsFiniteMeasureOnCompacts η]
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] :
    ∃ c : ℝ≥0, η = c • μ := by
  letI : μ.inv.IsHaarMeasure :=
    { toIsMulLeftInvariant := inferInstance
      toIsFiniteMeasureOnCompacts := inferInstance
      toIsOpenPosMeasure := inferInstance }
  let c := haarScalarFactor η.inv μ.inv
  have H : η.inv = c • μ.inv := isMulLeftInvariant_eq_smul _ _
  refine ⟨c, ?_⟩
  calc
    η = η.inv.inv := (Measure.inv_inv _).symm
    _ = (c • μ.inv).inv := congrArg Measure.inv H
    _ = c • μ := by
      rw [Measure.inv_def, Measure.map_smul, ← Measure.inv_def, Measure.inv_inv]

private theorem haar_rect {G Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y]
    (μ : Measure G) [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (ρ : Measure (G × Y))
    (hinv : ∀ g : G, MeasurePreserving (fun p : G × Y => (p.1 * g, p.2)) ρ ρ)
    {t : Set Y} (ht : MeasurableSet t)
    (hfin : ∀ K : Set G, IsCompact K → ρ (K ×ˢ t) < ⊤)
    {K : Set G} (hKm : MeasurableSet K) (hK₀ : μ K ≠ 0) (hK₁ : μ K ≠ ⊤)
    {s : Set G} (hs : MeasurableSet s) :
    ρ (s ×ˢ t) = μ s * (ρ (K ×ˢ t) / μ K) := by
  let η := (ρ.restrict (univ ×ˢ t)).map Prod.fst
  have hη (u : Set G) (hu : MeasurableSet u) : η u = ρ (u ×ˢ t) := by
    rw [Measure.map_apply measurable_fst hu, Measure.restrict_apply' (MeasurableSet.univ.prod ht)]
    congr 1
    ext p
    simp
  letI : IsFiniteMeasureOnCompacts η :=
    ⟨fun u hu => hη u hu.isClosed.measurableSet ▸ hfin u hu⟩
  letI : η.IsMulRightInvariant := ⟨fun g => by
    ext u hu
    rw [Measure.map_apply (measurable_mul_const g) hu,
      hη _ (measurable_mul_const g hu), hη _ hu]
    exact (hinv g).measure_preimage (hu.prod ht).nullMeasurableSet⟩
  obtain ⟨c, hc⟩ := rightHaar_eq_smul η μ
  have hscale (u : Set G) (hu : MeasurableSet u) : ρ (u ×ˢ t) = (c : ℝ≥0∞) * μ u := by
    rw [← hη u hu, hc, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [hscale s hs, hscale K hKm, ENNReal.mul_div_cancel_right hK₀ hK₁, mul_comm]

private theorem invariant_product {G Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y]
    (μ : Measure G) [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] [SigmaFinite μ]
    (ρ : Measure (G × Y))
    (hinv : ∀ g : G, MeasurePreserving (fun p : G × Y => (p.1 * g, p.2)) ρ ρ)
    (B : ℕ → Set Y) (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) (hcov : ⋃ i, B i = univ)
    (hfin : ∀ i (K : Set G), IsCompact K → ρ (K ×ˢ B i) < ⊤)
    {K : Set G} (hK : IsCompact K) (hKi : (interior K).Nonempty) :
    ∃ ν : Measure Y, SigmaFinite ν ∧ ρ = μ.prod ν ∧
      ∀ s : Set Y, MeasurableSet s → (ν s = 0 ↔ ρ (K ×ˢ s) = 0) := by
  have hKm := hK.isClosed.measurableSet
  have hK₀ : μ K ≠ 0 := ((isOpen_interior.measure_pos μ hKi).trans_le
    (measure_mono interior_subset)).ne'
  have hK₁ : μ K ≠ ⊤ := hK.measure_lt_top.ne
  let ν := (μ K)⁻¹ • (ρ.restrict (K ×ˢ univ)).map Prod.snd
  have hν (s : Set Y) (hs : MeasurableSet s) : ν s = ρ (K ×ˢ s) / μ K := by
    have H : Prod.snd ⁻¹' s ∩ (K ×ˢ (univ : Set Y)) = K ×ˢ s := by
      ext p
      simp [and_comm]
    rw [Measure.smul_apply, Measure.map_apply measurable_snd hs,
      Measure.restrict_apply' (hKm.prod MeasurableSet.univ), H, smul_eq_mul, div_eq_mul_inv, mul_comm]
  letI : SigmaFinite ν := ⟨⟨⟨B, fun i => mem_univ _, fun i => by
    rw [hν _ (hB i), div_eq_mul_inv]
    exact ENNReal.mul_lt_top (hfin i K hK) (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hK₀)), hcov⟩⟩⟩
  refine ⟨ν, inferInstance, (Measure.prod_eq ?_).symm, fun s hs => ?_⟩
  · intro s t hs ht
    have hparts : ⋃ i, t ∩ B i = t := by rw [← inter_iUnion, hcov, inter_univ]
    have hdis' : Pairwise (fun i j => Disjoint (t ∩ B i) (t ∩ B j)) :=
      fun _ _ hij => (hdis hij).mono inter_subset_right inter_subset_right
    calc
      ρ (s ×ˢ t) = ∑' i, ρ (s ×ˢ (t ∩ B i)) := by
        nth_rewrite 1 [← hparts]
        rw [Set.prod_iUnion, measure_iUnion
          (fun _ _ hij => (hdis' hij).set_prod_right s s) (fun i => hs.prod (ht.inter (hB i)))]
      _ = ∑' i, μ s * ν (t ∩ B i) := by
        congr 1
        funext i
        rw [hν _ (ht.inter (hB i))]
        exact haar_rect μ ρ hinv (ht.inter (hB i))
          (fun A hA => (measure_mono (Set.prod_mono_right inter_subset_right)).trans_lt (hfin i A hA))
          hKm hK₀ hK₁ hs
      _ = μ s * ν t := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hdis' (fun i => ht.inter (hB i)), hparts]
  · rw [hν s hs, div_eq_mul_inv, mul_eq_zero]
    simp [hK₁]

private theorem measurable_of_continuous_pieces {A D : Type*}
    [TopologicalSpace A] [TopologicalSpace D] [MeasurableSpace A] [MeasurableSpace D]
    [BorelSpace A] [BorelSpace D] {f : A → D} (P : ℕ → Set A)
    (hm : ∀ i, MeasurableSet (P i)) (hc : ∀ x, ∃ i, x ∈ P i)
    (hf : ∀ i, ContinuousOn f (P i)) : Measurable f := by
  intro s hs
  have H (i : ℕ) : MeasurableSet (P i ∩ f ⁻¹' s) := by
    have H' := (continuousOn_iff_continuous_domRestrict.mp (hf i)).measurable hs
    convert (MeasurableEmbedding.subtype_coe (hm i)).measurableSet_image' H' using 1
    ext x
    simp [Set.MapsTo, and_comm]
  rw [show f ⁻¹' s = ⋃ i, P i ∩ f ⁻¹' s by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hc x
      exact mem_iUnion.mpr ⟨i, hi, hx⟩
    · intro hx
      obtain ⟨i, _, hi⟩ := mem_iUnion.mp hx
      exact hi]
  exact MeasurableSet.iUnion H

private theorem glue_trivializations {G X Y : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology G] [SecondCountableTopology Y]
    [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace G] [BorelSpace X] [BorelSpace Y]
    {π : X → Y} (e : ℕ → Bundle.Trivialization G π) (B : ℕ → Set Y)
    (hB : ∀ i, MeasurableSet (B i)) (hsub : ∀ i, B i ⊆ (e i).baseSet)
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) (hcov : ⋃ i, B i = univ)
    (ha : ∀ i, ∀ x ∈ (e i).source, ∀ g : G, MulOpposite.op g • x ∈ (e i).source ∧
      e i (MulOpposite.op g • x) = ((e i x).1, (e i x).2 * g)) :
    ∃ F : X ≃ᵐ G × Y,
      (∀ g x, F (MulOpposite.op g • x) = ((F x).1 * g, (F x).2)) ∧
      ∀ i (s : Set G) (t : Set Y), t ⊆ B i →
        F ⁻¹' (s ×ˢ t) = (e i).toOpenPartialHomeomorph.symm '' (t ×ˢ s) := by
  classical
  have hcover (y : Y) : ∃ i, y ∈ B i := mem_iUnion.mp (hcov.symm ▸ mem_univ y)
  choose j hj using hcover
  have hj' {i : ℕ} {y : Y} (hy : y ∈ B i) : j y = i := by
    by_contra hn
    exact Set.disjoint_left.mp (hdis hn) (hj y) hy
  let F (x : X) : G × Y := (e (j (π x)) x).swap
  let Q (p : G × Y) : X := (e (j p.2)).toOpenPartialHomeomorph.symm p.swap
  have hp (p : G × Y) : p.swap ∈ (e (j p.2)).target := (e _).mem_target.mpr (hsub _ (hj _))
  have hx (x : X) : x ∈ (e (j (π x))).source := (e _).mem_source.mpr (hsub _ (hj _))
  have hsnd (x : X) : (F x).2 = π x := (e _).coe_fst (hx x)
  have hproj (p : G × Y) : π (Q p) = p.2 := (e _).proj_symm_apply (hp p)
  have hleft (x : X) : Q (F x) = x := by
    simp only [Q, hsnd, F, Prod.swap_swap]
    exact (e _).toOpenPartialHomeomorph.left_inv (hx x)
  have hright (p : G × Y) : F (Q p) = p := by
    simp only [F, hproj, Q, (e _).apply_symm_apply (hp p), Prod.swap_swap]
  have hpre (i : ℕ) :
      π ⁻¹' B i = (e i).toOpenPartialHomeomorph.symm '' (B i ×ˢ (univ : Set G)) := by
    ext x
    constructor
    · intro hb
      have hb' := (e i).mem_source.mpr (hsub i hb)
      exact ⟨e i x, ⟨(e i).coe_fst hb' ▸ hb, mem_univ _⟩,
        (e i).toOpenPartialHomeomorph.left_inv hb'⟩
    · rintro ⟨p, hpb, rfl⟩
      change π ((e i).toOpenPartialHomeomorph.symm p) ∈ B i
      rw [(e i).proj_symm_apply ((e i).mem_target.mpr (hsub i hpb.1))]
      exact hpb.1
  have hmF : Measurable F := by
    apply measurable_of_continuous_pieces (fun i => π ⁻¹' B i)
    · intro i
      rw [hpre]
      exact chart_image_measurable (e i).toOpenPartialHomeomorph.symm
        ((hB i).prod MeasurableSet.univ) (fun _ h => (e i).mem_target.mpr (hsub i h.1))
    · exact fun x => ⟨j (π x), hj (π x)⟩
    · intro i
      have hsub' : π ⁻¹' B i ⊆ (e i).source :=
        fun _ h => (e i).mem_source.mpr (hsub i h)
      have hcont : ContinuousOn (fun x => e i x) (e i).source :=
        (e i).toOpenPartialHomeomorph.continuousOn
      have hc : ContinuousOn (fun x => (e i x).swap) (π ⁻¹' B i) :=
        continuous_swap.comp_continuousOn (hcont.mono hsub')
      exact hc.congr (fun x bx => by simp only [F, hj' bx])
  have hmQ : Measurable Q := by
    apply measurable_of_continuous_pieces (fun i => Prod.snd ⁻¹' B i)
    · exact fun i => measurable_snd (hB i)
    · exact fun p => ⟨j p.2, hj p.2⟩
    · intro i
      have hc : ContinuousOn (fun p : G × Y => (e i).toOpenPartialHomeomorph.symm p.swap)
          (Prod.snd ⁻¹' B i) :=
        (e i).toOpenPartialHomeomorph.symm.continuousOn.comp continuous_swap.continuousOn
          (fun _ hb => (e i).mem_target.mpr (hsub i hb))
      exact hc.congr (fun p bp => by simp only [Q, hj' bp])
  let E : X ≃ᵐ G × Y :=
    { toEquiv := ⟨F, Q, hleft, hright⟩, measurable_toFun := hmF, measurable_invFun := hmQ }
  refine ⟨E, ?_, ?_⟩
  · intro g x
    obtain ⟨hsrc, hact⟩ := ha (j (π x)) x (hx x) g
    have hπ : π (MulOpposite.op g • x) = π x := by
      rw [← (e _).coe_fst hsrc, hact]
      exact (e _).coe_fst (hx x)
    change F (MulOpposite.op g • x) = _
    simp only [F, hπ, hact, Prod.swap_prod_mk]
    rfl
  · intro i s t ht
    change F ⁻¹' (s ×ˢ t) = _
    ext x
    constructor
    · intro h
      have hs : F x ∈ s ×ˢ t := h
      have hswap : (F x).swap ∈ t ×ˢ s := ⟨hs.2, hs.1⟩
      refine ⟨(F x).swap, hswap, ?_⟩
      have H := hleft x
      rwa [show Q (F x) = (e i).toOpenPartialHomeomorph.symm (F x).swap by
        simp only [Q, hj' (ht hs.2)]] at H
    · rintro ⟨p, hp', rfl⟩
      have H : Q p.swap = (e i).toOpenPartialHomeomorph.symm p := by
        simp only [Q, Prod.snd_swap, hj' (ht hp'.1), Prod.swap_swap]
      rw [← H]
      change F (Q p.swap) ∈ s ×ˢ t
      rw [hright]
      exact ⟨hp'.2, hp'.1⟩

private theorem transport_bundle {ng nx ny : ℕ} {G X Y : Type*}
    [Group G] [MulAction Gᵐᵒᵖ X]
    [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space G] [T2Space X] [T2Space Y]
    [SecondCountableTopology G] [SecondCountableTopology X] [SecondCountableTopology Y]
    [ChartedSpace (EuclideanModel ng) G] [ChartedSpace (EuclideanModel nx) X]
    [ChartedSpace (EuclideanModel ny) Y]
    [IsManifold 𝓘(ℝ, EuclideanModel nx) ∞ X]
    [IsManifold 𝓘(ℝ, EuclideanModel ny) ∞ Y]
    [IsManifold 𝓘(ℝ, EuclideanModel ng) ∞ G] [IsTopologicalGroup G]
    [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace G] [BorelSpace X] [BorelSpace Y]
    {π : X → Y} (hπ : IsSmoothPrincipalBundle (nG := ng) (nX := nx) (nY := ny) (G := G) π)
    (μG : Measure G) (μX : Measure X) (μY : Measure Y)
    [μG.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μG] [μG.IsOpenPosMeasure]
    [SigmaFinite μG] [SigmaFinite μY]
    (hX : HasSmoothPositiveDensity (n := nx) μX)
    (hY : HasSmoothPositiveDensity (n := ny) μY)
    (hAction : ∀ g : G, MeasurePreserving (fun x : X => MulOpposite.op g • x) μX μX) :
    ∃ (F : X ≃ᵐ G × Y) (ν : Measure Y), SigmaFinite ν ∧
      ν ≪ μY ∧ μY ≪ ν ∧ MeasurePreserving F μX (μG.prod ν) ∧
      ∀ g x, F (MulOpposite.op g • x) = ((F x).1 * g, (F x).2) := by
  classical
  rcases isEmpty_or_nonempty Y with h | h
  · letI : IsEmpty Y := h
    letI : IsEmpty X := ⟨fun x => isEmptyElim (π x)⟩
    let F : X ≃ᵐ G × Y :=
      { toEquiv := ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
        measurable_toFun := measurable_of_empty _
        measurable_invFun := measurable_of_empty _ }
    exact ⟨F, μY, inferInstance, AbsolutelyContinuous.rfl, AbsolutelyContinuous.rfl,
      ⟨F.measurable, Subsingleton.elim _ _⟩, fun _ x => isEmptyElim x⟩
  letI : Nonempty Y := h
  letI : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (EuclideanModel ny) Y
  letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanModel ng) G
  choose e hey he hev hea using hπ
  choose C hC hc hCe using fun y => exists_compact_subset (e y).open_baseSet (hey y)
  obtain ⟨r, hr, hrc⟩ := isLindelof_univ.elim_countable_subcover
    (fun y => interior (C y)) (fun _ => isOpen_interior)
    (fun y _ => mem_iUnion.mpr ⟨y, hc y⟩)
  have hrc' (y : Y) : ∃ z : r, y ∈ interior (C z) := by
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hrc (mem_univ y))
    obtain ⟨hzr, hzy⟩ := mem_iUnion.mp hz
    exact ⟨⟨z, hzr⟩, hzy⟩
  letI : Countable r := hr
  letI : Nonempty r := let ⟨z, _⟩ := hrc' (Classical.choice h); ⟨z⟩
  obtain ⟨k, hk⟩ := exists_surjective_nat r
  let U (i : ℕ) := interior (C (k i))
  let B := disjointed U
  have hB (i : ℕ) : MeasurableSet (B i) :=
    MeasurableSet.disjointed (fun _ => isOpen_interior.measurableSet) i
  have hBC (i : ℕ) : B i ⊆ C (k i) := (disjointed_subset U i).trans interior_subset
  have hcov : ⋃ i, B i = univ := by
    rw [show ⋃ i, B i = ⋃ i, U i from iUnion_disjointed]
    apply eq_univ_of_forall
    intro y
    obtain ⟨z, hz⟩ := hrc' y
    obtain ⟨i, rfl⟩ := hk z
    exact mem_iUnion.mpr ⟨i, hz⟩
  obtain ⟨F, hF, hpre⟩ := glue_trivializations (fun i => e (k i)) B hB
    (fun i => (hBC i).trans (hCe (k i))) (disjoint_disjointed U) hcov
    (fun i => hea (k i))
  let ρ := Measure.map F μX
  have hinv (g : G) : MeasurePreserving (fun p : G × Y => (p.1 * g, p.2)) ρ ρ := by
    have hm : Measurable (fun p : G × Y => (p.1 * g, p.2)) :=
      (measurable_fst.mul_const g).prodMk measurable_snd
    refine ⟨hm, ?_⟩
    change Measure.map _ (Measure.map F μX) = _
    rw [Measure.map_map hm F.measurable, show (fun p : G × Y => (p.1 * g, p.2)) ∘ F =
      F ∘ (fun x : X => MulOpposite.op g • x) from (funext (hF g)).symm,
      ← Measure.map_map F.measurable (hAction g).measurable, (hAction g).map_eq]
  have hfin (i : ℕ) (K : Set G) (hK : IsCompact K) : ρ (K ×ˢ B i) < ⊤ := by
    rw [show ρ = Measure.map F μX from rfl,
      Measure.map_apply F.measurable (hK.isClosed.measurableSet.prod (hB i)),
      hpre i K (B i) Subset.rfl]
    let E := (e (k i)).toOpenPartialHomeomorph
    have hsub : C (k i) ×ˢ K ⊆ E.target := fun _ hp => (e _).mem_target.mpr (hCe _ hp.1)
    have hcomp : IsCompact (E.symm '' (C (k i) ×ˢ K)) :=
      ((hC _).prod hK).image_of_continuousOn (E.symm.continuousOn.mono hsub)
    letI : IsFiniteMeasureOnCompacts μX := density_finite_compacts hX
    exact (measure_mono (image_mono (Set.prod_mono_left (hBC i)))).trans_lt
      hcomp.measure_lt_top
  obtain ⟨K, hK, hKi⟩ := exists_compact_mem_nhds (1 : G)
  have hi : (interior K).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hKi⟩
  obtain ⟨ν, hν, hprod, hn⟩ := invariant_product μG ρ hinv B hB
    (disjoint_disjointed U) hcov hfin hK hi
  have hnull (s : Set Y) (hs : MeasurableSet s) : ν s = 0 ↔ μY s = 0 := by
    have hsplit : ⋃ i, s ∩ B i = s := by rw [← inter_iUnion, hcov, inter_univ]
    have H (i : ℕ) : ν (s ∩ B i) = 0 ↔ μY (s ∩ B i) = 0 := by
      rw [hn _ (hs.inter (hB i)), show ρ = Measure.map F μX from rfl,
        Measure.map_apply F.measurable (hK.isClosed.measurableSet.prod (hs.inter (hB i))),
        hpre i K (s ∩ B i) inter_subset_right]
      exact bundle_rectangle_null (e (k i)).toOpenPartialHomeomorph (he _) (hev _) hX hY
        (hs.inter (hB i)) hK.isClosed.measurableSet hi
        (fun _ hp => (e _).mem_target.mpr (hCe _ (hBC _ hp.1.2)))
    rw [← hsplit, measure_iUnion_null_iff, measure_iUnion_null_iff]
    exact forall_congr' H
  exact ⟨F, ν, hν, AbsolutelyContinuous.mk (fun s hs => (hnull s hs).mpr),
    AbsolutelyContinuous.mk (fun s hs => (hnull s hs).mp), ⟨F.measurable, hprod⟩, hF⟩

private theorem weighted_L2 {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (d : A → ℝ≥0∞) (hd : Measurable d)
    (hpos : ∀ᵐ x ∂μ, 0 < d x) (hfin : ∀ᵐ x ∂μ, d x < ⊤) :
    ∃ W : SquareIntegrable (μ.withDensity d) ≃ₗᵢ[ℂ] SquareIntegrable μ,
      ∀ f : SquareIntegrable (μ.withDensity d),
        W f =ᵐ[μ] fun x => (Real.sqrt (d x).toReal : ℂ) * f x := by
  let ν := μ.withDensity d
  let w (x : A) : ℂ := (Real.sqrt (d x).toReal : ℂ)
  have hw : Measurable w := Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp hd.ennreal_toReal)
  have hac : μ ≪ ν :=
    withDensity_absolutelyContinuous' hd.aemeasurable (hpos.mono fun _ h => h.ne')
  have hnorm {f : A → ℂ} (hf : AEStronglyMeasurable f μ) :
      eLpNorm (fun x => w x * f x) 2 μ = eLpNorm f 2 ν := by
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have htop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal h2 htop, ENNReal.toReal_ofNat]
    congr 1
    change _ = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ.withDensity d
    rw [lintegral_withDensity_eq_lintegral_mul₀ hd.aemeasurable
      (hf.aemeasurable.enorm.pow_const (2 : ℝ))]
    apply lintegral_congr_ae
    filter_upwards [hfin] with x hx
    simp only [enorm_mul, Pi.mul_apply, ENNReal.rpow_ofNat, mul_pow]
    congr 1
    rw [← ofReal_norm, show ‖w x‖ = Real.sqrt (d x).toReal by
      simp [w, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne]
  have hm (f : SquareIntegrable ν) : MemLp (fun x => w x * f x) 2 μ :=
    ⟨hw.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).mono_ac hac),
      (hnorm ((Lp.aestronglyMeasurable f).mono_ac hac)).trans_lt (Lp.memLp f).2⟩
  let L (f : SquareIntegrable ν) : SquareIntegrable μ := (hm f).toLp _
  have hL (f : SquareIntegrable ν) : L f =ᵐ[μ] fun x => w x * f x := (hm f).coeFn_toLp
  let T : SquareIntegrable ν →ₗᵢ[ℂ] SquareIntegrable μ :=
    { toFun := L
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [hL (f+g), hL f, hL g, Lp.coeFn_add (L f) (L g),
          hac.ae_le (Lp.coeFn_add f g)] with x h₁ h₂ h₃ h₄ h₅
        simpa only [Pi.add_apply, h₁, h₂, h₃, h₄, h₅, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        change ⇑(L (c • f)) =ᵐ[μ] ⇑(c • L f)
        filter_upwards [hL (c • f), hL f, Lp.coeFn_smul c (L f),
          hac.ae_le (Lp.coeFn_smul c f)] with x h₁ h₂ h₃ h₄
        simp only [h₁, h₃, Pi.smul_apply, h₂, h₄, smul_eq_mul]
        exact mul_left_comm _ _ _
      norm_map' := fun f => by
        change ‖L f‖ = ‖f‖
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hL f),
          hnorm ((Lp.aestronglyMeasurable f).mono_ac hac)] }
  have hsurj : Function.Surjective T := by
    intro g
    let f (x : A) := g x / w x
    have hmf : AEStronglyMeasurable f μ := (Lp.aestronglyMeasurable g).div₀ hw.aestronglyMeasurable
    have heq : (fun x => w x * f x) =ᵐ[μ] g := by
      filter_upwards [hpos, hfin] with x hp hf
      have hz : w x ≠ 0 := by
        simpa [w] using (Real.sqrt_pos.2 (ENNReal.toReal_pos hp.ne' hf.ne)).ne'
      exact mul_div_cancel₀ _ hz
    have hflp : MemLp f 2 ν :=
      ⟨hmf.mono_ac (withDensity_absolutelyContinuous μ d), by
        rw [← hnorm hmf, eLpNorm_congr_ae heq]
        exact (Lp.memLp g).2⟩
    refine ⟨hflp.toLp f, Lp.ext ?_⟩
    change ⇑(L (hflp.toLp f)) =ᵐ[μ] g
    filter_upwards [hL (hflp.toLp f), hac.ae_le hflp.coeFn_toLp, heq] with x h₁ h₂ h₃
    exact h₁.trans (by rw [h₂]; exact h₃)
  exact ⟨LinearIsometryEquiv.ofSurjective T hsurj, hL⟩

private theorem weighted_product_L2 {G Y : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    (μG : Measure G) (μY ν : Measure Y) [SigmaFinite μG] [SigmaFinite μY] [SigmaFinite ν]
    (h : ν ≪ μY) (h' : μY ≪ ν) :
    ∃ W : SquareIntegrable (μG.prod ν) ≃ₗᵢ[ℂ] SquareIntegrable (μG.prod μY),
      ∀ f : SquareIntegrable (μG.prod ν), W f =ᵐ[μG.prod μY]
        fun p => (Real.sqrt (ν.rnDeriv μY p.2).toReal : ℂ) * f p := by
  let d := ν.rnDeriv μY
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have heq : μG.prod ν = (μG.prod μY).withDensity (d ∘ Prod.snd) := by
    change μG.prod ν = (μG.prod μY).withDensity (fun p : G × Y => d p.2)
    calc
      μG.prod ν = μG.prod (μY.withDensity d) :=
        congrArg (μG.prod) (Measure.withDensity_rnDeriv_eq ν μY h).symm
      _ = _ := prod_withDensity_right hd
  suffices ∀ ρ : Measure (G × Y), ρ = (μG.prod μY).withDensity (d ∘ Prod.snd) →
      ∃ W : SquareIntegrable ρ ≃ₗᵢ[ℂ] SquareIntegrable (μG.prod μY),
        ∀ f : SquareIntegrable ρ, W f =ᵐ[μG.prod μY]
          fun p => (Real.sqrt (d p.2).toReal : ℂ) * f p from this _ heq
  intro ρ hρ
  subst ρ
  exact weighted_L2 _ _ (hd.comp measurable_snd)
    (quasiMeasurePreserving_snd.ae (Measure.rnDeriv_pos' h'))
    (quasiMeasurePreserving_snd.ae (Measure.rnDeriv_lt_top ν μY))

private theorem pullback_L2 {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    {μ : Measure A} {ρ : Measure D} (F : A ≃ᵐ D) (hF : MeasurePreserving F μ ρ) :
    ∃ V : SquareIntegrable μ ≃ₗᵢ[ℂ] SquareIntegrable ρ,
      ∀ f : SquareIntegrable μ, V f =ᵐ[ρ] f ∘ F.symm := by
  have hQ := hF.symm F
  let V := Lp.compMeasurePreservingₗᵢ ℂ F.symm hQ (p := 2) (E := ℂ)
  have hv (f : SquareIntegrable μ) : V f =ᵐ[ρ] f ∘ F.symm :=
    Lp.coeFn_compMeasurePreserving f hQ
  refine ⟨LinearIsometryEquiv.ofSurjective V ?_, hv⟩
  intro g
  let f := Lp.compMeasurePreserving F hF g
  refine ⟨f, Lp.ext ?_⟩
  filter_upwards [hv f, hQ.quasiMeasurePreserving.ae_eq (Lp.coeFn_compMeasurePreserving g hF)]
    with x h₁ h₂
  exact h₁.trans (h₂.trans (congrArg g (F.apply_symm_apply x)))

end PrincipalL2
end OMA

open OMA.S_mo_306953 OMA.PrincipalL2 in
theorem OMA.solution : type_of% @OMA.S_mo_306953.main := by
  intro ng nx ny G X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    π hπ μG μX μY _ _ _ _ _ hX hY hAction
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, EuclideanModel ng) ∞
  obtain ⟨F, ν, hν, h, h', hF, hact⟩ := transport_bundle hπ μG μX μY hX hY hAction
  letI : SigmaFinite ν := hν
  obtain ⟨W, hW⟩ := weighted_product_L2 μG μY ν h h'
  obtain ⟨V, hV⟩ := pullback_L2 F hF
  refine ⟨V.trans W, ?_⟩
  intro g f
  let τ (p : G × Y) := (p.1 * g, p.2)
  have hτ : MeasurePreserving τ (μG.prod μY) (μG.prod μY) :=
    (measurePreserving_mul_right μG g).prod (MeasurePreserving.id μY)
  have hac : μG.prod μY ≪ μG.prod ν := AbsolutelyContinuous.rfl.prod h'
  have hQ := hF.symm F
  have hQact (p : G × Y) : F.symm (τ p) = MulOpposite.op g • F.symm p := by
    apply F.injective
    rw [F.apply_symm_apply, hact, F.apply_symm_apply]
  let a := Lp.compMeasurePreserving (fun x : X => MulOpposite.op g • x) (hAction g) f
  change W (V a) = Lp.compMeasurePreserving τ hτ (W (V f))
  apply Lp.ext
  filter_upwards [hW (V a), hac.ae_le (hV a),
    hac.ae_le (hQ.quasiMeasurePreserving.ae_eq (Lp.coeFn_compMeasurePreserving f (hAction g))),
    Lp.coeFn_compMeasurePreserving (W (V f)) hτ,
    hτ.quasiMeasurePreserving.ae_eq (hW (V f)),
    hτ.quasiMeasurePreserving.ae_eq (hac.ae_le (hV f))]
    with p h₁ h₂ h₃ h₄ h₅ h₆
  change W (V a) p = _
  change V a p = a (F.symm p) at h₂
  change a (F.symm p) = f (MulOpposite.op g • F.symm p) at h₃
  change _ = W (V f) (τ p) at h₄
  change W (V f) (τ p) = (Real.sqrt (ν.rnDeriv μY p.2).toReal : ℂ) * V f (τ p) at h₅
  change V f (τ p) = f (F.symm (τ p)) at h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆, hQact]

