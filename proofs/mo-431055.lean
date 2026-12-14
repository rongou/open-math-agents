import OMAStatements.S_mo_431055
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Combination

/-
Crux (local handle construction). For every Type-u Hausdorff second-countable
smooth 3-manifold M modeled on EuclideanModel 3, every g : ℕ, every Type-u
compact connected Hausdorff second-countable smooth surface S modeled on
EuclideanModel 2 with H₁(S; ℤ) ≃ₗ[ℤ] ℤ^(2g), every orientation
o : ℤ ≃ₗ[ℤ] H₂(S; ℤ), every smooth embedding f : S → M, every x : S,
every maximal-atlas chart e containing f(x), every continuous linear
equivalence L : EuclideanModel 2 × ℝ ≃L[ℝ] EuclideanModel 3, and every r > 0
such that B = ball(e(f(x)), r) lies in e.target and
∀ y ∈ B, e.symm(y) ∈ range(f) ↔ (L.symm(y)).2 = 0, there exist a Type-u
surface T with the same surface hypotheses, H₁(T; ℤ) ≃ₗ[ℤ] ℤ^(2(g+1)),
an orientation o' : ℤ ≃ₗ[ℤ] H₂(T; ℤ), a smooth embedding j : T → M,
a continuous map p : T → S, and a closed set K ⊆ T such that
j(K) and f(p(K)) lie in e.source ∩ e ⁻¹' B, j = f ∘ p on Kᶜ,
and p₍*₎(o'(1)) = o(1) in H₂(S; ℤ).
-/

open OMA.S_mo_431055 CategoryTheory AlgebraicTopology Manifold Topology Set
open CategoryTheory.Limits Metric
open scoped ContDiff ContinuousMap

universe u v

namespace OMA.Mo431055

private noncomputable abbrev model (n : ℕ) := 𝓘(ℝ, EuclideanModel n)

private structure EmbeddedSurface (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanModel 3) M] (g : ℕ) where
  S : Type u
  [topology : TopologicalSpace S]
  [hausdorff : T2Space S]
  [countable : SecondCountableTopology S]
  [charts : ChartedSpace (EuclideanModel 2) S]
  [smooth : IsManifold (model 2) ∞ S]
  [compact : CompactSpace S]
  [connected : ConnectedSpace S]
  genus : HasGenus S g
  orientation : ℤ ≃ₗ[ℤ] IntegralHomology S 2
  embedding : S → M
  smoothEmbedding : IsSmoothEmbedding (model 2) (model 3) ∞ embedding

private noncomputable def EmbeddedSurface.homologyClass {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanModel 3) M] {g : ℕ}
    (F : EmbeddedSurface M g) : IntegralHomology M 2 :=
  letI := F.topology
  letI := F.charts
  ((integralHomologyFunctor 2).map
    (TopCat.ofHom ⟨F.embedding, F.smoothEmbedding.contMDiff.continuous⟩))
    (F.orientation 1)

open scoped unitInterval in
private theorem homotopic_of_local_change {X Y E : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : C(X, Y)) (e : OpenPartialHomeomorph Y E)
    {K U : Set X} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    {B : Set E} (hB : Convex ℝ B) (hBt : B ⊆ e.target)
    (hf : MapsTo f U e.source) (hg : MapsTo g U e.source)
    (hfB : MapsTo (e ∘ f) U B) (hgB : MapsTo (e ∘ g) U B)
    (heq : EqOn f g Kᶜ) : ContinuousMap.Homotopic f g := by
  classical
  let V : Set (I × X) := Prod.snd ⁻¹' U
  let W : Set (I × X) := Prod.snd ⁻¹' Kᶜ
  let line : I × X → E := fun p =>
    AffineMap.lineMap (e (f p.2)) (e (g p.2)) (p.1 : ℝ)
  let H : I × X → Y := fun p => if p ∈ V then e.symm (line p) else f p.2
  have hline : MapsTo line V e.target := by
    intro p hp
    exact hBt (hB.lineMap_mem (hfB hp) (hgB hp) p.1.property)
  have hlineCont : ContinuousOn line V := by
    have hfC : ContinuousOn (fun p : I × X => e (f p.2)) V :=
      e.continuousOn.comp (f.continuous.comp continuous_snd).continuousOn fun _ hp => hf hp
    have hgC : ContinuousOn (fun p : I × X => e (g p.2)) V :=
      e.continuousOn.comp (g.continuous.comp continuous_snd).continuousOn fun _ hp => hg hp
    have ht : Continuous (fun p : I × X => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ht' : Continuous (fun p : I × X => 1 - (p.1 : ℝ)) := continuous_const.sub ht
    refine ((ht'.continuousOn.smul hfC).add (ht.continuousOn.smul hgC)).congr ?_
    intro p hp
    exact AffineMap.lineMap_apply_module _ _ _
  have hHV : ContinuousOn H V :=
    (e.symm.continuousOn.comp hlineCont hline).congr fun p hp => if_pos hp
  have hW : EqOn H (fun p => f p.2) W := by
    intro p hp
    by_cases h : p ∈ V
    · simp only [H, h, if_pos, line, ← heq hp, AffineMap.lineMap_same_apply]
      exact e.left_inv (hf h)
    · exact if_neg h
  have hHW : ContinuousOn H W :=
    (f.continuous.comp continuous_snd).continuousOn.congr (fun p hp => hW hp)
  have hcover : V ∪ W = univ := by
    ext p
    simp only [mem_union, mem_univ, iff_true]
    by_cases h : p.2 ∈ K
    · exact Or.inl (hKU h)
    · exact Or.inr h
  have hH : Continuous H := continuousOn_univ.mp (hcover ▸
    hHV.union_of_isOpen hHW (hU.preimage continuous_snd)
      (hK.isOpen_compl.preimage continuous_snd))
  refine ⟨⟨⟨H, hH⟩, ?_, ?_⟩⟩
  · intro x
    by_cases h : x ∈ U
    · have hx : ((0 : I), x) ∈ V := h
      simpa only [H, if_pos hx, line, show ((0 : I) : ℝ) = 0 from rfl, AffineMap.lineMap_apply_zero]
        using e.left_inv (hf h)
    · exact if_neg (show ((0 : I), x) ∉ V from h)
  · intro x
    by_cases h : x ∈ U
    · have hx : ((1 : I), x) ∈ V := h
      simpa only [H, if_pos hx, line, show ((1 : I) : ℝ) = 1 from rfl, AffineMap.lineMap_apply_one]
        using e.left_inv (hg h)
    · exact (if_neg (show ((1 : I), x) ∉ V from h)).trans (heq (fun hx => h (hKU hx)))

private theorem homology_map_eq_of_homotopic {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X, Y)) (h : ContinuousMap.Homotopic f g) (n : ℕ) :
    (integralHomologyFunctor n).map (TopCat.ofHom f) =
      (integralHomologyFunctor n).map (TopCat.ofHom g) := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (show TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) from H)
    (ModuleCat.of ℤ (ULift.{u} ℤ)) n

private theorem embedded_plane_in_ball {S M : Type u}
    [TopologicalSpace S] [ChartedSpace (EuclideanModel 2) S]
    [TopologicalSpace M] [ChartedSpace (EuclideanModel 3) M]
    {f : S → M} (hf : IsSmoothEmbedding (model 2) (model 3) ∞ f) (x : S) :
    ∃ (e : OpenPartialHomeomorph M (EuclideanModel 3))
      (L : (EuclideanModel 2 × ℝ) ≃L[ℝ] EuclideanModel 3) (r : ℝ),
      e ∈ IsManifold.maximalAtlas (model 3) ∞ M ∧ f x ∈ e.source ∧ 0 < r ∧
      Metric.ball (e (f x)) r ⊆ e.target ∧
      (∀ y ∈ Metric.ball (e (f x)) r, e.symm y ∈ range f ↔ (L.symm y).2 = 0) := by
  obtain ⟨F, _, _, hF⟩ := hf.isImmersion
  let h := hF x
  let inc : F →ₗ[ℝ] EuclideanModel 3 :=
    h.equiv.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ (EuclideanModel 2) F)
  letI : FiniteDimensional ℝ F := FiniteDimensional.of_injective inc
    (h.equiv.injective.comp fun _ _ h => congrArg Prod.snd h)
  have hdim := h.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hdim
  let changeNormal : F ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_self]; omega)
  let hflat := h.trans_F changeNormal
  let φ := hflat.domChart
  let ψ := hflat.codChart
  let L := hflat.equiv
  have hφx : x ∈ φ.source := hflat.mem_domChart_source
  have hψx : f x ∈ ψ.source := hflat.mem_codChart_source
  have hw (p : EuclideanModel 2) (hp : p ∈ φ.target) :
      ψ (f (φ.symm p)) = L (p, 0) := by
    exact hflat.writtenInCharts (show p ∈ (φ.extend (model 2)).target from by
      simpa [OpenPartialHomeomorph.extend_target] using hp)
  have hw' (z : S) (hz : z ∈ φ.source) : ψ (f z) = L (φ z, 0) := by
    simpa only [φ.left_inv hz] using hw (φ z) (φ.map_source hz)
  obtain ⟨V, hVo, hV⟩ := hf.isEmbedding.isInducing.isOpen_iff.mp φ.open_source
  let W := (ψ.target ∩ ψ.symm ⁻¹' V) ∩ (fun y => (L.symm y).1) ⁻¹' φ.target
  have hWo : IsOpen W :=
    (ψ.isOpen_inter_preimage_symm hVo).inter
      (φ.open_target.preimage (continuous_fst.comp L.symm.continuous))
  have hcenter : ψ (f x) ∈ W := by
    have hxV : f x ∈ V := by
      change x ∈ f ⁻¹' V
      rw [hV]
      exact hφx
    refine ⟨⟨ψ.map_source hψx, ?_⟩, ?_⟩
    · change ψ.symm (ψ (f x)) ∈ V
      rwa [ψ.left_inv hψx]
    · change (L.symm (ψ (f x))).1 ∈ φ.target
      rw [hw' x hφx, L.symm_apply_apply]
      exact φ.map_source hφx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo _ hcenter
  refine ⟨ψ, L, r, hflat.codChart_mem_maximalAtlas, hψx, hr, fun _ hy => (hball hy).1.1, ?_⟩
  intro y hy
  have hyW := hball hy
  have hyt : y ∈ ψ.target := hyW.1.1
  constructor
  · rintro ⟨z, hz⟩
    have hz' : z ∈ φ.source := by
      rw [← hV]
      change f z ∈ V
      exact hz ▸ hyW.1.2
    have hy' : y = ψ (f z) := by rw [hz, ψ.right_inv hyt]
    rw [hy', hw' z hz', L.symm_apply_apply]
  · intro hz
    let p := (L.symm y).1
    have hp : p ∈ φ.target := hyW.2
    have hyEq : L (p, 0) = y := by
      change L ((L.symm y).1, 0) = y
      rw [← hz, Prod.eta, L.apply_symm_apply]
    have hy' : ψ (f (φ.symm p)) = y := (hw p hp).trans hyEq
    refine ⟨φ.symm p, ?_⟩
    have hmem : f (φ.symm p) ∈ ψ.source :=
      hflat.mapsto_domChart_source_codChart_source (φ.map_target hp)
    rw [← hy', ψ.left_inv hmem]

private theorem class_ne_zero_of_retraction {S M : Type u}
    [TopologicalSpace S] [TopologicalSpace M]
    (f : TopCat.of S ⟶ TopCat.of M) (r : TopCat.of M ⟶ TopCat.of S)
    (hr : f ≫ r = 𝟙 (TopCat.of S))
    (o : ℤ ≃ₗ[ℤ] IntegralHomology S 2) :
    ((integralHomologyFunctor 2).map f) (o 1) ≠ 0 := by
  intro h
  have he := congrArg (fun h : TopCat.of S ⟶ TopCat.of S =>
    ((integralHomologyFunctor 2).map h) (o 1)) hr
  simp [Functor.map_comp, h] at he
  exact one_ne_zero (o.injective (he.symm.trans o.map_zero.symm))

section Transport

variable {X Y E F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private def transportChart (d : Y ≃ₜ X) (L : E ≃L[ℝ] F) (c : OpenPartialHomeomorph X E) :
    OpenPartialHomeomorph Y F :=
  d.transOpenPartialHomeomorph (c.trans L.toHomeomorph.toOpenPartialHomeomorph)

private theorem transportChart_source (d : Y ≃ₜ X) (L : E ≃L[ℝ] F)
    (c : OpenPartialHomeomorph X E) :
    (transportChart d L c).source = d ⁻¹' c.source := by
  simp [transportChart, OpenPartialHomeomorph.trans_source]

private theorem transportChart_symm_trans_source (d : Y ≃ₜ X) (L : E ≃L[ℝ] F)
    (c c' : OpenPartialHomeomorph X E) :
    ((transportChart d L c).symm.trans (transportChart d L c')).source =
      L.symm ⁻¹' (c.symm.trans c').source := by
  ext x
  simp [transportChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.coe_trans, Function.comp_def]

private theorem transportChart_symm_trans_apply (d : Y ≃ₜ X) (L : E ≃L[ℝ] F)
    (c c' : OpenPartialHomeomorph X E) (x : F) :
    ((transportChart d L c).symm.trans (transportChart d L c')) x =
      L ((c.symm.trans c') (L.symm x)) := by
  change L (c' (d (d.symm (c.symm (L.symm x))))) = _
  rw [d.apply_symm_apply]
  rfl

variable [ChartedSpace E X]

private def transportCharts (d : Y ≃ₜ X) (L : E ≃L[ℝ] F) : ChartedSpace F Y where
  atlas := transportChart d L '' atlas E X
  chartAt y := transportChart d L (chartAt E (d y))
  mem_chart_source y := by
    rw [transportChart_source]
    exact mem_chart_source E (d y)
  chart_mem_atlas y := mem_image_of_mem _ (chart_mem_atlas E (d y))

private theorem transportManifold (d : Y ≃ₜ X) (L : E ≃L[ℝ] F) (n : ℕ∞ω)
    [IsManifold (𝓘(ℝ, E)) n X] :
    @IsManifold _ _ _ _ _ _ _ (𝓘(ℝ, F)) n Y _ (transportCharts d L) := by
  letI := transportCharts d L
  refine isManifold_of_contDiffOn (𝓘(ℝ, F)) n Y ?_
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  have h : ContDiffOn ℝ n (c.symm.trans c') (c.symm.trans c').source := by
    simpa [contDiffPregroupoid] using ((contDiffGroupoid n (𝓘(ℝ, E))).compatible hc hc').1
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    preimage_id_eq, range_id, inter_univ, Function.id_comp, Function.comp_id,
    transportChart_symm_trans_source]
  have hcomp := L.contDiff.comp_contDiffOn
    (h.comp L.symm.contDiff.contDiffOn (mapsTo_preimage L.symm (c.symm.trans c').source))
  exact hcomp.congr fun x _ => transportChart_symm_trans_apply d L c c' x

end Transport

private abbrev SeedSphere := Metric.sphere (0 : EuclideanModel 3) 1

private abbrev SeedSurface := ULift.{u} SeedSphere

private abbrev SeedAmbient := ULift.{u} (SeedSphere × Circle)

private noncomputable abbrev productCoordinates :
    (EuclideanModel 2 × EuclideanModel 1) ≃L[ℝ] EuclideanModel 3 :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 1)).symm

private noncomputable instance seedSurfaceCharts : ChartedSpace (EuclideanModel 2) SeedSurface :=
  transportCharts Homeomorph.ulift (ContinuousLinearEquiv.refl ℝ _)

private noncomputable instance seedAmbientCharts : ChartedSpace (EuclideanModel 3) SeedAmbient :=
  @transportCharts (SeedSphere × Circle) SeedAmbient (EuclideanModel 2 × EuclideanModel 1)
    (EuclideanModel 3) _ _ _ _ _ _
    (inferInstanceAs (ChartedSpace (ModelProd (EuclideanModel 2) (EuclideanModel 1))
      (SeedSphere × Circle))) Homeomorph.ulift productCoordinates

private instance seedSurfaceSmooth : IsManifold (model 2) ∞ SeedSurface :=
  transportManifold Homeomorph.ulift (ContinuousLinearEquiv.refl ℝ _) ∞

private instance seedAmbientSmooth : IsManifold (model 3) ∞ SeedAmbient := by
  letI : ChartedSpace (EuclideanModel 2 × EuclideanModel 1) (SeedSphere × Circle) :=
    inferInstanceAs (ChartedSpace (ModelProd (EuclideanModel 2) (EuclideanModel 1))
      (SeedSphere × Circle))
  letI : IsManifold (𝓘(ℝ, EuclideanModel 2 × EuclideanModel 1)) ∞ (SeedSphere × Circle) := by
    have hm : (model 2).prod (model 1) = 𝓘(ℝ, EuclideanModel 2 × EuclideanModel 1) := by
      apply ModelWithCorners.ext
      · rfl
      · rfl
      · simp [ModelWithCorners.prod]
      · simp [ModelWithCorners.prod, univ_prod_univ]
    have hi : IsManifold ((model 2).prod (model 1)) ∞ (SeedSphere × Circle) := inferInstance
    rw [hm] at hi
    exact hi
  exact transportManifold Homeomorph.ulift productCoordinates ∞

private instance seedSurfaceConnected : ConnectedSpace SeedSurface := by
  apply Homeomorph.ulift.connectedSpace_iff.mpr
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank]
  simp [finrank_euclideanSpace_fin]

private noncomputable def seedSlice (x : SeedSurface.{u}) : SeedAmbient.{u} := ⟨(x.down, 1)⟩

private def seedProjection (x : SeedAmbient.{u}) : SeedSurface.{u} := ⟨x.down.1⟩

private theorem seedProjection_continuous : Continuous (seedProjection : SeedAmbient.{u} → _) :=
  (Homeomorph.ulift.symm.continuous.comp continuous_fst).comp Homeomorph.ulift.continuous

private theorem seedSlice_embedding : IsEmbedding (seedSlice : SeedSurface.{u} → _) := by
  have hc : Continuous (seedSlice : SeedSurface.{u} → SeedAmbient.{u}) :=
    Homeomorph.ulift.symm.continuous.comp
      (Homeomorph.ulift.continuous.prodMk continuous_const)
  exact (show Function.LeftInverse seedProjection
    (seedSlice : SeedSurface.{u} → SeedAmbient.{u}) from fun _ => rfl).isEmbedding
    seedProjection_continuous hc

private theorem seedCircleChart_at_one :
    (chartAt (EuclideanModel 1) (1 : Circle)) 1 = 0 := by
  letI := finrank_real_complex_fact'
  let p : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  change stereographic' 1 (-p) p = 0
  change (OrthonormalBasis.fromOrthogonalSpanSingleton 1
    (ne_zero_of_mem_unit_sphere (-p))).repr
    (stereographic (norm_eq_of_mem_sphere (-p)) p) = 0
  rw [stereographic_neg_apply]
  exact map_zero _

private theorem seedSlice_smooth : IsSmoothEmbedding (model 2) (model 3) ∞
    (seedSlice : SeedSurface.{u} → _) := by
  refine ⟨⟨EuclideanModel 1, inferInstance, inferInstance, ?_⟩, seedSlice_embedding⟩
  intro x
  let c := chartAt (EuclideanModel 2) x
  let c' := chartAt (EuclideanModel 3) (seedSlice x)
  refine IsImmersionAtOfComplement.mk_of_continuousAt seedSlice_embedding.continuous.continuousAt
    productCoordinates c c' (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas (I := model 2) (n := ∞) x)
    (IsManifold.chart_mem_maximalAtlas (I := model 3) (n := ∞) (seedSlice x)) ?_
  intro y hy
  have hy' : y ∈ c.target := by simpa [OpenPartialHomeomorph.extend_target] using hy
  change productCoordinates
    ((chartAt (EuclideanModel 2) x.down) (c.symm y).down,
      (chartAt (EuclideanModel 1) (1 : Circle)) 1) = productCoordinates (y, 0)
  rw [seedCircleChart_at_one]
  exact congrArg (fun a => productCoordinates (a, 0)) (c.right_inv hy')

open EuclideanGeometry
open scoped InnerProductSpace

section Inversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem stereographic_antipode {v : E} (hv : ‖v‖ = 1) (w : (ℝ ∙ v)ᗮ) :
    stereographic hv (-(stereographic hv).symm w) =
      -inversion (0 : (ℝ ∙ v)ᗮ) 2 w := by
  change stereographic hv (-(stereoInvFun hv w)) = _
  rw [stereographic_apply]
  change (2 / (1 - ⟪v, -(stereoInvFun hv w : E)⟫_ℝ)) •
    (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (-(stereoInvFun hv w : E)) = _
  rw [stereoInvFun_apply]
  have hperp : ⟪v, (w : E)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have hvv : ⟪v, v⟫_ℝ = 1 := by simp [hv]
  simp only [inner_neg_right, inner_smul_right, inner_add_right, hperp, hvv,
    mul_zero, zero_add, mul_one, map_neg, map_smul, map_add,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
    smul_zero, add_zero, smul_neg, smul_smul]
  rw [inversion]
  simp only [dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
  congr 2
  by_cases h : ‖w‖ = 0
  · norm_num [h]
  · have hden : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
    have hsum : 1 - -((‖w‖ ^ 2 + 4)⁻¹ * (‖w‖ ^ 2 - 4)) =
        2 * ‖w‖ ^ 2 / (‖w‖ ^ 2 + 4) := by
      field_simp
      ring
    rw [hsum]
    field_simp
    <;> ring

private theorem stereographic'_antipode {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (v : Metric.sphere (0 : E) 1) (x : EuclideanSpace ℝ (Fin n)) :
    stereographic' n v (-(stereographic' n v).symm x) = -inversion 0 2 x := by
  let U : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n
    (ne_zero_of_mem_unit_sphere v)).repr
  change U (stereographic (norm_eq_of_mem_sphere v)
    (-(stereographic (norm_eq_of_mem_sphere v)).symm (U.symm x))) = _
  rw [stereographic_antipode]
  simp only [map_neg, inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add,
    add_zero, map_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.apply_symm_apply]

private theorem det_reflection_of_vector {w : E} (hw : w ≠ 0) :
    LinearMap.det (ℝ ∙ w)ᗮ.reflection.toLinearMap = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hw, pow_one]

private theorem det_reflected_inversion_pos {x w : E} (hx : x ≠ 0) (hw : w ≠ 0) :
    0 < LinearMap.det (fderiv ℝ (fun y => (ℝ ∙ w)ᗮ.reflection (inversion 0 2 y)) x).toLinearMap := by
  let R := ((ℝ ∙ w)ᗮ.reflection : E →L[ℝ] E)
  have h := R.hasFDerivAt.comp x (hasFDerivAt_inversion (R := 2) hx)
  change 0 < LinearMap.det (fderiv ℝ (R ∘ inversion 0 2) x).toLinearMap
  rw [h.fderiv]
  change 0 < LinearMap.det ((ℝ ∙ w)ᗮ.reflection.toLinearMap.comp
    ((2 / dist x 0) ^ 2 • (ℝ ∙ (x - 0))ᗮ.reflection.toLinearMap))
  rw [LinearMap.det_comp, det_reflection_of_vector hw, LinearMap.det_smul, sub_zero]
  change 0 < -1 * (((2 / dist x 0) ^ 2) ^ Module.finrank ℝ E *
    LinearMap.det (ℝ ∙ x)ᗮ.reflection.toLinearMap)
  rw [det_reflection_of_vector hx]
  rw [mul_neg_one, neg_one_mul, neg_neg]
  have hd : 0 < dist x 0 := dist_pos.mpr hx
  positivity

private theorem reflected_inversion_involutive (w : E) :
    Function.Involutive (fun y => (ℝ ∙ w)ᗮ.reflection (inversion (0 : E) 2 y)) := by
  have hcomm (y : E) : inversion 0 2 ((ℝ ∙ w)ᗮ.reflection y) =
      (ℝ ∙ w)ᗮ.reflection (inversion 0 2 y) := by
    simp only [inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
      LinearIsometryEquiv.norm_map, map_smul]
  intro y
  dsimp
  rw [hcomm, Submodule.reflection_reflection, inversion_inversion]
  norm_num


end Inversion

private theorem det_self_transition_pos {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (c : OpenPartialHomeomorph X F) (x : F) (hx : x ∈ (c.symm.trans c).source) :
    0 < LinearMap.det (fderiv ℝ (c.symm.trans c) x).toLinearMap := by
  have heq : (c.symm.trans c : F → F) =ᶠ[nhds x] id := by
    filter_upwards [(c.symm.trans c).open_source.mem_nhds hx] with y hy
    exact c.right_inv hy.1
  rw [heq.fderiv_eq, fderiv_id]
  change 0 < LinearMap.det (LinearMap.id : F →ₗ[ℝ] F)
  simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem positive_sphere_atlas {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (v : Metric.sphere (0 : E) 1) {w : EuclideanModel n} (hw : w ≠ 0) :
    SmoothOrientable n (Metric.sphere (0 : E) 1) := by
  let S := Metric.sphere (0 : E) 1
  let P := EuclideanModel n
  let c : OpenPartialHomeomorph S P := stereographic' n v
  let a : S ≃ₜ S :=
    { toEquiv := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
  let R := (ℝ ∙ w)ᗮ.reflection
  let Q := (LinearIsometryEquiv.neg ℝ : P ≃ₗᵢ[ℝ] P).trans R
  let d := a.transOpenPartialHomeomorph (c.trans Q.toHomeomorph.toOpenPartialHomeomorph)
  have hcS : c.source = {v}ᶜ := stereographic'_source v
  have hcT : c.target = univ := stereographic'_target v
  have hdS : d.source = {-v}ᶜ := by
    ext x
    change (-x ∈ (c.trans Q.toHomeomorph.toOpenPartialHomeomorph).source) ↔ _
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ, hcS, mem_compl_iff, mem_singleton_iff]
    simp only [ne_eq, neg_eq_iff_eq_neg]
  have hdT : d.target = univ := by
    change (c.trans Q.toHomeomorph.toOpenPartialHomeomorph).target = univ
    simp [OpenPartialHomeomorph.trans_target, hcT]
  have hc0 : c (-v) = 0 := by
    change (OrthonormalBasis.fromOrthogonalSpanSingleton n
      (ne_zero_of_mem_unit_sphere v)).repr (stereographic (norm_eq_of_mem_sphere v) (-v)) = 0
    rw [stereographic_apply_neg]
    exact map_zero _
  have hd0 : d v = 0 := by
    change Q (c (-v)) = 0
    rw [hc0, map_zero]
  have hc : c ∈ IsManifold.maximalAtlas (model n) ∞ S :=
    StructureGroupoid.subset_maximalAtlas _ ⟨v, rfl⟩
  have ha : ContMDiff (model n) (model n) ∞ a := contMDiff_neg_sphere
  have ha' : ContMDiff (model n) (model n) ∞ a.symm := contMDiff_neg_sphere
  have hd : d ∈ IsManifold.maximalAtlas (model n) ∞ S := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · change ContMDiffOn (model n) (model n) ∞ (Q ∘ c ∘ a) d.source
      apply Q.contDiff.contMDiff.comp_contMDiffOn
      refine (contMDiffOn_of_mem_maximalAtlas hc).comp ha.contMDiffOn ?_
      intro x hx
      exact hx.1
    · change ContMDiffOn (model n) (model n) ∞ (a.symm ∘ c.symm ∘ Q.symm) d.target
      apply ha'.comp_contMDiffOn
      refine (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
        Q.symm.contDiff.contMDiff.contMDiffOn ?_
      intro x hx
      rw [hcT]
      exact mem_univ _
  let F : P → P := fun x => R (inversion 0 2 x)
  have hforward (x : P) : (c.symm.trans d) x = F x := by
    change Q (c (-(c.symm x))) = F x
    rw [show c (-(c.symm x)) = -inversion 0 2 x from stereographic'_antipode v x]
    change R (-(-inversion 0 2 x)) = _
    rw [neg_neg]
  have hforward_ne (x : P) (hx : x ∈ (c.symm.trans d).source) : x ≠ 0 := by
    intro h
    have ht : (-v : S) ∈ c.source := by rw [hcS]; exact (ne_neg_of_mem_unit_sphere ℝ v).symm
    have he : c.symm x = -v := by rw [h, ← hc0, c.left_inv ht]
    have hy : c.symm x ∈ d.source := hx.2
    rw [he, hdS] at hy
    exact hy rfl
  have hback_ne (x : P) (hx : x ∈ (d.symm.trans c).source) : x ≠ 0 := by
    intro h
    have ht : v ∈ d.source := by rw [hdS]; exact ne_neg_of_mem_unit_sphere ℝ v
    have he : d.symm x = v := by rw [h, ← hd0, d.left_inv ht]
    have hy : d.symm x ∈ c.source := hx.2
    rw [he, hcS] at hy
    exact hy rfl
  have hback (x : P) (hx : x ∈ (d.symm.trans c).source) : (d.symm.trans c) x = F x := by
    have he : F ((d.symm.trans c) x) = x := by
      rw [← hforward]
      change d (c.symm (c (d.symm x))) = x
      rw [c.left_inv (show d.symm x ∈ c.source from hx.2), d.right_inv hx.1]
    calc
      _ = F (F ((d.symm.trans c) x)) := (reflected_inversion_involutive w _).symm
      _ = F x := congrArg F he
  refine ⟨{c, d}, ?_, ?_, ?_⟩
  · intro e he
    rcases (show e = c ∨ e = d from by simpa using he) with rfl | rfl
    · exact hc
    · exact hd
  · intro x
    by_cases he : x = v
    · refine ⟨d, by simp, ?_⟩
      rw [he, hdS]
      exact ne_neg_of_mem_unit_sphere ℝ v
    · exact ⟨c, by simp, by rw [hcS]; exact he⟩
  · intro e he e' he'
    rcases (show e = c ∨ e = d from by simpa using he) with rfl | rfl <;>
      rcases (show e' = c ∨ e' = d from by simpa using he') with rfl | rfl
    · exact det_self_transition_pos c
    · intro x hx
      have hloc : (c.symm.trans d : P → P) =ᶠ[nhds x] F :=
        Filter.Eventually.of_forall hforward
      rw [hloc.fderiv_eq]
      exact det_reflected_inversion_pos (hforward_ne x hx) hw
    · intro x hx
      have hloc : (d.symm.trans c : P → P) =ᶠ[nhds x] F := by
        filter_upwards [(d.symm.trans c).open_source.mem_nhds hx] with y hy
        exact hback y hy
      rw [hloc.fderiv_eq]
      exact det_reflected_inversion_pos (hback_ne x hx) hw
    · exact det_self_transition_pos d


private theorem contDiff_transport_transition {X Y E F : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (d : Y ≃ₜ X) (L : E ≃L[ℝ] F)
    {c c' : OpenPartialHomeomorph X E}
    (h : ContDiffOn ℝ ∞ (c.symm.trans c') (c.symm.trans c').source) :
    ContDiffOn ℝ ∞ ((transportChart d L c).symm.trans (transportChart d L c'))
      ((transportChart d L c).symm.trans (transportChart d L c')).source := by
  rw [transportChart_symm_trans_source]
  have hcomp := L.contDiff.comp_contDiffOn
    (h.comp L.symm.contDiff.contDiffOn (mapsTo_preimage L.symm (c.symm.trans c').source))
  exact hcomp.congr fun x _ => transportChart_symm_trans_apply d L c c' x

private theorem transportChart_mem_maximalAtlas {X Y E F : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E X]
    (d : Y ≃ₜ X) (L : E ≃L[ℝ] F) (c : OpenPartialHomeomorph X E)
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ X) :
    letI := transportCharts d L
    transportChart d L c ∈ IsManifold.maximalAtlas (𝓘(ℝ, F)) ∞ Y := by
  letI := transportCharts d L
  apply mem_maximalAtlas_iff.mpr
  rintro _ ⟨c', hc', rfl⟩
  have forward : c.symm.trans c' ∈ contDiffGroupoid ∞ (𝓘(ℝ, E)) := (hc _ hc').1
  have reverse : c'.symm.trans c ∈ contDiffGroupoid ∞ (𝓘(ℝ, E)) := (hc _ hc').2
  have hf : ContDiffOn ℝ ∞ (c.symm.trans c') (c.symm.trans c').source := by
    simpa [contDiffPregroupoid] using forward.1
  have hr : ContDiffOn ℝ ∞ (c'.symm.trans c) (c'.symm.trans c).source := by
    simpa [contDiffPregroupoid] using reverse.1
  have htf := contDiff_transport_transition d L hf
  have htr := contDiff_transport_transition d L hr
  constructor <;> (constructor <;>
    simp only [contDiffPregroupoid, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, preimage_id_eq, range_id, inter_univ,
      Function.id_comp, Function.comp_id, OpenPartialHomeomorph.trans_toPartialEquiv,
      OpenPartialHomeomorph.symm_toPartialEquiv] <;> first | exact htf | exact htr)

private noncomputable abbrev seedBaseCharts :
    ChartedSpace (EuclideanModel 2 × EuclideanModel 1) (SeedSphere × Circle) :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanModel 2) (EuclideanModel 1))
    (SeedSphere × Circle))

private theorem productChart_mem_maximalAtlas {e : OpenPartialHomeomorph SeedSphere (EuclideanModel 2)}
    {d : OpenPartialHomeomorph Circle (EuclideanModel 1)}
    (he : e ∈ IsManifold.maximalAtlas (model 2) ∞ SeedSphere)
    (hd : d ∈ IsManifold.maximalAtlas (model 1) ∞ Circle) :
    letI := seedBaseCharts
    e.prod d ∈ IsManifold.maximalAtlas (𝓘(ℝ, EuclideanModel 2 × EuclideanModel 1)) ∞
      (SeedSphere × Circle) := by
  letI := seedBaseCharts
  have hm : (model 2).prod (model 1) = 𝓘(ℝ, EuclideanModel 2 × EuclideanModel 1) := by
    apply ModelWithCorners.ext
    · rfl
    · rfl
    · simp [ModelWithCorners.prod]
    · simp [ModelWithCorners.prod, univ_prod_univ]
  rw [← hm]
  apply mem_maximalAtlas_iff.mpr
  rintro _ ⟨e', he', d', hd', rfl⟩
  simp only [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_trans]
  exact ⟨contDiffGroupoid_prod (he _ he').1 (hd _ hd').1,
    contDiffGroupoid_prod (he _ he').2 (hd _ hd').2⟩

private theorem det_transport_prod_pos {X Y Z E F G : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (d : Z ≃ₜ X × Y) (L : (E × F) ≃L[ℝ] G)
    (e e' : OpenPartialHomeomorph X E) (c c' : OpenPartialHomeomorph Y F) (x : G)
    (he : DifferentiableAt ℝ (e.symm.trans e') (L.symm x).1)
    (hc : DifferentiableAt ℝ (c.symm.trans c') (L.symm x).2)
    (hpe : 0 < LinearMap.det (fderiv ℝ (e.symm.trans e') (L.symm x).1).toLinearMap)
    (hpc : 0 < LinearMap.det (fderiv ℝ (c.symm.trans c') (L.symm x).2).toLinearMap) :
    0 < LinearMap.det (fderiv ℝ
      ((transportChart d L (e.prod c)).symm.trans (transportChart d L (e'.prod c'))) x).toLinearMap := by
  rw [show (((transportChart d L (e.prod c)).symm.trans
    (transportChart d L (e'.prod c'))) : G → G) =
      L ∘ Prod.map (e.symm.trans e') (c.symm.trans c') ∘ L.symm from by
    funext y
    rw [transportChart_symm_trans_apply, OpenPartialHomeomorph.prod_symm,
      OpenPartialHomeomorph.prod_trans]
    rfl]
  let D₁ := fderiv ℝ (e.symm.trans e') (L.symm x).1
  let D₂ := fderiv ℝ (c.symm.trans c') (L.symm x).2
  have hh := he.hasFDerivAt.prodMap (p := L.symm x) hc.hasFDerivAt
  have hi := (L : (E × F) →L[ℝ] G).hasFDerivAt.comp x
    (hh.comp x (L.symm : G →L[ℝ] (E × F)).hasFDerivAt)
  change 0 < LinearMap.det (fderiv ℝ (((L : (E × F) →L[ℝ] G) : (E × F) → G) ∘
    Prod.map (e.symm.trans e') (c.symm.trans c') ∘ (L.symm : G → (E × F))) x).toLinearMap
  rw [hi.fderiv]
  change 0 < LinearMap.det (L.toLinearEquiv.toLinearMap ∘ₗ
    (D₁.toLinearMap.prodMap D₂.toLinearMap) ∘ₗ (L.toLinearEquiv).symm.toLinearMap)
  rw [LinearMap.det_conj _ L.toLinearEquiv, LinearMap.det_prodMap]
  exact mul_pos hpe hpc

private theorem maximal_transition_differentiable {X : Type*} {n : ℕ}
    [TopologicalSpace X] [ChartedSpace (EuclideanModel n) X]
    {e e' : OpenPartialHomeomorph X (EuclideanModel n)}
    (he : e ∈ IsManifold.maximalAtlas (model n) ∞ X)
    (he' : e' ∈ IsManifold.maximalAtlas (model n) ∞ X)
    {x : EuclideanModel n} (hx : x ∈ (e.symm.trans e').source) :
    DifferentiableAt ℝ (e.symm.trans e') x := by
  have hs : ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source := by
    simpa [contDiffPregroupoid] using (IsManifold.compatible_of_mem_maximalAtlas he he').1
  exact (hs.differentiableOn (by simp)).differentiableAt
    ((e.symm.trans e').open_source.mem_nhds hx)

private theorem seedAmbient_orientable : SmoothOrientable 3 SeedAmbient.{u} := by
  have hw (n : ℕ) (i : Fin n) : (EuclideanSpace.single i (1 : ℝ) : EuclideanModel n) ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanModel n => x i) h
    simpa using this
  letI : Fact (Module.finrank ℝ (EuclideanModel 3) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let v : SeedSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨A, hA, coversA, posA⟩ :=
    positive_sphere_atlas (n := 2) v (hw 2 0)
  letI := finrank_real_complex_fact'
  let w : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  obtain ⟨B, hB, coversB, posB⟩ :=
    positive_sphere_atlas (n := 1) w (hw 1 0)
  letI := seedBaseCharts
  let C (e : OpenPartialHomeomorph SeedSphere (EuclideanModel 2))
      (d : OpenPartialHomeomorph Circle (EuclideanModel 1)) :
      OpenPartialHomeomorph SeedAmbient.{u} (EuclideanModel 3) :=
    transportChart Homeomorph.ulift productCoordinates (e.prod d)
  let atlasProduct : Set (OpenPartialHomeomorph SeedAmbient.{u} (EuclideanModel 3)) := {c | ∃ e ∈ A, ∃ d ∈ B, c = C e d}
  refine ⟨atlasProduct, ?_, ?_, ?_⟩
  · rintro _ ⟨e, he, d, hd, rfl⟩
    exact transportChart_mem_maximalAtlas Homeomorph.ulift productCoordinates _
      (productChart_mem_maximalAtlas (hA he) (hB hd))
  · intro x
    obtain ⟨e, he, hxe⟩ := coversA x.down.1
    obtain ⟨d, hd, hxd⟩ := coversB x.down.2
    refine ⟨C e d, ⟨e, he, d, hd, rfl⟩, ?_⟩
    change x ∈ (transportChart Homeomorph.ulift productCoordinates (e.prod d)).source
    rw [transportChart_source]
    exact ⟨hxe, hxd⟩
  · rintro _ ⟨e, he, d, hd, rfl⟩ _ ⟨e', he', d', hd', rfl⟩ x hx
    change x ∈ ((transportChart Homeomorph.ulift productCoordinates (e.prod d)).symm.trans
      (transportChart Homeomorph.ulift productCoordinates (e'.prod d'))).source at hx
    rw [transportChart_symm_trans_source, OpenPartialHomeomorph.prod_symm,
      OpenPartialHomeomorph.prod_trans] at hx
    exact det_transport_prod_pos Homeomorph.ulift productCoordinates e e' d d' x
      (maximal_transition_differentiable (hA he) (hA he') hx.1)
      (maximal_transition_differentiable (hB hd) (hB hd') hx.2)
      (posA e he e' he' _ hx.1) (posB d hd d' hd' _ hx.2)

private abbrev LiftSphere (n : ℕ) := ULift.{u} (sphere (0 : EuclideanModel (n+1)) 1)

private noncomputable def sphereChartHomeo {n : ℕ} (v : sphere (0 : EuclideanModel (n+1)) 1) :
    ({v}ᶜ : Set (sphere (0 : EuclideanModel (n+1)) 1)) ≃ₜ EuclideanModel n := by
  letI : Fact (Module.finrank ℝ (EuclideanModel (n+1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let c := stereographic' n v
  exact (Homeomorph.setCongr (stereographic'_source v).symm).trans
    (c.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr (stereographic'_target v)).trans
      (Homeomorph.Set.univ _)))

private theorem sphereChartHomeo_antipode {n : ℕ} (v : sphere (0 : EuclideanModel (n+1)) 1) :
    sphereChartHomeo v ⟨-v, (ne_neg_of_mem_unit_sphere ℝ v).symm⟩ = 0 := by
  letI : Fact (Module.finrank ℝ (EuclideanModel (n+1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  change (OrthonormalBasis.fromOrthogonalSpanSingleton n
    (ne_zero_of_mem_unit_sphere v)).repr (stereographic (norm_eq_of_mem_sphere v) (-v)) = 0
  rw [stereographic_apply_neg]
  exact map_zero _

private noncomputable def interSubtype {X : Type*} [TopologicalSpace X] (U V : Set X) :
    (U ∩ V : Set X) ≃ₜ (Subtype.val ⁻¹' V : Set U) where
  toFun x := ⟨⟨x, x.property.1⟩, x.property.2⟩
  invFun y := ⟨y.1.1, y.1.2, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem lifted_sphere_open_cover (n : ℕ) :
    ∃ U V : Set (LiftSphere.{u} (n+1)), IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      ContractibleSpace U ∧ ContractibleSpace V ∧
      Nonempty ((U ∩ V : Set (LiftSphere.{u} (n+1))) ≃ₕ LiftSphere.{u} n) := by
  let R := sphere (0 : EuclideanModel ((n+1)+1)) 1
  let v : R := ⟨EuclideanSpace.single 0 1, by
    change EuclideanSpace.single (0 : Fin (n+1+1)) (1 : ℝ) ∈ sphere 0 1
    simp⟩
  let d : LiftSphere.{u} (n+1) ≃ₜ R := Homeomorph.ulift
  let U₀ : Set R := {v}ᶜ
  let V₀ : Set R := {-v}ᶜ
  let U := d ⁻¹' U₀
  let V := d ⁻¹' V₀
  let hU := (d.subtype (p := fun x => x ∈ U) (q := fun x => x ∈ U₀) fun _ => Iff.rfl)
  let hV := (d.subtype (p := fun x => x ∈ V) (q := fun x => x ∈ V₀) fun _ => Iff.rfl)
  refine ⟨U, V, isOpen_compl_singleton.preimage d.continuous,
    isOpen_compl_singleton.preimage d.continuous, ?_, ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro x
    by_cases hx : d x = v
    · apply Or.inr
      change d x ≠ -v
      rw [hx]
      exact ne_neg_of_mem_unit_sphere ℝ v
    · exact Or.inl hx
  · exact (hU.trans (sphereChartHomeo v)).contractibleSpace
  · exact (hV.trans (sphereChartHomeo (-v))).contractibleSpace
  · let e := sphereChartHomeo v
    let k : (U₀ ∩ V₀ : Set R) ≃ₜ ({0}ᶜ : Set (EuclideanModel (n+1))) :=
      (interSubtype U₀ V₀).trans (e.subtype fun x => by
        change ((x : R) ≠ -v) ↔ e x ≠ 0
        rw [← sphereChartHomeo_antipode v]
        change (x : R) ≠ -v ↔ e x ≠ e ⟨-v, _⟩
        constructor
        · intro h he
          exact h (congrArg Subtype.val (e.injective he))
        · intro h he
          exact h (congrArg e (Subtype.ext he)))
    let a : (U ∩ V : Set (LiftSphere.{u} (n+1))) ≃ₜ
        sphere (0 : EuclideanModel (n+1)) 1 × Ioi (0 : ℝ) :=
      (d.subtype (p := fun x => x ∈ U ∩ V) (q := fun x => x ∈ U₀ ∩ V₀) fun _ =>
        Iff.rfl).trans (k.trans (homeomorphUnitSphereProd (EuclideanModel (n+1))))
    letI : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi (0 : ℝ)).contractibleSpace
      ⟨1, by simp⟩
    obtain ⟨b⟩ := ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))
    let e' : (sphere (0 : EuclideanModel (n+1)) 1 × Ioi (0 : ℝ)) ≃ₕ LiftSphere.{u} n :=
      ((ContinuousMap.HomotopyEquiv.refl _).prodCongr b).trans
        ((Homeomorph.prodUnique _ Unit).trans Homeomorph.ulift.symm).toHomotopyEquiv
    exact ⟨a.toHomotopyEquiv.trans e'⟩

private noncomputable def zeroSphereEquiv : LiftSphere.{u} 0 ≃ Bool := by
  let L := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  let e : LiftSphere.{u} 0 ≃ sphere (0 : ℝ) 1 :=
    Equiv.ulift.trans (L.symm.toEquiv.subtypeEquiv fun x => by
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
      change ‖x‖ = 1 ↔ ‖L.symm x‖ = 1
      rw [L.symm.norm_map]
      exact Iff.rfl)
  refine e.trans ?_
  exact
    { toFun := fun x => decide ((x : ℝ) = 1)
      invFun := fun b => if b then ⟨1, by simp⟩ else ⟨-1, by simp⟩
      left_inv := fun x => by
        have h : |(x : ℝ)| = 1 := by
          have H := mem_sphere_zero_iff_norm.mp x.2
          rwa [Real.norm_eq_abs] at H
        rcases (abs_eq_abs.mp (by simpa using h : |(x : ℝ)| = |(1 : ℝ)|)) with h | h
        · apply Subtype.ext
          simp [h]
        · apply Subtype.ext
          norm_num [h]
      right_inv := fun b => by cases b <;> norm_num }

private noncomputable def zeroSphereComponents : ZerothHomotopy (LiftSphere.{u} 0) ≃ Bool := by
  let e := zeroSphereEquiv.{u}
  letI : Finite (LiftSphere.{u} 0) := Finite.of_injective e e.injective
  have h : Function.Injective (ZerothHomotopy.mk (X := LiftSphere.{u} 0)) := by
    intro x y hxy
    obtain ⟨p⟩ : Joined x y := Quotient.exact hxy
    have h := (isPreconnected_range p.continuous).subsingleton
    exact h ⟨0, p.source⟩ ⟨1, p.target⟩
  exact (Equiv.ofBijective _ ⟨h, ZerothHomotopy.mk_surjective⟩).symm.trans e

private theorem liftedOneSpherePathConnected : PathConnectedSpace (LiftSphere.{u} 1) := by
  haveI : PathConnectedSpace (sphere (0 : EuclideanModel 2) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp <| isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank]
      simp [finrank_euclideanSpace_fin]) _ zero_le_one
  exact Homeomorph.ulift.symm.surjective.pathConnectedSpace Homeomorph.ulift.symm.continuous

private abbrev Coeff := ULift.{u} ℤ

private noncomputable abbrev augmentation (X : Type u) [TopologicalSpace X] :
    IntegralHomology X 0 ⟶ ModuleCat.of ℤ Coeff.{u} :=
  (TopCat.of X).singularHomology₀ε _

private noncomputable abbrev ReducedZero (X : Type u) [TopologicalSpace X] :=
  LinearMap.ker (augmentation X).hom

private theorem reducedZero_subsingleton (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] :
    Subsingleton (ReducedZero X) := by
  have hi : IsIso (augmentation X) := inferInstance
  let e := (asIso (augmentation X)).toLinearEquiv
  constructor
  intro x y
  apply Subtype.ext
  apply e.injective
  exact x.property.trans y.property.symm

private noncomputable def zerothHomotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) : ZerothHomotopy X ≃ ZerothHomotopy Y where
  toFun := ZerothHomotopy.lift (fun x => .mk (e.toFun x)) fun {_ _} p =>
    ZerothHomotopy.sound (p.map e.toFun.continuous)
  invFun := ZerothHomotopy.lift (fun y => .mk (e.invFun y)) fun {_ _} p =>
    ZerothHomotopy.sound (p.map e.invFun.continuous)
  left_inv := ZerothHomotopy.rec fun x => by
    obtain ⟨H⟩ := e.left_inv
    exact ZerothHomotopy.sound (H.evalAt x)
  right_inv := ZerothHomotopy.rec fun y => by
    obtain ⟨H⟩ := e.right_inv
    exact ZerothHomotopy.sound (H.evalAt y)

private noncomputable def homologyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) (n : ℕ) :
    IntegralHomology X n ≃ₗ[ℤ] IntegralHomology Y n := by
  let F := integralHomologyFunctor n
  let f := TopCat.ofHom e.toFun
  let g := TopCat.ofHom e.invFun
  have h {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (a b : C(A,B))
      (hh : a.Homotopic b) : F.map (TopCat.ofHom a) = F.map (TopCat.ofHom b) := by
    obtain ⟨H⟩ := hh
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (show TopCat.Homotopy (TopCat.ofHom a) (TopCat.ofHom b) from H)
      (ModuleCat.of ℤ Coeff.{u}) n
  have hl : F.map f ≫ F.map g = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    exact h _ _ e.left_inv
  have hr : F.map g ≫ F.map f = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    exact h _ _ e.right_inv
  exact (Iso.mk (F.map f) (F.map g) hl hr).toLinearEquiv

private noncomputable def twoTermCofan {ι : Type u} (b : ι ≃ Bool) :
    Cofan (fun _ : ι => ModuleCat.of ℤ Coeff.{u}) :=
  Cofan.mk (ModuleCat.of ℤ (Coeff.{u} × Coeff.{u})) fun i =>
    if b i then ModuleCat.ofHom (LinearMap.inr ℤ _ _) else ModuleCat.ofHom (LinearMap.inl ℤ _ _)

private theorem twoTermCofan_colimit {ι : Type u} (b : ι ≃ Bool) :
    Nonempty (IsColimit (twoTermCofan b)) := by
  refine ⟨{ desc := ?_, fac := ?_, uniq := ?_ }⟩
  · intro s
    exact ModuleCat.ofHom
      ((s.ι.app ⟨b.symm false⟩).hom.coprod (s.ι.app ⟨b.symm true⟩).hom)
  · intro s i
    obtain ⟨i⟩ := i
    ext z
    cases hb : b i
    · have hi : b.symm false = i := b.symm_apply_eq.mpr hb.symm
      simp [twoTermCofan, hb, Cofan.mk]
      exact congrArg (fun j : ι => (show s.pt from (s.ι.app ⟨j⟩).hom (show Coeff.{u} from z))) hi
    · have hi : b.symm true = i := b.symm_apply_eq.mpr hb.symm
      simp [twoTermCofan, hb, Cofan.mk]
      exact congrArg (fun j : ι => (show s.pt from (s.ι.app ⟨j⟩).hom (show Coeff.{u} from z))) hi
  · intro s m h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change Coeff.{u} × Coeff.{u} at z
    have h₀ := congrArg (fun f => (show s.pt from f z.1)) (h ⟨b.symm false⟩)
    have h₁ := congrArg (fun f => (show s.pt from f z.2)) (h ⟨b.symm true⟩)
    have zSplit : z = (z.1, 0) + (0, z.2) := by simp
    change m.hom z = (show s.pt from (s.ι.app ⟨b.symm false⟩).hom z.1) +
      (show s.pt from (s.ι.app ⟨b.symm true⟩).hom z.2)
    simp only [twoTermCofan, Cofan.mk_ι_app, Equiv.apply_symm_apply, Bool.false_eq_true,
      ↓reduceIte, ModuleCat.comp_apply, ModuleCat.ofHom_apply, LinearMap.inl_apply,
      LinearMap.inr_apply] at h₀ h₁
    let m' : (Coeff.{u} × Coeff.{u}) →ₗ[ℤ] s.pt := m.hom
    calc
      m.hom z = m.hom (z.1, 0) + m.hom (0, z.2) :=
        (congrArg m' zSplit).trans (m'.map_add _ _)
      _ = _ := congrArg₂ (· + ·) h₀ h₁

private theorem reducedZero_of_two_components (X : Type u) [TopologicalSpace X]
    (b : ZerothHomotopy X ≃ Bool) : Nonempty (ReducedZero X ≃ₗ[ℤ] ℤ) := by
  classical
  let R := ModuleCat.of ℤ Coeff.{u}
  let F := fun _ : ZerothHomotopy X => R
  let hC : IsColimit (twoTermCofan b) := Classical.choice (twoTermCofan_colimit b)
  let i : ∐ F ≅ ModuleCat.of ℤ (Coeff.{u} × Coeff.{u}) := colimit.isoColimitCocone ⟨_, hC⟩
  let k := (TopCat.of X).singularHomology₀Iso R
  let e : IntegralHomology X 0 ≃ₗ[ℤ] (Coeff.{u} × Coeff.{u}) := (k ≪≫ i).toLinearEquiv
  let σ : (Coeff.{u} × Coeff.{u}) →ₗ[ℤ] Coeff.{u} := LinearMap.id.coprod LinearMap.id
  have hσ : i.hom ≫ ModuleCat.ofHom σ = Sigma.desc (fun _ : ZerothHomotopy X => 𝟙 R) := by
    apply Sigma.hom_ext
    intro j
    have hι : Sigma.ι F j ≫ i.hom = (twoTermCofan b).ι.app ⟨j⟩ :=
      colimit.isoColimitCocone_ι_hom ⟨_, hC⟩ ⟨j⟩
    rw [← Category.assoc, hι, Sigma.ι_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change Coeff.{u} at z
    cases hb : b j
    · simp only [twoTermCofan, Cofan.mk_ι_app, hb, Bool.false_eq_true, ↓reduceIte]
      change z + 0 = z
      exact add_zero _
    · simp only [twoTermCofan, Cofan.mk_ι_app, hb, ↓reduceIte]
      change 0 + z = z
      exact zero_add _
  have he (x : IntegralHomology X 0) : σ (e x) = (augmentation X).hom x := by
    have h : (k ≪≫ i).hom ≫ ModuleCat.ofHom σ = augmentation X := by
      change (k.hom ≫ i.hom) ≫ ModuleCat.ofHom σ = _
      rw [Category.assoc, hσ]
      exact (TopCat.of X).singularHomology₀Iso_sigma_desc_id R
    exact congrArg (fun f => f x) h
  let e₀ : ReducedZero X ≃ₗ[ℤ] Coeff.{u} :=
    { toFun := fun z => (e z.1).1
      invFun := fun z => ⟨e.symm (z, -z), by
        rw [LinearMap.mem_ker, ← he, e.apply_symm_apply]
        exact add_neg_cancel z⟩
      left_inv := fun z => by
        apply Subtype.ext
        change e.symm ((e z.1).1, -(e z.1).1) = z.1
        apply e.injective
        rw [e.apply_symm_apply]
        refine Prod.ext rfl ?_
        have h : (e z.1).1 + (e z.1).2 = 0 := (he z.1).trans z.2
        exact (eq_neg_of_add_eq_zero_right h).symm
      right_inv := fun z => by
        change (e (e.symm (z, -z))).1 = z
        rw [e.apply_symm_apply]
      map_add' := fun x y => by
        change (e (x.1 + y.1)).1 = _
        rw [map_add]
        rfl
      map_smul' := fun r x => by
        change (e (r • x.1)).1 = r • (e x.1).1
        exact congrArg Prod.fst (e.toAddEquiv.toAddMonoidHom.map_zsmul r x.1) }
  exact ⟨e₀.trans ULift.moduleEquiv⟩


section SingularCover

open scoped Simplicial BigOperators

section AffineSubdivision

private abbrev VertChain (X : Type*) (n : ℕ) := (Fin n → X) →₀ ℤ

private noncomputable abbrev vertex {X : Type*} {n : ℕ} (s : Fin n → X) :
    VertChain X n := Finsupp.single s 1

private noncomputable def vertMap {X Y : Type*} (f : X → Y) (n : ℕ) :
    VertChain X n →ₗ[ℤ] VertChain Y n :=
  Finsupp.lsum ℤ (fun s => Finsupp.lsingle (f ∘ s))

private noncomputable def vertCone {X : Type*} (a : X) (n : ℕ) :
    VertChain X n →ₗ[ℤ] VertChain X (n + 1) :=
  Finsupp.lsum ℤ (fun s => Finsupp.lsingle (Fin.cons a s))

private noncomputable def vertBoundary {X : Type*} (n : ℕ) :
    VertChain X (n + 1) →ₗ[ℤ] VertChain X n :=
  Finsupp.lsum ℤ (fun s =>
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • Finsupp.lsingle (s ∘ i.succAbove))

private theorem vertMap_vertex {X Y : Type*} (f : X → Y) {n : ℕ} (s : Fin n → X) :
    vertMap f n (vertex s) = vertex (f ∘ s) := by
  simp [vertMap]

private theorem vertCone_vertex {X : Type*} (a : X) {n : ℕ} (s : Fin n → X) :
    vertCone a n (vertex s) = vertex (Fin.cons a s) := by
  simp [vertCone]

private theorem vertBoundary_vertex {X : Type*} {n : ℕ} (s : Fin (n + 1) → X) :
    vertBoundary n (vertex s) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • vertex (s ∘ i.succAbove) := by
  simp [vertBoundary, LinearMap.sum_apply]

private theorem vert_ext {X W : Type*} [AddCommGroup W] [Module ℤ W] {n : ℕ}
    {f g : VertChain X n →ₗ[ℤ] W} (h : ∀ s, f (vertex s) = g (vertex s)) : f = g := by
  ext s
  simpa using h s

private theorem vertBoundary_cone {X : Type*} (a : X) (n : ℕ) (c : VertChain X (n + 1)) :
    vertBoundary (n + 1) (vertCone a (n + 1) c) =
      c - vertCone a n (vertBoundary n c) := by
  have h : (vertBoundary (n + 1)).comp (vertCone a (n + 1)) =
      LinearMap.id - (vertCone a n).comp (vertBoundary n) := by
    apply vert_ext
    intro s
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      vertCone_vertex, vertBoundary_vertex, map_sum, map_smul]
    rw [Fin.sum_univ_succ]
    have hzero : Fin.cons a s ∘ (0 : Fin (n + 2)).succAbove = s := by
      funext j
      simp
    rw [hzero]
    simp only [Fin.val_zero, pow_zero, one_smul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : Fin.cons a s ∘ i.succ.succAbove = Fin.cons a (s ∘ i.succAbove) := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp
      · simp
    rw [hi']
    simp [Fin.val_succ, pow_succ, vertCone_vertex, mul_neg_one]
  exact DFunLike.congr_fun h c

private theorem vertBoundary_boundary {X : Type*} (n : ℕ) (c : VertChain X (n + 2)) :
    vertBoundary n (vertBoundary (n + 1) c) = 0 := by
  induction n with
  | zero =>
    have h : (vertBoundary 0).comp (vertBoundary 1) = (0 : VertChain X 2 →ₗ[ℤ] VertChain X 0) := by
      apply vert_ext
      intro s
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [← Fin.cons_self_tail s, ← vertCone_vertex, vertBoundary_cone]
      rw [map_sub]
      have he (t : Fin 1 → X) : vertBoundary 0 (vertex t) =
          vertex (fun j : Fin 0 => j.elim0) := by
        rw [vertBoundary_vertex, Fin.sum_univ_one]
        simp only [Fin.val_zero, pow_zero, one_smul]
        congr 1
        funext j
        exact j.elim0
      rw [he, vertCone_vertex, he, sub_self]
    exact DFunLike.congr_fun h c
  | succ n ih =>
    have h : (vertBoundary (n + 1)).comp (vertBoundary (n + 2)) =
        (0 : VertChain X (n + 3) →ₗ[ℤ] VertChain X (n + 1)) := by
      apply vert_ext
      intro s
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [← Fin.cons_self_tail s, ← vertCone_vertex, vertBoundary_cone, map_sub,
        vertBoundary_cone, ih]
      simp
    exact DFunLike.congr_fun h c

private noncomputable def vertSubdiv {X : Type*} (center : ∀ n, (Fin (n + 1) → X) → X) :
    (n : ℕ) → VertChain X n →ₗ[ℤ] VertChain X n := fun n => match n with
  | 0 => LinearMap.id
  | n + 1 => Finsupp.lsum ℤ (fun s =>
      (vertCone (center n s) n).comp
        ((vertSubdiv center n).comp ((vertBoundary n).comp (Finsupp.lsingle s))))

private theorem vertSubdiv_vertex {X : Type*} (center : ∀ n, (Fin (n + 1) → X) → X)
    (n : ℕ) (s : Fin (n + 1) → X) :
    vertSubdiv center (n + 1) (vertex s) =
      vertCone (center n s) n (vertSubdiv center n (vertBoundary n (vertex s))) := by
  simp [vertSubdiv]

private theorem vertSubdiv_comm {X : Type*} (center : ∀ n, (Fin (n + 1) → X) → X)
    (n : ℕ) (c : VertChain X (n + 1)) :
    vertBoundary n (vertSubdiv center (n + 1) c) =
      vertSubdiv center n (vertBoundary n c) := by
  induction n with
  | zero =>
    have h : (vertBoundary 0).comp (vertSubdiv center 1) =
        (vertSubdiv center 0).comp (vertBoundary 0) := by
      apply vert_ext
      intro s
      simp only [LinearMap.comp_apply, vertSubdiv_vertex]
      change vertBoundary 0 (vertCone (center 0 s) 0 (vertBoundary 0 (vertex s))) =
        vertBoundary 0 (vertex s)
      have he (t : Fin 1 → X) : vertBoundary 0 (vertex t) =
          vertex (fun j : Fin 0 => j.elim0) := by
        rw [vertBoundary_vertex, Fin.sum_univ_one]
        simp only [Fin.val_zero, pow_zero, one_smul]
        congr 1
        funext j
        exact j.elim0
      rw [he, vertCone_vertex, he]
    exact DFunLike.congr_fun h c
  | succ n ih =>
    have h : (vertBoundary (n + 1)).comp (vertSubdiv center (n + 2)) =
        (vertSubdiv center (n + 1)).comp (vertBoundary (n + 1)) := by
      apply vert_ext
      intro s
      simp only [LinearMap.comp_apply, vertSubdiv_vertex, vertBoundary_cone, ih,
        vertBoundary_boundary, map_zero, sub_zero]
    exact DFunLike.congr_fun h c

private noncomputable def vertHomotopy {X : Type*} (center : ∀ n, (Fin (n + 1) → X) → X) :
    (n : ℕ) → VertChain X n →ₗ[ℤ] VertChain X (n + 1) := fun n => match n with
  | 0 => 0
  | n + 1 => Finsupp.lsum ℤ (fun s =>
      (vertCone (center n s) (n + 1)).comp
        (Finsupp.lsingle s - (vertSubdiv center (n + 1)).comp (Finsupp.lsingle s) -
          (vertHomotopy center n).comp ((vertBoundary n).comp (Finsupp.lsingle s))))

private theorem vertHomotopy_vertex {X : Type*} (center : ∀ n, (Fin (n + 1) → X) → X)
    (n : ℕ) (s : Fin (n + 1) → X) :
    vertHomotopy center (n + 1) (vertex s) =
      vertCone (center n s) (n + 1)
        (vertex s - vertSubdiv center (n + 1) (vertex s) -
          vertHomotopy center n (vertBoundary n (vertex s))) := by
  simp [vertHomotopy]

private theorem vertHomotopy_identity {X : Type*} (center : ∀ n, (Fin (n + 1) → X) → X)
    (n : ℕ) (c : VertChain X (n + 1)) :
    vertBoundary (n + 1) (vertHomotopy center (n + 1) c) =
      c - vertSubdiv center (n + 1) c - vertHomotopy center n (vertBoundary n c) := by
  have h : (vertBoundary (n + 1)).comp (vertHomotopy center (n + 1)) =
      LinearMap.id - vertSubdiv center (n + 1) -
        (vertHomotopy center n).comp (vertBoundary n) := by
    induction n with
    | zero =>
      apply vert_ext
      intro s
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        vertHomotopy_vertex, vertBoundary_cone, map_sub, vertSubdiv_comm]
      simp [vertHomotopy, vertSubdiv]
    | succ n ih =>
      apply vert_ext
      intro s
      have hi (c : VertChain X (n + 1)) :
          vertBoundary (n + 1) (vertHomotopy center (n + 1) c) =
            c - vertSubdiv center (n + 1) c - vertHomotopy center n (vertBoundary n c) :=
        DFunLike.congr_fun (ih c) c
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [vertHomotopy_vertex, vertBoundary_cone]
      have hz : vertBoundary (n + 1)
          (vertex s - vertSubdiv center (n + 2) (vertex s) -
            vertHomotopy center (n + 1) (vertBoundary (n + 1) (vertex s))) = 0 := by
        rw [map_sub, map_sub, vertSubdiv_comm, hi, vertBoundary_boundary]
        simp
      rw [hz, map_zero, sub_zero]
  exact DFunLike.congr_fun h c

private theorem vertMap_cone {X Y : Type*} (f : X → Y) (a : X) (n : ℕ) (c : VertChain X n) :
    vertMap f (n + 1) (vertCone a n c) = vertCone (f a) n (vertMap f n c) := by
  have h : (vertMap f (n + 1)).comp (vertCone a n) =
      (vertCone (f a) n).comp (vertMap f n) := by
    apply vert_ext
    intro s
    simp only [LinearMap.comp_apply, vertMap_vertex, vertCone_vertex]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  exact DFunLike.congr_fun h c

private theorem vertMap_boundary {X Y : Type*} (f : X → Y) (n : ℕ) (c : VertChain X (n + 1)) :
    vertMap f n (vertBoundary n c) = vertBoundary n (vertMap f (n + 1) c) := by
  have h : (vertMap f n).comp (vertBoundary n) =
      (vertBoundary n).comp (vertMap f (n + 1)) := by
    apply vert_ext
    intro s
    simp only [LinearMap.comp_apply, vertMap_vertex, vertBoundary_vertex, map_sum, map_smul]
    rfl
  exact DFunLike.congr_fun h c

private theorem vertMap_subdiv {X Y : Type*} (f : X → Y)
    (cx : ∀ n, (Fin (n + 1) → X) → X) (cy : ∀ n, (Fin (n + 1) → Y) → Y)
    (hc : ∀ n s, f (cx n s) = cy n (f ∘ s)) (n : ℕ) (c : VertChain X n) :
    vertMap f n (vertSubdiv cx n c) = vertSubdiv cy n (vertMap f n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (vertMap f (n + 1)).comp (vertSubdiv cx (n + 1)) =
        (vertSubdiv cy (n + 1)).comp (vertMap f (n + 1)) := by
      apply vert_ext
      intro s
      simp only [LinearMap.comp_apply, vertSubdiv_vertex, vertMap_vertex, vertMap_cone, hc, ih,
        vertMap_boundary]
    exact DFunLike.congr_fun h c

private theorem vertMap_homotopy {X Y : Type*} (f : X → Y)
    (cx : ∀ n, (Fin (n + 1) → X) → X) (cy : ∀ n, (Fin (n + 1) → Y) → Y)
    (hc : ∀ n s, f (cx n s) = cy n (f ∘ s)) (n : ℕ) (c : VertChain X n) :
    vertMap f (n + 1) (vertHomotopy cx n c) = vertHomotopy cy n (vertMap f n c) := by
  induction n with
  | zero => simp [vertHomotopy]
  | succ n ih =>
    have h : (vertMap f (n + 2)).comp (vertHomotopy cx (n + 1)) =
        (vertHomotopy cy (n + 1)).comp (vertMap f (n + 1)) := by
      apply vert_ext
      intro s
      simp only [LinearMap.comp_apply, vertHomotopy_vertex, vertMap_vertex, vertMap_cone, hc, ih,
        vertMap_boundary, map_sub, vertMap_subdiv f cx cy hc]
    exact DFunLike.congr_fun h c

private theorem vertSubdiv_one {X : Type*} (center : ∀ n, (Fin (n + 1) → X) → X)
    (hc : ∀ s, center 0 s = s 0) (c : VertChain X 1) : vertSubdiv center 1 c = c := by
  have h : vertSubdiv center 1 = LinearMap.id := by
    apply vert_ext
    intro s
    rw [vertSubdiv_vertex]
    change vertCone (center 0 s) 0 (vertBoundary 0 (vertex s)) = vertex s
    rw [vertBoundary_vertex, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, vertCone_vertex, hc]
    congr 1
    funext i
    have : i = 0 := Fin.eq_zero i
    simp [this]
  exact DFunLike.congr_fun h c

private theorem vertHomotopy_one {X : Type*} (center : ∀ n, (Fin (n + 1) → X) → X)
    (hc : ∀ s, center 0 s = s 0) (c : VertChain X 1) : vertHomotopy center 1 c = 0 := by
  have h : vertHomotopy center 1 = 0 := by
    apply vert_ext
    intro s
    rw [vertHomotopy_vertex]
    simp [vertSubdiv_one center hc, vertHomotopy]
  exact DFunLike.congr_fun h c

private abbrev VertSupported {X : Type*} {n : ℕ} (c : VertChain X n) (P : (Fin n → X) → Prop) :=
  ∀ s ∈ c.support, P s

private theorem vert_linear_support {X Y : Type*} {n : ℕ} {P : (Fin n → X) → Prop}
    {Q : Y → Prop} {c : VertChain X n} (L : VertChain X n →ₗ[ℤ] (Y →₀ ℤ))
    (hc : VertSupported c P) (hL : ∀ s, P s → ∀ t ∈ (L (vertex s)).support, Q t) :
    ∀ t ∈ (L c).support, Q t := by
  classical
  have hc' : c = ∑ s ∈ c.support, c s • vertex s := by
    ext t
    simp [Finsupp.single_apply, Finset.sum_apply, Finsupp.mem_support_iff, smul_ite, eq_comm]
  intro t ht
  rw [hc', map_sum] at ht
  obtain ⟨s, hs, hst⟩ := Finsupp.mem_support_finsetSum _ ht
  rw [map_smul] at hst
  exact hL s (hc s hs) t (by
    simp only [Finsupp.mem_support_iff, Finsupp.smul_apply] at hst ⊢
    exact fun e => hst (by rw [e, smul_zero]))

private theorem vertCone_support {X : Type*} {n : ℕ} (a : X) (c : VertChain X n)
    (s : Fin (n + 1) → X) (hs : s ∈ (vertCone a n c).support) :
    ∃ t ∈ c.support, s = Fin.cons a t := by
  classical
  by_contra! h
  exact vert_linear_support (P := fun t => t ∈ c.support) (Q := fun z => z ≠ s)
    (vertCone a n) (fun _ ht => ht) (by
      intro t ht z hz
      rw [vertCone_vertex, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hz
      exact hz ▸ (h t ht).symm) s hs rfl

private theorem vertSubdiv_step_support {X : Type*} (center : ∀ n, (Fin (n + 1) → X) → X)
    {n : ℕ} {s t : Fin (n + 2) → X} (ht : t ∈ (vertSubdiv center (n + 2) (vertex s)).support) :
    ∃ (i : Fin (n + 2)) (v : Fin (n + 1) → X),
      v ∈ (vertSubdiv center (n + 1) (vertex (s ∘ i.succAbove))).support ∧
      t = Fin.cons (center (n + 1) s) v := by
  classical
  rw [vertSubdiv_vertex, vertBoundary_vertex, map_sum] at ht
  have he (i : Fin (n + 2)) :
      vertCone (center (n + 1) s) (n + 1)
          (vertSubdiv center (n + 1) ((-1 : ℤ)^i.val • vertex (s ∘ i.succAbove))) =
        (-1 : ℤ)^i.val • vertCone (center (n + 1) s) (n + 1)
          (vertSubdiv center (n + 1) (vertex (s ∘ i.succAbove))) := by
    rw [map_smul, map_smul]
  simp only [map_sum, he] at ht
  obtain ⟨i, -, hi⟩ := Finsupp.mem_support_finsetSum _ ht
  obtain ⟨v, hv, he⟩ := vertCone_support (center (n + 1) s)
    (vertSubdiv center (n + 1) (vertex (s ∘ i.succAbove))) t (by
      simp only [Finsupp.mem_support_iff, Finsupp.smul_apply] at hi ⊢
      exact fun e => hi (by rw [e, smul_zero]))
  exact ⟨i, v, hv, he⟩

private theorem vertMap_support {X Y : Type*} {n : ℕ} (f : X → Y) (c : VertChain X n)
    (s : Fin n → Y) (hs : s ∈ (vertMap f n c).support) :
    ∃ t ∈ c.support, s = f ∘ t := by
  classical
  by_contra! h
  exact vert_linear_support (P := fun t => t ∈ c.support) (Q := fun z => z ≠ s)
    (vertMap f n) (fun _ ht => ht) (by
      intro t ht z hz
      rw [vertMap_vertex, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hz
      exact hz ▸ (h t ht).symm) s hs rfl

end AffineSubdivision

section SimplexAffine

private abbrev Delta (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

private noncomputable def affineTuple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : Convex ℝ D) {n : ℕ} (s : Fin (n + 1) → D) : C(Delta n, D) :=
  ⟨fun x => ⟨∑ i, x i • (s i : E), hD.sum_mem (fun i _ => stdSimplex.zero_le x i) (stdSimplex.sum_eq_one x)
    (fun i _ => (s i).property)⟩, Continuous.subtype_mk (by
      apply continuous_finset_sum
      intro i hi
      exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _⟩

private noncomputable def simplexTuple {n m : ℕ} (s : Fin (n + 1) → Delta m) :
    C(Delta n, Delta m) := affineTuple (convex_stdSimplex ℝ (Fin (m + 1))) s

private noncomputable def tupleCenter {m : ℕ} (n : ℕ) (s : Fin (n + 1) → Delta m) : Delta m :=
  simplexTuple s stdSimplex.barycenter

private theorem simplexTuple_id (n : ℕ) :
    simplexTuple (stdSimplex.vertex (S := ℝ) (X := Fin (n + 1))) = ContinuousMap.id (Delta n) := by
  ext x i
  change (∑ j : Fin (n + 1), x j • (Pi.single j 1 : Fin (n + 1) → ℝ)) i = x i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, eq_comm]

private theorem simplexTuple_comp {n m k : ℕ} (s : Fin (m + 1) → Delta k)
    (t : Fin (n + 1) → Delta m) :
    (simplexTuple s).comp (simplexTuple t) = simplexTuple (simplexTuple s ∘ t) := by
  ext x i
  change (∑ j : Fin (m + 1), (∑ l : Fin (n + 1), x l • (t l).val) j • (s j).val) i =
    (∑ l : Fin (n + 1), x l • (∑ j : Fin (m + 1), t l j • (s j).val)) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]
  rfl

private theorem tupleCenter_natural {m k : ℕ} (s : Fin (m + 1) → Delta k)
    (n : ℕ) (t : Fin (n + 1) → Delta m) :
    simplexTuple s (tupleCenter n t) = tupleCenter n (simplexTuple s ∘ t) :=
  DFunLike.congr_fun (simplexTuple_comp s t) _

private theorem simplexTuple_vertex_map {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) :
    ⇑(simplexTuple (stdSimplex.vertex (S := ℝ) ∘ f)) = stdSimplex.map f := by
  funext x
  ext i
  change (∑ j : Fin (n + 1), x j • (Pi.single (f j) 1 : Fin (m + 1) → ℝ)) i =
    FunOnFinite.linearMap ℝ ℝ f x.val i
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, eq_comm]
  rfl

private abbrev Sing (X : TopCat.{u}) (n : ℕ) := (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)

private noncomputable abbrev singEquiv (X : TopCat.{u}) (n : ℕ) :
    Sing X n ≃ C(Delta n, X) := X.toSSetObjEquiv _

private theorem singEquiv_δ {X : TopCat.{u}} {n : ℕ} (i : Fin (n + 2)) (s : Sing X (n + 1)) :
    ⇑(singEquiv X n ((TopCat.toSSet.obj X).δ i s)) =
      singEquiv X (n + 1) s ∘ stdSimplex.map i.succAbove := by
  rfl

private theorem singEquiv_map {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ} (s : Sing X n) :
    ⇑(singEquiv Y n ((TopCat.toSSet.map f).app _ s)) =
      f ∘ singEquiv X n s := by
  rfl

private noncomputable def affineSing {X : TopCat.{u}} {m n : ℕ} (s : C(Delta m, X))
    (t : Fin (n + 1) → Delta m) : Sing X n :=
  (singEquiv X n).symm (s.comp (simplexTuple t))

private theorem affineSing_vertex {X : TopCat.{u}} {n : ℕ} (s : Sing X n) :
    affineSing (singEquiv X n s) stdSimplex.vertex = s := by
  simp [affineSing, simplexTuple_id]

private theorem affineSing_face {X : TopCat.{u}} {m n : ℕ} (s : C(Delta m, X))
    (t : Fin (n + 2) → Delta m) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ i (affineSing s t) = affineSing s (t ∘ i.succAbove) := by
  apply (singEquiv X n).injective
  ext x
  change (⇑(singEquiv X n ((TopCat.toSSet.obj X).δ i (affineSing s t)))) x = _
  rw [singEquiv_δ, ← simplexTuple_vertex_map i.succAbove]
  simp only [Function.comp_apply, affineSing, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
  rw [show simplexTuple t (simplexTuple (stdSimplex.vertex ∘ i.succAbove) x) =
      simplexTuple (simplexTuple t ∘ (stdSimplex.vertex ∘ i.succAbove)) x from
        DFunLike.congr_fun (simplexTuple_comp t _) x]
  congr 2
  congr 1
  funext j
  apply Subtype.ext
  change ∑ k, (stdSimplex.vertex (S := ℝ) (i.succAbove j) : Delta (n + 1)) k • (t k).val =
    (t (i.succAbove j)).val
  simp [Pi.single_apply, ite_smul]

private theorem tupleCenter_closedBall {m n : ℕ} {c : (Fin (m + 1) → ℝ)} {d : ℝ}
    (s : Fin (n + 1) → Delta m) (hs : ∀ i, (s i).val ∈ Metric.closedBall c d) :
    (tupleCenter n s).val ∈ Metric.closedBall c d := by
  apply (convex_closedBall c d).sum_mem (fun i _ => stdSimplex.zero_le stdSimplex.barycenter i)
    (stdSimplex.sum_eq_one stdSimplex.barycenter) (fun i _ => hs i)

private theorem tupleCenter_dist {m n : ℕ} (s : Fin (n + 1) → Delta m) (d : ℝ)
    (hd : 0 ≤ d) (hs : ∀ i j, dist (s i) (s j) ≤ d) (j : Fin (n + 1)) :
    dist (tupleCenter n s) (s j) ≤ (n : ℝ) / (n + 1) * d := by
  let w : ℝ := ((n : ℝ) + 1)⁻¹
  have hw : 0 ≤ w := by positivity
  have hw' : ∑ i : Fin (n + 1), w = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)
  have hsum : ∑ i : Fin (n + 1), w • ((s i).val - (s j).val) =
      (tupleCenter n s).val - (s j).val := by
    have he : (tupleCenter n s).val = ∑ i, w • (s i).val := by
      change (∑ i, (stdSimplex.barycenter : Delta n) i • (s i).val) = _
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      change (↑(Fintype.card (Fin (n + 1))) : ℝ)⁻¹ = w
      simp [w]
    rw [he, Finset.sum_congr rfl (fun i _ => smul_sub w (s i).val (s j).val),
      Finset.sum_sub_distrib, ← Finset.sum_smul, hw', one_smul]
  rw [Subtype.dist_eq, dist_eq_norm, ← hsum]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i : Fin (n + 1), ‖w • ((s i).val - (s j).val)‖ =
        ∑ i ∈ Finset.univ.erase j, ‖w • ((s i).val - (s j).val)‖ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp
    _ ≤ ∑ _i ∈ Finset.univ.erase j, w * d := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_of_nonneg hw, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hs i j) hw
    _ = _ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
      simp [w, div_eq_mul_inv, mul_assoc]

private theorem tupleSubdiv_closedBall {m n : ℕ} {c : (Fin (m + 1) → ℝ)} {d : ℝ}
    (s t : Fin (n + 1) → Delta m) (hs : ∀ i, (s i).val ∈ Metric.closedBall c d)
    (ht : t ∈ (vertSubdiv tupleCenter (n + 1) (vertex s)).support) :
    ∀ i, (t i).val ∈ Metric.closedBall c d := by
  classical
  induction n with
  | zero =>
    have h0 (v : Fin 1 → Delta m) : tupleCenter 0 v = v 0 := by
      apply Subtype.ext
      change ∑ i, (stdSimplex.barycenter : Delta 0) i • (v i).val = _
      simp
    rw [vertSubdiv_one tupleCenter h0, Finsupp.support_single _ one_ne_zero] at ht
    obtain rfl := Finset.mem_singleton.mp ht
    exact hs
  | succ n ih =>
    obtain ⟨j, v, hv, rfl⟩ := vertSubdiv_step_support tupleCenter ht
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using tupleCenter_closedBall s hs
    · simpa using ih (s ∘ j.succAbove) v (fun k => hs (j.succAbove k)) hv k

private theorem tupleSubdiv_mesh {m n : ℕ} (s t : Fin (n + 1) → Delta m)
    (d : ℝ) (hd : 0 ≤ d) (hs : ∀ i j, dist (s i) (s j) ≤ d)
    (ht : t ∈ (vertSubdiv tupleCenter (n + 1) (vertex s)).support) :
    ∀ i j, dist (t i) (t j) ≤ (n : ℝ) / (n + 1) * d := by
  classical
  induction n with
  | zero =>
    intro i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  | succ n ih =>
    obtain ⟨k, v, hv, rfl⟩ := vertSubdiv_step_support tupleCenter ht
    have hcenter (i : Fin (n + 1)) :
        dist (v i) (tupleCenter (n + 1) s) ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * d :=
      tupleSubdiv_closedBall (s ∘ k.succAbove) v (fun j => by
        rw [Metric.mem_closedBall, ← Subtype.dist_eq, dist_comm]
        exact tupleCenter_dist s d hd hs _) hv i
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
        positivity
      · simpa [dist_comm] using hcenter j
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hcenter i
      · simp only [Fin.cons_succ]
        refine (ih (s ∘ k.succAbove) v (fun i j => hs _ _) hv i j).trans ?_
        apply mul_le_mul_of_nonneg_right _ hd
        push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

private theorem tupleSubdiv_iterate_mesh {m n : ℕ} (s : Fin (n + 1) → Delta m)
    (d : ℝ) (hd : 0 ≤ d) (hs : ∀ i j, dist (s i) (s j) ≤ d)
    (k : ℕ) (t : Fin (n + 1) → Delta m)
    (ht : t ∈ ((vertSubdiv tupleCenter (n + 1))^[k] (vertex s)).support) :
    ∀ i j, dist (t i) (t j) ≤ ((n : ℝ) / (n + 1))^k * d := by
  classical
  induction k generalizing t with
  | zero =>
    simp only [Function.iterate_zero_apply, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at ht
    simpa [ht] using hs
  | succ k ih =>
    simp only [Function.iterate_succ_apply', pow_succ] at ht ⊢
    rw [mul_comm (((n : ℝ) / (n + 1)) ^ k), mul_assoc]
    exact vert_linear_support (P := fun v => ∀ i j, dist (v i) (v j) ≤
        ((n : ℝ) / (n + 1))^k * d)
      (vertSubdiv tupleCenter (n + 1)) ih
      (fun v hv r hr => tupleSubdiv_mesh v r _ (by positivity) hv hr) t ht

end SimplexAffine

section SingCoordinates

private noncomputable abbrev intCoefficient := ModuleCat.of ℤ (ULift.{u} ℤ)

private abbrev freeChain (A : SSet.{u}) (n : ℕ) := A.obj (Opposite.op ⦋n⦌) →₀ ℤ

private abbrev singChain (X : TopCat.{u}) (n : ℕ) := freeChain (TopCat.toSSet.obj X) n

private theorem free_ext {A W : Type*} [AddCommGroup W] [Module ℤ W]
    {f g : (A →₀ ℤ) →ₗ[ℤ] W} (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f = g := by
  ext a
  simpa using h a

private noncomputable def chainCoordinates (A : SSet.{u}) (n : ℕ) :
    (A.chainComplex intCoefficient).X n ≃ₗ[ℤ] freeChain A n :=
  ((A.isColimitChainComplexXCofan intCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) (A.obj (Opposite.op ⦋n⦌)))).toLinearEquiv.trans
      (Finsupp.mapRange.linearEquiv ULift.moduleEquiv)

private theorem chainCoordinates_ι (A : SSet.{u}) {n : ℕ} (s : A.obj (Opposite.op ⦋n⦌)) :
    chainCoordinates A n (A.ιChainComplex (R := intCoefficient) s (ULift.up 1)) =
      Finsupp.single s 1 := by
  have h := (A.isColimitChainComplexXCofan intCoefficient n).comp_coconePointUniqueUpToIso_hom
    (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) (A.obj (Opposite.op ⦋n⦌))) ⟨s⟩
  have h' := congrArg (fun f => f (ULift.up (1 : ℤ))) h
  change _ = Finsupp.single s (ULift.up 1) at h'
  change (((A.isColimitChainComplexXCofan intCoefficient n).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) (A.obj (Opposite.op ⦋n⦌)))).hom)
      (A.ιChainComplex (R := intCoefficient) s (ULift.up 1)) =
        Finsupp.single s (ULift.up 1) at h'
  simp only [chainCoordinates, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
  change Finsupp.mapRange ULift.down (by rfl) _ = _
  calc
    _ = Finsupp.mapRange ULift.down (by rfl) (Finsupp.single s (ULift.up 1)) :=
      congrArg (Finsupp.mapRange ULift.down (by rfl)) h'
    _ = _ := by rw [Finsupp.mapRange_single]

private noncomputable def freeD (A : SSet.{u}) (n : ℕ) :
    freeChain A (n + 1) →ₗ[ℤ] freeChain A n :=
  (chainCoordinates A n).toLinearMap.comp (((A.chainComplex intCoefficient).d (n + 1) n).hom.comp
    (chainCoordinates A (n + 1)).symm.toLinearMap)

private theorem freeD_single (A : SSet.{u}) {n : ℕ} (s : A.obj (Opposite.op ⦋n + 1⦌)) :
    freeD A n (Finsupp.single s 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (A.δ i s) 1 := by
  have h := congrArg (fun f => chainCoordinates A n (f (ULift.up (1 : ℤ))))
    (A.ιChainComplex_d (R := intCoefficient) s)
  change chainCoordinates A n
    (((A.chainComplex intCoefficient).d (n + 1) n)
      (A.ιChainComplex (R := intCoefficient) s (ULift.up 1))) = _ at h
  simp only [freeD, LinearMap.comp_apply, LinearEquiv.coe_coe, ← chainCoordinates_ι A s,
    LinearEquiv.symm_apply_apply]
  convert h using 1
  change _ = chainCoordinates A n
    ((∑ i : Fin (n + 2), (-1 : ℤ)^i.val • A.ιChainComplex (R := intCoefficient) (A.δ i s)).hom
      (ULift.up 1))
  rw [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = chainCoordinates A n
    (((-1 : ℤ)^i.val) • A.ιChainComplex (R := intCoefficient) (A.δ i s) (ULift.up 1))
  rw [map_zsmul, chainCoordinates_ι]

private noncomputable abbrev freeMap {A B : SSet.{u}} (f : A ⟶ B) (n : ℕ) :
    freeChain A n →ₗ[ℤ] freeChain B n :=
  Finsupp.lmapDomain ℤ ℤ (f.app (Opposite.op ⦋n⦌))

private theorem chainCoordinates_map {A B : SSet.{u}} (f : A ⟶ B) (n : ℕ)
    (x : (A.chainComplex intCoefficient).X n) :
    chainCoordinates B n ((SSet.chainComplexMap f intCoefficient).f n x) =
      freeMap f n (chainCoordinates A n x) := by
  have h : ((chainCoordinates B n).toLinearMap.comp ((SSet.chainComplexMap f intCoefficient).f n).hom).comp
      (chainCoordinates A n).symm.toLinearMap = freeMap f n := by
    apply free_ext
    intro s
    have h := congrArg (fun f => f (ULift.up (1 : ℤ)))
      (SSet.ι_chainComplexMap_f A B f intCoefficient s)
    change ((SSet.chainComplexMap f intCoefficient).f n)
        (A.ιChainComplex (R := intCoefficient) s (ULift.up 1)) =
      B.ιChainComplex (R := intCoefficient) (f.app _ s) (ULift.up 1) at h
    have hs := (chainCoordinates A n).symm_apply_eq.mpr (chainCoordinates_ι A s).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hs, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    exact (congrArg (chainCoordinates B n) h).trans (chainCoordinates_ι B _)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    ] using DFunLike.congr_fun h (chainCoordinates A n x)

private noncomputable def affineChain {X : TopCat.{u}} {m : ℕ} (s : C(Delta m, X)) (n : ℕ) :
    VertChain (Delta m) (n + 1) →ₗ[ℤ] singChain X n :=
  Finsupp.lmapDomain ℤ ℤ (affineSing s)

private theorem affineChain_vertex {X : TopCat.{u}} {m n : ℕ} (s : C(Delta m, X))
    (t : Fin (n + 1) → Delta m) : affineChain s n (vertex t) = Finsupp.single (affineSing s t) 1 := by
  simp [affineChain, Finsupp.lmapDomain_apply]

private theorem affineChain_d {X : TopCat.{u}} {m : ℕ} (s : C(Delta m, X)) (n : ℕ)
    (c : VertChain (Delta m) (n + 2)) :
    freeD (TopCat.toSSet.obj X) n (affineChain s (n + 1) c) =
      affineChain s n (vertBoundary (n + 1) c) := by
  have h : (freeD (TopCat.toSSet.obj X) n).comp (affineChain s (n + 1)) =
      (affineChain s n).comp (vertBoundary (n + 1)) := by
    apply vert_ext
    intro t
    simp only [LinearMap.comp_apply, affineChain_vertex, freeD_single, vertBoundary_vertex, map_sum,
      map_smul, affineSing_face]
  exact DFunLike.congr_fun h c

private theorem affineChain_comp {X : TopCat.{u}} {m n : ℕ} (s : C(Delta m, X))
    (t : Fin (n + 1) → Delta m) (k : ℕ) (c : VertChain (Delta n) (k + 1)) :
    affineChain (s.comp (simplexTuple t)) k c = affineChain s k (vertMap (simplexTuple t) (k + 1) c) := by
  have h : affineChain (s.comp (simplexTuple t)) k =
      (affineChain s k).comp (vertMap (simplexTuple t) (k + 1)) := by
    apply vert_ext
    intro v
    simp only [LinearMap.comp_apply, affineChain_vertex, vertMap_vertex, affineSing,
      ContinuousMap.comp_assoc, simplexTuple_comp]
  exact DFunLike.congr_fun h c

end SingCoordinates


section SingularSubdivision

private noncomputable def singSubdiv (X : TopCat.{u}) (n : ℕ) :
    singChain X n →ₗ[ℤ] singChain X n :=
  Finsupp.linearCombination ℤ (fun s =>
    affineChain (singEquiv X n s) n (vertSubdiv tupleCenter (n + 1) (vertex stdSimplex.vertex)))

private noncomputable def singHomotopy (X : TopCat.{u}) (n : ℕ) :
    singChain X n →ₗ[ℤ] singChain X (n + 1) :=
  Finsupp.linearCombination ℤ (fun s =>
    affineChain (singEquiv X n s) (n + 1) (vertHomotopy tupleCenter (n + 1) (vertex stdSimplex.vertex)))

private theorem singSubdiv_affine {X : TopCat.{u}} {m : ℕ} (s : C(Delta m, X)) (n : ℕ)
    (c : VertChain (Delta m) (n + 1)) :
    singSubdiv X n (affineChain s n c) =
      affineChain s n (vertSubdiv tupleCenter (n + 1) c) := by
  have h : (singSubdiv X n).comp (affineChain s n) =
      (affineChain s n).comp (vertSubdiv tupleCenter (n + 1)) := by
    apply vert_ext
    intro t
    simp only [LinearMap.comp_apply, affineChain_vertex, singSubdiv, Finsupp.linearCombination_single,
      one_smul, affineSing, Equiv.apply_symm_apply, affineChain_comp, vertMap_subdiv _ _ _
        (tupleCenter_natural t), vertMap_vertex]
    congr 3
    funext i
    apply Subtype.ext
    change ∑ j, (stdSimplex.vertex (S := ℝ) i : Delta n) j • (t j).val = (t i).val
    simp [Pi.single_apply, ite_smul]
  exact DFunLike.congr_fun h c

private theorem singHomotopy_affine {X : TopCat.{u}} {m : ℕ} (s : C(Delta m, X)) (n : ℕ)
    (c : VertChain (Delta m) (n + 1)) :
    singHomotopy X n (affineChain s n c) =
      affineChain s (n + 1) (vertHomotopy tupleCenter (n + 1) c) := by
  have h : (singHomotopy X n).comp (affineChain s n) =
      (affineChain s (n + 1)).comp (vertHomotopy tupleCenter (n + 1)) := by
    apply vert_ext
    intro t
    simp only [LinearMap.comp_apply, affineChain_vertex, singHomotopy, Finsupp.linearCombination_single,
      one_smul, affineSing, Equiv.apply_symm_apply, affineChain_comp, vertMap_homotopy _ _ _
        (tupleCenter_natural t), vertMap_vertex]
    congr 3
    funext i
    apply Subtype.ext
    change ∑ j, (stdSimplex.vertex (S := ℝ) i : Delta n) j • (t j).val = (t i).val
    simp [Pi.single_apply, ite_smul]
  exact DFunLike.congr_fun h c

private theorem singSubdiv_d (X : TopCat.{u}) (n : ℕ) (c : singChain X (n + 1)) :
    freeD (TopCat.toSSet.obj X) n (singSubdiv X (n + 1) c) =
      singSubdiv X n (freeD (TopCat.toSSet.obj X) n c) := by
  have h : (freeD (TopCat.toSSet.obj X) n).comp (singSubdiv X (n + 1)) =
      (singSubdiv X n).comp (freeD (TopCat.toSSet.obj X) n) := by
    apply free_ext
    intro s
    have hs : affineChain (singEquiv X (n + 1) s) (n + 1) (vertex stdSimplex.vertex) =
        Finsupp.single s 1 := by rw [affineChain_vertex, affineSing_vertex]
    rw [← hs]
    simp only [LinearMap.comp_apply, singSubdiv_affine, affineChain_d, vertSubdiv_comm]
  exact DFunLike.congr_fun h c

private theorem singHomotopy_d (X : TopCat.{u}) (n : ℕ) (c : singChain X (n + 1)) :
    freeD (TopCat.toSSet.obj X) (n + 1) (singHomotopy X (n + 1) c) =
      c - singSubdiv X (n + 1) c - singHomotopy X n (freeD (TopCat.toSSet.obj X) n c) := by
  have h : (freeD (TopCat.toSSet.obj X) (n + 1)).comp (singHomotopy X (n + 1)) =
      LinearMap.id - singSubdiv X (n + 1) -
        (singHomotopy X n).comp (freeD (TopCat.toSSet.obj X) n) := by
    apply free_ext
    intro s
    have hs : affineChain (singEquiv X (n + 1) s) (n + 1) (vertex stdSimplex.vertex) =
        Finsupp.single s 1 := by rw [affineChain_vertex, affineSing_vertex]
    rw [← hs]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, singSubdiv_affine,
      singHomotopy_affine, affineChain_d, vertHomotopy_identity, map_sub]
  exact DFunLike.congr_fun h c

private theorem singSubdiv_zero (X : TopCat.{u}) (c : singChain X 0) : singSubdiv X 0 c = c := by
  have h : singSubdiv X 0 = LinearMap.id := by
    apply free_ext
    intro s
    simp only [singSubdiv, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply]
    rw [vertSubdiv_one tupleCenter (fun t => Subsingleton.elim _ _), affineChain_vertex, affineSing_vertex]
  exact DFunLike.congr_fun h c

private theorem singSubdiv_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c : singChain X n) :
    freeMap (TopCat.toSSet.map f) n (singSubdiv X n c) =
      singSubdiv Y n (freeMap (TopCat.toSSet.map f) n c) := by
  have h : (freeMap (TopCat.toSSet.map f) n).comp (singSubdiv X n) =
      (singSubdiv Y n).comp (freeMap (TopCat.toSSet.map f) n) := by
    apply free_ext
    intro s
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, singSubdiv,
      Finsupp.linearCombination_single, one_smul]
    unfold affineChain
    simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    apply Finsupp.mapDomain_congr
    intro t ht
    apply (singEquiv Y n).injective
    ext x
    simp [affineSing, singEquiv_map]
  exact DFunLike.congr_fun h c

private theorem singHomotopy_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c : singChain X n) :
    freeMap (TopCat.toSSet.map f) (n + 1) (singHomotopy X n c) =
      singHomotopy Y n (freeMap (TopCat.toSSet.map f) n c) := by
  have h : (freeMap (TopCat.toSSet.map f) (n + 1)).comp (singHomotopy X n) =
      (singHomotopy Y n).comp (freeMap (TopCat.toSSet.map f) n) := by
    apply free_ext
    intro s
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, singHomotopy,
      Finsupp.linearCombination_single, one_smul]
    unfold affineChain
    simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    apply Finsupp.mapDomain_congr
    intro t ht
    apply (singEquiv Y (n + 1)).injective
    ext x
    simp [affineSing, singEquiv_map]
  exact DFunLike.congr_fun h c

end SingularSubdivision


section SmallChains

open Filter

private def smallSimplex {X : TopCat.{u}} (U V : Set X) {n : ℕ}
    (s : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) : Prop :=
  range (singEquiv X n s) ⊆ U ∨ range (singEquiv X n s) ⊆ V

private abbrev SmallChain {X : TopCat.{u}} (U V : Set X) {n : ℕ} (c : singChain X n) :=
  ∀ s ∈ c.support, smallSimplex U V s

private theorem affineChain_support {X : TopCat.{u}} {m n : ℕ} (s : C(Delta m, X))
    (c : VertChain (Delta m) (n + 1)) (r : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌))
    (hr : r ∈ (affineChain s n c).support) :
    ∃ t ∈ c.support, affineSing s t = r := by
  classical
  by_contra h
  exact (Finsupp.mem_support_iff.mp hr)
    (Finsupp.mapDomain_of_not_mem_image_support h)

private theorem small_affine {X : TopCat.{u}} {m n : ℕ} {U V : Set X} (s : C(Delta m, X))
    (t : Fin (n + 1) → Delta m) (h : range s ⊆ U ∨ range s ⊆ V) :
    smallSimplex U V (affineSing s t) := by
  unfold smallSimplex affineSing
  rw [Equiv.apply_symm_apply]
  have hs : range (s.comp (simplexTuple t)) ⊆ range s := by
    rintro y ⟨z, rfl⟩
    exact ⟨simplexTuple t z, rfl⟩
  exact h.imp (hs.trans ·) (hs.trans ·)

private theorem finsupp_linear_support {A B : Type*} {P : A → Prop} {Q : B → Prop}
    {c : A →₀ ℤ} (L : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (hc : ∀ s ∈ c.support, P s)
    (hL : ∀ s, P s → ∀ t ∈ (L (Finsupp.single s 1)).support, Q t) :
    ∀ t ∈ (L c).support, Q t := by
  classical
  have hc' : c = ∑ s ∈ c.support, c s • Finsupp.single s 1 := by
    ext t
    simp [Finsupp.single_apply, Finset.sum_apply, Finsupp.mem_support_iff, eq_comm]
  intro t ht
  rw [hc', map_sum] at ht
  obtain ⟨s, hs, hst⟩ := Finsupp.mem_support_finsetSum _ ht
  rw [map_smul] at hst
  exact hL s (hc s hs) t (by
    simp only [Finsupp.mem_support_iff, Finsupp.smul_apply] at hst ⊢
    exact fun e => hst (by rw [e, smul_zero]))

private theorem singSubdiv_small {X : TopCat.{u}} {U V : Set X} {n : ℕ} {c : singChain X n}
    (hc : SmallChain U V c) : SmallChain U V (singSubdiv X n c) := by
  refine finsupp_linear_support _ hc ?_
  intro s hs t ht
  simp only [singSubdiv, Finsupp.linearCombination_single, one_smul] at ht
  obtain ⟨w, _, rfl⟩ := affineChain_support _ _ t ht
  exact small_affine _ _ hs

private theorem singHomotopy_small {X : TopCat.{u}} {U V : Set X} {n : ℕ} {c : singChain X n}
    (hc : SmallChain U V c) : SmallChain U V (singHomotopy X n c) := by
  refine finsupp_linear_support _ hc ?_
  intro s hs t ht
  simp only [singHomotopy, Finsupp.linearCombination_single, one_smul] at ht
  obtain ⟨w, _, rfl⟩ := affineChain_support _ _ t ht
  exact small_affine _ _ hs

private theorem singSubdiv_iterate_affine {X : TopCat.{u}} {m : ℕ} (s : C(Delta m, X))
    (n k : ℕ) (c : VertChain (Delta m) (n + 1)) :
    ((singSubdiv X n)^[k]) (affineChain s n c) =
      affineChain s n ((vertSubdiv tupleCenter (n + 1))^[k] c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, singSubdiv_affine]

private lemma simplexTuple_mem_ball {m n : ℕ} (t : Fin (n + 1) → Delta m) (x : Delta n)
    (z : Delta m) (d : ℝ) (ht : ∀ i, dist (t i) z < d) :
    simplexTuple t x ∈ Metric.ball z d :=
  (convex_ball z.val d).sum_mem (fun i _ => stdSimplex.zero_le x i)
    (stdSimplex.sum_eq_one x) (fun i _ => ht i)

private theorem singSubdiv_eventually_small_simplex {X : TopCat.{u}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {n : ℕ}
    (s : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) :
    ∀ᶠ k : ℕ in atTop, SmallChain U V (((singSubdiv X n)^[k]) (Finsupp.single s 1)) := by
  let σ := singEquiv X n s
  let W : Set (Set (Delta n)) := {σ ⁻¹' U, σ ⁻¹' V}
  have hW (w : Set (Delta n)) (hw : w ∈ W) : IsOpen w := by
    change w = σ ⁻¹' U ∨ w ∈ ({σ ⁻¹' V} : Set (Set (Delta n))) at hw
    rcases hw with rfl | hw
    · exact hU.preimage σ.continuous
    · obtain rfl := Set.mem_singleton_iff.mp hw
      exact hV.preimage σ.continuous
  have hcover : (univ : Set (Delta n)) ⊆ ⋃₀ W := by
    intro x _
    have hx : σ x ∈ U ∪ V := hUV.symm ▸ mem_univ _
    rcases hx with hx | hx
    · exact mem_sUnion_of_mem (show x ∈ σ ⁻¹' U from hx) (Or.inl rfl)
    · exact mem_sUnion_of_mem (show x ∈ σ ⁻¹' V from hx) (Or.inr rfl)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ hW hcover
  have hratio : (n : ℝ) / (n + 1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ hratio
  refine eventually_atTop.mpr ⟨k, fun l hl => ?_⟩
  have hσ : affineChain σ n (vertex stdSimplex.vertex) = Finsupp.single s 1 := by
    rw [affineChain_vertex, affineSing_vertex]
  rw [← hσ, singSubdiv_iterate_affine]
  intro r hr
  obtain ⟨t, ht, rfl⟩ := affineChain_support _ _ r hr
  obtain ⟨w, hw, hwt⟩ := hball (t 0) (mem_univ _)
  have hdist (i j : Fin (n + 1)) :
      dist (stdSimplex.vertex i : Delta n) (stdSimplex.vertex j : Delta n) ≤ 1 := by
    exact (Metric.dist_le_diam_of_mem (bounded_stdSimplex _) (stdSimplex.vertex i).property
      (stdSimplex.vertex j).property).trans diam_stdSimplex_le
  have hmesh := tupleSubdiv_iterate_mesh (stdSimplex.vertex (S := ℝ)) 1 zero_le_one hdist l t ht
  have hrange : range (simplexTuple t) ⊆ w := by
    rintro _ ⟨x, rfl⟩
    apply hwt
    apply simplexTuple_mem_ball
    intro i
    refine (hmesh i 0).trans_lt ?_
    rw [mul_one]
    exact (pow_le_pow_of_le_one (by positivity) hratio.le hl).trans_lt hk
  change w = σ ⁻¹' U ∨ w ∈ ({σ ⁻¹' V} : Set (Set (Delta n))) at hw
  unfold smallSimplex affineSing
  rw [Equiv.apply_symm_apply]
  rcases hw with rfl | hw
  · exact Or.inl (by rintro _ ⟨x, rfl⟩; exact hrange (mem_range_self x))
  · obtain rfl := Set.mem_singleton_iff.mp hw
    exact Or.inr (by rintro _ ⟨x, rfl⟩; exact hrange (mem_range_self x))

private noncomputable def iteratedSubdivision (X : TopCat.{u}) (n : ℕ) (k : ℕ) :
    singChain X n →ₗ[ℤ] singChain X n :=
  (singSubdiv X n)^k

private lemma iteratedSubdivision_apply (X : TopCat.{u}) (n k : ℕ) (c : singChain X n) :
    iteratedSubdivision X n k c = ((singSubdiv X n)^[k]) c :=
  Module.End.pow_apply _ _ _

private theorem singSubdiv_eventually_small {X : TopCat.{u}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {n : ℕ}
    (c : singChain X n) :
    ∀ᶠ k : ℕ in atTop, SmallChain U V (((singSubdiv X n)^[k]) c) := by
  have h := c.support.eventually_all.mpr (fun s _ => singSubdiv_eventually_small_simplex hU hV hUV s)
  filter_upwards [h] with k hk
  rw [← iteratedSubdivision_apply]
  exact finsupp_linear_support (P := fun s => s ∈ c.support) _ (fun _ hs => hs) (fun s hs => by
    rw [iteratedSubdivision_apply]
    exact hk s hs)

end SmallChains


section SmallQuasiIso

open Filter

private theorem shortComplex_homology_iso {A B : ShortComplex (ModuleCat.{u} ℤ)} (f : A ⟶ B)
    (hsurj : ∀ b : B.X₂, B.g b = 0 → ∃ a : A.X₂, A.g a = 0 ∧
      ∃ c : B.X₁, B.f c = b - f.τ₂ a)
    (hker : ∀ a : A.X₂, A.g a = 0 → (∃ c : B.X₁, B.f c = f.τ₂ a) →
      ∃ c : A.X₁, A.f c = a) :
    IsIso (ShortComplex.homologyMap f) := by
  have getCycle (S : ShortComplex (ModuleCat.{u} ℤ)) (x : S.X₂) (hx : S.g x = 0) :
      ∃ z : S.cycles, S.iCycles z = x := by
    let z : S.moduleCatLeftHomologyData.K := ⟨x, hx⟩
    refine ⟨S.moduleCatCyclesIso.inv z, ?_⟩
    exact congrArg (fun k => k z) S.moduleCatCyclesIso_inv_iCycles
  have cycleZero (S : ShortComplex (ModuleCat.{u} ℤ)) (z : S.cycles) :
      S.g (S.iCycles z) = 0 := by
    exact congrArg (fun k : S.cycles ⟶ S.X₃ => k z) S.iCycles_g
  have liftH (S : ShortComplex (ModuleCat.{u} ℤ)) : Function.Surjective S.homologyπ :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have liftB (S : ShortComplex (ModuleCat.{u} ℤ)) (z : S.cycles) :
      S.homologyπ z = 0 → ∃ c : S.X₁, S.toCycles c = z := by
    have e : (ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ S.homologyIsCokernel
    exact (ShortComplex.moduleCat_exact_iff _).mp e z
  have πcomp (z : A.cycles) :
      ShortComplex.homologyMap f (A.homologyπ z) = B.homologyπ (ShortComplex.cyclesMap f z) :=
    congrArg (fun k => k z) (ShortComplex.homologyπ_naturality f)
  have icomp (z : A.cycles) : B.iCycles (ShortComplex.cyclesMap f z) = f.τ₂ (A.iCycles z) :=
    congrArg (fun k => k z) (ShortComplex.cyclesMap_i f)
  have tocomp (S : ShortComplex (ModuleCat.{u} ℤ)) (c : S.X₁) :
      S.iCycles (S.toCycles c) = S.f c :=
    congrArg (fun k => k c) S.toCycles_i
  have πzero (S : ShortComplex (ModuleCat.{u} ℤ)) (c : S.X₁) :
      S.homologyπ (S.toCycles c) = 0 :=
    congrArg (fun k : S.X₁ ⟶ S.homology => k c) S.toCycles_comp_homologyπ
  have iinj (S : ShortComplex (ModuleCat.{u} ℤ)) : Function.Injective S.iCycles :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply (injective_iff_map_eq_zero (ShortComplex.homologyMap f).hom).mpr
    intro a ha
    obtain ⟨z, rfl⟩ := liftH A a
    have hz : B.homologyπ (ShortComplex.cyclesMap f z) = 0 := (πcomp z).symm.trans ha
    obtain ⟨c, hc⟩ := liftB B _ hz
    obtain ⟨d, hd⟩ := hker (A.iCycles z) (cycleZero A z)
      ⟨c, (tocomp B c).symm.trans ((congrArg B.iCycles hc).trans (icomp z))⟩
    have he : A.toCycles d = z := iinj A ((tocomp A d).trans hd)
    rw [← he]
    exact πzero A d
  · intro b
    obtain ⟨z, rfl⟩ := liftH B b
    obtain ⟨a, ha, c, hc⟩ := hsurj (B.iCycles z) (cycleZero B z)
    obtain ⟨w, hw⟩ := getCycle A a ha
    refine ⟨A.homologyπ w, ?_⟩
    rw [πcomp]
    have he : B.toCycles c = z - ShortComplex.cyclesMap f w := by
      apply iinj B
      rw [tocomp, show B.iCycles (z - ShortComplex.cyclesMap f w) =
        B.iCycles z - B.iCycles (ShortComplex.cyclesMap f w) from map_sub B.iCycles.hom _ _,
        icomp, hw]
      exact hc
    have hzero := πzero B c
    rw [he, show B.homologyπ (z - ShortComplex.cyclesMap f w) =
      B.homologyπ z - B.homologyπ (ShortComplex.cyclesMap f w) from map_sub B.homologyπ.hom _ _] at hzero
    exact (sub_eq_zero.mp hzero).symm

private theorem freeD_freeD (A : SSet.{u}) (n : ℕ) (z : freeChain A (n + 2)) :
    freeD A n (freeD A (n + 1) z) = 0 := by
  simp only [freeD, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have h := congrArg (fun f : (A.chainComplex intCoefficient).X (n + 2) ⟶
    (A.chainComplex intCoefficient).X n => f ((chainCoordinates A (n + 2)).symm z))
    ((A.chainComplex intCoefficient).d_comp_d (n + 2) (n + 1) n)
  exact (congrArg (chainCoordinates A n) h).trans (map_zero _)

private theorem singSubdiv_iterate_d (X : TopCat.{u}) (n k : ℕ) (z : singChain X (n + 1)) :
    freeD (TopCat.toSSet.obj X) n (((singSubdiv X (n + 1))^[k]) z) =
      ((singSubdiv X n)^[k]) (freeD (TopCat.toSSet.obj X) n z) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', singSubdiv_d, ih]

private theorem singSubdiv_iterate_zero (X : TopCat.{u}) (n k : ℕ) :
    ((singSubdiv X n)^[k]) 0 = 0 := by
  rw [← iteratedSubdivision_apply, map_zero]

private theorem small_sub {X : TopCat.{u}} {U V : Set X} {n : ℕ} {a b : singChain X n}
    (ha : SmallChain U V a) (hb : SmallChain U V b) : SmallChain U V (a - b) := by
  intro s hs
  by_contra h
  have h₁ : a s = 0 := not_not.mp (mt (Finsupp.mem_support_iff.mpr) (fun h₁ => h (ha s h₁)))
  have h₂ : b s = 0 := not_not.mp (mt (Finsupp.mem_support_iff.mpr) (fun h₂ => h (hb s h₂)))
  exact (Finsupp.mem_support_iff.mp hs) (by rw [Finsupp.sub_apply, h₁, h₂, sub_zero])

private theorem singSubdiv_iterate_homologous {X : TopCat.{u}} (n k : ℕ)
    (z : singChain X (n + 1)) (hz : freeD (TopCat.toSSet.obj X) n z = 0) :
    ∃ c : singChain X (n + 2),
      freeD (TopCat.toSSet.obj X) (n + 1) c = z - ((singSubdiv X (n + 1))^[k]) z ∧
      ∀ U V : Set X, SmallChain U V z → SmallChain U V c := by
  induction k with
  | zero =>
    exact ⟨0, by simp, by simp [SmallChain]⟩
  | succ k ih =>
    obtain ⟨c, hc, hcsmall⟩ := ih
    refine ⟨singHomotopy X (n + 1) z + singSubdiv X (n + 2) c, ?_, ?_⟩
    · rw [map_add, singHomotopy_d, hz, map_zero, sub_zero, singSubdiv_d, hc, map_sub,
        Function.iterate_succ_apply']
      abel
    · intro U V hs t ht
      have h : t ∈ (singHomotopy X (n + 1) z).support ∨
          t ∈ (singSubdiv X (n + 2) c).support := by
        by_contra! h
        exact (Finsupp.mem_support_iff.mp ht) (by
          rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp h.1,
            Finsupp.notMem_support_iff.mp h.2, add_zero])
      exact h.elim (singHomotopy_small hs t) (singSubdiv_small (hcsmall U V hs) t)

end SmallQuasiIso


section SmallSSet

open Filter

private noncomputable abbrev singularChains (A : SSet.{u}) := A.chainComplex intCoefficient.{u}

private noncomputable abbrev singularChainsMap {A B : SSet.{u}} (f : A ⟶ B) :
    singularChains A ⟶ singularChains B := SSet.chainComplexMap f intCoefficient.{u}

private noncomputable abbrev singularSet (X : TopCat.{u}) := TopCat.toSSet.obj X

private def setInclusion {X : TopCat.{u}} {U V : Set X} (h : U ⊆ V) : TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_induced_rng.2 continuous_subtype_val⟩

private def setEmbedding {X : TopCat.{u}} (U : Set X) : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private noncomputable def subSingular {X : TopCat.{u}} (U : Set X) : (singularSet X).Subcomplex :=
  Subfunctor.range (TopCat.toSSet.map (setEmbedding U))

private theorem subSingular_mem {X : TopCat.{u}} (U : Set X) (i : SimplexCategoryᵒᵖ)
    (s : (singularSet X).obj i) :
    s ∈ (subSingular U).obj i ↔ range (TopCat.toSSetObjEquiv X i s) ⊆ U := by
  constructor
  · rintro ⟨t, rfl⟩ _ ⟨x, rfl⟩
    exact (TopCat.toSSetObjEquiv (TopCat.of U) i t x).property
  · intro hs
    let σ := TopCat.toSSetObjEquiv X i s
    let t := (TopCat.toSSetObjEquiv (TopCat.of U) i).symm
      ⟨fun x => ⟨σ x, hs (mem_range_self x)⟩, σ.continuous.subtype_mk _⟩
    refine ⟨t, (TopCat.toSSetObjEquiv X i).injective ?_⟩
    apply ContinuousMap.ext
    intro x
    change ((TopCat.toSSetObjEquiv (TopCat.of U) i t x).val) =
      TopCat.toSSetObjEquiv X i s x
    simp [t, σ]

private theorem subSingular_inf {X : TopCat.{u}} (U V : Set X) :
    subSingular (U ∩ V) = subSingular U ⊓ subSingular V := by
  ext i s
  change s ∈ (subSingular (U ∩ V)).obj i ↔
    s ∈ (subSingular U).obj i ∧ s ∈ (subSingular V).obj i
  simp only [subSingular_mem, subset_inter_iff]

private noncomputable abbrev smallSet {X : TopCat.{u}} (U V : Set X) :
    (singularSet X).Subcomplex := subSingular U ⊔ subSingular V

private theorem smallSet_mem {X : TopCat.{u}} (U V : Set X) (n : ℕ)
    (s : (singularSet X).obj (Opposite.op ⦋n⦌)) :
    s ∈ (smallSet U V).obj (Opposite.op ⦋n⦌) ↔ smallSimplex U V s := by
  change (s ∈ (subSingular U).obj (Opposite.op ⦋n⦌) ∨
    s ∈ (subSingular V).obj (Opposite.op ⦋n⦌)) ↔ _
  simp only [subSingular_mem, smallSimplex, singEquiv]

private theorem smallSet_chain_injective {X : TopCat.{u}} (U V : Set X) (n : ℕ) :
    Function.Injective ((singularChainsMap (smallSet U V).ι).f n) := by
  intro x y h
  apply (chainCoordinates (smallSet U V).toSSet n).injective
  have hi : Function.Injective ((smallSet U V).ι.app (Opposite.op ⦋n⦌)) := Subtype.val_injective
  exact Finsupp.mapDomain_injective hi
    ((chainCoordinates_map (smallSet U V).ι n x).symm.trans
      ((congrArg (chainCoordinates (singularSet X) n) h).trans (chainCoordinates_map (smallSet U V).ι n y)))

private theorem smallSet_chain_range {X : TopCat.{u}} (U V : Set X) (n : ℕ)
    (x : (singularChains (singularSet X)).X n) :
    x ∈ range ((singularChainsMap (smallSet U V).ι).f n) ↔
      SmallChain U V (chainCoordinates (singularSet X) n x) := by
  let A := smallSet U V
  constructor
  · rintro ⟨y, rfl⟩
    rw [chainCoordinates_map]
    intro s hs
    apply (smallSet_mem U V n s).mp
    by_contra h
    exact (Finsupp.mem_support_iff.mp hs) (Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨⟨t, ht⟩, rfl⟩
      exact h ht))
  · intro h
    let f : A.obj (Opposite.op ⦋n⦌) → (singularSet X).obj (Opposite.op ⦋n⦌) := Subtype.val
    obtain ⟨z, hz⟩ := (Finsupp.mem_range_mapDomain_iff f Subtype.val_injective
      (chainCoordinates (singularSet X) n x)).mpr (by
        intro s hs
        apply Finsupp.notMem_support_iff.mp
        intro h'
        exact hs ⟨⟨s, (smallSet_mem U V n s).mpr (h s h')⟩, rfl⟩)
    refine ⟨(chainCoordinates A.toSSet n).symm z, (chainCoordinates (singularSet X) n).injective ?_⟩
    rw [chainCoordinates_map]
    change Finsupp.mapDomain f (chainCoordinates A.toSSet n ((chainCoordinates A.toSSet n).symm z)) = _
    exact (congrArg (Finsupp.mapDomain f) ((chainCoordinates A.toSSet n).apply_symm_apply z)).trans hz

private theorem freeD_coordinates (A : SSet.{u}) (n : ℕ) (x : (singularChains A).X (n + 1)) :
    freeD A n (chainCoordinates A (n + 1) x) =
      chainCoordinates A n ((singularChains A).d (n + 1) n x) := by
  simp only [freeD, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

private theorem smallSet_homology_iso {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (singularChainsMap (smallSet U V).ι) (n + 1)) := by
  let B := singularSet X
  let K := singularChains (smallSet U V).toSSet
  let L := singularChains B
  let f : K ⟶ L := singularChainsMap (smallSet U V).ι
  let e := chainCoordinates B
  have comm (m : ℕ) (z : K.X (m + 1)) :
      L.d (m + 1) m (f.f (m + 1) z) = f.f m (K.d (m + 1) m z) :=
    congrArg (fun k => k z) (f.comm (m + 1) m)
  have inj (m : ℕ) : Function.Injective (f.f m) := smallSet_chain_injective U V m
  have rng (m : ℕ) (z : L.X m) : (∃ y : K.X m, f.f m y = z) ↔ SmallChain U V (e m z) :=
    smallSet_chain_range U V m z
  have d_coord (m : ℕ) (x : L.X (m + 1)) :
      freeD B m (e (m + 1) x) = e m (L.d (m + 1) m x) :=
    freeD_coordinates B m x
  let C := ModuleCat.{u} ℤ
  let c := ComplexShape.down ℕ
  let P := HomologicalComplex.shortComplexFunctor' C c (n + 2) (n + 1) n
  let eF := HomologicalComplex.homologyFunctorIso' C c (n + 2) (n + 1) n
    ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)
  change IsIso ((HomologicalComplex.homologyFunctor C c (n + 1)).map f)
  apply (NatIso.isIso_map_iff eF f).mpr
  change IsIso (ShortComplex.homologyMap (P.map f))
  apply shortComplex_homology_iso
  · change ∀ b : L.X (n + 1), L.d (n + 1) n b = 0 → ∃ a : K.X (n + 1),
      K.d (n + 1) n a = 0 ∧ ∃ c : L.X (n + 2), L.d (n + 2) (n + 1) c = b - f.f (n + 1) a
    intro b hb
    let z := e (n + 1) b
    have hz : freeD B n z = 0 := by rw [d_coord, hb, map_zero]
    obtain ⟨k, hk⟩ := (singSubdiv_eventually_small hU hV hUV z).exists
    obtain ⟨a, ha⟩ := (rng (n + 1) ((e (n + 1)).symm (((singSubdiv X (n + 1))^[k]) z))).mpr (by
      rw [LinearEquiv.apply_symm_apply]
      exact hk)
    have ha' : e (n + 1) (f.f (n + 1) a) = ((singSubdiv X (n + 1))^[k]) z := by
      rw [ha, LinearEquiv.apply_symm_apply]
    refine ⟨a, ?_, ?_⟩
    · apply inj n
      apply (e n).injective
      rw [← comm, ← d_coord, ha', singSubdiv_iterate_d, hz, singSubdiv_iterate_zero,
        show f.f n 0 = 0 from map_zero (f.f n).hom, map_zero]
    · obtain ⟨c, hc, _⟩ := singSubdiv_iterate_homologous n k z hz
      refine ⟨(e (n + 2)).symm c, (e (n + 1)).injective ?_⟩
      rw [← d_coord, LinearEquiv.apply_symm_apply, hc, map_sub, ha']
  · change ∀ a : K.X (n + 1), K.d (n + 1) n a = 0 →
      (∃ c : L.X (n + 2), L.d (n + 2) (n + 1) c = f.f (n + 1) a) →
      ∃ d : K.X (n + 2), K.d (n + 2) (n + 1) d = a
    rintro a ha ⟨c, hc⟩
    let z := e (n + 1) (f.f (n + 1) a)
    have hz : freeD B n z = 0 := by
      rw [d_coord, comm, ha, show f.f n 0 = 0 from map_zero (f.f n).hom, map_zero]
    obtain ⟨k, hk⟩ := (singSubdiv_eventually_small hU hV hUV (e (n + 2) c)).exists
    obtain ⟨q, hq, hqsmall⟩ := singSubdiv_iterate_homologous n k z hz
    have hs : SmallChain U V z := (rng _ _).mp ⟨a, rfl⟩
    let b := ((singSubdiv X (n + 2))^[k]) (e (n + 2) c)
    obtain ⟨d, hd⟩ := (rng (n + 2) ((e (n + 2)).symm (q + b))).mpr (by
      rw [LinearEquiv.apply_symm_apply]
      intro t ht
      by_cases h : t ∈ q.support
      · exact hqsmall U V hs t h
      · apply hk t
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.notMem_support_iff.mp h, zero_add] at ht
        exact Finsupp.mem_support_iff.mpr ht)
    refine ⟨d, inj (n + 1) ((e (n + 1)).injective ?_)⟩
    rw [← comm, ← d_coord, hd, LinearEquiv.apply_symm_apply, map_add, hq]
    change z - _ + freeD B (n + 1) (((singSubdiv X (n + 2))^[k]) (e (n + 2) c)) = z
    rw [singSubdiv_iterate_d, d_coord, hc, sub_add_cancel]

end SmallSSet


section MayerVietoris

open CategoryTheory.Preadditive

private noncomputable abbrev inclusionLeft {X : TopCat.{u}} (U V : Set X) :
    singularSet (TopCat.of (U ∩ V : Set X)) ⟶ singularSet (TopCat.of U) :=
  TopCat.toSSet.map (setInclusion (inter_subset_left : U ∩ V ⊆ U))

private noncomputable abbrev inclusionRight {X : TopCat.{u}} (U V : Set X) :
    singularSet (TopCat.of (U ∩ V : Set X)) ⟶ singularSet (TopCat.of V) :=
  TopCat.toSSet.map (setInclusion (inter_subset_right : U ∩ V ⊆ V))

private theorem singularSet_mono_of_injective {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : Function.Injective f) : Mono (TopCat.toSSet.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro i
  rw [CategoryTheory.mono_iff_injective]
  intro a b h
  apply (TopCat.toSSetObjEquiv X i).injective
  apply ContinuousMap.ext
  intro x
  exact hf (congrArg (fun z => TopCat.toSSetObjEquiv Y i z x) h)

private noncomputable def subSingularIso {X : TopCat.{u}} (U : Set X) :
    singularSet (TopCat.of U) ≅ (subSingular U).toSSet := by
  haveI : Mono (TopCat.toSSet.map (setEmbedding U)) :=
    singularSet_mono_of_injective _ Subtype.val_injective
  change singularSet (TopCat.of U) ≅ (Subfunctor.range
    (TopCat.toSSet.map (setEmbedding U))).toFunctor
  exact asIso (Subfunctor.toRange (TopCat.toSSet.map (setEmbedding U)))

private theorem subSingularIso_hom_ι {X : TopCat.{u}} (U : Set X) :
    (subSingularIso U).hom ≫ (subSingular U).ι = TopCat.toSSet.map (setEmbedding U) :=
  by rw [subSingularIso]; exact Subfunctor.toRange_ι _

private noncomputable abbrev smallInl {X : TopCat.{u}} (U V : Set X) :
    singularSet (TopCat.of U) ⟶ (smallSet U V).toSSet :=
  (subSingularIso U).hom ≫ SSet.Subcomplex.homOfLE le_sup_left

private noncomputable abbrev smallInr {X : TopCat.{u}} (U V : Set X) :
    singularSet (TopCat.of V) ⟶ (smallSet U V).toSSet :=
  (subSingularIso V).hom ≫ SSet.Subcomplex.homOfLE le_sup_right

private theorem smallSingular_pushout {X : TopCat.{u}} (U V : Set X) :
    IsPushout (inclusionLeft U V) (inclusionRight U V) (smallInl U V) (smallInr U V) := by
  let sq : SSet.Subcomplex.BicartSq (subSingular (U ∩ V)) (subSingular U) (subSingular V)
      (smallSet U V) :=
    { inf_eq := (subSingular_inf U V).symm
      sup_eq := rfl }
  refine sq.isPushout.of_iso' (subSingularIso (U ∩ V)) (subSingularIso U)
    (subSingularIso V) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono (subSingular U).ι, Category.assoc, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, subSingularIso_hom_ι, subSingularIso_hom_ι, ← Functor.map_comp]
    rfl
  · rw [← cancel_mono (subSingular V).ι, Category.assoc, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, subSingularIso_hom_ι, subSingularIso_hom_ι, ← Functor.map_comp]
    rfl
  · simp
  · simp

private theorem smallSingular_chain_pushout {X : TopCat.{u}} (U V : Set X) (n : ℕ) :
    IsPushout ((singularChainsMap (inclusionLeft U V)).f n)
      ((singularChainsMap (inclusionRight U V)).f n)
      ((singularChainsMap (smallInl U V)).f n) ((singularChainsMap (smallInr U V)).f n) := by
  let F := ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (Opposite.op ⦋n⦌)) ⋙
    sigmaConst.obj intCoefficient.{u}
  exact (smallSingular_pushout U V).map F

private theorem singularChainsMap_f_injective {A B : SSet.{u}} {f : A ⟶ B} [Mono f]
    (n : ℕ) : Function.Injective ((singularChainsMap f).f n) := by
  intro x y h
  have hi : Function.Injective (f.app (Opposite.op ⦋n⦌)) :=
    (CategoryTheory.mono_iff_injective _).mp (by rw [NatTrans.mono_iff_mono_app] at ‹Mono f›; exact ‹∀ _, Mono _› _)
  apply (chainCoordinates A n).injective
  exact Finsupp.mapDomain_injective hi
    ((chainCoordinates_map f n x).symm.trans ((congrArg (chainCoordinates B n) h).trans
      (chainCoordinates_map f n y)))

private theorem pushoutShortExact {E : Type*} [Category E] [Abelian E] {A B C D : E}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D} [Mono f]
    (h : IsPushout f g i j) :
    (ShortComplex.mk (biprod.lift f (-g)) (biprod.desc i j)
      (by rw [biprod.lift_desc, neg_comp, h.w, add_neg_cancel])).ShortExact := by
  let S : ShortComplex E := ShortComplex.mk (biprod.lift f (-g)) (biprod.desc i j)
    (by rw [biprod.lift_desc, neg_comp, h.w, add_neg_cancel])
  have he : Abelian.BiproductToPushoutIsCokernel.biproductToPushout f g ≫ h.isoPushout.inv = S.g := by
    apply biprod.hom_ext'
    · simp only [S, biprod.inl_desc]
      change biprod.inl ≫ biprod.desc (pushout.inl f g) (pushout.inr f g) ≫ h.isoPushout.inv = i
      rw [← Category.assoc, biprod.inl_desc, h.inl_isoPushout_inv]
    · simp only [S, biprod.inr_desc]
      change biprod.inr ≫ biprod.desc (pushout.inl f g) (pushout.inr f g) ≫ h.isoPushout.inv = j
      rw [← Category.assoc, biprod.inr_desc, h.inr_isoPushout_inv]
  have hc : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    IsColimit.ofIsoColimit (Abelian.BiproductToPushoutIsCokernel.isColimitBiproductToPushout f g)
      (Cofork.ext h.isoPushout.symm he)
  refine ShortComplex.ShortExact.mk' (S.exact_of_g_is_cokernel hc) ?_ (epi_of_isColimit_cofork hc)
  exact mono_of_mono_fac (biprod.lift_fst f (-g))

private noncomputable def smallCoverShortComplex {X : TopCat.{u}} (U V : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk
    (biprod.lift (singularChainsMap (inclusionLeft U V)) (-singularChainsMap (inclusionRight U V)))
    (biprod.desc (singularChainsMap (smallInl U V)) (singularChainsMap (smallInr U V)))
    (by rw [biprod.lift_desc, neg_comp, ← Functor.map_comp, ← Functor.map_comp,
      (smallSingular_pushout U V).w, add_neg_cancel])

private theorem smallCoverShortExact {X : TopCat.{u}} (U V : Set X) :
    (smallCoverShortComplex U V).ShortExact := by
  let f := singularChainsMap (inclusionLeft U V)
  let g := singularChainsMap (inclusionRight U V)
  let i := singularChainsMap (smallInl U V)
  let j := singularChainsMap (smallInr U V)
  have h : f ≫ i = g ≫ j := by
    change singularChainsMap _ ≫ singularChainsMap _ = singularChainsMap _ ≫ singularChainsMap _
    rw [← Functor.map_comp, ← Functor.map_comp, (smallSingular_pushout U V).w]
  have hp : IsPushout f g i j := by
    refine { w := h, isColimit' := ⟨?_⟩ }
    apply HomologicalComplex.isColimitOfEval
    intro n
    exact (PushoutCocone.isColimitMapCoconeEquiv _ _).symm
      (smallSingular_chain_pushout U V n).isColimit
  have : Mono (inclusionLeft U V) := singularSet_mono_of_injective _ (by
    intro x y h
    exact Subtype.ext (congrArg (fun z : U => z.val) h))
  have : Mono f := HomologicalComplex.mono_of_mono_f f fun n =>
    (ModuleCat.mono_iff_injective _).mpr (singularChainsMap_f_injective n)
  exact pushoutShortExact hp


private def coverRestrict {X Y : TopCat.{u}} (f : X ⟶ Y) {U : Set X} {V : Set Y}
    (h : MapsTo f U V) : TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨f x.val, h x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem coverRestrict_square {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y} (hU : MapsTo f U U') (hV : MapsTo f V V')
    (i : U ⊆ V) (i' : U' ⊆ V') :
    setInclusion i ≫ coverRestrict f hV = coverRestrict f hU ≫ setInclusion i' := rfl

private noncomputable def smallSingularMap {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y} (hU : MapsTo f U U') (hV : MapsTo f V V') :
    (smallSet U V).toSSet ⟶ (smallSet U' V').toSSet :=
  (smallSingular_pushout U V).desc
    (TopCat.toSSet.map (coverRestrict f hU) ≫ smallInl U' V')
    (TopCat.toSSet.map (coverRestrict f hV) ≫ smallInr U' V') (by
      have hI : MapsTo f (U ∩ V) (U' ∩ V') := hU.inter_inter hV
      change TopCat.toSSet.map (setInclusion inter_subset_left) ≫
        TopCat.toSSet.map (coverRestrict f hU) ≫ smallInl U' V' =
          TopCat.toSSet.map (setInclusion inter_subset_right) ≫
            TopCat.toSSet.map (coverRestrict f hV) ≫ smallInr U' V'
      rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
        coverRestrict_square f hI hU inter_subset_left inter_subset_left,
        coverRestrict_square f hI hV inter_subset_right inter_subset_right,
        Functor.map_comp_assoc, Functor.map_comp_assoc]
      exact congrArg (TopCat.toSSet.map (coverRestrict f hI) ≫ ·)
        (smallSingular_pushout U' V').w)

private theorem smallSingularMap_inl {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y} (hU : MapsTo f U U') (hV : MapsTo f V V') :
    smallInl U V ≫ smallSingularMap f hU hV =
      TopCat.toSSet.map (coverRestrict f hU) ≫ smallInl U' V' :=
  (smallSingular_pushout U V).inl_desc ..

private theorem smallSingularMap_inr {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y} (hU : MapsTo f U U') (hV : MapsTo f V V') :
    smallInr U V ≫ smallSingularMap f hU hV =
      TopCat.toSSet.map (coverRestrict f hV) ≫ smallInr U' V' :=
  (smallSingular_pushout U V).inr_desc ..

private theorem smallSingularMap_ι {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y} (hU : MapsTo f U U') (hV : MapsTo f V V') :
    smallSingularMap f hU hV ≫ (smallSet U' V').ι =
      (smallSet U V).ι ≫ TopCat.toSSet.map f := by
  have hl {Z : TopCat.{u}} (P Q : Set Z) :
      smallInl P Q ≫ (smallSet P Q).ι = TopCat.toSSet.map (setEmbedding P) := by
    unfold smallInl
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, subSingularIso_hom_ι]
  have hr {Z : TopCat.{u}} (P Q : Set Z) :
      smallInr P Q ≫ (smallSet P Q).ι = TopCat.toSSet.map (setEmbedding Q) := by
    unfold smallInr
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, subSingularIso_hom_ι]
  apply (smallSingular_pushout U V).hom_ext
  · rw [← Category.assoc, smallSingularMap_inl, Category.assoc, hl,
      ← Category.assoc, hl, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  · rw [← Category.assoc, smallSingularMap_inr, Category.assoc, hr,
      ← Category.assoc, hr, ← Functor.map_comp, ← Functor.map_comp]
    rfl

private noncomputable def smallCoverMap {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y} (hU : MapsTo f U U') (hV : MapsTo f V V') :
    smallCoverShortComplex U V ⟶ smallCoverShortComplex U' V' := by
  let hI : MapsTo f (U ∩ V) (U' ∩ V') := hU.inter_inter hV
  let gI := singularChainsMap (TopCat.toSSet.map (coverRestrict f hI))
  let gU := singularChainsMap (TopCat.toSSet.map (coverRestrict f hU))
  let gV := singularChainsMap (TopCat.toSSet.map (coverRestrict f hV))
  refine ⟨gI, biprod.map gU gV, singularChainsMap (smallSingularMap f hU hV), ?_, ?_⟩
  · change gI ≫ biprod.lift (singularChainsMap (inclusionLeft U' V'))
      (-singularChainsMap (inclusionRight U' V')) =
      biprod.lift (singularChainsMap (inclusionLeft U V))
        (-singularChainsMap (inclusionRight U V)) ≫ biprod.map gU gV
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc]
      dsimp only [gI, gU, inclusionLeft]
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
        coverRestrict_square f]
    · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        comp_neg, neg_comp, neg_inj]
      dsimp only [gI, gV, inclusionRight]
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
        coverRestrict_square f]
  · change biprod.map gU gV ≫ biprod.desc (singularChainsMap (smallInl U' V'))
      (singularChainsMap (smallInr U' V')) =
      biprod.desc (singularChainsMap (smallInl U V)) (singularChainsMap (smallInr U V)) ≫
        singularChainsMap (smallSingularMap f hU hV)
    apply biprod.hom_ext'
    · simp only [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
      dsimp only [gU]
      rw [← Functor.map_comp, ← Functor.map_comp, smallSingularMap_inl]
    · simp only [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
      dsimp only [gV]
      rw [← Functor.map_comp, ← Functor.map_comp, smallSingularMap_inr]

end MayerVietoris





section MayerConsequences

open scoped ContinuousMap

private theorem chainHomology_biprod_zero {A B : ChainComplex (ModuleCat.{u} ℤ) ℕ} (n : ℕ)
    (hA : IsZero (A.homology n)) (hB : IsZero (B.homology n)) :
    IsZero ((A ⊞ B).homology n) := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  apply (IsZero.iff_id_eq_zero _).mpr
  change 𝟙 (F.obj (A ⊞ B)) = 0
  change IsZero (F.obj A) at hA
  change IsZero (F.obj B) at hB
  rw [← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
    hA.eq_of_src (F.map biprod.inl) 0, hB.eq_of_src (F.map biprod.inr) 0]
  simp

private theorem augmentation_natural {A B : SSet.{u}} (f : A ⟶ B) :
    HomologicalComplex.homologyMap (singularChainsMap f) 0 ≫ B.homology₀ε intCoefficient.{u} =
      A.homology₀ε intCoefficient.{u} := by
  let K := singularChains A
  let L := singularChains B
  rw [← cancel_epi (K.homologyπ 0), ← cancel_epi (inv (K.iCycles 0))]
  apply SSet.chainComplex_hom_ext
  intro x
  have hx : A.ιChainComplex (R := intCoefficient) x ≫ inv (K.iCycles 0) =
      K.liftCycles (A.ιChainComplex (R := intCoefficient) x) 0 (by simp) (by simp) := by
    rw [← cancel_mono (K.iCycles 0)]
    simp
  rw [← Category.assoc, ← Category.assoc, hx]
  simp only [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    SSet.ι_chainComplexMap_f, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]
  rw [← Category.assoc, hx, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]

private theorem positive_homology_contractible (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero (IntegralHomology X n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  let e' : ContinuousMap.HomotopyEquiv X (ULift.{u} Unit) := e.trans Homeomorph.ulift.symm.toHomotopyEquiv
  exact IsZero.of_iso
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} ℤ)
      n intCoefficient (TopCat.of (ULift.{u} Unit)) hn)
    (homologyEquiv e' n).toModuleIso

private theorem cover_kernel_eq {X : TopCat.{u}} (U V : Set X)
    (hcU : ContractibleSpace U) (hcV : ContractibleSpace V) :
    LinearMap.ker (HomologicalComplex.homologyMap (smallCoverShortComplex U V).f 0).hom =
      ReducedZero (U ∩ V : Set X) := by
  letI := hcU
  letI := hcV
  let S := smallCoverShortComplex U V
  let A := singularChains (singularSet (TopCat.of U))
  let B := singularChains (singularSet (TopCat.of V))
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) 0
  let p : F.obj S.X₁ ⟶ F.obj A := F.map (singularChainsMap (inclusionLeft U V))
  let q : F.obj S.X₁ ⟶ F.obj B := F.map (singularChainsMap (inclusionRight U V))
  let ε : F.obj S.X₁ ⟶ intCoefficient.{u} := (TopCat.of (U ∩ V : Set X)).singularHomology₀ε intCoefficient
  let εU : F.obj A ⟶ intCoefficient.{u} := (TopCat.of U).singularHomology₀ε intCoefficient
  let εV : F.obj B ⟶ intCoefficient.{u} := (TopCat.of V).singularHomology₀ε intCoefficient
  have hεU : p ≫ εU = ε := augmentation_natural (inclusionLeft U V)
  have hεV : q ≫ εV = ε := augmentation_natural (inclusionRight U V)
  haveI : IsIso εU := by
    change IsIso ((TopCat.of U).singularHomology₀ε intCoefficient.{u})
    infer_instance
  haveI : IsIso εV := by
    change IsIso ((TopCat.of V).singularHomology₀ε intCoefficient.{u})
    infer_instance
  let t : F.obj S.X₁ ⟶ F.obj (A ⊞ B) := F.map S.f
  have hp : t ≫ F.map (biprod.fst : A ⊞ B ⟶ A) = p := by
    change F.map (biprod.lift (singularChainsMap (inclusionLeft U V))
      (-singularChainsMap (inclusionRight U V))) ≫ F.map (biprod.fst : A ⊞ B ⟶ A) = _
    rw [← F.map_comp, biprod.lift_fst]
    rfl
  have hq : t ≫ F.map (biprod.snd : A ⊞ B ⟶ B) = -q := by
    change F.map (biprod.lift (singularChainsMap (inclusionLeft U V))
      (-singularChainsMap (inclusionRight U V))) ≫ F.map (biprod.snd : A ⊞ B ⟶ B) = _
    rw [← F.map_comp, biprod.lift_snd, F.map_neg]
    rfl
  have htotal : F.map (biprod.fst : A ⊞ B ⟶ A) ≫ F.map (biprod.inl : A ⟶ A ⊞ B) +
      F.map (biprod.snd : A ⊞ B ⟶ B) ≫ F.map (biprod.inr : B ⟶ A ⊞ B) = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  ext x
  change t x = 0 ↔ ε x = 0
  have hp' : (F.map (biprod.fst : A ⊞ B ⟶ A)) (t x) = p x := congrArg (fun k => k x) hp
  have hq' : (F.map (biprod.snd : A ⊞ B ⟶ B)) (t x) = -q x := congrArg (fun k => k x) hq
  have hεU' : εU (p x) = ε x := congrArg (fun k => k x) hεU
  have hεV' : εV (q x) = ε x := congrArg (fun k => k x) hεV
  constructor
  · intro hx
    rw [← hεU', ← hp', hx]
    change εU.hom ((F.map (biprod.fst : A ⊞ B ⟶ A)).hom 0) = 0
    rw [map_zero]
    exact map_zero εU.hom
  · intro hx
    have hp0 : p x = 0 := (ConcreteCategory.bijective_of_isIso εU).1
      (hεU'.trans (hx.trans (map_zero εU.hom).symm))
    have hq0 : q x = 0 := (ConcreteCategory.bijective_of_isIso εV).1
      (hεV'.trans (hx.trans (map_zero εV.hom).symm))
    have hpost := congrArg (fun k : F.obj (A ⊞ B) ⟶ F.obj (A ⊞ B) => k (t x)) htotal
    change (F.map (biprod.inl : A ⟶ A ⊞ B)) ((F.map (biprod.fst : A ⊞ B ⟶ A)) (t x)) +
        (F.map (biprod.inr : B ⟶ A ⊞ B)) ((F.map (biprod.snd : A ⊞ B ⟶ B)) (t x)) = t x at hpost
    rw [hp', hq', hp0, hq0, neg_zero] at hpost
    exact hpost.symm.trans (by
      change (F.map (biprod.inl : A ⟶ A ⊞ B)).hom 0 + (F.map (biprod.inr : B ⟶ A ⊞ B)).hom 0 = 0
      simp)

set_option maxHeartbeats 800000 in
private theorem contractibleCoverHomology {X : Type u} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hcU : ContractibleSpace U) (hcV : ContractibleSpace V) :
    Nonempty (IntegralHomology X 1 ≃ₗ[ℤ] ReducedZero (U ∩ V : Set X)) ∧
      Nonempty (IntegralHomology X 2 ≃ₗ[ℤ] IntegralHomology (U ∩ V : Set X) 1) := by
  letI := hcU
  letI := hcV
  let S := smallCoverShortComplex (X := TopCat.of X) U V
  have hs : S.ShortExact := smallCoverShortExact (X := TopCat.of X) U V
  haveI := smallSet_homology_iso (X := TopCat.of X) U V hU hV hUV 0
  haveI := smallSet_homology_iso (X := TopCat.of X) U V hU hV hUV 1
  let e₁ := (asIso (HomologicalComplex.homologyMap
    (singularChainsMap (smallSet (X := TopCat.of X) U V).ι) 1)).toLinearEquiv
  let e₂ := (asIso (HomologicalComplex.homologyMap
    (singularChainsMap (smallSet (X := TopCat.of X) U V).ι) 2)).toLinearEquiv
  have hz₁ : IsZero (S.X₂.homology 1) :=
    chainHomology_biprod_zero 1 (positive_homology_contractible U 1 (by decide))
      (positive_homology_contractible V 1 (by decide))
  have hz₂ : IsZero (S.X₂.homology 2) :=
    chainHomology_biprod_zero 2 (positive_homology_contractible U 2 (by decide))
      (positive_homology_contractible V 2 (by decide))
  constructor
  · let δ := hs.δ 1 0 rfl
    haveI : Mono δ := hs.mono_δ 1 0 rfl hz₁
    have hker : LinearMap.range δ.hom = ReducedZero (U ∩ V : Set X) :=
      (hs.homology_exact₁ 1 0 rfl).moduleCat_range_eq_ker.trans (cover_kernel_eq (X := TopCat.of X) U V hcU hcV)
    have hδ : Function.Injective δ.hom := (ModuleCat.mono_iff_injective δ).mp inferInstance
    let w : IntegralHomology X 1 →ₗ[ℤ] IntegralHomology (U ∩ V : Set X) 0 :=
      δ.hom.comp e₁.symm.toLinearMap
    have hw (x : IntegralHomology X 1) : w x ∈ ReducedZero (U ∩ V : Set X) := by
      rw [← hker]
      exact ⟨e₁.symm x, rfl⟩
    let w' : IntegralHomology X 1 →+ ReducedZero (U ∩ V : Set X) :=
      { toFun := fun x => ⟨w x, hw x⟩
        map_zero' := Subtype.ext (map_zero w)
        map_add' := fun x y => Subtype.ext (map_add w x y) }
    refine ⟨(AddEquiv.ofBijective w' ⟨?_, ?_⟩).toIntLinearEquiv⟩
    · intro x y h
      exact e₁.symm.injective (hδ (congrArg Subtype.val h))
    · intro y
      have hy : y.val ∈ LinearMap.range δ.hom :=
        (congrArg (fun P : Submodule ℤ (IntegralHomology (U ∩ V : Set X) 0) => y.val ∈ P) hker).mpr y.property
      obtain ⟨a, ha⟩ := hy
      refine ⟨e₁ a, Subtype.ext ?_⟩
      change δ.hom (e₁.symm (e₁ a)) = y.val
      exact (congrArg δ.hom (e₁.symm_apply_apply a)).trans ha
  · exact ⟨e₂.symm.trans (hs.δIso 2 1 rfl hz₂ hz₁).toLinearEquiv⟩

end MayerConsequences


section CoverComparison

open CategoryTheory.Preadditive

private noncomputable abbrev singularHomology (n : ℕ) :=
  HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n

private noncomputable abbrev coverFirstProjection {X : TopCat.{u}} (U V : Set X) (n : ℕ) :
    (smallCoverShortComplex U V).X₂.homology n ⟶ IntegralHomology U n :=
  (singularHomology n).map biprod.fst

private noncomputable abbrev coverSecondProjection {X : TopCat.{u}} (U V : Set X) (n : ℕ) :
    (smallCoverShortComplex U V).X₂.homology n ⟶ IntegralHomology V n :=
  (singularHomology n).map biprod.snd

private theorem cover_homology_pair_injective {X : TopCat.{u}} (U V : Set X) (n : ℕ) :
    Function.Injective (fun a : (smallCoverShortComplex U V).X₂.homology n =>
      (coverFirstProjection U V n a, coverSecondProjection U V n a)) := by
  let A := singularChains (singularSet (TopCat.of U))
  let B := singularChains (singularSet (TopCat.of V))
  let H := singularHomology n
  have htotal : H.map (biprod.fst : A ⊞ B ⟶ A) ≫ H.map biprod.inl +
      H.map (biprod.snd : A ⊞ B ⟶ B) ≫ H.map biprod.inr = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, biprod.total, H.map_id]
  intro a b hab
  change (H.map (biprod.fst : A ⊞ B ⟶ A) a, H.map (biprod.snd : A ⊞ B ⟶ B) a) =
    (H.map (biprod.fst : A ⊞ B ⟶ A) b, H.map (biprod.snd : A ⊞ B ⟶ B) b) at hab
  have hx (z : H.obj (A ⊞ B)) := congrArg (fun h : H.obj (A ⊞ B) ⟶ _ => h z) htotal
  have ha := hx a
  have hb := hx b
  change H.map biprod.inl (H.map (biprod.fst : A ⊞ B ⟶ A) a) +
    H.map biprod.inr (H.map (biprod.snd : A ⊞ B ⟶ B) a) = a at ha
  change H.map biprod.inl (H.map (biprod.fst : A ⊞ B ⟶ A) b) +
    H.map biprod.inr (H.map (biprod.snd : A ⊞ B ⟶ B) b) = b at hb
  have hfst : H.map (biprod.fst : A ⊞ B ⟶ A) a = H.map biprod.fst b := congrArg Prod.fst hab
  have hsnd : H.map (biprod.snd : A ⊞ B ⟶ B) a = H.map biprod.snd b := congrArg Prod.snd hab
  rw [hfst, hsnd] at ha
  exact ha.symm.trans hb

private theorem coverFirstProjection_iso_of_isZero {X : TopCat.{u}} (U V : Set X) (n : ℕ)
    (h : IsZero (IntegralHomology V n)) : IsIso (coverFirstProjection U V n) := by
  let H := singularHomology n
  have hzero : coverSecondProjection U V n = 0 := h.eq_of_tgt _ _
  have hb : Function.Bijective (coverFirstProjection U V n).hom := by
    refine ⟨fun a b he => cover_homology_pair_injective U V n
      (Prod.ext he (by simp [hzero])), ?_⟩
    intro y
    refine ⟨H.map biprod.inl y, ?_⟩
    have he : H.map biprod.inl ≫ coverFirstProjection U V n = 𝟙 (IntegralHomology U n) := by
      change H.map biprod.inl ≫ H.map biprod.fst = _
      rw [← Functor.map_comp, biprod.inl_fst, H.map_id]
      rfl
    exact congrArg (fun k => k y) he
  exact (LinearEquiv.ofBijective _ hb).toModuleIso.isIso_hom

private theorem cover_f_fst {X : TopCat.{u}} (U V : Set X) (n : ℕ) :
    HomologicalComplex.homologyMap (smallCoverShortComplex U V).f n ≫
      coverFirstProjection U V n =
        (integralHomologyFunctor n).map (setInclusion inter_subset_left) := by
  change (singularHomology n).map (biprod.lift _ _) ≫ (singularHomology n).map biprod.fst =
    (singularHomology n).map (singularChainsMap (inclusionLeft U V))
  rw [← Functor.map_comp, biprod.lift_fst]

private theorem cover_f_snd {X : TopCat.{u}} (U V : Set X) (n : ℕ) :
    HomologicalComplex.homologyMap (smallCoverShortComplex U V).f n ≫
      coverSecondProjection U V n =
        -(integralHomologyFunctor n).map (setInclusion inter_subset_right) := by
  change (singularHomology n).map (biprod.lift _ _) ≫ (singularHomology n).map biprod.snd =
    -(singularHomology n).map (singularChainsMap (inclusionRight U V))
  rw [← Functor.map_comp, biprod.lift_snd, Functor.map_neg]

private theorem cover_delta_exact_left {X : TopCat.{u}} (U V : Set X) (n : ℕ)
    (hz : (integralHomologyFunctor n).map
      (setInclusion (X := X) (inter_subset_right : U ∩ V ⊆ V)) = 0) :
    Function.Exact ((smallCoverShortExact U V).δ (n+1) n rfl).hom
      ((integralHomologyFunctor n).map
        (setInclusion (X := X) (inter_subset_left : U ∩ V ⊆ U))).hom := by
  let δ := (smallCoverShortExact U V).δ (n+1) n rfl
  let t := HomologicalComplex.homologyMap (smallCoverShortComplex U V).f n
  have he : Function.Exact δ.hom t.hom := LinearMap.exact_iff.mpr
    ((smallCoverShortExact U V).homology_exact₁ (n+1) n rfl).moduleCat_range_eq_ker.symm
  intro a
  change _ = 0 ↔ a ∈ range δ.hom
  rw [← he a]
  have h₁ := congrArg (fun k => k a) (cover_f_fst U V n)
  have h₂ := congrArg (fun k => k a) (cover_f_snd U V n)
  rw [hz, neg_zero] at h₂
  constructor
  · intro ha
    apply cover_homology_pair_injective U V n
    apply Prod.ext
    · change coverFirstProjection U V n (t a) = (coverFirstProjection U V n).hom 0
      rw [map_zero]
      exact h₁.trans ha
    · change coverSecondProjection U V n (t a) = (coverSecondProjection U V n).hom 0
      rw [map_zero]
      exact h₂
  · intro ha
    have he' : (coverFirstProjection U V n).hom (t.hom a) =
        ((integralHomologyFunctor n).map (setInclusion inter_subset_left)).hom a := h₁
    rw [← he', ha, map_zero]

private theorem cover_f_zero_degree_injective {X : TopCat.{u}} (U V : Set X)
    [PathConnectedSpace (U ∩ V : Set X)] :
    Function.Injective (HomologicalComplex.homologyMap (smallCoverShortComplex U V).f 0).hom := by
  let ε := (TopCat.of (U ∩ V : Set X)).singularHomology₀ε intCoefficient.{u}
  let εU := (TopCat.of U).singularHomology₀ε intCoefficient.{u}
  have he : HomologicalComplex.homologyMap (smallCoverShortComplex U V).f 0 ≫
      coverFirstProjection U V 0 ≫ εU = ε := by
    rw [← Category.assoc, cover_f_fst]
    exact augmentation_natural (inclusionLeft U V)
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso ε).1
  rw [← he]
  exact congrArg (fun z => εU (coverFirstProjection U V 0 z)) hab

end CoverComparison


section CoverHtwo

private theorem coverFirstProjection_natural {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y} (hU : MapsTo f U U') (hV : MapsTo f V V') (n : ℕ) :
    HomologicalComplex.homologyMap (smallCoverMap f hU hV).τ₂ n ≫
      coverFirstProjection U' V' n =
      coverFirstProjection U V n ≫ (integralHomologyFunctor n).map (coverRestrict f hU) := by
  let H := singularHomology n
  change H.map (biprod.map _ _) ≫ H.map biprod.fst =
    H.map biprod.fst ≫ H.map (singularChainsMap (TopCat.toSSet.map (coverRestrict f hU)))
  rw [← H.map_comp, ← H.map_comp, biprod.map_fst]

set_option maxHeartbeats 1200000 in
private theorem coverReplacement_homology₂ {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hUV' : U' ∪ V' = univ)
    (mfU : MapsTo f U U') (mfV : MapsTo f V V')
    (hi : ∀ n, IsIso ((integralHomologyFunctor n).map
      (coverRestrict f (mfU.inter_inter mfV))))
    (hu : ∀ n, IsIso ((integralHomologyFunctor n).map (coverRestrict f mfU)))
    (hV₂ : IsZero (IntegralHomology V 2)) (hV'₂ : IsZero (IntegralHomology V' 2))
    (hCV : (integralHomologyFunctor 1).map
      (setInclusion (X := X) (inter_subset_right : U ∩ V ⊆ V)) = 0)
    (hCV' : (integralHomologyFunctor 1).map
      (setInclusion (X := Y) (inter_subset_right : U' ∩ V' ⊆ V')) = 0) :
    IsIso ((integralHomologyFunctor 2).map f) := by
  let S := smallCoverShortComplex U V
  let T := smallCoverShortComplex U' V'
  let φ : S ⟶ T := smallCoverMap f mfU mfV
  let hs : S.ShortExact := smallCoverShortExact U V
  let ht : T.ShortExact := smallCoverShortExact U' V'
  let H := singularHomology 2
  let a := H.map φ.τ₁
  let b := H.map φ.τ₂
  let c := H.map φ.τ₃
  let d := (singularHomology 1).map φ.τ₁
  let j (n : ℕ) := (integralHomologyFunctor n).map (coverRestrict f mfU)
  let fx := H.map S.f
  let fy := H.map T.f
  let gx := H.map S.g
  let gy := H.map T.g
  let δx := hs.δ 2 1 rfl
  let δy := ht.δ 2 1 rfl
  let ix := (integralHomologyFunctor 1).map
    (setInclusion (X := X) (inter_subset_left : U ∩ V ⊆ U))
  let iy := (integralHomologyFunctor 1).map
    (setInclusion (X := Y) (inter_subset_left : U' ∩ V' ⊆ U'))
  haveI : IsIso a := hi 2
  haveI : IsIso d := hi 1
  haveI : IsIso (j 2) := hu 2
  haveI : IsIso (j 1) := hu 1
  let p := coverFirstProjection U V 2
  let q := coverFirstProjection U' V' 2
  haveI : IsIso p := coverFirstProjection_iso_of_isZero U V 2 hV₂
  haveI : IsIso q := coverFirstProjection_iso_of_isZero U' V' 2 hV'₂
  have hb : Function.Bijective b.hom := by
    have he : b ≫ q = p ≫ j 2 := coverFirstProjection_natural f mfU mfV 2
    have hcomm : q.hom ∘ b.hom = (j 2).hom ∘ p.hom := congrArg
      (fun z : H.obj S.X₂ ⟶ IntegralHomology U' 2 => (z.hom : _ → _)) he
    have hbij := (ConcreteCategory.bijective_of_isIso (j 2)).comp
      (ConcreteCategory.bijective_of_isIso p)
    rw [← hcomm] at hbij
    exact ⟨hbij.1.of_comp, hbij.2.of_comp_left (ConcreteCategory.bijective_of_isIso q).1⟩
  have hc₁ : a ≫ fy = fx ≫ b := by
    change H.map φ.τ₁ ≫ H.map T.f = H.map S.f ≫ H.map φ.τ₂
    rw [← H.map_comp, ← H.map_comp, φ.comm₁₂]
  have hc₂ : b ≫ gy = gx ≫ c := by
    change H.map φ.τ₂ ≫ H.map T.g = H.map S.g ≫ H.map φ.τ₃
    rw [← H.map_comp, ← H.map_comp, φ.comm₂₃]
  have hc₃ : c ≫ δy = δx ≫ d :=
    (HomologicalComplex.HomologySequence.δ_naturality φ hs ht 2 1 rfl).symm
  have hc₄ : d ≫ iy = ix ≫ j 1 := by
    change (integralHomologyFunctor 1).map (coverRestrict f (mfU.inter_inter mfV)) ≫
      (integralHomologyFunctor 1).map (setInclusion inter_subset_left) =
        (integralHomologyFunctor 1).map (setInclusion inter_subset_left) ≫
          (integralHomologyFunctor 1).map (coverRestrict f mfU)
    rw [← Functor.map_comp, ← Functor.map_comp,
      coverRestrict_square f (mfU.inter_inter mfV) mfU inter_subset_left inter_subset_left]
  have hcx : Function.Bijective c.hom :=
    LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      fx.hom gx.hom δx.hom ix.hom fy.hom gy.hom δy.hom iy.hom
      a.hom b.hom c.hom d.hom (j 1).hom
      (congrArg ModuleCat.Hom.hom hc₁) (congrArg ModuleCat.Hom.hom hc₂)
      (congrArg ModuleCat.Hom.hom hc₃) (congrArg ModuleCat.Hom.hom hc₄)
      (LinearMap.exact_iff.mpr (hs.homology_exact₂ 2).moduleCat_range_eq_ker.symm)
      (LinearMap.exact_iff.mpr (hs.homology_exact₃ 2 1 rfl).moduleCat_range_eq_ker.symm)
      (cover_delta_exact_left U V 1 hCV)
      (LinearMap.exact_iff.mpr (ht.homology_exact₂ 2).moduleCat_range_eq_ker.symm)
      (LinearMap.exact_iff.mpr (ht.homology_exact₃ 2 1 rfl).moduleCat_range_eq_ker.symm)
      (cover_delta_exact_left U' V' 1 hCV')
      (ConcreteCategory.bijective_of_isIso a).2 hb (ConcreteCategory.bijective_of_isIso d)
      (ConcreteCategory.bijective_of_isIso (j 1)).1
  haveI : IsIso c := (LinearEquiv.ofBijective c.hom hcx).toModuleIso.isIso_hom
  let qX := H.map (singularChainsMap (smallSet (X := X) U V).ι)
  let qY := H.map (singularChainsMap (smallSet (X := Y) U' V').ι)
  haveI : IsIso qX := smallSet_homology_iso U V hU hV hUV 1
  haveI : IsIso qY := smallSet_homology_iso U' V' hU' hV' hUV' 1
  have he : qX ≫ (integralHomologyFunctor 2).map f = c ≫ qY := by
    change H.map (singularChainsMap _) ≫ H.map (singularChainsMap _) =
      H.map (singularChainsMap _) ≫ H.map (singularChainsMap _)
    rw [← H.map_comp, ← H.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      smallSingularMap_ι]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hfun : ((integralHomologyFunctor 2).map f).hom ∘ qX.hom = qY.hom ∘ c.hom :=
    congrArg (fun k => (k.hom : _ → _)) he
  have hbij : Function.Bijective (((integralHomologyFunctor 2).map f).hom ∘ qX.hom) := by
    rw [hfun]
    exact (ConcreteCategory.bijective_of_isIso qY).comp hcx
  exact (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso qX)).mp hbij

end CoverHtwo
end SingularCover

section PlaneSurface

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanModel 3) M]

private structure PlaneSurfaceChart (A : Set M) where
  ambient : OpenPartialHomeomorph M (EuclideanModel 3)
  equiv : (EuclideanModel 2 × ℝ) ≃L[ℝ] EuclideanModel 3
  maximal : ambient ∈ IsManifold.maximalAtlas (model 3) ∞ M
  plane : ∀ y ∈ ambient.target, ambient.symm y ∈ A ↔ (equiv.symm y).2 = 0

namespace PlaneSurfaceChart

variable {A : Set M}

private def flat (c : PlaneSurfaceChart A) : EuclideanModel 2 → EuclideanModel 3 :=
  fun p => c.equiv (p, 0)

private theorem contDiff_flat (c : PlaneSurfaceChart A) : ContDiff ℝ ∞ c.flat :=
  c.equiv.contDiff.comp (contDiff_id.prodMk contDiff_const)

private def target (c : PlaneSurfaceChart A) : Set (EuclideanModel 2) :=
  c.flat ⁻¹' c.ambient.target

private theorem inverse_mem (c : PlaneSurfaceChart A) {p : EuclideanModel 2}
    (hp : p ∈ c.target) : c.ambient.symm (c.flat p) ∈ A := by
  apply (c.plane (c.flat p) hp).mpr
  simp [flat]

private noncomputable def surfaceInverse [Nonempty A] (c : PlaneSurfaceChart A)
    (p : EuclideanModel 2) : A := by
  classical
  exact if hp : p ∈ c.target then ⟨_, c.inverse_mem hp⟩ else Classical.choice ‹Nonempty A›

private theorem surfaceInverse_val [Nonempty A] (c : PlaneSurfaceChart A)
    {p : EuclideanModel 2} (hp : p ∈ c.target) :
    (c.surfaceInverse p).val = c.ambient.symm (c.flat p) := by
  classical
  simp [surfaceInverse, hp]

private theorem flat_project (c : PlaneSurfaceChart A) (x : A)
    (hx : x.val ∈ c.ambient.source) :
    c.flat (c.equiv.symm (c.ambient x.val)).1 = c.ambient x.val := by
  have h := (c.plane _ (c.ambient.map_source hx)).mp
    (show c.ambient.symm (c.ambient x.val) ∈ A by
      rw [c.ambient.left_inv hx]
      exact x.property)
  unfold flat
  rw [← h, Prod.eta, c.equiv.apply_symm_apply]

private noncomputable def surfaceChart [Nonempty A] (c : PlaneSurfaceChart A) :
    OpenPartialHomeomorph A (EuclideanModel 2) where
  toFun x := (c.equiv.symm (c.ambient x.val)).1
  invFun := c.surfaceInverse
  source := Subtype.val ⁻¹' c.ambient.source
  target := c.target
  map_source' := by
    intro x hx
    change c.flat (c.equiv.symm (c.ambient x.val)).1 ∈ c.ambient.target
    rw [c.flat_project x hx]
    exact c.ambient.map_source hx
  map_target' := by
    intro p hp
    change (c.surfaceInverse p).val ∈ c.ambient.source
    rw [c.surfaceInverse_val hp]
    exact c.ambient.map_target hp
  left_inv' := by
    intro x hx
    have h : (c.equiv.symm (c.ambient x.val)).1 ∈ c.target := by
      change c.flat (c.equiv.symm (c.ambient x.val)).1 ∈ c.ambient.target
      rw [c.flat_project x hx]
      exact c.ambient.map_source hx
    apply Subtype.ext
    change (c.surfaceInverse ((c.equiv.symm (c.ambient x.val)).1)).val = x.val
    rw [c.surfaceInverse_val h, c.flat_project x hx, c.ambient.left_inv hx]
  right_inv' := by
    intro p hp
    change (c.equiv.symm (c.ambient (c.surfaceInverse p).val)).1 = p
    rw [c.surfaceInverse_val hp, c.ambient.right_inv hp]
    simp [flat]
  continuousOn_toFun := continuous_fst.comp_continuousOn
    (c.equiv.symm.continuous.comp_continuousOn
      (c.ambient.continuousOn.comp continuous_subtype_val.continuousOn (mapsTo_preimage _ _)))
  continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.mpr
    ((c.ambient.symm.continuousOn.comp c.contDiff_flat.continuous.continuousOn (mapsTo_preimage _ _)).congr
      fun _ hp => c.surfaceInverse_val hp)
  open_source := c.ambient.open_source.preimage continuous_subtype_val
  open_target := c.ambient.open_target.preimage c.contDiff_flat.continuous

private theorem source_eq [Nonempty A] (c : PlaneSurfaceChart A) :
    c.surfaceChart.source = Subtype.val ⁻¹' c.ambient.source := rfl

private theorem transition_smooth [Nonempty A] (c d : PlaneSurfaceChart A) :
    ContDiffOn ℝ ∞ (c.surfaceChart.symm.trans d.surfaceChart)
      (c.surfaceChart.symm.trans d.surfaceChart).source := by
  have hd : ContDiffOn ℝ ∞ (c.ambient.symm.trans d.ambient)
      (c.ambient.symm.trans d.ambient).source := by
    simpa [contDiffPregroupoid, model] using
      (IsManifold.compatible_of_mem_maximalAtlas c.maximal d.maximal).1
  have hmap : MapsTo c.flat (c.surfaceChart.symm.trans d.surfaceChart).source
      (c.ambient.symm.trans d.ambient).source := by
    intro p hp
    rw [OpenPartialHomeomorph.trans_source] at hp ⊢
    refine ⟨hp.1, ?_⟩
    change c.ambient.symm (c.flat p) ∈ d.ambient.source
    rw [← c.surfaceInverse_val hp.1]
    exact hp.2
  have hcomp := (contDiff_fst.comp d.equiv.symm.contDiff).comp_contDiffOn
    (hd.comp c.contDiff_flat.contDiffOn hmap)
  refine hcomp.congr fun p hp => ?_
  have hp' : p ∈ c.target := by
    rw [OpenPartialHomeomorph.trans_source] at hp
    exact hp.1
  change (d.equiv.symm (d.ambient (c.surfaceInverse p).val)).1 =
    (d.equiv.symm (d.ambient (c.ambient.symm (c.flat p)))).1
  rw [c.surfaceInverse_val hp']

end PlaneSurfaceChart

private noncomputable def planeSurfaceCharts {A : Set M} [Nonempty A]
    (c : A → PlaneSurfaceChart A) (hc : ∀ x, x.val ∈ (c x).ambient.source) :
    ChartedSpace (EuclideanModel 2) A where
  atlas := range fun x => (c x).surfaceChart
  chartAt x := (c x).surfaceChart
  mem_chart_source x := hc x
  chart_mem_atlas x := mem_range_self x

private theorem planeSurfaceManifold {A : Set M} [Nonempty A]
    (c : A → PlaneSurfaceChart A) (hc : ∀ x, x.val ∈ (c x).ambient.source) :
    letI := planeSurfaceCharts c hc
    IsManifold (model 2) ∞ A := by
  letI := planeSurfaceCharts c hc
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  simpa [model] using (c a).transition_smooth (c b)

private theorem planeSurfaceEmbedding {A : Set M} [Nonempty A]
    (c : A → PlaneSurfaceChart A) (hc : ∀ x, x.val ∈ (c x).ambient.source) :
    letI := planeSurfaceCharts c hc
    IsSmoothEmbedding (model 2) (model 3) ∞ (Subtype.val : A → M) := by
  letI := planeSurfaceCharts c hc
  letI := planeSurfaceManifold c hc
  refine ⟨?_, IsEmbedding.subtypeVal⟩
  use ℝ, inferInstance, inferInstance
  intro p
  let d := c p
  refine IsImmersionAtOfComplement.mk_of_charts d.equiv d.surfaceChart d.ambient
    (hc p) (hc p) (IsManifold.chart_mem_maximalAtlas p) d.maximal (fun _ h => h) ?_
  intro q hq
  have hq' : q ∈ d.target := by
    rw [OpenPartialHomeomorph.extend_target] at hq
    exact hq.1
  change d.ambient (d.surfaceInverse q).val = d.flat q
  rw [d.surfaceInverse_val hq', d.ambient.right_inv hq']

end PlaneSurface


section RegularSurface

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanModel 3) M]

private theorem smooth_change_of_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    (e : OpenPartialHomeomorph X E) (d : OpenPartialHomeomorph E E)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ X)
    (hd : ContDiffOn ℝ ∞ d d.source) (hd' : ContDiffOn ℝ ∞ d.symm d.target) :
    e.trans d ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ X := by
  let G := contDiffGroupoid ∞ (𝓘(ℝ, E))
  have hm : d ∈ G := by
    change d ∈ contDiffGroupoid ∞ (𝓘(ℝ, E))
    apply mem_groupoid_of_pregroupoid.mpr
    constructor
    · simpa [contDiffPregroupoid] using hd
    · simpa [contDiffPregroupoid] using hd'
  apply mem_maximalAtlas_iff.mpr
  intro b hb
  have h := he b hb
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact G.trans (G.symm hm) h.1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact G.trans h.2 hm

private theorem smooth_local_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {a : E} {W : Set E} (hW : IsOpen W) (ha : a ∈ W)
    (hf : ContDiffOn ℝ ∞ f W) {D : E ≃L[ℝ] E}
    (hD : HasFDerivAt f (D : E →L[ℝ] E) a) :
    ∃ d : OpenPartialHomeomorph E E, a ∈ d.source ∧ d.source ⊆ W ∧
      (d : E → E) = f ∧ ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target := by
  let diffs : Set (E →L[ℝ] E) := range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)
  let V := W ∩ fderiv ℝ f ⁻¹' diffs
  have hcont : ContinuousOn (fderiv ℝ f) W := by
    intro x hx
    exact ((hf x hx).contDiffAt (hW.mem_nhds hx)).continuousAt_fderiv
      (by simp) |>.continuousWithinAt
  have hV : IsOpen V :=
    hcont.isOpen_inter_preimage hW ContinuousLinearEquiv.isOpen
  have haV : a ∈ V := ⟨ha, ⟨D, hD.fderiv.symm⟩⟩
  have hfa := hf.contDiffAt (hW.mem_nhds ha)
  let d := hfa.toOpenPartialHomeomorph f hD (by simp)
  let d' := d.restrOpen V hV
  have hsource : d'.source ⊆ V := inter_subset_right
  have hfun : (d' : E → E) = f := rfl
  refine ⟨d', ⟨hfa.mem_toOpenPartialHomeomorph_source hD (by simp), haV⟩,
    fun _ hx => (hsource hx).1, hfun, ?_, ?_⟩
  · rw [hfun]
    exact hf.mono fun _ hx => (hsource hx).1
  · intro y hy
    have hxy := hsource (d'.map_target hy)
    obtain ⟨D', hD'⟩ := hxy.2
    have hfy := hf.contDiffAt (hW.mem_nhds hxy.1)
    have hdy : HasFDerivAt f (D' : E →L[ℝ] E) (d'.symm y) := by
      rw [hD']
      exact hfy.differentiableAt (by simp) |>.hasFDerivAt
    rw [← hfun] at hdy hfy
    exact (d'.contDiffAt_symm hy hdy hfy).contDiffWithinAt

private theorem split_normal_derivative (ℓ : EuclideanModel 3 →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    ∃ J : EuclideanModel 3 ≃L[ℝ] (EuclideanModel 2 × ℝ), ∀ x, (J x).2 = ℓ x := by
  have hex : ∃ b, ℓ b ≠ 0 := by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext fun b => h b)
  obtain ⟨b, hb⟩ := hex
  let s : ℝ →L[ℝ] EuclideanModel 3 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((ℓ b)⁻¹ • b)
  have hs : Function.RightInverse s ℓ := by
    intro x
    simp [s, smul_smul, hb]
  let J := ContinuousLinearEquiv.equivOfRightInverse ℓ s hs
  have hd := J.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] at hd
  let K : ℓ.ker ≃L[ℝ] EuclideanModel 2 :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin]; omega)
  refine ⟨(J.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℓ.ker)).trans
    (K.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)), ?_⟩
  intro x
  exact ContinuousLinearEquiv.fst_equivOfRightInverse ℓ s hs x

private theorem regularSurfaceChart (A : Set M) (x : A)
    (e : OpenPartialHomeomorph M (EuclideanModel 3))
    (he : e ∈ IsManifold.maximalAtlas (model 3) ∞ M) (hx : x.val ∈ e.source)
    (L : (EuclideanModel 2 × ℝ) ≃L[ℝ] EuclideanModel 3)
    (W : Set (EuclideanModel 3)) (hW : IsOpen W) (hxW : e x.val ∈ W)
    (h : EuclideanModel 3 → ℝ) (hs : ContDiffOn ℝ ∞ h W)
    (cut : ∀ y ∈ W ∩ e.target, e.symm y ∈ A ↔ h y = 0)
    (ℓ : EuclideanModel 3 →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hderiv : HasFDerivAt h ℓ (e x.val)) :
    ∃ c : PlaneSurfaceChart A, x.val ∈ c.ambient.source := by
  let a := e x.val
  obtain ⟨J, hJ⟩ := split_normal_derivative ℓ hℓ
  let f : EuclideanModel 3 → EuclideanModel 3 := fun y => L ((J y).1, h y)
  have hf : ContDiffOn ℝ ∞ f W := L.contDiff.comp_contDiffOn
    (((contDiff_fst.comp J.contDiff).contDiffOn).prodMk hs)
  let P := (ContinuousLinearMap.fst ℝ (EuclideanModel 2) ℝ).comp J.toContinuousLinearMap
  have hDf : HasFDerivAt f ((J.trans L).toContinuousLinearMap) a := by
    have hP : HasFDerivAt (fun y => (J y).1) P a := P.hasFDerivAt
    have hlin : L.toContinuousLinearMap.comp (P.prod ℓ) = (J.trans L).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro y
      exact congrArg L (Prod.ext rfl (hJ y).symm)
    rw [← hlin]
    exact L.toContinuousLinearMap.hasFDerivAt.comp a (hP.prodMk hderiv)
  obtain ⟨d, had, hdW, hdf, hd, hd'⟩ := smooth_local_inverse hW hxW hf hDf
  let c := e.trans d
  have hcm : c ∈ IsManifold.maximalAtlas (model 3) ∞ M :=
    smooth_change_of_chart e d he hd hd'
  refine ⟨⟨c, L, hcm, ?_⟩, ?_⟩
  · intro y hy
    have ht : y ∈ d.target ∧ d.symm y ∈ e.target := by
      rw [OpenPartialHomeomorph.trans_target] at hy
      exact hy
    have hy' : d.symm y ∈ W ∩ e.target := ⟨hdW (d.map_target ht.1), ht.2⟩
    have eq : (L.symm y).2 = h (d.symm y) := by
      have hdy : f (d.symm y) = y := congrFun hdf (d.symm y) |>.symm.trans (d.right_inv ht.1)
      exact (congrArg (fun z => (L.symm z).2) hdy).symm.trans
        (congrArg Prod.snd (L.symm_apply_apply _))
    change e.symm (d.symm y) ∈ A ↔ (L.symm y).2 = 0
    rw [eq]
    exact cut _ hy'
  · exact ⟨hx, had⟩

end RegularSurface


section BentTube

private abbrev TubeCircle := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}

private noncomputable def tubeAngle (t : ℝ) : ℝ := Real.pi * Real.smoothTransition ((t + 1) / 2)

private noncomputable def tubeRadius (t : ℝ) : ℝ := 1 + t ^ 2 / 2

private noncomputable def bendTube (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  let r := 4 + tubeRadius t * p.1
  (r * Real.cos (tubeAngle t), tubeRadius t * p.2, r * Real.sin (tubeAngle t))

private theorem tubeAngle_nonneg (t : ℝ) : 0 ≤ tubeAngle t :=
  mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _)

private theorem tubeAngle_le_pi (t : ℝ) : tubeAngle t ≤ Real.pi :=
  mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _)

private theorem tubeAngle_left (t : ℝ) (ht : t ≤ -1) : tubeAngle t = 0 := by
  rw [tubeAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem tubeAngle_right (t : ℝ) (ht : 1 ≤ t) : tubeAngle t = Real.pi := by
  rw [tubeAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem tubeAngle_neg (t : ℝ) : tubeAngle (-t) = Real.pi - tubeAngle t := by
  let u : ℝ := (t + 1) / 2
  have h : (-t + 1) / 2 = 1 - u := by dsimp [u]; ring
  have hsum : 0 < expNegInvGlue u + expNegInvGlue (1 - u) :=
    Real.smoothTransition.pos_denom u
  have hs : 1 - (1 - u) = u := by ring
  rw [tubeAngle, h]
  change Real.pi * Real.smoothTransition (1 - u) =
    Real.pi - Real.pi * Real.smoothTransition u
  rw [Real.smoothTransition, Real.smoothTransition, hs,
    add_comm (expNegInvGlue (1 - u)) (expNegInvGlue u)]
  field_simp
  ring

private theorem tubeAngle_eq_half {t : ℝ} (h : tubeAngle t = Real.pi / 2) : t = 0 := by
  let u : ℝ := (t + 1) / 2
  have hu : Real.smoothTransition u = 1 / 2 := by
    apply mul_left_cancel₀ Real.pi_pos.ne'
    exact h.trans (by ring)
  have hu₀ : 0 < u := by
    by_contra! h'
    rw [Real.smoothTransition.zero_of_nonpos h'] at hu
    norm_num at hu
  have hu₁ : 0 < 1 - u := by
    by_contra! h'
    rw [Real.smoothTransition.one_of_one_le (by linarith)] at hu
    norm_num at hu
  have ha : expNegInvGlue u = expNegInvGlue (1 - u) := by
    rw [Real.smoothTransition] at hu
    have hsum := Real.smoothTransition.pos_denom u
    linarith [(div_eq_iff hsum.ne').mp hu]
  rw [expNegInvGlue, expNegInvGlue, if_neg hu₀.not_ge, if_neg hu₁.not_ge] at ha
  have hd := Real.exp_injective ha
  have he : u⁻¹ = (1 - u)⁻¹ := neg_injective hd
  have he' := inv_injective he
  dsimp [u] at he'
  linarith

private theorem tubeRadius_pos (t : ℝ) : 0 < tubeRadius t := by
  unfold tubeRadius
  positivity

private theorem tubeRadius_le_three {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) :
    tubeRadius t ≤ 3 := by
  have h : 0 ≤ (2 - t) * (2 + t) := mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1])
  unfold tubeRadius
  nlinarith

private theorem tubeCircle_fst_bound (p : TubeCircle) : -1 ≤ p.val.1 ∧ p.val.1 ≤ 1 := by
  have h : p.val.1 ^ 2 + p.val.2 ^ 2 = 1 := p.property
  constructor <;> nlinarith [sq_nonneg p.val.2]

private theorem tube_radial_pos (p : TubeCircle) {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) :
    0 < 4 + tubeRadius t * p.val.1 := by
  have h := mul_le_mul_of_nonneg_left (tubeCircle_fst_bound p).1 (tubeRadius_pos t).le
  linarith [tubeRadius_le_three ht]

private theorem bendTube_contDiff :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => bendTube p.1 p.2) := by
  have hangle : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => tubeAngle p.2) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hradius : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => tubeRadius p.2) := by
    unfold tubeRadius
    fun_prop
  have hr : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => 4 + tubeRadius p.2 * p.1.1) :=
    contDiff_const.add (hradius.mul (contDiff_fst.comp contDiff_fst))
  exact (hr.mul (Real.contDiff_cos.comp hangle)).prodMk
    ((hradius.mul (contDiff_snd.comp contDiff_fst)).prodMk
      (hr.mul (Real.contDiff_sin.comp hangle)))

private theorem tube_recover_radius (p : TubeCircle) {t : ℝ}
    (ht : t ∈ Icc (-2 : ℝ) 2) :
    Real.sqrt ((bendTube p.val t).1 ^ 2 + (bendTube p.val t).2.2 ^ 2) =
      4 + tubeRadius t * p.val.1 := by
  let r := 4 + tubeRadius t * p.val.1
  change Real.sqrt ((r * Real.cos (tubeAngle t)) ^ 2 + (r * Real.sin (tubeAngle t)) ^ 2) = r
  rw [mul_pow, mul_pow, ← mul_add, add_comm, Real.sin_sq_add_cos_sq, mul_one,
    Real.sqrt_sq (tube_radial_pos p ht).le]

private theorem bendTube_injective :
    Function.Injective (fun p : TubeCircle × Icc (-2 : ℝ) 2 => bendTube p.1.val p.2.val) := by
  rintro ⟨p, ⟨t, ht⟩⟩ ⟨q, ⟨s, hs⟩⟩ h
  change bendTube p.val t = bendTube q.val s at h
  have hrad := (tube_recover_radius p ht).symm.trans
    ((congrArg (fun y : ℝ × ℝ × ℝ => Real.sqrt (y.1 ^ 2 + y.2.2 ^ 2)) h).trans
      (tube_recover_radius q hs))
  have h₁ : tubeRadius t * p.val.1 = tubeRadius s * q.val.1 := by linarith
  have h₂ : tubeRadius t * p.val.2 = tubeRadius s * q.val.2 :=
    congrArg (fun y : ℝ × ℝ × ℝ => y.2.1) h
  have hr : tubeRadius t = tubeRadius s := by
    have hp : p.val.1 ^ 2 + p.val.2 ^ 2 = 1 := p.property
    have hq : q.val.1 ^ 2 + q.val.2 ^ 2 = 1 := q.property
    have he : tubeRadius t ^ 2 = tubeRadius s ^ 2 := calc
      _ = (tubeRadius t * p.val.1) ^ 2 + (tubeRadius t * p.val.2) ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, hp, mul_one]
      _ = (tubeRadius s * q.val.1) ^ 2 + (tubeRadius s * q.val.2) ^ 2 := by rw [h₁, h₂]
      _ = _ := by rw [mul_pow, mul_pow, ← mul_add, hq, mul_one]
    nlinarith [tubeRadius_pos t, tubeRadius_pos s]
  have hq : q = p := by
    apply Subtype.ext
    apply Prod.ext
    · rw [← hr] at h₁
      exact (mul_left_cancel₀ (tubeRadius_pos t).ne' h₁).symm
    · rw [← hr] at h₂
      exact (mul_left_cancel₀ (tubeRadius_pos t).ne' h₂).symm
  have hangle : tubeAngle t = tubeAngle s := by
    apply Real.strictAntiOn_cos.injOn ⟨tubeAngle_nonneg t, tubeAngle_le_pi t⟩
      ⟨tubeAngle_nonneg s, tubeAngle_le_pi s⟩
    have hc : (4 + tubeRadius t * p.val.1) * Real.cos (tubeAngle t) =
        (4 + tubeRadius s * q.val.1) * Real.cos (tubeAngle s) := congrArg Prod.fst h
    rw [← hrad] at hc
    exact mul_left_cancel₀ (tube_radial_pos p ht).ne' hc
  have hts : t = s := by
    have hh : t ^ 2 = s ^ 2 := by
      unfold tubeRadius at hr
      linarith
    have hf : (t - s) * (t + s) = 0 := by nlinarith
    rcases mul_eq_zero.mp hf with hf | hf
    · linarith
    · have hs' : s = -t := by linarith
      rw [hs', tubeAngle_neg] at hangle
      have ht' : t = 0 := tubeAngle_eq_half (by linarith)
      linarith
  exact Prod.ext hq.symm (Subtype.ext hts)

private theorem compact_tubeCircle : IsCompact {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  have hclosed : IsClosed {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)).of_isClosed_subset hclosed
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 = 1 at hp
  refine ⟨tubeCircle_fst_bound ⟨p, hp⟩, ?_⟩
  exact tubeCircle_fst_bound ⟨(p.2, p.1), by simpa [add_comm] using hp⟩

private theorem bendTube_embedding :
    IsEmbedding (fun p : TubeCircle × Icc (-2 : ℝ) 2 => bendTube p.1.val p.2.val) := by
  letI : CompactSpace TubeCircle := isCompact_iff_compactSpace.mp compact_tubeCircle
  letI : CompactSpace (Icc (-2 : ℝ) 2) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont : Continuous (fun p : TubeCircle × Icc (-2 : ℝ) 2 =>
      bendTube p.1.val p.2.val) :=
    bendTube_contDiff.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  exact (hcont.isClosedEmbedding bendTube_injective).isEmbedding

private theorem bendTube_flat_left (p : ℝ × ℝ) {t : ℝ} (ht : t ≤ -1) :
    bendTube p t = (4 + tubeRadius t * p.1, tubeRadius t * p.2, 0) := by
  simp [bendTube, tubeAngle_left t ht]

private theorem bendTube_flat_right (p : ℝ × ℝ) {t : ℝ} (ht : 1 ≤ t) :
    bendTube p t = (-(4 + tubeRadius t * p.1), tubeRadius t * p.2, 0) := by
  simp [bendTube, tubeAngle_right t ht]

end BentTube


private theorem flatReplacementCollapse {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanModel 3) M] {g : ℕ} (F : EmbeddedSurface M g)
    (e : OpenPartialHomeomorph M (EuclideanModel 3))
    (L : (EuclideanModel 2 × ℝ) ≃L[ℝ] EuclideanModel 3)
    (B P : Set (EuclideanModel 3)) (D : Set M)
    (hB : B ⊆ e.target) (hP : IsCompact P) (hPB : P ⊆ B)
    (hD : IsOpen D) (hproj : MapsTo (fun y => L ((L.symm y).1, 0)) P B)
    (hplane : ∀ y ∈ B, e.symm y ∈ range F.embedding ↔ (L.symm y).2 = 0) :
    letI := F.topology
    let A := (range F.embedding \ D) ∪ e.symm '' P
    let K : Set A := Subtype.val ⁻¹' (e.symm '' P)
    IsCompact A ∧ IsClosed K ∧ ∃ p : C(A, F.S),
      MapsTo Subtype.val K (e.source ∩ e ⁻¹' B) ∧
      MapsTo (F.embedding ∘ p) K (e.source ∩ e ⁻¹' B) ∧
      EqOn Subtype.val (F.embedding ∘ p) (Subtype.val ⁻¹' (range F.embedding \ D)) ∧
      EqOn (F.embedding ∘ p) (fun z => e.symm (L ((L.symm (e z.val)).1, 0))) K := by
  classical
  letI := F.topology
  letI := F.charts
  letI := F.compact
  let old := range F.embedding \ D
  let patch := e.symm '' P
  let A := old ∪ patch
  let K : Set A := Subtype.val ⁻¹' patch
  let J : Set A := Subtype.val ⁻¹' old
  let project : EuclideanModel 3 → EuclideanModel 3 := fun y => L ((L.symm y).1, 0)
  let q : A → M := fun z => if z ∈ K then e.symm (project (e z.val)) else z.val
  have hf := F.smoothEmbedding.isEmbedding
  have hold : IsCompact old := (isCompact_range hf.continuous).diff hD
  have hpatch : IsCompact patch :=
    hP.image_of_continuousOn (e.symm.continuousOn.mono (hPB.trans hB))
  have hJ : IsClosed J := hold.isClosed.preimage continuous_subtype_val
  have hK : IsClosed K := hpatch.isClosed.preimage continuous_subtype_val
  have hSource : MapsTo Subtype.val K e.source := by
    rintro z ⟨y, hy, hz⟩
    exact hz ▸ e.map_target (hB (hPB hy))
  have hPatch : MapsTo (e ∘ Subtype.val) K P := by
    rintro z ⟨y, hy, hz⟩
    change e z.val ∈ P
    rwa [← hz, e.right_inv (hB (hPB hy))]
  have hProj : MapsTo (project ∘ e ∘ Subtype.val) K B := hproj.comp hPatch
  have hqK : EqOn q (fun z => e.symm (project (e z.val))) K := fun z hz => if_pos hz
  have hqJ : EqOn q Subtype.val J := by
    intro z hz
    by_cases hzK : z ∈ K
    · have hzt := hSource hzK
      have hplane' : (L.symm (e z.val)).2 = 0 :=
        (hplane _ (hPB (hPatch hzK))).mp (by
          change e.symm (e z.val) ∈ range F.embedding
          rw [e.left_inv hzt]
          exact hz.1)
      rw [hqK hzK]
      change e.symm (L ((L.symm (e z.val)).1, 0)) = z.val
      rw [← hplane', Prod.eta, L.apply_symm_apply, e.left_inv hzt]
    · exact if_neg hzK
  have hcProj : Continuous project :=
    L.continuous.comp ((continuous_fst.comp L.symm.continuous).prodMk continuous_const)
  have hcqK : ContinuousOn q K :=
    (e.symm.continuousOn.comp
      (hcProj.continuousOn.comp (e.continuousOn.comp continuous_subtype_val.continuousOn hSource)
        (mapsTo_univ _ _)) (fun _ hz => hB (hProj hz))).congr hqK
  have hJK : J ∪ K = univ := eq_univ_of_forall fun z => z.property
  have hcq : Continuous q := continuousOn_univ.mp (hJK ▸
    (continuousOn_union_iff_of_isClosed hJ hK).mpr
      ⟨continuous_subtype_val.continuousOn.congr hqJ, hcqK⟩)
  have hqr (z : A) : q z ∈ range F.embedding := by
    rcases z.property with hz | hz
    · exact hqJ hz ▸ hz.1
    · rw [hqK hz]
      exact (hplane _ (hProj hz)).mpr (by simp [project])
  let p' : A → F.S := fun z => (hqr z).choose
  have hp' : F.embedding ∘ p' = q := funext fun z => (hqr z).choose_spec
  let p : C(A, F.S) := ⟨p', hf.isInducing.continuous_iff.mpr (hp' ▸ hcq)⟩
  refine ⟨hold.union hpatch, hK, p, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => ⟨hSource hz, hPB (hPatch hz)⟩
  · change MapsTo (F.embedding ∘ p') K (e.source ∩ e ⁻¹' B)
    rw [hp']
    intro z hz
    rw [hqK hz]
    have hpr : project (e z.val) ∈ B := hProj hz
    exact ⟨e.map_target (hB hpr), by
      change e (e.symm (project (e z.val))) ∈ B
      rwa [e.right_inv (hB hpr)]⟩
  · change EqOn Subtype.val (F.embedding ∘ p') J
    rw [hp']
    exact hqJ.symm
  · change EqOn (F.embedding ∘ p') _ K
    rw [hp']
    exact hqK



private theorem fitCompactIntoBall {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : E ≃L[ℝ] H) (P : Set E) (hP : IsCompact P) (c : H)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ MapsTo (fun z => c + ε • J z) P (Metric.ball c r) := by
  obtain ⟨R, hR⟩ := (hP.image J.continuous).isBounded.subset_closedBall (0 : H)
  let ε := r / (2 * (max R 1))
  have hmax : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hε : 0 < ε := div_pos hr (by positivity)
  refine ⟨ε, hε, fun z hz => ?_⟩
  have hJR : ‖J z‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (mem_image_of_mem J hz)
  have hmul : ε * max R 1 = r / 2 := by
    dsimp [ε]
    field_simp
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hε]
  calc
    ε * ‖J z‖ ≤ ε * max R 1 := mul_le_mul_of_nonneg_left (hJR.trans (le_max_left _ _)) hε.le
    _ = r / 2 := hmul
    _ < r := by linarith

private theorem planeSurfaceChart_congr {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanModel 3) M] {A B V : Set M} (c : PlaneSurfaceChart A)
    (hV : IsOpen V) (hAB : ∀ x ∈ V, x ∈ B ↔ x ∈ A)
    (x : B) (hx : x.val ∈ c.ambient.source) (hxV : x.val ∈ V) :
    ∃ d : PlaneSurfaceChart B, x.val ∈ d.ambient.source := by
  let d := c.ambient.restr V
  have hd : d ∈ IsManifold.maximalAtlas (model 3) ∞ M :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (model 3)) c.maximal hV
  refine ⟨⟨d, c.equiv, hd, ?_⟩, ?_⟩
  · intro y hy
    have hsrc := d.map_target hy
    change d.symm y ∈ (c.ambient.restr V).source at hsrc
    rw [OpenPartialHomeomorph.restr_source' _ V hV] at hsrc
    change c.ambient.symm y ∈ c.ambient.source ∩ V at hsrc
    have hyt : y ∈ c.ambient.target := by
      have heq : c.ambient (c.ambient.symm y) = y := d.right_inv hy
      exact heq ▸ c.ambient.map_source hsrc.1
    exact (hAB _ hsrc.2).trans (c.plane y hyt)
  · change x.val ∈ (c.ambient.restr V).source
    rw [OpenPartialHomeomorph.restr_source' _ V hV]
    exact ⟨hx, hxV⟩

private theorem originalSurfaceChart {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanModel 3) M] {g : ℕ} (F : EmbeddedSurface M g)
    (x : range F.embedding) :
    ∃ d : PlaneSurfaceChart (range F.embedding), x.val ∈ d.ambient.source := by
  letI := F.topology
  letI := F.charts
  obtain ⟨z, hz⟩ := x.property
  obtain ⟨e, L, r, he, hsrc, hr, hB, hplane⟩ := embedded_plane_in_ball F.smoothEmbedding z
  let V := e.source ∩ e ⁻¹' Metric.ball (e (F.embedding z)) r
  have hV : IsOpen V := e.isOpen_inter_preimage Metric.isOpen_ball
  let d := e.restr V
  have hd : d ∈ IsManifold.maximalAtlas (model 3) ∞ M :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (model 3)) he hV
  refine ⟨⟨d, L, hd, ?_⟩, ?_⟩
  · intro y hy
    have hs := d.map_target hy
    change d.symm y ∈ (e.restr V).source at hs
    rw [OpenPartialHomeomorph.restr_source' _ V hV] at hs
    have h : e (e.symm y) ∈ Metric.ball (e (F.embedding z)) r := hs.2.2
    have heq : e (e.symm y) = y := d.right_inv hy
    exact hplane y (heq ▸ h)
  · change x.val ∈ (e.restr V).source
    rw [OpenPartialHomeomorph.restr_source' _ V hV, ← hz]
    exact ⟨hsrc, hsrc, Metric.mem_ball_self hr⟩



section TubeProfile

private theorem tubeAngle_deriv_zero :
    HasDerivAt tubeAngle (Real.pi * 1) 0 := by
  let u : ℝ → ℝ := fun t => (t + 1) / 2
  let v : ℝ → ℝ := fun t => 1 - u t
  let k := expNegInvGlue (1 / 2)
  have hk : 0 < k := expNegInvGlue.pos_of_pos (by norm_num)
  have hu : HasDerivAt u (1 / 2) 0 := by
    simpa [u] using ((hasDerivAt_id (0 : ℝ)).add_const 1).div_const 2
  have hv : HasDerivAt v (-(1 / 2)) 0 := hu.const_sub 1
  have ha : HasDerivAt expNegInvGlue (4 * k) (1 / 2) := by
    have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 / 2)
    simpa only [Polynomial.derivative_one, sub_zero, mul_one, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, one_mul,
      show ((1 / 2 : ℝ)⁻¹) ^ 2 = 4 by norm_num] using h
  have hau : HasDerivAt (expNegInvGlue ∘ u) (4 * k * (1 / 2)) 0 := by
    apply HasDerivAt.comp 0 _ hu
    simpa [u] using ha
  have hav : HasDerivAt (expNegInvGlue ∘ v) (4 * k * (-(1 / 2))) 0 := by
    apply HasDerivAt.comp 0 _ hv
    have hv₀ : v 0 = 1 / 2 := by norm_num [v, u]
    rw [hv₀]
    exact ha
  have hk₀ : (expNegInvGlue ∘ u) 0 = k := by
    change expNegInvGlue (u 0) = expNegInvGlue (1 / 2)
    rw [show u 0 = 1 / 2 by norm_num [u]]
  have hsum : ((expNegInvGlue ∘ u) + (expNegInvGlue ∘ v)) 0 = 2 * k := by
    have hvu : v 0 = 1 / 2 := by norm_num [v, u]
    change (expNegInvGlue ∘ u) 0 + expNegInvGlue (v 0) = _
    rw [hk₀, hvu]
    change k + k = 2 * k
    ring
  have hs : ((expNegInvGlue ∘ u) + (expNegInvGlue ∘ v)) 0 ≠ 0 := by
    rw [hsum]
    positivity
  have hder := (hau.div (hau.add hav) hs).const_mul Real.pi
  rw [hsum, hk₀] at hder
  have he : (4 * k * (1 / 2) * (2 * k) -
      k * (4 * k * (1 / 2) + 4 * k * -(1 / 2))) / (2 * k) ^ 2 = 1 := by
    field_simp
    ring
  rw [he] at hder
  exact hder

private theorem tubeProfile_regular (t : ℝ) :
    ∃ a : ℝ, HasDerivAt tubeAngle a t ∧ t ^ 2 + a ^ 2 ≠ 0 := by
  by_cases ht : t = 0
  · subst t
    exact ⟨_, tubeAngle_deriv_zero, by positivity⟩
  · have h : ContDiff ℝ ∞ tubeAngle :=
      contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
    exact ⟨_, (h.differentiable (by simp) t).hasDerivAt, by positivity⟩

private noncomputable def tubeProfileThicken (d t₀ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (tubeRadius q.1 + d * q.2, tubeAngle q.1 - t₀ * q.2)

private theorem tubeProfileThicken_deriv (t : ℝ) :
    ∃ (d : ℝ) (D : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
      HasFDerivAt (tubeProfileThicken d t) D.toContinuousLinearMap (t, 0) := by
  obtain ⟨d, hd, hregular⟩ := tubeProfile_regular t
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let G := ContinuousLinearMap.snd ℝ ℝ ℝ
  let D₁ := t • F + d • G
  let D₂ := d • F - t • G
  let D := D₁.prod D₂
  have hrad : HasDerivAt tubeRadius t t := by
    have h := (((hasDerivAt_id t).pow 2).div_const 2).const_add 1
    have eq : ((2 : ℕ) : ℝ) * id t ^ (2 - 1 : ℕ) * 1 / 2 = t := by simp
    rw [eq] at h
    exact h
  have hF : HasFDerivAt (fun q : ℝ × ℝ => q.1) F (t, 0) := F.hasFDerivAt
  have hG : HasFDerivAt (fun q : ℝ × ℝ => q.2) G (t, 0) := G.hasFDerivAt
  have hder : HasFDerivAt (tubeProfileThicken d t) D (t, 0) := by
    exact ((hrad.comp_hasFDerivAt (t, 0) hF).add (hG.const_smul d)).prodMk
      ((hd.comp_hasFDerivAt (t, 0) hF).sub (hG.const_smul t))
  have hker : ∀ x : ℝ × ℝ, D x = 0 → x = 0 := by
    intro x hx
    have h₁ : t * x.1 + d * x.2 = 0 := congrArg Prod.fst hx
    have h₂ : d * x.1 - t * x.2 = 0 := congrArg Prod.snd hx
    have e₁ : (t ^ 2 + d ^ 2) * x.1 = 0 := calc
      _ = t * (t * x.1 + d * x.2) + d * (d * x.1 - t * x.2) := by ring
      _ = 0 := by rw [h₁, h₂]; ring
    have e₂ : (t ^ 2 + d ^ 2) * x.2 = 0 := calc
      _ = d * (t * x.1 + d * x.2) - t * (d * x.1 - t * x.2) := by ring
      _ = 0 := by rw [h₁, h₂]; ring
    exact Prod.ext ((mul_eq_zero.mp e₁).resolve_left hregular)
      ((mul_eq_zero.mp e₂).resolve_left hregular)
  have hinj : Function.Injective D.toLinearMap := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, show D x = D y from hxy, sub_self]
  let E := (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
  exact ⟨d, E, hder⟩

end TubeProfile


section TubeCollar

private noncomputable abbrev bendPatch : Set (ℝ × ℝ × ℝ) :=
  range (fun p : TubeCircle × Icc (-2 : ℝ) 2 => bendTube p.1.val p.2.val)

private theorem bendPatch_compact : IsCompact bendPatch := by
  letI : CompactSpace TubeCircle := isCompact_iff_compactSpace.mp compact_tubeCircle
  letI : CompactSpace (Icc (-2 : ℝ) 2) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_range bendTube_embedding.continuous

private theorem tube_height_pos (p : TubeCircle) {t : ℝ} (ht : -1 < t ∧ t < 1) :
    0 < (bendTube p.val t).2.2 := by
  have hti : t ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hangle₀ : 0 < tubeAngle t :=
    mul_pos Real.pi_pos (Real.smoothTransition.pos_of_pos (by linarith [ht.1]))
  have hangleπ : tubeAngle t < Real.pi := by
    unfold tubeAngle
    exact mul_lt_of_lt_one_right Real.pi_pos
      (Real.smoothTransition.lt_one_of_lt_one (by linarith [ht.2]))
  exact mul_pos (tube_radial_pos p hti) (Real.sin_pos_of_pos_of_lt_pi hangle₀ hangleπ)

private theorem tubeCollar_radius {t : ℝ} (ht : t ≤ -1 ∨ 1 ≤ t) :
    3 / 2 ≤ tubeRadius t := by
  unfold tubeRadius
  rcases ht with h | h
  · nlinarith [mul_nonneg (show 0 ≤ -1-t by linarith) (show 0 ≤ 1-t by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ t+1 by linarith)]

private theorem tubeCollar_recover {x y c : ℝ} (hc : c = 4 ∨ c = -4)
    (h₀ : (3/2 : ℝ)^2 ≤ (x-c)^2 + y^2) (h₁ : (x-c)^2 + y^2 ≤ 3^2) :
    (x, y, 0) ∈ bendPatch := by
  let ρ := Real.sqrt ((x-c)^2 + y^2)
  have hρsq : ρ^2 = (x-c)^2 + y^2 := Real.sq_sqrt (by positivity)
  have hρ : 3/2 ≤ ρ ∧ ρ ≤ 3 := ⟨by nlinarith [Real.sqrt_nonneg ((x-c)^2 + y^2)],
    by nlinarith [Real.sqrt_nonneg ((x-c)^2 + y^2)]⟩
  have hρ₀ : ρ ≠ 0 := by linarith [hρ.1]
  let t := Real.sqrt (2 * (ρ-1))
  have htsq : t^2 = 2 * (ρ-1) := Real.sq_sqrt (by linarith [hρ.1])
  have ht : 1 ≤ t ∧ t ≤ 2 := ⟨by nlinarith [Real.sqrt_nonneg (2*(ρ-1)), hρ.1],
    by nlinarith [Real.sqrt_nonneg (2*(ρ-1)), hρ.2]⟩
  have hrt : tubeRadius t = ρ := by unfold tubeRadius; rw [htsq]; ring
  have hrnt : tubeRadius (-t) = ρ := by unfold tubeRadius; rw [neg_sq, htsq]; ring
  have hp : ((x-c)/ρ)^2 + (y/ρ)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hρsq, div_self (pow_ne_zero _ hρ₀)]
  rcases hc with hc | hc
  · let p : TubeCircle := ⟨((x-c)/ρ, y/ρ), hp⟩
    refine ⟨(p, ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩), ?_⟩
    change bendTube p.val (-t) = _
    rw [bendTube_flat_left _ (by linarith [ht.1]), hrnt]
    dsimp [p]
    rw [mul_div_cancel₀ _ hρ₀, mul_div_cancel₀ _ hρ₀, hc]
    ring_nf
  · let p : TubeCircle := ⟨(-(x-c)/ρ, y/ρ), by
      change ((-(x-c))/ρ)^2 + (y/ρ)^2 = 1
      simpa only [neg_div, neg_sq] using hp⟩
    refine ⟨(p, ⟨t, ⟨by linarith [ht.1], ht.2⟩⟩), ?_⟩
    change bendTube p.val t = _
    rw [bendTube_flat_right _ ht.1, hrt]
    dsimp [p]
    rw [mul_div_cancel₀ _ hρ₀, mul_div_cancel₀ _ hρ₀, hc]
    ring_nf

private theorem bendPatch_plane_iff (x y : ℝ) :
    (x, y, 0) ∈ bendPatch ↔
      ∃ c : ℝ, (c = 4 ∨ c = -4) ∧ (3/2 : ℝ)^2 ≤ (x-c)^2 + y^2 ∧ (x-c)^2 + y^2 ≤ 3^2 := by
  constructor
  · rintro ⟨⟨p, ⟨t, ht⟩⟩, h⟩
    change bendTube p.val t = (x, y, 0) at h
    have hcollar : t ≤ -1 ∨ 1 ≤ t := by
      by_contra! h'
      have hpos := tube_height_pos p h'
      rw [h] at hpos
      exact lt_irrefl _ hpos
    have hrad₀ := tubeCollar_radius hcollar
    have hrad₁ := tubeRadius_le_three ht
    have hp := p.property
    have he : (tubeRadius t * p.val.1)^2 + (tubeRadius t * p.val.2)^2 =
        (tubeRadius t)^2 := by
      rw [mul_pow, mul_pow, ← mul_add]
      change p.val.1^2 + p.val.2^2 = 1 at hp
      rw [hp, mul_one]
    rcases hcollar with hl | hr
    · refine ⟨4, Or.inl rfl, ?_⟩
      rw [bendTube_flat_left _ hl] at h
      simp only [Prod.mk.injEq, and_true] at h
      rw [← h.1, ← h.2, add_sub_cancel_left, he]
      constructor <;> nlinarith
    · refine ⟨-4, Or.inr rfl, ?_⟩
      rw [bendTube_flat_right _ hr] at h
      simp only [Prod.mk.injEq, and_true] at h
      rw [← h.1, ← h.2]
      have hx : -(4 + tubeRadius t * p.val.1) - -4 = -(tubeRadius t * p.val.1) := by ring
      rw [hx, neg_sq, he]
      constructor <;> nlinarith
  · rintro ⟨c, hc, h₀, h₁⟩
    exact tubeCollar_recover hc h₀ h₁

end TubeCollar


section TubeThicken

private noncomputable def polarPair (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2 * Real.cos q.1, q.2 * Real.sin q.1)

private theorem polarPair_contDiff : ContDiff ℝ ∞ polarPair := by
  unfold polarPair
  fun_prop

private theorem polarPair_derivative (a r : ℝ) (hr : r ≠ 0) :
    ∃ D : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasFDerivAt polarPair D.toContinuousLinearMap (a, r) := by
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  let D₁ := r • (-Real.sin a • P) + Real.cos a • Q
  let D₂ := r • (Real.cos a • P) + Real.sin a • Q
  let D := D₁.prod D₂
  have hP : HasFDerivAt (fun q : ℝ × ℝ => q.1) P (a, r) := P.hasFDerivAt
  have hQ : HasFDerivAt (fun q : ℝ × ℝ => q.2) Q (a, r) := Q.hasFDerivAt
  have hc := (Real.hasDerivAt_cos a).comp_hasFDerivAt (a,r) hP
  have hs := (Real.hasDerivAt_sin a).comp_hasFDerivAt (a,r) hP
  have hder : HasFDerivAt polarPair D (a,r) := by
    change HasFDerivAt (fun q : ℝ × ℝ =>
      (q.2 * Real.cos q.1, q.2 * Real.sin q.1)) D (a,r)
    simpa only [D, D₁, D₂, Function.comp_apply, Prod.fst, Prod.snd, Pi.mul_apply] using (hQ.mul hc).prodMk (hQ.mul hs)
  have hker : ∀ z : ℝ × ℝ, D z = 0 → z = 0 := by
    intro z hz
    have hx : Real.cos a * z.2 + (r * -Real.sin a) * z.1 = 0 := by
      simpa [D, D₁, P, Q, mul_assoc, add_comm] using congrArg Prod.fst hz
    have hy : Real.sin a * z.2 + (r * Real.cos a) * z.1 = 0 := by
      simpa [D, D₂, P, Q, mul_assoc, add_comm] using congrArg Prod.snd hz
    have htrig := Real.sin_sq_add_cos_sq a
    have h₁ : r * z.1 = 0 := calc
      _ = r * z.1 * (Real.sin a ^ 2 + Real.cos a ^ 2) := by rw [htrig, mul_one]
      _ = Real.cos a * (Real.sin a * z.2 + (r * Real.cos a) * z.1) -
          Real.sin a * (Real.cos a * z.2 + (r * -Real.sin a) * z.1) := by ring
      _ = 0 := by rw [hx, hy]; ring
    have h₂ : z.2 = 0 := calc
      _ = z.2 * (Real.sin a ^ 2 + Real.cos a ^ 2) := by rw [htrig, mul_one]
      _ = Real.sin a * (Real.sin a * z.2 + (r * Real.cos a) * z.1) +
          Real.cos a * (Real.cos a * z.2 + (r * -Real.sin a) * z.1) := by ring
      _ = 0 := by rw [hx, hy]; ring
    exact Prod.ext ((mul_eq_zero.mp h₁).resolve_left hr) h₂
  have hinj : Function.Injective D.toLinearMap := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, show D x = D y from hxy, sub_self]
  let E := (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
  exact ⟨E, hder⟩

private noncomputable def tubeThicken (d t : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let p := tubeProfileThicken d t q.2
  let b := 4 + p.1 * Real.cos q.1
  (b * Real.cos p.2, p.1 * Real.sin q.1, b * Real.sin p.2)

private theorem tubeThicken_contDiff (d t : ℝ) :
    ContDiff ℝ ∞ (tubeThicken d t) := by
  have hA : ContDiff ℝ ∞ tubeAngle :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hR : ContDiff ℝ ∞ tubeRadius := by unfold tubeRadius; fun_prop
  unfold tubeThicken tubeProfileThicken
  fun_prop

private theorem tubeThicken_core (d t s a : ℝ) :
    tubeThicken d t (a, s, 0) = bendTube (Real.cos a, Real.sin a) s := by
  simp [tubeThicken, tubeProfileThicken, bendTube]

private theorem tubeThicken_derivative (a t : ℝ) (ht : t ∈ Icc (-2 : ℝ) 2) :
    ∃ (d : ℝ) (D : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)),
      HasFDerivAt (tubeThicken d t) D.toContinuousLinearMap (a, t, 0) := by
  obtain ⟨d, D, hD⟩ := tubeProfileThicken_deriv t
  obtain ⟨F, hF⟩ := polarPair_derivative a (tubeRadius t) (tubeRadius_pos t).ne'
  let p : TubeCircle := ⟨(Real.cos a, Real.sin a), by
    change Real.cos a ^ 2 + Real.sin a ^ 2 = 1
    rw [add_comm, Real.sin_sq_add_cos_sq]⟩
  let b := 4 + tubeRadius t * Real.cos a
  obtain ⟨G, hG⟩ := polarPair_derivative (tubeAngle t) b (tube_radial_pos p ht).ne'
  let I : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  let A : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
    (LinearIsometryEquiv.prodAssoc ℝ ℝ ℝ ℝ).toContinuousLinearEquiv
  let B : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
    ContinuousLinearEquiv.prodComm ℝ (ℝ × ℝ) ℝ
  let C : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
    A.trans (I.prodCongr (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ))
  let translate : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) := fun q => ((4, 0), 0) + q
  have htranslate (q : (ℝ × ℝ) × ℝ) :
      HasFDerivAt translate (ContinuousLinearMap.id ℝ _) q :=
    (ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ)).hasFDerivAt.const_add _
  let D' := (((((((I.prodCongr D).trans A.symm).trans (F.prodCongr I)).trans
    (ContinuousLinearEquiv.refl ℝ _)).trans B).trans A.symm).trans (G.prodCongr I)).trans C
  have h₀ := HasFDerivAt.prodMap (p := (a,t,0)) I.toContinuousLinearMap.hasFDerivAt hD
  have h₁ := A.symm.toContinuousLinearMap.hasFDerivAt.comp (a,t,0) h₀
  have he₁ : (A.symm ∘ Prod.map I (tubeProfileThicken d t)) (a, t, 0) =
      ((a, tubeRadius t), tubeAngle t) := by
    change ((a, tubeRadius t + d * 0), tubeAngle t - t * 0) = _
    simp
  have h₂ := (he₁.symm ▸ (HasFDerivAt.prodMap (p := ((a,tubeRadius t),tubeAngle t))
    hF I.toContinuousLinearMap.hasFDerivAt)).comp (a,t,0) h₁
  have h₃ := (htranslate _).comp (a,t,0) h₂
  have h₄ := B.toContinuousLinearMap.hasFDerivAt.comp (a,t,0) h₃
  have h₅ := A.symm.toContinuousLinearMap.hasFDerivAt.comp (a,t,0) h₄
  have he₅ : (A.symm ∘ B ∘ translate ∘ Prod.map polarPair I ∘ A.symm ∘
      Prod.map I (tubeProfileThicken d t)) (a, t, 0) =
      ((tubeAngle t, b), tubeRadius t * Real.sin a) := by
    change ((0 + (tubeAngle t - t * 0), 4 + (tubeRadius t + d * 0) * Real.cos a),
      0 + (tubeRadius t + d * 0) * Real.sin a) = _
    simp [b]
  have h₆ := (he₅.symm ▸ (HasFDerivAt.prodMap (p := ((tubeAngle t,b),tubeRadius t * Real.sin a))
    hG I.toContinuousLinearMap.hasFDerivAt)).comp (a,t,0) h₅
  have h₇ := C.toContinuousLinearMap.hasFDerivAt.comp (a,t,0) h₆
  refine ⟨d, D', ?_⟩
  have hfun : (fun q => C ((Prod.map polarPair I)
      (A.symm (B (translate ((Prod.map polarPair I)
        (A.symm ((Prod.map I (tubeProfileThicken d t)) q)))))))) = tubeThicken d t := by
    funext q
    change (((4 + (tubeProfileThicken d t q.2).1 * Real.cos q.1) *
      Real.cos (0 + (tubeProfileThicken d t q.2).2)),
      0 + (tubeProfileThicken d t q.2).1 * Real.sin q.1,
      (4 + (tubeProfileThicken d t q.2).1 * Real.cos q.1) *
      Real.sin (0 + (tubeProfileThicken d t q.2).2)) = _
    simp only [zero_add, tubeThicken]
  exact hfun ▸ h₇

end TubeThicken

section CoverHone

private theorem cover_g_surjective {X : TopCat.{u}} (U V : Set X)
    [PathConnectedSpace (U ∩ V : Set X)] :
    Function.Surjective (HomologicalComplex.homologyMap (smallCoverShortComplex U V).g 1).hom := by
  let h := smallCoverShortExact U V
  have hf := cover_f_zero_degree_injective U V
  have he₁ := (h.homology_exact₁ 1 0 rfl).moduleCat_range_eq_ker
  have he₂ := (h.homology_exact₃ 1 0 rfl).moduleCat_range_eq_ker
  have hd : (h.δ 1 0 rfl).hom = 0 := by
    apply LinearMap.range_eq_bot.mp
    rw [he₁, LinearMap.ker_eq_bot.mpr hf]
  exact LinearMap.range_eq_top.mp (by rw [he₂, hd, LinearMap.ker_zero])

private noncomputable def coverPairEquiv {X : TopCat.{u}} (U V : Set X) (n : ℕ) :
    letI : Module ℤ (IntegralHomology U n × IntegralHomology V n) := Prod.instModule
    (smallCoverShortComplex U V).X₂.homology n ≃ₗ[ℤ]
      (IntegralHomology U n × IntegralHomology V n) := by
  letI : Module ℤ (IntegralHomology U n × IntegralHomology V n) := Prod.instModule
  let A := singularChains (singularSet (TopCat.of U))
  let B := singularChains (singularSet (TopCat.of V))
  let H := singularHomology n
  let p := (coverFirstProjection U V n).hom
  let q := (coverSecondProjection U V n).hom
  apply LinearEquiv.ofBijective (p.prod q)
  refine ⟨cover_homology_pair_injective U V n, ?_⟩
  rintro ⟨x,y⟩
  let l := (H.map (biprod.inl : A ⟶ A ⊞ B)).hom
  let r := (H.map (biprod.inr : B ⟶ A ⊞ B)).hom
  have h₁ : p.comp l = LinearMap.id := by
    change (H.map biprod.inl ≫ H.map biprod.fst).hom = _
    rw [← Functor.map_comp, biprod.inl_fst, H.map_id]
    rfl
  have h₂ : p.comp r = 0 := by
    change (H.map biprod.inr ≫ H.map biprod.fst).hom = _
    rw [← Functor.map_comp, biprod.inr_fst, Functor.map_zero]
    rfl
  have h₃ : q.comp l = 0 := by
    change (H.map biprod.inl ≫ H.map biprod.snd).hom = _
    rw [← Functor.map_comp, biprod.inl_snd, Functor.map_zero]
    rfl
  have h₄ : q.comp r = LinearMap.id := by
    change (H.map biprod.inr ≫ H.map biprod.snd).hom = _
    rw [← Functor.map_comp, biprod.inr_snd, H.map_id]
    rfl
  have h₁' : p (l x) = x := congrArg (fun t => t x) h₁
  have h₂' : p (r y) = 0 := congrArg (fun t => t y) h₂
  have h₃' : q (l x) = 0 := congrArg (fun t => t x) h₃
  have h₄' : q (r y) = y := congrArg (fun t => t y) h₄
  refine ⟨l x + r y, Prod.ext ?_ ?_⟩
  · change p (l x + r y) = x
    exact (map_add p (l x) (r y)).trans ((congrArg₂ (· + ·) h₁' h₂').trans (add_zero x))
  · change q (l x + r y) = y
    exact (map_add q (l x) (r y)).trans ((congrArg₂ (· + ·) h₃' h₄').trans (zero_add y))

private theorem one_coverHomology {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [PathConnectedSpace (U ∩ V : Set X)] :
    letI : Module ℤ (IntegralHomology U 1 × IntegralHomology V 1) := Prod.instModule
    ∃ g : (IntegralHomology U 1 × IntegralHomology V 1) →ₗ[ℤ] IntegralHomology X 1,
      Function.Surjective g ∧
      Function.Exact
        (((integralHomologyFunctor 1).map
            (setInclusion (X := X) (inter_subset_left : U ∩ V ⊆ U))).hom.prod
          (-((integralHomologyFunctor 1).map
            (setInclusion (X := X) (inter_subset_right : U ∩ V ⊆ V))).hom)) g := by
  letI : Module ℤ (IntegralHomology U 1 × IntegralHomology V 1) := Prod.instModule
  let S := smallCoverShortComplex U V
  let G := HomologicalComplex.homologyMap S.g 1
  let F := HomologicalComplex.homologyMap S.f 1
  let p := coverPairEquiv U V 1
  haveI := smallSet_homology_iso U V hU hV hUV 0
  let e := (asIso (HomologicalComplex.homologyMap
    (singularChainsMap (smallSet (X := X) U V).ι) 1)).toLinearEquiv
  let g := e.toLinearMap.comp (G.hom.comp p.symm.toLinearMap)
  refine ⟨g, e.surjective.comp ((cover_g_surjective U V).comp p.symm.surjective), ?_⟩
  let a := ((integralHomologyFunctor 1).map
    (setInclusion (X := X) (inter_subset_left : U ∩ V ⊆ U))).hom
  let b := ((integralHomologyFunctor 1).map
    (setInclusion (X := X) (inter_subset_right : U ∩ V ⊆ V))).hom
  have hF (x : IntegralHomology (U ∩ V : Set X) 1) : p (F.hom x) = (a.prod (-b)) x :=
    Prod.ext (congrArg (fun k => k.hom x) (cover_f_fst U V 1))
      (congrArg (fun k => k.hom x) (cover_f_snd U V 1))
  have h₀ : Function.Exact F.hom G.hom :=
    LinearMap.exact_iff.mpr ((smallCoverShortExact U V).homology_exact₂ 1).moduleCat_range_eq_ker.symm
  intro y
  change e (G.hom (p.symm y)) = 0 ↔ y ∈ range (a.prod (-b))
  have hez : e (G.hom (p.symm y)) = 0 ↔ G.hom (p.symm y) = 0 :=
    ⟨fun he => e.injective (he.trans (map_zero e).symm),
      fun he => (congrArg e he).trans (map_zero e)⟩
  rw [hez, h₀]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x, (hF x).symm.trans ((congrArg p hx).trans (p.apply_symm_apply y))⟩
  · rintro ⟨x,hx⟩
    exact ⟨x, p.injective ((hF x).trans (hx.trans (p.apply_symm_apply y).symm))⟩

end CoverHone

private theorem coverReplacement_homology₁ {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hUV' : U' ∪ V' = univ)
    [PathConnectedSpace (U ∩ V : Set X)] [PathConnectedSpace (U' ∩ V' : Set Y)]
    (mfU : MapsTo f U U') (mfV : MapsTo f V V')
    (hi : IsIso ((integralHomologyFunctor 1).map (coverRestrict f (mfU.inter_inter mfV))))
    (hu : IsIso ((integralHomologyFunctor 1).map (coverRestrict f mfU)))
    (hV'₁ : IsZero (IntegralHomology V' 1))
    (hCV : (integralHomologyFunctor 1).map
      (setInclusion (X := X) (inter_subset_right : U ∩ V ⊆ V)) = 0) :
    letI : Module ℤ (IntegralHomology Y 1 × IntegralHomology V 1) := Prod.instModule
    Nonempty (IntegralHomology X 1 ≃ₗ[ℤ]
      (IntegralHomology Y 1 × IntegralHomology V 1)) := by
  letI : Module ℤ (IntegralHomology Y 1 × IntegralHomology V 1) := Prod.instModule
  letI : Module ℤ (IntegralHomology U 1 × IntegralHomology V 1) := Prod.instModule
  letI : Module ℤ (IntegralHomology U' 1 × IntegralHomology V' 1) := Prod.instModule
  let H := integralHomologyFunctor 1
  let i := H.map (coverRestrict f (mfU.inter_inter mfV))
  let j := H.map (coverRestrict f mfU)
  let a := H.map (setInclusion (X := X) (inter_subset_left : U ∩ V ⊆ U))
  let a' := H.map (setInclusion (X := Y) (inter_subset_left : U' ∩ V' ⊆ U'))
  let b := H.map (setInclusion (X := X) (inter_subset_right : U ∩ V ⊆ V))
  let b' := H.map (setInclusion (X := Y) (inter_subset_right : U' ∩ V' ⊆ V'))
  have he : i ≫ a' = a ≫ j := by
    change H.map (coverRestrict f (mfU.inter_inter mfV)) ≫ H.map (setInclusion _) =
      H.map (setInclusion _) ≫ H.map (coverRestrict f mfU)
    rw [← Functor.map_comp, ← Functor.map_comp,
      coverRestrict_square f (mfU.inter_inter mfV) mfU inter_subset_left inter_subset_left]
  have he' (z : IntegralHomology (U ∩ V : Set X) 1) : a'.hom (i.hom z) = j.hom (a.hom z) :=
    congrArg (fun k => k z) he
  obtain ⟨g, hg, hge⟩ := one_coverHomology U V hU hV hUV
  obtain ⟨g', hg', hge'⟩ := one_coverHomology U' V' hU' hV' hUV'
  haveI : Subsingleton (IntegralHomology V' 1) := ModuleCat.isZero_iff_subsingleton.mp hV'₁
  have hb : b.hom = 0 := congrArg ModuleCat.Hom.hom hCV
  let q : (IntegralHomology U 1 × IntegralHomology V 1) →ₗ[ℤ]
      IntegralHomology Y 1 × IntegralHomology V 1 :=
    (g'.comp ((j.hom.comp (LinearMap.fst _ _ _)).prod 0)).prod (LinearMap.snd _ _ _)
  have hq : Function.Surjective q := by
    rintro ⟨y,v⟩
    obtain ⟨⟨a₀,b₀⟩, hab⟩ := hg' y
    obtain ⟨x,hx⟩ := (ConcreteCategory.bijective_of_isIso j).2 a₀
    refine ⟨(x,v), Prod.ext ?_ rfl⟩
    change g' (j.hom x, 0) = y
    rwa [hx, Subsingleton.elim (0 : IntegralHomology V' 1) b₀]
  have hk : LinearMap.ker g = LinearMap.ker q := by
    ext z
    change g z = 0 ↔ q z = 0
    have hge₀ : g z = 0 ↔ z ∈ range (a.hom.prod (-b.hom)) := hge z
    have hge₁ : g' (j.hom z.1, 0) = 0 ↔
        (j.hom z.1, 0) ∈ range (a'.hom.prod (-b'.hom)) := hge' _
    rw [hge₀]
    constructor
    · rintro ⟨w, rfl⟩
      apply Prod.ext
      · change g' (j.hom (a.hom w), 0) = 0
        exact hge₁.mpr ⟨i.hom w, Prod.ext (he' w) (Subsingleton.elim _ _)⟩
      · change (-b.hom) w = 0
        simp [hb]
    · intro hz
      have hz₁ : g' (j.hom z.1, 0) = 0 := congrArg Prod.fst hz
      have hz₂ : z.2 = 0 := congrArg Prod.snd hz
      obtain ⟨w, hw⟩ := hge₁.mp hz₁
      obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso i).2 w
      refine ⟨v, Prod.ext ?_ ?_⟩
      · apply (ConcreteCategory.bijective_of_isIso j).1
        change j.hom (a.hom v) = j.hom z.1
        rw [← he', hv]
        exact congrArg Prod.fst hw
      · change (-b.hom) v = z.2
        simp [hb, hz₂]
  exact ⟨(g.quotKerEquivOfSurjective hg).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hq))⟩


private noncomputable def splitIntExtension {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (d : B →+ ℤ) (hi : Function.Injective i) (hd : Function.Surjective d)
    (he : ∀ x, d x = 0 ↔ x ∈ range i) : (A × ℤ) ≃+ B := by
  let b := (hd 1).choose
  have hb : d b = 1 := (hd 1).choose_spec
  have hs (n : ℤ) : d (n • b) = n := by
    rw [map_zsmul, hb]
    simp
  have hdi (x : A) : d (i x) = 0 := (he _).mpr ⟨x,rfl⟩
  let Q : (A × ℤ) →+ B := i.coprod (zmultiplesHom B b)
  have hQ (x : A × ℤ) : d (Q x) = x.2 := by
    change d (i x.1 + x.2 • b) = x.2
    rw [map_add, hdi, hs, zero_add]
  refine AddEquiv.ofBijective Q ⟨?_, ?_⟩
  · rintro ⟨x,m⟩ ⟨y,n⟩ h
    have hmn : m = n := (hQ (x,m)).symm.trans ((congrArg d h).trans (hQ (y,n)))
    subst n
    change i x + m • b = i y + m • b at h
    exact Prod.ext (hi (add_right_cancel h)) rfl
  · intro x
    have hx : d (x - d x • b) = 0 := by rw [map_sub, hs, sub_self]
    obtain ⟨a, ha⟩ := (he _).mp hx
    refine ⟨(a,d x), ?_⟩
    change i a + d x • b = x
    rw [ha, sub_add_cancel]

private theorem cover_kernel_eq_path {X : TopCat.{u}} (U V : Set X)
    (hcU : PathConnectedSpace U) (hcV : PathConnectedSpace V) :
    LinearMap.ker (HomologicalComplex.homologyMap (smallCoverShortComplex U V).f 0).hom =
      ReducedZero (U ∩ V : Set X) := by
  letI := hcU
  letI := hcV
  let S := smallCoverShortComplex U V
  let A := singularChains (singularSet (TopCat.of U))
  let B := singularChains (singularSet (TopCat.of V))
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) 0
  let p : F.obj S.X₁ ⟶ F.obj A := F.map (singularChainsMap (inclusionLeft U V))
  let q : F.obj S.X₁ ⟶ F.obj B := F.map (singularChainsMap (inclusionRight U V))
  let ε : F.obj S.X₁ ⟶ intCoefficient.{u} := (TopCat.of (U ∩ V : Set X)).singularHomology₀ε intCoefficient
  let εU : F.obj A ⟶ intCoefficient.{u} := (TopCat.of U).singularHomology₀ε intCoefficient
  let εV : F.obj B ⟶ intCoefficient.{u} := (TopCat.of V).singularHomology₀ε intCoefficient
  have hεU : p ≫ εU = ε := augmentation_natural (inclusionLeft U V)
  have hεV : q ≫ εV = ε := augmentation_natural (inclusionRight U V)
  haveI : IsIso εU := by
    change IsIso ((TopCat.of U).singularHomology₀ε intCoefficient.{u})
    infer_instance
  haveI : IsIso εV := by
    change IsIso ((TopCat.of V).singularHomology₀ε intCoefficient.{u})
    infer_instance
  let t : F.obj S.X₁ ⟶ F.obj (A ⊞ B) := F.map S.f
  have hp : t ≫ F.map (biprod.fst : A ⊞ B ⟶ A) = p := by
    change F.map (biprod.lift (singularChainsMap (inclusionLeft U V))
      (-singularChainsMap (inclusionRight U V))) ≫ F.map (biprod.fst : A ⊞ B ⟶ A) = _
    rw [← F.map_comp, biprod.lift_fst]
    rfl
  have hq : t ≫ F.map (biprod.snd : A ⊞ B ⟶ B) = -q := by
    change F.map (biprod.lift (singularChainsMap (inclusionLeft U V))
      (-singularChainsMap (inclusionRight U V))) ≫ F.map (biprod.snd : A ⊞ B ⟶ B) = _
    rw [← F.map_comp, biprod.lift_snd, F.map_neg]
    rfl
  have htotal : F.map (biprod.fst : A ⊞ B ⟶ A) ≫ F.map (biprod.inl : A ⟶ A ⊞ B) +
      F.map (biprod.snd : A ⊞ B ⟶ B) ≫ F.map (biprod.inr : B ⟶ A ⊞ B) = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  ext x
  change t x = 0 ↔ ε x = 0
  have hp' : (F.map (biprod.fst : A ⊞ B ⟶ A)) (t x) = p x := congrArg (fun k => k x) hp
  have hq' : (F.map (biprod.snd : A ⊞ B ⟶ B)) (t x) = -q x := congrArg (fun k => k x) hq
  have hεU' : εU (p x) = ε x := congrArg (fun k => k x) hεU
  have hεV' : εV (q x) = ε x := congrArg (fun k => k x) hεV
  constructor
  · intro hx
    rw [← hεU', ← hp', hx]
    change εU.hom ((F.map (biprod.fst : A ⊞ B ⟶ A)).hom 0) = 0
    rw [map_zero]
    exact map_zero εU.hom
  · intro hx
    have hp0 : p x = 0 := (ConcreteCategory.bijective_of_isIso εU).1
      (hεU'.trans (hx.trans (map_zero εU.hom).symm))
    have hq0 : q x = 0 := (ConcreteCategory.bijective_of_isIso εV).1
      (hεV'.trans (hx.trans (map_zero εV.hom).symm))
    have hpost := congrArg (fun k : F.obj (A ⊞ B) ⟶ F.obj (A ⊞ B) => k (t x)) htotal
    change (F.map (biprod.inl : A ⟶ A ⊞ B)) ((F.map (biprod.fst : A ⊞ B ⟶ A)) (t x)) +
        (F.map (biprod.inr : B ⟶ A ⊞ B)) ((F.map (biprod.snd : A ⊞ B ⟶ B)) (t x)) = t x at hpost
    rw [hp', hq', hp0, hq0, neg_zero] at hpost
    exact hpost.symm.trans (by
      change (F.map (biprod.inl : A ⟶ A ⊞ B)).hom 0 + (F.map (biprod.inr : B ⟶ A ⊞ B)).hom 0 = 0
      simp)

private theorem localH₁Cover {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [PathConnectedSpace U] [PathConnectedSpace V]
    (hleft : IsIso ((integralHomologyFunctor 1).map
      (setInclusion (X := X) (inter_subset_left : U ∩ V ⊆ U))))
    (hzero : ReducedZero (U ∩ V : Set X) ≃ₗ[ℤ] ℤ)
    (hv : IntegralHomology V 1 ≃ₗ[ℤ] ℤ)
    (hU₂ : IsZero (IntegralHomology U 2)) (hV₂ : IsZero (IntegralHomology V 2)) :
    Nonempty (IntegralHomology X 1 ≃ₗ[ℤ] (ℤ × ℤ)) ∧ IsZero (IntegralHomology X 2) := by
  let S := smallCoverShortComplex U V
  let hs := smallCoverShortExact U V
  let F := singularHomology 1
  let f := F.map S.f
  let g := F.map S.g
  let δ := hs.δ 1 0 rfl
  haveI := smallSet_homology_iso U V hU hV hUV 0
  haveI := smallSet_homology_iso U V hU hV hUV 1
  let e := (asIso (HomologicalComplex.homologyMap
    (singularChainsMap (smallSet (X := X) U V).ι) 1)).toLinearEquiv
  let p := (coverFirstProjection U V 1).hom
  let q := (coverSecondProjection U V 1).hom
  let j := (F.map biprod.inr : IntegralHomology V 1 ⟶ S.X₂.homology 1).hom
  let a := (integralHomologyFunctor 1).map (setInclusion (X := X)
    (inter_subset_left : U ∩ V ⊆ U))
  have hpf (x : IntegralHomology (U ∩ V : Set X) 1) : p (f.hom x) = a.hom x :=
    congrArg (fun k => k.hom x) (cover_f_fst U V 1)
  have hpj (x : IntegralHomology V 1) : p (j x) = 0 := by
    have he : F.map biprod.inr ≫ coverFirstProjection U V 1 = 0 := by
      change F.map biprod.inr ≫ F.map biprod.fst = _
      rw [← Functor.map_comp, biprod.inr_fst, Functor.map_zero]
      rfl
    exact congrArg (fun k => k.hom x) he
  have hqj (x : IntegralHomology V 1) : q (j x) = x := by
    have he : F.map biprod.inr ≫ coverSecondProjection U V 1 = 𝟙 (IntegralHomology V 1) := by
      change F.map biprod.inr ≫ F.map biprod.snd = _
      rw [← Functor.map_comp, biprod.inr_snd, F.map_id]
      rfl
    exact congrArg (fun k => k.hom x) he
  have ha := ConcreteCategory.bijective_of_isIso a
  have hf : Function.Injective f.hom :=
    fun x y h => ha.1 ((hpf x).symm.trans ((congrArg p h).trans (hpf y)))
  have hfg : Function.Exact f.hom g.hom :=
    LinearMap.exact_iff.mpr (hs.homology_exact₂ 1).moduleCat_range_eq_ker.symm
  have hgδ : Function.Exact g.hom δ.hom :=
    LinearMap.exact_iff.mpr (hs.homology_exact₃ 1 0 rfl).moduleCat_range_eq_ker.symm
  have hred : LinearMap.range δ.hom = ReducedZero (U ∩ V : Set X) :=
    (hs.homology_exact₁ 1 0 rfl).moduleCat_range_eq_ker.trans
      (cover_kernel_eq_path U V inferInstance inferInstance)
  let δ' := δ.hom.rangeRestrict
  let r : LinearMap.range δ.hom ≃ₗ[ℤ] ℤ := hred ▸ hzero
  let d := r.toAddEquiv.toAddMonoidHom.comp δ'.toAddMonoidHom
  let i := g.hom.comp j
  have hi : Function.Injective i := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, hy⟩ := (hfg (j x)).mp hx
    have hy₀ : y = 0 := ha.1 ((hpf y).symm.trans
      ((congrArg p hy).trans ((hpj x).trans a.hom.map_zero.symm)))
    have hx' : q (f.hom y) = x := (congrArg q hy).trans (hqj x)
    exact hx'.symm.trans ((congrArg (fun z => q (f.hom z)) hy₀).trans
      ((congrArg q f.hom.map_zero).trans q.map_zero))
  have hid : ∀ x, d x = 0 ↔ x ∈ range i := by
    intro x
    have hx : d x = 0 ↔ δ.hom x = 0 := by
      change r (δ' x) = 0 ↔ _
      rw [← map_zero r, r.injective.eq_iff]
      exact Subtype.ext_iff
    rw [hx, hgδ x]
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨w, hw⟩ := ha.2 (p z)
      let z' : S.X₂.homology 1 := (z : S.X₂.homology 1) - f.hom w
      have hpz : p z' = 0 := (p.map_sub _ _).trans
        ((congrArg (fun n => p z - n) ((hpf w).trans hw)).trans (sub_self _))
      have heq : j (q z') = z' := cover_homology_pair_injective U V 1
        (Prod.ext ((hpj _).trans hpz.symm) (hqj _))
      refine ⟨q z', ?_⟩
      change g.hom (j (q z')) = g.hom z
      exact (congrArg g.hom heq).trans ((g.hom.map_sub _ _).trans
        ((congrArg (fun n => g.hom z - n) ((hfg _).mpr ⟨w,rfl⟩)).trans (sub_zero _)))
    · rintro ⟨z,rfl⟩
      exact ⟨j z,rfl⟩
  constructor
  · have hd : Function.Surjective d := r.surjective.comp δ.hom.surjective_rangeRestrict
    let k := (splitIntExtension i.toAddMonoidHom d hi hd hid).symm
    exact ⟨(e.symm.toAddEquiv.trans (k.trans
      (hv.toAddEquiv.prodCongr (AddEquiv.refl ℤ)))).toIntLinearEquiv⟩
  · have hz : IsZero (S.X₂.homology 2) := chainHomology_biprod_zero 2 hU₂ hV₂
    let δ₂ := hs.δ 2 1 rfl
    haveI : Mono δ₂ := hs.mono_δ 2 1 rfl hz
    have hd₂ : Function.Injective δ₂.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
    have hh : LinearMap.range δ₂.hom = ⊥ :=
      (hs.homology_exact₁ 2 1 rfl).moduleCat_range_eq_ker.trans (LinearMap.ker_eq_bot.mpr hf)
    have hZ : IsZero (S.X₃.homology 2) := ModuleCat.isZero_iff_subsingleton.mpr
      ⟨fun x y => hd₂ ((DFunLike.congr_fun (LinearMap.range_eq_bot.mp hh)) x |>.trans
        ((DFunLike.congr_fun (LinearMap.range_eq_bot.mp hh)) y).symm)⟩
    exact IsZero.of_iso hZ (asIso (HomologicalComplex.homologyMap
      (singularChainsMap (smallSet (X := X) U V).ι) 2)).symm


private theorem handleCoverHomology {X Y : TopCat.{u}} (f : X ⟶ Y) (g : ℕ)
    {U V : Set X} {U' V' : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hUV' : U' ∪ V' = univ)
    [PathConnectedSpace (U ∩ V : Set X)] [PathConnectedSpace (U' ∩ V' : Set Y)]
    (mfU : MapsTo f U U') (mfV : MapsTo f V V')
    (hi : ∀ n, IsIso ((integralHomologyFunctor n).map
      (coverRestrict f (mfU.inter_inter mfV))))
    (hu : ∀ n, IsIso ((integralHomologyFunctor n).map (coverRestrict f mfU)))
    (hV₁ : IntegralHomology V 1 ≃ₗ[ℤ] (ℤ × ℤ))
    (hV₂ : IsZero (IntegralHomology V 2)) [ContractibleSpace V']
    (hCV : (integralHomologyFunctor 1).map
      (setInclusion (X := X) (inter_subset_right : U ∩ V ⊆ V)) = 0)
    (hg : HasGenus Y g) :
    HasGenus X (g + 1) ∧ IsIso ((integralHomologyFunctor 2).map f) := by
  have hV'₁ := positive_homology_contractible V' 1 one_ne_zero
  have hV'₂ := positive_homology_contractible V' 2 (by decide)
  constructor
  · letI : Module ℤ (IntegralHomology Y 1 × IntegralHomology V 1) := Prod.instModule
    obtain ⟨e⟩ := coverReplacement_homology₁ f hU hV hUV hU' hV' hUV' mfU mfV
      (hi 1) (hu 1) hV'₁ hCV
    obtain ⟨b⟩ := hg
    let k := b.toAddEquiv.prodCongr
      (hV₁.toAddEquiv.trans (LinearEquiv.finTwoArrow ℤ ℤ).symm.toAddEquiv)
    let l := (LinearEquiv.sumArrowLequivProdArrow (Fin (2 * g)) (Fin 2) ℤ ℤ).symm
    let m := LinearEquiv.piCongrLeft ℤ (fun _ : Fin (2 * g + 2) => ℤ) finSumFinEquiv
    have he : 2 * (g + 1) = 2 * g + 2 := by omega
    rw [HasGenus, he]
    exact ⟨(e.toAddEquiv.trans (k.trans (l.toAddEquiv.trans m.toAddEquiv))).toIntLinearEquiv⟩
  · exact coverReplacement_homology₂ f hU hV hUV hU' hV' hUV' mfU mfV
      hi hu hV₂ hV'₂ hCV (hV'₁.eq_of_tgt _ _)

section HandleGeometry

section TubeLocalLevel

private noncomputable def toUnitCircle (p : TubeCircle) : Circle :=
  ⟨⟨p.val.1, p.val.2⟩, by
    change (⟨p.val.1, p.val.2⟩ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]
    have hp := p.property
    change (p.val.1 : ℝ) ^ 2 + p.val.2 ^ 2 = 1 at hp
    rw [← pow_two, ← pow_two, hp, Real.sqrt_one]⟩

private noncomputable def tubeLocalAngle (p q : TubeCircle) : ℝ :=
  Complex.arg (toUnitCircle p) + Complex.arg (↑(toUnitCircle q / toUnitCircle p))

private theorem tubeLocalAngle_continuousAt (p : TubeCircle) :
    ContinuousAt (tubeLocalAngle p) p := by
  have hc : Continuous (fun q : TubeCircle => (toUnitCircle q : ℂ)) := by
    change Continuous (Complex.equivRealProdCLM.symm ∘ (Subtype.val : TubeCircle → ℝ × ℝ))
    exact Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
  have h : Continuous (fun q : TubeCircle => (↑(toUnitCircle q / toUnitCircle p) : ℂ)) := by
    simp only [Circle.coe_div]
    exact hc.div_const _
  have h₁ : (↑(toUnitCircle p / toUnitCircle p) : ℂ) ∈ Complex.slitPlane := by
    simpa using Complex.one_mem_slitPlane
  have hh : ContinuousAt
      (fun q : TubeCircle => Complex.arg (↑(toUnitCircle q / toUnitCircle p) : ℂ)) p :=
    (Complex.continuousAt_arg h₁).comp (f := fun q : TubeCircle =>
      (↑(toUnitCircle q / toUnitCircle p) : ℂ)) h.continuousAt
  exact continuousAt_const.add hh

private theorem tubeLocalAngle_coordinates (p q : TubeCircle) :
    (Real.cos (tubeLocalAngle p q), Real.sin (tubeLocalAngle p q)) = q.val := by
  have h : Circle.exp (tubeLocalAngle p q) = toUnitCircle q := by
    rw [tubeLocalAngle, Circle.exp_add, Circle.exp_arg, Circle.exp_arg]
    rw [← mul_div_assoc, mul_div_cancel_left]
  have hc : Complex.exp ((tubeLocalAngle p q : ℂ) * Complex.I) = (toUnitCircle q : ℂ) :=
    congrArg (fun z : Circle => (z : ℂ)) h
  exact Prod.ext
    ((Complex.exp_ofReal_mul_I_re _).symm.trans (congrArg Complex.re hc))
    ((Complex.exp_ofReal_mul_I_im _).symm.trans (congrArg Complex.im hc))

private theorem bendPatch_local_level (p : TubeCircle) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    ∃ d : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ),
      bendTube p.val t ∈ d.target ∧ ContDiffOn ℝ ∞ d.symm d.target ∧
      ContDiffOn ℝ ∞ d d.source ∧
      ∀ y ∈ d.target, y ∈ bendPatch ↔ (d.symm y).2.2 = 0 := by
  let a := tubeLocalAngle p p
  let W : Set (ℝ × ℝ × ℝ) := univ ×ˢ (Ioo (-2 : ℝ) 2 ×ˢ univ)
  have hW : IsOpen W := isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ)
  obtain ⟨k, D, hD⟩ := tubeThicken_derivative a t (Ioo_subset_Icc_self ht)
  obtain ⟨d, h0, hdW, hd, hs, hs'⟩ :=
    smooth_local_inverse hW (show (a,t,0) ∈ W from ⟨trivial, ht, trivial⟩)
      (tubeThicken_contDiff k t).contDiffOn hD
  let P := TubeCircle × Icc (-2 : ℝ) 2
  let w : P := (p, ⟨t, Ioo_subset_Icc_self ht⟩)
  let b : P → ℝ × ℝ × ℝ := fun q => bendTube q.1.val q.2.val
  let l : P → ℝ × ℝ × ℝ := fun q => (tubeLocalAngle p q.1, q.2.val, 0)
  have hl₁ : ContinuousAt (fun q : P => tubeLocalAngle p q.1) w := by
    have hf : ContinuousAt (Prod.fst : P → TubeCircle) w := continuousAt_fst
    have hg : ContinuousAt (tubeLocalAngle p) w.1 := tubeLocalAngle_continuousAt p
    exact hg.comp hf
  have hl₂ : ContinuousAt (fun q : P => (q.2.val : ℝ)) w :=
    continuous_subtype_val.continuousAt.comp continuousAt_snd
  have hl : ContinuousAt l w :=
    hl₁.prodMk (hl₂.prodMk (continuousAt_const (y := (0 : ℝ))))
  have hdl (q : P) : d (l q) = b q := by
    change d (tubeLocalAngle p q.1, q.2.val, 0) = b q
    rw [congrFun hd, tubeThicken_core, tubeLocalAngle_coordinates]
  have hn : l ⁻¹' d.source ∈ nhds w :=
    hl.preimage_mem_nhds (d.open_source.mem_nhds h0)
  rw [bendTube_embedding.nhds_eq_comap] at hn
  obtain ⟨N, hN, hsub⟩ := Filter.mem_comap.mp hn
  obtain ⟨O, hON, ho, hwO⟩ := _root_.mem_nhds_iff.mp hN
  let e := d.symm.restrOpen O ho
  have het : e.target ⊆ d.source := inter_subset_left
  have hes : e.source ⊆ d.target := inter_subset_left
  have hws : b w ∈ d.target := hdl w ▸ d.map_source h0
  refine ⟨e.symm, ⟨hws, hwO⟩, hs'.mono hes, hs.mono het, ?_⟩
  intro y hy
  change y ∈ bendPatch ↔ (d.symm y).2.2 = 0
  constructor
  · rintro ⟨q, rfl⟩
    have hq : l q ∈ d.source := hsub (hON hy.2)
    change (d.symm (b q)).2.2 = 0
    rw [← hdl q, d.left_inv hq]
  · intro hy₀
    have hby := hdW (d.map_target hy.1)
    let q : TubeCircle :=
      ⟨(Real.cos (d.symm y).1, Real.sin (d.symm y).1), by
        change Real.cos _ ^ 2 + Real.sin _ ^ 2 = 1
        rw [add_comm, Real.sin_sq_add_cos_sq]⟩
    refine ⟨(q, ⟨(d.symm y).2.1, Ioo_subset_Icc_self hby.2.1⟩), ?_⟩
    change bendTube (Real.cos (d.symm y).1, Real.sin (d.symm y).1) (d.symm y).2.1 = y
    rw [← tubeThicken_core k t, ← hy₀]
    exact (congrFun hd _).symm.trans (d.right_inv hy.1)

end TubeLocalLevel

private abbrev HandleModel := ℝ × ℝ × ℝ

private def handleRadiusSq (c : ℝ) (z : HandleModel) : ℝ := (z.1 - c)^2 + z.2.1^2

private def handleHoles (a : ℝ) : Set HandleModel :=
  {z | handleRadiusSq 4 z < a^2 ∨ handleRadiusSq (-4) z < a^2}

private def handleClosedDisks (a : ℝ) : Set HandleModel :=
  {z | z.2.2 = 0 ∧ (handleRadiusSq 4 z ≤ a^2 ∨ handleRadiusSq (-4) z ≤ a^2)}

private theorem continuous_handleRadiusSq (c : ℝ) : Continuous (handleRadiusSq c) :=
  (continuous_fst.sub continuous_const).pow 2 |>.add
    ((continuous_fst.comp continuous_snd).pow 2)

private theorem handleHoles_open (a : ℝ) : IsOpen (handleHoles a) :=
  (isOpen_lt (continuous_handleRadiusSq 4) continuous_const).union
    (isOpen_lt (continuous_handleRadiusSq (-4)) continuous_const)

private theorem handleClosedDisks_closed (a : ℝ) : IsClosed (handleClosedDisks a) :=
  (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const).inter
    ((isClosed_le (continuous_handleRadiusSq 4) continuous_const).union
      (isClosed_le (continuous_handleRadiusSq (-4)) continuous_const))

private theorem handleClosedDisks_subset_cube {a : ℝ} (ha : a^2 ≤ 4) :
    handleClosedDisks a ⊆ closedBall (0 : HandleModel) 8 := by
  rintro ⟨x,y,z⟩ ⟨hz, h⟩
  have hz' : z = 0 := hz
  have hx : |x| ≤ 8 := (abs_le).mpr (by
    rcases h with (h | h) <;> dsimp [handleRadiusSq] at h <;>
      constructor <;> nlinarith [sq_nonneg y])
  have hy : |y| ≤ 8 := (abs_le).mpr (by
    rcases h with (h | h) <;> dsimp [handleRadiusSq] at h <;>
      constructor <;> nlinarith [sq_nonneg (x-4), sq_nonneg (x- -4)])
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
  exact max_le (by simpa [Real.norm_eq_abs] using hx)
    (max_le (by simpa [Real.norm_eq_abs] using hy) (by simp [hz']))

private theorem handleClosedDisks_compact {a : ℝ} (ha : a^2 ≤ 4) :
    IsCompact (handleClosedDisks a) :=
  (isCompact_closedBall (0 : HandleModel) 8).of_isClosed_subset
    (handleClosedDisks_closed a) (handleClosedDisks_subset_cube ha)

private noncomputable def handleCore : Set HandleModel :=
  range (fun p : TubeCircle × Icc (-1 : ℝ) 1 => bendTube p.1.val p.2.val)

private theorem handleCore_subset_patch : handleCore ⊆ bendPatch := by
  rintro _ ⟨⟨p, ⟨t, ht⟩⟩, rfl⟩
  exact ⟨(p, ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩), rfl⟩

private theorem handleCore_compact : IsCompact handleCore := by
  letI : CompactSpace TubeCircle := isCompact_iff_compactSpace.mp compact_tubeCircle
  letI : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_range (bendTube_contDiff.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))

private theorem handlePatch_subset_cube : bendPatch ⊆ ball (0 : HandleModel) 8 := by
  rintro _ ⟨⟨p, ⟨t,ht⟩⟩, rfl⟩
  have hrad := tubeRadius_le_three ht
  have hrad₀ := (tubeRadius_pos t).le
  have hp := p.property
  change p.val.1^2 + p.val.2^2 = 1 at hp
  have hx : |p.val.1| ≤ 1 := abs_le.mpr (tubeCircle_fst_bound p)
  have hy : |p.val.2| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg p.val.1], by nlinarith [sq_nonneg p.val.1]⟩
  have h₁ : |tubeRadius t * p.val.1| ≤ 3 := by
    rw [abs_mul, abs_of_nonneg hrad₀]
    exact (mul_le_of_le_one_right hrad₀ hx).trans hrad
  have h₂ : |tubeRadius t * p.val.2| ≤ 3 := by
    rw [abs_mul, abs_of_nonneg hrad₀]
    exact (mul_le_of_le_one_right hrad₀ hy).trans hrad
  have h₃ : |4 + tubeRadius t * p.val.1| ≤ 7 := by
    linarith [abs_add_le (4 : ℝ) (tubeRadius t * p.val.1), abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)]
  have hc := Real.abs_cos_le_one (tubeAngle t)
  have hs := Real.abs_sin_le_one (tubeAngle t)
  change bendTube p.val t ∈ ball (0 : HandleModel) 8
  rw [mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
  rw [max_lt_iff, max_lt_iff]
  simp only [bendTube, Real.norm_eq_abs, abs_mul] at *
  exact ⟨(mul_le_of_le_one_right (abs_nonneg _) hc).trans_lt (lt_of_le_of_lt h₃ (by norm_num)),
    h₂.trans_lt (by norm_num),
    (mul_le_of_le_one_right (abs_nonneg _) hs).trans_lt (lt_of_le_of_lt h₃ (by norm_num))⟩

private theorem handleCore_subset_plane_or_holes {z : HandleModel} (hz : z ∈ handleCore)
    (hz₀ : z.2.2 = 0) : z ∈ handleHoles 2 := by
  obtain ⟨⟨p, ⟨t, ht⟩⟩, rfl⟩ := hz
  change (bendTube p.val t).2.2 = 0 at hz₀
  have ht' : t = -1 ∨ t = 1 := by
    by_contra! hh
    exact (tube_height_pos p ⟨lt_of_le_of_ne ht.1 (Ne.symm hh.1),
      lt_of_le_of_ne ht.2 hh.2⟩).ne' hz₀
  have hp := p.property
  change p.val.1^2 + p.val.2^2 = 1 at hp
  rcases ht' with h | h
  · subst t
    left
    change handleRadiusSq 4 (bendTube p.val (-1)) < _
    rw [bendTube_flat_left _ le_rfl]
    change (4 + tubeRadius (-1) * p.val.1 - 4)^2 + (tubeRadius (-1) * p.val.2)^2 < (2:ℝ)^2
    norm_num [tubeRadius]
    nlinarith
  · subst t
    right
    change handleRadiusSq (-4) (bendTube p.val 1) < _
    rw [bendTube_flat_right _ le_rfl]
    change (-(4 + tubeRadius 1 * p.val.1) - -4)^2 + (tubeRadius 1 * p.val.2)^2 < (2:ℝ)^2
    norm_num [tubeRadius]
    nlinarith

private theorem handlePatch_flat_outside_core {z : HandleModel} (hz : z ∈ bendPatch)
    (hz' : z ∉ handleCore) : z.2.2 = 0 := by
  obtain ⟨⟨p, ⟨t, _⟩⟩, rfl⟩ := hz
  have ht : t ∉ Icc (-1 : ℝ) 1 := fun ht => hz' ⟨(p, ⟨t, ht⟩), rfl⟩
  simp only [mem_Icc, not_and_or, not_le] at ht
  change (bendTube p.val t).2.2 = 0
  rcases ht with h | h
  · rw [bendTube_flat_left _ h.le]
  · rw [bendTube_flat_right _ h.le]

private theorem handleHoles_covered {z : HandleModel} (hz : z ∈ handleHoles 2) (hflat : z.2.2 = 0)
    (hz' : z ∉ handleClosedDisks (3/2)) : z ∈ bendPatch := by
  obtain ⟨x,y,w⟩ := z
  change w = 0 at hflat
  subst w
  have hn : ¬ (handleRadiusSq 4 (x,y,0) ≤ (3/2:ℝ)^2 ∨
      handleRadiusSq (-4) (x,y,0) ≤ (3/2:ℝ)^2) := fun h => hz' ⟨rfl,h⟩
  rcases hz with (h | h)
  · exact tubeCollar_recover (Or.inl rfl) (le_of_not_ge fun h => hn (Or.inl h)) (by
      change (x-4)^2+y^2 < (2:ℝ)^2 at h
      linarith)
  · exact tubeCollar_recover (Or.inr rfl) (le_of_not_ge fun h => hn (Or.inr h)) (by
      change (x- -4)^2+y^2 < (2:ℝ)^2 at h
      linarith)


variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanModel 3) M]

private noncomputable def handleCoords (e : OpenPartialHomeomorph M (EuclideanModel 3))
    (J : HandleModel ≃L[ℝ] EuclideanModel 3) : OpenPartialHomeomorph M HandleModel :=
  e.transHomeomorph J.symm.toHomeomorph

private theorem handlePatch_chart (e : OpenPartialHomeomorph M (EuclideanModel 3))
    (J : HandleModel ≃L[ℝ] EuclideanModel 3)
    (L : (EuclideanModel 2 × ℝ) ≃L[ℝ] EuclideanModel 3)
    (hJL : ∀ z, (L.symm (J z)).2 = z.2.2)
    (he : e ∈ IsManifold.maximalAtlas (model 3) ∞ M)
    (hP : bendPatch ⊆ (handleCoords e J).target)
    (p : TubeCircle) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    ∃ c : PlaneSurfaceChart ((handleCoords e J).symm '' bendPatch),
      (handleCoords e J).symm (bendTube p.val t) ∈ c.ambient.source := by
  let c₀ := handleCoords e J
  have h0 : bendTube p.val t ∈ c₀.target :=
    hP ⟨(p, ⟨t, Ioo_subset_Icc_self ht⟩), rfl⟩
  obtain ⟨d, hd, hd₁, hd₂, hdcut⟩ := bendPatch_local_level p ht
  let b := (J.symm.toHomeomorph.transOpenPartialHomeomorph d.symm).transHomeomorph
    J.toHomeomorph
  have hbs : b.source = J.symm ⁻¹' d.target := rfl
  have hbt : b.target = J.symm ⁻¹' d.source := rfl
  have hb₁ : ContDiffOn ℝ ∞ b b.source :=
    J.contDiff.comp_contDiffOn (hd₁.comp J.symm.contDiff.contDiffOn fun _ h => h)
  have hb₂ : ContDiffOn ℝ ∞ b.symm b.target :=
    J.contDiff.comp_contDiffOn (hd₂.comp J.symm.contDiff.contDiffOn fun _ h => h)
  let c := e.trans b
  refine ⟨⟨c, L, smooth_change_of_chart e b he hb₁ hb₂, ?_⟩, ?_⟩
  · intro y hy
    have htgt : y ∈ b.target ∧ b.symm y ∈ e.target := by
      rw [OpenPartialHomeomorph.trans_target] at hy
      exact hy
    let z := d (J.symm y)
    have hz : z ∈ c₀.target := htgt.2
    have hdz : z ∈ d.target := d.map_source htgt.1
    change c₀.symm z ∈ c₀.symm '' bendPatch ↔ _
    have hm : c₀.symm z ∈ c₀.symm '' bendPatch ↔ z ∈ bendPatch := by
      constructor
      · rintro ⟨w, hw, hwz⟩
        exact (c₀.symm.injOn (hP hw) hz hwz) ▸ hw
      · exact fun h => ⟨z, h, rfl⟩
    rw [hm, hdcut z hdz]
    change (d.symm (d (J.symm y))).2.2 = 0 ↔ (L.symm y).2 = 0
    have h := d.left_inv (show J.symm y ∈ d.source from htgt.1)
    rw [h, ← hJL, J.apply_symm_apply]
  · change _ ∈ e.source ∩ e ⁻¹' b.source
    have h0' := c₀.map_target h0
    exact ⟨h0', by
      change J.symm (e (c₀.symm (bendTube p.val t))) ∈ d.target
      change c₀ (c₀.symm (bendTube p.val t)) ∈ d.target
      rwa [c₀.right_inv h0]⟩

private def handleDeleted (c : OpenPartialHomeomorph M HandleModel) : Set M :=
  c.source ∩ c ⁻¹' handleHoles 2

private def handleRetained (R : Set M) (c : OpenPartialHomeomorph M HandleModel) : Set M :=
  R \ handleDeleted c

private noncomputable def handledSurface (R : Set M) (c : OpenPartialHomeomorph M HandleModel) : Set M :=
  handleRetained R c ∪ c.symm '' bendPatch

private theorem handledSurface_charts {g : ℕ} (F : EmbeddedSurface M g)
    (e : OpenPartialHomeomorph M (EuclideanModel 3))
    (J : HandleModel ≃L[ℝ] EuclideanModel 3)
    (L : (EuclideanModel 2 × ℝ) ≃L[ℝ] EuclideanModel 3)
    (hJL : ∀ z, (L.symm (J z)).2 = z.2.2)
    (he : e ∈ IsManifold.maximalAtlas (model 3) ∞ M) :
    let c := handleCoords e J
    let R := range F.embedding
    let A := handledSurface R c
    closedBall (0 : HandleModel) 8 ⊆ c.target →
    (∀ z ∈ c.target, c.symm z ∈ R ↔ z.2.2 = 0) →
    ∀ x : A, ∃ a : PlaneSurfaceChart A, x.val ∈ a.ambient.source := by
  classical
  letI := F.topology
  letI := F.charts
  letI := F.compact
  let c := handleCoords e J
  let R := range F.embedding
  let A := handledSurface R c
  change closedBall (0 : HandleModel) 8 ⊆ c.target →
    (∀ z ∈ c.target, c.symm z ∈ R ↔ z.2.2 = 0) →
    ∀ x : A, ∃ a : PlaneSurfaceChart A, x.val ∈ a.ambient.source
  intro hc hplane x
  have hf := F.smoothEmbedding.isEmbedding
  have hD : IsOpen (handleDeleted c) := c.isOpen_inter_preimage (handleHoles_open 2)
  have hret : IsClosed (handleRetained R c) := ((isCompact_range hf.continuous).diff hD).isClosed
  have hP : bendPatch ⊆ c.target :=
    handlePatch_subset_cube.trans ((ball_subset_closedBall : ball (0 : HandleModel) 8 ⊆ closedBall 0 8).trans hc)
  have hs : handleClosedDisks (3/2) ⊆ c.target :=
    (handleClosedDisks_subset_cube (by norm_num)).trans hc
  let W : Set M := (c.symm '' (handleCore ∪ handleClosedDisks (3/2)))ᶜ
  have hsmall : handleCore ∪ handleClosedDisks (3/2) ⊆ c.target :=
    union_subset (handleCore_subset_patch.trans hP) hs
  have hW : IsOpen W :=
    (((handleCore_compact.union (handleClosedDisks_compact (by norm_num))).image_of_continuousOn
      (c.symm.continuousOn.mono hsmall)).isClosed).isOpen_compl
  have hWA : ∀ y ∈ W, y ∈ A ↔ y ∈ R := by
    intro y hy
    constructor
    · rintro (hr | ⟨z, hz, rfl⟩)
      · exact hr.1
      · exact (hplane z (hP hz)).mpr (handlePatch_flat_outside_core hz
          (fun hz' => hy ⟨z, Or.inl hz', rfl⟩))
    · intro hR
      by_cases h : y ∈ handleDeleted c
      · have ht := c.map_source h.1
        have hcy := c.left_inv h.1
        have hflat : (c y).2.2 = 0 := (hplane _ ht).mp (hcy.symm ▸ hR)
        exact Or.inr ⟨c y, handleHoles_covered h.2 hflat
          (fun hy' => hy ⟨c y, Or.inr hy', hcy⟩), hcy⟩
      · exact Or.inl ⟨hR,h⟩
  by_cases hx : x.val ∈ handleRetained R c
  · have hxW : x.val ∈ W := by
      rintro ⟨z, hz, hz'⟩
      have ht := hsmall hz
      have hzflat : z.2.2 = 0 := (hplane z ht).mp (hz'.symm ▸ hx.1)
      have hzD : z ∈ handleHoles 2 := by
        rcases hz with (hz | ⟨_, hz⟩)
        · exact handleCore_subset_plane_or_holes hz hzflat
        · exact hz.imp (fun h => h.trans_lt (by norm_num)) (fun h => h.trans_lt (by norm_num))
      exact hx.2 ⟨hz' ▸ c.map_target ht, by
        change c x.val ∈ handleHoles 2
        rwa [← hz', c.right_inv ht]⟩
    obtain ⟨a, ha⟩ := originalSurfaceChart F ⟨x.val, hx.1⟩
    exact planeSurfaceChart_congr a hW hWA x ha hxW
  · have hxp : x.val ∈ c.symm '' bendPatch := x.2.resolve_left hx
    obtain ⟨_, ⟨⟨p, ⟨t, ht⟩⟩, rfl⟩, hpx⟩ := hxp
    have ht' : t ∈ Ioo (-2 : ℝ) 2 := by
      have hend : ∀ z ∈ bendPatch, c.symm z = x.val → z.2.2 = 0 →
          z ∉ handleHoles 2 → False := by
        intro z hz hz' hflat hout
        have htgt := hP hz
        apply hx
        rw [← hz']
        exact ⟨(hplane z htgt).mpr hflat,
          fun hy => hout (by
            have hh : c (c.symm z) ∈ handleHoles 2 := hy.2
            rwa [c.right_inv htgt] at hh)⟩
      have hp := p.property
      change p.val.1^2 + p.val.2^2 = 1 at hp
      have hp₁ := tubeCircle_fst_bound p
      have hends : ∀ s ∈ Icc (-2 : ℝ) 2, s = -2 ∨ s = 2 →
          (bendTube p.val s).2.2 = 0 ∧ bendTube p.val s ∉ handleHoles 2 := by
        intro s _ hs
        rcases hs with rfl | rfl
        · rw [bendTube_flat_left _ (by norm_num)]
          refine ⟨rfl, ?_⟩
          rintro (h | h) <;> simp only [handleRadiusSq] at h <;>
            norm_num [tubeRadius] at h <;> nlinarith [hp₁.1, hp₁.2]
        · rw [bendTube_flat_right _ (by norm_num)]
          refine ⟨rfl, ?_⟩
          rintro (h | h) <;> simp only [handleRadiusSq] at h <;>
            norm_num [tubeRadius] at h <;> nlinarith [hp₁.1, hp₁.2]
      have hn : ¬ (t = -2 ∨ t = 2) := by
        intro h
        exact hend _ ⟨(p,⟨t,ht⟩),rfl⟩ hpx (hends t ht h).1 (hends t ht h).2
      push_neg at hn
      exact ⟨lt_of_le_of_ne ht.1 hn.1.symm, lt_of_le_of_ne ht.2 hn.2⟩
    obtain ⟨a, ha⟩ := handlePatch_chart e J L hJL he hP p ht'
    exact planeSurfaceChart_congr (B := A) a hret.isOpen_compl (fun y hy =>
      ⟨fun h => h.resolve_left hy, Or.inr⟩) x (hpx ▸ ha) hx



private noncomputable def handleLinear (L : (EuclideanModel 2 × ℝ) ≃L[ℝ] EuclideanModel 3) :
    HandleModel ≃L[ℝ] EuclideanModel 3 :=
  ((LinearIsometryEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.toContinuousLinearEquiv.trans
    ((ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ × ℝ) (F := EuclideanModel 2)
      (by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin])).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ))).trans L

private theorem handleLinear_height (L : (EuclideanModel 2 × ℝ) ≃L[ℝ] EuclideanModel 3)
    (z : HandleModel) : (L.symm (handleLinear L z)).2 = z.2.2 := by
  change (L.symm (L _)).2 = _
  rw [L.symm_apply_apply]
  rfl

private def flattenHandle (z : HandleModel) : HandleModel := (z.1,z.2.1,0)

private theorem flattenHandle_closedBall {r : ℝ} :
    MapsTo flattenHandle (closedBall (0 : HandleModel) r) (closedBall (0 : HandleModel) r) := by
  intro z hz
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def] at hz ⊢
  change max ‖z.1‖ (max ‖z.2.1‖ ‖(0 : ℝ)‖) ≤ r
  rw [norm_zero]
  exact max_le (le_max_left _ _ |>.trans hz)
    (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans hz))
      ((norm_nonneg z.2.2).trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans hz)))) 

private noncomputable def handleNormalize (y₀ : EuclideanModel 3) (a : ℝ) (ha : a ≠ 0) :
    EuclideanModel 3 ≃ₜ EuclideanModel 3 where
  toFun y := a⁻¹ • (y - y₀)
  invFun y := y₀ + a • y
  left_inv y := by simp [smul_smul, ha]
  right_inv y := by simp [smul_smul, ha]
  continuous_toFun := (continuous_id.sub continuous_const).const_smul a⁻¹
  continuous_invFun := continuous_const.add (continuous_id.const_smul a)

private theorem handleNormalize_smooth (y : EuclideanModel 3) (a : ℝ) (ha : a ≠ 0) :
    ContDiff ℝ ∞ (handleNormalize y a ha) ∧ ContDiff ℝ ∞ (handleNormalize y a ha).symm := by
  constructor
  · change ContDiff ℝ ∞ (fun z : EuclideanModel 3 => a⁻¹ • (z - y))
    exact (contDiff_id.sub contDiff_const).const_smul a⁻¹
  · change ContDiff ℝ ∞ (fun z : EuclideanModel 3 => y + a • z)
    exact contDiff_const.add (contDiff_id.const_smul a)

private theorem handle_heights (L : (EuclideanModel 2 × ℝ) ≃L[ℝ] EuclideanModel 3)
    {y₀ : EuclideanModel 3} (h₀ : (L.symm y₀).2 = 0) (a : ℝ) (z : HandleModel) :
    (L.symm (y₀ + a • handleLinear L z)).2 = a * z.2.2 := by
  rw [map_add, map_smul]
  change (L.symm y₀).2 + a * (L.symm (handleLinear L z)).2 = _
  rw [h₀, handleLinear_height, zero_add]

private theorem handle_affine_projection (L : (EuclideanModel 2 × ℝ) ≃L[ℝ] EuclideanModel 3)
    {y₀ : EuclideanModel 3} (h₀ : (L.symm y₀).2 = 0) (a : ℝ) (z : HandleModel) :
    L ((L.symm (y₀ + a • handleLinear L z)).1, 0) =
      y₀ + a • handleLinear L (flattenHandle z) := by
  apply L.symm.injective
  rw [L.symm_apply_apply]
  apply Prod.ext
  · simp only [map_add, map_smul]
    unfold handleLinear
    simp only [ContinuousLinearEquiv.trans_apply, L.symm_apply_apply]
    rfl
  · change 0 = (L.symm (y₀ + a • handleLinear L (flattenHandle z))).2
    rw [handle_heights L h₀]
    simp [flattenHandle]

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanModel 3) M]

private noncomputable def handleShrunkChart (e : OpenPartialHomeomorph M (EuclideanModel 3))
    (y₀ : EuclideanModel 3) (r a : ℝ) (ha : a ≠ 0) :
    OpenPartialHomeomorph M (EuclideanModel 3) :=
  (e.restr (e.source ∩ e ⁻¹' ball y₀ r)).transHomeomorph (handleNormalize y₀ a ha)

private theorem handleShrunkChart_maximal (e : OpenPartialHomeomorph M (EuclideanModel 3))
    (he : e ∈ IsManifold.maximalAtlas (model 3) ∞ M)
    (y₀ : EuclideanModel 3) (r a : ℝ) (ha : a ≠ 0) :
    handleShrunkChart e y₀ r a ha ∈ IsManifold.maximalAtlas (model 3) ∞ M := by
  have h := restr_mem_maximalAtlas (contDiffGroupoid ∞ (model 3)) he
    (e.isOpen_inter_preimage (isOpen_ball : IsOpen (ball y₀ r)))
  rw [handleShrunkChart, OpenPartialHomeomorph.transHomeomorph_eq_trans]
  obtain ⟨hs, hs'⟩ := handleNormalize_smooth y₀ a ha
  exact smooth_change_of_chart _ _ h hs.contDiffOn hs'.contDiffOn

private theorem handleShrunkChart_source (e : OpenPartialHomeomorph M (EuclideanModel 3))
    (y₀ : EuclideanModel 3) (r a : ℝ) (ha : a ≠ 0) :
    (handleShrunkChart e y₀ r a ha).source = e.source ∩ e ⁻¹' ball y₀ r := by
  change (e.restr (e.source ∩ e ⁻¹' ball y₀ r)).source = _
  rw [OpenPartialHomeomorph.restr_source' _ _ (e.isOpen_inter_preimage isOpen_ball)]
  exact inter_eq_right.mpr inter_subset_left

private theorem handleShrunkCoords_target (e : OpenPartialHomeomorph M (EuclideanModel 3))
    (L : (EuclideanModel 2 × ℝ) ≃L[ℝ] EuclideanModel 3)
    (y₀ : EuclideanModel 3) (r a : ℝ) (ha : a ≠ 0) (z : HandleModel) :
    z ∈ (handleCoords (handleShrunkChart e y₀ r a ha) (handleLinear L)).target ↔
      y₀ + a • handleLinear L z ∈ e.target ∩ ball y₀ r := by
  simp only [handleCoords, handleShrunkChart,
    OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
    ← ContinuousLinearEquiv.toHomeomorph_symm, ContinuousLinearEquiv.symm_symm]
  change (y₀ + a • handleLinear L z) ∈
    (e.restr (e.source ∩ e ⁻¹' ball y₀ r)).target ↔ _
  rw [OpenPartialHomeomorph.restr_target, (e.isOpen_inter_preimage isOpen_ball).interior_eq]
  constructor
  · rintro ⟨h₁, _, h₂⟩
    change e (e.symm (y₀ + a • handleLinear L z)) ∈ ball y₀ r at h₂
    exact ⟨h₁, by simpa only [e.right_inv h₁] using h₂⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁, e.map_target h₁, ?_⟩
    change e (e.symm (y₀ + a • handleLinear L z)) ∈ ball y₀ r
    rwa [e.right_inv h₁]



private theorem preconnected_of_filling {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : IsPreconnected (A ∪ B)) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : IsPreconnected (A ∩ B)) : IsPreconnected A := by
  rw [isPreconnected_closed_iff] at h hAB ⊢
  intro U V hU hV hcover hAU hAV
  by_contra hb
  have step (P Q : Set X) (hP : IsClosed P) (hQ : IsClosed Q)
      (hPQ : A ⊆ P ∪ Q) (hAP : (A ∩ P).Nonempty) (hAQ : (A ∩ Q).Nonempty)
      (hC : ¬ ((A ∩ B) ∩ Q).Nonempty) (hbad : ¬ (A ∩ (P ∩ Q)).Nonempty) : False := by
    obtain ⟨x,hx,hp,hq⟩ := h ((A ∩ P) ∪ B) (A ∩ Q) ((hA.inter hP).union hB) (hA.inter hQ)
      (fun x hx => hx.elim (fun hax => (hPQ hax).elim (fun hp => Or.inl (Or.inl ⟨hax,hp⟩))
        (fun hq => Or.inr ⟨hax,hq⟩)) (fun hx => Or.inl (Or.inr hx)))
      (hAP.mono (fun _ hz => ⟨Or.inl hz.1, Or.inl hz⟩))
      (hAQ.mono (fun _ hz => ⟨Or.inl hz.1, hz⟩))
    rcases hp with (hp | hp)
    · exact hbad ⟨x,hq.1,hp.2,hq.2⟩
    · exact hC ⟨x,⟨hq.1,hp⟩,hq.2⟩
  by_cases hAU' : ((A ∩ B) ∩ U).Nonempty
  · apply step U V hU hV hcover hAU hAV _ hb
    intro hAV'
    obtain ⟨x,hx,hu,hv⟩ := hAB U V hU hV (inter_subset_left.trans hcover) hAU' hAV'
    exact hb ⟨x,hx.1,hu,hv⟩
  · exact step V U hV hU (by simpa [union_comm] using hcover) hAV hAU hAU'
      (by simpa [inter_comm V U] using hb)

private noncomputable def tubeCircleHomeomorph : TubeCircle ≃ₜ Circle where
  toFun := toUnitCircle
  invFun p := ⟨((p : ℂ).re, (p : ℂ).im), by
    have hp : ‖(p : ℂ)‖ = 1 := Circle.norm_coe p
    rw [Complex.norm_def] at hp
    have h := Real.sq_sqrt (Complex.normSq_nonneg (p : ℂ))
    rw [hp, one_pow, Complex.normSq_apply] at h
    change (p : ℂ).re ^ 2 + (p : ℂ).im ^ 2 = 1
    simpa only [pow_two] using h.symm⟩
  left_inv p := by rfl
  right_inv p := by
    apply Subtype.ext
    exact Complex.ext rfl rfl
  continuous_toFun := Continuous.subtype_mk
    (Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((Complex.continuous_re.comp continuous_subtype_val).prodMk
      (Complex.continuous_im.comp continuous_subtype_val)) (fun p => by
        change (p : ℂ).re ^ 2 + (p : ℂ).im ^ 2 = 1
        have hp := Circle.norm_coe p
        rw [Complex.norm_def] at hp
        have h := Real.sq_sqrt (Complex.normSq_nonneg (p : ℂ))
        rw [hp, one_pow, Complex.normSq_apply] at h
        simpa only [pow_two] using h.symm)

private theorem tubeCircle_pathConnected : PathConnectedSpace TubeCircle :=
  tubeCircleHomeomorph.symm.surjective.pathConnectedSpace tubeCircleHomeomorph.symm.continuous

private theorem handlePatch_connected : _root_.IsConnected bendPatch := by
  letI := tubeCircle_pathConnected
  letI : PathConnectedSpace (Icc (-2 : ℝ) 2) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc _ _).isPathConnected
      ⟨0,by norm_num⟩)
  exact isConnected_range bendTube_embedding.continuous

private def handleDisk (k : ℝ) : Set HandleModel := {z | z.2.2 = 0 ∧ handleRadiusSq k z ≤ 4}

private def handleBoundary (k : ℝ) : Set HandleModel := {z | z.2.2 = 0 ∧ handleRadiusSq k z = 4}

private theorem handleDisk_subset_disks {k : ℝ} (hk : k = 4 ∨ k = -4) :
    handleDisk k ⊆ handleClosedDisks 2 := by
  intro z ⟨hz,h⟩
  change z.2.2 = 0 ∧ (handleRadiusSq 4 z ≤ (2:ℝ)^2 ∨ handleRadiusSq (-4) z ≤ (2:ℝ)^2)
  rw [show (2:ℝ)^2=4 by norm_num]
  exact ⟨hz, hk.elim (fun hk => Or.inl (hk ▸ h)) (fun hk => Or.inr (hk ▸ h))⟩

private theorem handleDisk_compact {k : ℝ} (hk : k = 4 ∨ k = -4) : IsCompact (handleDisk k) := by
  apply (handleClosedDisks_compact (a := 2) (by norm_num)).of_isClosed_subset
  · exact (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const).inter
      (isClosed_le (continuous_handleRadiusSq k) continuous_const)
  · exact handleDisk_subset_disks hk

private theorem handleDisk_disjoint : Disjoint (handleDisk 4) (handleDisk (-4)) := by
  rw [disjoint_left]
  rintro ⟨x,y,z⟩ ⟨_,h₁⟩ ⟨_,h₂⟩
  dsimp [handleRadiusSq] at h₁ h₂
  nlinarith [sq_nonneg x, sq_nonneg y]

private theorem handleBoundary_connected (k : ℝ) : _root_.IsConnected (handleBoundary k) := by
  letI := tubeCircle_pathConnected
  let f : TubeCircle → HandleModel := fun p => (k + 2 * p.val.1, 2 * p.val.2, 0)
  have hf : Continuous f :=
    (continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_subtype_val))).prodMk
      ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).prodMk continuous_const)
  convert isConnected_range hf using 1
  ext z
  constructor
  · rcases z with ⟨x,y,w⟩
    rintro ⟨hflat,hr⟩
    change w = 0 at hflat
    subst w
    let p : TubeCircle := ⟨((x-k)/2,y/2), by
      change ((x-k)/2)^2 + (y/2)^2 = 1
      dsimp [handleRadiusSq] at hr
      linear_combination hr / 4⟩
    exact ⟨p, by dsimp [f,p]; congr 1 <;> ring⟩
  · rintro ⟨p,rfl⟩
    refine ⟨rfl, ?_⟩
    have hp := p.property
    change p.val.1^2 + p.val.2^2 = 1 at hp
    change (k + 2 * p.val.1 - k)^2 + (2 * p.val.2)^2 = 4
    linear_combination 4 * hp

private theorem handledSurface_connected (R : Set M) (c : OpenPartialHomeomorph M HandleModel)
    (hR : IsCompact R) (hRc : IsConnected R)
    (hct : closedBall (0 : HandleModel) 8 ⊆ c.target)
    (hplane : ∀ z ∈ c.target, c.symm z ∈ R ↔ z.2.2 = 0) :
    IsConnected (handledSurface R c) := by
  let A := handleRetained R c
  let B (k : ℝ) := c.symm '' handleDisk k
  have hd : ∀ k, k = 4 ∨ k = -4 → handleDisk k ⊆ c.target := fun k hk =>
    (handleDisk_subset_disks hk).trans ((handleClosedDisks_subset_cube (by norm_num)).trans hct)
  have hB (k : ℝ) (hk : k = 4 ∨ k = -4) : IsClosed (B k) :=
    ((handleDisk_compact hk).image_of_continuousOn (c.symm.continuousOn.mono (hd k hk))).isClosed
  have hBd : Disjoint (B 4) (B (-4)) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,hxy⟩ ⟨y,hy,hyy⟩
    have he := c.symm.injOn (hd 4 (Or.inl rfl) hx) (hd (-4) (Or.inr rfl) hy)
      (hxy.trans hyy.symm)
    exact disjoint_left.mp handleDisk_disjoint hx (he.symm ▸ hy)
  have hA : IsClosed A := (hR.diff (c.isOpen_inter_preimage (handleHoles_open 2))).isClosed
  have hcover : (A ∪ B 4) ∪ B (-4) = R := by
    ext x
    constructor
    · rintro ((h | ⟨z,hz,rfl⟩) | ⟨z,hz,rfl⟩)
      · exact h.1
      · exact (hplane _ (hd 4 (Or.inl rfl) hz)).mpr hz.1
      · exact (hplane _ (hd (-4) (Or.inr rfl) hz)).mpr hz.1
    · intro hx
      by_cases h : x ∈ handleDeleted c
      · have ht := c.map_source h.1
        have hv := c.left_inv h.1
        have hz₀ := (hplane _ ht).mp (hv.symm ▸ hx)
        rcases h.2 with (h' | h')
        · exact Or.inl (Or.inr ⟨c x, ⟨hz₀, h'.le.trans (by norm_num)⟩,hv⟩)
        · exact Or.inr ⟨c x, ⟨hz₀, h'.le.trans (by norm_num)⟩,hv⟩
      · exact Or.inl (Or.inl ⟨hx,h⟩)
  have hAB (k : ℝ) (hk : k = 4 ∨ k = -4) :
      A ∩ B k = c.symm '' handleBoundary k := by
    ext x
    constructor
    · rintro ⟨hx, z, hz, rfl⟩
      have hzt := hd k hk hz
      have hge : 4 ≤ handleRadiusSq k z := by
        by_contra! hn
        have hn' := hn.trans_le (show (4:ℝ) ≤ 2^2 by norm_num)
        have hh : z ∈ handleHoles 2 := hk.elim (fun hk => Or.inl (hk ▸ hn'))
          (fun hk => Or.inr (hk ▸ hn'))
        exact hx.2 ⟨c.map_target hzt, by
          change c (c.symm z) ∈ handleHoles 2
          rwa [c.right_inv hzt]⟩
      exact ⟨z, ⟨hz.1,hz.2.antisymm hge⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      have hzk : z ∈ handleDisk k := ⟨hz.1,hz.2.le⟩
      have hzt := hd k hk hzk
      have nh : z ∉ handleHoles 2 := by
        have hs : (2:ℝ)^2 = 4 := by norm_num
        rcases hk with (rfl | rfl)
        · rintro (h | h)
          · exact (ne_of_lt (hs ▸ h)) hz.2
          · exact disjoint_left.mp handleDisk_disjoint hzk ⟨hz.1, (hs ▸ h).le⟩
        · rintro (h | h)
          · exact disjoint_left.mp handleDisk_disjoint ⟨hz.1, (hs ▸ h).le⟩ hzk
          · exact (ne_of_lt (hs ▸ h)) hz.2
      exact ⟨⟨(hplane _ hzt).mpr hz.1, fun h =>
        nh (by
          have hh : c (c.symm z) ∈ handleHoles 2 := h.2
          rwa [c.right_inv hzt] at hh)⟩, z,hzk,rfl⟩
  have hInter (k : ℝ) (hk : k = 4 ∨ k = -4) : _root_.IsConnected (A ∩ B k) := by
    rw [hAB k hk]
    exact (handleBoundary_connected k).image _ (c.symm.continuousOn.mono fun z hz =>
      hd k hk ⟨hz.1,hz.2.le⟩)
  have hh : (A ∪ B 4) ∩ B (-4) = A ∩ B (-4) := by
    rw [union_inter_distrib_right, hBd.inter_eq, union_empty]
  have hAc := preconnected_of_filling
    (preconnected_of_filling (hcover ▸ hRc.isPreconnected) (hA.union (hB _ (Or.inl rfl)))
      (hB _ (Or.inr rfl)) (hh ▸ (hInter _ (Or.inr rfl)).isPreconnected))
    hA (hB _ (Or.inl rfl)) (hInter _ (Or.inl rfl)).isPreconnected
  have hP : bendPatch ⊆ c.target := handlePatch_subset_cube.trans
    ((ball_subset_closedBall : ball (0 : HandleModel) 8 ⊆ closedBall 0 8).trans hct)
  have hpconn := handlePatch_connected.image _ (c.symm.continuousOn.mono hP)
  have hint : (A ∩ (c.symm '' bendPatch)).Nonempty := by
    let z : HandleModel := (6,0,0)
    have h₁ : z ∈ handleBoundary 4 := by norm_num [z,handleBoundary,handleRadiusSq]
    have h₂ : z ∈ bendPatch :=
      tubeCollar_recover (c := 4) (Or.inl rfl) (by norm_num) (by norm_num)
    have hx : c.symm z ∈ A ∩ B 4 := (hAB 4 (Or.inl rfl)).symm ▸ ⟨z,h₁,rfl⟩
    exact ⟨c.symm z,hx.1,⟨z,h₂,rfl⟩⟩
  exact (show _root_.IsConnected A from ⟨hint.mono inter_subset_left,hAc⟩).union hint hpconn

end HandleGeometry

section HandleOutside

variable {M S : Type u} [TopologicalSpace M] [TopologicalSpace S]
variable {f : S → M} {A D P W : Set M}

private theorem replacement_outside_image (hA : A = (range f \ D) ∪ P)
    (p : C(A, S)) (hD : Disjoint D W) (hP : Disjoint P W)
    (hPW : MapsTo (f ∘ p) (Subtype.val ⁻¹' P) Wᶜ)
    (hp : EqOn Subtype.val (f ∘ p) (Subtype.val ⁻¹' (range f \ D))) :
    ∀ z : A, z.val ∈ W ↔ f (p z) ∈ W := by
  intro z
  rcases (hA ▸ z.property : z.val ∈ (range f \ D) ∪ P) with hz | hz
  · rw [hp hz]
    rfl
  · have h₁ := disjoint_left.mp hP hz
    have h₂ := hPW (x := z) hz
    exact ⟨fun h => (h₁ h).elim, fun h => (h₂ h).elim⟩

private noncomputable def replacement_outside_homeomorph (hf : IsEmbedding f)
    (hA : A = (range f \ D) ∪ P)
    (p : C(A, S)) (hD : Disjoint D W) (hP : Disjoint P W)
    (hPW : MapsTo (f ∘ p) (Subtype.val ⁻¹' P) Wᶜ)
    (hp : EqOn Subtype.val (f ∘ p) (Subtype.val ⁻¹' (range f \ D)))
    (U : Set S) (hU : MapsTo f U W) :
    (p ⁻¹' U : Set A) ≃ₜ U := by
  have hold (x : S) (hx : x ∈ U) : f x ∈ range f \ D :=
    ⟨mem_range_self _, fun h => disjoint_left.mp hD h (hU hx)⟩
  have hi (x : U) : f x.val ∈ A := by
    rw [hA]
    exact Or.inl (hold _ x.property)
  let q : U → A := fun x => ⟨f x.val, hi x⟩
  have hq : ∀ x : U, p (q x) = x.val := fun x =>
    hf.injective ((hp (x := q x) (hold _ x.property)).symm)
  have heq (z : (p ⁻¹' U : Set A)) : z.val.val = f (p z.val) := by
    rcases (hA ▸ z.val.property : z.val.val ∈ (range f \ D) ∪ P) with hz | hz
    · exact hp hz
    · exact (hPW (x := z.val) hz (hU z.property)).elim
  refine
    { toFun := fun z => ⟨p z.val, z.property⟩
      invFun := fun x => ⟨q x, show p (q x) ∈ U by rw [hq]; exact x.property⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (heq z).symm)
      right_inv := fun x => Subtype.ext (hq x)
      continuous_toFun := (p.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((hf.continuous.comp continuous_subtype_val).subtype_mk hi).subtype_mk _ }

private theorem coverRestrict_homology_iso_of_homeomorph {X Y : TopCat.{u}}
    (f : X ⟶ Y) {U : Set X} {V : Set Y} (h : MapsTo f U V)
    (e : U ≃ₜ V) (he : ∀ x : U, (e x).val = f x.val) (n : ℕ) :
    IsIso ((integralHomologyFunctor n).map (coverRestrict f h)) := by
  let i : TopCat.of U ≅ TopCat.of V :=
    { hom := TopCat.ofHom ⟨e, e.continuous⟩
      inv := TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
      hom_inv_id := TopCat.ext fun x => e.symm_apply_apply x
      inv_hom_id := TopCat.ext fun x => e.apply_symm_apply x }
  have hfi : coverRestrict f h = i.hom := by
    apply TopCat.ext
    intro x
    exact Subtype.ext (he x).symm
  rw [hfi]
  change IsIso ((integralHomologyFunctor n).mapIso i).hom
  infer_instance

private noncomputable def handlePlane : (ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun z => (z.1, z.2, 0)

private theorem handlePlane_norm (z : ℝ × ℝ) : ‖handlePlane z‖ = ‖z‖ := by
  simp [handlePlane, Prod.norm_def, max_assoc, abs_nonneg]

private noncomputable def handleChartPlaneHomeomorph
    (hf : IsEmbedding f) (c : OpenPartialHomeomorph M (ℝ × ℝ × ℝ))
    (hplane : ∀ z ∈ c.target, c.symm z ∈ range f ↔ z.2.2 = 0)
    (Q : Set (ℝ × ℝ)) (hQ : MapsTo handlePlane Q c.target) :
    (f ⁻¹' (c.symm '' (handlePlane '' Q))) ≃ₜ Q := by
  let E := handlePlane '' Q
  let W := c.symm '' E
  have hE : E ⊆ c.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact hQ hz
  have hW : W ⊆ range f := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact (hplane _ (hQ hz)).mpr rfl
  let i : (f ⁻¹' W) ≃ₜ W := hf.homeomorphOfSubsetRange hW
  let j : W ≃ₜ E := (c.symm.homeomorphOfImageSubsetSource hE rfl).symm
  let k : Q ≃ₜ E :=
    { toFun := fun x => ⟨handlePlane x.val, ⟨x.val,x.property,rfl⟩⟩
      invFun := fun x => ⟨(x.val.1,x.val.2.1), by
        rcases x.property with ⟨q,hq,hx⟩
        rw [← hx]
        exact hq⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext (by
        rcases x.property with ⟨q,hq,hx⟩
        change handlePlane (x.val.1, x.val.2.1) = x.val
        rw [← hx]
        rfl)
      continuous_toFun := (continuous_fst.prodMk
        (continuous_snd.prodMk continuous_const)).comp continuous_subtype_val |>.subtype_mk _
      continuous_invFun := (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd)).comp continuous_subtype_val |>.subtype_mk (fun x => by
          rcases x.property with ⟨q,hq,hx⟩
          change ((x.val).1,(x.val).2.1) ∈ Q
          rw [← hx]
          exact hq) }
  exact i.trans (j.trans k.symm)

private theorem handleChartPlane_preimage
    (c : OpenPartialHomeomorph M (ℝ × ℝ × ℝ))
    (hplane : ∀ z ∈ c.target, c.symm z ∈ range f ↔ z.2.2 = 0)
    (E : Set (ℝ × ℝ × ℝ)) (hE : E ⊆ c.target) :
    f ⁻¹' (c.symm '' E) = f ⁻¹' (c.symm '' (handlePlane '' (handlePlane ⁻¹' E))) := by
  ext x
  constructor
  · rintro ⟨z,hz,hx⟩
    have hzero := (hplane z (hE hz)).mp ⟨x,hx.symm⟩
    have hp : handlePlane (z.1, z.2.1) = z :=
      Prod.ext rfl (Prod.ext rfl hzero.symm)
    exact ⟨z, ⟨(z.1,z.2.1), by change handlePlane (z.1,z.2.1) ∈ E; rwa [hp], hp⟩, hx⟩
  · rintro ⟨z,⟨p,hp,rfl⟩,hx⟩
    exact ⟨handlePlane p,hp,hx⟩

private theorem handleChart_ball_open (c : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)) (r : ℝ)
    (h : ball 0 r ⊆ c.target) :
    IsOpen (c.symm '' ball 0 r) := by
  have heq : c.symm '' ball 0 r = c.source ∩ c ⁻¹' ball 0 r := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨c.map_target (h hz), ?_⟩
      change c (c.symm z) ∈ ball 0 r
      rwa [c.right_inv (h hz)]
    · rintro ⟨hx,hx'⟩
      exact ⟨c x,hx',c.left_inv hx⟩
  rw [heq]
  exact c.isOpen_inter_preimage isOpen_ball

private theorem handleChart_preimage_ball (r : ℝ) :
    handlePlane ⁻¹' (ball (0 : ℝ × ℝ × ℝ) r) = ball (0 : ℝ × ℝ) r := by
  ext z
  simp [mem_preimage, mem_ball, dist_zero_right, handlePlane_norm]

private theorem handleChart_preimage_closedBall (r : ℝ) :
    handlePlane ⁻¹' (closedBall (0 : ℝ × ℝ × ℝ) r) = closedBall (0 : ℝ × ℝ) r := by
  ext z
  simp [mem_preimage, mem_closedBall, dist_zero_right, handlePlane_norm]

private theorem handleChart_ball_annulus
    (c : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)) (r R : ℝ)
    (h : ball 0 R ⊆ c.target) (h' : closedBall 0 r ⊆ c.target) :
    (c.symm '' closedBall 0 r)ᶜ ∩ (c.symm '' ball 0 R) =
      c.symm '' (ball 0 R \ closedBall 0 r) := by
  ext x
  constructor
  · rintro ⟨hx, z,hz,rfl⟩
    exact ⟨z, ⟨hz, fun hbad => hx ⟨z,hbad,rfl⟩⟩, rfl⟩
  · rintro ⟨z, hz,rfl⟩
    refine ⟨?_,⟨z,hz.1,rfl⟩⟩
    rintro ⟨w,hw,he⟩
    exact hz.2 ((c.symm.injOn (h' hw) (h hz.1) he) ▸ hw)

private theorem handlePlane_annulus_pathConnected {r R : ℝ}
    (hr : 0 < r) (h : r < R) :
    IsPathConnected (ball (0 : ℝ × ℝ) R \ closedBall 0 r) := by
  let V := ℝ × ℝ
  have hs : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank]
    simp [V]
  letI : PathConnectedSpace (sphere (0 : V) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hs 0 (by norm_num))
  letI : PathConnectedSpace (Ioo r R) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Ioo r R).isPathConnected (nonempty_Ioo.mpr h))
  let F : sphere (0 : V) 1 × Ioo r R → V := fun p => p.2.val • p.1.val
  have hF : Continuous F :=
    (continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)
  have hFr : range F = ball (0 : V) R \ closedBall 0 r := by
    ext z
    constructor
    · rintro ⟨⟨x,t⟩,rfl⟩
      have hx := mem_sphere_zero_iff_norm.mp x.property
      have ht : 0 < t.val := hr.trans t.property.1
      simp only [F, mem_diff, mem_ball, dist_zero_right, mem_closedBall, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht, hx, mul_one, not_le]
      exact ⟨t.property.2,t.property.1⟩
    · rintro ⟨hz,hz'⟩
      have hn := mem_ball_zero_iff.mp hz
      have hp : r < ‖z‖ := by simpa [mem_closedBall,dist_zero_right] using hz'
      have hnz := (hr.trans hp).ne'
      refine ⟨(⟨‖z‖⁻¹ • z, ?_⟩,⟨‖z‖,hp,hn⟩), ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hr.trans hp)), inv_mul_cancel₀ hnz]
      · simp only [F, smul_smul, mul_inv_cancel₀ hnz, one_smul]
  rw [← hFr]
  exact isPathConnected_range hF

end HandleOutside

section HandleWindow

variable {M S : Type u} [TopologicalSpace M] [T2Space M] [TopologicalSpace S]
variable {f : S → M} {A D P : Set M}

private theorem handleWindowCover (hf : IsEmbedding f)
    (c : OpenPartialHomeomorph M (ℝ × ℝ × ℝ))
    (hplane : ∀ z ∈ c.target, c.symm z ∈ range f ↔ z.2.2 = 0)
    (hc : closedBall (0 : ℝ × ℝ × ℝ) 12 ⊆ c.target)
    (hA : A = (range f \ D) ∪ P) (p : C(A, S))
    (hD : D ⊆ c.symm '' closedBall 0 8) (hP : P ⊆ c.symm '' closedBall 0 8)
    (hpP : MapsTo (f ∘ p) (Subtype.val ⁻¹' P) (c.symm '' closedBall 0 8))
    (hp : EqOn Subtype.val (f ∘ p) (Subtype.val ⁻¹' (range f \ D))) :
    let F : TopCat.of A ⟶ TopCat.of S := TopCat.ofHom p
    let I := c.symm '' closedBall 0 8
    let O := c.symm '' ball 0 10
    let U' := f ⁻¹' Iᶜ
    let V' := f ⁻¹' O
    let U := p ⁻¹' U'
    let V := p ⁻¹' V'
    ∃ (mfU : MapsTo F U U') (mfV : MapsTo F V V'),
      IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      IsOpen U' ∧ IsOpen V' ∧ U' ∪ V' = univ ∧
      PathConnectedSpace (U ∩ V : Set A) ∧ PathConnectedSpace (U' ∩ V' : Set S) ∧
      ContractibleSpace V' ∧
      (∀ n, IsIso ((integralHomologyFunctor n).map
        (coverRestrict F (mfU.inter_inter mfV)))) ∧
      (∀ n, IsIso ((integralHomologyFunctor n).map (coverRestrict F mfU))) := by
  classical
  let F : TopCat.of A ⟶ TopCat.of S := TopCat.ofHom p
  let I := c.symm '' closedBall 0 8
  let O := c.symm '' ball 0 10
  let U' := f ⁻¹' Iᶜ
  let V' := f ⁻¹' O
  let U := p ⁻¹' U'
  let V := p ⁻¹' V'
  have hi : closedBall (0 : ℝ × ℝ × ℝ) 8 ⊆ c.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hc
  have ho : ball (0 : ℝ × ℝ × ℝ) 10 ⊆ c.target :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num)).trans hc)
  have hio : I ⊆ O := image_mono (closedBall_subset_ball (by norm_num))
  have hIc : IsClosed I := ((isCompact_closedBall _ _).image_of_continuousOn
    (c.symm.continuousOn.mono hi)).isClosed
  have hOo : IsOpen O := handleChart_ball_open c 10 ho
  have hU' : IsOpen U' := hIc.isOpen_compl.preimage hf.continuous
  have hV' : IsOpen V' := hOo.preimage hf.continuous
  have hUV' : U' ∪ V' = univ := eq_univ_of_forall fun x =>
    if hx : f x ∈ I then Or.inr (hio hx) else Or.inl hx
  have hUV : U ∪ V = univ := by
    change p ⁻¹' U' ∪ p ⁻¹' V' = univ
    rw [← preimage_union, hUV', preimage_univ]
  have hD' : Disjoint D Iᶜ := disjoint_left.mpr fun _ hd hi' => hi' (hD hd)
  have hP' : Disjoint P Iᶜ := disjoint_left.mpr fun _ hz hi' => hi' (hP hz)
  have hpP' : MapsTo (f ∘ p) (Subtype.val ⁻¹' P) (Iᶜ)ᶜ := by
    rw [compl_compl]
    exact hpP
  let E := ball (0 : ℝ × ℝ × ℝ) 10 \ closedBall 0 8
  have hE : E ⊆ c.target := diff_subset.trans ho
  have hUV'e : U' ∩ V' = f ⁻¹' (c.symm '' E) := by
    change f ⁻¹' Iᶜ ∩ f ⁻¹' O = _
    rw [← preimage_inter, handleChart_ball_annulus c 8 10 ho hi]
  let Q := ball (0 : ℝ × ℝ) 10 \ closedBall 0 8
  have hEQ : handlePlane ⁻¹' E = Q := by
    change handlePlane ⁻¹' (ball (0 : ℝ × ℝ × ℝ) 10 \ closedBall 0 8) = _
    rw [preimage_diff, handleChart_preimage_ball, handleChart_preimage_closedBall]
  have hQ : MapsTo handlePlane Q c.target := fun z hz => hE (show z ∈ handlePlane ⁻¹' E from hEQ.symm ▸ hz)
  have hQe : U' ∩ V' = f ⁻¹' (c.symm '' (handlePlane '' Q)) :=
    hUV'e.trans ((handleChartPlane_preimage c hplane E hE).trans
      (congrArg (fun x => f ⁻¹' (c.symm '' (handlePlane '' x))) hEQ))
  let eQ := (Homeomorph.setCongr hQe).trans (handleChartPlaneHomeomorph hf c hplane Q hQ)
  letI : PathConnectedSpace Q :=
    isPathConnected_iff_pathConnectedSpace.mp (handlePlane_annulus_pathConnected (by norm_num) (by norm_num))
  letI : PathConnectedSpace (U' ∩ V' : Set S) :=
    eQ.symm.surjective.pathConnectedSpace eQ.symm.continuous
  let eU := replacement_outside_homeomorph hf hA p hD' hP' hpP' hp U' (fun _ h => h)
  let eI := replacement_outside_homeomorph hf hA p hD' hP' hpP' hp (U' ∩ V') (fun _ h => h.1)
  letI : PathConnectedSpace (U ∩ V : Set A) :=
    eI.symm.surjective.pathConnectedSpace eI.symm.continuous
  have hBe : V' = f ⁻¹' (c.symm '' (handlePlane '' ball (0 : ℝ × ℝ) 10)) :=
    (handleChartPlane_preimage c hplane _ ho).trans
      (congrArg (fun x => f ⁻¹' (c.symm '' (handlePlane '' x))) (handleChart_preimage_ball 10))
  let eB := (Homeomorph.setCongr hBe).trans
    (handleChartPlaneHomeomorph hf c hplane (ball (0 : ℝ × ℝ) 10)
      (fun z hz => ho (show z ∈ handlePlane ⁻¹' ball 0 10 from
        (handleChart_preimage_ball 10).symm ▸ hz)))
  letI := contractibleSpace_ball (x := (0 : ℝ × ℝ)) (r := 10) (by norm_num)
  have hcont : ContractibleSpace V' := eB.toHomotopyEquiv.contractibleSpace
  let mfU : MapsTo F U U' := fun _ h => h
  let mfV : MapsTo F V V' := fun _ h => h
  refine ⟨mfU, mfV, hU'.preimage p.continuous, hV'.preimage p.continuous, hUV,
    hU', hV', hUV', inferInstance, inferInstance, hcont, ?_, ?_⟩
  · intro n
    exact coverRestrict_homology_iso_of_homeomorph F (mfU.inter_inter mfV) eI (fun _ => rfl) n
  · intro n
    exact coverRestrict_homology_iso_of_homeomorph F mfU eU (fun _ => rfl) n

end HandleWindow

section LocalHandleHomology

section WindowModel

variable {M S : Type u} [TopologicalSpace M] [TopologicalSpace S]

private def handleWindowModel : Set HandleModel :=
  ((ball 0 10 ∩ {z : HandleModel | z.2.2 = 0}) \ handleHoles 2) ∪ bendPatch

private theorem handleWindowModel_image
    (c : OpenPartialHomeomorph M HandleModel) (R : Set M)
    (hflat : ∀ z ∈ c.target, c.symm z ∈ R ↔ z.2.2 = 0)
    (hc : closedBall (0 : HandleModel) 12 ⊆ c.target) :
    handledSurface R c ∩ (c.symm '' ball 0 10) = c.symm '' handleWindowModel := by
  have hball : ball (0 : HandleModel) 10 ⊆ c.target :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num)).trans hc)
  have hPB : bendPatch ⊆ ball (0 : HandleModel) 10 :=
    handlePatch_subset_cube.trans (ball_subset_ball (by norm_num))
  ext z
  constructor
  · rintro ⟨hz,w,hw,rfl⟩
    have hwt := hball hw
    have hws := c.map_target hwt
    change c.symm w ∈ handleRetained R c ∪ c.symm '' bendPatch at hz
    refine ⟨w, ?_, rfl⟩
    rcases hz with hz | ⟨q,hq,he⟩
    · refine Or.inl ⟨⟨hw,(hflat w hwt).mp hz.1⟩, fun hh => hz.2 ⟨hws, ?_⟩⟩
      change c (c.symm w) ∈ handleHoles 2
      rwa [c.right_inv hwt]
    · exact Or.inr ((c.symm.injOn (hball (hPB hq)) hwt he) ▸ hq)
  · rintro ⟨w,hw,rfl⟩
    rcases hw with hw | hw
    · have hwt := hball hw.1.1
      refine ⟨Or.inl ⟨(hflat w hwt).mpr hw.1.2, fun hbad => hw.2 ?_⟩, w,hw.1.1,rfl⟩
      have hbad' : c (c.symm w) ∈ handleHoles 2 := hbad.2
      rwa [c.right_inv hwt] at hbad'
    · exact ⟨Or.inr ⟨w,hw,rfl⟩, w,hPB hw,rfl⟩

private theorem handleWindow_preimage (f : S → M) (c : OpenPartialHomeomorph M HandleModel)
    (A D P : Set M) (hA : A = (range f \ D) ∪ P)
    (p : C(A, S)) (hP : P ⊆ c.symm '' ball 0 10)
    (hpP : MapsTo (f ∘ p) (Subtype.val ⁻¹' P) (c.symm '' ball 0 10))
    (hp : EqOn Subtype.val (f ∘ p) (Subtype.val ⁻¹' (range f \ D))) :
    p ⁻¹' (f ⁻¹' (c.symm '' ball 0 10)) = Subtype.val ⁻¹' (c.symm '' ball 0 10) := by
  ext z
  change f (p z) ∈ c.symm '' ball 0 10 ↔ z.val ∈ c.symm '' ball 0 10
  rcases (hA ▸ z.property : z.val ∈ (range f \ D) ∪ P) with hz | hz
  · rw [hp hz]
    rfl
  · exact iff_of_true (hpP hz) (hP hz)

private noncomputable def handledWindowHomeomorph (f : S → M)
    (c : OpenPartialHomeomorph M HandleModel)
    (hflat : ∀ z ∈ c.target, c.symm z ∈ range f ↔ z.2.2 = 0)
    (hc : closedBall (0 : HandleModel) 12 ⊆ c.target)
    (p : C(handledSurface (range f) c, S))
    (hpP : MapsTo (f ∘ p) (Subtype.val ⁻¹' (c.symm '' bendPatch)) (c.symm '' ball 0 10))
    (hp : EqOn Subtype.val (f ∘ p) (Subtype.val ⁻¹' (handleRetained (range f) c))) :
    (p ⁻¹' (f ⁻¹' (c.symm '' ball 0 10))) ≃ₜ handleWindowModel := by
  let A := handledSurface (range f) c
  let O := c.symm '' ball 0 10
  have hpatch : bendPatch ⊆ ball (0 : HandleModel) 10 :=
    handlePatch_subset_cube.trans (ball_subset_ball (by norm_num))
  have h1 : (p ⁻¹' (f ⁻¹' O)) = Subtype.val ⁻¹' O :=
    handleWindow_preimage f c A (handleDeleted c) (c.symm '' bendPatch) rfl p
      (image_mono hpatch) hpP hp
  have h2 : Subtype.val '' ((Subtype.val : A → M) ⁻¹' O) = A ∩ O := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_comm]
  have h3 := handleWindowModel_image c (range f) hflat hc
  have h4 : handleWindowModel ⊆ c.target := by
    refine (union_subset (sdiff_subset.trans inter_subset_left) hpatch).trans ?_
    exact ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num)).trans hc)
  exact (Homeomorph.setCongr h1).trans ((IsEmbedding.subtypeVal.homeomorphImage _).trans
    ((Homeomorph.setCongr (h2.trans h3)).trans
      (c.symm.homeomorphOfImageSubsetSource h4 rfl).symm))

end WindowModel

section WindowSets

private def windowOld : Set HandleModel :=
  (ball 0 10 ∩ {z : HandleModel | z.2.2 = 0}) \ handleHoles 2

private def windowFlat : Set HandleModel :=
  {z | z ∈ ball 0 10 ∧ z.2.2 = 0 ∧ (3/2 : ℝ)^2 < handleRadiusSq 4 z ∧
    (3/2 : ℝ)^2 < handleRadiusSq (-4) z}

private abbrev TubeDomain := TubeCircle × Icc (-2 : ℝ) 2

private noncomputable def windowTube (q : TubeDomain) : HandleModel := bendTube q.1.val q.2.val

private def windowT : Set TubeDomain := {q | q.2.val ∈ Ioo (-(Real.sqrt 2)) (Real.sqrt 2)}

private theorem windowTube_embedding : IsEmbedding windowTube := bendTube_embedding

private theorem windowOld_iff (z : HandleModel) :
    z ∈ windowOld ↔ z ∈ ball 0 10 ∧ z.2.2 = 0 ∧
      (2 : ℝ)^2 ≤ handleRadiusSq 4 z ∧ (2 : ℝ)^2 ≤ handleRadiusSq (-4) z := by
  simp only [windowOld, mem_diff, mem_inter_iff, mem_setOf_eq, handleHoles, not_or, not_lt]
  tauto

private theorem windowTube_patch (q : TubeDomain) : windowTube q ∈ bendPatch := ⟨q, rfl⟩

private theorem windowTube_bound (q : TubeDomain) : windowTube q ∈ ball (0 : HandleModel) 10 :=
  ball_subset_ball (by norm_num) (handlePatch_subset_cube (windowTube_patch q))

private theorem windowTube_side {q : TubeDomain} (h : q.2.val ≤ -1 ∨ 1 ≤ q.2.val) :
    ((0 : ℝ) < (windowTube q).1 ∧ handleRadiusSq 4 (windowTube q) = tubeRadius q.2.val ^ 2 ∧
      4 ≤ handleRadiusSq (-4) (windowTube q) ∧ q.2.val ≤ -1) ∨
    ((windowTube q).1 < 0 ∧ handleRadiusSq (-4) (windowTube q) = tubeRadius q.2.val ^ 2 ∧
      4 ≤ handleRadiusSq 4 (windowTube q) ∧ 1 ≤ q.2.val) := by
  have hr := tube_radial_pos q.1 q.2.property
  have hp := q.1.property
  change q.1.val.1^2 + q.1.val.2^2 = 1 at hp
  have hs : (tubeRadius q.2.val * q.1.val.1)^2 +
      (tubeRadius q.2.val * q.1.val.2)^2 = tubeRadius q.2.val ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, hp, mul_one]
  rcases h with h | h
  · left
    rw [windowTube, bendTube_flat_left _ h]
    exact ⟨hr, by simpa [handleRadiusSq] using hs,
      by change 4 ≤ (4 + tubeRadius q.2.val * q.1.val.1 - -4)^2 + _
         nlinarith [sq_nonneg (tubeRadius q.2.val * q.1.val.2),
           mul_pos hr (show 0 < 4 + tubeRadius q.2.val * q.1.val.1 + 8 by linarith)], h⟩
  · right
    rw [windowTube, bendTube_flat_right _ h]
    refine ⟨by linarith, ?_, ?_, h⟩
    · simp only [handleRadiusSq]
      calc
        _ = (tubeRadius q.2.val * q.1.val.1)^2 + (tubeRadius q.2.val * q.1.val.2)^2 := by ring
        _ = _ := hs
    · change 4 ≤ (-(4 + tubeRadius q.2.val * q.1.val.1) - 4)^2 + _
      nlinarith [sq_nonneg (tubeRadius q.2.val * q.1.val.2),
        mul_pos hr (show 0 < 4 + tubeRadius q.2.val * q.1.val.1 + 8 by linarith)]

private theorem windowTube_old (q : TubeDomain) :
    windowTube q ∈ windowOld ↔ 2 ≤ tubeRadius q.2.val := by
  have hr := tubeRadius_pos q.2.val
  rw [windowOld_iff]
  by_cases h : q.2.val ≤ -1 ∨ 1 ≤ q.2.val
  · have hzero : (windowTube q).2.2 = 0 := by
      rcases h with h | h
      · rw [windowTube, bendTube_flat_left _ h]
      · rw [windowTube, bendTube_flat_right _ h]
    rcases windowTube_side h with ⟨_,he,hfar,_⟩ | ⟨_,he,hfar,_⟩
    · rw [he]
      exact ⟨fun h => by nlinarith [h.2.2.1], fun h => ⟨windowTube_bound q,hzero,by nlinarith,by norm_num; exact hfar⟩⟩
    · rw [he]
      exact ⟨fun h => by nlinarith [h.2.2.2], fun h => ⟨windowTube_bound q,hzero,(by norm_num; exact hfar),by nlinarith⟩⟩
  · push_neg at h
    have hz := tube_height_pos q.1 ⟨h.1,h.2⟩
    have hm : 0 < (1-q.2.val)*(1+q.2.val) := mul_pos (by linarith) (by linarith)
    have hs : q.2.val ^ 2 < 1 := by nlinarith
    exact iff_of_false (fun hz' => hz.ne' hz'.2.1) (by unfold tubeRadius; linarith)

private theorem windowTube_open_iff (q : TubeDomain) :
    q ∈ windowT ↔ windowTube q ∉ windowOld := by
  rw [windowTube_old]
  change -(Real.sqrt 2) < q.2.val ∧ q.2.val < Real.sqrt 2 ↔ ¬ 2 ≤ 1 + q.2.val ^ 2 / 2
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [not_le]
  constructor
  · rintro ⟨h₁,h₂⟩
    nlinarith [mul_pos (sub_pos.mpr h₂) (by linarith : 0 < Real.sqrt 2 + q.2.val)]
  · intro h
    constructor <;> by_contra! hc
    · nlinarith [mul_nonneg (show 0 ≤ -q.2.val - Real.sqrt 2 by linarith)
        (show 0 ≤ -q.2.val + Real.sqrt 2 by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ q.2.val - Real.sqrt 2 by linarith)
        (show 0 ≤ q.2.val + Real.sqrt 2 by linarith)]

private theorem windowFlat_eq :
    windowFlat = handleWindowModel \ handleCore := by
  ext z
  constructor
  · rintro ⟨hb,hz,hp,hm⟩
    have hn : z ∉ handleCore := by
      rintro ⟨⟨p,t⟩,ht⟩
      have he : bendTube p.val t.val = z := ht
      have hi : t.val = -1 ∨ t.val = 1 := by
        by_contra! h
        have hx := tube_height_pos p ⟨lt_of_le_of_ne t.property.1 h.1.symm,
          lt_of_le_of_ne t.property.2 h.2⟩
        exact hx.ne' (he.symm ▸ hz)
      rcases hi with hi | hi
      · have h := bendTube_flat_left p.val hi.le
        rw [he, hi] at h
        have hp' := p.property
        change p.val.1^2 + p.val.2^2 = 1 at hp'
        rw [h] at hp
        norm_num [handleRadiusSq,tubeRadius] at hp
        nlinarith
      · have h := bendTube_flat_right p.val hi.ge
        rw [he, hi] at h
        have hp' := p.property
        change p.val.1^2 + p.val.2^2 = 1 at hp'
        rw [h] at hm
        norm_num [handleRadiusSq,tubeRadius] at hm
        nlinarith
    refine ⟨?_,hn⟩
    by_cases h : z ∈ windowOld
    · exact Or.inl h
    · right
      have h' : handleRadiusSq 4 z < 4 ∨ handleRadiusSq (-4) z < 4 := by
        by_contra! hh
        exact h ((windowOld_iff z).mpr ⟨hb,hz,by norm_num; exact hh.1,by norm_num; exact hh.2⟩)
      obtain ⟨x,y,w⟩ := z
      change w = 0 at hz
      subst w
      rcases h' with h' | h'
      · exact tubeCollar_recover (Or.inl rfl) hp.le (by change (x-4)^2 + y^2 < _ at h'; linarith)
      · exact tubeCollar_recover (Or.inr rfl) hm.le (by change (x- -4)^2 + y^2 < _ at h'; linarith)
  · rintro ⟨h,hn⟩
    rcases h with h | ⟨q,rfl⟩
    · obtain ⟨hb,hz,hp,hm⟩ := (windowOld_iff z).mp h
      exact ⟨hb,hz,by linarith,by linarith⟩
    · change windowTube q ∈ windowFlat
      have hout : q.2.val < -1 ∨ 1 < q.2.val := by
        by_contra! h
        exact hn ⟨(q.1,⟨q.2.val,h⟩),rfl⟩
      have hr : (3/2 : ℝ) < tubeRadius q.2.val := by
        unfold tubeRadius
        rcases hout with h | h
        · nlinarith [mul_pos (show 0 < -1-q.2.val by linarith) (show 0 < 1-q.2.val by linarith)]
        · nlinarith [mul_pos (show 0 < q.2.val-1 by linarith) (show 0 < q.2.val+1 by linarith)]
      have hz : (windowTube q).2.2 = 0 := by
        rcases hout with h | h
        · rw [windowTube,bendTube_flat_left _ h.le]
        · rw [windowTube,bendTube_flat_right _ h.le]
      rcases windowTube_side (hout.imp le_of_lt le_of_lt) with ⟨_,he,hfar,_⟩ | ⟨_,he,hfar,_⟩
      · exact ⟨windowTube_bound q,hz,by rw [he]; nlinarith,by linarith⟩
      · exact ⟨windowTube_bound q,hz,by linarith,by rw [he]; nlinarith⟩

private theorem windowTube_open_eq :
    windowTube '' windowT = handleWindowModel \ windowOld := by
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨Or.inr (windowTube_patch q),(windowTube_open_iff q).mp hq⟩
  · rintro ⟨h,hn⟩
    rcases h with h | ⟨q,rfl⟩
    · exact (hn h).elim
    · exact ⟨q,(windowTube_open_iff q).mpr hn,rfl⟩

private abbrev Window := ULift.{u} handleWindowModel
private def windowU : Set (Window.{u}) := {z | z.down.val ∈ windowFlat}
private def windowV : Set (Window.{u}) := {z | z.down.val ∈ windowTube '' windowT}

private theorem windowU_open : IsOpen (windowU : Set (Window.{u})) := by
  have h : (windowU : Set (Window.{u})) = (fun z : Window.{u} => z.down.val) ⁻¹' handleCoreᶜ := by
    ext z
    simp only [windowU,mem_setOf_eq,windowFlat_eq,mem_diff,mem_preimage,mem_compl_iff]
    exact and_iff_right z.down.property
  rw [h]
  exact handleCore_compact.isClosed.isOpen_compl.preimage
    (continuous_subtype_val.comp continuous_uliftDown)

private theorem windowOld_relClosed :
    IsClosed ((Subtype.val : handleWindowModel → HandleModel) ⁻¹' windowOld) := by
  have he : (Subtype.val : handleWindowModel → HandleModel) ⁻¹' windowOld =
      {z | z.val.2.2 = 0} ∩ {z | (2 : ℝ)^2 ≤ handleRadiusSq 4 z.val} ∩
        {z | (2 : ℝ)^2 ≤ handleRadiusSq (-4) z.val} := by
    ext z
    have hb : z.val ∈ ball (0 : HandleModel) 10 :=
      z.property.elim (fun h => h.1.1) (fun h => ball_subset_ball (by norm_num) (handlePatch_subset_cube h))
    simp only [mem_preimage,windowOld_iff,mem_inter_iff,mem_setOf_eq,hb,true_and]
    tauto
  rw [he]
  exact ((isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_le continuous_const (by unfold handleRadiusSq; fun_prop))).inter
    (isClosed_le continuous_const (by unfold handleRadiusSq; fun_prop))

private theorem windowV_open : IsOpen (windowV : Set (Window.{u})) := by
  have h : (windowV : Set (Window.{u})) =
      ULift.down ⁻¹' ((Subtype.val : handleWindowModel → HandleModel) ⁻¹' windowOld)ᶜ := by
    ext z
    simp only [windowV,mem_setOf_eq,windowTube_open_eq,mem_diff,mem_preimage,mem_compl_iff]
    exact and_iff_right z.down.property
  rw [h]
  exact windowOld_relClosed.isOpen_compl.preimage continuous_uliftDown

private theorem windowCover : (windowU : Set (Window.{u})) ∪ windowV = univ := by
  apply eq_univ_of_forall
  intro z
  by_cases h : z.down.val ∈ windowOld
  · obtain ⟨hb,hz,hp,hm⟩ := (windowOld_iff _).mp h
    exact Or.inl ⟨hb,hz,by linarith,by linarith⟩
  · right
    change z.down.val ∈ windowTube '' windowT
    rw [windowTube_open_eq]
    exact ⟨z.down.property,h⟩

private noncomputable def windowCoords (S : Set (Window.{u})) :
    S ≃ₜ (fun z : Window.{u} => z.down.val) '' S :=
  ((IsEmbedding.subtypeVal.comp Homeomorph.ulift.isEmbedding).homeomorphImage S)

private theorem windowCoords_image (A : Set HandleModel) (hA : A ⊆ handleWindowModel) :
    (fun z : Window.{u} => z.down.val) '' {z | z.down.val ∈ A} = A := by
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact hq
  · intro h
    exact ⟨⟨⟨z,hA h⟩⟩,h,rfl⟩

private noncomputable def windowCoordsTo (A : Set HandleModel) (hA : A ⊆ handleWindowModel) :
    {z : Window.{u} | z.down.val ∈ A} ≃ₜ A :=
  (windowCoords _).trans (Homeomorph.setCongr (windowCoords_image A hA))

end WindowSets

section

open scoped unitInterval

private noncomputable def planarRadius (k : ℝ) (z : HandleModel) : ℝ :=
  Real.sqrt (handleRadiusSq k z)

private def planarPoint (k : ℝ) (p : TubeCircle) (r : ℝ) : HandleModel :=
  (k + r * p.val.1,r * p.val.2,0)

private theorem planarRadius_sq (k : ℝ) (z : HandleModel) :
    planarRadius k z ^ 2 = handleRadiusSq k z :=
  Real.sq_sqrt (by unfold handleRadiusSq; positivity)

private theorem planarRadius_nonneg (k : ℝ) (z : HandleModel) : 0 ≤ planarRadius k z :=
  Real.sqrt_nonneg _

private theorem planarPoint_radius (k : ℝ) (p : TubeCircle) (r : ℝ) (hr : 0 ≤ r) :
    planarRadius k (planarPoint k p r) = r := by
  have hp := p.property
  change p.val.1 ^ 2 + p.val.2 ^ 2 = 1 at hp
  unfold planarRadius handleRadiusSq planarPoint
  simp only [add_sub_cancel_left, mul_pow, ← mul_add, hp, mul_one]
  exact Real.sqrt_sq hr

private theorem planarPoint_sq (k : ℝ) (p : TubeCircle) (r : ℝ) (hr : 0 ≤ r) :
    handleRadiusSq k (planarPoint k p r) = r ^ 2 :=
  (planarRadius_sq _ _).symm.trans (congrArg (· ^ 2) (planarPoint_radius k p r hr))

private noncomputable def planarAngle {k : ℝ} {z : HandleModel} (h : 0 < planarRadius k z) : TubeCircle :=
  ⟨((z.1-k)/planarRadius k z,z.2.1/planarRadius k z), by
    change ((z.1-k)/planarRadius k z)^2 + (z.2.1/planarRadius k z)^2 = 1
    rw [div_pow,div_pow,← add_div]
    change handleRadiusSq k z / planarRadius k z ^ 2 = 1
    rw [planarRadius_sq, div_self]
    rw [← planarRadius_sq]
    exact pow_ne_zero _ h.ne'⟩

private theorem planarAngle_continuous {S : Set HandleModel} {k : ℝ}
    (h : ∀ z : S, 0 < planarRadius k z.val) :
    Continuous (fun z : S => planarAngle (h z)) := by
  have hr : Continuous (fun z : S => planarRadius k z.val) := by
    unfold planarRadius handleRadiusSq
    fun_prop
  exact (((continuous_fst.comp continuous_subtype_val).sub continuous_const).div hr
    (fun x => (h x).ne') |>.prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).div hr
    (fun x => (h x).ne'))).subtype_mk _

private theorem planarPoint_angle {k : ℝ} {z : HandleModel}
    (h : 0 < planarRadius k z) (hz : z.2.2 = 0) :
    planarPoint k (planarAngle h) (planarRadius k z) = z := by
  change (k + planarRadius k z * ((z.1-k)/planarRadius k z),
    planarRadius k z * (z.2.1/planarRadius k z),0) = z
  rw [mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne', ← hz]
  congr 1
  ring

private theorem planarAngle_point (k : ℝ) (p : TubeCircle) {r : ℝ} (hr : 0 < r)
    (h : 0 < planarRadius k (planarPoint k p r)) : planarAngle h = p := by
  apply Subtype.ext
  change ((k+r*p.val.1-k)/planarRadius k (planarPoint k p r),
    r*p.val.2/planarRadius k (planarPoint k p r)) = _
  rw [planarPoint_radius k p r hr.le, add_sub_cancel_left]
  exact Prod.ext (mul_div_cancel_left₀ _ hr.ne') (mul_div_cancel_left₀ _ hr.ne')

private theorem planarPoint_continuous : Continuous (fun q : ℝ × TubeCircle × ℝ =>
    planarPoint q.1 q.2.1 q.2.2) := by unfold planarPoint; fun_prop

private theorem planarPoint_affine (k : ℝ) (p : TubeCircle) (r R a : ℝ) :
    planarPoint k p ((1-a)*R+a*r) =
      (1-a) • planarPoint k p R + a • planarPoint k p r := by
  apply Prod.ext
  · change _ = (1-a)*(k+R*p.val.1)+a*(k+r*p.val.1)
    simp only [planarPoint]
    ring
  · apply Prod.ext
    · change ((1-a)*R+a*r)*p.val.2 = (1-a)*(R*p.val.2)+a*(r*p.val.2)
      ring
    · change (0 : ℝ) = (1-a)*0+a*0
      simp

private noncomputable def planarRetract (S : Set HandleModel) (k R : ℝ) (hR : 0 < R)
    (hS : ∀ z : S, z.val.2.2 = 0 ∧ 0 < planarRadius k z.val)
    (hC : ∀ p : TubeCircle, planarPoint k p R ∈ S)
    (hseg : ∀ (p : TubeCircle) (r : ℝ), 0 < r → planarPoint k p r ∈ S →
      ∀ a : I, planarPoint k p ((1-a.val)*R+a.val*r) ∈ S) :
    S ≃ₕ TubeCircle := by
  let f : C(S,TubeCircle) := ⟨fun z => planarAngle (hS z).2,
    planarAngle_continuous (fun z => (hS z).2)⟩
  let g : C(TubeCircle,S) := ⟨fun p => ⟨planarPoint k p R,hC p⟩,
    (planarPoint_continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  refine ⟨f,g,?_,?_⟩
  · let H (q : I × S) := planarPoint k (f q.2) ((1-q.1.val)*R+q.1.val*planarRadius k q.2.val)
    have hc : Continuous H := by
      refine planarPoint_continuous.comp (continuous_const.prodMk ((f.continuous.comp continuous_snd).prodMk ?_))
      unfold planarRadius handleRadiusSq
      fun_prop
    have hm (q : I × S) : H q ∈ S := by
      apply hseg (f q.2) (planarRadius k q.2.val) (hS q.2).2
      change planarPoint k (planarAngle (hS q.2).2) _ ∈ S
      rw [planarPoint_angle _ (hS q.2).1]
      exact q.2.property
    refine ⟨⟨⟨fun q => ⟨H q,hm q⟩,hc.subtype_mk _⟩,?_,?_⟩⟩
    · intro q
      apply Subtype.ext
      change planarPoint k (f q) ((1-(0 : I).val)*R+(0 : I).val*planarRadius k q.val) =
        planarPoint k (f q) R
      simp
    · intro q
      apply Subtype.ext
      change planarPoint k (planarAngle (hS q).2)
        ((1-(1 : I).val)*R+(1 : I).val*planarRadius k q.val) = q.val
      simpa using planarPoint_angle (hS q).2 (hS q).1
  · have hh : f.comp g = ContinuousMap.id TubeCircle := by
      ext p : 1
      exact planarAngle_point k p hR (hS (g p)).2
    rw [hh]

private theorem homology_iso_of_equiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : ℕ) :
    IsIso ((integralHomologyFunctor n).map (TopCat.ofHom h.toFun)) := by
  exact (homologyEquiv h n).toModuleIso.isIso_hom

private theorem planarCoords_bounds (z : HandleModel) :
    z ∈ ball 0 10 ↔ |z.1| < 10 ∧ |z.2.1| < 10 ∧ |z.2.2| < 10 := by
  rw [mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
  rfl

private theorem tubeCircle_snd_bound (p : TubeCircle) : -1 ≤ p.val.2 ∧ p.val.2 ≤ 1 := by
  let q : TubeCircle := ⟨(p.val.2,p.val.1), by
    change p.val.2^2 + p.val.1^2 = 1
    rw [add_comm]
    exact p.property⟩
  exact tubeCircle_fst_bound q

private def windowHalf (b : Bool) : Set HandleModel :=
  windowFlat ∩ if b then {z : HandleModel | z.1 < 1} else {z : HandleModel | -1 < z.1}

private def windowCenter (b : Bool) : ℝ := if b then -4 else 4

private theorem windowHalf_far {z : HandleModel} {b : Bool}
    (h : if b then z.1 < 1 else -1 < z.1) :
    4 ≤ handleRadiusSq (-windowCenter b) z := by
  cases b
  · change -1 < z.1 at h
    norm_num [windowCenter, handleRadiusSq]
    nlinarith [mul_pos (show 0 < z.1+1 by linarith) (show 0 < z.1+7 by linarith),
      sq_nonneg z.2.1]
  · change z.1 < 1 at h
    norm_num [windowCenter, handleRadiusSq]
    nlinarith [mul_pos (show 0 < 1-z.1 by linarith) (show 0 < 7-z.1 by linarith),
      sq_nonneg z.2.1]

private theorem windowHalf_iff {z : HandleModel} {b : Bool} :
    z ∈ windowHalf b ↔ z ∈ ball 0 10 ∧ z.2.2 = 0 ∧
      (3/2 : ℝ)^2 < handleRadiusSq (windowCenter b) z ∧
      (if b then z.1 < 1 else -1 < z.1) := by
  cases b
  · change (_ ∧ -1 < z.1) ↔ _
    constructor
    · rintro ⟨⟨hb,hz,h1,h2⟩,hs⟩
      exact ⟨hb,hz,h1,hs⟩
    · rintro ⟨hb,hz,h1,hs⟩
      exact ⟨⟨hb,hz,h1,by have h := windowHalf_far (b := false) hs; norm_num [windowCenter] at h; linarith⟩,hs⟩
  · change (_ ∧ z.1 < 1) ↔ _
    constructor
    · rintro ⟨⟨hb,hz,h1,h2⟩,hs⟩
      exact ⟨hb,hz,h2,hs⟩
    · rintro ⟨hb,hz,h2,hs⟩
      exact ⟨⟨hb,hz,by have h := windowHalf_far (b := true) hs; norm_num [windowCenter] at h; linarith,h2⟩,hs⟩

private theorem windowHalf_point (b : Bool) (p : TubeCircle) {r : ℝ}
    (hr : 3/2 < r) (hr' : r ≤ 2) :
    planarPoint (windowCenter b) p r ∈ windowHalf b := by
  have hr₀ : 0 < r := by linarith
  have hp := tubeCircle_fst_bound p
  have hq := tubeCircle_snd_bound p
  obtain ⟨hx₁,hx₂⟩ := And.intro (mul_le_mul_of_nonneg_left hp.1 hr₀.le) (mul_le_mul_of_nonneg_left hp.2 hr₀.le)
  obtain ⟨hy₁,hy₂⟩ := And.intro (mul_le_mul_of_nonneg_left hq.1 hr₀.le) (mul_le_mul_of_nonneg_left hq.2 hr₀.le)
  apply windowHalf_iff.mpr
  rw [planarPoint_sq _ _ _ hr₀.le]
  refine ⟨(planarCoords_bounds _).mpr ⟨abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩,by
    norm_num [planarPoint]⟩,rfl,by nlinarith,?_⟩
  · cases b <;> change -10 < _ + r*p.val.1 <;> simp only [windowCenter, Bool.false_eq_true,
      ↓reduceIte] <;> linarith [hx₁]
  · cases b <;> change _ + r*p.val.1 < 10 <;> simp only [windowCenter, Bool.false_eq_true,
      ↓reduceIte] <;> linarith [hx₂]
  · change -10 < r*p.val.2
    linarith [hy₁]
  · change r*p.val.2 < 10
    linarith [hy₂]
  · cases b
    · change -1 < 4 + r*p.val.1
      linarith [hx₁]
    · change -4 + r*p.val.1 < 1
      linarith [hx₂]

private def windowCollar (b : Bool) : Set HandleModel :=
  windowHalf b ∩ {z | handleRadiusSq (windowCenter b) z < (2 : ℝ)^2}

private theorem planarRadial_interpolation {r a : ℝ} (hr : 3/2 < r) (ha : a ∈ Icc (0 : ℝ) 1) :
    3/2 < (1-a)*(7/4)+a*r := by
  by_cases h : a = 0
  · norm_num [h]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (show (0:ℝ) ≤ 7/4-3/2 by norm_num),
      mul_pos (lt_of_le_of_ne ha.1 (Ne.symm h)) (sub_pos.mpr hr)]

private theorem windowHalf_segment (b : Bool) (p : TubeCircle) (r : ℝ) (hr : 0 < r)
    (h : planarPoint (windowCenter b) p r ∈ windowHalf b) (a : I) :
    planarPoint (windowCenter b) p ((1-a.val)*(7/4)+a.val*r) ∈ windowHalf b := by
  let k := windowCenter b
  let z := planarPoint k p r
  let w := planarPoint k p (7/4)
  have hw := windowHalf_iff.mp (windowHalf_point b p (r := 7/4) (by norm_num) (by norm_num))
  have hz := windowHalf_iff.mp h
  have hsq := planarPoint_sq k p r hr.le
  have hr' : 3/2 < r := by nlinarith [hz.2.2.1]
  have hrad := planarRadial_interpolation hr' a.property
  have he := planarPoint_affine k p r (7/4) a.val
  apply windowHalf_iff.mpr
  refine ⟨?_,rfl,?_,?_⟩
  · rw [he]
    exact convex_ball (0 : HandleModel) 10 hw.1 hz.1
      (sub_nonneg.mpr (unitInterval.le_one a)) (unitInterval.nonneg a) (by ring)
  · rw [planarPoint_sq _ _ _ (by linarith)]
    nlinarith
  · have ha := unitInterval.nonneg a
    have hb := sub_nonneg.mpr (unitInterval.le_one a)
    have hx := congrArg Prod.fst he
    cases b
    · change -1 < k + ((1-a.val)*(7/4)+a.val*r)*p.val.1
      change k + ((1-a.val)*(7/4)+a.val*r)*p.val.1 = (1-a.val)*w.1+a.val*z.1 at hx
      rw [hx]
      have hw' : -1 < w.1 := hw.2.2.2
      have hz' : -1 < z.1 := hz.2.2.2
      by_cases h : a.val = 0
      · simpa [h] using hw'
      · nlinarith [mul_nonneg hb (show 0 ≤ w.1+1 by linarith),
          mul_pos (lt_of_le_of_ne ha (Ne.symm h)) (show 0 < z.1+1 by linarith)]
    · change k + ((1-a.val)*(7/4)+a.val*r)*p.val.1 < 1
      change k + ((1-a.val)*(7/4)+a.val*r)*p.val.1 = (1-a.val)*w.1+a.val*z.1 at hx
      rw [hx]
      have hw' : w.1 < 1 := hw.2.2.2
      have hz' : z.1 < 1 := hz.2.2.2
      by_cases h : a.val = 0
      · simpa [h] using hw'
      · nlinarith [mul_nonneg hb (show 0 ≤ 1-w.1 by linarith),
          mul_pos (lt_of_le_of_ne ha (Ne.symm h)) (show 0 < 1-z.1 by linarith)]

private theorem windowCollar_point (b : Bool) (p : TubeCircle) : planarPoint (windowCenter b) p (7/4) ∈ windowCollar b := by
  exact ⟨windowHalf_point b p (by norm_num) (by norm_num),by
    change handleRadiusSq _ _ < _
    rw [planarPoint_sq _ _ _ (by norm_num)]
    norm_num⟩

private theorem windowCollar_segment (b : Bool) (p : TubeCircle) (r : ℝ) (hr : 0 < r)
    (h : planarPoint (windowCenter b) p r ∈ windowCollar b) (a : I) :
    planarPoint (windowCenter b) p ((1-a.val)*(7/4)+a.val*r) ∈ windowCollar b := by
  have hw := windowHalf_segment b p r hr h.1 a
  have ha := unitInterval.nonneg a
  have hb := sub_nonneg.mpr (unitInterval.le_one a)
  have hr' : r < 2 := by
    have hh := h.2
    change handleRadiusSq _ _ < _ at hh
    rw [planarPoint_sq _ _ _ hr.le] at hh
    nlinarith
  have hpos : 0 ≤ (1-a.val)*(7/4)+a.val*r := by positivity
  refine ⟨hw,?_⟩
  change handleRadiusSq _ _ < _
  rw [planarPoint_sq _ _ _ hpos]
  have hh : (1-a.val)*(7/4)+a.val*r < 2 := by
    by_cases h : a.val = 0
    · norm_num [h]
    · nlinarith [mul_nonneg hb (show (0:ℝ) ≤ 2-7/4 by norm_num),
        mul_pos (lt_of_le_of_ne ha (Ne.symm h)) (sub_pos.mpr hr')]
  nlinarith

private theorem windowHalf_positive (b : Bool) (z : windowHalf b) :
    z.val.2.2 = 0 ∧ 0 < planarRadius (windowCenter b) z.val := by
  have h := windowHalf_iff.mp z.property
  exact ⟨h.2.1,Real.sqrt_pos.2 (by linarith [h.2.2.1])⟩

private noncomputable def windowHalfRetract (b : Bool) : windowHalf b ≃ₕ TubeCircle :=
  planarRetract _ (windowCenter b) (7/4) (by norm_num) (windowHalf_positive b)
    (fun p => windowHalf_point b p (by norm_num) (by norm_num)) (windowHalf_segment b)

private noncomputable def windowCollarRetract (b : Bool) : windowCollar b ≃ₕ TubeCircle :=
  planarRetract _ (windowCenter b) (7/4) (by norm_num)
    (fun z => windowHalf_positive b ⟨z.val,z.property.1⟩)
    (windowCollar_point b) (windowCollar_segment b)

end

private noncomputable def coverAddition {X : TopCat.{u}} (U V : Set X) (n : ℕ) :
    letI : Module ℤ (IntegralHomology U n × IntegralHomology V n) := Prod.instModule
    (IntegralHomology U n × IntegralHomology V n) →ₗ[ℤ] IntegralHomology X n :=
  ((integralHomologyFunctor n).map (setEmbedding U)).hom.coprod
    ((integralHomologyFunctor n).map (setEmbedding V)).hom

private theorem coverAddition_eq {X : TopCat.{u}} (U V : Set X) (n : ℕ)
    (z : (smallCoverShortComplex U V).X₂.homology n) :
    coverAddition U V n (coverPairEquiv U V n z) =
      (HomologicalComplex.homologyMap (singularChainsMap (smallSet U V).ι) n).hom
        ((HomologicalComplex.homologyMap (smallCoverShortComplex U V).g n).hom z) := by
  let H := singularHomology n
  let S := smallCoverShortComplex U V
  let A := singularChains (singularSet (TopCat.of U))
  let B := singularChains (singularSet (TopCat.of V))
  let k : A ⊞ B ⟶ singularChains (singularSet X) := S.g ≫ singularChainsMap (smallSet U V).ι
  have hl : (biprod.inl : A ⟶ A ⊞ B) ≫ k = singularChainsMap (TopCat.toSSet.map (setEmbedding U)) := by
    change biprod.inl ≫ biprod.desc (singularChainsMap (smallInl U V))
      (singularChainsMap (smallInr U V)) ≫ _ = _
    rw [biprod.inl_desc_assoc, ← Functor.map_comp]
    unfold smallInl
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, subSingularIso_hom_ι]
  have hr : (biprod.inr : B ⟶ A ⊞ B) ≫ k = singularChainsMap (TopCat.toSSet.map (setEmbedding V)) := by
    change biprod.inr ≫ biprod.desc (singularChainsMap (smallInl U V))
      (singularChainsMap (smallInr U V)) ≫ _ = _
    rw [biprod.inr_desc_assoc, ← Functor.map_comp]
    unfold smallInr
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, subSingularIso_hom_ι]
  have ht : (biprod.fst : A ⊞ B ⟶ A) ≫ (biprod.inl : A ⟶ A ⊞ B) +
      (biprod.snd : A ⊞ B ⟶ B) ≫ (biprod.inr : B ⟶ A ⊞ B) = 𝟙 (A ⊞ B) := biprod.total
  have he := congrArg (fun a : A ⊞ B ⟶ A ⊞ B => H.map a ≫ H.map k) ht
  rw [H.map_add, Preadditive.add_comp, H.map_id, Category.id_comp,
    H.map_comp (biprod.fst : A ⊞ B ⟶ A), H.map_comp (biprod.snd : A ⊞ B ⟶ B),
    Category.assoc, Category.assoc, ← H.map_comp biprod.inl k, ← H.map_comp biprod.inr k,
    hl, hr] at he
  have hk : H.map k = H.map S.g ≫ H.map (singularChainsMap (smallSet U V).ι) := H.map_comp _ _
  exact (congrArg (fun f => f.hom z) he).trans (congrArg (fun f => f.hom z) hk)

private theorem coverAddition_bijective {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (h₁ : IsZero (IntegralHomology (U ∩ V : Set X) 1))
    (h₀ : Function.Injective (HomologicalComplex.homologyMap (smallCoverShortComplex U V).f 0).hom) :
    Function.Bijective (coverAddition U V 1) := by
  let S := smallCoverShortComplex U V
  let E := smallCoverShortExact U V
  let G := HomologicalComplex.homologyMap S.g 1
  let F := HomologicalComplex.homologyMap S.f 1
  let D := E.δ 1 0 rfl
  have hF : F = 0 := h₁.eq_of_src _ _
  have hG : Function.Injective G.hom := by
    apply LinearMap.ker_eq_bot.mp
    have hh : LinearMap.range F.hom = LinearMap.ker G.hom :=
      (E.homology_exact₂ 1).moduleCat_range_eq_ker
    rw [← hh, hF]
    exact LinearMap.range_zero
  have hD : D.hom = 0 := by
    apply LinearMap.range_eq_bot.mp
    rw [(E.homology_exact₁ 1 0 rfl).moduleCat_range_eq_ker, LinearMap.ker_eq_bot.mpr h₀]
  have hGs : Function.Surjective G.hom := by
    apply LinearMap.range_eq_top.mp
    rw [(E.homology_exact₃ 1 0 rfl).moduleCat_range_eq_ker, hD, LinearMap.ker_zero]
  haveI := smallSet_homology_iso U V hU hV hUV 0
  let e := (asIso (HomologicalComplex.homologyMap
    (singularChainsMap (smallSet U V).ι) 1)).toLinearEquiv
  let p := coverPairEquiv U V 1
  have he : (coverAddition U V 1 : _ → _) = e ∘ G.hom ∘ p.symm := by
    funext x
    have h := coverAddition_eq U V 1 (p.symm x)
    change coverAddition U V 1 (p (p.symm x)) = e (G.hom (p.symm x)) at h
    rwa [p.apply_symm_apply] at h
  rw [he]
  exact e.bijective.comp ((show Function.Bijective G.hom from ⟨hG,hGs⟩).comp p.symm.bijective)

private theorem coverZeroTwo {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (h₁ : IsZero (IntegralHomology (U ∩ V : Set X) 1))
    (h₂U : IsZero (IntegralHomology U 2)) (h₂V : IsZero (IntegralHomology V 2)) :
    IsZero (IntegralHomology X 2) := by
  let S := smallCoverShortComplex U V
  let E := smallCoverShortExact U V
  let D := E.δ 2 1 rfl
  haveI : Mono D := E.mono_δ 2 1 rfl (chainHomology_biprod_zero 2 h₂U h₂V)
  have hD := (ModuleCat.mono_iff_injective D).mp inferInstance
  letI : Subsingleton (S.X₁.homology 1) := ModuleCat.isZero_iff_subsingleton.mp h₁
  have hz : IsZero (S.X₃.homology 2) := ModuleCat.isZero_iff_subsingleton.mpr hD.subsingleton
  haveI := smallSet_homology_iso U V hU hV hUV 1
  exact IsZero.of_iso hz
    (asIso (HomologicalComplex.homologyMap (singularChainsMap (smallSet U V).ι) 2)).symm

private theorem cover_left_factors_homology {X : TopCat.{u}} (U V : Set X)
    (hleft : IsIso ((integralHomologyFunctor 1).map
      (setInclusion (X := X) (inter_subset_left : U ∩ V ⊆ U)))) :
    ∀ x : IntegralHomology U 1, ∃ y : IntegralHomology V 1,
      ((integralHomologyFunctor 1).map (setEmbedding U)).hom x =
        ((integralHomologyFunctor 1).map (setEmbedding V)).hom y := by
  let H := integralHomologyFunctor 1
  let a := H.map (setInclusion (X := X) (inter_subset_left : U ∩ V ⊆ U))
  let b := H.map (setInclusion (X := X) (inter_subset_right : U ∩ V ⊆ V))
  intro x
  obtain ⟨z,hz⟩ := (ConcreteCategory.bijective_of_isIso a).2 x
  refine ⟨b.hom z, ?_⟩
  have h : a ≫ H.map (setEmbedding U) = b ≫ H.map (setEmbedding V) := by
    rw [← H.map_comp, ← H.map_comp]
    rfl
  rw [← hz]
  exact congrArg (fun k => k.hom z) h

private theorem coverAddition_naturality {X Y : TopCat.{u}} (f : X ⟶ Y)
    {U V : Set X} {U' V' : Set Y} (hU : MapsTo f U U') (hV : MapsTo f V V')
    (x : IntegralHomology U 1 × IntegralHomology V 1) :
    ((integralHomologyFunctor 1).map f).hom (coverAddition U V 1 x) =
      coverAddition U' V' 1
        (((integralHomologyFunctor 1).map (coverRestrict f hU)).hom x.1,
          ((integralHomologyFunctor 1).map (coverRestrict f hV)).hom x.2) := by
  let H := integralHomologyFunctor 1
  have a : H.map (setEmbedding U) ≫ H.map f =
      H.map (coverRestrict f hU) ≫ H.map (setEmbedding U') := by
    rw [← H.map_comp, ← H.map_comp]
    rfl
  have b : H.map (setEmbedding V) ≫ H.map f =
      H.map (coverRestrict f hV) ≫ H.map (setEmbedding V') := by
    rw [← H.map_comp, ← H.map_comp]
    rfl
  change (H.map f).hom ((H.map (setEmbedding U)).hom x.1 + (H.map (setEmbedding V)).hom x.2) = _
  rw [map_add]
  exact congrArg₂ (· + ·) (congrArg (fun k => k.hom x.1) a) (congrArg (fun k => k.hom x.2) b)

private theorem homology_empty (X : Type u) [TopologicalSpace X] [IsEmpty X] (n : ℕ) :
    IsZero (IntegralHomology X n) := by
  cases n with
  | zero =>
    let e := (TopCat.of X).singularHomology₀Iso intCoefficient.{u}
    letI : IsEmpty (ZerothHomotopy X) := ⟨fun x => ZerothHomotopy.rec isEmptyElim x⟩
    apply IsZero.of_iso _ e
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Sigma.hom_ext
    exact fun j => isEmptyElim j
  | succ n =>
    exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} ℤ)
      (n+1) intCoefficient (TopCat.of X) (Nat.succ_ne_zero _)

section

open scoped unitInterval

private theorem windowU_eq (z : Window.{u}) : z ∈ windowU ↔ z.down.val ∈ windowFlat := Iff.rfl

private abbrev WindowFlat := (windowU : Set (Window.{u}))
private abbrev WindowBent := (windowV : Set (Window.{u}))
private abbrev WindowOverlap := (windowU ∩ windowV : Set (Window.{u}))

private def windowSide {X : Type u} (q : X → HandleModel) (b : Bool) : Set X :=
  if b then {z | (q z).1 < 1} else {z | -1 < (q z).1}

private theorem windowSide_open {X : Type u} [TopologicalSpace X] {q : X → HandleModel}
    (h : Continuous q) (b : Bool) : IsOpen (windowSide q b) := by
  cases b
  · exact isOpen_lt continuous_const (continuous_fst.comp h)
  · exact isOpen_lt (continuous_fst.comp h) continuous_const

private theorem windowSide_cover {X : Type u} (q : X → HandleModel) :
    windowSide q false ∪ windowSide q true = univ := by
  apply eq_univ_of_forall
  intro z
  by_cases h : -1 < (q z).1
  · exact Or.inl h
  · exact Or.inr (show (q z).1 < 1 by linarith)

private abbrev windowVal (z : Window.{u}) : HandleModel := z.down.val
private abbrev flatVal (z : WindowFlat.{u}) : HandleModel := windowVal z.val
private abbrev overlapVal (z : WindowOverlap.{u}) : HandleModel := windowVal z.val
private abbrev flatSide (b : Bool) := windowSide (flatVal : WindowFlat.{u} → HandleModel) b
private abbrev overlapSide (b : Bool) := windowSide (overlapVal : WindowOverlap.{u} → HandleModel) b

private theorem windowVal_embedding : IsEmbedding (windowVal : Window.{u} → HandleModel) :=
  IsEmbedding.subtypeVal.comp Homeomorph.ulift.isEmbedding

private theorem windowNested_image (S : Set (Window.{u})) (T : Set S)
    (R : Set HandleModel) (h : ∀ z : Window.{u},
      (∃ hz : z ∈ S, (⟨z,hz⟩ : S) ∈ T) ↔ windowVal z ∈ R)
    (hR : R ⊆ handleWindowModel) :
    (fun z : S => windowVal z.val) '' T = R := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (h w.val).mp ⟨w.property,hw⟩
  · intro hz
    let w : Window.{u} := ⟨⟨z,hR hz⟩⟩
    obtain ⟨hw,hwt⟩ := (h w).mpr hz
    exact ⟨⟨w,hw⟩,hwt,rfl⟩

private noncomputable def windowNestedCoords (S : Set (Window.{u})) (T : Set S)
    (R : Set HandleModel) (h : ∀ z : Window.{u},
      (∃ hz : z ∈ S, (⟨z,hz⟩ : S) ∈ T) ↔ windowVal z ∈ R)
    (hR : R ⊆ handleWindowModel) :
    T ≃ₜ R :=
  ((windowVal_embedding.comp IsEmbedding.subtypeVal).homeomorphImage T).trans
    (Homeomorph.setCongr (windowNested_image S T R h hR))

private theorem windowFlat_subset : windowFlat ⊆ handleWindowModel := by
  rw [windowFlat_eq]
  exact sdiff_subset

private noncomputable def flatSideCoords (b : Bool) : flatSide.{u} b ≃ₜ windowHalf b :=
  windowNestedCoords windowU _ _ (fun z => by
    constructor
    · rintro ⟨hz,hw⟩
      cases b <;> exact ⟨hz,hw⟩
    · intro h
      cases b <;> exact ⟨h.1,h.2⟩) 
    (inter_subset_left.trans windowFlat_subset)

private theorem overlapSide_iff (z : Window.{u}) (b : Bool) :
    (∃ hz : z ∈ windowU ∩ windowV, (⟨z,hz⟩ : WindowOverlap.{u}) ∈ overlapSide b) ↔
      windowVal z ∈ windowCollar b := by
  have hside : ∀ hz : z ∈ windowU ∩ windowV,
      (⟨z,hz⟩ : WindowOverlap.{u}) ∈ overlapSide b ↔
        (if b then (windowVal z).1 < 1 else -1 < (windowVal z).1) := by
    intro hz
    cases b <;> rfl
  have hhalf : windowVal z ∈ windowHalf b ↔ z ∈ windowU ∧
      (if b then (windowVal z).1 < 1 else -1 < (windowVal z).1) := by
    cases b <;> rfl
  have hV : z ∈ windowV ↔ windowVal z ∉ windowOld := by
    change windowVal z ∈ windowTube '' windowT ↔ _
    rw [windowTube_open_eq]
    exact and_iff_right z.down.property
  constructor
  · rintro ⟨hz,hs⟩
    have h₁ := (hside hz).mp hs
    have hh := hhalf.mpr ⟨hz.1,h₁⟩
    refine ⟨hh,?_⟩
    by_contra! h
    have hfar := windowHalf_far h₁
    apply hV.mp hz.2
    apply (windowOld_iff _).mpr
    refine ⟨hh.1.1,hh.1.2.1,?_⟩
    cases b
    · exact ⟨le_of_not_gt h,by norm_num [windowCenter] at hfar ⊢; exact hfar⟩
    · exact ⟨by norm_num [windowCenter] at hfar ⊢; exact hfar,le_of_not_gt h⟩
  · rintro ⟨hh,hr⟩
    obtain ⟨hu,hs⟩ := hhalf.mp hh
    have hv : z ∈ windowV := hV.mpr fun h => by
      have he := (windowOld_iff _).mp h
      cases b
      · exact (not_le_of_gt hr) he.2.2.1
      · exact (not_le_of_gt hr) he.2.2.2
    exact ⟨⟨hu,hv⟩,(hside ⟨hu,hv⟩).mpr hs⟩

private noncomputable def overlapSideCoords (b : Bool) : overlapSide.{u} b ≃ₜ windowCollar b :=
  windowNestedCoords (windowU ∩ windowV) _ _ (fun z => overlapSide_iff z b)
    (inter_subset_left.trans (inter_subset_left.trans windowFlat_subset))

private def windowSlab : Set HandleModel :=
  {z | z ∈ ball 0 10 ∧ z.2.2 = 0 ∧ -1 < z.1 ∧ z.1 < 1}

private theorem windowSlab_half {z : HandleModel} (h : z ∈ windowSlab) (b : Bool) :
    z ∈ windowHalf b := by
  have hh := windowHalf_far (b := true) h.2.2.2
  have hl := windowHalf_far (b := false) h.2.2.1
  norm_num [windowCenter] at hh hl
  cases b
  · exact ⟨⟨h.1,h.2.1,by linarith,by linarith⟩,h.2.2.1⟩
  · exact ⟨⟨h.1,h.2.1,by linarith,by linarith⟩,h.2.2.2⟩

private noncomputable def windowSlabCoords :
    (flatSide.{u} false ∩ flatSide true : Set WindowFlat.{u}) ≃ₜ windowSlab :=
  windowNestedCoords windowU _ _ (fun z => by
    constructor
    · rintro ⟨hz,h₁,h₂⟩
      exact ⟨hz.1,hz.2.1,h₁,h₂⟩
    · intro hz
      exact ⟨(windowSlab_half hz false).1,hz.2.2⟩)
    (fun z hz => windowFlat_subset (windowSlab_half hz false).1)

private theorem windowSlab_convex : Convex ℝ windowSlab := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_ball _ _ hx.1 hy.1 ha hb hab,?_,?_,?_⟩
  · change a*x.2.2+b*y.2.2 = 0
    rw [hx.2.1,hy.2.1]
    ring
  · change -1 < a*x.1+b*y.1
    by_cases h : a = 0
    · have h' : b = 1 := by linarith
      simpa [h,h'] using hy.2.2.1
    · nlinarith [mul_pos (lt_of_le_of_ne ha (Ne.symm h)) (show 0 < x.1+1 by linarith [hx.2.2.1]),
        mul_nonneg hb (show 0 ≤ y.1+1 by linarith [hy.2.2.1])]
  · change a*x.1+b*y.1 < 1
    by_cases h : a = 0
    · have h' : b = 1 := by linarith
      simpa [h,h'] using hy.2.2.2
    · nlinarith [mul_pos (lt_of_le_of_ne ha (Ne.symm h)) (show 0 < 1-x.1 by linarith [hx.2.2.2]),
        mul_nonneg hb (show 0 ≤ 1-y.1 by linarith [hy.2.2.2])]

private theorem flatSide_inter_contractible :
    ContractibleSpace (flatSide.{u} false ∩ flatSide true : Set WindowFlat.{u}) := by
  letI : ContractibleSpace windowSlab := windowSlab_convex.contractibleSpace ⟨0, by
    exact ⟨mem_ball_self (by norm_num),rfl,by norm_num,by norm_num⟩⟩
  exact windowSlabCoords.contractibleSpace

private theorem overlapSide_disjoint : Disjoint (overlapSide.{u} false) (overlapSide true) := by
  apply disjoint_left.mpr
  intro z hz₁ hz₂
  have hs : overlapVal z ∈ windowSlab := ⟨z.property.1.1,z.property.1.2.1,hz₁,hz₂⟩
  have h1 := windowHalf_far (b := false) hs.2.2.1
  have h2 := windowHalf_far (b := true) hs.2.2.2
  have ho : overlapVal z ∈ windowOld := (windowOld_iff _).mpr
    ⟨hs.1,hs.2.1,by norm_num [windowCenter] at h2 ⊢; exact h2,by norm_num [windowCenter] at h1 ⊢; exact h1⟩
  have hv := z.property.2
  change overlapVal z ∈ windowTube '' windowT at hv
  rw [windowTube_open_eq] at hv
  exact hv.2 ho

private noncomputable def windowVCoords : WindowBent.{u} ≃ₜ TubeCircle × Ioo (-(Real.sqrt 2)) (Real.sqrt 2) := by
  let e := windowCoordsTo (windowTube '' windowT) (by rw [windowTube_open_eq]; exact sdiff_subset)
  let e' := (windowTube_embedding.homeomorphImage windowT).symm
  have hs : Real.sqrt 2 ≤ (2 : ℝ) := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  refine e.trans (e'.trans ?_)
  exact
    { toFun := fun z => (z.val.1,⟨z.val.2.val,z.property⟩)
      invFun := fun z => ⟨(z.1,⟨z.2.val,⟨by linarith [z.2.property.1],by linarith [z.2.property.2]⟩⟩),z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      continuous_invFun := ((continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _) }

private noncomputable def projIntervalEquiv (X : Type*) [TopologicalSpace X] (J : Set ℝ)
    (h : Convex ℝ J) (j : J) : (X × J) ≃ₕ X := by
  let f : C(X × J,X) := ⟨Prod.fst,continuous_fst⟩
  let g : C(X,X × J) := ⟨fun x => (x,j),continuous_id.prodMk continuous_const⟩
  refine ⟨f,g,?_,ContinuousMap.Homotopic.refl _⟩
  let H (q : I × (X × J)) := (1-q.1.val)*j.val+q.1.val*q.2.2.val
  have hH : ∀ q, H q ∈ J := fun q => h j.property q.2.2.property
    (sub_nonneg.mpr (unitInterval.le_one q.1)) (unitInterval.nonneg q.1) (by ring)
  exact ⟨⟨⟨fun q => (q.2.1,⟨H q,hH q⟩),
    (continuous_fst.comp continuous_snd).prodMk ((show Continuous H by unfold H; fun_prop).subtype_mk _)⟩,
    fun _ => Prod.ext rfl (Subtype.ext (by simp [H,f,g])),
    fun _ => Prod.ext rfl (Subtype.ext (by simp [H]))⟩⟩

private noncomputable def windowVRetract : WindowBent.{u} ≃ₕ ULift.{u} TubeCircle :=
  windowVCoords.toHomotopyEquiv.trans ((projIntervalEquiv _ _ (convex_Ioo _ _)
    ⟨0,by have h := Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num); exact ⟨by linarith,h⟩⟩).trans
    Homeomorph.ulift.symm.toHomotopyEquiv)

end

private theorem homotopyPathConnected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] (e : X ≃ₕ Y) : PathConnectedSpace X := by
  let q := zerothHomotopyEquiv e
  exact pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨Nonempty.map q.symm inferInstance, ⟨fun a b => q.injective (Subsingleton.elim _ _)⟩⟩

private theorem positiveHomology_of_homotopy {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) {n : ℕ} (h : IsZero (IntegralHomology Y n)) :
    IsZero (IntegralHomology X n) :=
  IsZero.of_iso h (homologyEquiv e n).toModuleIso

private noncomputable def disjointOpenComponents {X : Type u} [TopologicalSpace X] (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hC : A ∪ B = univ) (hD : Disjoint A B)
    [PathConnectedSpace A] [PathConnectedSpace B] : ZerothHomotopy X ≃ Bool := by
  classical
  let f (x : X) := if x ∈ A then false else true
  have hB' (x : X) : x ∉ A ↔ x ∈ B := by
    constructor
    · intro h
      exact (show x ∈ A ∪ B by rw [hC]; exact mem_univ _).resolve_left h
    · intro h h'
      exact disjoint_left.mp hD h' h
  have hf : Continuous f := continuous_discrete_rng.mpr fun j => by
    cases j
    · have he : f ⁻¹' {false} = A := by
        ext x
        change (if x ∈ A then false else true) = false ↔ x ∈ A
        by_cases h : x ∈ A <;> simp [h]
      rw [he]
      exact hA
    · have he : f ⁻¹' {true} = B := by
        ext x
        change (if x ∈ A then false else true) = true ↔ x ∈ B
        rw [← hB' x]
        by_cases h : x ∈ A <;> simp [h]
      rw [he]
      exact hB
  let F := ZerothHomotopy.lift f fun {_ _} h => by
    let p := h.map hf
    exact (isPreconnected_range p.continuous).subsingleton ⟨0,p.source⟩ ⟨1,p.target⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro a b
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective b
    change f x = f y → _
    intro h
    apply ZerothHomotopy.sound
    by_cases hx : x ∈ A
    · have hy : y ∈ A := by simpa [f,hx] using h.symm
      exact (PathConnectedSpace.somePath (⟨x,hx⟩ : A) ⟨y,hy⟩).map continuous_subtype_val
    · have hy : y ∉ A := by simpa [f,hx] using h.symm
      exact (PathConnectedSpace.somePath (⟨x,(hB' x).mp hx⟩ : B) ⟨y,(hB' y).mp hy⟩).map continuous_subtype_val
  · rintro (_|_)
    · obtain ⟨x⟩ : Nonempty A := inferInstance
      exact ⟨ZerothHomotopy.mk x.val, by change f x.val = false; simp [f,x.property]⟩
    · obtain ⟨x⟩ : Nonempty B := inferInstance
      exact ⟨ZerothHomotopy.mk x.val, by change f x.val = true; simp [f,(hB' _).mpr x.property]⟩

private theorem coverAddition_surjective_zero {X : TopCat.{u}} (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hC : U ∪ V = univ) :
    Function.Surjective (coverAddition U V 0) := by
  let S := smallCoverShortComplex U V
  let q := singularChainsMap (smallSet U V).ι
  have hq : Function.Surjective (q.f 0) := by
    intro x
    apply (smallSet_chain_range U V 0 x).mpr
    intro s hs
    let σ := singEquiv X 0 s
    let v : Delta 0 := stdSimplex.vertex 0
    have hv : σ v ∈ U ∪ V := by rw [hC]; exact mem_univ _
    have hall (w : Delta 0) : w = v := by
      apply Subtype.ext
      funext i
      have h := w.property.2
      fin_cases i
      exact (by simpa [v] using h)
    rcases hv with h | h
    · exact Or.inl (by rintro _ ⟨w,rfl⟩; rwa [hall w])
    · exact Or.inr (by rintro _ ⟨w,rfl⟩; rwa [hall w])
  haveI : Epi (q.f 0) := (ModuleCat.epi_iff_surjective _).mpr hq
  haveI : Epi (HomologicalComplex.homologyMap q 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel q 0 (by intro j; exact Nat.noConfusion)
  haveI : Epi S.g := (smallCoverShortExact U V).epi_g
  haveI : Epi (S.g.f 0) := inferInstance
  haveI : Epi (HomologicalComplex.homologyMap S.g 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 (by intro j; exact Nat.noConfusion)
  intro x
  obtain ⟨y,hy⟩ := (ModuleCat.epi_iff_surjective
    (HomologicalComplex.homologyMap q 0)).mp inferInstance x
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective
    (HomologicalComplex.homologyMap S.g 0)).mp inferInstance y
  refine ⟨coverPairEquiv U V 0 z, (coverAddition_eq U V 0 z).trans ?_⟩
  exact (congrArg (HomologicalComplex.homologyMap q 0).hom hz).trans hy

private abbrev LiftTubeCircle := ULift.{u} TubeCircle

private def circlePole (b : Bool) : LiftTubeCircle.{u} :=
  ⟨⟨(0,if b then -1 else 1),by cases b <;> norm_num⟩⟩

private def circleOpen (b : Bool) : Set (LiftTubeCircle.{u}) := {circlePole b}ᶜ

private theorem circleOpen_open (b : Bool) : IsOpen (circleOpen.{u} b) :=
  isOpen_compl_singleton

private theorem circleOpen_cover : circleOpen.{u} false ∪ circleOpen true = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : x = circlePole false
  · right
    change x ≠ circlePole true
    rw [h]
    intro h'
    have hh := congrArg (fun x : LiftTubeCircle.{u} => x.down.val.2) h'
    norm_num [circlePole] at hh
  · exact Or.inl h

private noncomputable def tubeCircleSphere : TubeCircle ≃ₜ sphere (0 : EuclideanModel 2) 1 := by
  let e := (stdOrthonormalBasis ℝ ℂ).repr
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanModel 2 :=
    Eq.mp (congrArg (fun n => ℂ ≃ₗᵢ[ℝ] EuclideanModel n) Complex.finrank_real_complex) e
  exact tubeCircleHomeomorph.trans
    (L.toHomeomorph.subtype fun z => by
      change z ∈ sphere (0 : ℂ) 1 ↔ L z ∈ sphere 0 1
      rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,L.norm_map])

private theorem circleOpen_contractible (b : Bool) : ContractibleSpace (circleOpen.{u} b) := by
  let e : LiftTubeCircle.{u} ≃ₜ sphere (0 : EuclideanModel 2) 1 :=
    Homeomorph.ulift.trans tubeCircleSphere
  let d : circleOpen.{u} b ≃ₜ ({e (circlePole b)}ᶜ : Set (sphere (0 : EuclideanModel 2) 1)) :=
    e.subtype fun x => by
      change x ≠ circlePole b ↔ e x ≠ e (circlePole b)
      rw [e.injective.ne_iff]
  exact (d.trans (sphereChartHomeo (n := 1) _)).contractibleSpace

private abbrev CircleOverlap := (circleOpen.{u} false ∩ circleOpen true : Set (LiftTubeCircle.{u}))

private theorem circlePole_of_x_zero (p : LiftTubeCircle.{u}) (h : p.down.val.1 = 0) :
    p = circlePole false ∨ p = circlePole true := by
  have hp := p.down.property
  change p.down.val.1^2 + p.down.val.2^2 = 1 at hp
  rw [h,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hp
  have hf : (p.down.val.2 - 1)*(p.down.val.2 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with hf | hf
  · exact Or.inl (ULift.ext _ _ (Subtype.ext (Prod.ext h (by change p.down.val.2 = 1; linarith))))
  · exact Or.inr (ULift.ext _ _ (Subtype.ext (Prod.ext h (by change p.down.val.2 = -1; linarith))))

private def circleArc (b : Bool) : Set (CircleOverlap.{u}) :=
  if b then {p | p.val.down.val.1 < 0} else {p | 0 < p.val.down.val.1}

private theorem circleArc_open (b : Bool) : IsOpen (circleArc.{u} b) := by
  have h : Continuous (fun p : CircleOverlap.{u} => p.val.down.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp
      (Homeomorph.ulift.continuous.comp continuous_subtype_val))
  cases b
  · exact isOpen_lt continuous_const h
  · exact isOpen_lt h continuous_const

private theorem circleArc_cover : circleArc.{u} false ∪ circleArc true = univ := by
  apply eq_univ_of_forall
  intro x
  rcases lt_trichotomy x.val.down.val.1 0 with h | h | h
  · exact Or.inr h
  · rcases circlePole_of_x_zero x.val h with h | h
    · exact False.elim (x.property.1 h)
    · exact False.elim (x.property.2 h)
  · exact Or.inl h

private theorem circleArc_disjoint : Disjoint (circleArc.{u} false) (circleArc true) :=
  disjoint_left.mpr fun x hp hn =>
    lt_asymm (show 0 < x.val.down.val.1 from hp) (show x.val.down.val.1 < 0 from hn)

private noncomputable def circleArcCoords (b : Bool) : circleArc.{u} b ≃ₜ Ioo (-1 : ℝ) 1 := by
  let s : ℝ := if b then -1 else 1
  have hs : s^2 = 1 := by cases b <;> norm_num [s]
  have hsign (p : circleArc.{u} b) : 0 < s*p.val.val.down.val.1 := by
    cases b
    · have h : 0 < p.val.val.down.val.1 := p.property
      simpa [s] using h
    · have h : p.val.val.down.val.1 < 0 := p.property
      simpa [s] using h
  let f (p : circleArc.{u} b) : Ioo (-1 : ℝ) 1 :=
    ⟨p.val.val.down.val.2,by
      have h := p.val.val.down.property
      change p.val.val.down.val.1^2 + p.val.val.down.val.2^2 = 1 at h
      have hx : p.val.val.down.val.1 ≠ 0 := fun h => by simpa [h] using hsign p
      exact ⟨by nlinarith [sq_pos_of_ne_zero hx],by nlinarith [sq_pos_of_ne_zero hx]⟩⟩
  have hr (y : Ioo (-1 : ℝ) 1) : 0 < 1-y.val^2 := by
    nlinarith [mul_pos (show 0 < 1-y.val by linarith [y.property.2])
      (show 0 < 1+y.val by linarith [y.property.1])]
  let g (y : Ioo (-1 : ℝ) 1) : circleArc.{u} b := by
    let x := s * Real.sqrt (1-y.val^2)
    have hx : x ≠ 0 := mul_ne_zero (by intro h; simp [h] at hs) (Real.sqrt_pos.2 (hr y)).ne'
    let p : LiftTubeCircle.{u} := ⟨⟨(x,y.val),by
      change x^2+y.val^2=1
      unfold x
      rw [mul_pow,hs,one_mul,Real.sq_sqrt (hr y).le]
      ring⟩⟩
    have hp (c : Bool) : p ≠ circlePole c := fun h =>
      hx (congrArg (fun z : LiftTubeCircle.{u} => z.down.val.1) h)
    refine ⟨⟨p,hp false,hp true⟩,?_⟩
    cases b
    · change 0 < x
      simpa [x,s] using Real.sqrt_pos.2 (hr y)
    · change x < 0
      simpa [x,s] using Real.sqrt_pos.2 (hr y)
  refine ⟨⟨f,g,?_,fun _ => rfl⟩,?_,?_⟩
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    apply ULift.ext
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    swap
    · rfl
    let x := p.val.val.down.val.1
    let y := p.val.val.down.val.2
    have hp : x^2 + y^2 = 1 := p.val.val.down.property
    have he : 1-y^2 = x^2 := by linarith
    change s * Real.sqrt (1-y^2) = x
    rw [he,Real.sqrt_sq_eq_abs]
    cases b
    · have hx : 0 < x := p.property
      simp [s,abs_of_pos hx]
    · have hx : x < 0 := p.property
      simp [s,abs_of_neg hx]
  · exact (continuous_snd.comp (continuous_subtype_val.comp (Homeomorph.ulift.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _
  · exact Homeomorph.ulift.symm.continuous.comp
      (((show Continuous (fun y : Ioo (-1 : ℝ) 1 => (s * Real.sqrt (1-y.val^2), y.val)) by
          fun_prop).subtype_mk _)) |>.subtype_mk _ |>.subtype_mk _

private theorem circleArc_contractible (b : Bool) : ContractibleSpace (circleArc.{u} b) := by
  letI : ContractibleSpace (Ioo (-1 : ℝ) 1) :=
    (convex_Ioo _ _).contractibleSpace ⟨0,by norm_num⟩
  exact (circleArcCoords b).contractibleSpace

private theorem tubeCircleHomology :
    Nonempty (IntegralHomology (LiftTubeCircle.{u}) 1 ≃ₗ[ℤ] ℤ) ∧
      IsZero (IntegralHomology (LiftTubeCircle.{u}) 2) := by
  let A := circleOpen.{u} false
  let B := circleOpen.{u} true
  obtain ⟨⟨k⟩,⟨l⟩⟩ := contractibleCoverHomology A B (circleOpen_open _) (circleOpen_open _)
    circleOpen_cover (circleOpen_contractible _) (circleOpen_contractible _)
  letI : ContractibleSpace (circleArc.{u} false) := circleArc_contractible _
  letI : ContractibleSpace (circleArc.{u} true) := circleArc_contractible _
  obtain ⟨e⟩ := reducedZero_of_two_components _ (disjointOpenComponents _ _
    (circleArc_open _) (circleArc_open _) circleArc_cover circleArc_disjoint)
  refine ⟨⟨k.trans e⟩,IsZero.of_iso ?_ l.toModuleIso⟩
  let P := circleArc.{u} false
  let Q := circleArc.{u} true
  letI : IsEmpty (P ∩ Q : Set CircleOverlap.{u}) :=
    ⟨fun z => disjoint_left.mp circleArc_disjoint z.property.1 z.property.2⟩
  have hh := coverAddition_bijective (X := TopCat.of CircleOverlap.{u}) P Q
    (circleArc_open _) (circleArc_open _) circleArc_cover (homology_empty _ 1)
    (fun x y _ => (ModuleCat.isZero_iff_subsingleton.mp (homology_empty (P ∩ Q : Set CircleOverlap.{u}) 0)).elim x y)
  letI : Subsingleton (IntegralHomology P 1) :=
    ModuleCat.isZero_iff_subsingleton.mp (positive_homology_contractible P 1 (by decide))
  letI : Subsingleton (IntegralHomology Q 1) :=
    ModuleCat.isZero_iff_subsingleton.mp (positive_homology_contractible Q 1 (by decide))
  exact ModuleCat.isZero_iff_subsingleton.mpr hh.2.subsingleton

private noncomputable def flatSideRetract (b : Bool) : flatSide.{u} b ≃ₕ LiftTubeCircle.{u} :=
  (flatSideCoords b).toHomotopyEquiv.trans
    ((windowHalfRetract b).trans Homeomorph.ulift.symm.toHomotopyEquiv)

private noncomputable def overlapSideRetract (b : Bool) : overlapSide.{u} b ≃ₕ LiftTubeCircle.{u} :=
  (overlapSideCoords b).toHomotopyEquiv.trans
    ((windowCollarRetract b).trans Homeomorph.ulift.symm.toHomotopyEquiv)

private theorem liftTubeCircle_pathConnected : PathConnectedSpace LiftTubeCircle.{u} := by
  letI : PathConnectedSpace TubeCircle := tubeCircle_pathConnected
  exact Homeomorph.ulift.symm.surjective.pathConnectedSpace Homeomorph.ulift.symm.continuous

private abbrev overlapToFlat : TopCat.of WindowOverlap.{u} ⟶ TopCat.of WindowFlat.{u} :=
  setInclusion (X := TopCat.of Window.{u}) (inter_subset_left : windowU ∩ windowV ⊆ windowU)

private theorem overlapToFlat_maps (b : Bool) : MapsTo overlapToFlat.{u} (overlapSide.{u} b) (flatSide.{u} b) :=
  by
    intro z hz
    cases b <;> exact hz

private theorem overlapSide_homology_iso (b : Bool) (n : ℕ) :
    IsIso ((integralHomologyFunctor n).map (coverRestrict overlapToFlat.{u} (overlapToFlat_maps b))) := by
  let e := flatSideRetract.{u} b
  let e' := overlapSideRetract.{u} b
  let f := coverRestrict overlapToFlat.{u} (overlapToFlat_maps b)
  have he : f ≫ TopCat.ofHom e.toFun = TopCat.ofHom e'.toFun := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    apply ULift.ext
    apply Subtype.ext
    rfl
  let H := integralHomologyFunctor n
  haveI : IsIso (H.map (TopCat.ofHom e.toFun)) := homology_iso_of_equiv e n
  haveI : IsIso (H.map (TopCat.ofHom e'.toFun)) := homology_iso_of_equiv e' n
  haveI : IsIso (H.map f ≫ H.map (TopCat.ofHom e.toFun)) := by rw [← H.map_comp,he]; infer_instance
  exact IsIso.of_isIso_comp_right _ (H.map (TopCat.ofHom e.toFun))

set_option maxHeartbeats 800000 in
private theorem windowOverlap_homology :
    IsIso ((integralHomologyFunctor 1).map overlapToFlat.{u}) ∧
      Nonempty (ReducedZero WindowOverlap.{u} ≃ₗ[ℤ] ℤ) ∧
      IsZero (IntegralHomology WindowFlat.{u} 2) := by
  let A := flatSide.{u} false
  let B := flatSide.{u} true
  let C := overlapSide.{u} false
  let D := overlapSide.{u} true
  let H := integralHomologyFunctor 1
  have hA : IsOpen A := windowSide_open (windowVal_embedding.continuous.comp continuous_subtype_val) _
  have hB : IsOpen B := windowSide_open (windowVal_embedding.continuous.comp continuous_subtype_val) _
  have hC : IsOpen C := windowSide_open (windowVal_embedding.continuous.comp continuous_subtype_val) _
  have hD : IsOpen D := windowSide_open (windowVal_embedding.continuous.comp continuous_subtype_val) _
  letI : ContractibleSpace (A ∩ B : Set WindowFlat.{u}) := flatSide_inter_contractible
  letI : IsEmpty (C ∩ D : Set WindowOverlap.{u}) :=
    ⟨fun z => disjoint_left.mp overlapSide_disjoint z.property.1 z.property.2⟩
  have hzAB := positive_homology_contractible (A ∩ B : Set WindowFlat.{u}) 1 (by decide)
  have hab := coverAddition_bijective (X := TopCat.of WindowFlat.{u}) A B hA hB
    (windowSide_cover _) hzAB (cover_f_zero_degree_injective (X := TopCat.of WindowFlat.{u}) A B)
  have hcd := coverAddition_bijective (X := TopCat.of WindowOverlap.{u}) C D hC hD
    (windowSide_cover _) (homology_empty _ 1)
    (fun x y _ => (ModuleCat.isZero_iff_subsingleton.mp (homology_empty (C ∩ D : Set WindowOverlap.{u}) 0)).elim x y)
  let p := H.map (coverRestrict overlapToFlat.{u} (overlapToFlat_maps false))
  let q := H.map (coverRestrict overlapToFlat.{u} (overlapToFlat_maps true))
  haveI : IsIso p := overlapSide_homology_iso false 1
  haveI : IsIso q := overlapSide_homology_iso true 1
  have hcomm : (H.map overlapToFlat.{u}).hom ∘ coverAddition (X := TopCat.of WindowOverlap.{u}) C D 1 =
      coverAddition (X := TopCat.of WindowFlat.{u}) A B 1 ∘ Prod.map p.hom q.hom := by
    funext z
    exact coverAddition_naturality overlapToFlat.{u} (overlapToFlat_maps false) (overlapToFlat_maps true) z
  have hb := hab.comp ((ConcreteCategory.bijective_of_isIso p).prodMap (ConcreteCategory.bijective_of_isIso q))
  rw [← hcomm] at hb
  letI : PathConnectedSpace LiftTubeCircle.{u} := liftTubeCircle_pathConnected
  letI : PathConnectedSpace C := homotopyPathConnected (overlapSideRetract false)
  letI : PathConnectedSpace D := homotopyPathConnected (overlapSideRetract true)
  refine ⟨?_,reducedZero_of_two_components _ (disjointOpenComponents C D hC hD (windowSide_cover _)
    overlapSide_disjoint),?_⟩
  · exact (ConcreteCategory.isIso_iff_bijective _).mpr ((Function.Bijective.of_comp_iff _ hcd).mp hb)
  · exact coverZeroTwo (X := TopCat.of WindowFlat.{u}) A B hA hB (windowSide_cover _)
      hzAB (positiveHomology_of_homotopy (flatSideRetract false) tubeCircleHomology.2)
      (positiveHomology_of_homotopy (flatSideRetract true) tubeCircleHomology.2)

private theorem windowFlat_pathConnected : PathConnectedSpace WindowFlat.{u} := by
  letI : PathConnectedSpace LiftTubeCircle.{u} := liftTubeCircle_pathConnected
  letI : PathConnectedSpace (flatSide.{u} false) := homotopyPathConnected (flatSideRetract false)
  letI : PathConnectedSpace (flatSide.{u} true) := homotopyPathConnected (flatSideRetract true)
  letI : ContractibleSpace (flatSide.{u} false ∩ flatSide true : Set WindowFlat.{u}) :=
    flatSide_inter_contractible
  have hp : IsPathConnected (flatSide.{u} false ∪ flatSide true : Set WindowFlat.{u}) :=
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance).union
      (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
      (Set.nonempty_coe_sort.mp inferInstance)
  rw [windowSide_cover] at hp
  exact pathConnectedSpace_iff_univ.mpr hp

private theorem windowHomology :
    Nonempty (IntegralHomology Window.{u} 1 ≃ₗ[ℤ] (ℤ × ℤ)) ∧
      IsZero (IntegralHomology Window.{u} 2) := by
  letI : PathConnectedSpace LiftTubeCircle.{u} := liftTubeCircle_pathConnected
  letI : PathConnectedSpace WindowFlat.{u} := windowFlat_pathConnected
  letI : PathConnectedSpace WindowBent.{u} := homotopyPathConnected windowVRetract
  obtain ⟨hleft,⟨hred⟩,h₂⟩ := windowOverlap_homology.{u}
  obtain ⟨hv,ht⟩ := tubeCircleHomology.{u}
  obtain ⟨e⟩ := hv
  exact localH₁Cover (X := TopCat.of Window.{u}) windowU windowV
    windowU_open windowV_open windowCover hleft hred
    ((homologyEquiv windowVRetract 1).trans e) h₂
    (positiveHomology_of_homotopy windowVRetract ht)

private theorem augmentation_natural_apply {Y Z : TopCat.{u}} (g : Y ⟶ Z) (v : IntegralHomology Y 0) :
    (augmentation Z).hom (((integralHomologyFunctor 0).map g).hom v) =
      (augmentation Y).hom v :=
  congrArg (fun k : IntegralHomology Y 0 ⟶ ModuleCat.of ℤ Coeff.{u} => k.hom v)
    (augmentation_natural (TopCat.toSSet.map g))

private theorem coverReflectNaturality {X : TopCat.{u}} {A B : Set X}
    (f : X ⟶ X) (hf : MapsTo f A B) (x : IntegralHomology A 0) :
    ((integralHomologyFunctor 0).map f).hom (((integralHomologyFunctor 0).map (setEmbedding A)).hom x) =
      ((integralHomologyFunctor 0).map (setEmbedding B)).hom
        (((integralHomologyFunctor 0).map (coverRestrict f hf)).hom x) := by
  let H := integralHomologyFunctor 0
  have h : H.map (setEmbedding A) ≫ H.map f =
      H.map (coverRestrict f hf) ≫ H.map (setEmbedding B) := by
    rw [← H.map_comp,← H.map_comp]
    rfl
  exact congrArg (fun k : IntegralHomology A 0 ⟶ IntegralHomology X 0 => k.hom x) h

set_option maxHeartbeats 650000 in
private theorem reducedZero_swap {X : TopCat.{u}} (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hC : A ∪ B = univ)
    [PathConnectedSpace A] [PathConnectedSpace B]
    (f : X ⟶ X) (hAB : MapsTo f A B) (hBA : MapsTo f B A)
    (x : IntegralHomology X 0) (hx : (augmentation X).hom x = 0) :
    ((integralHomologyFunctor 0).map f).hom x = -x := by
  let H := integralHomologyFunctor 0
  let a := (H.map (setEmbedding A)).hom
  let b := (H.map (setEmbedding B)).hom
  let p := (H.map (coverRestrict f hAB)).hom
  let q := (H.map (coverRestrict f hBA)).hom
  let m := (H.map f).hom
  let εA := augmentation A
  let εB := augmentation B
  let ε := augmentation X
  obtain ⟨⟨y,z⟩,h⟩ := coverAddition_surjective_zero A B hA hB hC x
  change a y + b z = x at h
  have hs : εA.hom y + εB.hom z = 0 := calc
    _ = ε.hom (a y) + ε.hom (b z) :=
      congrArg₂ (· + ·) (augmentation_natural_apply (setEmbedding A) y).symm
        (augmentation_natural_apply (setEmbedding B) z).symm
    _ = ε.hom (a y + b z) := (map_add ε.hom _ _).symm
    _ = 0 := (congrArg ε.hom h).trans hx
  have hp : p y = -z := (ConcreteCategory.bijective_of_isIso εB).1 (calc
    εB.hom (p y) = εA.hom y := augmentation_natural_apply (coverRestrict f hAB) y
    _ = -εB.hom z := eq_neg_of_add_eq_zero_left hs
    _ = εB.hom (-z) := (map_neg εB.hom z).symm)
  have hq : q z = -y := (ConcreteCategory.bijective_of_isIso εA).1 (calc
    εA.hom (q z) = εB.hom z := augmentation_natural_apply (coverRestrict f hBA) z
    _ = -εA.hom y := eq_neg_of_add_eq_zero_right hs
    _ = εA.hom (-y) := (map_neg εA.hom y).symm)
  change m x = -x
  calc
    m x = m (a y + b z) := congrArg m h.symm
    _ = m (a y) + m (b z) := m.map_add _ _
    _ = b (p y) + a (q z) := congrArg₂ (· + ·) (coverReflectNaturality f hAB y)
      (coverReflectNaturality f hBA z)
    _ = -(a y + b z) := by rw [hp,hq,b.map_neg,a.map_neg,neg_add_rev]
    _ = -x := congrArg Neg.neg h

private def circleReflection (x : LiftTubeCircle.{u}) : LiftTubeCircle.{u} :=
  ⟨⟨(-x.down.val.1,x.down.val.2),by
    change (-x.down.val.1)^2+x.down.val.2^2=1
    rw [neg_sq]
    exact x.down.property⟩⟩

private theorem circleReflection_continuous : Continuous (circleReflection.{u}) := by
  apply Homeomorph.ulift.symm.continuous.comp
  exact ((continuous_fst.comp (continuous_subtype_val.comp Homeomorph.ulift.continuous)).neg.prodMk
    (continuous_snd.comp (continuous_subtype_val.comp Homeomorph.ulift.continuous))).subtype_mk _

private theorem circleReflection_inv (x : LiftTubeCircle.{u}) : circleReflection (circleReflection x) = x := by
  apply ULift.ext
  apply Subtype.ext
  exact Prod.ext (neg_neg _) rfl

private theorem circleReflection_pole (b : Bool) : circleReflection (circlePole.{u} b) = circlePole b := by
  apply ULift.ext
  apply Subtype.ext
  exact Prod.ext (neg_zero) rfl

private def circleReflectionMap : TopCat.of LiftTubeCircle.{u} ⟶ TopCat.of LiftTubeCircle.{u} :=
  TopCat.ofHom ⟨_,circleReflection_continuous⟩

private theorem circleReflection_maps (b : Bool) : MapsTo circleReflectionMap.{u} (circleOpen b) (circleOpen b) := by
  intro z hz
  change circleReflection z ≠ circlePole b
  intro h
  exact hz ((circleReflection_inv z).symm.trans ((congrArg circleReflection h).trans (circleReflection_pole b)))

set_option maxHeartbeats 800000 in
private theorem circleReflection_homology (x : IntegralHomology LiftTubeCircle.{u} 1) :
    ((integralHomologyFunctor 1).map circleReflectionMap.{u}).hom x = -x := by
  let X := TopCat.of LiftTubeCircle.{u}
  let f := circleReflectionMap.{u}
  let U := circleOpen.{u} false
  let V := circleOpen.{u} true
  let i := coverRestrict f ((circleReflection_maps false).inter_inter (circleReflection_maps true))
  let S := smallCoverShortComplex (X := X) U V
  let E := smallCoverShortExact (X := X) U V
  let F := singularHomology 1
  let H := integralHomologyFunctor 1
  let φ := smallCoverMap f (circleReflection_maps false) (circleReflection_maps true)
  let c := F.map φ.τ₃
  let q := F.map (singularChainsMap (smallSet (X := X) U V).ι)
  let d := E.δ 1 0 rfl
  haveI : IsIso q := smallSet_homology_iso (X := X) U V (circleOpen_open _) (circleOpen_open _)
    circleOpen_cover 0
  letI : ContractibleSpace U := circleOpen_contractible _
  letI : ContractibleSpace V := circleOpen_contractible _
  haveI : Mono d := E.mono_δ 1 0 rfl (chainHomology_biprod_zero 1
    (positive_homology_contractible U 1 (by decide)) (positive_homology_contractible V 1 (by decide)))
  letI : ContractibleSpace (circleArc.{u} false) := circleArc_contractible _
  letI : ContractibleSpace (circleArc.{u} true) := circleArc_contractible _
  obtain ⟨z,hz⟩ := (ConcreteCategory.bijective_of_isIso q).2 x
  have hq : q ≫ H.map f = c ≫ q := by
    change F.map (singularChainsMap _) ≫ F.map (singularChainsMap _) =
      F.map (singularChainsMap _) ≫ F.map (singularChainsMap _)
    rw [← F.map_comp,← F.map_comp,← Functor.map_comp,← Functor.map_comp,smallSingularMap_ι]
  have hd : c ≫ d = d ≫ (integralHomologyFunctor 0).map i :=
    (HomologicalComplex.HomologySequence.δ_naturality φ E E 1 0 rfl).symm
  have hκ : LinearMap.range d.hom = ReducedZero CircleOverlap.{u} :=
    (E.homology_exact₁ 1 0 rfl).moduleCat_range_eq_ker.trans (cover_kernel_eq (X := X) U V inferInstance inferInstance)
  have hdz : (augmentation CircleOverlap.{u}).hom (d.hom z) = 0 := by
    have hr : d.hom z ∈ LinearMap.range d.hom := ⟨z,rfl⟩
    rw [hκ] at hr
    exact hr
  have hs : ((integralHomologyFunctor 0).map i).hom (d.hom z) = -d.hom z :=
    reducedZero_swap (circleArc.{u} false) (circleArc.{u} true) (circleArc_open _) (circleArc_open _)
      circleArc_cover i
        (fun x h => show -x.val.down.val.1 < 0 from neg_neg_of_pos h)
        (fun x h => show 0 < -x.val.down.val.1 from neg_pos_of_neg h) _ hdz
  have hc : c.hom z = -z := (ModuleCat.mono_iff_injective d).mp inferInstance (by
    have he := congrArg (fun k => k.hom z) hd
    change d.hom (c.hom z) = ((integralHomologyFunctor 0).map i).hom (d.hom z) at he
    change d.hom (c.hom z) = d.hom (-z)
    exact he.trans (hs.trans ((map_neg d.hom z).symm)))
  rw [← hz]
  change (q ≫ H.map f).hom z = _
  rw [hq]
  change q.hom (c.hom z) = _
  change q.hom (c.hom z) = -(q.hom z)
  exact (congrArg q.hom hc).trans (map_neg q.hom z)

private def windowMirror (z : HandleModel) : HandleModel := (-z.1,z.2)

private theorem windowMirror_continuous : Continuous windowMirror :=
  continuous_fst.neg.prodMk continuous_snd

private theorem windowMirror_norm (z : HandleModel) : ‖windowMirror z‖ = ‖z‖ := by
  simp [windowMirror,Prod.norm_def]

private theorem windowMirror_sq (k : ℝ) (z : HandleModel) :
    handleRadiusSq k (windowMirror z) = handleRadiusSq (-k) z := by
  unfold handleRadiusSq windowMirror
  dsimp
  ring

private theorem windowMirror_old : MapsTo windowMirror windowOld windowOld := by
  intro z hz
  obtain ⟨hb,hz,hp,hm⟩ := (windowOld_iff _).mp hz
  apply (windowOld_iff _).mpr
  have hball : windowMirror z ∈ ball (0 : HandleModel) 10 := by
    rwa [mem_ball,dist_zero_right,windowMirror_norm,← dist_zero_right,← mem_ball]
  exact ⟨hball,hz,by rw [windowMirror_sq]; exact hm,by rw [windowMirror_sq,neg_neg]; exact hp⟩

private theorem tubeMirror (p : ℝ × ℝ) (t : ℝ) :
    windowMirror (bendTube p t) = bendTube p (-t) := by
  have h : tubeRadius (-t) = tubeRadius t := by simp [tubeRadius]
  simp only [windowMirror,bendTube,h,tubeAngle_neg,Real.cos_pi_sub,Real.sin_pi_sub,mul_neg]

private def windowTimeMirror (q : TubeDomain) : TubeDomain :=
  (q.1,⟨-q.2.val,⟨by linarith [q.2.property.2],by linarith [q.2.property.1]⟩⟩)

private theorem windowMirror_model : MapsTo windowMirror handleWindowModel handleWindowModel := by
  intro z hz
  rcases hz with h | ⟨q,rfl⟩
  · exact Or.inl (windowMirror_old h)
  · exact Or.inr ⟨windowTimeMirror q,(tubeMirror _ _).symm⟩

private def windowReflection : TopCat.of Window.{u} ⟶ TopCat.of Window.{u} :=
  TopCat.ofHom ⟨fun z => ⟨⟨windowMirror (windowVal z),windowMirror_model z.down.property⟩⟩,
    Homeomorph.ulift.symm.continuous.comp
      ((windowMirror_continuous.comp windowVal_embedding.continuous).subtype_mk _)⟩

private theorem windowReflection_Bent : MapsTo windowReflection.{u} windowV windowV := by
  intro z hz
  change windowVal z ∈ windowTube '' windowT at hz
  obtain ⟨q,hq,he⟩ := hz
  change windowMirror (windowVal z) ∈ windowTube '' windowT
  rw [← he]
  exact ⟨windowTimeMirror q,⟨by change -Real.sqrt 2 < -q.2.val; linarith [hq.2],
      by change -q.2.val < Real.sqrt 2; linarith [hq.1]⟩,(tubeMirror _ _).symm⟩

private theorem windowReflection_bent_identity (x : IntegralHomology WindowBent.{u} 1) :
    ((integralHomologyFunctor 1).map (coverRestrict windowReflection.{u} windowReflection_Bent)).hom x = x := by
  let H := integralHomologyFunctor 1
  let f := coverRestrict windowReflection.{u} windowReflection_Bent
  let g := TopCat.ofHom windowVRetract.{u}.toFun
  have he : f ≫ g = g := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    have hz := z.property
    change windowVal z.val ∈ windowTube '' windowT at hz
    obtain ⟨q,hq,he⟩ := hz
    apply ULift.ext
    let e' := windowTube_embedding.homeomorphImage windowT
    let w : windowT := ⟨q,hq⟩
    let w' : windowT := ⟨windowTimeMirror q,
      ⟨by change -Real.sqrt 2 < -q.2.val; linarith [hq.2],
      by change -q.2.val < Real.sqrt 2; linarith [hq.1]⟩⟩
    have h₁ : windowCoordsTo (windowTube '' windowT)
        (by rw [windowTube_open_eq]; exact sdiff_subset) z = e' w := Subtype.ext he.symm
    have h₂ : windowCoordsTo (windowTube '' windowT)
        (by rw [windowTube_open_eq]; exact sdiff_subset) (f z) = e' w' :=
      Subtype.ext ((congrArg windowMirror he).symm.trans (tubeMirror _ _))
    change (e'.symm (windowCoordsTo (windowTube '' windowT) _ (f z))).val.1 =
      (e'.symm (windowCoordsTo (windowTube '' windowT) _ z)).val.1
    rw [h₁,h₂,e'.symm_apply_apply,e'.symm_apply_apply]
    rfl
  haveI : IsIso (H.map g) := homology_iso_of_equiv windowVRetract 1
  apply (ConcreteCategory.bijective_of_isIso (H.map g)).1
  change (H.map f ≫ H.map g).hom x = _
  rw [← H.map_comp,he]

private def planarShell : Set HandleModel := {z | ‖z‖ ∈ Ioo (8 : ℝ) 10 ∧ z.2.2 = 0}
private def windowBoundary : Set (Window.{u}) := {z | ‖windowVal z‖ ∈ Ioo (8 : ℝ) 10}
private abbrev WindowBoundary := (windowBoundary : Set Window.{u})

private theorem shell_old : planarShell ⊆ windowOld := by
  intro z hz
  refine ⟨⟨mem_ball.mpr (by rw [dist_zero_right]; exact hz.1.2),hz.2⟩,?_⟩
  intro h
  have hd : z ∈ handleClosedDisks 2 := ⟨hz.2,h.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)⟩
  have h' := mem_closedBall.mp (handleClosedDisks_subset_cube (by norm_num) hd)
  rw [dist_zero_right] at h'
  exact (not_le_of_gt hz.1.1) h'

private theorem windowBoundary_old (z : WindowBoundary.{u}) : windowVal z.val ∈ windowOld := by
  rcases z.val.down.property with h | h
  · exact h
  · have h' := mem_ball.mp (handlePatch_subset_cube h)
    rw [dist_zero_right] at h'
    exact False.elim ((not_lt_of_ge z.property.1.le) h')

private theorem windowBoundary_flat : (windowBoundary : Set Window.{u}) ⊆ windowU := by
  intro z hz
  obtain ⟨hb,hz',hp,hm⟩ := (windowOld_iff _).mp (windowBoundary_old ⟨z,hz⟩)
  exact ⟨hb,hz',by linarith,by linarith⟩

private noncomputable def windowBoundaryCoords : WindowBoundary.{u} ≃ₜ planarShell :=
  (Homeomorph.setCongr (show windowBoundary = {z : Window.{u} | windowVal z ∈ planarShell} by
    ext z
    constructor
    · intro hz
      exact ⟨hz,((windowOld_iff _).mp (windowBoundary_old ⟨z,hz⟩)).2.1⟩
    · exact And.left)).trans (windowCoordsTo _ (shell_old.trans subset_union_left))

private theorem planarShell_pos (z : planarShell) : 0 < planarRadius 0 z.val := by
  have h := planarRadius_nonneg 0 z.val
  by_contra! hh
  have h₀ := le_antisymm hh h
  have he := planarRadius_sq 0 z.val
  rw [h₀] at he
  have h₁ : z.val.1^2 + z.val.2.1^2 = 0 := by simpa [handleRadiusSq] using he.symm
  have h₂ : z.val = 0 := Prod.ext (by change z.val.1 = 0; nlinarith [sq_nonneg z.val.2.1])
    (Prod.ext (by change z.val.2.1 = 0; nlinarith [sq_nonneg z.val.1]) z.property.2)
  have hz := z.property.1.1
  rw [h₂,norm_zero] at hz
  norm_num at hz

private theorem planarPoint_center_zero (p : TubeCircle) (r : ℝ) :
    planarPoint 0 p r = r • planarPoint 0 p 1 := by
  simp [planarPoint]

private theorem planarPoint_norm_pos (p : TubeCircle) : 0 < ‖planarPoint 0 p 1‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hh := planarPoint_radius 0 p (1 : ℝ) zero_le_one
  rw [h] at hh
  norm_num [planarRadius,handleRadiusSq] at hh

private noncomputable def planarShellCoords : planarShell ≃ₜ TubeCircle × Ioo (8 : ℝ) 10 := by
  let f (z : planarShell) := (planarAngle (planarShell_pos z), (⟨‖z.val‖,z.property.1⟩ : Ioo (8 : ℝ) 10))
  let R (q : TubeCircle × Ioo (8 : ℝ) 10) := q.2.val / ‖planarPoint 0 q.1 1‖
  have hR (q : TubeCircle × Ioo (8 : ℝ) 10) : 0 < R q :=
    div_pos (lt_trans (by norm_num) q.2.property.1) (planarPoint_norm_pos q.1)
  have hn (q : TubeCircle × Ioo (8 : ℝ) 10) :
      ‖planarPoint 0 q.1 (R q)‖ = q.2.val := by
    rw [planarPoint_center_zero,norm_smul,Real.norm_of_nonneg (hR q).le]
    exact div_mul_cancel₀ _ (planarPoint_norm_pos _).ne'
  let g (q : TubeCircle × Ioo (8 : ℝ) 10) : planarShell :=
    ⟨planarPoint 0 q.1 (R q),⟨hn q ▸ q.2.property,rfl⟩⟩
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro z
    apply Subtype.ext
    let p := planarAngle (planarShell_pos z)
    have hp : planarPoint 0 p (planarRadius 0 z.val) = z.val :=
      planarPoint_angle (planarShell_pos z) z.property.2
    have he : ‖z.val‖ = planarRadius 0 z.val * ‖planarPoint 0 p 1‖ := calc
      ‖z.val‖ = ‖planarPoint 0 p (planarRadius 0 z.val)‖ := congrArg norm hp.symm
      _ = _ := by
        nth_rewrite 1 [planarPoint_center_zero]
        rw [norm_smul,Real.norm_of_nonneg (planarShell_pos z).le]
    change planarPoint 0 p (‖z.val‖ / ‖planarPoint 0 p 1‖) = z.val
    rw [he,mul_div_cancel_right₀ _ (planarPoint_norm_pos _).ne']
    exact hp
  · intro q
    apply Prod.ext
    · exact planarAngle_point 0 q.1 (hR q) (planarShell_pos (g q))
    · exact Subtype.ext (hn q)
  · exact (planarAngle_continuous planarShell_pos).prodMk (continuous_subtype_val.norm.subtype_mk _)
  · have h : Continuous (fun q : TubeCircle × Ioo (8 : ℝ) 10 => planarPoint 0 q.1 1) :=
      planarPoint_continuous.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_const))
    have hr : Continuous R := (continuous_subtype_val.comp continuous_snd).div h.norm
      (fun q => (planarPoint_norm_pos q.1).ne')
    exact (planarPoint_continuous.comp (continuous_const.prodMk (continuous_fst.prodMk hr))).subtype_mk _

private noncomputable def windowBoundaryRetract : WindowBoundary.{u} ≃ₕ LiftTubeCircle.{u} :=
  (windowBoundaryCoords.trans planarShellCoords).toHomotopyEquiv.trans
    ((projIntervalEquiv _ _ (convex_Ioo _ _) ⟨9,by norm_num⟩).trans Homeomorph.ulift.symm.toHomotopyEquiv)

private theorem windowReflection_boundary : MapsTo windowReflection.{u} windowBoundary windowBoundary := by
  intro z hz
  change ‖windowMirror (windowVal z)‖ ∈ Ioo (8:ℝ) 10
  rw [windowMirror_norm]
  exact hz

private theorem windowReflection_boundary_neg (x : IntegralHomology WindowBoundary.{u} 1) :
    ((integralHomologyFunctor 1).map (coverRestrict windowReflection.{u} windowReflection_boundary)).hom x = -x := by
  let H := integralHomologyFunctor 1
  let f := coverRestrict windowReflection.{u} windowReflection_boundary
  let g := TopCat.ofHom windowBoundaryRetract.{u}.toFun
  have he : f ≫ g = g ≫ circleReflectionMap.{u} := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    apply ULift.ext
    apply Subtype.ext
    let w := windowVal z.val
    have hr : planarRadius 0 (windowMirror w) = planarRadius 0 w := by
      simp [planarRadius,windowMirror_sq]
    change ((-w.1 - 0)/planarRadius 0 (windowMirror w), w.2.1/planarRadius 0 (windowMirror w)) =
      (-((w.1-0)/planarRadius 0 w),w.2.1/planarRadius 0 w)
    rw [hr]
    simp [neg_div]
  haveI : IsIso (H.map g) := homology_iso_of_equiv windowBoundaryRetract 1
  apply (ConcreteCategory.bijective_of_isIso (H.map g)).1
  change (H.map f ≫ H.map g).hom x = (H.map g).hom (-x)
  rw [← H.map_comp,he,H.map_comp]
  change (H.map circleReflectionMap.{u}).hom ((H.map g).hom x) = (H.map g).hom (-x)
  exact (circleReflection_homology ((H.map g).hom x)).trans ((map_neg (H.map g).hom x).symm)

set_option maxHeartbeats 800000 in
private theorem windowBoundary_zero :
    (integralHomologyFunctor 1).map (setEmbedding (X := TopCat.of Window.{u}) windowBoundary) = 0 := by
  let X := TopCat.of Window.{u}
  let H := integralHomologyFunctor 1
  let m := H.map windowReflection.{u}
  let a := H.map (setEmbedding (X := X) windowBoundary)
  let b := H.map (setEmbedding (X := X) windowV)
  let g := H.map (setInclusion (X := X) windowBoundary_flat)
  have hl : IsIso (H.map overlapToFlat.{u}) := windowOverlap_homology.1
  have hfactor (x : IntegralHomology WindowBoundary.{u} 1) :
      ∃ y : IntegralHomology WindowBent.{u} 1, a.hom x = b.hom y := by
    have h : a = g ≫ H.map (setEmbedding (X := X) windowU) := by
      rw [← H.map_comp]
      rfl
    obtain ⟨y,hy⟩ := cover_left_factors_homology (X := X) windowU windowV hl (g.hom x)
    refine ⟨y,?_⟩
    have he := congrArg (fun k => k.hom x) h
    change a.hom x = (H.map (setEmbedding (X := X) windowU)).hom (g.hom x) at he
    exact he.trans hy
  have natural {D : Set X} (hf : MapsTo windowReflection.{u} D D) :
      H.map (setEmbedding (X := X) D) ≫ m = H.map (coverRestrict windowReflection.{u} hf) ≫ H.map (setEmbedding (X := X) D) := by
    rw [← H.map_comp,← H.map_comp]
    rfl
  obtain ⟨⟨e⟩,_⟩ := windowHomology.{u}
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change a.hom x = 0
  obtain ⟨y,hy⟩ := hfactor x
  have h₁ : m.hom (a.hom x) = -(a.hom x) := by
    have h := congrArg (fun k => k.hom x) (natural windowReflection_boundary)
    change m.hom (a.hom x) = a.hom ((H.map (coverRestrict windowReflection.{u}
      windowReflection_boundary)).hom x) at h
    exact h.trans ((congrArg a.hom (windowReflection_boundary_neg x)).trans (map_neg a.hom x))
  have h₂ : m.hom (b.hom y) = b.hom y := by
    have h := congrArg (fun k => k.hom y) (natural windowReflection_Bent)
    change m.hom (b.hom y) = b.hom ((H.map (coverRestrict windowReflection.{u}
      windowReflection_Bent)).hom y) at h
    exact h.trans (congrArg b.hom (windowReflection_bent_identity y))
  have he : -(a.hom x) = a.hom x := h₁.symm.trans ((congrArg m.hom hy).trans (h₂.trans hy.symm))
  apply e.injective
  have h := congrArg e he
  rw [map_neg] at h
  rw [map_zero]
  apply Prod.ext
  · have h := congrArg Prod.fst h
    change -(e (a.hom x)).1 = (e (a.hom x)).1 at h
    change (e (a.hom x)).1 = 0
    omega
  · have h := congrArg Prod.snd h
    change -(e (a.hom x)).2 = (e (a.hom x)).2 at h
    change (e (a.hom x)).2 = 0
    omega

set_option maxHeartbeats 800000 in
private theorem handledWindowHomology_of_model {M S : Type u} [TopologicalSpace M] [TopologicalSpace S]
    (f : S → M) (c : OpenPartialHomeomorph M HandleModel)
    (hflat : ∀ z ∈ c.target, c.symm z ∈ range f ↔ z.2.2 = 0)
    (hc : closedBall (0 : HandleModel) 12 ⊆ c.target)
    (p : C(handledSurface (range f) c, S))
    (hpP : MapsTo (f ∘ p) (Subtype.val ⁻¹' (c.symm '' bendPatch)) (c.symm '' closedBall 0 8))
    (hp : EqOn Subtype.val (f ∘ p) (Subtype.val ⁻¹' (handleRetained (range f) c)))
    (hwindow : Nonempty (IntegralHomology Window.{u} 1 ≃ₗ[ℤ] (ℤ × ℤ)) ∧
      IsZero (IntegralHomology Window.{u} 2))
    (hboundary : (integralHomologyFunctor 1).map
      (setEmbedding (X := TopCat.of Window.{u}) {z | ‖windowVal z‖ ∈ Ioo (8 : ℝ) 10}) = 0) :
    let A := handledSurface (range f) c
    let U : Set A := p ⁻¹' (f ⁻¹' (c.symm '' closedBall 0 8)ᶜ)
    let V : Set A := p ⁻¹' (f ⁻¹' (c.symm '' ball 0 10))
    Nonempty (IntegralHomology V 1 ≃ₗ[ℤ] (ℤ × ℤ)) ∧
      IsZero (IntegralHomology V 2) ∧
      (integralHomologyFunctor 1).map
        (setInclusion (X := TopCat.of A) (inter_subset_right : U ∩ V ⊆ V)) = 0 := by
  intro A U V
  have hsub : closedBall (0 : HandleModel) 8 ⊆ ball 0 10 :=
    closedBall_subset_ball (by norm_num)
  let e : V ≃ₜ Window.{u} :=
    (handledWindowHomeomorph f c hflat hc (p := p) (hpP.mono_right (image_mono hsub)) hp).trans
      Homeomorph.ulift.symm
  let B : Set (Window.{u}) := {z | ‖windowVal z‖ ∈ Ioo (8 : ℝ) 10}
  let H := integralHomologyFunctor 1
  let q := TopCat.ofHom ⟨e,e.continuous⟩
  let v : TopCat.of (U ∩ V : Set A) ⟶ TopCat.of V :=
    setInclusion (X := TopCat.of A) inter_subset_right
  obtain ⟨⟨e₁⟩,e₂⟩ := hwindow
  refine ⟨⟨(homologyEquiv e.toHomotopyEquiv 1).trans e₁⟩,
    positiveHomology_of_homotopy e.toHomotopyEquiv e₂,?_⟩
  have hmaps : MapsTo (fun z : (U ∩ V : Set A) => e (v z)) univ B := by
    intro z _
    let w := e (v z)
    let a := windowVal w
    have he : a = c z.val.val := rfl
    have hBall : a ∈ ball (0 : HandleModel) 10 := by
      rcases w.down.property with h | h
      · exact h.1.1
      · exact ball_subset_ball (by norm_num) (handlePatch_subset_cube h)
    have hsource : z.val.val ∈ c.source := by
      have h := (handleWindow_preimage f c A (handleDeleted c) (c.symm '' bendPatch) rfl p
        (image_mono (handlePatch_subset_cube.trans (ball_subset_ball (by norm_num))))
        (hpP.mono_right (image_mono hsub)) hp)
      obtain ⟨b,hb,hbz⟩ := (show z.val ∈ (Subtype.val : A → M) ⁻¹' (c.symm '' ball 0 10) from h ▸ z.property.2)
      exact hbz ▸ c.map_target (hc (closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hb)))
    have hs : c.symm a = z.val.val := (congrArg c.symm he).trans (c.left_inv hsource)
    have hn : a ∉ closedBall (0 : HandleModel) 8 := by
      intro ha
      have hU : f (p z.val) ∉ c.symm '' closedBall 0 8 := z.property.1
      rcases z.val.property with hz | hz
      · exact hU ⟨a,ha,hs.trans (hp hz)⟩
      · exact hU (hpP hz)
    change ‖a‖ ∈ Ioo (8:ℝ) 10
    rw [mem_ball,dist_zero_right] at hBall
    rw [mem_closedBall,dist_zero_right,not_le] at hn
    exact ⟨hn,hBall⟩
  let s : TopCat.of (U ∩ V : Set A) ⟶ TopCat.of B :=
    TopCat.ofHom ⟨fun z => ⟨e (v z), hmaps (mem_univ z)⟩,
      (e.continuous.comp v.hom.continuous).subtype_mk _⟩
  have he : v ≫ q = s ≫ setEmbedding (X := TopCat.of Window.{u}) B := rfl
  change H.map (setEmbedding (X := TopCat.of Window.{u}) B) = 0 at hboundary
  have he' : H.map v ≫ H.map q = 0 := by
    rw [← H.map_comp,he,H.map_comp,hboundary,comp_zero]
  haveI : IsIso (H.map q) := homology_iso_of_equiv e.toHomotopyEquiv 1
  exact (cancel_mono (H.map q)).1 (by rw [he',zero_comp])

end LocalHandleHomology

private theorem constructHandleInBall {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanModel 3) M]
    [IsManifold (model 3) ∞ M] {g : ℕ} (F : EmbeddedSurface M g) (x : F.S)
    (e : OpenPartialHomeomorph M (EuclideanModel 3))
    (L : (EuclideanModel 2 × ℝ) ≃L[ℝ] EuclideanModel 3) (r : ℝ)
    (he : e ∈ IsManifold.maximalAtlas (model 3) ∞ M)
    (hx : F.embedding x ∈ e.source) (hr : 0 < r)
    (hB : Metric.ball (e (F.embedding x)) r ⊆ e.target)
    (hplane : ∀ y ∈ Metric.ball (e (F.embedding x)) r,
      e.symm y ∈ range F.embedding ↔ (L.symm y).2 = 0) :
    letI := F.topology
    ∃ G : EmbeddedSurface M (g + 1),
      letI := G.topology
      ∃ (p : C(G.S, F.S)) (K : Set G.S), IsClosed K ∧
        MapsTo G.embedding K (e.source ∩ e ⁻¹' Metric.ball (e (F.embedding x)) r) ∧
        MapsTo (F.embedding ∘ p) K (e.source ∩ e ⁻¹' Metric.ball (e (F.embedding x)) r) ∧
        EqOn G.embedding (F.embedding ∘ p) Kᶜ ∧
        ((integralHomologyFunctor 2).map (TopCat.ofHom p)) (G.orientation 1) =
          F.orientation 1 := by

  classical
  letI := F.topology
  letI := F.charts
  letI := F.compact
  letI := F.connected
  let y₀ := e (F.embedding x)
  let B := ball y₀ r
  let J := handleLinear L
  have h₀ : (L.symm y₀).2 = 0 := by
    apply (hplane y₀ (mem_ball_self hr)).mp
    rw [e.left_inv hx]
    exact mem_range_self x
  obtain ⟨a, ha, hafit⟩ := fitCompactIntoBall J (closedBall (0 : HandleModel) 12)
    (isCompact_closedBall _ _) y₀ hr
  let T : HandleModel → EuclideanModel 3 := fun z => y₀ + a • J z
  let e' := handleShrunkChart e y₀ r a ha.ne'
  let c := handleCoords e' J
  let R := range F.embedding
  let P := T '' bendPatch
  let D := handleDeleted c
  let A := handledSurface R c
  have htarget (z : HandleModel) : z ∈ c.target ↔ T z ∈ e.target ∩ B :=
    handleShrunkCoords_target e L y₀ r a ha.ne' z
  have hc12 : closedBall (0 : HandleModel) 12 ⊆ c.target :=
    fun z hz => (htarget z).mpr ⟨hB (hafit hz), hafit hz⟩
  have hc8 : closedBall (0 : HandleModel) 8 ⊆ c.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hc12
  have hP12 : bendPatch ⊆ closedBall (0 : HandleModel) 12 :=
    handlePatch_subset_cube.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num)))
  have hce (z : HandleModel) : c.symm z = e.symm (T z) := rfl
  have hflat (z : HandleModel) (hz : z ∈ c.target) :
      c.symm z ∈ R ↔ z.2.2 = 0 := by
    rw [hce, hplane _ ((htarget z).mp hz).2]
    change (L.symm (y₀ + a • handleLinear L z)).2 = 0 ↔ _
    rw [handle_heights L h₀, mul_eq_zero]
    simp [ha.ne']
  have hP : IsCompact P := bendPatch_compact.image
    (continuous_const.add (J.continuous.const_smul a))
  have hPB : P ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩
    exact hafit (hP12 hz)
  have hproj : MapsTo (fun y => L ((L.symm y).1, 0)) P B := by
    rintro _ ⟨z, hz, rfl⟩
    change L ((L.symm (y₀ + a • handleLinear L z)).1, 0) ∈ B
    rw [handle_affine_projection L h₀]
    exact hafit (flattenHandle_closedBall (hP12 hz))
  have hpimg : e.symm '' P = c.symm '' bendPatch := by
    rw [image_image]
    rfl
  have hAe : (R \ D) ∪ e.symm '' P = A := by
    rw [hpimg]
    rfl
  have hD : IsOpen D := c.isOpen_inter_preimage (handleHoles_open 2)
  let K : Set A := Subtype.val ⁻¹' (c.symm '' bendPatch)
  have hcdata : IsCompact A ∧ IsClosed K ∧ ∃ p : C(A, F.S),
      MapsTo Subtype.val K (e.source ∩ e ⁻¹' B) ∧
      MapsTo (F.embedding ∘ p) K (e.source ∩ e ⁻¹' B) ∧
      EqOn Subtype.val (F.embedding ∘ p) (Subtype.val ⁻¹' (R \ D)) ∧
      EqOn (F.embedding ∘ p) (fun z => e.symm (L ((L.symm (e z.val)).1, 0))) K := by
    let C (Q : Set M) : Prop :=
      let A' := (R \ D) ∪ Q
      let K' : Set A' := Subtype.val ⁻¹' Q
      IsCompact A' ∧ IsClosed K' ∧ ∃ p : C(A', F.S),
        MapsTo Subtype.val K' (e.source ∩ e ⁻¹' B) ∧
        MapsTo (F.embedding ∘ p) K' (e.source ∩ e ⁻¹' B) ∧
        EqOn Subtype.val (F.embedding ∘ p) (Subtype.val ⁻¹' (R \ D)) ∧
        EqOn (F.embedding ∘ p) (fun z => e.symm (L ((L.symm (e z.val)).1, 0))) K'
    have hC : C (e.symm '' P) :=
      flatReplacementCollapse F e L B P D hB hP hPB hD hproj hplane
    change C (c.symm '' bendPatch)
    exact hpimg ▸ hC
  obtain ⟨hAc, hK', p', h₁, h₂, h₃, hp₄⟩ := hcdata
  have hRc : _root_.IsConnected R :=
    isConnected_range F.smoothEmbedding.contMDiff.continuous
  have hR : IsCompact R := isCompact_range F.smoothEmbedding.contMDiff.continuous
  have hConn := handledSurface_connected R c hR hRc hc8 hflat
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp hAc
  haveI : ConnectedSpace A := isConnected_iff_connectedSpace.mp hConn
  have hcharts : ∀ z : A, ∃ d : PlaneSurfaceChart A, z.val ∈ d.ambient.source :=
    handledSurface_charts F e' J L (handleLinear_height L)
      (handleShrunkChart_maximal e he y₀ r a ha.ne') hc8 hflat
  choose d hd using hcharts
  letI := planeSurfaceCharts d hd
  letI := planeSurfaceManifold d hd
  let j := planeSurfaceEmbedding d hd
  have htop : HasGenus A (g + 1) ∧
      IsIso ((integralHomologyFunctor 2).map (TopCat.ofHom p')) := by
    let D₀ := R ∩ D
    let P₀ := c.symm '' bendPatch
    let I := c.symm '' closedBall 0 8
    let O := c.symm '' ball 0 10
    let U' := F.embedding ⁻¹' Iᶜ
    let V' := F.embedding ⁻¹' O
    let U := p' ⁻¹' U'
    let V := p' ⁻¹' V'
    have hA₀ : A = (R \ D₀) ∪ P₀ := by
      change (R \ D) ∪ P₀ = (R \ (R ∩ D)) ∪ P₀
      ext z
      simp only [mem_union, mem_diff, mem_inter_iff]
      tauto
    have hD₀ : D₀ ⊆ I := by
      intro z hz
      have hz' : z ∈ c.source := hz.2.1
      have hr' := (hflat (c z) (c.map_source hz')).mp ((c.left_inv hz').symm ▸ hz.1)
      have hb' : c z ∈ handleClosedDisks 2 :=
        ⟨hr', hz.2.2.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)⟩
      exact ⟨c z, handleClosedDisks_subset_cube (by norm_num) hb', c.left_inv hz'⟩
    have hp8 : bendPatch ⊆ closedBall (0 : HandleModel) 8 :=
      handlePatch_subset_cube.trans ball_subset_closedBall
    have hP₀ : P₀ ⊆ I := image_mono hp8
    have hpI : MapsTo (F.embedding ∘ p') K I := by
      intro z hz
      have heq := hp₄ hz
      obtain ⟨w, hw, hwz⟩ := hz
      have hwt : T w ∈ B := hafit (hP12 hw)
      have hwz' : e.symm (T w) = z.val := (hce w).symm.trans hwz
      have hwcoord : e z.val = T w := hwz' ▸ e.right_inv (hB hwt)
      refine ⟨flattenHandle w, flattenHandle_closedBall (hp8 hw), ?_⟩
      change F.embedding (p' z) = e.symm (L ((L.symm (e z.val)).1, 0)) at heq
      rw [hwcoord] at heq
      change F.embedding (p' z) = e.symm (L ((L.symm (y₀ + a • handleLinear L w)).1, 0)) at heq
      rw [handle_affine_projection L h₀] at heq
      exact (hce (flattenHandle w)).trans heq.symm
    have hpOld : EqOn Subtype.val (F.embedding ∘ p') (Subtype.val ⁻¹' (R \ D₀)) :=
      fun z hz => h₃ ⟨hz.1, fun hd => hz.2 ⟨hz.1, hd⟩⟩
    obtain ⟨mfU, mfV, hU, hV, hUV, hU', hV', hUV', hI, hI', hC, hi, hu⟩ :=
      handleWindowCover F.smoothEmbedding.isEmbedding c hflat hc12 hA₀ p' hD₀ hP₀ hpI hpOld
    letI : PathConnectedSpace (U ∩ V : Set A) := hI
    letI : PathConnectedSpace (U' ∩ V' : Set F.S) := hI'
    letI : ContractibleSpace V' := hC
    have hlocal : Nonempty (IntegralHomology V 1 ≃ₗ[ℤ] (ℤ × ℤ)) ∧
        IsZero (IntegralHomology V 2) ∧
        (integralHomologyFunctor 1).map
          (setInclusion (X := TopCat.of A) (inter_subset_right : U ∩ V ⊆ V)) = 0 := 
      handledWindowHomology_of_model F.embedding c hflat hc12 p' hpI h₃ windowHomology windowBoundary_zero
    obtain ⟨⟨hV₁⟩, hV₂, hCV⟩ := hlocal
    exact handleCoverHomology (TopCat.ofHom p') g hU hV hUV hU' hV' hUV' mfU mfV
      hi hu hV₁ hV₂ hCV F.genus
  letI := htop.2
  let o := F.orientation.trans (asIso ((integralHomologyFunctor 2).map
    (TopCat.ofHom p'))).toLinearEquiv.symm
  let G : EmbeddedSurface M (g + 1) :=
    { S := A
      topology := inferInstance
      hausdorff := inferInstance
      countable := inferInstance
      charts := inferInstance
      smooth := inferInstance
      compact := inferInstance
      connected := inferInstance
      genus := htop.1
      orientation := o
      embedding := Subtype.val
      smoothEmbedding := j }
  refine ⟨G, p', K, hK', h₁, h₂, ?_, ?_⟩
  · intro z hz
    exact h₃ (z.property.resolve_right hz)
  · exact (asIso ((integralHomologyFunctor 2).map
      (TopCat.ofHom p'))).toLinearEquiv.apply_symm_apply (F.orientation 1)

private theorem addHandle {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanModel 3) M]
    [IsManifold (model 3) ∞ M] {g : ℕ} (F : EmbeddedSurface M g) :
    ∃ G : EmbeddedSurface M (g + 1), G.homologyClass = F.homologyClass := by
  letI := F.topology
  letI := F.charts
  letI := F.connected
  obtain ⟨x⟩ : Nonempty F.S := inferInstance
  obtain ⟨e, L, r, he, hx, hr, hB, hplane⟩ :=
    embedded_plane_in_ball F.smoothEmbedding x
  obtain ⟨G, p, K, hK, hj, hp, heq, hdegree⟩ :=
    constructHandleInBall F x e L r he hx hr hB hplane
  letI := G.topology
  letI := G.charts
  let B := Metric.ball (e (F.embedding x)) r
  let V := e.source ∩ e ⁻¹' B
  let f : C(F.S, M) := ⟨F.embedding, F.smoothEmbedding.contMDiff.continuous⟩
  let j : C(G.S, M) := ⟨G.embedding, G.smoothEmbedding.contMDiff.continuous⟩
  let U := j ⁻¹' V ∩ (f.comp p) ⁻¹' V
  have hV : IsOpen V := e.isOpen_inter_preimage Metric.isOpen_ball
  have hU : IsOpen U := (hV.preimage j.continuous).inter (hV.preimage (f.comp p).continuous)
  have hh : ContinuousMap.Homotopic j (f.comp p) :=
    homotopic_of_local_change j (f.comp p) e hK hU (fun _ h => ⟨hj h, hp h⟩)
      (convex_ball _ _) hB (fun _ h => h.1.1) (fun _ h => h.2.1)
      (fun _ h => h.1.2) (fun _ h => h.2.2) heq
  refine ⟨G, ?_⟩
  change ((integralHomologyFunctor 2).map (TopCat.ofHom j)) (G.orientation 1) =
    ((integralHomologyFunctor 2).map (TopCat.ofHom f)) (F.orientation 1)
  rw [homology_map_eq_of_homotopic j (f.comp p) hh 2]
  have hcomp : TopCat.ofHom (f.comp p) = TopCat.ofHom p ≫ TopCat.ofHom f := rfl
  rw [hcomp, Functor.map_comp]
  change ((integralHomologyFunctor 2).map (TopCat.ofHom f))
    (((integralHomologyFunctor 2).map (TopCat.ofHom p)) (G.orientation 1)) = _
  rw [hdegree]

private theorem iterateHandles {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanModel 3) M]
    [IsManifold (model 3) ∞ M] {g : ℕ} (F : EmbeddedSurface M g) (k : ℕ) :
    ∃ G : EmbeddedSurface M (g + k), G.homologyClass = F.homologyClass := by
  induction k with
  | zero => exact ⟨F, rfl⟩
  | succ k ih =>
    obtain ⟨G, hG⟩ := ih
    obtain ⟨H, hH⟩ := addHandle G
    exact ⟨H, hH.trans hG⟩

private theorem seedSphereHomology :
    HasGenus (LiftSphere.{u} 2) 0 ∧ Nonempty (ℤ ≃ₗ[ℤ] IntegralHomology (LiftSphere.{u} 2) 2) := by
  obtain ⟨U, V, hU, hV, hUV, hcU, hcV, ⟨e⟩⟩ := lifted_sphere_open_cover.{u} 1
  obtain ⟨⟨h₁⟩, ⟨h₂⟩⟩ := contractibleCoverHomology U V hU hV hUV hcU hcV
  letI : PathConnectedSpace (LiftSphere.{u} 1) := liftedOneSpherePathConnected
  have e₀ := zerothHomotopyEquiv e
  letI : PathConnectedSpace (U ∩ V : Set (LiftSphere.{u} 2)) :=
    pathConnectedSpace_iff_zerothHomotopy.mpr
      ⟨Nonempty.map e₀.symm inferInstance, ⟨fun a b => e₀.injective (Subsingleton.elim _ _)⟩⟩
  letI : Subsingleton (ReducedZero (U ∩ V : Set (LiftSphere.{u} 2))) :=
    reducedZero_subsingleton _
  constructor
  · letI : Subsingleton (IntegralHomology (LiftSphere.{u} 2) 1) :=
      ⟨fun a b => h₁.injective (Subsingleton.elim _ _)⟩
    haveI : Subsingleton (Fin (2 * 0) → ℤ) := ⟨fun a b => funext fun i => Fin.elim0 i⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · obtain ⟨A, B, hA, hB, hAB, hcA, hcB, ⟨e'⟩⟩ := lifted_sphere_open_cover.{u} 0
    obtain ⟨⟨k⟩, _⟩ := contractibleCoverHomology A B hA hB hAB hcA hcB
    obtain ⟨l⟩ := reducedZero_of_two_components (A ∩ B : Set (LiftSphere.{u} 1))
      ((zerothHomotopyEquiv e').trans zeroSphereComponents)
    exact ⟨(h₂.trans ((homologyEquiv e 1).trans (k.trans l))).symm⟩

private theorem seed :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : ChartedSpace (EuclideanModel 3) M)
      (_ : IsManifold (model 3) ∞ M) (_ : CompactSpace M),
      SmoothOrientable 3 M ∧ ∃ g : ℕ,
        ∃ F : EmbeddedSurface M g, F.homologyClass ≠ 0 := by
  letI : SecondCountableTopology SeedSurface.{u} :=
    Homeomorph.ulift.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology SeedAmbient.{u} :=
    Homeomorph.ulift.isEmbedding.secondCountableTopology
  obtain ⟨hg, ⟨o⟩⟩ := seedSphereHomology.{u}
  let F : EmbeddedSurface SeedAmbient.{u} 0 :=
    { S := SeedSurface.{u}
      topology := inferInstance
      hausdorff := inferInstance
      countable := inferInstance
      charts := inferInstance
      smooth := inferInstance
      compact := inferInstance
      connected := inferInstance
      genus := hg
      orientation := o
      embedding := seedSlice
      smoothEmbedding := seedSlice_smooth }
  refine ⟨SeedAmbient.{u}, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, seedAmbient_orientable, 0, F, ?_⟩
  exact class_ne_zero_of_retraction
    (TopCat.ofHom ⟨seedSlice, seedSlice_embedding.continuous⟩)
    (TopCat.ofHom ⟨seedProjection, seedProjection_continuous⟩) (by ext x; rfl) o

end OMA.Mo431055

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431055.main) := by
  intro proposed
  obtain ⟨M, _, _, _, _, _, _, hOrientable, g, F, hn⟩ := OMA.Mo431055.seed
  obtain ⟨g₀, hBound⟩ := proposed M hOrientable
  obtain ⟨G, hG⟩ := OMA.Mo431055.iterateHandles F g₀
  letI := G.topology
  letI := G.hausdorff
  letI := G.countable
  letI := G.charts
  letI := G.smooth
  letI := G.compact
  letI := G.connected
  apply hn
  refine hG.symm.trans ?_
  exact hBound G.S (g + g₀) (Nat.le_add_left _ _) G.genus
    G.orientation G.embedding G.smoothEmbedding
