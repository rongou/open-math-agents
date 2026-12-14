import OMAStatements.S_mo_18566

namespace OMA.S_mo_18566.Proof

open Filter Topology Set
open scoped BigOperators

section BasicSmoothFun

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : TopologicalSpace.Opens V} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma SmoothFun.ext {f g : SmoothFun U E} (h : ∀ x : U, f x = g x) : f = g := by
  cases f; cases g
  exact (SmoothFun.mk.injEq _ _ _ _).mpr (funext h)

omit [NormedSpace ℝ V] [NormedSpace ℂ E] in
lemma extendZero_of_mem {f : U → E} {x : V} (hx : x ∈ (U : Set V)) :
    extendZero (U : Set V) f x = f ⟨x, hx⟩ := by
  simp [extendZero, hx]

omit [NormedSpace ℝ V] [NormedSpace ℂ E] in
lemma extendZero_of_not_mem {f : U → E} {x : V} (hx : x ∉ (U : Set V)) :
    extendZero (U : Set V) f x = 0 := by
  simp [extendZero, hx]

lemma extendZero_zero :
    extendZero (U : Set V) (0 : SmoothFun U E).toFun = 0 := by
  ext x
  by_cases hx : x ∈ (U : Set V)
  · simp [extendZero, hx]; rfl
  · simp [extendZero, hx]

lemma extendZero_add (f g : SmoothFun U E) :
    extendZero (U : Set V) (f + g).toFun =
      extendZero (U : Set V) f.toFun + extendZero (U : Set V) g.toFun := by
  ext x
  by_cases hx : x ∈ (U : Set V)
  · simp [extendZero, hx]; rfl
  · simp [extendZero, hx]

lemma extendZero_sub (f g : SmoothFun U E) :
    extendZero (U : Set V) (f - g).toFun =
      extendZero (U : Set V) f.toFun - extendZero (U : Set V) g.toFun := by
  ext x
  by_cases hx : x ∈ (U : Set V)
  · simp [extendZero, hx]; rfl
  · simp [extendZero, hx]

lemma extendZero_smul (c : ℂ) (f : SmoothFun U E) :
    extendZero (U : Set V) (c • f).toFun = c • extendZero (U : Set V) f.toFun := by
  ext x
  by_cases hx : x ∈ (U : Set V)
  · simp [extendZero, hx]; rfl
  · simp [extendZero, hx]

lemma withSeminorms_smoothSeminormFamily (U : TopologicalSpace.Opens V) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] :
    WithSeminorms (smoothSeminormFamily U E) :=
  ⟨rfl⟩

lemma smoothSeminorm_bddAbove (K : CompactIn U) (k : ℕ) (f : SmoothFun U E) :
    BddAbove (Set.range fun x : K.1 =>
      ‖iteratedFDeriv ℝ k (extendZero (U : Set V) f.toFun) x.1‖) := by
  have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ k (extendZero (U : Set V) f.toFun) x‖) K.1 :=
    fun x hx => ((f.contDiffOn.contDiffAt (U.isOpen.mem_nhds (K.2.2 hx))).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).norm.continuousWithinAt
  rcases (K.2.1.image_of_continuousOn hc).bddAbove with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hM ⟨x.1, x.2, rfl⟩

lemma norm_iteratedFDeriv_le_smoothSeminorm (K : CompactIn U) (k : ℕ) (f : SmoothFun U E)
    {x : V} (hx : x ∈ K.1) :
    ‖iteratedFDeriv ℝ k (extendZero (U : Set V) f.toFun) x‖ ≤ smoothSeminorm U E K k f :=
  le_ciSup (smoothSeminorm_bddAbove K k f) ⟨x, hx⟩

lemma smoothSeminorm_le_of_forall (K : CompactIn U) (k : ℕ) (f : SmoothFun U E) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x ∈ K.1, ‖iteratedFDeriv ℝ k (extendZero (U : Set V) f.toFun) x‖ ≤ C) :
    smoothSeminorm U E K k f ≤ C :=
  Real.iSup_le (fun x => hf x.1 x.2) hC

lemma smoothSeminorm_mono {K₁ K₂ : CompactIn U} (hK : K₁.1 ⊆ K₂.1) (k : ℕ) (f : SmoothFun U E) :
    smoothSeminorm U E K₁ k f ≤ smoothSeminorm U E K₂ k f :=
  smoothSeminorm_le_of_forall K₁ k f (apply_nonneg _ _) fun _ hx =>
    norm_iteratedFDeriv_le_smoothSeminorm K₂ k f (hK hx)

lemma norm_apply_le_smoothSeminorm_zero (K : CompactIn U) (f : SmoothFun U E)
    {x : V} (hx : x ∈ K.1) :
    ‖f ⟨x, K.2.2 hx⟩‖ ≤ smoothSeminorm U E K 0 f := by
  have h := norm_iteratedFDeriv_le_smoothSeminorm K 0 f hx
  rwa [norm_iteratedFDeriv_zero, extendZero_of_mem (K.2.2 hx)] at h

lemma smoothSeminorm_eq_zero_of_eventuallyEq {K : CompactIn U} (k : ℕ) (f : SmoothFun U E)
    (h : ∀ x ∈ K.1, extendZero (U : Set V) f.toFun =ᶠ[𝓝 x] 0) :
    smoothSeminorm U E K k f = 0 := by
  refine le_antisymm (smoothSeminorm_le_of_forall K k f le_rfl fun x hx => ?_) (apply_nonneg _ _)
  rw [(h x hx).iteratedFDeriv ℝ k |>.eq_of_nhds]
  simp

lemma smoothSeminorm_pureTensor_le (K : CompactIn U) (k : ℕ) (φ : SmoothFun U ℂ) (e : E) :
    smoothSeminorm U E K k (pureTensor U φ e) ≤ smoothSeminorm U ℂ K k φ * ‖e‖ := by
  refine smoothSeminorm_le_of_forall K k _ (mul_nonneg (apply_nonneg _ _) (norm_nonneg _))
    fun x hx => ?_
  let L : ℂ →L[ℝ] E := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e).restrictScalars ℝ
  have hEq : extendZero (U : Set V) (pureTensor U φ e).toFun =ᶠ[𝓝 x]
      fun y => L (extendZero (U : Set V) φ.toFun y) := by
    filter_upwards [U.isOpen.mem_nhds (K.2.2 hx)] with y hy
    simp [extendZero, hy, pureTensor, L]
  rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds]
  have hφ : ContDiffAt ℝ (k : WithTop ℕ∞) (extendZero (U : Set V) φ.toFun) x :=
    (φ.contDiffOn.contDiffAt (U.isOpen.mem_nhds (K.2.2 hx))).of_le (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ k (L ∘ extendZero (U : Set V) φ.toFun) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left hφ le_rfl]
  have hL : ‖L‖ ≤ ‖e‖ := by
    refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg e) fun c => ?_
    simp [L, norm_smul, mul_comm]
  calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (extendZero (U : Set V) φ.toFun) x)‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (extendZero (U : Set V) φ.toFun) x‖ :=
        L.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖e‖ * smoothSeminorm U ℂ K k φ :=
        mul_le_mul hL (norm_iteratedFDeriv_le_smoothSeminorm K k φ hx) (norm_nonneg _) (norm_nonneg _)
    _ = smoothSeminorm U ℂ K k φ * ‖e‖ := mul_comm _ _

lemma continuous_pureTensor_left (e : E) : Continuous (fun φ : SmoothFun U ℂ => pureTensor U φ e) := by
  let L : SmoothFun U ℂ →ₗ[ℂ] SmoothFun U E :=
    { toFun := fun φ => pureTensor U φ e
      map_add' := fun φ₁ φ₂ => SmoothFun.ext fun x => add_smul _ _ _
      map_smul' := fun c φ => SmoothFun.ext fun x => mul_smul _ _ _ }
  change Continuous L
  refine (withSeminorms_smoothSeminormFamily U ℂ).continuous_of_isBounded
    (withSeminorms_smoothSeminormFamily U E) L fun ⟨K, k⟩ => ?_
  refine ⟨{(K, k)}, ⟨‖e‖, norm_nonneg e⟩, ?_⟩
  intro φ
  simp only [Seminorm.comp_apply, Finset.sup_singleton, smoothSeminormFamily]
  change smoothSeminorm U E K k (pureTensor U φ e) ≤ ‖e‖ * smoothSeminorm U ℂ K k φ
  simpa [mul_comm] using smoothSeminorm_pureTensor_le K k φ e

lemma continuous_pureTensor_right (φ : SmoothFun U ℂ) :
    Continuous (fun e : E => pureTensor U φ e) := by
  let L : E →ₗ[ℂ] SmoothFun U E :=
    { toFun := fun e => pureTensor U φ e
      map_add' := fun e₁ e₂ => SmoothFun.ext fun x => smul_add _ _ _
      map_smul' := fun c e => SmoothFun.ext fun x => smul_comm _ _ _ }
  change Continuous L
  refine (norm_withSeminorms ℂ E).continuous_of_isBounded
    (withSeminorms_smoothSeminormFamily U E) L fun ⟨K, k⟩ => ?_
  refine ⟨{0}, ⟨smoothSeminorm U ℂ K k φ, apply_nonneg _ _⟩, ?_⟩
  intro e
  simp only [Seminorm.comp_apply, Finset.sup_singleton, smoothSeminormFamily]
  change smoothSeminorm U E K k (pureTensor U φ e) ≤ smoothSeminorm U ℂ K k φ * ‖e‖
  exact smoothSeminorm_pureTensor_le K k φ e

end BasicSmoothFun

section FrechetBaire

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable (U : TopologicalSpace.Opens V) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A countable compact exhaustion of an open set `U ⊆ V`. -/
noncomputable def opensExhaustion (U : TopologicalSpace.Opens V) : ℕ → CompactIn U :=
  letI : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let K := CompactExhaustion.choice U
  fun m => ⟨Subtype.val '' (K m), (K.isCompact m).image continuous_subtype_val,
    by rintro _ ⟨x, _, rfl⟩; exact x.2⟩

lemma subset_opensExhaustion (U : TopologicalSpace.Opens V) (K : CompactIn U) :
    ∃ m : ℕ, K.1 ⊆ (opensExhaustion U m).1 := by
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let Ke := CompactExhaustion.choice U
  let K' : Set U := Subtype.val ⁻¹' K.1
  have hK' : IsCompact K' := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' K' = K.1 := by
      ext x
      simp only [K', Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨K.2.2 hx, hx⟩⟩
    exact himg ▸ K.2.1
  have hcov : K' ⊆ ⋃ m : ℕ, interior (Ke (m + 1)) := by
    intro x _
    rcases Set.mem_iUnion.mp (Ke.iUnion_eq.symm ▸ Set.mem_univ x) with ⟨m, hm⟩
    exact Set.mem_iUnion.mpr ⟨m, Ke.subset_interior_succ m hm⟩
  rcases hK'.elim_finite_subcover (fun m => interior (Ke (m + 1))) (fun _ => isOpen_interior) hcov with
    ⟨t, ht⟩
  refine ⟨t.sup (· + 1), fun x hx => ?_⟩
  have hx' : (⟨x, K.2.2 hx⟩ : U) ∈ K' := hx
  rcases Set.mem_iUnion₂.mp (ht hx') with ⟨j, hj, hxj⟩
  have hle : j + 1 ≤ t.sup (· + 1) := Finset.le_sup (f := (· + 1)) hj
  exact ⟨⟨x, K.2.2 hx⟩, Ke.subset hle (interior_subset hxj), rfl⟩

/-- Countable seminorm family generating the topology on `SmoothFun U E`. -/
noncomputable def countableSmoothSeminorms (U : TopologicalSpace.Opens V) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] :
    SeminormFamily ℂ (SmoothFun U E) (ℕ × ℕ) :=
  fun p => smoothSeminorm U E (opensExhaustion U p.1) p.2

lemma withSeminorms_countableSmoothSeminorms :
    WithSeminorms (countableSmoothSeminorms U E) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp (withSeminorms_smoothSeminormFamily U E)]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨m, k⟩ => ?_
    exact iInf_le _ (opensExhaustion U m, k)
  · refine le_iInf fun ⟨K, k⟩ => ?_
    obtain ⟨m, hm⟩ := subset_opensExhaustion U K
    refine (iInf_le _ (m, k)).trans ?_
    intro s hs
    rcases mem_comap.mp hs with ⟨t, ht, hts⟩
    rcases Metric.mem_nhds_iff.mp ht with ⟨ε, hε, hball⟩
    refine mem_comap.mpr ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, ?_⟩
    intro f hf
    apply hts
    apply hball
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (apply_nonneg _ _)] at hf ⊢
    exact (smoothSeminorm_mono hm k f).trans_lt hf

lemma isCountablyGenerated_uniformity_smoothFun :
    (uniformity (SmoothFun U E)).IsCountablyGenerated := by
  have h0 : (𝓝 (0 : SmoothFun U E)).IsCountablyGenerated := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp
      (withSeminorms_countableSmoothSeminorms U E)]
    infer_instance
  rw [uniformity_eq_comap_nhds_zero]
  infer_instance

lemma completeSpace_smoothFun [CompleteSpace E] : CompleteSpace (SmoothFun U E) := by
  have : (uniformity (SmoothFun U E)).IsCountablyGenerated :=
    isCountablyGenerated_uniformity_smoothFun U E
  refine UniformSpace.complete_of_cauchySeq_tendsto fun f hf => ?_
  have hCauchy : ∀ (K : CompactIn U) (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, smoothSeminorm U E K k (f m - f n) < ε := by
    intro K k ε hε
    have hmem : { p : SmoothFun U E × SmoothFun U E | smoothSeminorm U E K k (p.2 - p.1) < ε } ∈
        uniformity (SmoothFun U E) := by
      rw [uniformity_eq_comap_nhds_zero]
      refine mem_comap.mpr ⟨(smoothSeminormFamily U E (K, k)).ball 0 ε, ?_, ?_⟩
      · exact (withSeminorms_smoothSeminormFamily U E).hasBasis_zero_ball.mem_iff.mpr
          ⟨({(K, k)}, ε), hε, by simp [smoothSeminormFamily]⟩
      · intro p hp
        simpa [Seminorm.mem_ball_zero, smoothSeminormFamily] using hp
    rcases cauchySeq_iff.mp hf _ hmem with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN n hn m hm
    simpa [sub_eq_add_neg] using this
  -- Pointwise Cauchy and limit for each derivative order k
  have hptCauchy : ∀ (k : ℕ) (x : U),
      CauchySeq fun m => iteratedFDeriv ℝ k (extendZero (U : Set V) (f m).toFun) x.1 := by
    intro k x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let K : CompactIn U := ⟨{x.1}, isCompact_singleton, Set.singleton_subset_iff.mpr x.2⟩
    rcases hCauchy K k ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hfm : ContDiffAt ℝ (k : WithTop ℕ∞) (extendZero (U : Set V) (f m).toFun) x.1 :=
      ((f m).contDiffOn.contDiffAt (U.isOpen.mem_nhds x.2)).of_le (by exact_mod_cast le_top)
    have hfn : ContDiffAt ℝ (k : WithTop ℕ∞) (extendZero (U : Set V) (f n).toFun) x.1 :=
      ((f n).contDiffOn.contDiffAt (U.isOpen.mem_nhds x.2)).of_le (by exact_mod_cast le_top)
    have hsub : iteratedFDeriv ℝ k (extendZero (U : Set V) (f m - f n).toFun) x.1 =
        iteratedFDeriv ℝ k (extendZero (U : Set V) (f m).toFun) x.1 -
        iteratedFDeriv ℝ k (extendZero (U : Set V) (f n).toFun) x.1 := by
      rw [extendZero_sub, iteratedFDeriv_sub_apply hfm hfn]
    rw [← hsub]
    exact (norm_iteratedFDeriv_le_smoothSeminorm K k (f m - f n) (Set.mem_singleton x.1)).trans_lt
      (hN m hm n hn)
  -- Choose pointwise limits g k x for x ∈ U (and 0 outside U)
  let g : ∀ (k : ℕ), V → ContinuousMultilinearMap ℝ (fun _ : Fin k => V) E := fun k x =>
    open Classical in
    if hx : x ∈ (U : Set V) then
      Classical.choose (cauchySeq_tendsto_of_complete (hptCauchy k ⟨x, hx⟩))
    else 0
  have hg_tendsto : ∀ (k : ℕ) (x : V) (hx : x ∈ (U : Set V)),
      Tendsto (fun m => iteratedFDeriv ℝ k (extendZero (U : Set V) (f m).toFun) x) atTop (𝓝 (g k x)) := by
    intro k x hx
    simp only [g, dif_pos hx]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hptCauchy k ⟨x, hx⟩))
  -- Uniform convergence on every compact K ⊆ U
  have hg_unif : ∀ (k : ℕ) (K : CompactIn U),
      TendstoUniformlyOn (fun m => iteratedFDeriv ℝ k (extendZero (U : Set V) (f m).toFun))
        (g k) atTop K.1 := by
    intro k K
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases hCauchy K k (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun m hm x hx => ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hlim : Tendsto (fun n => ‖iteratedFDeriv ℝ k (extendZero (U : Set V) (f m).toFun) x -
        iteratedFDeriv ℝ k (extendZero (U : Set V) (f n).toFun) x‖) atTop
        (𝓝 ‖iteratedFDeriv ℝ k (extendZero (U : Set V) (f m).toFun) x - g k x‖) :=
      ((tendsto_const_nhds.sub (hg_tendsto k x (K.2.2 hx))).norm)
    have hle : ‖iteratedFDeriv ℝ k (extendZero (U : Set V) (f m).toFun) x - g k x‖ ≤ ε / 2 := by
      refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      have hfm : ContDiffAt ℝ (k : WithTop ℕ∞) (extendZero (U : Set V) (f m).toFun) x :=
        ((f m).contDiffOn.contDiffAt (U.isOpen.mem_nhds (K.2.2 hx))).of_le (by exact_mod_cast le_top)
      have hfn : ContDiffAt ℝ (k : WithTop ℕ∞) (extendZero (U : Set V) (f n).toFun) x :=
        ((f n).contDiffOn.contDiffAt (U.isOpen.mem_nhds (K.2.2 hx))).of_le (by exact_mod_cast le_top)
      have hsub : iteratedFDeriv ℝ k (extendZero (U : Set V) (f m - f n).toFun) x =
          iteratedFDeriv ℝ k (extendZero (U : Set V) (f m).toFun) x -
          iteratedFDeriv ℝ k (extendZero (U : Set V) (f n).toFun) x := by
        rw [extendZero_sub, iteratedFDeriv_sub_apply hfm hfn]
      rw [← hsub]
      exact ((norm_iteratedFDeriv_le_smoothSeminorm K k (f m - f n) hx).trans_lt (hN m hm n hn)).le
    linarith
  -- Locally uniform convergence on U
  have hg_locUnif : ∀ k : ℕ,
      TendstoLocallyUniformlyOn (fun m => iteratedFDeriv ℝ k (extendZero (U : Set V) (f m).toFun))
        (g k) atTop (U : Set V) := by
    intro k
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact U.isOpen]
    intro K hKU hKc
    exact hg_unif k ⟨K, hKc, hKU⟩
  -- Continuity of g k on U
  have hg_cont : ∀ k : ℕ, ContinuousOn (g k) (U : Set V) := by
    intro k
    refine (hg_locUnif k).continuousOn (Frequently.of_forall fun m => ?_)
    intro x hx
    exact ((f m).contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top) |>.continuousWithinAt
  -- HasFDerivAt for g k on U
  have hg_deriv : ∀ (k : ℕ) (x : V), x ∈ (U : Set V) →
      HasFDerivAt (g k)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => V) E) (g (k + 1) x)) x := by
    intro k x hx
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => V) E
    have hloc' : TendstoLocallyUniformlyOn
        (fun m y => e (iteratedFDeriv ℝ (k + 1) (extendZero (U : Set V) (f m).toFun) y))
        (fun y => e (g (k + 1) y)) atTop (U : Set V) :=
      e.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hg_locUnif (k + 1))
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn U.isOpen hloc'
      (fun m y hy => ?_) (fun y hy => hg_tendsto k y hy) hx
    have hfm : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (extendZero (U : Set V) (f m).toFun) y :=
      ((f m).contDiffOn.contDiffAt (U.isOpen.mem_nhds hy)).of_le (by exact_mod_cast le_top)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (extendZero (U : Set V) (f m).toFun)) y :=
      hfm.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    have hfderiv : fderiv ℝ (iteratedFDeriv ℝ k (extendZero (U : Set V) (f m).toFun)) y =
        e (iteratedFDeriv ℝ (k + 1) (extendZero (U : Set V) (f m).toFun) y) := by
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp [e]
    rw [← hfderiv]
    exact hd.hasFDerivAt
  -- Build the limit function limFun
  let limFun : U → E := fun x => continuousMultilinearCurryFin0 ℝ V E (g 0 x.1)
  have hlim_iter : ∀ (k : ℕ) (x : V), x ∈ (U : Set V) →
      iteratedFDeriv ℝ k (extendZero (U : Set V) limFun) x = g k x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      ext v
      simp [iteratedFDeriv_zero_apply, extendZero, hx, limFun, Subsingleton.elim ![] v]
    | succ k ih =>
      intro x hx
      have hderiv_lim :
          HasFDerivAt (iteratedFDeriv ℝ k (extendZero (U : Set V) limFun))
            ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => V) E) (g (k + 1) x)) x := by
        refine (hg_deriv k x hx).congr_of_eventuallyEq ?_
        filter_upwards [U.isOpen.mem_nhds hx] with y hy
        exact ih y hy
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp only [Function.comp_apply]
      rw [hderiv_lim.fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => V) E).symm_apply_apply _
  have hlim_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (extendZero (U : Set V) limFun) (U : Set V) := by
    rw [contDiffOn_iff_continuousOn_differentiableOn (U.isOpen.uniqueDiffOn)]
    constructor
    · intro m _
      refine (hg_cont m).congr fun y hy => ?_
      rw [iteratedFDerivWithin_of_isOpen m U.isOpen hy, hlim_iter m y hy]
    · intro m _ y hy
      have hhd : HasFDerivAt (iteratedFDerivWithin ℝ m (extendZero (U : Set V) limFun) (U : Set V))
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) E) (g (m + 1) y)) y := by
        refine (hg_deriv m y hy).congr_of_eventuallyEq ?_
        filter_upwards [U.isOpen.mem_nhds hy] with z hz
        rw [iteratedFDerivWithin_of_isOpen m U.isOpen hz, hlim_iter m z hz]
      exact hhd.differentiableAt.differentiableWithinAt
  let lim : SmoothFun U E := ⟨limFun, hlim_cd⟩
  refine ⟨lim, ?_⟩
  rw [(withSeminorms_smoothSeminormFamily U E).tendsto_nhds f lim]
  intro ⟨K, k⟩ ε hε
  rcases Metric.tendstoUniformlyOn_iff.mp (hg_unif k K) (ε / 2) (half_pos hε) |> eventually_atTop.mp with
    ⟨N, hN⟩
  refine eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
  have hle : smoothSeminorm U E K k (f m - lim) ≤ ε / 2 := by
    refine smoothSeminorm_le_of_forall K k (f m - lim) (half_pos hε).le fun x hx => ?_
    have hfm : ContDiffAt ℝ (k : WithTop ℕ∞) (extendZero (U : Set V) (f m).toFun) x :=
      ((f m).contDiffOn.contDiffAt (U.isOpen.mem_nhds (K.2.2 hx))).of_le (by exact_mod_cast le_top)
    have hfl : ContDiffAt ℝ (k : WithTop ℕ∞) (extendZero (U : Set V) lim.toFun) x :=
      (lim.contDiffOn.contDiffAt (U.isOpen.mem_nhds (K.2.2 hx))).of_le (by exact_mod_cast le_top)
    rw [extendZero_sub, iteratedFDeriv_sub_apply hfm hfl, hlim_iter k x (K.2.2 hx)]
    have := hN m hm x hx
    rw [dist_comm, dist_eq_norm] at this
    exact this.le
  exact hle.trans_lt (half_lt_self hε)

lemma baireSpace_smoothFun [CompleteSpace E] : BaireSpace (SmoothFun U E) := by
  have : (uniformity (SmoothFun U E)).IsCountablyGenerated :=
    isCountablyGenerated_uniformity_smoothFun U E
  have : TopologicalSpace.PseudoMetrizableSpace (SmoothFun U E) :=
    UniformSpace.pseudoMetrizableSpace
  have : CompleteSpace (SmoothFun U E) := completeSpace_smoothFun U E
  exact BaireSpace.of_completelyPseudoMetrizable

/-- Joint continuity (Banach-Steinhaus via Baire Category) for a continuous linear map
`T : SmoothFun X E →L[ℂ] CompactDist Y F`. -/
lemma joint_continuity_of_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W]
    {X : TopologicalSpace.Opens V} {Y : TopologicalSpace.Opens W}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : SmoothFun X E →L[ℂ] CompactDist Y F) :
    ∃ (K₁ : CompactIn X) (K₂ : CompactIn Y) (s r : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (u : SmoothFun X E) (ψ : SmoothFun Y ℂ),
        ‖(T u) ψ‖ ≤ C * (Finset.sup (Finset.range (s + 1)) (fun j => smoothSeminorm X E K₁ j) u) *
          (Finset.sup (Finset.range (r + 1)) (fun j => smoothSeminorm Y ℂ K₂ j) ψ) := by
  have : BaireSpace (SmoothFun X E) := baireSpace_smoothFun X E
  let pY : ℕ → ℕ → Seminorm ℂ (SmoothFun Y ℂ) :=
    fun m r => Finset.sup (Finset.range (r + 1)) (fun j => smoothSeminorm Y ℂ (opensExhaustion Y m) j)
  let S : ℕ × ℕ × ℕ → Set (SmoothFun X E) := fun ⟨m, r, N⟩ =>
    { u | ∀ ψ : SmoothFun Y ℂ, ‖(T u) ψ‖ ≤ (N : ℝ) * pY m r ψ }
  have hS_closed : ∀ idx : ℕ × ℕ × ℕ, IsClosed (S idx) := by
    rintro ⟨m, r, N⟩
    have hEq : S (m, r, N) = ⋂ ψ : SmoothFun Y ℂ, { u | ‖(T u) ψ‖ ≤ (N : ℝ) * pY m r ψ } := by
      ext u; simp [S]
    rw [hEq]
    refine isClosed_iInter fun ψ => ?_
    have hc : Continuous (fun u : SmoothFun X E => ‖(T u) ψ‖) :=
      ((continuous_eval_const ψ).comp T.continuous).norm
    exact isClosed_le hc continuous_const
  have hS_union : (⋃ idx : ℕ × ℕ × ℕ, S idx) = Set.univ := by
    refine Set.eq_univ_of_forall fun u => ?_
    have hcont : Continuous (T u) := (T u).continuous
    obtain ⟨t, C, hC, hbound⟩ :=
      Seminorm.bound_of_continuous (withSeminorms_smoothSeminormFamily Y ℂ)
        ((normSeminorm ℂ F).comp (T u).toLinearMap) hcont.norm
    have hfinK : IsCompact (⋃ p ∈ t, (p.1 : Set W)) :=
      t.isCompact_biUnion fun p _ => p.1.2.1
    have hfinSub : (⋃ p ∈ t, (p.1 : Set W)) ⊆ (Y : Set W) :=
      Set.iUnion₂_subset fun p _ => p.1.2.2
    obtain ⟨m, hm⟩ := subset_opensExhaustion Y ⟨⋃ p ∈ t, (p.1 : Set W), hfinK, hfinSub⟩
    let r := t.sup Prod.snd
    obtain ⟨N, hN⟩ := exists_nat_ge (C : ℝ)
    refine Set.mem_iUnion.mpr ⟨(m, r, N), fun ψ => ?_⟩
    have hb : ‖(T u) ψ‖ ≤ (C : ℝ) * (t.sup (smoothSeminormFamily Y ℂ)) ψ := by
      simpa [Seminorm.comp_apply, coe_normSeminorm, NNReal.smul_def, smul_eq_mul] using hbound ψ
    have hsup : (t.sup (smoothSeminormFamily Y ℂ)) ψ ≤ pY m r ψ := by
      rw [Seminorm.finset_sup_apply]
      have hle_nn : t.sup (fun i => (⟨smoothSeminormFamily Y ℂ i ψ, apply_nonneg _ _⟩ : NNReal)) ≤
          ⟨pY m r ψ, apply_nonneg _ _⟩ := by
        refine Finset.sup_le fun p hp => ?_
        show smoothSeminormFamily Y ℂ p ψ ≤ pY m r ψ
        have hpK : p.1.1 ⊆ (opensExhaustion Y m).1 :=
          (Set.subset_biUnion_of_mem hp).trans hm
        have hpr : p.2 ∈ Finset.range (r + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp))
        calc smoothSeminormFamily Y ℂ p ψ
            ≤ smoothSeminorm Y ℂ (opensExhaustion Y m) p.2 ψ := smoothSeminorm_mono hpK p.2 ψ
          _ ≤ pY m r ψ := Seminorm.le_def.mp
              (Finset.le_sup (f := fun j => smoothSeminorm Y ℂ (opensExhaustion Y m) j) hpr) ψ
      exact hle_nn
    calc ‖(T u) ψ‖ ≤ (C : ℝ) * (t.sup (smoothSeminormFamily Y ℂ)) ψ := hb
      _ ≤ (N : ℝ) * pY m r ψ :=
          mul_le_mul hN hsup (apply_nonneg _ _) (Nat.cast_nonneg N)
  obtain ⟨⟨m, r, N⟩, ⟨u₀, hu₀⟩⟩ := nonempty_interior_of_iUnion_of_closed hS_closed hS_union
  have hu₀_mem : u₀ ∈ S (m, r, N) := interior_subset hu₀
  rw [mem_interior_iff_mem_nhds] at hu₀
  have h0nhds : { v : SmoothFun X E | u₀ + v ∈ S (m, r, N) } ∈ 𝓝 (0 : SmoothFun X E) := by
    have hcont : Continuous (fun v : SmoothFun X E => u₀ + v) := continuous_const.add continuous_id
    have hpre : (fun v => u₀ + v) ⁻¹' S (m, r, N) ∈ 𝓝 (0 : SmoothFun X E) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hu₀)
    exact hpre
  rcases (withSeminorms_smoothSeminormFamily X E).hasBasis_zero_ball.mem_iff.mp h0nhds with
    ⟨⟨t, δ⟩, hδ, hball⟩
  have hfinKX : IsCompact (⋃ p ∈ t, (p.1 : Set V)) :=
    t.isCompact_biUnion fun p _ => p.1.2.1
  have hfinSubX : (⋃ p ∈ t, (p.1 : Set V)) ⊆ (X : Set V) :=
    Set.iUnion₂_subset fun p _ => p.1.2.2
  let K₁ : CompactIn X := ⟨⋃ p ∈ t, (p.1 : Set V), hfinKX, hfinSubX⟩
  let s : ℕ := t.sup Prod.snd
  let pX : Seminorm ℂ (SmoothFun X E) :=
    Finset.sup (Finset.range (s + 1)) (fun j => smoothSeminorm X E K₁ j)
  refine ⟨K₁, opensExhaustion Y m, s, r, (4 * (N : ℝ)) / δ, by positivity, fun u ψ => ?_⟩
  have htsup : ∀ v : SmoothFun X E, (t.sup (smoothSeminormFamily X E)) v ≤ pX v := by
    intro v
    rw [Seminorm.finset_sup_apply]
    have hle_nn : t.sup (fun i => (⟨smoothSeminormFamily X E i v, apply_nonneg _ _⟩ : NNReal)) ≤
        ⟨pX v, apply_nonneg _ _⟩ := by
      refine Finset.sup_le fun p hp => ?_
      show smoothSeminormFamily X E p v ≤ pX v
      have hpK : p.1.1 ⊆ K₁.1 :=
        Set.subset_biUnion_of_mem (u := fun q : CompactIn X × ℕ => (q.1 : Set V)) hp
      have hps : p.2 ∈ Finset.range (s + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp))
      calc smoothSeminormFamily X E p v
          ≤ smoothSeminorm X E K₁ p.2 v := smoothSeminorm_mono hpK p.2 v
        _ ≤ pX v := Seminorm.le_def.mp
            (Finset.le_sup (f := fun j => smoothSeminorm X E K₁ j) hps) v
    exact hle_nn
  have hball_bound : ∀ v : SmoothFun X E, pX v < δ →
      ‖(T v) ψ‖ ≤ (2 * (N : ℝ)) * pY m r ψ := by
    intro v hv
    have hvmem : v ∈ (t.sup (smoothSeminormFamily X E)).ball 0 δ := by
      rw [Seminorm.mem_ball_zero]
      exact (htsup v).trans_lt hv
    have huv : u₀ + v ∈ S (m, r, N) := hball hvmem
    have h1 : ‖(T (u₀ + v)) ψ‖ ≤ (N : ℝ) * pY m r ψ := huv ψ
    have h2 : ‖(T u₀) ψ‖ ≤ (N : ℝ) * pY m r ψ := hu₀_mem ψ
    have hTv : (T v) ψ = (T (u₀ + v)) ψ - (T u₀) ψ := by
      simp [map_add]
    rw [hTv]
    calc ‖(T (u₀ + v)) ψ - (T u₀) ψ‖
        ≤ ‖(T (u₀ + v)) ψ‖ + ‖(T u₀) ψ‖ := norm_sub_le _ _
      _ ≤ (N : ℝ) * pY m r ψ + (N : ℝ) * pY m r ψ := add_le_add h1 h2
      _ = (2 * (N : ℝ)) * pY m r ψ := by ring
  -- Scale u by δ / (2 * (pX u + ε)) and let ε → 0+
  have h_eps : ∀ ε : ℝ, 0 < ε →
      ‖(T u) ψ‖ ≤ (4 * (N : ℝ) / δ) * (pX u + ε) * pY m r ψ := by
    intro ε hε
    have hpos : 0 < pX u + ε := add_pos_of_nonneg_of_pos (apply_nonneg _ _) hε
    let c : ℝ := δ / (2 * (pX u + ε))
    have hcpos : 0 < c := by positivity
    have hscaled : pX ((c : ℂ) • u) < δ := by
      rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
      have h1 : c * pX u = (δ / 2) * (pX u / (pX u + ε)) := by
        simp only [c]
        field_simp [hpos.ne']
      rw [h1]
      have hlt : pX u / (pX u + ε) < 1 := (div_lt_one hpos).mpr (lt_add_of_pos_right _ hε)
      have h2 : (δ / 2) * (pX u / (pX u + ε)) < (δ / 2) * 1 :=
        mul_lt_mul_of_pos_left hlt (half_pos hδ)
      linarith
    have hb := hball_bound ((c : ℂ) • u) hscaled
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hcpos.le] at hb
    have hmul := (le_div_iff₀' hcpos).mpr hb
    have heq : (2 * (N : ℝ)) * pY m r ψ / c = (4 * (N : ℝ) / δ) * (pX u + ε) * pY m r ψ := by
      simp only [c]
      field_simp [hδ.ne', hpos.ne']
      ring
    linarith
  by_contra hnot
  push Not at hnot
  have hdiff : 0 < ‖(T u) ψ‖ - 4 * (N : ℝ) / δ * pX u * pY m r ψ := sub_pos.mpr hnot
  by_cases hcoef : 4 * (N : ℝ) / δ * pY m r ψ = 0
  · have h1 := h_eps 1 one_pos
    have : 4 * (N : ℝ) / δ * (pX u + 1) * pY m r ψ = 0 := by
      calc 4 * (N : ℝ) / δ * (pX u + 1) * pY m r ψ
          = (4 * (N : ℝ) / δ * pY m r ψ) * (pX u + 1) := by ring
        _ = 0 := by rw [hcoef, zero_mul]
    have : 4 * (N : ℝ) / δ * pX u * pY m r ψ = 0 := by
      calc 4 * (N : ℝ) / δ * pX u * pY m r ψ
          = (4 * (N : ℝ) / δ * pY m r ψ) * pX u := by ring
        _ = 0 := by rw [hcoef, zero_mul]
    linarith
  · have hcoef_pos : 0 < 4 * (N : ℝ) / δ * pY m r ψ :=
      lt_of_le_of_ne (by positivity) (Ne.symm hcoef)
    let ε := (‖(T u) ψ‖ - 4 * (N : ℝ) / δ * pX u * pY m r ψ) / (2 * (4 * (N : ℝ) / δ * pY m r ψ))
    have hε : 0 < ε := by positivity
    have h1 := h_eps ε hε
    have h2 : 4 * (N : ℝ) / δ * (pX u + ε) * pY m r ψ =
        4 * (N : ℝ) / δ * pX u * pY m r ψ + (4 * (N : ℝ) / δ * pY m r ψ) * ε := by ring
    have h3 : (4 * (N : ℝ) / δ * pY m r ψ) * ε =
        (‖(T u) ψ‖ - 4 * (N : ℝ) / δ * pX u * pY m r ψ) / 2 := by
      simp only [ε]
      rw [← mul_div_assoc, mul_comm (4 * (N : ℝ) / δ * pY m r ψ), mul_div_mul_right _ _ hcoef_pos.ne']
    linarith

end FrechetBaire

end OMA.S_mo_18566.Proof

namespace OMA.S_mo_18566.FourierEngine

open Filter Topology Set Complex MeasureTheory
open scoped BigOperators Real

section ExpDeriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact formula for the `k`-th Fréchet derivative of `x ↦ exp (L x)` where `L : V →L[ℝ] ℂ`. -/
lemma iteratedFDeriv_cexp_comp_clm (L : V →L[ℝ] ℂ) :
    ∀ (k : ℕ) (x : V) (v : Fin k → V),
      iteratedFDeriv ℝ k (fun y => Complex.exp (L y)) x v =
        Complex.exp (L x) * ∏ j : Fin k, L (v j) := by
  intro k
  induction k with
  | zero =>
    intro x v
    simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro x v
    let M : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) ℂ :=
      (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℂ).compContinuousLinearMap (fun _ => L)
    have hEq : iteratedFDeriv ℝ k (fun y => Complex.exp (L y)) =
        fun y => Complex.exp (L y) • M := by
      ext y w
      simp [ih y w, M]
    have hbase : HasFDerivAt (fun y => Complex.exp (L y)) (Complex.exp (L x) • L) x := by
      have h1 : HasDerivAt Complex.exp (Complex.exp (L x)) (L x) := Complex.hasDerivAt_exp (L x)
      have h2 : HasFDerivAt Complex.exp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L x))).restrictScalars ℝ)
          (L x) :=
        h1.hasFDerivAt.restrictScalars ℝ
      have h3 : HasFDerivAt (fun y => Complex.exp (L y))
          (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L x))).restrictScalars ℝ).comp L)
          x :=
        h2.comp x L.hasFDerivAt
      have heqL : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L x))).restrictScalars ℝ).comp L =
          Complex.exp (L x) • L := by
        ext w
        simp [mul_comm]
      rwa [heqL] at h3
    have hsmul : HasFDerivAt (fun y => Complex.exp (L y) • M)
        ((Complex.exp (L x) • L).smulRight M) x :=
      hbase.smul_const M
    rw [iteratedFDeriv_succ_apply_left, hEq, hsmul.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, M,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_succ, Fin.tail]
    ring

lemma norm_iteratedFDeriv_cexp_comp_clm_le (L : V →L[ℝ] ℂ) (k : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ k (fun y => Complex.exp (L y)) x‖ ≤ ‖Complex.exp (L x)‖ * ‖L‖ ^ k := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [iteratedFDeriv_cexp_comp_clm L k x v, norm_mul, norm_prod, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ j : Fin k, ‖L (v j)‖
      ≤ ∏ j : Fin k, (‖L‖ * ‖v j‖) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => L.le_opNorm (v j))
    _ = ‖L‖ ^ k * ∏ j : Fin k, ‖v j‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end ExpDeriv

section BoxFourier

/-- Axis-aligned closed box `∏ i, [c i - 2 * r i, c i + 2 * r i]`. -/
def boxSet {n : ℕ} (c r : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { x | ∀ i, x i ∈ Set.Icc (c i - 2 * r i) (c i + 2 * r i) }

/-- Inner axis-aligned closed box `∏ i, [c i - r i, c i + r i]`. -/
def innerBoxSet {n : ℕ} (c r : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { x | ∀ i, x i ∈ Set.Icc (c i - r i) (c i + r i) }

lemma isCompact_boxSet {n : ℕ} (c r : Fin n → ℝ) : IsCompact (boxSet c r) := by
  have h : boxSet c r = Set.Icc (fun i => c i - 2 * r i) (fun i => c i + 2 * r i) := by
    ext x
    simp [boxSet, Pi.le_def, forall_and]
  rw [h]
  exact isCompact_Icc

lemma isClosed_innerBoxSet {n : ℕ} (c r : Fin n → ℝ) : IsClosed (innerBoxSet c r) := by
  have h : innerBoxSet c r = ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Set.Icc (c i - r i) (c i + r i) := by
    ext x; simp [innerBoxSet]
  rw [h]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)

lemma norm_fourier_apply {T : ℝ} (m : ℤ) (x : AddCircle T) : ‖fourier m x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

lemma continuous_fin_cons {n : ℕ} :
    Continuous (fun q : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) q.1 q.2) :=
  continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i

/-- Product of 1D Fourier characters on `Fin n → ℝ` with periods `4 * r i`. -/
noncomputable def cubeExp {n : ℕ} (r : Fin n → ℝ) (p : Fin n → ℤ) (x : Fin n → ℝ) : ℂ :=
  ∏ i : Fin n, fourier (T := 4 * r i) (p i) (x i : AddCircle (4 * r i))

/-- Linear functional in the exponent of `cubeExp r p`. -/
noncomputable def cubeExpLinear {n : ℕ} (r : Fin n → ℝ) (p : Fin n → ℤ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  ∑ i : Fin n,
    (2 * (Real.pi : ℂ) * Complex.I * (p i : ℂ) / ((4 * r i : ℝ) : ℂ)) •
      ((Complex.ofRealCLM).comp (ContinuousLinearMap.proj (R := ℝ) i))

lemma cubeExp_eq_cexp {n : ℕ} (r : Fin n → ℝ) (p : Fin n → ℤ) (x : Fin n → ℝ) :
    cubeExp r p x = Complex.exp (cubeExpLinear r p x) := by
  simp only [cubeExp, cubeExpLinear, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply]
  congr 1
  ring

lemma norm_cubeExp {n : ℕ} (r : Fin n → ℝ) (p : Fin n → ℤ) (x : Fin n → ℝ) :
    ‖cubeExp r p x‖ = 1 := by
  simp only [cubeExp, norm_prod]
  refine Finset.prod_eq_one fun i _ => norm_fourier_apply (p i) _

lemma contDiff_cubeExp {n : ℕ} (r : Fin n → ℝ) (p : Fin n → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cubeExp r p) := by
  have h : cubeExp r p = fun x => Complex.exp (cubeExpLinear r p x) :=
    funext (cubeExp_eq_cexp r p)
  rw [h]
  exact (cubeExpLinear r p).contDiff.cexp

/-- Rapid-decay weight `∏ i, (1 + |p i|)`. -/
def freqWeight {n : ℕ} (p : Fin n → ℤ) : ℝ :=
  ∏ i : Fin n, (1 + |(p i : ℝ)|)

lemma one_le_freqWeight {n : ℕ} (p : Fin n → ℤ) : 1 ≤ freqWeight p := by
  refine Finset.one_le_prod fun i _ => ?_
  linarith [abs_nonneg (p i : ℝ)]

lemma freqWeight_pos {n : ℕ} (p : Fin n → ℤ) : 0 < freqWeight p :=
  lt_of_lt_of_le zero_lt_one (one_le_freqWeight p)

lemma abs_coord_le_freqWeight {n : ℕ} (p : Fin n → ℤ) (i : Fin n) :
    |(p i : ℝ)| ≤ freqWeight p := by
  have h1 : |(p i : ℝ)| ≤ 1 + |(p i : ℝ)| := by linarith
  have h2 : 1 + |(p i : ℝ)| ≤ ∏ j : Fin n, (1 + |(p j : ℝ)|) := by
    have hsplit := Finset.mul_prod_erase Finset.univ (fun j => (1 + |(p j : ℝ)|)) (Finset.mem_univ i)
    rw [← hsplit]
    have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase i, (1 + |(p j : ℝ)|) :=
      Finset.one_le_prod fun j _ => by linarith [abs_nonneg (p j : ℝ)]
    have hpos : 0 ≤ 1 + |(p i : ℝ)| := by linarith [abs_nonneg (p i : ℝ)]
    nlinarith
  exact h1.trans h2

lemma norm_cubeExpLinear_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (p : Fin n → ℤ) :
    ‖cubeExpLinear r p‖ ≤ (∑ i : Fin n, Real.pi / (2 * r i)) * freqWeight p := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Finset.sum_nonneg fun i _ => by have := hr i; positivity) (freqWeight_pos p).le)
    fun x => ?_
  simp only [cubeExpLinear, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc ∑ i : Fin n, ‖2 * (Real.pi : ℂ) * Complex.I * (p i : ℂ) / ((4 * r i : ℝ) : ℂ) * (x i : ℂ)‖
      ≤ ∑ i : Fin n, (Real.pi / (2 * r i)) * |(p i : ℝ)| * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hri : 0 < r i := hr i
        rw [norm_mul, Complex.norm_real, norm_div, norm_mul, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hcoef : 2 * Real.pi * 1 * |(p i : ℝ)| / (4 * r i) = Real.pi / (2 * r i) * |(p i : ℝ)| := by
          field_simp [hri.ne']
          ring
        rw [hcoef]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (by positivity)
    _ ≤ ∑ i : Fin n, (Real.pi / (2 * r i)) * freqWeight p * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hri : 0 < r i := hr i
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_coord_le_freqWeight p i) (by positivity))
          (norm_nonneg x)
    _ = (∑ i : Fin n, Real.pi / (2 * r i)) * freqWeight p * ‖x‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]

lemma norm_iteratedFDeriv_cubeExp_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (k : ℕ) (p : Fin n → ℤ) (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ k (cubeExp r p) x‖ ≤
      ((∑ i : Fin n, Real.pi / (2 * r i)) ^ k) * (freqWeight p) ^ k := by
  have h : cubeExp r p = fun y => Complex.exp (cubeExpLinear r p y) :=
    funext (cubeExp_eq_cexp r p)
  rw [h]
  have h1 := norm_iteratedFDeriv_cexp_comp_clm_le (cubeExpLinear r p) k x
  have hnorm1 : ‖Complex.exp (cubeExpLinear r p x)‖ = 1 := by
    rw [← cubeExp_eq_cexp, norm_cubeExp]
  rw [hnorm1, one_mul] at h1
  calc ‖iteratedFDeriv ℝ k (fun y => Complex.exp (cubeExpLinear r p y)) x‖
      ≤ ‖cubeExpLinear r p‖ ^ k := h1
    _ ≤ ((∑ i : Fin n, Real.pi / (2 * r i)) * freqWeight p) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_cubeExpLinear_le hr p) k
    _ = ((∑ i : Fin n, Real.pi / (2 * r i)) ^ k) * (freqWeight p) ^ k := mul_pow _ _ k

/-- Summability of `(freqWeight p)⁻¹ ^ 2` over `p : Fin n → ℤ`. -/
lemma summable_inv_freqWeight_sq (n : ℕ) :
    Summable (fun p : Fin n → ℤ => (freqWeight p)⁻¹ ^ 2) := by
  induction n with
  | zero =>
    exact (hasSum_fintype _).summable
  | succ n ih =>
    have h1D : Summable (fun m : ℤ => ((1 + |(m : ℝ)|)⁻¹ : ℝ) ^ 2) := by
      have hnat : Summable (fun k : ℕ => ((1 + (k : ℝ))⁻¹ : ℝ) ^ 2) := by
        have hp : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
          simp [Real.summable_nat_pow_inv]
        have hshift : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
          hp.comp_injective Nat.succ_injective
        refine hshift.congr fun k => ?_
        push_cast; rw [inv_pow]; ring_nf
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · refine hnat.congr fun k => ?_
        simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
      · refine hnat.congr fun k => ?_
        simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    have hprod := h1D.mul_of_nonneg ih (fun _ => by positivity) (fun _ => by positivity)
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    rw [← e.summable_iff]
    refine hprod.congr fun ⟨m, q⟩ => ?_
    have hfw : freqWeight (e (m, q)) = (1 + |(m : ℝ)|) * freqWeight q := by
      simp [freqWeight, Fin.prod_univ_succ, e]
    change ((1 + |(m : ℝ)|)⁻¹) ^ 2 * (freqWeight q)⁻¹ ^ 2 = (freqWeight (e (m, q)))⁻¹ ^ 2
    rw [hfw, mul_inv, mul_pow]

/-- Iterated 1D Fourier coefficient on the box `boxSet c r`. -/
noncomputable def iterFourierCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ {n : ℕ} (_c _r : Fin n → ℝ) (_f : (Fin n → ℝ) → E) (_p : Fin n → ℤ), E
  | 0, _, _, f, _ => f ![]
  | _ + 1, c, r, f, p =>
      (4 * r 0)⁻¹ • ∫ t in (c 0 - 2 * r 0)..(c 0 + 2 * r 0),
        (fourier (T := 4 * r 0) (-p 0) (t : AddCircle (4 * r 0))) •
          iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => f (Fin.cons t y)) (Fin.tail p)

lemma continuous_iterFourierCoeff_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : Type*} [TopologicalSpace α] :
    ∀ {n : ℕ} (c r : Fin n → ℝ) (F : α → (Fin n → ℝ) → E) (p : Fin n → ℤ),
      Continuous (Function.uncurry F) →
      Continuous (fun a => iterFourierCoeff c r (F a) p)
  | 0, _, _, F, _, hF => by
    simp only [iterFourierCoeff]
    exact hF.comp (continuous_id.prodMk continuous_const)
  | n + 1, c, r, F, p, hF => by
    simp only [iterFourierCoeff]
    let G : α × ℝ → (Fin n → ℝ) → E := fun q y => F q.1 (Fin.cons q.2 y)
    have hG : Continuous (Function.uncurry G) := by
      have hcons : Continuous (fun q : (α × ℝ) × (Fin n → ℝ) =>
          (q.1.1, Fin.cons (α := fun _ => ℝ) q.1.2 q.2)) :=
        (continuous_fst.comp continuous_fst).prodMk
          (continuous_fin_cons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      exact hF.comp hcons
    have hinner : Continuous (fun q : α × ℝ =>
        iterFourierCoeff (Fin.tail c) (Fin.tail r) (G q) (Fin.tail p)) :=
      continuous_iterFourierCoeff_param (Fin.tail c) (Fin.tail r) G (Fin.tail p) hG
    have hintegrand : Continuous (fun q : α × ℝ =>
        (fourier (T := 4 * r 0) (-p 0) (q.2 : AddCircle (4 * r 0))) •
          iterFourierCoeff (Fin.tail c) (Fin.tail r) (G q) (Fin.tail p)) := by
      refine Continuous.smul ?_ hinner
      exact (map_continuous (fourier (-p 0))).comp
        ((AddCircle.continuous_mk' (4 * r 0)).comp continuous_snd)
    refine Continuous.const_smul ?_ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hintegrand _ _

lemma iterFourierCoeff_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) :
    ∀ {n : ℕ} (c r : Fin n → ℝ) (f : (Fin n → ℝ) → E) (p : Fin n → ℤ),
      Continuous f →
      L (iterFourierCoeff c r f p) = iterFourierCoeff c r (L ∘ f) p
  | 0, _, _, _, _, _ => rfl
  | n + 1, c, r, f, p, hf => by
    simp only [iterFourierCoeff]
    rw [show L ((4 * r 0)⁻¹ • _) = (4 * r 0)⁻¹ • L _ from (L.restrictScalars ℝ).map_smul _ _]
    congr 1
    have hcont_inner : Continuous (fun t : ℝ =>
        (fourier (T := 4 * r 0) (-p 0) (t : AddCircle (4 * r 0))) •
          iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => f (Fin.cons t y)) (Fin.tail p)) := by
      have h1 : Continuous (fun t : ℝ =>
          iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => f (Fin.cons t y)) (Fin.tail p)) :=
        continuous_iterFourierCoeff_param (Fin.tail c) (Fin.tail r)
          (fun t y => f (Fin.cons t y)) (Fin.tail p)
          (hf.comp continuous_fin_cons)
      exact ((map_continuous (fourier (-p 0))).comp (AddCircle.continuous_mk' _)).smul h1
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm L (hcont_inner.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [map_smul]
    congr 1
    exact iterFourierCoeff_comp_clm L (Fin.tail c) (Fin.tail r) (fun y => f (Fin.cons t y))
      (Fin.tail p) (hf.comp (continuous_fin_cons.comp (continuous_const.prodMk continuous_id)))

lemma iterFourierCoeff_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] :
    ∀ {n : ℕ} (c r : Fin n → ℝ) (f g : (Fin n → ℝ) → E) (p : Fin n → ℤ),
      Continuous f → Continuous g →
      iterFourierCoeff c r (f + g) p = iterFourierCoeff c r f p + iterFourierCoeff c r g p
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, c, r, f, g, p, hf, hg => by
    simp only [iterFourierCoeff, ← smul_add]
    congr 1
    have hcont : ∀ (h : (Fin (n + 1) → ℝ) → E), Continuous h →
        Continuous (fun t : ℝ =>
          (fourier (T := 4 * r 0) (-p 0) (t : AddCircle (4 * r 0))) •
            iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => h (Fin.cons t y)) (Fin.tail p)) := by
      intro h hh
      refine ((map_continuous (fourier (-p 0))).comp (AddCircle.continuous_mk' _)).smul ?_
      exact continuous_iterFourierCoeff_param (Fin.tail c) (Fin.tail r)
        (fun t y => h (Fin.cons t y)) (Fin.tail p) (hh.comp continuous_fin_cons)
    rw [← intervalIntegral.integral_add ((hcont f hf).intervalIntegrable _ _)
      ((hcont g hg).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← smul_add]
    congr 1
    exact iterFourierCoeff_add (Fin.tail c) (Fin.tail r)
      (fun y => f (Fin.cons t y)) (fun y => g (Fin.cons t y)) (Fin.tail p)
      (hf.comp (continuous_fin_cons.comp (continuous_const.prodMk continuous_id)))
      (hg.comp (continuous_fin_cons.comp (continuous_const.prodMk continuous_id)))

lemma iterFourierCoeff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (a : ℂ) {n : ℕ} (c r : Fin n → ℝ) (f : (Fin n → ℝ) → E) (p : Fin n → ℤ)
    (hf : Continuous f) :
    iterFourierCoeff c r (fun x => a • f x) p = a • iterFourierCoeff c r f p :=
  (iterFourierCoeff_comp_clm (a • ContinuousLinearMap.id ℂ E) c r f p hf).symm

lemma norm_iterFourierCoeff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ {n : ℕ} (c r : Fin n → ℝ) (_hr : ∀ i, 0 < r i) (f : (Fin n → ℝ) → E) (p : Fin n → ℤ)
      {M : ℝ} (_hM : 0 ≤ M) (_hf : Continuous f) (_hbound : ∀ x ∈ boxSet c r, ‖f x‖ ≤ M),
      ‖iterFourierCoeff c r f p‖ ≤ M
  | 0, _, _, _, _, _, _, _, _, hbound => by
    simp only [iterFourierCoeff]
    exact hbound ![] (fun i => i.elim0)
  | n + 1, c, r, hr, f, p, M, hM, hf, hbound => by
    simp only [iterFourierCoeff]
    have hr0 : 0 < r 0 := hr 0
    have hab : c 0 - 2 * r 0 ≤ c 0 + 2 * r 0 := by linarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hint : ‖∫ t in (c 0 - 2 * r 0)..(c 0 + 2 * r 0),
        (fourier (T := 4 * r 0) (-p 0) (t : AddCircle (4 * r 0))) •
          iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => f (Fin.cons t y)) (Fin.tail p)‖ ≤
        M * |(c 0 + 2 * r 0) - (c 0 - 2 * r 0)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le hab] at ht
      rw [norm_smul, norm_fourier_apply, one_mul]
      refine norm_iterFourierCoeff_le (Fin.tail c) (Fin.tail r) (fun i => hr i.succ)
        (fun y => f (Fin.cons t y)) (Fin.tail p) hM
        (hf.comp (continuous_fin_cons.comp (continuous_const.prodMk continuous_id))) ?_
      intro y hy
      refine hbound (Fin.cons t y) fun i => Fin.cases ?_ (fun j => hy j) i
      exact ⟨ht.1.le, ht.2⟩
    have hlen : |(c 0 + 2 * r 0) - (c 0 - 2 * r 0)| = 4 * r 0 := by
      rw [show (c 0 + 2 * r 0) - (c 0 - 2 * r 0) = 4 * r 0 by ring, abs_of_pos (by positivity)]
    rw [hlen] at hint
    calc (4 * r 0)⁻¹ * ‖∫ t in (c 0 - 2 * r 0)..(c 0 + 2 * r 0), _‖
        ≤ (4 * r 0)⁻¹ * (M * (4 * r 0)) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = M := by field_simp [hr0.ne']

/-- Differentiating `t ↦ iterFourierCoeff c r (F t) p` under the iterated interval integral. -/
lemma hasDerivAt_iterFourierCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ {n : ℕ} (c r : Fin n → ℝ) (_hr : ∀ i, 0 < r i)
      (F F' : ℝ → (Fin n → ℝ) → E) (p : Fin n → ℤ) (t₀ : ℝ),
      Continuous (Function.uncurry F) →
      Continuous (Function.uncurry F') →
      (∀ t y, HasDerivAt (fun s => F s y) (F' t y) t) →
      HasDerivAt (fun t => iterFourierCoeff c r (F t) p)
        (iterFourierCoeff c r (F' t₀) p) t₀
  | 0, _, _, _, F, F', _, t₀, _, _, hdiff => hdiff t₀ ![]
  | n + 1, c, r, hr, F, F', p, t₀, hF, hF', hdiff => by
    simp only [iterFourierCoeff]
    refine HasDerivAt.const_smul (4 * r 0)⁻¹ ?_
    let G : ℝ → ℝ → E := fun t s =>
      (fourier (T := 4 * r 0) (-p 0) (s : AddCircle (4 * r 0))) •
        iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => F t (Fin.cons s y)) (Fin.tail p)
    let G' : ℝ → ℝ → E := fun t s =>
      (fourier (T := 4 * r 0) (-p 0) (s : AddCircle (4 * r 0))) •
        iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => F' t (Fin.cons s y)) (Fin.tail p)
    have hcontG : Continuous (Function.uncurry G) := by
      have h1 : Continuous (fun q : ℝ × ℝ =>
          iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => F q.1 (Fin.cons q.2 y)) (Fin.tail p)) :=
        continuous_iterFourierCoeff_param (Fin.tail c) (Fin.tail r)
          (fun (q : ℝ × ℝ) y => F q.1 (Fin.cons q.2 y)) (Fin.tail p)
          (hF.comp ((continuous_fst.comp continuous_fst).prodMk
            (continuous_fin_cons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
      exact ((map_continuous (fourier (-p 0))).comp
        ((AddCircle.continuous_mk' _).comp continuous_snd)).smul h1
    have hcontG' : Continuous (Function.uncurry G') := by
      have h1 : Continuous (fun q : ℝ × ℝ =>
          iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => F' q.1 (Fin.cons q.2 y)) (Fin.tail p)) :=
        continuous_iterFourierCoeff_param (Fin.tail c) (Fin.tail r)
          (fun (q : ℝ × ℝ) y => F' q.1 (Fin.cons q.2 y)) (Fin.tail p)
          (hF'.comp ((continuous_fst.comp continuous_fst).prodMk
            (continuous_fin_cons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
      exact ((map_continuous (fourier (-p 0))).comp
        ((AddCircle.continuous_mk' _).comp continuous_snd)).smul h1
    -- Compactness bound for G' on [t₀ - 1, t₀ + 1] × [c 0 - 2 r 0, c 0 + 2 r 0]
    let K : Set (ℝ × ℝ) := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc (c 0 - 2 * r 0) (c 0 + 2 * r 0)
    have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hcontG'.continuousOn)
    have hab : c 0 - 2 * r 0 ≤ c 0 + 2 * r 0 := by linarith [hr 0]
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := G') (x₀ := t₀) (s := Metric.ball t₀ 1)
      (a := c 0 - 2 * r 0) (b := c 0 + 2 * r 0) (bound := fun _ => max M 0)
      (Metric.ball_mem_nhds t₀ zero_lt_one)
      (Eventually.of_forall fun t => (hcontG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hcontG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hcontG'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun s hs t ht => by
        rw [Set.uIoc_of_le hab] at hs
        have hts : (t, s) ∈ K := by
          refine ⟨⟨?_, ?_⟩, ⟨hs.1.le, hs.2⟩⟩
          · have hdist : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
            linarith [abs_lt.mp hdist]
          · have hdist : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
            linarith [abs_lt.mp hdist]
        exact (hM (t, s) hts).trans (le_max_left M 0))
      (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun s _ t _ => by
        have hinner := hasDerivAt_iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun i => hr i.succ)
          (fun τ y => F τ (Fin.cons s y)) (fun τ y => F' τ (Fin.cons s y)) (Fin.tail p) t
          (hF.comp (continuous_fst.prodMk (continuous_fin_cons.comp (continuous_const.prodMk continuous_snd))))
          (hF'.comp (continuous_fst.prodMk (continuous_fin_cons.comp (continuous_const.prodMk continuous_snd))))
          (fun τ y => hdiff τ (Fin.cons s y))
        exact hinner.const_smul _)
    exact hmain.2

/-- Partial derivative along coordinate `j` of a function `(Fin n → ℝ) → E`. -/
noncomputable def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (j : Fin n) (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) : E :=
  fderiv ℝ f x (Pi.single j 1)

lemma contDiff_partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (j : Fin n) {f : (Fin n → ℝ) → E}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialDeriv j f) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).contDiff.comp h1

lemma partialDeriv_eq_zero_of_outside {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {c r : Fin n → ℝ} (j : Fin n) {f : (Fin n → ℝ) → E}
    (hsupp : ∀ x, x ∉ innerBoxSet c r → f x = 0) :
    ∀ x, x ∉ innerBoxSet c r → partialDeriv j f x = 0 := by
  intro x hx
  have hopen : IsOpen (innerBoxSet c r)ᶜ := (isClosed_innerBoxSet c r).isOpen_compl
  have hEq : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hsupp y hy
  simp only [partialDeriv, hEq.fderiv_eq]
  change (fderiv ℝ (fun _ => (0 : E)) x) (Pi.single j 1) = 0
  simp

lemma iterFourierCoeff_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ {n : ℕ} (c r : Fin n → ℝ) (p : Fin n → ℤ),
      iterFourierCoeff c r (0 : (Fin n → ℝ) → E) p = 0
  | 0, _, _, _ => rfl
  | n + 1, c, r, p => by
    simp only [iterFourierCoeff]
    have hfun : (fun t : ℝ =>
        (fourier (T := 4 * r 0) (-p 0) (t : AddCircle (4 * r 0))) •
          iterFourierCoeff (Fin.tail c) (Fin.tail r)
            (fun y => (0 : (Fin (n + 1) → ℝ) → E) (Fin.cons t y)) (Fin.tail p)) = 0 := by
      ext t
      have h0 : (fun y : Fin n → ℝ => (0 : (Fin (n + 1) → ℝ) → E) (Fin.cons t y)) = 0 := rfl
      rw [h0, iterFourierCoeff_zero (Fin.tail c) (Fin.tail r) (Fin.tail p), smul_zero]
      rfl
    rw [hfun]
    change (4 * r 0)⁻¹ • ∫ _ in (c 0 - 2 * r 0)..(c 0 + 2 * r 0), (0 : E) = 0
    simp

lemma eq_of_forall_dual_eq_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : E} (h : ∀ ℓ : E →L[ℂ] ℂ, ℓ a = ℓ b) : a = b := by
  by_contra hne
  obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector ℂ (a - b) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have h0 : ℓ (a - b) = 0 := by rw [map_sub, h ℓ, sub_self]
  rw [h0] at hℓ
  exact (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).ne' (by simpa using hℓ.symm)

/-- Integration by parts for `iterFourierCoeff` along coordinate `j`. -/
lemma iterFourierCoeff_ibp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
    ∀ {n : ℕ} (c r : Fin n → ℝ) (_hr : ∀ i, 0 < r i)
      (f : (Fin n → ℝ) → E) (p : Fin n → ℤ) (j : Fin n),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ x, x ∉ innerBoxSet c r → f x = 0) →
      p j ≠ 0 →
      iterFourierCoeff c r f p =
        (((4 * r j : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (p j : ℂ))) •
          iterFourierCoeff c r (partialDeriv j f) p
  | 0, _, _, _, _, _, j, _, _, _ => j.elim0
  | n + 1, c, r, hr, f, p, j, hf, hsupp, hpj => by
    revert hpj
    refine Fin.cases ?_ (fun j' => ?_) j <;> intro hpj
    · -- Case j = 0: reduce to ℂ via Hahn-Banach and use Mathlib's `fourierCoeffOn_of_hasDerivAt`
      refine eq_of_forall_dual_eq_complex fun ℓ => ?_
      rw [map_smul]
      rw [iterFourierCoeff_comp_clm ℓ c r f p hf.continuous]
      rw [iterFourierCoeff_comp_clm ℓ c r (partialDeriv 0 f) p (contDiff_partialDeriv 0 hf).continuous]
      have hℓf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ℓ ∘ f) :=
        (ℓ.restrictScalars ℝ).contDiff.comp hf
      have hℓdf : ℓ ∘ partialDeriv 0 f = partialDeriv 0 (ℓ ∘ f) := by
        ext x
        simp only [Function.comp_apply, partialDeriv]
        have hd := ((ℓ.restrictScalars ℝ).hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
        change ℓ (fderiv ℝ f x (Pi.single 0 1)) =
          fderiv ℝ ((ℓ.restrictScalars ℝ) ∘ f) x (Pi.single 0 1)
        rw [hd]
        rfl
      rw [hℓdf]
      -- Now both sides are ℂ-valued! Apply `fourierCoeffOn_of_hasDerivAt`!
      let g : ℝ → ℂ := fun t =>
        iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => (ℓ ∘ f) (Fin.cons t y)) (Fin.tail p)
      let g' : ℝ → ℂ := fun t =>
        iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => partialDeriv 0 (ℓ ∘ f) (Fin.cons t y)) (Fin.tail p)
      have hr0 : 0 < r 0 := hr 0
      have hab : c 0 - 2 * r 0 < c 0 + 2 * r 0 := by linarith
      have hlen : (c 0 + 2 * r 0) - (c 0 - 2 * r 0) = 4 * r 0 := by ring
      have hg_lhs : iterFourierCoeff c r (ℓ ∘ f) p = fourierCoeffOn hab g (p 0) := by
        simp only [iterFourierCoeff, fourierCoeffOn_eq_integral, one_div]
        congr 1
        · rw [hlen]
        · refine intervalIntegral.integral_congr fun t _ => ?_
          simp only [g, smul_eq_mul, fourier_coe_apply]
          congr 2
          push_cast
          ring
      have hg_rhs : iterFourierCoeff c r (partialDeriv 0 (ℓ ∘ f)) p = fourierCoeffOn hab g' (p 0) := by
        simp only [iterFourierCoeff, fourierCoeffOn_eq_integral, one_div]
        congr 1
        · rw [hlen]
        · refine intervalIntegral.integral_congr fun t _ => ?_
          simp only [g', smul_eq_mul, fourier_coe_apply]
          congr 2
          push_cast
          ring
      rw [hg_lhs, hg_rhs]
      have hdiff_coord : ∀ t y, HasDerivAt (fun s => (ℓ ∘ f) (Fin.cons s y))
          (partialDeriv 0 (ℓ ∘ f) (Fin.cons t y)) t := by
        intro t y
        have hcons_deriv : HasDerivAt (fun s : ℝ => Fin.cons (α := fun _ => ℝ) s y)
            (Pi.single 0 (1 : ℝ)) t := by
          rw [hasDerivAt_pi]
          intro i
          refine Fin.cases ?_ (fun k => ?_) i
          · simpa using hasDerivAt_id' t
          · simpa using hasDerivAt_const t (y k)
        have hcomp := (hℓf.differentiable (by simp) (Fin.cons t y)).hasFDerivAt.comp_hasDerivAt t hcons_deriv
        exact hcomp
      have hg_deriv : ∀ t, HasDerivAt g (g' t) t := by
        intro t
        exact hasDerivAt_iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun i => hr i.succ)
          (fun s y => (ℓ ∘ f) (Fin.cons s y))
          (fun s y => partialDeriv 0 (ℓ ∘ f) (Fin.cons s y)) (Fin.tail p) t
          (hℓf.continuous.comp continuous_fin_cons)
          ((contDiff_partialDeriv 0 hℓf).continuous.comp continuous_fin_cons)
          hdiff_coord
      have hg'_cont : Continuous g' :=
        continuous_iterFourierCoeff_param (Fin.tail c) (Fin.tail r)
          (fun s y => partialDeriv 0 (ℓ ∘ f) (Fin.cons s y)) (Fin.tail p)
          ((contDiff_partialDeriv 0 hℓf).continuous.comp continuous_fin_cons)
      have hga : g (c 0 - 2 * r 0) = 0 := by
        have h0 : (fun y => (ℓ ∘ f) (Fin.cons (c 0 - 2 * r 0) y)) = 0 := by
          ext y
          have hnot : Fin.cons (α := fun _ => ℝ) (c 0 - 2 * r 0) y ∉ innerBoxSet c r := by
            intro hmem
            have h0' := (hmem 0).1
            simp at h0'
            linarith
          simp [hsupp _ hnot]
        simp only [g, h0]
        exact iterFourierCoeff_zero _ _ _
      have hgb : g (c 0 + 2 * r 0) = 0 := by
        have h0 : (fun y => (ℓ ∘ f) (Fin.cons (c 0 + 2 * r 0) y)) = 0 := by
          ext y
          have hnot : Fin.cons (α := fun _ => ℝ) (c 0 + 2 * r 0) y ∉ innerBoxSet c r := by
            intro hmem
            have h0' := (hmem 0).2
            simp at h0'
            linarith
          simp [hsupp _ hnot]
        simp only [g, h0]
        exact iterFourierCoeff_zero _ _ _
      have hibp := fourierCoeffOn_of_hasDerivAt hab hpj (fun t _ => hg_deriv t)
        (hg'_cont.intervalIntegrable _ _)
      rw [hibp, hga, hgb, sub_self, mul_zero, zero_sub]
      simp only [smul_eq_mul]
      have hlenC : ((c 0 + 2 * r 0 : ℝ) : ℂ) - ((c 0 - 2 * r 0 : ℝ) : ℂ) = ((4 * r 0 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hlenC]
      have hne : (2 * (Real.pi : ℂ) * Complex.I * (p 0 : ℂ)) ≠ 0 := by
        simp [Real.pi_pos.ne', hpj, Complex.I_ne_zero]
      field_simp [hne]
    · -- Case j = j'.succ: apply IH inside the outer integral!
      simp only [iterFourierCoeff]
      have hinner_eq : ∀ t,
          iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => f (Fin.cons t y)) (Fin.tail p) =
          (((4 * r j'.succ : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (p j'.succ : ℂ))) •
            iterFourierCoeff (Fin.tail c) (Fin.tail r)
              (fun y => partialDeriv j'.succ f (Fin.cons t y)) (Fin.tail p) := by
        intro t
        have hft : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Fin n → ℝ => f (Fin.cons t y)) := by
          have hcons_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
              (fun y : Fin n → ℝ => Fin.cons (α := fun _ => ℝ) t y) := by
            rw [contDiff_pi]
            intro i
            refine Fin.cases ?_ (fun k => ?_) i
            · exact contDiff_const
            · exact contDiff_apply ℝ ℝ k
          exact hf.comp hcons_cd
        have hsuppt : ∀ y, y ∉ innerBoxSet (Fin.tail c) (Fin.tail r) → f (Fin.cons t y) = 0 := by
          intro y hy
          apply hsupp
          intro hmem
          exact hy fun k => hmem k.succ
        have hpd_eq : partialDeriv j' (fun y : Fin n → ℝ => f (Fin.cons t y)) =
            fun y => partialDeriv j'.succ f (Fin.cons t y) := by
          ext y
          simp only [partialDeriv]
          let L : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
            ContinuousLinearMap.pi fun i => Fin.cases 0 (fun k => ContinuousLinearMap.proj k) i
          have hcons_eq : (fun z : Fin n → ℝ => Fin.cons (α := fun _ => ℝ) t z) =
              fun z => Fin.cons t 0 + L z := by
            ext z i
            refine Fin.cases ?_ (fun k => ?_) i <;> simp [L]
          have hhd : HasFDerivAt (fun z : Fin n → ℝ => Fin.cons (α := fun _ => ℝ) t z) L y := by
            rw [hcons_eq]
            simpa using (hasFDerivAt_const (Fin.cons t 0) y).add L.hasFDerivAt
          have hcomp := ((hf.differentiable (by simp) (Fin.cons t y)).hasFDerivAt.comp y hhd).fderiv
          change (fderiv ℝ (f ∘ Fin.cons t) y) (Pi.single j' 1) = _
          rw [hcomp, ContinuousLinearMap.comp_apply]
          congr 1
          ext i
          refine Fin.cases ?_ (fun k => ?_) i
          · simp [L]
          · simp [L, Pi.single_apply]
        have hih := iterFourierCoeff_ibp (Fin.tail c) (Fin.tail r) (fun i => hr i.succ)
          (fun y => f (Fin.cons t y)) (Fin.tail p) j' hft hsuppt hpj
        simpa [Fin.tail, hpd_eq] using hih
      simp_rw [hinner_eq, smul_comm (fourier _ _)]
      rw [intervalIntegral.integral_smul, smul_comm]

/-- Iterated partial derivative along a list of coordinates. -/
noncomputable def iterPartialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} : List (Fin n) → ((Fin n → ℝ) → E) → (Fin n → ℝ) → E
  | [], f => f
  | j :: js, f => partialDeriv j (iterPartialDeriv js f)

lemma contDiff_iterPartialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (js : List (Fin n)) {f : (Fin n → ℝ) → E}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iterPartialDeriv js f) := by
  induction js with
  | nil => exact hf
  | cons j js ih => exact contDiff_partialDeriv j ih

lemma iterPartialDeriv_eq_zero_of_outside {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {c r : Fin n → ℝ} (js : List (Fin n)) {f : (Fin n → ℝ) → E}
    (hsupp : ∀ x, x ∉ innerBoxSet c r → f x = 0) :
    ∀ x, x ∉ innerBoxSet c r → iterPartialDeriv js f x = 0 := by
  induction js with
  | nil => exact hsupp
  | cons j js ih => exact partialDeriv_eq_zero_of_outside j ih

lemma iterPartialDeriv_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (js : List (Fin n)) {f : (Fin n → ℝ) → E}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (x : Fin n → ℝ) :
    iterPartialDeriv js f x =
      iteratedFDeriv ℝ js.length f x (fun k => Pi.single (js.get k) (1 : ℝ)) := by
  induction js generalizing x with
  | nil =>
    simp [iterPartialDeriv, iteratedFDeriv_zero_apply]
  | cons j js ih =>
    simp only [iterPartialDeriv, partialDeriv, List.length_cons]
    have hEq : iterPartialDeriv js f = fun y =>
        iteratedFDeriv ℝ js.length f y (fun k => Pi.single (js.get k) (1 : ℝ)) :=
      funext (fun y => ih y)
    rw [hEq]
    let v : Fin js.length → (Fin n → ℝ) := fun k => Pi.single (js.get k) (1 : ℝ)
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin js.length => Fin n → ℝ) E →L[ℝ] E :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin js.length => Fin n → ℝ) E v
    have hcd : ContDiff ℝ ((js.length + 1 : ℕ) : WithTop ℕ∞) f := hf.of_le (by exact_mod_cast le_top)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ js.length f) x :=
      hcd.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self js.length) x
    have hcomp : HasFDerivAt (fun y => ev (iteratedFDeriv ℝ js.length f y))
        (ev.comp (fderiv ℝ (iteratedFDeriv ℝ js.length f) x)) x :=
      ev.hasFDerivAt.comp x hdiff.hasFDerivAt
    change (fderiv ℝ (fun y => ev (iteratedFDeriv ℝ js.length f y)) x) (Pi.single j 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    simp only [ev, ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

lemma norm_iterPartialDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (js : List (Fin n)) {f : (Fin n → ℝ) → E}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (x : Fin n → ℝ) :
    ‖iterPartialDeriv js f x‖ ≤ ‖iteratedFDeriv ℝ js.length f x‖ := by
  rw [iterPartialDeriv_eq_iteratedFDeriv js hf x]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hprod : ∏ k : Fin js.length, ‖(Pi.single (js.get k) (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => ?_
    rw [Pi.norm_single, norm_one]
  exact mul_le_of_le_one_right (norm_nonneg _) hprod

/-- Repeated integration by parts along a list of coordinates where `p j ≠ 0`. -/
lemma norm_iterFourierCoeff_le_list {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {n : ℕ} (c r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (js : List (Fin n)) (f : (Fin n → ℝ) → E) (p : Fin n → ℤ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hsupp : ∀ x, x ∉ innerBoxSet c r → f x = 0)
    (hp : ∀ j ∈ js, p j ≠ 0) :
    ‖iterFourierCoeff c r f p‖ ≤
      (js.map fun j => (2 * r j) / (Real.pi * |(p j : ℝ)|)).prod *
        ‖iterFourierCoeff c r (iterPartialDeriv js f) p‖ := by
  induction js with
  | nil => simp [iterPartialDeriv]
  | cons j js ih =>
    have hpj : p j ≠ 0 := hp j (List.mem_cons_self ..)
    have hpjs : ∀ i ∈ js, p i ≠ 0 := fun i hi => hp i (List.mem_cons_of_mem j hi)
    have h1 := ih hpjs
    have h2 := iterFourierCoeff_ibp c r hr (iterPartialDeriv js f) p j
      (contDiff_iterPartialDeriv js hf) (iterPartialDeriv_eq_zero_of_outside js hsupp) hpj
    have hnorm2 : ‖iterFourierCoeff c r (iterPartialDeriv js f) p‖ =
        ((2 * r j) / (Real.pi * |(p j : ℝ)|)) *
          ‖iterFourierCoeff c r (partialDeriv j (iterPartialDeriv js f)) p‖ := by
      rw [h2, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by have := hr j; positivity),
        norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_intCast]
      congr 1
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hpabs : |(p j : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hpj)
      field_simp [hpi, hpabs]
      ring
    rw [hnorm2] at h1
    simpa [List.map_cons, List.prod_cons, iterPartialDeriv, mul_assoc, mul_left_comm, mul_comm] using h1

/-- Rapid decay of `iterFourierCoeff` in `freqWeight p`. -/
lemma norm_iterFourierCoeff_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {n : ℕ} (c r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (d : ℕ)
    (f : (Fin n → ℝ) → E) (p : Fin n → ℤ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hsupp : ∀ x, x ∉ innerBoxSet c r → f x = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ k ≤ n * d, ∀ x ∈ boxSet c r, ‖iteratedFDeriv ℝ k f x‖ ≤ M) :
    ‖iterFourierCoeff c r f p‖ * (freqWeight p) ^ d ≤
      (∏ j : Fin n, (max 1 (4 * r j / Real.pi)) ^ d) * M := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j => p j ≠ 0)
  let js : List (Fin n) := (S.toList).flatMap (fun j => List.replicate d j)
  have hjs_len : js.length ≤ n * d := by
    have h1 : js.length = S.card * d := by
      simp [js]
    rw [h1]
    have hSc : S.card ≤ n := by
      calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
        _ = n := Fintype.card_fin n
    exact Nat.mul_le_mul_right d hSc
  have hjs_hp : ∀ j ∈ js, p j ≠ 0 := by
    intro j hj
    simp only [js, List.mem_flatMap, Finset.mem_toList, List.mem_replicate] at hj
    rcases hj with ⟨i, hi, _, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  have hlist := norm_iterFourierCoeff_le_list c r hr js f p hf hsupp hjs_hp
  have hcoeff_bound : ‖iterFourierCoeff c r (iterPartialDeriv js f) p‖ ≤ M := by
    refine norm_iterFourierCoeff_le c r hr (iterPartialDeriv js f) p hM
      (contDiff_iterPartialDeriv js hf).continuous fun x hx => ?_
    exact (norm_iterPartialDeriv_le js hf x).trans (hbound js.length hjs_len x hx)
  have hprod_eval : (js.map fun j => (2 * r j) / (Real.pi * |(p j : ℝ)|)).prod =
      ∏ j ∈ S, ((2 * r j) / (Real.pi * |(p j : ℝ)|)) ^ d := by
    let φ : Fin n → ℝ := fun j => (2 * r j) / (Real.pi * |(p j : ℝ)|)
    have hmap : ∀ l : List (Fin n),
        ((l.flatMap fun j => List.replicate d j).map φ).prod = (l.map fun j => (φ j) ^ d).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a l ihl =>
        simp [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
          List.prod_replicate, ihl]
    change ((S.toList.flatMap fun j => List.replicate d j).map φ).prod = ∏ j ∈ S, (φ j) ^ d
    rw [hmap S.toList]
    have hlist_prod : ∀ s : Finset (Fin n), (s.toList.map fun j => (φ j) ^ d).prod = ∏ j ∈ s, (φ j) ^ d := by
      intro s
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    exact hlist_prod S
  have hfw_eq : (freqWeight p) ^ d = ∏ j ∈ S, (1 + |(p j : ℝ)|) ^ d := by
    rw [freqWeight, ← Finset.prod_pow]
    symm
    refine Finset.prod_subset (Finset.subset_univ S) fun j _ hj => ?_
    have hp0 : p j = 0 := by
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    simp [hp0]
  have hprod_mul : (∏ j ∈ S, ((2 * r j) / (Real.pi * |(p j : ℝ)|)) ^ d) *
      (∏ j ∈ S, (1 + |(p j : ℝ)|) ^ d) ≤
      ∏ j : Fin n, (max 1 (4 * r j / Real.pi)) ^ d := by
    rw [← Finset.prod_mul_distrib]
    have hstep : ∏ j ∈ S, (((2 * r j) / (Real.pi * |(p j : ℝ)|)) ^ d * (1 + |(p j : ℝ)|) ^ d) ≤
        ∏ j ∈ S, (max 1 (4 * r j / Real.pi)) ^ d := by
      refine Finset.prod_le_prod (fun j _ => by have := hr j; positivity) fun j hj => ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by have := hr j; positivity) ?_ d
      have hpj : p j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hge1 : (1 : ℝ) ≤ |(p j : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |p j| := Int.one_le_abs hpj
        exact_mod_cast h1
      have hle2 : 1 + |(p j : ℝ)| ≤ 2 * |(p j : ℝ)| := by linarith
      have hpi : 0 < Real.pi := Real.pi_pos
      have hrj : 0 < r j := hr j
      have hpabs : 0 < |(p j : ℝ)| := lt_of_lt_of_le zero_lt_one hge1
      calc (2 * r j) / (Real.pi * |(p j : ℝ)|) * (1 + |(p j : ℝ)|)
          ≤ (2 * r j) / (Real.pi * |(p j : ℝ)|) * (2 * |(p j : ℝ)|) :=
            mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = 4 * r j / Real.pi := by
            field_simp [hpi.ne', hpabs.ne']
            ring
        _ ≤ max 1 (4 * r j / Real.pi) := le_max_right _ _
    refine hstep.trans ?_
    have hsplit : ∏ j : Fin n, (max 1 (4 * r j / Real.pi)) ^ d =
        (∏ j ∈ S, (max 1 (4 * r j / Real.pi)) ^ d) *
        (∏ j ∈ Sᶜ, (max 1 (4 * r j / Real.pi)) ^ d) := by
      rw [Finset.prod_mul_prod_compl]
    rw [hsplit]
    have hge1 : 1 ≤ ∏ j ∈ Sᶜ, (max 1 (4 * r j / Real.pi)) ^ d :=
      Finset.one_le_prod fun j _ => one_le_pow₀ (le_max_left 1 _)
    have hnn : 0 ≤ ∏ j ∈ S, (max 1 (4 * r j / Real.pi)) ^ d :=
      Finset.prod_nonneg fun j _ => by positivity
    nlinarith
  rw [hprod_eval] at hlist
  have h1 : ‖iterFourierCoeff c r f p‖ ≤
      (∏ j ∈ S, ((2 * r j) / (Real.pi * |(p j : ℝ)|)) ^ d) * M :=
    hlist.trans (mul_le_mul_of_nonneg_left hcoeff_bound
      (Finset.prod_nonneg fun j _ => by have := hr j; positivity))
  have hfw0 : 0 ≤ (freqWeight p) ^ d := pow_nonneg (freqWeight_pos p).le d
  calc ‖iterFourierCoeff c r f p‖ * (freqWeight p) ^ d
      ≤ ((∏ j ∈ S, ((2 * r j) / (Real.pi * |(p j : ℝ)|)) ^ d) * M) * (freqWeight p) ^ d :=
        mul_le_mul_of_nonneg_right h1 hfw0
    _ = ((∏ j ∈ S, ((2 * r j) / (Real.pi * |(p j : ℝ)|)) ^ d) * (∏ j ∈ S, (1 + |(p j : ℝ)|) ^ d)) * M := by
        rw [hfw_eq]; ring
    _ ≤ (∏ j : Fin n, (max 1 (4 * r j / Real.pi)) ^ d) * M :=
        mul_le_mul_of_nonneg_right hprod_mul hM

set_option maxHeartbeats 800000 in
/-- Pointwise Fourier inversion for `ℂ`-valued smooth functions supported inside `innerBoxSet c r`. -/
lemma hasSum_iterFourierSeries_complex :
    ∀ {n : ℕ} (c r : Fin n → ℝ) (_hr : ∀ i, 0 < r i)
      (f : (Fin n → ℝ) → ℂ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ x, x ∉ innerBoxSet c r → f x = 0) →
      ∀ x ∈ boxSet c r,
        HasSum (fun p : Fin n → ℤ => cubeExp r p x * iterFourierCoeff c r f p) (f x)
  | 0, c, r, _, f, _, _, x, _ => by
    have huniq : x = ![] := Subsingleton.elim x ![]
    subst huniq
    have hsum := hasSum_fintype (fun p : Fin 0 → ℤ => cubeExp r p ![] * iterFourierCoeff c r f p)
    convert hsum using 1
    simp [cubeExp, iterFourierCoeff]
  | n + 1, c, r, hr, f, hf, hsupp, x, hx => by
    -- Summability of the full (n+1)-dimensional series from decay with d = 2
    have hM_exists : ∃ M ≥ 0, ∀ k ≤ (n + 1) * 2, ∀ y ∈ boxSet c r, ‖iteratedFDeriv ℝ k f y‖ ≤ M := by
      have hkc : IsCompact (boxSet c r) := isCompact_boxSet c r
      have hbd : ∀ k : ℕ, ∃ Mk ≥ 0, ∀ y ∈ boxSet c r, ‖iteratedFDeriv ℝ k f y‖ ≤ Mk := by
        intro k
        obtain ⟨Mk, hMk⟩ := hkc.exists_bound_of_continuousOn
          (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
        exact ⟨max Mk 0, le_max_right _ _, fun y hy => (hMk y hy).trans (le_max_left _ _)⟩
      choose Mk hMk0 hMk using hbd
      refine ⟨(Finset.range ((n + 1) * 2 + 1)).sup' ⟨0, by simp⟩ Mk, ?_, ?_⟩
      · exact le_trans (hMk0 0) (Finset.le_sup' Mk (by simp))
      · intro k hk y hy
        exact (hMk k y hy).trans (Finset.le_sup' Mk (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    obtain ⟨M, hM0, hM⟩ := hM_exists
    have hsumm : Summable (fun p : Fin (n + 1) → ℤ =>
        cubeExp r p x * iterFourierCoeff c r f p) := by
      refine Summable.of_norm_bounded
        ((summable_inv_freqWeight_sq (n + 1)).mul_left
          ((∏ j : Fin (n + 1), (max 1 (4 * r j / Real.pi)) ^ 2) * M)) fun p => ?_
      rw [norm_mul, norm_cubeExp, one_mul]
      have hdec := norm_iterFourierCoeff_decay c r hr 2 f p hf hsupp hM0 hM
      have hfw : 0 < (freqWeight p) ^ 2 := pow_pos (freqWeight_pos p) 2
      rw [inv_pow]
      exact (le_mul_inv_iff₀ hfw).mpr (by simpa [mul_comm] using hdec)
    -- Equivalence (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ)
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    rw [← e.hasSum_iff]
    have hsumm_e : Summable (fun pq : ℤ × (Fin n → ℤ) =>
        cubeExp r (e pq) x * iterFourierCoeff c r f (e pq)) :=
      e.summable_iff.mpr hsumm
    -- For each q : Fin n → ℤ, apply 1D Fourier inversion to t ↦ iterFourierCoeff (tail c) (tail r) (f (cons t ·)) q
    have h1D_inv : ∀ q : Fin n → ℤ,
        HasSum (fun m : ℤ =>
          fourier (T := 4 * r 0) m (x 0 : AddCircle (4 * r 0)) *
            iterFourierCoeff c r f (Fin.cons m q))
          (iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => f (Fin.cons (x 0) y)) q) := by
      intro q
      let g : ℝ → ℂ := fun t =>
        iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => f (Fin.cons t y)) q
      have hr0 : 0 < r 0 := hr 0
      have hT : Fact (0 < 4 * r 0) := ⟨by positivity⟩
      have hab : c 0 - 2 * r 0 < c 0 + 2 * r 0 := by linarith
      have hlen : (c 0 - 2 * r 0) + 4 * r 0 = c 0 + 2 * r 0 := by ring
      have hg_cont : Continuous g :=
        continuous_iterFourierCoeff_param (Fin.tail c) (Fin.tail r)
          (fun t y => f (Fin.cons t y)) q (hf.continuous.comp continuous_fin_cons)
      have hg_zero : ∀ t, t ∉ Set.Icc (c 0 - r 0) (c 0 + r 0) → g t = 0 := by
        intro t ht
        have h0 : (fun y => f (Fin.cons t y)) = 0 := by
          ext y
          apply hsupp
          intro hmem
          exact ht (hmem 0)
        simp only [g, h0]
        exact iterFourierCoeff_zero _ _ _
      have hg_end : g (c 0 - 2 * r 0) = g ((c 0 - 2 * r 0) + 4 * r 0) := by
        rw [hg_zero (c 0 - 2 * r 0) (by intro h; linarith [h.1]),
            hg_zero ((c 0 - 2 * r 0) + 4 * r 0) (by intro h; linarith [h.2])]
      let G : C(AddCircle (4 * r 0), ℂ) :=
        ⟨AddCircle.liftIco (4 * r 0) (c 0 - 2 * r 0) g,
          AddCircle.liftIco_continuous (p := 4 * r 0) hg_end hg_cont.continuousOn⟩
      have hG_coeff : ∀ m : ℤ, fourierCoeff G m = iterFourierCoeff c r f (Fin.cons m q) := by
        intro m
        change fourierCoeff (AddCircle.liftIco (4 * r 0) (c 0 - 2 * r 0) g) m = _
        rw [fourierCoeff_liftIco_eq]
        simp only [fourierCoeffOn_eq_integral, iterFourierCoeff, hlen]
        have h1 : (c 0 + 2 * r 0) - (c 0 - 2 * r 0) = 4 * r 0 := by ring
        rw [one_div]
        congr 1
        · rw [h1]
        · refine intervalIntegral.integral_congr fun t _ => ?_
          simp only [g, smul_eq_mul, fourier_coe_apply, Fin.cons_zero]
          congr 2
          push_cast
          ring
      have hG_summ : Summable (fourierCoeff G) := by
        have h1 : Summable (fun m : ℤ => cubeExp r (e (m, q)) x * iterFourierCoeff c r f (e (m, q))) :=
          hsumm_e.comp_injective (fun a b h => (Prod.mk.inj h).1)
        refine (h1.norm).of_norm_bounded_eventually (Eventually.of_forall fun m => ?_)
        rw [hG_coeff m, norm_mul, norm_cubeExp, one_mul]
        rfl
      have hpt := has_pointwise_sum_fourier_series_of_summable hG_summ (x 0 : AddCircle (4 * r 0))
      have hGx : G (x 0 : AddCircle (4 * r 0)) = g (x 0) := by
        have hx0 := hx 0
        rcases eq_or_lt_of_le hx0.2 with heq | hlt
        · have hcoe : ((c 0 + 2 * r 0 : ℝ) : AddCircle (4 * r 0)) =
              ((c 0 - 2 * r 0 : ℝ) : AddCircle (4 * r 0)) := by
            rw [← hlen]; exact AddCircle.coe_add_period (4 * r 0) (c 0 - 2 * r 0)
          simp only [G, ContinuousMap.coe_mk, heq, hcoe]
          rw [AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩]
          rw [← hlen, ← hg_end]
        · simp only [G, ContinuousMap.coe_mk]
          exact AddCircle.liftIco_coe_apply ⟨hx0.1, by linarith⟩
      rw [hGx] at hpt
      refine hpt.congr_fun fun m => ?_
      rw [hG_coeff m, smul_eq_mul, mul_comm]
    -- Now sum over q using IH on y ↦ f (Fin.cons (x 0) y)!
    have hIH : HasSum (fun q : Fin n → ℤ =>
        cubeExp (Fin.tail r) q (Fin.tail x) *
          iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => f (Fin.cons (x 0) y)) q)
        (f x) := by
      have hf_slice : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Fin n → ℝ => f (Fin.cons (x 0) y)) := by
        have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Fin n → ℝ => Fin.cons (α := fun _ => ℝ) (x 0) y) := by
          rw [contDiff_pi]
          intro i
          refine Fin.cases contDiff_const (fun k => contDiff_apply ℝ ℝ k) i
        exact hf.comp hcd
      have hsupp_slice : ∀ y, y ∉ innerBoxSet (Fin.tail c) (Fin.tail r) → f (Fin.cons (x 0) y) = 0 := by
        intro y hy
        apply hsupp
        intro hmem
        exact hy fun k => hmem k.succ
      have hres := hasSum_iterFourierSeries_complex (Fin.tail c) (Fin.tail r) (fun i => hr i.succ)
        (fun y => f (Fin.cons (x 0) y)) hf_slice hsupp_slice (Fin.tail x) (fun k => hx k.succ)
      simpa [Fin.cons_self_tail] using hres
    -- Combine double sum using `Summable.hasSum_iff` + `tsum_prod'`
    let F : ℤ × (Fin n → ℤ) → ℂ := fun pq => cubeExp r (e pq) x * iterFourierCoeff c r f (e pq)
    change HasSum F (f x)
    have hsummF : Summable F := hsumm_e
    rw [hsummF.hasSum_iff, hsummF.tsum_prod' (fun m => hsummF.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
    rw [Summable.tsum_comm (f := fun q m => F (m, q))
      (hsummF.comp_injective (Equiv.prodComm _ _).injective)]
    have hinner_eq : ∀ q : Fin n → ℤ,
        (∑' m : ℤ, F (m, q)) =
        cubeExp (Fin.tail r) q (Fin.tail x) *
          iterFourierCoeff (Fin.tail c) (Fin.tail r) (fun y => f (Fin.cons (x 0) y)) q := by
      intro q
      have hfac : ∀ m : ℤ, F (m, q) =
          cubeExp (Fin.tail r) q (Fin.tail x) *
            (fourier (T := 4 * r 0) m (x 0 : AddCircle (4 * r 0)) *
              iterFourierCoeff c r f (Fin.cons m q)) := by
        intro m
        have hce : cubeExp r (e (m, q)) x =
            fourier (T := 4 * r 0) m (x 0 : AddCircle (4 * r 0)) *
              cubeExp (Fin.tail r) q (Fin.tail x) := by
          simp only [cubeExp, Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero,
            Fin.cons_succ, Fin.tail]
          rfl
        change cubeExp r (e (m, q)) x * iterFourierCoeff c r f (e (m, q)) = _
        rw [hce]
        change (fourier m ↑(x 0) * cubeExp (Fin.tail r) q (Fin.tail x)) *
            iterFourierCoeff c r f (Fin.cons m q) = _
        ring
      simp_rw [hfac, tsum_mul_left, (h1D_inv q).tsum_eq]
    simp_rw [hinner_eq]
    exact hIH.tsum_eq

/-- Pointwise Fourier inversion for Banach-space-valued smooth functions supported inside `innerBoxSet c r`. -/
lemma hasSum_iterFourierSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {n : ℕ} (c r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (f : (Fin n → ℝ) → E)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hsupp : ∀ x, x ∉ innerBoxSet c r → f x = 0)
    (x : Fin n → ℝ) (hx : x ∈ boxSet c r) :
    HasSum (fun p : Fin n → ℤ => cubeExp r p x • iterFourierCoeff c r f p) (f x) := by
  -- Summability from decay with d = 2
  have hM_exists : ∃ M ≥ 0, ∀ k ≤ n * 2, ∀ y ∈ boxSet c r, ‖iteratedFDeriv ℝ k f y‖ ≤ M := by
    have hkc : IsCompact (boxSet c r) := isCompact_boxSet c r
    have hbd : ∀ k : ℕ, ∃ Mk ≥ 0, ∀ y ∈ boxSet c r, ‖iteratedFDeriv ℝ k f y‖ ≤ Mk := by
      intro k
      obtain ⟨Mk, hMk⟩ := hkc.exists_bound_of_continuousOn
        (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
      exact ⟨max Mk 0, le_max_right _ _, fun y hy => (hMk y hy).trans (le_max_left _ _)⟩
    choose Mk hMk0 hMk using hbd
    refine ⟨(Finset.range (n * 2 + 1)).sup' ⟨0, by simp⟩ Mk, ?_, ?_⟩
    · exact le_trans (hMk0 0) (Finset.le_sup' Mk (by simp))
    · intro k hk y hy
      exact (hMk k y hy).trans (Finset.le_sup' Mk (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  obtain ⟨M, hM0, hM⟩ := hM_exists
  have hsumm : Summable (fun p : Fin n → ℤ => cubeExp r p x • iterFourierCoeff c r f p) := by
    refine Summable.of_norm_bounded
      ((summable_inv_freqWeight_sq n).mul_left
        ((∏ j : Fin n, (max 1 (4 * r j / Real.pi)) ^ 2) * M)) fun p => ?_
    rw [norm_smul, norm_cubeExp, one_mul]
    have hdec := norm_iterFourierCoeff_decay c r hr 2 f p hf hsupp hM0 hM
    have hfw : 0 < (freqWeight p) ^ 2 := pow_pos (freqWeight_pos p) 2
    rw [inv_pow]
    exact (le_mul_inv_iff₀ hfw).mpr (by simpa [mul_comm] using hdec)
  rw [hsumm.hasSum_iff]
  refine eq_of_forall_dual_eq_complex fun ℓ => ?_
  rw [ℓ.map_tsum hsumm]
  have hℓf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ℓ ∘ f) :=
    (ℓ.restrictScalars ℝ).contDiff.comp hf
  have hℓsupp : ∀ y, y ∉ innerBoxSet c r → (ℓ ∘ f) y = 0 := fun y hy => by simp [hsupp y hy]
  have hpt := hasSum_iterFourierSeries_complex c r hr (ℓ ∘ f) hℓf hℓsupp x hx
  have hcongr : (fun p : Fin n → ℤ => ℓ (cubeExp r p x • iterFourierCoeff c r f p)) =
      fun p : Fin n → ℤ => cubeExp r p x * iterFourierCoeff c r (ℓ ∘ f) p := by
    ext p
    rw [map_smul, smul_eq_mul, iterFourierCoeff_comp_clm ℓ c r f p hf.continuous]
  rw [hcongr]
  exact hpt.tsum_eq

end BoxFourier

end OMA.S_mo_18566.FourierEngine

namespace OMA.S_mo_18566.Proof

open Filter Topology Set Complex MeasureTheory
open scoped BigOperators Real
open OMA.S_mo_18566.FourierEngine

section CubePOU

/-- A locally finite smooth partition of unity on an open set `U ⊆ Fin n → ℝ` subordinate to cubes,
together with matching cutoff functions `η i` equal to `1` on `innerBoxSet (c i) (fun _ => r i)`
and supported inside `boxSet (c i) (fun _ => r i) ⊆ U`. -/
structure CubePOU {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ)) where
  ι : Type
  enc : Encodable ι
  c : ι → (Fin n → ℝ)
  r : ι → ℝ
  hr : ∀ i, 0 < r i
  box_sub : ∀ i, boxSet (c i) (fun _ => r i) ⊆ (U : Set (Fin n → ℝ))
  χ : ι → (Fin n → ℝ) → ℝ
  η : ι → (Fin n → ℝ) → ℝ
  contDiff_χ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i)
  contDiff_η : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η i)
  χ_zero_outside : ∀ i x, x ∉ innerBoxSet (c i) (fun _ => r i) → χ i x = 0
  η_one_on_inner : ∀ i x, x ∈ innerBoxSet (c i) (fun _ => r i) → η i x = 1
  η_zero_outside : ∀ i x, x ∉ Metric.closedBall (c i) (3 * r i / 2) → η i x = 0
  locally_finite : ∀ K : CompactIn U,
    Set.Finite { i : ι | (K.1 ∩ boxSet (c i) (fun _ => r i)).Nonempty }
  sum_eq_one : ∀ x ∈ (U : Set (Fin n → ℝ)), ∑' i : ι, χ i x = 1

lemma mem_boxSet_iff_mem_closedBall {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) :
    x ∈ boxSet c (fun _ => r) ↔ x ∈ Metric.closedBall c (2 * r) := by
  simp only [boxSet, Set.mem_ofPred_eq, Set.mem_Icc, Metric.mem_closedBall,
    dist_pi_le_iff (by positivity : 0 ≤ 2 * r), Real.dist_eq, abs_le]
  constructor <;> intro h i <;> have hi := h i <;> constructor <;> linarith

lemma mem_innerBoxSet_iff_mem_closedBall {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) :
    x ∈ innerBoxSet c (fun _ => r) ↔ x ∈ Metric.closedBall c r := by
  simp only [innerBoxSet, Set.mem_ofPred_eq, Set.mem_Icc, Metric.mem_closedBall, dist_pi_le_iff hr.le,
    Real.dist_eq, abs_le]
  constructor <;> intro h i <;> have hi := h i <;> constructor <;> linarith

/-- Construct a `CubePOU` on any open set `U ⊆ Fin n → ℝ`. -/
noncomputable def makeCubePOU {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ)) : CubePOU U := by
  letI : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let Ke : CompactExhaustion U := CompactExhaustion.choice U
  let K : ℕ → Set (Fin n → ℝ) := fun m => Subtype.val '' (Ke m)
  have hKc : ∀ m, IsCompact (K m) := fun m => (Ke.isCompact m).image continuous_subtype_val
  have hKU : ∀ m, K m ⊆ (U : Set (Fin n → ℝ)) := fun m _ hx => by rcases hx with ⟨y, _, rfl⟩; exact y.2
  have hK_int : ∀ m, K m ⊆ interior (K (m + 1)) := by
    intro m x hx
    rcases hx with ⟨y, hy, rfl⟩
    have hopen : IsOpen (Subtype.val '' interior (Ke (m + 1))) :=
      U.isOpen.isOpenMap_subtype_val _ isOpen_interior
    have hsub : Subtype.val '' interior (Ke (m + 1)) ⊆ K (m + 1) :=
      Set.image_mono interior_subset
    have hmem : y.1 ∈ Subtype.val '' interior (Ke (m + 1)) :=
      ⟨y, Ke.subset_interior_succ m hy, rfl⟩
    exact interior_maximal hsub hopen hmem
  let shell : ℕ → Set (Fin n → ℝ) := fun m =>
    match m with
    | 0 => K 0
    | m + 1 => K (m + 1) \ interior (K m)
  let openShell : ℕ → Set (Fin n → ℝ) := fun m =>
    match m with
    | 0 => (U : Set (Fin n → ℝ))
    | 1 => (U : Set (Fin n → ℝ))
    | m + 2 => (U : Set (Fin n → ℝ)) \ K m
  have hshell_c : ∀ m, IsCompact (shell m) := by
    intro m
    cases m with
    | zero => exact hKc 0
    | succ m => exact (hKc (m + 1)).diff isOpen_interior
  have hopenShell : ∀ m, IsOpen (openShell m) := by
    intro m
    match m with
    | 0 => exact U.isOpen
    | 1 => exact U.isOpen
    | m + 2 => exact U.isOpen.sdiff (hKc m).isClosed
  have hshell_sub : ∀ m, shell m ⊆ openShell m := by
    intro m
    match m with
    | 0 => exact hKU 0
    | 1 => exact fun x hx => hKU 1 hx.1
    | m + 2 =>
      intro x hx
      refine ⟨hKU (m + 2) hx.1, fun hKm => hx.2 (hK_int m hKm)⟩
  have hopenShell_U : ∀ m, openShell m ⊆ (U : Set (Fin n → ℝ)) := by
    intro m
    match m with
    | 0 => exact Subset.rfl
    | 1 => exact Subset.rfl
    | m + 2 => exact sdiff_subset
  -- For each shell m, pick a finite list of (c, r) with r > 0, closedBall c (2*r) ⊆ openShell m,
  -- and balls (c, r/2) covering shell m.
  have hfin_cover : ∀ m : ℕ, ∃ l : List ((Fin n → ℝ) × ℝ),
      (∀ p ∈ l, 0 < p.2 ∧ Metric.closedBall p.1 (2 * p.2) ⊆ openShell m) ∧
      shell m ⊆ ⋃ p ∈ l, Metric.ball p.1 (p.2 / 2) := by
    intro m
    have hrad : ∀ x : Fin n → ℝ, x ∈ shell m →
        ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (2 * r) ⊆ openShell m := by
      intro x hx
      rcases Metric.isOpen_iff.mp (hopenShell m) x (hshell_sub m hx) with ⟨ε, hε, hball⟩
      refine ⟨ε / 3, by positivity, ?_⟩
      exact (Metric.closedBall_subset_ball (by linarith)).trans hball
    let rad : (Fin n → ℝ) → ℝ := fun x =>
      open Classical in
      if hx : x ∈ shell m then Classical.choose (hrad x hx) else 1
    have hrad_pos : ∀ x ∈ shell m, 0 < rad x := fun x hx => by
      simp only [rad, dif_pos hx]
      exact (Classical.choose_spec (hrad x hx)).1
    have hrad_sub : ∀ x ∈ shell m, Metric.closedBall x (2 * rad x) ⊆ openShell m := fun x hx => by
      simp only [rad, dif_pos hx]
      exact (Classical.choose_spec (hrad x hx)).2
    have hcov : shell m ⊆ ⋃ x ∈ shell m, Metric.ball x (rad x / 2) := by
      intro x hx
      exact Set.mem_biUnion hx (Metric.mem_ball_self (by have := hrad_pos x hx; positivity))
    rcases (hshell_c m).elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball) hcov with ⟨t, htsub, htfin, htcov⟩
    refine ⟨htfin.toFinset.toList.map fun x => (x, rad x), ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
      have hxs : x ∈ shell m := htsub ((Set.Finite.mem_toFinset htfin).mp (Finset.mem_toList.mp hx))
      exact ⟨hrad_pos x hxs, hrad_sub x hxs⟩
    · intro x hx
      rcases Set.mem_iUnion₂.mp (htcov hx) with ⟨y, hy, hxy⟩
      exact Set.mem_biUnion
        (List.mem_map.mpr ⟨y, Finset.mem_toList.mpr ((Set.Finite.mem_toFinset htfin).mpr hy), rfl⟩)
        hxy
  let lists : ℕ → List ((Fin n → ℝ) × ℝ) := fun m => Classical.choose (hfin_cover m)
  have hlists_spec : ∀ m, (∀ p ∈ lists m, 0 < p.2 ∧ Metric.closedBall p.1 (2 * p.2) ⊆ openShell m) ∧
      shell m ⊆ ⋃ p ∈ lists m, Metric.ball p.1 (p.2 / 2) :=
    fun m => Classical.choose_spec (hfin_cover m)
  let ι : Type := Σ m : ℕ, Fin (lists m).length
  let c : ι → (Fin n → ℝ) := fun i => ((lists i.1).get i.2).1
  let r : ι → ℝ := fun i => ((lists i.1).get i.2).2
  have hr : ∀ i : ι, 0 < r i := fun i => ((hlists_spec i.1).1 _ (List.get_mem _ _)).1
  have hball_sub_shell : ∀ i : ι, Metric.closedBall (c i) (2 * r i) ⊆ openShell i.1 :=
    fun i => ((hlists_spec i.1).1 _ (List.get_mem _ _)).2
  have hbox_sub : ∀ i : ι, boxSet (c i) (fun _ => r i) ⊆ (U : Set (Fin n → ℝ)) := by
    intro i x hx
    rw [mem_boxSet_iff_mem_closedBall (c i) (hr i)] at hx
    exact hopenShell_U i.1 (hball_sub_shell i hx)
  -- Local finiteness on compacts
  have hlocfin : ∀ L : CompactIn U,
      Set.Finite { i : ι | (L.1 ∩ boxSet (c i) (fun _ => r i)).Nonempty } := by
    intro L
    -- Find M with L.1 ⊆ K M
    let L' : Set U := Subtype.val ⁻¹' L.1
    have hL' : IsCompact L' := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' L' = L.1 := by
        ext x
        simp only [L', Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨L.2.2 hx, hx⟩⟩
      exact himg ▸ L.2.1
    have hcovL : L' ⊆ ⋃ m : ℕ, interior (Ke (m + 1)) := by
      intro x _
      rcases Set.mem_iUnion.mp (Ke.iUnion_eq.symm ▸ Set.mem_univ x) with ⟨m, hm⟩
      exact Set.mem_iUnion.mpr ⟨m, Ke.subset_interior_succ m hm⟩
    rcases hL'.elim_finite_subcover (fun m => interior (Ke (m + 1))) (fun _ => isOpen_interior) hcovL with
      ⟨t, ht⟩
    let M := t.sup (· + 1)
    have hLM : L.1 ⊆ K M := by
      intro x hx
      rcases Set.mem_iUnion₂.mp (ht (show (⟨x, L.2.2 hx⟩ : U) ∈ L' from hx)) with ⟨j, hj, hxj⟩
      exact ⟨⟨x, L.2.2 hx⟩, Ke.subset (Finset.le_sup (f := (· + 1)) hj) (interior_subset hxj), rfl⟩
    have hsub_fin : { i : ι | (L.1 ∩ boxSet (c i) (fun _ => r i)).Nonempty } ⊆
        ⋃ m ∈ Finset.range (M + 2), (fun k : Fin (lists m).length => (⟨m, k⟩ : ι)) '' Set.univ := by
      intro i ⟨x, hxL, hxbox⟩
      rw [mem_boxSet_iff_mem_closedBall (c i) (hr i)] at hxbox
      have hxsh : x ∈ openShell i.1 := hball_sub_shell i hxbox
      have hlt : i.1 < M + 2 := by
        by_contra hge
        push Not at hge
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
        have hi1 : i.1 = (M + d) + 2 := by omega
        rw [hi1] at hxsh
        have hxKM : x ∈ K (M + d) := by
          rcases hLM hxL with ⟨y, hy, rfl⟩
          exact ⟨y, Ke.subset (Nat.le_add_right M d) hy, rfl⟩
        exact hxsh.2 hxKM
      exact Set.mem_biUnion (Finset.mem_range.mpr hlt) ⟨i.2, Set.mem_univ _, rfl⟩
    exact ((Finset.range (M + 2)).finite_toSet.biUnion fun m _ =>
      (Set.finite_univ.image _)).subset hsub_fin
  -- Covering of U by open balls (c i, r i / 2)
  have hcover_U : ∀ x ∈ (U : Set (Fin n → ℝ)), ∃ i : ι, x ∈ Metric.ball (c i) (r i / 2) := by
    intro x hxU
    have hex : ∃ m, x ∈ K m := by
      rcases Set.mem_iUnion.mp (Ke.iUnion_eq.symm ▸ Set.mem_univ (⟨x, hxU⟩ : U)) with ⟨m, hm⟩
      exact ⟨m, ⟨⟨x, hxU⟩, hm, rfl⟩⟩
    classical
    let m₀ := Nat.find hex
    have hm₀ : x ∈ K m₀ := Nat.find_spec hex
    have hx_shell : x ∈ shell m₀ := by
      cases hm : m₀ with
      | zero => simpa [shell, hm] using hm₀
      | succ k =>
        refine ⟨by simpa [hm] using hm₀, fun hint => ?_⟩
        have hlt : k < m₀ := by omega
        exact Nat.find_min hex hlt (interior_subset hint)
    rcases Set.mem_iUnion₂.mp ((hlists_spec m₀).2 hx_shell) with ⟨p, hp, hxp⟩
    rcases List.get_of_mem hp with ⟨k, rfl⟩
    exact ⟨⟨m₀, k⟩, hxp⟩
  -- Define bump functions b i and η i
  let b : ∀ i : ι, ContDiffBump (c i) := fun i =>
    ⟨r i / 2, r i, by have := hr i; positivity, by have := hr i; linarith⟩
  let ηb : ∀ i : ι, ContDiffBump (c i) := fun i =>
    ⟨r i, 3 * r i / 2, hr i, by have := hr i; linarith⟩
  let S_sum : (Fin n → ℝ) → ℝ := fun x => ∑' i : ι, b i x
  -- For any point x ∈ U, find a compact neighborhood W ⊆ U and finite set F of active indices
  have hloc_active : ∀ x ∈ (U : Set (Fin n → ℝ)), ∃ W ∈ 𝓝 x, ∃ F : Finset ι,
      W ⊆ (U : Set (Fin n → ℝ)) ∧ ∀ i ∉ F, ∀ y ∈ W, b i y = 0 := by
    intro x hxU
    rcases Metric.isOpen_iff.mp U.isOpen x hxU with ⟨ε, hε, hball⟩
    let L : CompactIn U := ⟨Metric.closedBall x (ε / 2), isCompact_closedBall _ _,
      (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
    let F : Finset ι := (hlocfin L).toFinset
    refine ⟨Metric.closedBall x (ε / 2), Metric.closedBall_mem_nhds x (half_pos hε), F, L.2.2, ?_⟩
    intro i hi y hy
    by_contra hne
    have hsupp : y ∈ Function.support (b i) := hne
    rw [(b i).support_eq] at hsupp
    have hybox : y ∈ boxSet (c i) (fun _ => r i) := by
      rw [mem_boxSet_iff_mem_closedBall (c i) (hr i)]
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr i]) hsupp)
    exact hi ((Set.Finite.mem_toFinset _).mpr ⟨y, hy, hybox⟩)
  have hS_pos : ∀ x ∈ (U : Set (Fin n → ℝ)), 1 ≤ S_sum x := by
    intro x hxU
    rcases hloc_active x hxU with ⟨W, hW, F, _, hzero⟩
    rcases hcover_U x hxU with ⟨i₀, hi₀⟩
    have hbi₀ : b i₀ x = 1 := (b i₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hi₀)
    have hmemF : i₀ ∈ F := by
      by_contra hnot
      have := hzero i₀ hnot x (mem_of_mem_nhds hW)
      linarith
    have hsum_eq : S_sum x = ∑ i ∈ F, b i x := by
      refine tsum_eq_sum fun i hi => hzero i hi x (mem_of_mem_nhds hW)
    rw [hsum_eq]
    have hle : b i₀ x ≤ ∑ i ∈ F, b i x :=
      Finset.single_le_sum (fun i _ => (b i).nonneg) hmemF
    linarith
  have hS_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S_sum (U : Set (Fin n → ℝ)) := by
    intro x hxU
    rcases hloc_active x hxU with ⟨W, hW, F, _, hzero⟩
    have hEq : S_sum =ᶠ[𝓝 x] fun y => ∑ i ∈ F, b i y := by
      filter_upwards [hW] with y hy
      exact tsum_eq_sum fun i hi => hzero i hi y hy
    have hcdF : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ∑ i ∈ F, b i y) x :=
      ContDiffAt.sum fun i _ => (b i).contDiffAt
    exact (hcdF.congr_of_eventuallyEq hEq).contDiffWithinAt
  let χ : ι → (Fin n → ℝ) → ℝ := fun i x =>
    open Classical in
    if x ∈ (U : Set (Fin n → ℝ)) then b i x / S_sum x else 0
  have hχ_zero : ∀ i x, x ∉ innerBoxSet (c i) (fun _ => r i) → χ i x = 0 := by
    intro i x hx
    simp only [χ]
    split_ifs with hxU
    · have hnot : x ∉ Metric.closedBall (c i) (r i) := by
        rwa [← mem_innerBoxSet_iff_mem_closedBall (c i) (hr i)]
      have hbi0 : b i x = 0 := by
        by_contra hne
        have : x ∈ Function.support (b i) := hne
        rw [(b i).support_eq] at this
        exact hnot (Metric.ball_subset_closedBall this)
      simp [hbi0]
    · rfl
  have hχ_cd : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ (U : Set (Fin n → ℝ))
    · have hEq : χ i =ᶠ[𝓝 x] fun y => b i y / S_sum y := by
        filter_upwards [U.isOpen.mem_nhds hxU] with y hy
        simp [χ, hy]
      have hdiv : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => b i y / S_sum y) x :=
        (b i).contDiffAt.div (hS_cd.contDiffAt (U.isOpen.mem_nhds hxU)) (by linarith [hS_pos x hxU])
      exact hdiv.congr_of_eventuallyEq hEq
    · have hnot : x ∉ innerBoxSet (c i) (fun _ => r i) := by
        intro hmem
        apply hxU
        apply hbox_sub i
        intro k
        have hk := hmem k
        have hr0 := hr i
        exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
      have hopen : IsOpen (innerBoxSet (c i) (fun _ => r i))ᶜ :=
        (isClosed_innerBoxSet _ _).isOpen_compl
      have hEq : χ i =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hnot] with y hy
        exact hχ_zero i y hy
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  have hsum_one : ∀ x ∈ (U : Set (Fin n → ℝ)), ∑' i : ι, χ i x = 1 := by
    intro x hxU
    rcases hloc_active x hxU with ⟨W, hW, F, _, hzero⟩
    have hsum_χ : (∑' i : ι, χ i x) = ∑ i ∈ F, χ i x := by
      refine tsum_eq_sum fun i hi => ?_
      simp [χ, hxU, hzero i hi x (mem_of_mem_nhds hW)]
    have hsum_b : S_sum x = ∑ i ∈ F, b i x :=
      tsum_eq_sum fun i hi => hzero i hi x (mem_of_mem_nhds hW)
    rw [hsum_χ]
    simp only [χ, if_pos hxU, ← Finset.sum_div, ← hsum_b]
    exact div_self (by linarith [hS_pos x hxU])
  refine
    { ι := ι
      enc := inferInstance
      c := c
      r := r
      hr := hr
      box_sub := hbox_sub
      χ := χ
      η := fun i x => ηb i x
      contDiff_χ := hχ_cd
      contDiff_η := fun i => (ηb i).contDiff
      χ_zero_outside := hχ_zero
      η_one_on_inner := fun i x hx =>
        (ηb i).one_of_mem_closedBall ((mem_innerBoxSet_iff_mem_closedBall (c i) (hr i) x).mp hx)
      η_zero_outside := fun i x hx => by
        by_contra hne
        have : x ∈ Function.support (ηb i) := hne
        rw [(ηb i).support_eq] at this
        exact hx (Metric.ball_subset_closedBall this)
      locally_finite := hlocfin
      sum_eq_one := hsum_one }

end CubePOU

section GlobalFourierExpansion

variable {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}

/-- The compact cube `boxSet (P.c i) (fun _ => P.r i)` as a `CompactIn U`. -/
def CubePOU.boxCompact (P : CubePOU U) (i : P.ι) : CompactIn U :=
  ⟨boxSet (P.c i) (fun _ => P.r i), isCompact_boxSet _ _, P.box_sub i⟩

/-- The `i`-th cutoff Fourier basis function `φ_{i,p}(x) = η_i(x) * cubeExp (r_i) p x`. -/
noncomputable def CubePOU.basis (P : CubePOU U) (i : P.ι) (p : Fin n → ℤ) : SmoothFun U ℂ where
  toFun x := (P.η i x.1 : ℂ) * cubeExp (fun _ => P.r i) p x.1
  contDiffOn := by
    have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : Fin n → ℝ => (P.η i x : ℂ) * cubeExp (fun _ => P.r i) p x) :=
      (Complex.ofRealCLM.contDiff.comp (P.contDiff_η i)).mul (contDiff_cubeExp _ p)
    refine hcd.contDiffOn.congr fun x hx => ?_
    simp [extendZero, hx]

lemma CubePOU.basis_vanish_outside (P : CubePOU U) (i : P.ι) (p : Fin n → ℤ)
    (K : CompactIn U) (hdisj : Disjoint K.1 (boxSet (P.c i) (fun _ => P.r i))) (k : ℕ) :
    smoothSeminorm U ℂ K k (P.basis i p) = 0 ∧
      smoothSeminorm U ℂ K k (conjSmooth (P.basis i p)) = 0 := by
  have hopen : IsOpen (Metric.closedBall (P.c i) (3 * P.r i / 2))ᶜ :=
    Metric.isClosed_closedBall.isOpen_compl
  have hsub : K.1 ⊆ (Metric.closedBall (P.c i) (3 * P.r i / 2))ᶜ := by
    intro x hxK hmem
    have hbox : x ∈ boxSet (P.c i) (fun _ => P.r i) := by
      rw [mem_boxSet_iff_mem_closedBall (P.c i) (P.hr i)]
      exact Metric.closedBall_subset_closedBall (by linarith [P.hr i]) hmem
    exact Set.disjoint_left.mp hdisj hxK hbox
  constructor
  · refine smoothSeminorm_eq_zero_of_eventuallyEq k (P.basis i p) fun x hx => ?_
    filter_upwards [hopen.mem_nhds (hsub hx), U.isOpen.mem_nhds (K.2.2 hx)] with y hy hyU
    simp [extendZero, hyU, CubePOU.basis, P.η_zero_outside i y hy]
  · refine smoothSeminorm_eq_zero_of_eventuallyEq k (conjSmooth (P.basis i p)) fun x hx => ?_
    filter_upwards [hopen.mem_nhds (hsub hx), U.isOpen.mem_nhds (K.2.2 hx)] with y hy hyU
    simp [extendZero, hyU, conjSmooth, CubePOU.basis, P.η_zero_outside i y hy]

/-- Global `C^k` bound for `fun x => (P.η i x : ℂ) * cubeExp (fun _ => P.r i) p x`. -/
lemma CubePOU.norm_iteratedFDeriv_basis_full_le (P : CubePOU U) (i : P.ι) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Fin n → ℤ) (x : Fin n → ℝ),
      ‖iteratedFDeriv ℝ k (fun y => (P.η i y : ℂ) * cubeExp (fun _ => P.r i) p y) x‖ ≤
        C * (freqWeight p) ^ k := by
  let fη : (Fin n → ℝ) → ℂ := fun y => (P.η i y : ℂ)
  have hfη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fη :=
    Complex.ofRealCLM.contDiff.comp (P.contDiff_η i)
  -- Bound derivatives of fη globally (it vanishes outside compact closedBall (c i) (3 r i / 2))
  have hη_bound : ∀ j : ℕ, ∃ M ≥ 0, ∀ x : Fin n → ℝ, ‖iteratedFDeriv ℝ j fη x‖ ≤ M := by
    intro j
    have hKc : IsCompact (boxSet (P.c i) (fun _ => P.r i)) := isCompact_boxSet _ _
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
      (hfη.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ boxSet (P.c i) (fun _ => P.r i)
    · exact (hM x hx).trans (le_max_left _ _)
    · have hopen : IsOpen (Metric.closedBall (P.c i) (3 * P.r i / 2))ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      have hxout : x ∈ (Metric.closedBall (P.c i) (3 * P.r i / 2))ᶜ := by
        intro hmem
        apply hx
        rw [mem_boxSet_iff_mem_closedBall (P.c i) (P.hr i)]
        exact Metric.closedBall_subset_closedBall (by linarith [P.hr i]) hmem
      have hEq : fη =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hxout] with y hy
        simp [fη, P.η_zero_outside i y hy]
      rw [(hEq.iteratedFDeriv ℝ j).eq_of_nhds]
      simp
  choose Mη hMη0 hMη using hη_bound
  let R : ℝ := ∑ _ : Fin n, Real.pi / (2 * P.r i)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => by have := P.hr i; positivity
  let C : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Mη j * R ^ (k - j)
  refine ⟨C, Finset.sum_nonneg fun j _ => by have := hMη0 j; positivity, fun p x => ?_⟩
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := k) hfη
    (contDiff_cubeExp (fun _ => P.r i) p) x (by exact_mod_cast le_top)
  refine hleib.trans ?_
  calc ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j fη x‖ *
        ‖iteratedFDeriv ℝ (k - j) (cubeExp (fun _ => P.r i) p) x‖
      ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Mη j *
        (R ^ (k - j) * (freqWeight p) ^ k) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hce := norm_iteratedFDeriv_cubeExp_le (r := fun _ => P.r i) (fun _ => P.hr i) (k - j) p x
        have hpow : (freqWeight p) ^ (k - j) ≤ (freqWeight p) ^ k :=
          pow_le_pow_right₀ (one_le_freqWeight p) (Nat.sub_le k j)
        have hce' : ‖iteratedFDeriv ℝ (k - j) (cubeExp (fun _ => P.r i) p) x‖ ≤
            R ^ (k - j) * (freqWeight p) ^ k :=
          hce.trans (mul_le_mul_of_nonneg_left hpow (pow_nonneg hR0 _))
        have h1 : (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j fη x‖ ≤ (k.choose j : ℝ) * Mη j :=
          mul_le_mul_of_nonneg_left (hMη j x) (Nat.cast_nonneg _)
        exact mul_le_mul h1 hce' (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hMη0 j))
    _ = C * (freqWeight p) ^ k := by
        simp only [C, Finset.sum_mul, mul_assoc]

lemma CubePOU.basis_seminorm_le (P : CubePOU U) (i : P.ι) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : CompactIn U) (p : Fin n → ℤ),
      smoothSeminorm U ℂ K k (P.basis i p) ≤ C * (freqWeight p) ^ k ∧
      smoothSeminorm U ℂ K k (conjSmooth (P.basis i p)) ≤ C * (freqWeight p) ^ k := by
  obtain ⟨C, hC0, hC⟩ := P.norm_iteratedFDeriv_basis_full_le i k
  refine ⟨C, hC0, fun K p => ⟨?_, ?_⟩⟩
  · refine smoothSeminorm_le_of_forall K k (P.basis i p)
      (mul_nonneg hC0 (pow_nonneg (freqWeight_pos p).le k)) fun x hx => ?_
    have hEq : extendZero (U : Set (Fin n → ℝ)) (P.basis i p).toFun =ᶠ[𝓝 x]
        fun y => (P.η i y : ℂ) * cubeExp (fun _ => P.r i) p y := by
      filter_upwards [U.isOpen.mem_nhds (K.2.2 hx)] with y hy
      simp [extendZero, hy, CubePOU.basis]
    rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hC p x
  · refine smoothSeminorm_le_of_forall K k (conjSmooth (P.basis i p))
      (mul_nonneg hC0 (pow_nonneg (freqWeight_pos p).le k)) fun x hx => ?_
    have hEq : extendZero (U : Set (Fin n → ℝ)) (conjSmooth (P.basis i p)).toFun =ᶠ[𝓝 x]
        Complex.conjCLE.toContinuousLinearMap ∘
          (fun y => (P.η i y : ℂ) * cubeExp (fun _ => P.r i) p y) := by
      filter_upwards [U.isOpen.mem_nhds (K.2.2 hx)] with y hy
      simp [extendZero, hy, conjSmooth, CubePOU.basis]
    rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds]
    have hcd : ContDiffAt ℝ (k : WithTop ℕ∞)
        (fun y => (P.η i y : ℂ) * cubeExp (fun _ => P.r i) p y) x :=
      ((Complex.ofRealCLM.contDiff.comp (P.contDiff_η i)).mul
        (contDiff_cubeExp _ p)).contDiffAt.of_le (by exact_mod_cast le_top)
    rw [Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left hcd le_rfl]
    have hnorm : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
    calc ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap _‖
        ≤ ‖Complex.conjCLE.toContinuousLinearMap‖ *
            ‖iteratedFDeriv ℝ k (fun y => (P.η i y : ℂ) * cubeExp (fun _ => P.r i) p y) x‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * (C * (freqWeight p) ^ k) :=
          mul_le_mul hnorm (hC p x) (norm_nonneg _) zero_le_one
      _ = C * (freqWeight p) ^ k := one_mul _

/-- The `i`-th localized piece `χ_i • u` extended by zero to all of `Fin n → ℝ`. -/
noncomputable def CubePOU.piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : CubePOU U) (i : P.ι) (u : SmoothFun U E) (x : Fin n → ℝ) : E :=
  (P.χ i x : ℂ) • extendZero (U : Set (Fin n → ℝ)) u.toFun x

lemma CubePOU.piece_zero_outside {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : CubePOU U) (i : P.ι) (u : SmoothFun U E) (x : Fin n → ℝ)
    (hx : x ∉ innerBoxSet (P.c i) (fun _ => P.r i)) :
    P.piece i u x = 0 := by
  simp [CubePOU.piece, P.χ_zero_outside i x hx]

lemma CubePOU.contDiff_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : CubePOU U) (i : P.ι) (u : SmoothFun U E) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (P.piece i u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hxU : x ∈ (U : Set (Fin n → ℝ))
  · exact ((Complex.ofRealCLM.contDiff.comp (P.contDiff_χ i)).contDiffAt).smul
      (u.contDiffOn.contDiffAt (U.isOpen.mem_nhds hxU))
  · have hnot : x ∉ innerBoxSet (P.c i) (fun _ => P.r i) := by
      intro hmem
      apply hxU
      apply P.box_sub i
      intro k
      have hk := hmem k
      have hri := P.hr i
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hopen : IsOpen (innerBoxSet (P.c i) (fun _ => P.r i))ᶜ :=
      (isClosed_innerBoxSet _ _).isOpen_compl
    have hEq : P.piece i u =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with y hy
      exact P.piece_zero_outside i u y hy
    exact contDiffAt_const.congr_of_eventuallyEq hEq

/-- The `i`-th localized piece `χ_i • u` as an element of `SmoothFun U E`. -/
noncomputable def CubePOU.pieceSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : CubePOU U) (i : P.ι) (u : SmoothFun U E) : SmoothFun U E where
  toFun x := (P.χ i x.1 : ℂ) • u.toFun x
  contDiffOn := by
    refine (P.contDiff_piece i u).contDiffOn.congr fun x hx => ?_
    simp [extendZero, hx, CubePOU.piece]

lemma CubePOU.norm_iteratedFDeriv_piece_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : CubePOU U) (i : P.ι) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothFun U E) (x : Fin n → ℝ),
      x ∈ boxSet (P.c i) (fun _ => P.r i) →
      ‖iteratedFDeriv ℝ k (P.piece i u) x‖ ≤
        C * (Finset.range (k + 1)).sup (fun j => smoothSeminorm U E (P.boxCompact i) j) u := by
  let fχ : (Fin n → ℝ) → ℂ := fun y => (P.χ i y : ℂ)
  have hfχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fχ :=
    Complex.ofRealCLM.contDiff.comp (P.contDiff_χ i)
  have hχ_bound : ∀ j : ℕ, ∃ M ≥ 0, ∀ x ∈ boxSet (P.c i) (fun _ => P.r i),
      ‖iteratedFDeriv ℝ j fχ x‖ ≤ M := by
    intro j
    obtain ⟨M, hM⟩ := (isCompact_boxSet (P.c i) (fun _ => P.r i)).exists_bound_of_continuousOn
      (hfχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
  choose Mχ hMχ0 hMχ using hχ_bound
  let C : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Mχ j
  refine ⟨C, Finset.sum_nonneg fun j _ => by have := hMχ0 j; positivity, fun u x hx => ?_⟩
  have hxU : x ∈ (U : Set (Fin n → ℝ)) := P.box_sub i hx
  have hleib := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) (n := k)
    hfχ.contDiffOn u.contDiffOn U.isOpen.uniqueDiffOn hxU (by exact_mod_cast le_top)
  simp_rw [iteratedFDerivWithin_of_isOpen _ U.isOpen hxU] at hleib
  refine hleib.trans ?_
  calc ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j fχ x‖ *
        ‖iteratedFDeriv ℝ (k - j) (extendZero (U : Set (Fin n → ℝ)) u.toFun) x‖
      ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Mχ j *
        (Finset.range (k + 1)).sup (fun m => smoothSeminorm U E (P.boxCompact i) m) u := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 : (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j fχ x‖ ≤ (k.choose j : ℝ) * Mχ j :=
          mul_le_mul_of_nonneg_left (hMχ j x hx) (Nat.cast_nonneg _)
        have h2 : ‖iteratedFDeriv ℝ (k - j) (extendZero (U : Set (Fin n → ℝ)) u.toFun) x‖ ≤
            (Finset.range (k + 1)).sup (fun m => smoothSeminorm U E (P.boxCompact i) m) u := by
          have hmem : k - j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le k j))
          exact (norm_iteratedFDeriv_le_smoothSeminorm (P.boxCompact i) (k - j) u hx).trans
            (Seminorm.le_def.mp
              (Finset.le_sup (f := fun m => smoothSeminorm U E (P.boxCompact i) m) hmem) u)
        exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hMχ0 j))
    _ = C * (Finset.range (k + 1)).sup (fun j => smoothSeminorm U E (P.boxCompact i) j) u := by
        simp only [C, Finset.sum_mul]

/-- The `(i, p)`-th Fourier coefficient of `u : SmoothFun U E`. -/
noncomputable def CubePOU.coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : CubePOU U) (i : P.ι) (p : Fin n → ℤ) (u : SmoothFun U E) : E :=
  iterFourierCoeff (P.c i) (fun _ => P.r i) (P.piece i u) p

lemma CubePOU.coeff_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (P : CubePOU U) (i : P.ι) (p : Fin n → ℤ) (u v : SmoothFun U E) :
    P.coeff i p (u + v) = P.coeff i p u + P.coeff i p v := by
  have h : P.piece i (u + v) = P.piece i u + P.piece i v := by
    ext x
    simp [CubePOU.piece, extendZero_add, smul_add]
  simp only [CubePOU.coeff, h]
  exact iterFourierCoeff_add _ _ _ _ p (P.contDiff_piece i u).continuous (P.contDiff_piece i v).continuous

lemma CubePOU.coeff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (P : CubePOU U) (i : P.ι) (p : Fin n → ℤ) (c : ℂ) (u : SmoothFun U E) :
    P.coeff i p (c • u) = c • P.coeff i p u := by
  have h : P.piece i (c • u) = fun x => c • P.piece i u x := by
    ext x
    simp only [CubePOU.piece, extendZero_smul, Pi.smul_apply]
    exact smul_comm _ _ _
  simp only [CubePOU.coeff, h]
  exact iterFourierCoeff_smul c _ _ _ p (P.contDiff_piece i u).continuous

lemma CubePOU.coeff_pureTensor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (P : CubePOU U) (i : P.ι) (p : Fin n → ℤ) (φ : SmoothFun U ℂ) (e : E) :
    P.coeff i p (pureTensor U φ e) = P.coeff i p φ • e := by
  let L : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e
  have h : P.piece i (pureTensor U φ e) = L ∘ P.piece i φ := by
    ext x
    by_cases hx : x ∈ (U : Set (Fin n → ℝ))
    · simp only [CubePOU.piece, extendZero_of_mem hx, pureTensor, Function.comp_apply, L,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, mul_smul]
    · simp only [CubePOU.piece, extendZero_of_not_mem hx, smul_zero, Function.comp_apply, map_zero]
  simp only [CubePOU.coeff, h]
  rw [← iterFourierCoeff_comp_clm L _ _ _ p (P.contDiff_piece i φ).continuous]
  simp [L]

lemma extendZero_finset_sum {V E α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : TopologicalSpace.Opens V} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset α) (f : α → SmoothFun U E) (y : V) :
    extendZero (U : Set V) (∑ a ∈ s, f a).toFun y = ∑ a ∈ s, extendZero (U : Set V) (f a).toFun y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extendZero_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, extendZero_add, Pi.add_apply, Finset.sum_insert ha, ih]

lemma CubePOU.coeff_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (P : CubePOU U) (i : P.ι) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothFun U E) (p : Fin n → ℤ),
      ‖P.coeff i p u‖ * (freqWeight p) ^ d ≤
        C * (Finset.range (n * d + 1)).sup (fun k => smoothSeminorm U E (P.boxCompact i) k) u := by
  have hbound_k : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ (u : SmoothFun U E) (x : Fin n → ℝ),
      x ∈ boxSet (P.c i) (fun _ => P.r i) →
      ‖iteratedFDeriv ℝ k (P.piece i u) x‖ ≤
        Ck * (Finset.range (k + 1)).sup (fun j => smoothSeminorm U E (P.boxCompact i) j) u :=
    fun k => P.norm_iteratedFDeriv_piece_le i k
  choose Ck hCk0 hCk using hbound_k
  let Cmax : ℝ := (Finset.range (n * d + 1)).sup' ⟨0, by simp⟩ Ck
  have hCmax0 : 0 ≤ Cmax := (hCk0 0).trans (Finset.le_sup' Ck (by simp))
  let D : ℝ := ∏ _ : Fin n, (max 1 (4 * P.r i / Real.pi)) ^ d
  have hD0 : 0 ≤ D := Finset.prod_nonneg fun _ _ => by positivity
  refine ⟨D * Cmax, mul_nonneg hD0 hCmax0, fun u p => ?_⟩
  let q : Seminorm ℂ (SmoothFun U E) :=
    (Finset.range (n * d + 1)).sup (fun k => smoothSeminorm U E (P.boxCompact i) k)
  have hM : ∀ k ≤ n * d, ∀ x ∈ boxSet (P.c i) (fun _ => P.r i),
      ‖iteratedFDeriv ℝ k (P.piece i u) x‖ ≤ Cmax * q u := by
    intro k hk x hx
    have h1 := hCk k u x hx
    have hCk_le : Ck k ≤ Cmax := Finset.le_sup' Ck (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have hsup_le : (Finset.range (k + 1)).sup (fun j => smoothSeminorm U E (P.boxCompact i) j) u ≤ q u :=
      Seminorm.le_def.mp (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hk))) u
    exact h1.trans (mul_le_mul hCk_le hsup_le (apply_nonneg _ _) hCmax0)
  have hdec := norm_iterFourierCoeff_decay (P.c i) (fun _ => P.r i) (fun _ => P.hr i) d
    (P.piece i u) p (P.contDiff_piece i u) (P.piece_zero_outside i u)
    (mul_nonneg hCmax0 (apply_nonneg _ _)) hM
  simpa [CubePOU.coeff, D, q, mul_assoc] using hdec

/-- Iterated Fréchet derivative of a finite sum of `C^k` functions. -/
lemma iteratedFDeriv_finset_sum {V E α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) (f : α → V → E) (k : ℕ) (x : V)
    (hf : ∀ a ∈ s, ContDiffAt ℝ (k : WithTop ℕ∞) (f a) x) :
    iteratedFDeriv ℝ k (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, iteratedFDeriv ℝ k (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change iteratedFDeriv ℝ k (fun _ : V => (0 : E)) x = 0
    simp
  | insert a t ha ih =>
    have hfa : ContDiffAt ℝ (k : WithTop ℕ∞) (f a) x := hf a (Finset.mem_insert_self a t)
    have hft : ∀ b ∈ t, ContDiffAt ℝ (k : WithTop ℕ∞) (f b) x :=
      fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hsum_cd : ContDiffAt ℝ (k : WithTop ℕ∞) (fun y => ∑ b ∈ t, f b y) x :=
      ContDiffAt.sum hft
    have hfun : (fun y => ∑ b ∈ insert a t, f b y) = f a + fun y => ∑ b ∈ t, f b y := by
      ext y
      simp [Finset.sum_insert ha]
    rw [hfun, iteratedFDeriv_add_apply hfa hsum_cd, ih hft, Finset.sum_insert ha]

/-- Convergence of the Fourier series of `P.pieceSmooth i u` in `SmoothFun U E`. -/
lemma CubePOU.hasSum_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (P : CubePOU U) (i : P.ι) (u : SmoothFun U E) :
    HasSum (fun p : Fin n → ℤ => pureTensor U (P.basis i p) (P.coeff i p u))
      (P.pieceSmooth i u) := by
  let term : (Fin n → ℤ) → (Fin n → ℝ) → E := fun p x =>
    ((P.η i x : ℂ) * cubeExp (fun _ => P.r i) p x) • P.coeff i p u
  have hterm_cd : ∀ p, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (term p) := fun p =>
    ((Complex.ofRealCLM.contDiff.comp (P.contDiff_η i)).mul (contDiff_cubeExp _ p)).smul
      contDiff_const
  -- Uniform summable derivative bounds for `term p`
  have hv_exists : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ (p : Fin n → ℤ) (x : Fin n → ℝ),
      ‖iteratedFDeriv ℝ k (term p) x‖ ≤ Ck * (freqWeight p)⁻¹ ^ 2 := by
    intro k
    obtain ⟨Cb, hCb0, hCb⟩ := P.norm_iteratedFDeriv_basis_full_le i k
    obtain ⟨Cc, hCc0, hCc⟩ := P.coeff_decay (E := E) i (k + 2)
    let M := Cc * (Finset.range (n * (k + 2) + 1)).sup (fun j => smoothSeminorm U E (P.boxCompact i) j) u
    have hM0 : 0 ≤ M := mul_nonneg hCc0 (apply_nonneg _ _)
    refine ⟨Cb * M, mul_nonneg hCb0 hM0, fun p x => ?_⟩
    let L : ℂ →L[ℝ] E := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (P.coeff i p u)).restrictScalars ℝ
    have hbase_cd : ContDiffAt ℝ (k : WithTop ℕ∞)
        (fun y => (P.η i y : ℂ) * cubeExp (fun _ => P.r i) p y) x :=
      ((Complex.ofRealCLM.contDiff.comp (P.contDiff_η i)).mul
        (contDiff_cubeExp _ p)).contDiffAt.of_le (by exact_mod_cast le_top)
    have hterm_eq : term p = L ∘ fun y => (P.η i y : ℂ) * cubeExp (fun _ => P.r i) p y := by
      ext y; simp [term, L]
    rw [hterm_eq, L.iteratedFDeriv_comp_left hbase_cd le_rfl]
    have hL : ‖L‖ ≤ ‖P.coeff i p u‖ := by
      refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _) fun z => ?_
      simp [L, norm_smul, mul_comm]
    have h1 : ‖L.compContinuousMultilinearMap _‖ ≤
        ‖P.coeff i p u‖ * (Cb * (freqWeight p) ^ k) :=
      (L.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul hL (hCb p x) (norm_nonneg _) (norm_nonneg _))
    have hdec : ‖P.coeff i p u‖ * (freqWeight p) ^ (k + 2) ≤ M := hCc u p
    have hfw : 0 < freqWeight p := freqWeight_pos p
    have h2 : ‖P.coeff i p u‖ * (freqWeight p) ^ k ≤ M * (freqWeight p)⁻¹ ^ 2 := by
      rw [inv_pow, le_mul_inv_iff₀ (pow_pos hfw 2)]
      calc ‖P.coeff i p u‖ * (freqWeight p) ^ k * (freqWeight p) ^ 2
          = ‖P.coeff i p u‖ * (freqWeight p) ^ (k + 2) := by ring
        _ ≤ M := hdec
    calc ‖L.compContinuousMultilinearMap _‖
        ≤ ‖P.coeff i p u‖ * (Cb * (freqWeight p) ^ k) := h1
      _ = Cb * (‖P.coeff i p u‖ * (freqWeight p) ^ k) := by ring
      _ ≤ Cb * (M * (freqWeight p)⁻¹ ^ 2) := mul_le_mul_of_nonneg_left h2 hCb0
      _ = (Cb * M) * (freqWeight p)⁻¹ ^ 2 := by ring
  choose Ck hCk0 hCk using hv_exists
  let v : ℕ → (Fin n → ℤ) → ℝ := fun k p => Ck k * (freqWeight p)⁻¹ ^ 2
  have hv_summ : ∀ k : ℕ, Summable (v k) := fun k =>
    (summable_inv_freqWeight_sq n).mul_left (Ck k)
  -- Pointwise identity: `P.piece i u x = ∑' p, term p x` for all `x : Fin n → ℝ`
  have hpt_eq : P.piece i u = fun x => ∑' p : Fin n → ℤ, term p x := by
    ext x
    by_cases hx : x ∈ boxSet (P.c i) (fun _ => P.r i)
    · have hinv := hasSum_iterFourierSeries (P.c i) (fun _ => P.r i) (fun _ => P.hr i)
        (P.piece i u) (P.contDiff_piece i u) (P.piece_zero_outside i u) x hx
      have hmul := ((P.η i x : ℂ) • ContinuousLinearMap.id ℂ E).hasSum hinv
      have hterm_eq : (fun p => ((P.η i x : ℂ) • ContinuousLinearMap.id ℂ E)
          (cubeExp (fun _ => P.r i) p x • iterFourierCoeff (P.c i) (fun _ => P.r i) (P.piece i u) p)) =
          fun p => term p x := by
        ext p
        simp only [term, CubePOU.coeff, smul_apply, ContinuousLinearMap.id_apply, mul_smul]
      rw [hterm_eq] at hmul
      have hη_piece : ((P.η i x : ℂ) • ContinuousLinearMap.id ℂ E) (P.piece i u x) = P.piece i u x := by
        simp only [smul_apply, ContinuousLinearMap.id_apply]
        by_cases hxin : x ∈ innerBoxSet (P.c i) (fun _ => P.r i)
        · simp [P.η_one_on_inner i x hxin]
        · simp [P.piece_zero_outside i u x hxin]
      rw [hη_piece] at hmul
      exact hmul.tsum_eq.symm
    · have hnotball : x ∉ Metric.closedBall (P.c i) (3 * P.r i / 2) := by
        intro hmem
        apply hx
        rw [mem_boxSet_iff_mem_closedBall (P.c i) (P.hr i)]
        exact Metric.closedBall_subset_closedBall (by linarith [P.hr i]) hmem
      have hnotin : x ∉ innerBoxSet (P.c i) (fun _ => P.r i) := by
        intro hmem
        apply hnotball
        exact Metric.closedBall_subset_closedBall (by linarith [P.hr i])
          ((mem_innerBoxSet_iff_mem_closedBall (P.c i) (P.hr i) x).mp hmem)
      simp [P.piece_zero_outside i u x hnotin, term, P.η_zero_outside i x hnotball]
  -- Now prove convergence in `SmoothFun U E` using `iteratedFDeriv_tsum`!
  rw [HasSum, (withSeminorms_smoothSeminormFamily U E).tendsto_nhds]
  intro ⟨K, k⟩ ε hε
  -- For any Finset s, `iteratedFDeriv ℝ k (piece - ∑_{p∈s} term p) x = ∑'_{p∉s} iteratedFDeriv ℝ k (term p) x`
  have htsum_deriv : ∀ x : Fin n → ℝ,
      iteratedFDeriv ℝ k (P.piece i u) x = ∑' p : Fin n → ℤ, iteratedFDeriv ℝ k (term p) x := by
    intro x
    rw [hpt_eq]
    exact iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) hterm_cd (fun m _ => hv_summ m)
      (fun m p y _ => hCk m p y) (by exact_mod_cast le_top) x
  have htail_tendsto : Tendsto (fun s : Finset (Fin n → ℤ) => ∑ p ∈ s, v k p) atTop (𝓝 (∑' p, v k p)) :=
    (hv_summ k).hasSum
  have hsub_tendsto : Tendsto (fun s : Finset (Fin n → ℤ) => (∑' p, v k p) - ∑ p ∈ s, v k p) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑' p, v k p)).sub htail_tendsto
  have hev : ∀ᶠ s : Finset (Fin n → ℤ) in atTop, (∑' p, v k p) - ∑ p ∈ s, v k p < ε := by
    filter_upwards [hsub_tendsto (Iio_mem_nhds hε)] with s hs
    exact hs
  filter_upwards [hev] with s hs
  change smoothSeminorm U E K k ((∑ p ∈ s, pureTensor U (P.basis i p) (P.coeff i p u)) -
      P.pieceSmooth i u) < ε
  have hle : smoothSeminorm U E K k ((∑ p ∈ s, pureTensor U (P.basis i p) (P.coeff i p u)) -
      P.pieceSmooth i u) ≤ (∑' p, v k p) - ∑ p ∈ s, v k p := by
    refine smoothSeminorm_le_of_forall K k _ ?_ fun x hx => ?_
    · have hsum_le : ∑ p ∈ s, v k p ≤ ∑' p, v k p :=
        (hv_summ k).sum_le_tsum s (fun p _ => mul_nonneg (hCk0 k) (by positivity))
      linarith
    have hEq : extendZero (U : Set (Fin n → ℝ))
        ((∑ p ∈ s, pureTensor U (P.basis i p) (P.coeff i p u)) - P.pieceSmooth i u).toFun =ᶠ[𝓝 x]
        fun y => (∑ p ∈ s, term p y) - P.piece i u y := by
      filter_upwards [U.isOpen.mem_nhds (K.2.2 hx)] with y hy
      rw [extendZero_sub, Pi.sub_apply, extendZero_finset_sum]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp [extendZero_of_mem hy, pureTensor, CubePOU.basis, term]
      · simp [extendZero_of_mem hy, CubePOU.pieceSmooth, CubePOU.piece]
    rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds]
    have hcd1 : ContDiffAt ℝ (k : WithTop ℕ∞) (fun y => ∑ p ∈ s, term p y) x :=
      (ContDiff.sum fun p _ => (hterm_cd p).of_le (by exact_mod_cast le_top)).contDiffAt
    have hcd2 : ContDiffAt ℝ (k : WithTop ℕ∞) (P.piece i u) x :=
      (P.contDiff_piece i u).contDiffAt.of_le (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ k ((fun y => ∑ p ∈ s, term p y) - P.piece i u) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply hcd1 hcd2, htsum_deriv x]
    have hsum_deriv : iteratedFDeriv ℝ k (fun y => ∑ p ∈ s, term p y) x =
        ∑ p ∈ s, iteratedFDeriv ℝ k (term p) x :=
      iteratedFDeriv_finset_sum s term k x (fun p _ => (hterm_cd p).contDiffAt.of_le (by exact_mod_cast le_top))
    rw [hsum_deriv]
    have hsumm_d : Summable (fun p : Fin n → ℤ => iteratedFDeriv ℝ k (term p) x) :=
      Summable.of_norm_bounded (hv_summ k) (fun p => hCk k p x)
    have hsplit := hsumm_d.sum_add_tsum_compl (s := s)
    let sc : Set (Fin n → ℤ) := (s : Set (Fin n → ℤ))ᶜ
    have hdiff : (∑ p ∈ s, iteratedFDeriv ℝ k (term p) x) -
        (∑' p : Fin n → ℤ, iteratedFDeriv ℝ k (term p) x) =
        -(∑' p : sc, iteratedFDeriv ℝ k (term p.1) x) := by
      rw [← hsplit]; abel
    rw [hdiff, norm_neg]
    have hsumm_sub : Summable (fun p : sc => v k p.1) := (hv_summ k).subtype sc
    have hsumm_norm_sub : Summable (fun p : sc => ‖iteratedFDeriv ℝ k (term p.1) x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hCk k p.1 x) hsumm_sub
    have hnorm_le : ‖∑' p : sc, iteratedFDeriv ℝ k (term p.1) x‖ ≤
        ∑' p : sc, v k p.1 :=
      (norm_tsum_le_tsum_norm hsumm_norm_sub).trans
        (Summable.tsum_le_tsum (fun p => hCk k p.1 x) hsumm_norm_sub hsumm_sub)
    have hv_split := (hv_summ k).sum_add_tsum_compl (s := s)
    linarith
  exact hle.trans_lt hs

/-- Convergence of the partition of unity expansion `∑ i, P.pieceSmooth i u = u` in `SmoothFun U E`. -/
lemma CubePOU.hasSum_pieces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : CubePOU U) (u : SmoothFun U E) :
    HasSum (fun i : P.ι => P.pieceSmooth i u) u := by
  classical
  rw [HasSum, (withSeminorms_smoothSeminormFamily U E).tendsto_nhds]
  intro ⟨K, k⟩ ε hε
  let F : Finset P.ι := (P.locally_finite K).toFinset
  refine eventually_atTop.mpr ⟨F, fun s hs => ?_⟩
  change smoothSeminorm U E K k ((∑ i ∈ s, P.pieceSmooth i u) - u) < ε
  have hzero : smoothSeminorm U E K k ((∑ i ∈ s, P.pieceSmooth i u) - u) = 0 := by
    refine smoothSeminorm_eq_zero_of_eventuallyEq k _ fun x hx => ?_
    -- Find a compact neighborhood L ⊆ U of x
    rcases Metric.isOpen_iff.mp U.isOpen x (K.2.2 hx) with ⟨δ, hδ, hball⟩
    let L : CompactIn U := ⟨Metric.closedBall x (δ / 2), isCompact_closedBall _ _,
      (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
    -- Even better: for each i ∉ s, since i ∉ F, x ∉ boxSet i, so `innerBoxSet i` is closed and disjoint from x!
    -- Wait: we need a SINGLE open neighborhood of x avoiding ALL `innerBoxSet i` for `i ∉ s`!
    -- Use `FL := (P.locally_finite L).toFinset`: outside `FL`, `χ i = 0` on ALL of `L`!
    -- And for `i ∈ FL \ s`, `i ∉ F`, so `x ∉ boxSet i`, hence `x ∈ (innerBoxSet i)ᶜ` (open), finite intersection!
    let FL : Finset P.ι := (P.locally_finite L).toFinset
    let W : Set (Fin n → ℝ) :=
      Metric.ball x (δ / 2) ∩ ⋂ i ∈ FL \ s, (innerBoxSet (P.c i) (fun _ => P.r i))ᶜ
    have hW_open : IsOpen W :=
      Metric.isOpen_ball.inter (isOpen_biInter_finset fun i _ => (isClosed_innerBoxSet _ _).isOpen_compl)
    have hxW : x ∈ W := by
      refine ⟨Metric.mem_ball_self (half_pos hδ), Set.mem_iInter₂.mpr fun i hi => ?_⟩
      have hiNotS : i ∉ s := (Finset.mem_sdiff.mp hi).2
      have hiNotF : i ∉ F := fun h => hiNotS (hs h)
      intro hmem
      apply hiNotF
      rw [Set.Finite.mem_toFinset]
      refine ⟨x, hx, ?_⟩
      intro j
      have hj := hmem j
      have hri := P.hr i
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    filter_upwards [hW_open.mem_nhds hxW] with y hy
    have hyU : y ∈ (U : Set (Fin n → ℝ)) := L.2.2 (Metric.ball_subset_closedBall hy.1)
    have hsum_eval : extendZero (U : Set (Fin n → ℝ)) (∑ i ∈ s, P.pieceSmooth i u).toFun y =
        (∑ i ∈ s, (P.χ i y : ℂ)) • u.toFun ⟨y, hyU⟩ := by
      rw [extendZero_finset_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [extendZero_of_mem hyU, CubePOU.pieceSmooth]
    have hsum_one : ∑ i ∈ s, P.χ i y = 1 := by
      have htsum : ∑' i : P.ι, P.χ i y = 1 := P.sum_eq_one y hyU
      rw [← htsum]
      symm
      refine tsum_eq_sum fun i hi => ?_
      by_cases hiFL : i ∈ FL
      · have hnot : y ∉ innerBoxSet (P.c i) (fun _ => P.r i) :=
          Set.mem_iInter₂.mp hy.2 i (Finset.mem_sdiff.mpr ⟨hiFL, hi⟩)
        exact P.χ_zero_outside i y hnot
      · have hnotbox : y ∉ boxSet (P.c i) (fun _ => P.r i) := by
          intro hbox
          exact hiFL ((Set.Finite.mem_toFinset _).mpr ⟨y, Metric.ball_subset_closedBall hy.1, hbox⟩)
        have hnotin : y ∉ innerBoxSet (P.c i) (fun _ => P.r i) := by
          intro hin
          apply hnotbox
          intro j
          have hj := hin j
          have hri := P.hr i
          exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
        exact P.χ_zero_outside i y hnotin
    rw [extendZero_sub, Pi.sub_apply, hsum_eval, extendZero_of_mem hyU]
    have hsumC : (∑ i ∈ s, (P.χ i y : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hsum_one, Complex.ofReal_one]
    rw [hsumC, one_smul, sub_self]
    rfl
  rw [hzero]
  exact hε

/-- Density of pure tensors: two continuous additive maps on `SmoothFun U E` into a T2 space
that agree on all `pureTensor U φ e` are equal. -/
lemma eq_of_eq_on_pureTensor {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    (L₁ L₂ : SmoothFun U E →+ G) (hL₁ : Continuous L₁) (hL₂ : Continuous L₂)
    (heq : ∀ (φ : SmoothFun U ℂ) (e : E), L₁ (pureTensor U φ e) = L₂ (pureTensor U φ e)) :
    L₁ = L₂ := by
  let P := makeCubePOU U
  ext u
  have hpiece : ∀ i : P.ι, L₁ (P.pieceSmooth i u) = L₂ (P.pieceSmooth i u) := by
    intro i
    have hs1 : HasSum (fun p => L₁ (pureTensor U (P.basis i p) (P.coeff i p u)))
        (L₁ (P.pieceSmooth i u)) := (P.hasSum_piece i u).map L₁ hL₁
    have hs2 : HasSum (fun p => L₂ (pureTensor U (P.basis i p) (P.coeff i p u)))
        (L₂ (P.pieceSmooth i u)) := (P.hasSum_piece i u).map L₂ hL₂
    simp_rw [heq] at hs1
    exact hs1.unique hs2
  have hs1 : HasSum (fun i => L₁ (P.pieceSmooth i u)) (L₁ u) := (P.hasSum_pieces u).map L₁ hL₁
  have hs2 : HasSum (fun i => L₂ (P.pieceSmooth i u)) (L₂ u) := (P.hasSum_pieces u).map L₂ hL₂
  simp_rw [hpiece] at hs1
  exact hs1.unique hs2

end GlobalFourierExpansion

end OMA.S_mo_18566.Proof

namespace OMA.S_mo_18566.Proof

open Filter Topology Set Complex MeasureTheory
open scoped BigOperators Real
open OMA.S_mo_18566.FourierEngine

section ProductFourierExpansion

/-- Linear isometry equivalence `(Fin n → ℝ) × (Fin n → ℝ) ≃ₗᵢ[ℝ] (Fin (n + n) → ℝ)` via `Fin.append`. -/
noncomputable def prodAppendLIE (n : ℕ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₗᵢ[ℝ] (Fin (n + n) → ℝ) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun z => (fun i => z (Fin.castAdd n i), fun i => z (Fin.natAdd n i))
      map_add' := fun p q => by
        ext k
        refine Fin.addCases (fun i => by simp only [Pi.add_apply, Fin.append_left]; rfl)
          (fun i => by simp only [Pi.add_apply, Fin.append_right]; rfl) k
      map_smul' := fun c p => by
        ext k
        refine Fin.addCases (fun i => by simp only [Pi.smul_apply, smul_eq_mul, Fin.append_left]; rfl)
          (fun i => by simp only [Pi.smul_apply, smul_eq_mul, Fin.append_right]; rfl) k
      left_inv := fun ⟨x, y⟩ => by
        ext i
        · simp only [Fin.append_left]
        · simp only [Fin.append_right]
      right_inv := fun z => by
        ext k
        refine Fin.addCases (fun i => by simp only [Fin.append_left])
          (fun i => by simp only [Fin.append_right]) k }
    (fun p => by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg p)]
      intro k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left]
        exact (norm_le_pi_norm p.1 i).trans (le_max_left _ _)
      · simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right]
        exact (norm_le_pi_norm p.2 i).trans (le_max_right _ _))
    (fun z => by
      refine max_le ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
        intro i
        exact norm_le_pi_norm z (Fin.castAdd n i)
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
        intro i
        exact norm_le_pi_norm z (Fin.natAdd n i))

lemma freqWeight_append {n m : ℕ} (p : Fin n → ℤ) (q : Fin m → ℤ) :
    freqWeight (Fin.append p q) = freqWeight p * freqWeight q := by
  simp only [freqWeight, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => by simp only [Fin.append_left]
  · refine Finset.prod_congr rfl fun i _ => by simp only [Fin.append_right]

lemma cubeExp_append {n m : ℕ} (r₁ : Fin n → ℝ) (r₂ : Fin m → ℝ)
    (p : Fin n → ℤ) (q : Fin m → ℤ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    cubeExp (Fin.append r₁ r₂) (Fin.append p q) (Fin.append x y) =
      cubeExp r₁ p x * cubeExp r₂ q y := by
  simp only [cubeExp, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hr : Fin.append r₁ r₂ (Fin.castAdd m i) = r₁ i := Fin.append_left r₁ r₂ i
    have hp : Fin.append p q (Fin.castAdd m i) = p i := Fin.append_left p q i
    have hx : Fin.append x y (Fin.castAdd m i) = x i := Fin.append_left x y i
    rw [hp, hx]
    generalize Fin.append r₁ r₂ (Fin.castAdd m i) = a at hr ⊢
    subst hr
    rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hr : Fin.append r₁ r₂ (Fin.natAdd n i) = r₂ i := Fin.append_right r₁ r₂ i
    have hp : Fin.append p q (Fin.natAdd n i) = q i := Fin.append_right p q i
    have hy : Fin.append x y (Fin.natAdd n i) = y i := Fin.append_right x y i
    rw [hp, hy]
    generalize Fin.append r₁ r₂ (Fin.natAdd n i) = a at hr ⊢
    subst hr
    rfl

variable {n : ℕ} {X Y : TopologicalSpace.Opens (Fin n → ℝ)}

def prodBoxCompact (PX : CubePOU X) (PY : CubePOU Y) (i : PX.ι) (j : PY.ι) :
    CompactIn (prodOpens X Y) :=
  ⟨boxSet (PX.c i) (fun _ => PX.r i) ×ˢ boxSet (PY.c j) (fun _ => PY.r j),
    (isCompact_boxSet _ _).prod (isCompact_boxSet _ _),
    Set.prod_mono (PX.box_sub i) (PY.box_sub j)⟩

/-- Localized `(i, j)`-th piece of `f : SmoothFun (prodOpens X Y) ℂ` pushed to `Fin (n + n) → ℝ`. -/
noncomputable def prodPiece (PX : CubePOU X) (PY : CubePOU Y) (i : PX.ι) (j : PY.ι)
    (f : SmoothFun (prodOpens X Y) ℂ) (z : Fin (n + n) → ℝ) : ℂ :=
  let xy := (prodAppendLIE n).symm z
  (PX.χ i xy.1 : ℂ) * (PY.χ j xy.2 : ℂ) * extendZero (prodOpens X Y : Set _) f.toFun xy

lemma prodPiece_zero_outside (PX : CubePOU X) (PY : CubePOU Y) (i : PX.ι) (j : PY.ι)
    (f : SmoothFun (prodOpens X Y) ℂ) (z : Fin (n + n) → ℝ)
    (hz : z ∉ innerBoxSet (Fin.append (PX.c i) (PY.c j))
      (Fin.append (fun _ => PX.r i) (fun _ => PY.r j))) :
    prodPiece PX PY i j f z = 0 := by
  have hnot : ¬(((prodAppendLIE n).symm z).1 ∈ innerBoxSet (PX.c i) (fun _ => PX.r i) ∧
      ((prodAppendLIE n).symm z).2 ∈ innerBoxSet (PY.c j) (fun _ => PY.r j)) := by
    rintro ⟨h1, h2⟩
    apply hz
    intro k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · simp only [Fin.append_left]; exact h1 a
    · simp only [Fin.append_right]; exact h2 b
  rw [not_and_or] at hnot
  rcases hnot with h1 | h2
  · simp [prodPiece, PX.χ_zero_outside i _ h1]
  · simp [prodPiece, PY.χ_zero_outside j _ h2]

lemma contDiff_prodPiece (PX : CubePOU X) (PY : CubePOU Y) (i : PX.ι) (j : PY.ι)
    (f : SmoothFun (prodOpens X Y) ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (prodPiece PX PY i j f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let xy := (prodAppendLIE n).symm z
  by_cases hxy : xy ∈ (prodOpens X Y : Set _)
  · have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun w => (PX.χ i ((prodAppendLIE n).symm w).1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        ((PX.contDiff_χ i).comp (contDiff_fst.comp (prodAppendLIE n).symm.contDiff))
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun w => (PY.χ j ((prodAppendLIE n).symm w).2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        ((PY.contDiff_χ j).comp (contDiff_snd.comp (prodAppendLIE n).symm.contDiff))
    have h3 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun w => extendZero (prodOpens X Y : Set _) f.toFun ((prodAppendLIE n).symm w)) z :=
      (f.contDiffOn.contDiffAt ((prodOpens X Y).isOpen.mem_nhds hxy)).comp z
        (prodAppendLIE n).symm.contDiff.contDiffAt
    exact (h1.contDiffAt.mul h2.contDiffAt).mul h3
  · have hnot : z ∉ innerBoxSet (Fin.append (PX.c i) (PY.c j))
        (Fin.append (fun _ => PX.r i) (fun _ => PY.r j)) := by
      intro hmem
      apply hxy
      constructor
      · apply PX.box_sub i
        intro a
        have ha := hmem (Fin.castAdd n a)
        simp only [Fin.append_left] at ha
        have hri := PX.hr i
        change z (Fin.castAdd n a) ∈ Set.Icc (PX.c i a - 2 * PX.r i) (PX.c i a + 2 * PX.r i)
        exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
      · apply PY.box_sub j
        intro b
        have hb := hmem (Fin.natAdd n b)
        simp only [Fin.append_right] at hb
        have hrj := PY.hr j
        change z (Fin.natAdd n b) ∈ Set.Icc (PY.c j b - 2 * PY.r j) (PY.c j b + 2 * PY.r j)
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hopen : IsOpen (innerBoxSet (Fin.append (PX.c i) (PY.c j))
        (Fin.append (fun _ => PX.r i) (fun _ => PY.r j)))ᶜ :=
      (isClosed_innerBoxSet _ _).isOpen_compl
    have hEq : prodPiece PX PY i j f =ᶠ[𝓝 z] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with w hw
      exact prodPiece_zero_outside PX PY i j f w hw
    exact contDiffAt_const.congr_of_eventuallyEq hEq

noncomputable def prodPieceSmooth (PX : CubePOU X) (PY : CubePOU Y) (i : PX.ι) (j : PY.ι)
    (f : SmoothFun (prodOpens X Y) ℂ) : SmoothFun (prodOpens X Y) ℂ where
  toFun p := (PX.χ i p.1.1 : ℂ) * (PY.χ j p.1.2 : ℂ) * f.toFun p
  contDiffOn := by
    have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => prodPiece PX PY i j f (prodAppendLIE n p)) :=
      (contDiff_prodPiece PX PY i j f).comp (prodAppendLIE n).contDiff
    refine hcd.contDiffOn.congr fun p hp => ?_
    simp [extendZero, hp, prodPiece]

noncomputable def prodCoeff (PX : CubePOU X) (PY : CubePOU Y) (i : PX.ι) (j : PY.ι)
    (p q : Fin n → ℤ) (f : SmoothFun (prodOpens X Y) ℂ) : ℂ :=
  iterFourierCoeff (Fin.append (PX.c i) (PY.c j))
    (Fin.append (fun _ => PX.r i) (fun _ => PY.r j))
    (prodPiece PX PY i j f) (Fin.append p q)

lemma prodCoeff_add (PX : CubePOU X) (PY : CubePOU Y) (i : PX.ι) (j : PY.ι)
    (p q : Fin n → ℤ) (f g : SmoothFun (prodOpens X Y) ℂ) :
    prodCoeff PX PY i j p q (f + g) = prodCoeff PX PY i j p q f + prodCoeff PX PY i j p q g := by
  have h : prodPiece PX PY i j (f + g) = prodPiece PX PY i j f + prodPiece PX PY i j g := by
    ext z
    simp [prodPiece, extendZero_add, mul_add]
  simp only [prodCoeff, h]
  exact iterFourierCoeff_add _ _ _ _ _
    (contDiff_prodPiece PX PY i j f).continuous (contDiff_prodPiece PX PY i j g).continuous

lemma prodCoeff_smul (PX : CubePOU X) (PY : CubePOU Y) (i : PX.ι) (j : PY.ι)
    (p q : Fin n → ℤ) (c : ℂ) (f : SmoothFun (prodOpens X Y) ℂ) :
    prodCoeff PX PY i j p q (c • f) = c * prodCoeff PX PY i j p q f := by
  have h : prodPiece PX PY i j (c • f) = fun z => c • prodPiece PX PY i j f z := by
    ext z
    simp only [prodPiece, extendZero_smul, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [prodCoeff, h]
  simpa [smul_eq_mul] using iterFourierCoeff_smul c _ _ _ _ (contDiff_prodPiece PX PY i j f).continuous

lemma prodCoeff_decay (PX : CubePOU X) (PY : CubePOU Y) (i : PX.ι) (j : PY.ι) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : SmoothFun (prodOpens X Y) ℂ) (p q : Fin n → ℤ),
      ‖prodCoeff PX PY i j p q f‖ * (freqWeight p * freqWeight q) ^ d ≤
        C * (Finset.range ((n + n) * d + 1)).sup
          (fun k => smoothSeminorm (prodOpens X Y) ℂ (prodBoxCompact PX PY i j) k) f := by
  let cXY := Fin.append (PX.c i) (PY.c j)
  let rXY : Fin (n + n) → ℝ := Fin.append (fun _ : Fin n => PX.r i) (fun _ : Fin n => PY.r j)
  have hrXY : ∀ k, 0 < rXY k := fun k =>
    Fin.addCases (fun _ => by simp only [rXY, Fin.append_left]; exact PX.hr i)
      (fun _ => by simp only [rXY, Fin.append_right]; exact PY.hr j) k
  let χXY : (Fin (n + n) → ℝ) → ℂ := fun z =>
    (PX.χ i ((prodAppendLIE n).symm z).1 : ℂ) * (PY.χ j ((prodAppendLIE n).symm z).2 : ℂ)
  have hχXY_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χXY :=
    (Complex.ofRealCLM.contDiff.comp
      ((PX.contDiff_χ i).comp (contDiff_fst.comp (prodAppendLIE n).symm.contDiff))).mul
    (Complex.ofRealCLM.contDiff.comp
      ((PY.contDiff_χ j).comp (contDiff_snd.comp (prodAppendLIE n).symm.contDiff)))
  have hχ_bound : ∀ k : ℕ, ∃ M ≥ 0, ∀ z ∈ boxSet cXY rXY, ‖iteratedFDeriv ℝ k χXY z‖ ≤ M := by
    intro k
    obtain ⟨M, hM⟩ := (isCompact_boxSet cXY rXY).exists_bound_of_continuousOn
      (hχXY_cd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
  choose Mχ hMχ0 hMχ using hχ_bound
  let Ck : ℕ → ℝ := fun k => ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * Mχ m
  have hCk0 : ∀ k, 0 ≤ Ck k := fun k =>
    Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (hMχ0 m)
  let Cmax : ℝ := (Finset.range ((n + n) * d + 1)).sup' ⟨0, by simp⟩ Ck
  have hCmax0 : 0 ≤ Cmax := (hCk0 0).trans (Finset.le_sup' Ck (by simp))
  let D : ℝ := ∏ k : Fin (n + n), (max 1 (4 * rXY k / Real.pi)) ^ d
  have hD0 : 0 ≤ D := Finset.prod_nonneg fun _ _ => by positivity
  refine ⟨D * Cmax, mul_nonneg hD0 hCmax0, fun f p q => ?_⟩
  let qSem : Seminorm ℂ (SmoothFun (prodOpens X Y) ℂ) :=
    (Finset.range ((n + n) * d + 1)).sup
      (fun k => smoothSeminorm (prodOpens X Y) ℂ (prodBoxCompact PX PY i j) k)
  have hM : ∀ k ≤ (n + n) * d, ∀ z ∈ boxSet cXY rXY,
      ‖iteratedFDeriv ℝ k (prodPiece PX PY i j f) z‖ ≤ Cmax * qSem f := by
    intro k hk z hz
    have hxy_box : (prodAppendLIE n).symm z ∈ (prodBoxCompact PX PY i j).1 := by
      constructor
      · intro a
        have ha := hz (Fin.castAdd n a)
        simp only [cXY, rXY, Fin.append_left] at ha
        exact ha
      · intro b
        have hb := hz (Fin.natAdd n b)
        simp only [cXY, rXY, Fin.append_right] at hb
        exact hb
    have hxy_open : (prodAppendLIE n).symm z ∈ (prodOpens X Y : Set _) :=
      (prodBoxCompact PX PY i j).2.2 hxy_box
    let U' : Set (Fin (n + n) → ℝ) := (prodAppendLIE n).symm ⁻¹' (prodOpens X Y : Set _)
    have hU'_open : IsOpen U' := (prodOpens X Y).isOpen.preimage (prodAppendLIE n).symm.continuous
    have hzU' : z ∈ U' := hxy_open
    have hf_comp_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (extendZero (prodOpens X Y : Set _) f.toFun ∘ (prodAppendLIE n).symm) U' :=
      f.contDiffOn.comp (prodAppendLIE n).symm.contDiff.contDiffOn (fun _ hw => hw)
    have hleib := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) (n := k)
      hχXY_cd.contDiffOn hf_comp_cd hU'_open.uniqueDiffOn hzU' (by exact_mod_cast le_top)
    simp_rw [iteratedFDerivWithin_of_isOpen _ hU'_open hzU'] at hleib
    refine hleib.trans ?_
    calc ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * ‖iteratedFDeriv ℝ m χXY z‖ *
          ‖iteratedFDeriv ℝ (k - m) (extendZero (prodOpens X Y : Set _) f.toFun ∘
            (prodAppendLIE n).symm) z‖
        ≤ ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * Mχ m * qSem f := by
          refine Finset.sum_le_sum fun m hm => ?_
          have h1 : (k.choose m : ℝ) * ‖iteratedFDeriv ℝ m χXY z‖ ≤ (k.choose m : ℝ) * Mχ m :=
            mul_le_mul_of_nonneg_left (hMχ m z hz) (Nat.cast_nonneg _)
          have hnorm_iso : ‖iteratedFDeriv ℝ (k - m) (extendZero (prodOpens X Y : Set _) f.toFun ∘
              (prodAppendLIE n).symm) z‖ =
              ‖iteratedFDeriv ℝ (k - m) (extendZero (prodOpens X Y : Set _) f.toFun)
                ((prodAppendLIE n).symm z)‖ := by
            rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
          have hmem : k - m ∈ Finset.range ((n + n) * d + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le k m).trans hk))
          have h2 : ‖iteratedFDeriv ℝ (k - m) (extendZero (prodOpens X Y : Set _) f.toFun ∘
              (prodAppendLIE n).symm) z‖ ≤ qSem f := by
            rw [hnorm_iso]
            exact (norm_iteratedFDeriv_le_smoothSeminorm (prodBoxCompact PX PY i j) (k - m) f hxy_box).trans
              (Seminorm.le_def.mp
                (Finset.le_sup (f := fun l => smoothSeminorm (prodOpens X Y) ℂ (prodBoxCompact PX PY i j) l) hmem) f)
          exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hMχ0 m))
      _ = Ck k * qSem f := by simp only [Ck, Finset.sum_mul]
      _ ≤ Cmax * qSem f := mul_le_mul_of_nonneg_right
          (Finset.le_sup' Ck (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (apply_nonneg _ _)
  have hdec := norm_iterFourierCoeff_decay cXY rXY hrXY d (prodPiece PX PY i j f) (Fin.append p q)
    (contDiff_prodPiece PX PY i j f) (prodPiece_zero_outside PX PY i j f)
    (mul_nonneg hCmax0 (apply_nonneg _ _)) hM
  rw [freqWeight_append] at hdec
  simpa [prodCoeff, D, qSem, mul_assoc] using hdec

/-- Convergence of the `(i, j)`-th double Fourier series in `SmoothFun (prodOpens X Y) ℂ`. -/
lemma prod_hasSum_piece (PX : CubePOU X) (PY : CubePOU Y) (i : PX.ι) (j : PY.ι)
    (f : SmoothFun (prodOpens X Y) ℂ) :
    HasSum (fun pq : (Fin n → ℤ) × (Fin n → ℤ) =>
        prodCoeff PX PY i j pq.1 pq.2 f • tensorProd (PX.basis i pq.1) (PY.basis j pq.2))
      (prodPieceSmooth PX PY i j f) := by
  let cXY := Fin.append (PX.c i) (PY.c j)
  let rXY : Fin (n + n) → ℝ := Fin.append (fun _ : Fin n => PX.r i) (fun _ : Fin n => PY.r j)
  have hrXY : ∀ k, 0 < rXY k := fun k =>
    Fin.addCases (fun _ => by simp only [rXY, Fin.append_left]; exact PX.hr i)
      (fun _ => by simp only [rXY, Fin.append_right]; exact PY.hr j) k
  let term : ((Fin n → ℤ) × (Fin n → ℤ)) → ((Fin n → ℝ) × (Fin n → ℝ)) → ℂ := fun pq xy =>
    prodCoeff PX PY i j pq.1 pq.2 f *
      ((PX.η i xy.1 : ℂ) * cubeExp (fun _ => PX.r i) pq.1 xy.1 *
        ((PY.η j xy.2 : ℂ) * cubeExp (fun _ => PY.r j) pq.2 xy.2))
  have hterm_cd : ∀ pq, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (term pq) := fun pq =>
    contDiff_const.mul
      (((Complex.ofRealCLM.contDiff.comp ((PX.contDiff_η i).comp contDiff_fst)).mul
        ((contDiff_cubeExp _ pq.1).comp contDiff_fst)).mul
      ((Complex.ofRealCLM.contDiff.comp ((PY.contDiff_η j).comp contDiff_snd)).mul
        ((contDiff_cubeExp _ pq.2).comp contDiff_snd)))
  have hv_exists : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ (pq : (Fin n → ℤ) × (Fin n → ℤ))
      (xy : (Fin n → ℝ) × (Fin n → ℝ)),
      ‖iteratedFDeriv ℝ k (term pq) xy‖ ≤ Ck * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) := by
    intro k
    have hX : ∀ m : ℕ, ∃ Cx ≥ 0, ∀ (p : Fin n → ℤ) (x : Fin n → ℝ),
        ‖iteratedFDeriv ℝ m (fun y => (PX.η i y : ℂ) * cubeExp (fun _ => PX.r i) p y) x‖ ≤
          Cx * (freqWeight p) ^ m := fun m => PX.norm_iteratedFDeriv_basis_full_le i m
    have hY : ∀ m : ℕ, ∃ Cy ≥ 0, ∀ (q : Fin n → ℤ) (y : Fin n → ℝ),
        ‖iteratedFDeriv ℝ m (fun z => (PY.η j z : ℂ) * cubeExp (fun _ => PY.r j) q z) y‖ ≤
          Cy * (freqWeight q) ^ m := fun m => PY.norm_iteratedFDeriv_basis_full_le j m
    choose Cx hCx0 hCx using hX
    choose Cy hCy0 hCy using hY
    obtain ⟨Cc, hCc0, hCc⟩ := prodCoeff_decay PX PY i j (k + 2)
    let M := Cc * (Finset.range ((n + n) * (k + 2) + 1)).sup
      (fun m => smoothSeminorm (prodOpens X Y) ℂ (prodBoxCompact PX PY i j) m) f
    have hM0 : 0 ≤ M := mul_nonneg hCc0 (apply_nonneg _ _)
    let Cprod := ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * Cx m * Cy (k - m)
    have hCprod0 : 0 ≤ Cprod := Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCx0 m)) (hCy0 (k - m))
    refine ⟨Cprod * M, mul_nonneg hCprod0 hM0, fun pq xy => ?_⟩
    have hfst : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun w : (Fin n → ℝ) × (Fin n → ℝ) => (PX.η i w.1 : ℂ) * cubeExp (fun _ => PX.r i) pq.1 w.1) :=
      (Complex.ofRealCLM.contDiff.comp ((PX.contDiff_η i).comp contDiff_fst)).mul
        ((contDiff_cubeExp _ pq.1).comp contDiff_fst)
    have hsnd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun w : (Fin n → ℝ) × (Fin n → ℝ) => (PY.η j w.2 : ℂ) * cubeExp (fun _ => PY.r j) pq.2 w.2) :=
      (Complex.ofRealCLM.contDiff.comp ((PY.contDiff_η j).comp contDiff_snd)).mul
        ((contDiff_cubeExp _ pq.2).comp contDiff_snd)
    have hsm : term pq = prodCoeff PX PY i j pq.1 pq.2 f •
        fun w => ((PX.η i w.1 : ℂ) * cubeExp (fun _ => PX.r i) pq.1 w.1) *
          ((PY.η j w.2 : ℂ) * cubeExp (fun _ => PY.r j) pq.2 w.2) := rfl
    rw [hsm, iteratedFDeriv_const_smul_apply ((hfst.mul hsnd).contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul]
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := k) hfst hsnd xy
      (by exact_mod_cast le_top)
    have hprod_le : ‖iteratedFDeriv ℝ k (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
        ((PX.η i w.1 : ℂ) * cubeExp (fun _ => PX.r i) pq.1 w.1) *
        ((PY.η j w.2 : ℂ) * cubeExp (fun _ => PY.r j) pq.2 w.2)) xy‖ ≤
        Cprod * (freqWeight pq.1 * freqWeight pq.2) ^ k := by
      refine hleib.trans ?_
      calc ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) *
            ‖iteratedFDeriv ℝ m (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
              (PX.η i w.1 : ℂ) * cubeExp (fun _ => PX.r i) pq.1 w.1) xy‖ *
            ‖iteratedFDeriv ℝ (k - m) (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
              (PY.η j w.2 : ℂ) * cubeExp (fun _ => PY.r j) pq.2 w.2) xy‖
          ≤ ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * (Cx m * (freqWeight pq.1) ^ k) *
            (Cy (k - m) * (freqWeight pq.2) ^ k) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have h1 : ‖iteratedFDeriv ℝ m (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
                (PX.η i w.1 : ℂ) * cubeExp (fun _ => PX.r i) pq.1 w.1) xy‖ ≤
                Cx m * (freqWeight pq.1) ^ k := by
              have hcomp := (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).iteratedFDeriv_comp_right
                (i := m) (f := fun y => (PX.η i y : ℂ) * cubeExp (fun _ => PX.r i) pq.1 y)
                ((Complex.ofRealCLM.contDiff.comp (PX.contDiff_η i)).mul
                  (contDiff_cubeExp _ pq.1)) xy (by exact_mod_cast le_top)
              have hfst_norm : ‖ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
                  rw [one_mul]; exact le_max_left ‖w.1‖ ‖w.2‖
              have hpow : (freqWeight pq.1) ^ m ≤ (freqWeight pq.1) ^ k :=
                pow_le_pow_right₀ (one_le_freqWeight pq.1) (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
              have hle_comp : ‖iteratedFDeriv ℝ m (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
                  (PX.η i w.1 : ℂ) * cubeExp (fun _ => PX.r i) pq.1 w.1) xy‖ ≤
                  ‖iteratedFDeriv ℝ m (fun y => (PX.η i y : ℂ) * cubeExp (fun _ => PX.r i) pq.1 y) xy.1‖ *
                    ‖ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)‖ ^ m := by
                change ‖iteratedFDeriv ℝ m ((fun y => (PX.η i y : ℂ) * cubeExp (fun _ => PX.r i) pq.1 y) ∘
                    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))) xy‖ ≤ _
                rw [hcomp]
                simpa [Finset.prod_const] using
                  (iteratedFDeriv ℝ m (fun y => (PX.η i y : ℂ) * cubeExp (fun _ => PX.r i) pq.1 y) xy.1).norm_compContinuousLinearMap_le
                    (fun _ => ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
              calc ‖iteratedFDeriv ℝ m _ xy‖
                  ≤ ‖iteratedFDeriv ℝ m (fun y => (PX.η i y : ℂ) * cubeExp (fun _ => PX.r i) pq.1 y) xy.1‖ *
                    ‖ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)‖ ^ m := hle_comp
                _ ≤ (Cx m * (freqWeight pq.1) ^ m) * 1 ^ m :=
                    mul_le_mul (hCx m pq.1 xy.1) (pow_le_pow_left₀ (norm_nonneg _) hfst_norm m)
                      (by positivity) (mul_nonneg (hCx0 m) (pow_nonneg (freqWeight_pos _).le _))
                _ ≤ Cx m * (freqWeight pq.1) ^ k := by
                    rw [one_pow, mul_one]
                    exact mul_le_mul_of_nonneg_left hpow (hCx0 m)
            have h2 : ‖iteratedFDeriv ℝ (k - m) (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
                (PY.η j w.2 : ℂ) * cubeExp (fun _ => PY.r j) pq.2 w.2) xy‖ ≤
                Cy (k - m) * (freqWeight pq.2) ^ k := by
              have hcomp := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).iteratedFDeriv_comp_right
                (i := k - m) (f := fun y => (PY.η j y : ℂ) * cubeExp (fun _ => PY.r j) pq.2 y)
                ((Complex.ofRealCLM.contDiff.comp (PY.contDiff_η j)).mul
                  (contDiff_cubeExp _ pq.2)) xy
                (show (((k - m : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
                  WithTop.coe_le_coe.mpr le_top)
              have hsnd_norm : ‖ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
                  rw [one_mul]; exact le_max_right ‖w.1‖ ‖w.2‖
              have hpow : (freqWeight pq.2) ^ (k - m) ≤ (freqWeight pq.2) ^ k :=
                pow_le_pow_right₀ (one_le_freqWeight pq.2) (Nat.sub_le k m)
              have hle_comp : ‖iteratedFDeriv ℝ (k - m) (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
                  (PY.η j w.2 : ℂ) * cubeExp (fun _ => PY.r j) pq.2 w.2) xy‖ ≤
                  ‖iteratedFDeriv ℝ (k - m) (fun y => (PY.η j y : ℂ) * cubeExp (fun _ => PY.r j) pq.2 y) xy.2‖ *
                    ‖ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)‖ ^ (k - m) := by
                change ‖iteratedFDeriv ℝ (k - m) ((fun y => (PY.η j y : ℂ) * cubeExp (fun _ => PY.r j) pq.2 y) ∘
                    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) xy‖ ≤ _
                rw [hcomp]
                simpa [Finset.prod_const] using
                  (iteratedFDeriv ℝ (k - m) (fun y => (PY.η j y : ℂ) * cubeExp (fun _ => PY.r j) pq.2 y) xy.2).norm_compContinuousLinearMap_le
                    (fun _ => ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))
              calc ‖iteratedFDeriv ℝ (k - m) _ xy‖
                  ≤ ‖iteratedFDeriv ℝ (k - m) (fun y => (PY.η j y : ℂ) * cubeExp (fun _ => PY.r j) pq.2 y) xy.2‖ *
                    ‖ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)‖ ^ (k - m) := hle_comp
                _ ≤ (Cy (k - m) * (freqWeight pq.2) ^ (k - m)) * 1 ^ (k - m) :=
                    mul_le_mul (hCy (k - m) pq.2 xy.2) (pow_le_pow_left₀ (norm_nonneg _) hsnd_norm _)
                      (by positivity) (mul_nonneg (hCy0 _) (pow_nonneg (freqWeight_pos _).le _))
                _ ≤ Cy (k - m) * (freqWeight pq.2) ^ k := by
                    rw [one_pow, mul_one]
                    exact mul_le_mul_of_nonneg_left hpow (hCy0 _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg (hCx0 m) (pow_nonneg (freqWeight_pos _).le _)))
        _ = Cprod * (freqWeight pq.1 * freqWeight pq.2) ^ k := by
            simp only [Cprod, Finset.sum_mul, mul_pow]
            refine Finset.sum_congr rfl fun m _ => by ring
    have hdec : ‖prodCoeff PX PY i j pq.1 pq.2 f‖ * (freqWeight pq.1 * freqWeight pq.2) ^ (k + 2) ≤ M :=
      hCc f pq.1 pq.2
    have hfw : 0 < freqWeight pq.1 * freqWeight pq.2 :=
      mul_pos (freqWeight_pos pq.1) (freqWeight_pos pq.2)
    have hdec2 : ‖prodCoeff PX PY i j pq.1 pq.2 f‖ * (freqWeight pq.1 * freqWeight pq.2) ^ k ≤
        M * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) := by
      have hinv : (freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2 =
          ((freqWeight pq.1 * freqWeight pq.2) ^ 2)⁻¹ := by
        rw [mul_pow, mul_inv, inv_pow, inv_pow]
      rw [hinv, le_mul_inv_iff₀ (pow_pos hfw 2)]
      calc ‖prodCoeff PX PY i j pq.1 pq.2 f‖ * (freqWeight pq.1 * freqWeight pq.2) ^ k *
            (freqWeight pq.1 * freqWeight pq.2) ^ 2
          = ‖prodCoeff PX PY i j pq.1 pq.2 f‖ * (freqWeight pq.1 * freqWeight pq.2) ^ (k + 2) := by ring
        _ ≤ M := hdec
    calc ‖prodCoeff PX PY i j pq.1 pq.2 f‖ * ‖iteratedFDeriv ℝ k _ xy‖
        ≤ ‖prodCoeff PX PY i j pq.1 pq.2 f‖ * (Cprod * (freqWeight pq.1 * freqWeight pq.2) ^ k) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ = Cprod * (‖prodCoeff PX PY i j pq.1 pq.2 f‖ * (freqWeight pq.1 * freqWeight pq.2) ^ k) := by ring
      _ ≤ Cprod * (M * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_left hdec2 hCprod0
      _ = Cprod * M * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) := by ring
  choose Ck hCk0 hCk using hv_exists
  let v : ℕ → ((Fin n → ℤ) × (Fin n → ℤ)) → ℝ := fun k pq =>
    Ck k * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2)
  have hv_summ : ∀ k : ℕ, Summable (v k) := fun k =>
    ((summable_inv_freqWeight_sq n).mul_of_nonneg (summable_inv_freqWeight_sq n)
      (fun _ => by positivity) (fun _ => by positivity)).mul_left (Ck k)
  -- Pointwise identity
  let fullPiece : ((Fin n → ℝ) × (Fin n → ℝ)) → ℂ := fun xy => prodPiece PX PY i j f (prodAppendLIE n xy)
  have hfull_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fullPiece :=
    (contDiff_prodPiece PX PY i j f).comp (prodAppendLIE n).contDiff
  have hpt_eq : fullPiece = fun xy => ∑' pq : (Fin n → ℤ) × (Fin n → ℤ), term pq xy := by
    ext ⟨x, y⟩
    by_cases hxy : (x, y) ∈ (prodBoxCompact PX PY i j).1
    · have hz : prodAppendLIE n (x, y) ∈ boxSet cXY rXY := by
        intro k
        refine Fin.addCases (fun a => ?_) (fun b => ?_) k
        · change Fin.append x y (Fin.castAdd n a) ∈ _
          simp only [cXY, rXY, Fin.append_left]
          exact hxy.1 a
        · change Fin.append x y (Fin.natAdd n b) ∈ _
          simp only [cXY, rXY, Fin.append_right]
          exact hxy.2 b
      have hinv := hasSum_iterFourierSeries_complex cXY rXY hrXY
        (prodPiece PX PY i j f) (contDiff_prodPiece PX PY i j f)
        (prodPiece_zero_outside PX PY i j f) (prodAppendLIE n (x, y)) hz
      let eZ : ((Fin n → ℤ) × (Fin n → ℤ)) ≃ (Fin (n + n) → ℤ) :=
        { toFun := fun pq => Fin.append pq.1 pq.2
          invFun := fun r => (fun a => r (Fin.castAdd n a), fun b => r (Fin.natAdd n b))
          left_inv := fun ⟨p, q⟩ => by ext a <;> simp only [Fin.append_left, Fin.append_right]
          right_inv := fun r => by
            ext k
            refine Fin.addCases (fun a => by simp only [Fin.append_left])
              (fun b => by simp only [Fin.append_right]) k }
      have hinv' := eZ.hasSum_iff.mpr hinv
      have hmul := hinv'.mul_left ((PX.η i x : ℂ) * (PY.η j y : ℂ))
      simp only [Function.comp_apply] at hmul
      have hcongr : (fun pq : (Fin n → ℤ) × (Fin n → ℤ) =>
          (PX.η i x : ℂ) * (PY.η j y : ℂ) *
            (cubeExp rXY (eZ pq) (prodAppendLIE n (x, y)) *
              iterFourierCoeff cXY rXY (prodPiece PX PY i j f) (eZ pq))) =
          fun pq => term pq (x, y) := by
        ext ⟨p, q⟩
        change (PX.η i x : ℂ) * (PY.η j y : ℂ) *
            (cubeExp rXY (Fin.append p q) (Fin.append x y) * prodCoeff PX PY i j p q f) = _
        rw [cubeExp_append]
        simp only [term]
        ring
      rw [hcongr] at hmul
      have hη_eq : (PX.η i x : ℂ) * (PY.η j y : ℂ) * fullPiece (x, y) = fullPiece (x, y) := by
        by_cases hin : x ∈ innerBoxSet (PX.c i) (fun _ => PX.r i) ∧
            y ∈ innerBoxSet (PY.c j) (fun _ => PY.r j)
        · simp [PX.η_one_on_inner i x hin.1, PY.η_one_on_inner j y hin.2]
        · rw [not_and_or] at hin
          rcases hin with hx' | hy'
          · simp [fullPiece, prodPiece, PX.χ_zero_outside i x hx']
          · simp [fullPiece, prodPiece, PY.χ_zero_outside j y hy']
      rw [hη_eq] at hmul
      exact hmul.tsum_eq.symm
    · have hnot : ¬(x ∈ boxSet (PX.c i) (fun _ => PX.r i) ∧
          y ∈ boxSet (PY.c j) (fun _ => PY.r j)) := hxy
      rw [not_and_or] at hnot
      rcases hnot with hx' | hy'
      · have hnotball : x ∉ Metric.closedBall (PX.c i) (3 * PX.r i / 2) := by
          intro hmem
          apply hx'
          rw [mem_boxSet_iff_mem_closedBall (PX.c i) (PX.hr i)]
          exact Metric.closedBall_subset_closedBall (by linarith [PX.hr i]) hmem
        have hnotin : x ∉ innerBoxSet (PX.c i) (fun _ => PX.r i) := by
          intro hmem
          apply hnotball
          exact Metric.closedBall_subset_closedBall (by linarith [PX.hr i])
            ((mem_innerBoxSet_iff_mem_closedBall (PX.c i) (PX.hr i) x).mp hmem)
        simp [fullPiece, prodPiece, PX.χ_zero_outside i x hnotin, term, PX.η_zero_outside i x hnotball]
      · have hnotball : y ∉ Metric.closedBall (PY.c j) (3 * PY.r j / 2) := by
          intro hmem
          apply hy'
          rw [mem_boxSet_iff_mem_closedBall (PY.c j) (PY.hr j)]
          exact Metric.closedBall_subset_closedBall (by linarith [PY.hr j]) hmem
        have hnotin : y ∉ innerBoxSet (PY.c j) (fun _ => PY.r j) := by
          intro hmem
          apply hnotball
          exact Metric.closedBall_subset_closedBall (by linarith [PY.hr j])
            ((mem_innerBoxSet_iff_mem_closedBall (PY.c j) (PY.hr j) y).mp hmem)
        simp [fullPiece, prodPiece, PY.χ_zero_outside j y hnotin, term, PY.η_zero_outside j y hnotball]
  -- Finish via `iteratedFDeriv_tsum_apply`
  rw [HasSum, (withSeminorms_smoothSeminormFamily (prodOpens X Y) ℂ).tendsto_nhds]
  intro ⟨K, k⟩ ε hε
  have htsum_deriv : ∀ xy, iteratedFDeriv ℝ k fullPiece xy =
      ∑' pq : (Fin n → ℤ) × (Fin n → ℤ), iteratedFDeriv ℝ k (term pq) xy := by
    intro xy
    rw [hpt_eq]
    exact iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) hterm_cd (fun m _ => hv_summ m)
      (fun m pq w _ => hCk m pq w) (by exact_mod_cast le_top) xy
  have htail_tendsto : Tendsto (fun s : Finset ((Fin n → ℤ) × (Fin n → ℤ)) => ∑ pq ∈ s, v k pq)
      atTop (𝓝 (∑' pq, v k pq)) := (hv_summ k).hasSum
  have hsub_tendsto : Tendsto (fun s : Finset ((Fin n → ℤ) × (Fin n → ℤ)) =>
      (∑' pq, v k pq) - ∑ pq ∈ s, v k pq) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑' pq, v k pq)).sub htail_tendsto
  filter_upwards [hsub_tendsto (Iio_mem_nhds hε)] with s hs
  change smoothSeminorm (prodOpens X Y) ℂ K k
      ((∑ pq ∈ s, prodCoeff PX PY i j pq.1 pq.2 f • tensorProd (PX.basis i pq.1) (PY.basis j pq.2)) -
        prodPieceSmooth PX PY i j f) < ε
  have hle : smoothSeminorm (prodOpens X Y) ℂ K k
      ((∑ pq ∈ s, prodCoeff PX PY i j pq.1 pq.2 f • tensorProd (PX.basis i pq.1) (PY.basis j pq.2)) -
        prodPieceSmooth PX PY i j f) ≤ (∑' pq, v k pq) - ∑ pq ∈ s, v k pq := by
    refine smoothSeminorm_le_of_forall K k _ ?_ fun xy hxy => ?_
    · have hsum_le : ∑ pq ∈ s, v k pq ≤ ∑' pq, v k pq :=
        (hv_summ k).sum_le_tsum s (fun _ _ => mul_nonneg (hCk0 k) (by positivity))
      linarith
    have hEq : extendZero (prodOpens X Y : Set _)
        ((∑ pq ∈ s, prodCoeff PX PY i j pq.1 pq.2 f • tensorProd (PX.basis i pq.1) (PY.basis j pq.2)) -
          prodPieceSmooth PX PY i j f).toFun =ᶠ[𝓝 xy]
        fun w => (∑ pq ∈ s, term pq w) - fullPiece w := by
      filter_upwards [(prodOpens X Y).isOpen.mem_nhds (K.2.2 hxy)] with w hw
      rw [extendZero_sub, Pi.sub_apply, extendZero_finset_sum]
      congr 1
      · refine Finset.sum_congr rfl fun pq _ => ?_
        simp only [extendZero_of_mem hw, tensorProd, CubePOU.basis, term]
        rfl
      · simp [extendZero_of_mem hw, prodPieceSmooth, fullPiece, prodPiece]
    rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds]
    have hcd1 : ContDiffAt ℝ (k : WithTop ℕ∞) (fun w => ∑ pq ∈ s, term pq w) xy :=
      (ContDiff.sum fun pq _ => (hterm_cd pq).of_le (by exact_mod_cast le_top)).contDiffAt
    have hcd2 : ContDiffAt ℝ (k : WithTop ℕ∞) fullPiece xy :=
      hfull_cd.contDiffAt.of_le (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ k ((fun w => ∑ pq ∈ s, term pq w) - fullPiece) xy‖ ≤ _
    rw [iteratedFDeriv_sub_apply hcd1 hcd2, htsum_deriv xy]
    have hsum_deriv : iteratedFDeriv ℝ k (fun w => ∑ pq ∈ s, term pq w) xy =
        ∑ pq ∈ s, iteratedFDeriv ℝ k (term pq) xy :=
      iteratedFDeriv_finset_sum s term k xy (fun pq _ => (hterm_cd pq).contDiffAt.of_le (by exact_mod_cast le_top))
    rw [hsum_deriv]
    have hsumm_d : Summable (fun pq : (Fin n → ℤ) × (Fin n → ℤ) => iteratedFDeriv ℝ k (term pq) xy) :=
      Summable.of_norm_bounded (hv_summ k) (fun pq => hCk k pq xy)
    have hsplit := hsumm_d.sum_add_tsum_compl (s := s)
    let sc : Set ((Fin n → ℤ) × (Fin n → ℤ)) := (s : Set ((Fin n → ℤ) × (Fin n → ℤ)))ᶜ
    have hdiff : (∑ pq ∈ s, iteratedFDeriv ℝ k (term pq) xy) -
        (∑' pq, iteratedFDeriv ℝ k (term pq) xy) =
        -(∑' pq : sc, iteratedFDeriv ℝ k (term pq.1) xy) := by
      rw [← hsplit]; abel
    rw [hdiff, norm_neg]
    have hsumm_sub : Summable (fun pq : sc => v k pq.1) := (hv_summ k).subtype sc
    have hsumm_norm_sub : Summable (fun pq : sc => ‖iteratedFDeriv ℝ k (term pq.1) xy‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun pq => hCk k pq.1 xy) hsumm_sub
    have hnorm_le : ‖∑' pq : sc, iteratedFDeriv ℝ k (term pq.1) xy‖ ≤
        ∑' pq : sc, v k pq.1 :=
      (norm_tsum_le_tsum_norm hsumm_norm_sub).trans
        (Summable.tsum_le_tsum (fun pq => hCk k pq.1 xy) hsumm_norm_sub hsumm_sub)
    have hv_split := (hv_summ k).sum_add_tsum_compl (s := s)
    linarith
  exact hle.trans_lt hs

/-- Convergence of the product partition of unity in `SmoothFun (prodOpens X Y) ℂ`. -/
lemma prod_hasSum_pieces (PX : CubePOU X) (PY : CubePOU Y) (f : SmoothFun (prodOpens X Y) ℂ) :
    HasSum (fun ij : PX.ι × PY.ι => prodPieceSmooth PX PY ij.1 ij.2 f) f := by
  classical
  rw [HasSum, (withSeminorms_smoothSeminormFamily (prodOpens X Y) ℂ).tendsto_nhds]
  intro ⟨K, k⟩ ε hε
  let KX : CompactIn X := ⟨Prod.fst '' K.1, K.2.1.image continuous_fst,
    by rintro _ ⟨p, hp, rfl⟩; exact (K.2.2 hp).1⟩
  let KY : CompactIn Y := ⟨Prod.snd '' K.1, K.2.1.image continuous_snd,
    by rintro _ ⟨p, hp, rfl⟩; exact (K.2.2 hp).2⟩
  let FX : Finset PX.ι := (PX.locally_finite KX).toFinset
  let FY : Finset PY.ι := (PY.locally_finite KY).toFinset
  refine eventually_atTop.mpr ⟨FX ×ˢ FY, fun s hs => ?_⟩
  change smoothSeminorm (prodOpens X Y) ℂ K k
      ((∑ ij ∈ s, prodPieceSmooth PX PY ij.1 ij.2 f) - f) < ε
  have hzero : smoothSeminorm (prodOpens X Y) ℂ K k
      ((∑ ij ∈ s, prodPieceSmooth PX PY ij.1 ij.2 f) - f) = 0 := by
    refine smoothSeminorm_eq_zero_of_eventuallyEq k _ fun xy hxy => ?_
    rcases Metric.isOpen_iff.mp X.isOpen xy.1 (K.2.2 hxy).1 with ⟨δ₁, hδ₁, hball₁⟩
    rcases Metric.isOpen_iff.mp Y.isOpen xy.2 (K.2.2 hxy).2 with ⟨δ₂, hδ₂, hball₂⟩
    let LX : CompactIn X := ⟨Metric.closedBall xy.1 (δ₁ / 2), isCompact_closedBall _ _,
      (Metric.closedBall_subset_ball (by linarith)).trans hball₁⟩
    let LY : CompactIn Y := ⟨Metric.closedBall xy.2 (δ₂ / 2), isCompact_closedBall _ _,
      (Metric.closedBall_subset_ball (by linarith)).trans hball₂⟩
    let FLX : Finset PX.ι := (PX.locally_finite LX).toFinset
    let FLY : Finset PY.ι := (PY.locally_finite LY).toFinset
    let WX : Set (Fin n → ℝ) :=
      Metric.ball xy.1 (δ₁ / 2) ∩ ⋂ i ∈ FLX \ FX, (innerBoxSet (PX.c i) (fun _ => PX.r i))ᶜ
    let WY : Set (Fin n → ℝ) :=
      Metric.ball xy.2 (δ₂ / 2) ∩ ⋂ j ∈ FLY \ FY, (innerBoxSet (PY.c j) (fun _ => PY.r j))ᶜ
    have hWX_open : IsOpen WX :=
      Metric.isOpen_ball.inter (isOpen_biInter_finset fun _ _ => (isClosed_innerBoxSet _ _).isOpen_compl)
    have hWY_open : IsOpen WY :=
      Metric.isOpen_ball.inter (isOpen_biInter_finset fun _ _ => (isClosed_innerBoxSet _ _).isOpen_compl)
    have hxWX : xy.1 ∈ WX := by
      refine ⟨Metric.mem_ball_self (half_pos hδ₁), Set.mem_iInter₂.mpr fun i hi => ?_⟩
      have hiNotF : i ∉ FX := (Finset.mem_sdiff.mp hi).2
      intro hmem
      apply hiNotF
      rw [Set.Finite.mem_toFinset]
      refine ⟨xy.1, ⟨xy, hxy, rfl⟩, fun a => ?_⟩
      have ha := hmem a; have hri := PX.hr i
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hyWY : xy.2 ∈ WY := by
      refine ⟨Metric.mem_ball_self (half_pos hδ₂), Set.mem_iInter₂.mpr fun j hj => ?_⟩
      have hjNotF : j ∉ FY := (Finset.mem_sdiff.mp hj).2
      intro hmem
      apply hjNotF
      rw [Set.Finite.mem_toFinset]
      refine ⟨xy.2, ⟨xy, hxy, rfl⟩, fun a => ?_⟩
      have ha := hmem a; have hrj := PY.hr j
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    filter_upwards [(hWX_open.prod hWY_open).mem_nhds ⟨hxWX, hyWY⟩] with w hw
    have hwX : w.1 ∈ (X : Set (Fin n → ℝ)) := LX.2.2 (Metric.ball_subset_closedBall hw.1.1)
    have hwY : w.2 ∈ (Y : Set (Fin n → ℝ)) := LY.2.2 (Metric.ball_subset_closedBall hw.2.1)
    have hwXY : w ∈ (prodOpens X Y : Set _) := ⟨hwX, hwY⟩
    have hχX_out : ∀ i ∉ FX, PX.χ i w.1 = 0 := by
      intro i hi
      by_cases hiL : i ∈ FLX
      · exact PX.χ_zero_outside i w.1 (Set.mem_iInter₂.mp hw.1.2 i (Finset.mem_sdiff.mpr ⟨hiL, hi⟩))
      · refine PX.χ_zero_outside i w.1 fun hin => hiL ((Set.Finite.mem_toFinset _).mpr
          ⟨w.1, Metric.ball_subset_closedBall hw.1.1, fun a => by
            have ha := hin a; have := PX.hr i; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩⟩)
    have hχY_out : ∀ j ∉ FY, PY.χ j w.2 = 0 := by
      intro j hj
      by_cases hjL : j ∈ FLY
      · exact PY.χ_zero_outside j w.2 (Set.mem_iInter₂.mp hw.2.2 j (Finset.mem_sdiff.mpr ⟨hjL, hj⟩))
      · refine PY.χ_zero_outside j w.2 fun hin => hjL ((Set.Finite.mem_toFinset _).mpr
          ⟨w.2, Metric.ball_subset_closedBall hw.2.1, fun a => by
            have ha := hin a; have := PY.hr j; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩⟩)
    have hsumX : ∑ i ∈ FX, PX.χ i w.1 = 1 := by
      rw [← PX.sum_eq_one w.1 hwX]
      exact (tsum_eq_sum fun i hi => hχX_out i hi).symm
    have hsumY : ∑ j ∈ FY, PY.χ j w.2 = 1 := by
      rw [← PY.sum_eq_one w.2 hwY]
      exact (tsum_eq_sum fun j hj => hχY_out j hj).symm
    have hsum_s : ∑ ij ∈ s, (PX.χ ij.1 w.1 : ℂ) * (PY.χ ij.2 w.2 : ℂ) = 1 := by
      have hsub : ∑ ij ∈ s, (PX.χ ij.1 w.1 : ℂ) * (PY.χ ij.2 w.2 : ℂ) =
          ∑ ij ∈ FX ×ˢ FY, (PX.χ ij.1 w.1 : ℂ) * (PY.χ ij.2 w.2 : ℂ) := by
        symm
        refine Finset.sum_subset hs fun ij _ hij => ?_
        rw [Finset.mem_product, not_and_or] at hij
        rcases hij with hi | hj
        · simp [hχX_out ij.1 hi]
        · simp [hχY_out ij.2 hj]
      rw [hsub, Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, hsumX, hsumY]
      simp
    rw [extendZero_sub, Pi.sub_apply, extendZero_finset_sum, extendZero_of_mem hwXY]
    have heval : ∑ ij ∈ s, extendZero (prodOpens X Y : Set _) (prodPieceSmooth PX PY ij.1 ij.2 f).toFun w =
        (∑ ij ∈ s, (PX.χ ij.1 w.1 : ℂ) * (PY.χ ij.2 w.2 : ℂ)) * f.toFun ⟨w, hwXY⟩ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij _ => ?_
      simp [extendZero_of_mem hwXY, prodPieceSmooth]
    rw [heval, hsum_s, one_mul, sub_self]
    rfl
  rw [hzero]
  exact hε

/-- Density of `tensorProd φ ψ` in `SmoothFun (prodOpens X Y) ℂ`. -/
lemma eq_of_eq_on_tensorProd {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (K₁ K₂ : CompactDist (prodOpens X Y) Z)
    (heq : ∀ (φ : SmoothFun X ℂ) (ψ : SmoothFun Y ℂ), K₁ (tensorProd φ ψ) = K₂ (tensorProd φ ψ)) :
    K₁ = K₂ := by
  let PX := makeCubePOU X
  let PY := makeCubePOU Y
  ext f
  have hpiece : ∀ ij : PX.ι × PY.ι,
      K₁ (prodPieceSmooth PX PY ij.1 ij.2 f) = K₂ (prodPieceSmooth PX PY ij.1 ij.2 f) := by
    intro ⟨i, j⟩
    have hs1 := (prod_hasSum_piece PX PY i j f).map K₁.toAddMonoidHom K₁.continuous
    have hs2 := (prod_hasSum_piece PX PY i j f).map K₂.toAddMonoidHom K₂.continuous
    change HasSum (fun pq : (Fin n → ℤ) × (Fin n → ℤ) =>
        K₁ (prodCoeff PX PY i j pq.1 pq.2 f • tensorProd (PX.basis i pq.1) (PY.basis j pq.2)))
      (K₁ (prodPieceSmooth PX PY i j f)) at hs1
    change HasSum (fun pq : (Fin n → ℤ) × (Fin n → ℤ) =>
        K₂ (prodCoeff PX PY i j pq.1 pq.2 f • tensorProd (PX.basis i pq.1) (PY.basis j pq.2)))
      (K₂ (prodPieceSmooth PX PY i j f)) at hs2
    have hcongr : (fun pq : (Fin n → ℤ) × (Fin n → ℤ) =>
        K₁ (prodCoeff PX PY i j pq.1 pq.2 f • tensorProd (PX.basis i pq.1) (PY.basis j pq.2))) =
        fun pq : (Fin n → ℤ) × (Fin n → ℤ) =>
        K₂ (prodCoeff PX PY i j pq.1 pq.2 f • tensorProd (PX.basis i pq.1) (PY.basis j pq.2)) := by
      ext pq
      simp only [map_smul, heq]
    rw [hcongr] at hs1
    exact hs1.unique hs2
  have hs1 := (prod_hasSum_pieces PX PY f).map K₁.toAddMonoidHom K₁.continuous
  have hs2 := (prod_hasSum_pieces PX PY f).map K₂.toAddMonoidHom K₂.continuous
  change HasSum (fun ij : PX.ι × PY.ι => K₁ (prodPieceSmooth PX PY ij.1 ij.2 f)) (K₁ f) at hs1
  change HasSum (fun ij : PX.ι × PY.ι => K₂ (prodPieceSmooth PX PY ij.1 ij.2 f)) (K₂ f) at hs2
  simp_rw [hpiece] at hs1
  exact hs1.unique hs2

end ProductFourierExpansion

end OMA.S_mo_18566.Proof

namespace OMA.S_mo_18566.Proof

open Filter Topology Set Complex MeasureTheory Bornology
open scoped BigOperators Real
open OMA.S_mo_18566.FourierEngine

@[simp]
lemma SmoothFun.zero_toFun {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : TopologicalSpace.Opens V} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : U) :
    (0 : SmoothFun U E).toFun x = 0 := rfl

@[simp]
lemma SmoothFun.add_toFun {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : TopologicalSpace.Opens V} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u v : SmoothFun U E) (x : U) :
    (u + v).toFun x = u.toFun x + v.toFun x := rfl

@[simp]
lemma SmoothFun.smul_toFun {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : TopologicalSpace.Opens V} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (u : SmoothFun U E) (x : U) :
    (c • u).toFun x = c • u.toFun x := rfl

section CStarModuleHelpers

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

omit [StarOrderedRing A] in
lemma eq_zero_of_forall_inner_left_eq_zero {x : E} (h : ∀ z : E, inner A z x = 0) : x = 0 :=
  (CStarModule.inner_self (A := A)).mp (h x)

omit [StarOrderedRing A] in
lemma eq_zero_of_forall_inner_right_eq_zero {x : E} (h : ∀ z : E, inner A x z = 0) : x = 0 :=
  (CStarModule.inner_self (A := A)).mp (h x)

omit [StarOrderedRing A] in
lemma adjoint_unique {S : E →L[ℂ] F} {R₁ R₂ : F →L[ℂ] E}
    (h₁ : ∀ (e : E) (f : F), inner A f (S e) = inner A (R₁ f) e)
    (h₂ : ∀ (e : E) (f : F), inner A f (S e) = inner A (R₂ f) e) :
    R₁ = R₂ := by
  ext f
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_inner_right_eq_zero (A := A) fun e => ?_
  rw [CStarModule.inner_sub_left, ← h₁ e f, ← h₂ e f, sub_self]

omit [StarOrderedRing A] in
lemma adjoint_symm {S : E →L[ℂ] F} {R : F →L[ℂ] E}
    (h : ∀ (e : E) (f : F), inner A f (S e) = inner A (R f) e) :
    ∀ (f : F) (e : E), inner A e (R f) = inner A (S e) f := by
  intro f e
  rw [← CStarModule.star_inner (A := A) (R f) e, ← h e f, CStarModule.star_inner]

lemma adjoint_norm_le {S : E →L[ℂ] F} {R : F →L[ℂ] E}
    (h : ∀ (e : E) (f : F), inner A f (S e) = inner A (R f) e) :
    ‖R‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound R (norm_nonneg S) fun f => ?_
  by_cases hRf : ‖R f‖ = 0
  · rw [hRf]; exact mul_nonneg (norm_nonneg S) (norm_nonneg f)
  · have hpos : 0 < ‖R f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hRf)
    have hsq : ‖R f‖ * ‖R f‖ ≤ (‖S‖ * ‖f‖) * ‖R f‖ := by
      calc ‖R f‖ * ‖R f‖ = ‖R f‖ ^ 2 := (sq _).symm
        _ = ‖inner A (R f) (R f)‖ := CStarModule.norm_sq_eq A
        _ = ‖inner A f (S (R f))‖ := by rw [← h (R f) f]
        _ ≤ ‖f‖ * ‖S (R f)‖ := CStarModule.norm_inner_le F
        _ ≤ ‖f‖ * (‖S‖ * ‖R f‖) := mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg f)
        _ = (‖S‖ * ‖f‖) * ‖R f‖ := by ring
    exact le_of_mul_le_mul_right hsq hpos

lemma adjoint_norm_eq {S : E →L[ℂ] F} {R : F →L[ℂ] E}
    (h : ∀ (e : E) (f : F), inner A f (S e) = inner A (R f) e) :
    ‖R‖ = ‖S‖ :=
  le_antisymm (adjoint_norm_le (A := A) h) (adjoint_norm_le (A := A) (adjoint_symm (A := A) h))

omit [StarOrderedRing A] in
lemma adjoint_is_A_linear {S : E →L[ℂ] F} {R : F →L[ℂ] E}
    (h : ∀ (e : E) (f : F), inner A f (S e) = inner A (R f) e) :
    ∀ (a : A) (f : F), R (a • f) = a • R f := by
  intro a f
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_inner_right_eq_zero (A := A) fun e => ?_
  rw [CStarModule.inner_sub_left, ← h e (a • f), CStarModule.inner_op_smul_left,
    h e f, ← CStarModule.inner_op_smul_left, sub_self]

lemma isClosed_adjointableHom [CompleteSpace E] :
    IsClosed (adjointableHom A E F : Set (E →L[ℂ] F)) := by
  refine IsSeqClosed.isClosed fun u S hu hlim => ?_
  have hAdj : ∀ n, ∃ R : F →L[ℂ] E, ∀ (e : E) (f : F), inner A f (u n e) = inner A (R f) e :=
    fun n => (hu n).2
  choose R hR using hAdj
  have hCauchyS : CauchySeq u := hlim.cauchySeq
  have hCauchyR : CauchySeq R := by
    rw [Metric.cauchySeq_iff] at hCauchyS ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchyS ε hε
    refine ⟨N, fun m hm k hk => ?_⟩
    have hdiff : ∀ (e : E) (f : F), inner A f ((u m - u k) e) = inner A ((R m - R k) f) e := by
      intro e f
      simp only [sub_apply, CStarModule.inner_sub_right,
        CStarModule.inner_sub_left, hR m e f, hR k e f]
    rw [dist_eq_norm, adjoint_norm_eq (A := A) hdiff, ← dist_eq_norm]
    exact hN m hm k hk
  obtain ⟨R₀, hRlim⟩ := cauchySeq_tendsto_of_complete hCauchyR
  have hinner : ∀ (e : E) (f : F), inner A f (S e) = inner A (R₀ f) e := by
    intro e f
    have h1 : Tendsto (fun n => inner A f (u n e)) atTop (𝓝 (inner A f (S e))) := by
      have hev : Tendsto (fun n => u n e) atTop (𝓝 (S e)) :=
        (ContinuousLinearMap.apply ℂ F e).continuous.continuousAt.tendsto.comp hlim
      exact (CStarModule.continuous_inner (A := A) (E := F)).continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hev)
    have h2 : Tendsto (fun n => inner A (R n f) e) atTop (𝓝 (inner A (R₀ f) e)) := by
      have hev : Tendsto (fun n => R n f) atTop (𝓝 (R₀ f)) :=
        (ContinuousLinearMap.apply ℂ E f).continuous.continuousAt.tendsto.comp hRlim
      exact (CStarModule.continuous_inner (A := A) (E := E)).continuousAt.tendsto.comp
        (hev.prodMk_nhds tendsto_const_nhds)
    have h1' : Tendsto (fun n => inner A (R n f) e) atTop (𝓝 (inner A f (S e))) := by
      simpa only [← hR _ e f] using h1
    exact tendsto_nhds_unique h1' h2
  refine ⟨fun a e => ?_, R₀, hinner⟩
  exact adjoint_is_A_linear (A := A) (adjoint_symm (A := A) hinner) a e

instance instCompleteSpaceAdjointableHom [CompleteSpace E] [CompleteSpace F] :
    CompleteSpace (adjointableHom A E F) :=
  (isClosed_adjointableHom (A := A) (E := E) (F := F)).completeSpace_coe

/-- The adjoint of `S ∈ adjointableHom A E F` as an element of `adjointableHom A F E`. -/
noncomputable def adjointOpHom (S : adjointableHom A E F) : adjointableHom A F E :=
  ⟨Classical.choose S.2.2,
    adjoint_is_A_linear (A := A) (Classical.choose_spec S.2.2),
    S.1,
    adjoint_symm (A := A) (Classical.choose_spec S.2.2)⟩

omit [StarOrderedRing A] in
lemma inner_adjointOpHom (S : adjointableHom A E F) (e : E) (f : F) :
    inner A f (S.1 e) = inner A ((adjointOpHom S).1 f) e :=
  Classical.choose_spec S.2.2 e f

omit [StarOrderedRing A] in
lemma inner_adjointOpHom_symm (S : adjointableHom A E F) (f : F) (e : E) :
    inner A e ((adjointOpHom S).1 f) = inner A (S.1 e) f :=
  adjoint_symm (A := A) (inner_adjointOpHom S) f e

lemma norm_adjointOpHom (S : adjointableHom A E F) :
    ‖adjointOpHom S‖ = ‖S‖ :=
  adjoint_norm_eq (A := A) (inner_adjointOpHom S)

omit [StarOrderedRing A] in
lemma adjointOpHom_adjointOpHom (S : adjointableHom A E F) :
    adjointOpHom (adjointOpHom S) = S := by
  apply Subtype.ext
  exact adjoint_unique (A := A) (inner_adjointOpHom (adjointOpHom S)) (inner_adjointOpHom_symm S)

omit [StarOrderedRing A] in
lemma adjointOpHom_add (S₁ S₂ : adjointableHom A E F) :
    adjointOpHom (S₁ + S₂) = adjointOpHom S₁ + adjointOpHom S₂ := by
  apply Subtype.ext
  refine adjoint_unique (A := A) (inner_adjointOpHom (S₁ + S₂)) fun e f => ?_
  simp only [Submodule.coe_add, add_apply, CStarModule.inner_add_right,
    CStarModule.inner_add_left, inner_adjointOpHom]

omit [StarOrderedRing A] in
lemma adjointOpHom_sub (S₁ S₂ : adjointableHom A E F) :
    adjointOpHom (S₁ - S₂) = adjointOpHom S₁ - adjointOpHom S₂ := by
  apply Subtype.ext
  refine adjoint_unique (A := A) (inner_adjointOpHom (S₁ - S₂)) fun e f => ?_
  simp only [Submodule.coe_sub, sub_apply, CStarModule.inner_sub_right,
    CStarModule.inner_sub_left, inner_adjointOpHom]

omit [StarOrderedRing A] in
lemma adjointOpHom_smul (c : ℂ) (S : adjointableHom A E F) :
    adjointOpHom (c • S) = star c • adjointOpHom S := by
  apply Subtype.ext
  refine adjoint_unique (A := A) (inner_adjointOpHom (c • S)) fun e f => ?_
  simp only [SetLike.val_smul, smul_apply,
    CStarModule.inner_smul_right_complex, CStarModule.inner_smul_left_complex,
    star_star, inner_adjointOpHom]

lemma continuous_adjointOpHom :
    Continuous (adjointOpHom (A := A) (E := E) (F := F)) := by
  refine Isometry.continuous ?_
  intro S₁ S₂
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← adjointOpHom_sub]
  congr 1
  exact norm_adjointOpHom (S₁ - S₂)

end CStarModuleHelpers

section CanonicalPairingSection

variable {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [SMul A E] [CStarModule A E]

/-- `conjSmooth` preserves all smooth seminorms. -/
lemma smoothSeminorm_conjSmooth (K : CompactIn U) (k : ℕ) (φ : SmoothFun U ℂ) :
    smoothSeminorm U ℂ K k (conjSmooth φ) ≤ smoothSeminorm U ℂ K k φ := by
  refine smoothSeminorm_le_of_forall K k (conjSmooth φ) (apply_nonneg _ _) fun x hx => ?_
  have hEq : extendZero (U : Set (Fin n → ℝ)) (conjSmooth φ).toFun =
      Complex.conjCLE.toContinuousLinearMap ∘ extendZero (U : Set (Fin n → ℝ)) φ.toFun := by
    ext y
    by_cases hy : y ∈ (U : Set (Fin n → ℝ))
    · simp [extendZero_of_mem hy, conjSmooth]
    · simp [extendZero_of_not_mem hy]
  rw [hEq]
  have hcd : ContDiffAt ℝ (k : WithTop ℕ∞) (extendZero (U : Set (Fin n → ℝ)) φ.toFun) x :=
    (φ.contDiffOn.contDiffAt (U.isOpen.mem_nhds (K.2.2 hx))).of_le (by exact_mod_cast le_top)
  rw [Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left hcd le_rfl]
  have hnorm : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
  calc ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (extendZero (U : Set (Fin n → ℝ)) φ.toFun) x)‖
      ≤ ‖Complex.conjCLE.toContinuousLinearMap‖ *
          ‖iteratedFDeriv ℝ k (extendZero (U : Set (Fin n → ℝ)) φ.toFun) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * smoothSeminorm U ℂ K k φ :=
        mul_le_mul hnorm (norm_iteratedFDeriv_le_smoothSeminorm K k φ hx) (norm_nonneg _) zero_le_one
    _ = smoothSeminorm U ℂ K k φ := one_mul _

lemma continuous_conjSmooth : Continuous (conjSmooth (U := U)) := by
  let hadd : AddMonoidHom (SmoothFun U ℂ) (SmoothFun U ℂ) :=
    { toFun := conjSmooth
      map_zero' := by apply SmoothFun.ext; intro x; simp [conjSmooth]
      map_add' := fun φ ψ => by apply SmoothFun.ext; intro x; simp [conjSmooth] }
  refine continuous_of_continuousAt_zero hadd ?_
  rw [ContinuousAt, map_zero, (withSeminorms_smoothSeminormFamily U ℂ).tendsto_nhds]
  intro ⟨K, k⟩ ε hε
  rw [((withSeminorms_smoothSeminormFamily U ℂ).hasBasis_zero_ball).eventually_iff]
  refine ⟨({(K, k)}, ε), hε, fun φ hφ => ?_⟩
  simp only [Seminorm.mem_ball_zero, Finset.sup_singleton, smoothSeminormFamily] at hφ
  change smoothSeminorm U ℂ K k (conjSmooth φ - 0) < ε
  rw [sub_zero]
  exact (smoothSeminorm_conjSmooth K k φ).trans_lt hφ

lemma conjSmooth_smul (c : ℂ) (φ : SmoothFun U ℂ) :
    conjSmooth (c • φ) = star c • conjSmooth φ := by
  apply SmoothFun.ext; intro x; simp [conjSmooth]

lemma conjSmooth_conjSmooth (φ : SmoothFun U ℂ) :
    conjSmooth (conjSmooth φ) = φ := by
  apply SmoothFun.ext; intro x; simp [conjSmooth]

/-- Every continuous linear map `μ : SmoothFun U ℂ →L[ℂ] Z` is bounded by `C * sup_{j ≤ m} p_{K, j}`. -/
lemma compactDist_bound {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : TopologicalSpace.Opens V} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (μ : CompactDist W Z) :
    ∃ (K : CompactIn W) (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ φ : SmoothFun W ℂ,
        ‖μ φ‖ ≤ C * (Finset.range (m + 1)).sup (fun j => smoothSeminorm W ℂ K j) φ := by
  obtain ⟨s, C, hC⟩ := Seminorm.bound_of_continuous (withSeminorms_smoothSeminormFamily W ℂ)
    ((normSeminorm ℂ Z).comp μ.toLinearMap) (continuous_norm.comp μ.continuous)
  let Kset : Set V := ⋃ p ∈ s, p.1.1
  have hKcomp : IsCompact Kset := s.isCompact_biUnion fun p _ => p.1.2.1
  have hKsub : Kset ⊆ (W : Set V) := Set.iUnion₂_subset fun p _ => p.1.2.2
  let K : CompactIn W := ⟨Kset, hKcomp, hKsub⟩
  let m : ℕ := s.sup Prod.snd
  refine ⟨K, m, C.1, C.2, fun φ => ?_⟩
  have h1 : ‖μ φ‖ ≤ C.1 * (s.sup (smoothSeminormFamily W ℂ)) φ := by
    simpa [Seminorm.comp_apply, coe_normSeminorm, NNReal.smul_def] using hC.2 φ
  have hsup : (s.sup (smoothSeminormFamily W ℂ)) φ ≤
      (Finset.range (m + 1)).sup (fun j => smoothSeminorm W ℂ K j) φ := by
    refine Seminorm.le_def.mp ?_ φ
    refine Finset.sup_le fun p hp => ?_
    have hsub : p.1.1 ⊆ K.1 := Set.subset_biUnion_of_mem (u := fun q : CompactIn W × ℕ => q.1.1) hp
    have hmono : smoothSeminorm W ℂ p.1 p.2 ≤ smoothSeminorm W ℂ K p.2 :=
      fun ψ => smoothSeminorm_mono hsub p.2 ψ
    have hmem : p.2 ∈ Finset.range (m + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp))
    exact hmono.trans (Finset.le_sup (f := fun j => smoothSeminorm W ℂ K j) hmem)
  exact h1.trans (mul_le_mul_of_nonneg_left hsup C.2)

/-- If `K` is disjoint from `boxSet (P.c i) (P.r i)`, then `smoothSeminorm K k (P.basis i p) = 0`. -/
lemma CubePOU.basis_seminorm_zero_of_disjoint (P : CubePOU U) (K : CompactIn U) (i : P.ι)
    (hi : ¬ (K.1 ∩ boxSet (P.c i) (fun _ => P.r i)).Nonempty) (k : ℕ) (p : Fin n → ℤ) :
    smoothSeminorm U ℂ K k (P.basis i p) = 0 := by
  refine smoothSeminorm_eq_zero_of_eventuallyEq k (P.basis i p) fun x hx => ?_
  have hnotball : x ∉ Metric.closedBall (P.c i) (3 * P.r i / 2) := by
    intro hmem
    apply hi
    refine ⟨x, hx, ?_⟩
    rw [mem_boxSet_iff_mem_closedBall (P.c i) (P.hr i)]
    exact Metric.closedBall_subset_closedBall (by linarith [P.hr i]) hmem
  have hopen : IsOpen (Metric.closedBall (P.c i) (3 * P.r i / 2))ᶜ :=
    Metric.isClosed_closedBall.isOpen_compl
  filter_upwards [hopen.mem_nhds hnotball, U.isOpen.mem_nhds (K.2.2 hx)] with y hy hyU
  rw [extendZero_of_mem hyU]
  simp [CubePOU.basis, P.η_zero_outside i y hy]

lemma CubePOU.conj_basis_seminorm_zero_of_disjoint (P : CubePOU U) (K : CompactIn U) (i : P.ι)
    (hi : ¬ (K.1 ∩ boxSet (P.c i) (fun _ => P.r i)).Nonempty) (k : ℕ) (p : Fin n → ℤ) :
    smoothSeminorm U ℂ K k (conjSmooth (P.basis i p)) = 0 :=
  le_antisymm ((smoothSeminorm_conjSmooth K k (P.basis i p)).trans
    (le_of_eq (P.basis_seminorm_zero_of_disjoint K i hi k p))) (apply_nonneg _ _)

omit [StarOrderedRing A] in
lemma CubePOU.coeff_smulSmooth (P : CubePOU U) (i : P.ι) (p : Fin n → ℤ)
    (a : A) (u : SmoothFun U E) :
    P.coeff i p (smulSmooth A a u) = a • P.coeff i p u := by
  have h : P.piece i (smulSmooth A a u) = (actCLM A E a) ∘ P.piece i u := by
    ext x
    by_cases hx : x ∈ (U : Set (Fin n → ℝ))
    · simp only [CubePOU.piece, extendZero_of_mem hx, smulSmooth, Function.comp_apply]
      change (P.χ i x : ℂ) • (actCLM A E a (u.toFun ⟨x, hx⟩)) =
        actCLM A E a ((P.χ i x : ℂ) • u.toFun ⟨x, hx⟩)
      exact (map_smul (actCLM A E a) (P.χ i x : ℂ) (u.toFun ⟨x, hx⟩)).symm
    · simp only [CubePOU.piece, extendZero_of_not_mem hx, smul_zero, Function.comp_apply, map_zero]
  simp only [CubePOU.coeff, h]
  rw [← iterFourierCoeff_comp_clm (actCLM A E a) _ _ _ p (P.contDiff_piece i u).continuous]
  rfl

/-- Positive summable weights on any `Encodable` type. -/
noncomputable def encWeight {α : Type*} [Encodable α] (a : α) : ℝ :=
  (1 / 2 : ℝ) ^ (Encodable.encode a + 1)

lemma encWeight_pos {α : Type*} [Encodable α] (a : α) : 0 < encWeight a := by
  unfold encWeight; positivity

lemma summable_encWeight {α : Type*} [Encodable α] : Summable (encWeight (α := α)) := by
  have hnat : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
    have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [pow_succ] using h.mul_right (1 / 2 : ℝ)
  exact hnat.comp_injective Encodable.encode_injective

lemma finset_sup_seminorm_apply_le {ι G : Type*} [AddCommGroup G] [Module ℂ G]
    (s : Finset ι) (q : ι → Seminorm ℂ G) (x : G) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ i ∈ s, q i x ≤ M) :
    (s.sup q) x ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a t ha ih =>
    rw [Finset.sup_insert, Seminorm.sup_apply]
    exact max_le (h a (Finset.mem_insert_self a t))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Canonical `A`-valued sesquilinear pairing `C^∞(U, E) × ℰ'(U, E) → A` built from `makeCubePOU U`. -/
noncomputable def canonicalPairing (U : TopologicalSpace.Opens (Fin n → ℝ))
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [SMul A E] [CStarModule A E]
    (u : SmoothFun U E) (μ : CompactDist U E) : A :=
  let P := makeCubePOU U
  ∑' i : P.ι, ∑' p : Fin n → ℤ, inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))

lemma canonicalPairing_support_and_bound (μ : CompactDist U E) :
    let P := makeCubePOU U
    ∃ (F : Finset P.ι) (d : ℕ) (D : P.ι → ℝ),
      (∀ i, 0 ≤ D i) ∧
      (∀ i ∉ F, ∀ p : Fin n → ℤ, μ (conjSmooth (P.basis i p)) = 0) ∧
      (∀ (i : P.ι) (u : SmoothFun U E) (p : Fin n → ℤ),
        ‖inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖ ≤
          D i * (Finset.range (n * (d + 2) + 1)).sup
            (fun j => smoothSeminorm U E (P.boxCompact i) j) u * (freqWeight p)⁻¹ ^ 2) := by
  let P := makeCubePOU U
  obtain ⟨K, m, C, hC0, hμ⟩ := compactDist_bound μ
  let F : Finset P.ι := (P.locally_finite K).toFinset
  have hbasis_bound : ∀ (i : P.ι) (j : ℕ), ∃ Cb ≥ 0, ∀ p : Fin n → ℤ,
      smoothSeminorm U ℂ K j (conjSmooth (P.basis i p)) ≤ Cb * (freqWeight p) ^ j := by
    intro i j
    obtain ⟨Cb, hCb0, hCb⟩ := P.basis_seminorm_le i j
    exact ⟨Cb, hCb0, fun p => (hCb K p).2⟩
  choose Cb hCb0 hCb using hbasis_bound
  have hcoeff_bound : ∀ i : P.ι, ∃ Cc ≥ 0, ∀ (u : SmoothFun U E) (p : Fin n → ℤ),
      ‖P.coeff i p u‖ * (freqWeight p) ^ (m + 2) ≤
        Cc * (Finset.range (n * (m + 2) + 1)).sup (fun j => smoothSeminorm U E (P.boxCompact i) j) u :=
    fun i => P.coeff_decay (E := E) i (m + 2)
  choose Cc hCc0 hCc using hcoeff_bound
  let Cmax : P.ι → ℝ := fun i => (Finset.range (m + 1)).sup' ⟨0, by simp⟩ (fun j => Cb i j)
  have hCmax0 : ∀ i, 0 ≤ Cmax i := fun i => (hCb0 i 0).trans (Finset.le_sup' (fun j => Cb i j) (by simp))
  let D : P.ι → ℝ := fun i => C * Cmax i * Cc i
  refine ⟨F, m, D, fun i => mul_nonneg (mul_nonneg hC0 (hCmax0 i)) (hCc0 i), fun i hi p => ?_, fun i u p => ?_⟩
  · have hdisj : ¬ (K.1 ∩ boxSet (P.c i) (fun _ => P.r i)).Nonempty := by
      intro hne
      exact hi ((Set.Finite.mem_toFinset _).mpr hne)
    have hsup0 : (Finset.range (m + 1)).sup (fun j => smoothSeminorm U ℂ K j)
        (conjSmooth (P.basis i p)) ≤ 0 :=
      finset_sup_seminorm_apply_le _ _ _ 0 le_rfl fun j _ =>
        le_of_eq (P.conj_basis_seminorm_zero_of_disjoint K i hdisj j p)
    have hnorm0 : ‖μ (conjSmooth (P.basis i p))‖ ≤ 0 :=
      (hμ _).trans (mul_nonpos_of_nonneg_of_nonpos hC0 hsup0)
    exact norm_le_zero_iff.mp hnorm0
  · have hμ_le : ‖μ (conjSmooth (P.basis i p))‖ ≤ C * Cmax i * (freqWeight p) ^ m := by
      have hsup : (Finset.range (m + 1)).sup (fun j => smoothSeminorm U ℂ K j)
          (conjSmooth (P.basis i p)) ≤ Cmax i * (freqWeight p) ^ m := by
        refine finset_sup_seminorm_apply_le _ _ _ _
          (mul_nonneg (hCmax0 i) (pow_nonneg (freqWeight_pos p).le m)) fun j hj => ?_
        have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have h1 : Cb i j ≤ Cmax i := Finset.le_sup' (fun l => Cb i l) hj
        have h2 : (freqWeight p) ^ j ≤ (freqWeight p) ^ m :=
          pow_le_pow_right₀ (one_le_freqWeight p) hjm
        exact (hCb i j p).trans (mul_le_mul h1 h2 (pow_nonneg (freqWeight_pos p).le j) (hCmax0 i))
      calc ‖μ (conjSmooth (P.basis i p))‖
          ≤ C * (Finset.range (m + 1)).sup (fun j => smoothSeminorm U ℂ K j)
              (conjSmooth (P.basis i p)) := hμ _
        _ ≤ C * (Cmax i * (freqWeight p) ^ m) := mul_le_mul_of_nonneg_left hsup hC0
        _ = C * Cmax i * (freqWeight p) ^ m := by ring
    let q := (Finset.range (n * (m + 2) + 1)).sup (fun j => smoothSeminorm U E (P.boxCompact i) j)
    have hdec : ‖P.coeff i p u‖ * (freqWeight p) ^ m ≤ Cc i * q u * (freqWeight p)⁻¹ ^ 2 := by
      rw [inv_pow, le_mul_inv_iff₀ (pow_pos (freqWeight_pos p) 2)]
      calc ‖P.coeff i p u‖ * (freqWeight p) ^ m * (freqWeight p) ^ 2
          = ‖P.coeff i p u‖ * (freqWeight p) ^ (m + 2) := by ring
        _ ≤ Cc i * q u := hCc i u p
    calc ‖inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖
        ≤ ‖P.coeff i p u‖ * ‖μ (conjSmooth (P.basis i p))‖ := CStarModule.norm_inner_le E
      _ ≤ ‖P.coeff i p u‖ * (C * Cmax i * (freqWeight p) ^ m) :=
          mul_le_mul_of_nonneg_left hμ_le (norm_nonneg _)
      _ = (C * Cmax i) * (‖P.coeff i p u‖ * (freqWeight p) ^ m) := by ring
      _ ≤ (C * Cmax i) * (Cc i * q u * (freqWeight p)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left hdec (mul_nonneg hC0 (hCmax0 i))
      _ = D i * q u * (freqWeight p)⁻¹ ^ 2 := by ring

lemma canonicalPairing_summable_inner (u : SmoothFun U E) (μ : CompactDist U E)
    (i : (makeCubePOU U).ι) :
    Summable (fun p : Fin n → ℤ =>
      inner A ((makeCubePOU U).coeff i p u) (μ (conjSmooth ((makeCubePOU U).basis i p)))) := by
  obtain ⟨_, d, D, hD0, _, hbound⟩ := canonicalPairing_support_and_bound (A := A) μ
  refine Summable.of_norm_bounded ?_ (fun p => hbound i u p)
  exact (summable_inv_freqWeight_sq n).mul_left _

omit [StarOrderedRing A] in
lemma canonicalPairing_eq_finset_sum (u : SmoothFun U E) (μ : CompactDist U E)
    (F : Finset (makeCubePOU U).ι)
    (hF : ∀ i ∉ F, ∀ p : Fin n → ℤ, μ (conjSmooth ((makeCubePOU U).basis i p)) = 0) :
    canonicalPairing A U E u μ =
      ∑ i ∈ F, ∑' p : Fin n → ℤ,
        inner A ((makeCubePOU U).coeff i p u) (μ (conjSmooth ((makeCubePOU U).basis i p))) := by
  unfold canonicalPairing
  refine tsum_eq_sum fun i hi => ?_
  simp_rw [hF i hi]
  simp

lemma isCanonicalPairing_canonicalPairing :
    IsCanonicalPairing A U E (canonicalPairing A U E) where
  on_pureTensor := by
    intro φ e μ
    let P := makeCubePOU U
    let L : SmoothFun U ℂ →+ A :=
      { toFun := fun ψ => inner A e (μ (conjSmooth ψ))
        map_zero' := by
          have hz : conjSmooth (0 : SmoothFun U ℂ) = 0 := by apply SmoothFun.ext; intro x; simp [conjSmooth]
          simp [hz]
        map_add' := fun ψ₁ ψ₂ => by
          have ha : conjSmooth (ψ₁ + ψ₂) = conjSmooth ψ₁ + conjSmooth ψ₂ := by
            apply SmoothFun.ext; intro x; simp [conjSmooth]
          simp [ha, map_add, CStarModule.inner_add_right] }
    have hL_cont : Continuous L := by
      have h1 : Continuous (fun ψ : SmoothFun U ℂ => μ (conjSmooth ψ)) :=
        μ.continuous.comp continuous_conjSmooth
      exact (CStarModule.continuous_inner (A := A) (E := E)).comp (continuous_const.prodMk h1)
    have hpiece : ∀ i : P.ι,
        (∑' p : Fin n → ℤ, inner A (P.coeff i p (pureTensor U φ e))
            (μ (conjSmooth (P.basis i p)))) = L (P.pieceSmooth i φ) := by
      intro i
      have hs := (P.hasSum_piece i φ).map L hL_cont
      change HasSum (fun p : Fin n → ℤ => L (pureTensor U (P.basis i p) (P.coeff i p φ)))
        (L (P.pieceSmooth i φ)) at hs
      have hterm : (fun p : Fin n → ℤ => L (pureTensor U (P.basis i p) (P.coeff i p φ))) =
          fun p : Fin n → ℤ => inner A (P.coeff i p (pureTensor U φ e))
            (μ (conjSmooth (P.basis i p))) := by
        ext p
        have hpt : pureTensor U (P.basis i p) (P.coeff i p φ) = P.coeff i p φ • P.basis i p := by
          apply SmoothFun.ext; intro x; simp [pureTensor, mul_comm]
        rw [hpt]
        simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, conjSmooth_smul, map_smul,
          CStarModule.inner_smul_right_complex, P.coeff_pureTensor,
          CStarModule.inner_smul_left_complex]
      rw [hterm] at hs
      exact hs.tsum_eq
    have htot := (P.hasSum_pieces φ).map L hL_cont
    change HasSum (fun i : P.ι => L (P.pieceSmooth i φ)) (L φ) at htot
    change ∑' i : P.ι, ∑' p : Fin n → ℤ,
        inner A (P.coeff i p (pureTensor U φ e)) (μ (conjSmooth (P.basis i p))) = L φ
    rw [← htot.tsum_eq]
    exact tsum_congr hpiece
  add_left := by
    intro u₁ u₂ μ
    obtain ⟨F, _, _, _, hF, _⟩ := canonicalPairing_support_and_bound (A := A) μ
    rw [canonicalPairing_eq_finset_sum A (u₁ + u₂) μ F hF,
      canonicalPairing_eq_finset_sum A u₁ μ F hF,
      canonicalPairing_eq_finset_sum A u₂ μ F hF, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs1 := canonicalPairing_summable_inner (A := A) u₁ μ i
    have hs2 := canonicalPairing_summable_inner (A := A) u₂ μ i
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun p => ?_
    rw [(makeCubePOU U).coeff_add i p u₁ u₂, CStarModule.inner_add_left]
  smul_left := by
    intro c u μ
    obtain ⟨F, _, _, _, hF, _⟩ := canonicalPairing_support_and_bound (A := A) μ
    rw [canonicalPairing_eq_finset_sum A (c • u) μ F hF,
      canonicalPairing_eq_finset_sum A u μ F hF, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ((canonicalPairing_summable_inner (A := A) u μ i).hasSum.const_smul (star c)).tsum_eq]
    refine tsum_congr fun p => ?_
    rw [(makeCubePOU U).coeff_smul i p c u, CStarModule.inner_smul_left_complex]
  smulA_left := by
    intro a u μ
    obtain ⟨F, _, _, _, hF, _⟩ := canonicalPairing_support_and_bound (A := A) μ
    rw [canonicalPairing_eq_finset_sum A (smulSmooth A a u) μ F hF,
      canonicalPairing_eq_finset_sum A u μ F hF, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs := (canonicalPairing_summable_inner (A := A) u μ i).hasSum.mul_right (star a)
    rw [← hs.tsum_eq]
    refine tsum_congr fun p => ?_
    rw [(makeCubePOU U).coeff_smulSmooth A i p a u, CStarModule.inner_op_smul_left]
  add_right := by
    intro u μ₁ μ₂
    classical
    obtain ⟨F₁, _, _, _, hF₁, _⟩ := canonicalPairing_support_and_bound (A := A) μ₁
    obtain ⟨F₂, _, _, _, hF₂, _⟩ := canonicalPairing_support_and_bound (A := A) μ₂
    let F := F₁ ∪ F₂
    have hF12 : ∀ i ∉ F, ∀ p : Fin n → ℤ, (μ₁ + μ₂) (conjSmooth ((makeCubePOU U).basis i p)) = 0 := by
      intro i hi p
      have h1 : i ∉ F₁ := fun h => hi (Finset.mem_union_left F₂ h)
      have h2 : i ∉ F₂ := fun h => hi (Finset.mem_union_right F₁ h)
      simp [hF₁ i h1 p, hF₂ i h2 p]
    have hF1' : ∀ i ∉ F, ∀ p : Fin n → ℤ, μ₁ (conjSmooth ((makeCubePOU U).basis i p)) = 0 :=
      fun i hi p => hF₁ i (fun h => hi (Finset.mem_union_left F₂ h)) p
    have hF2' : ∀ i ∉ F, ∀ p : Fin n → ℤ, μ₂ (conjSmooth ((makeCubePOU U).basis i p)) = 0 :=
      fun i hi p => hF₂ i (fun h => hi (Finset.mem_union_right F₁ h)) p
    rw [canonicalPairing_eq_finset_sum A u (μ₁ + μ₂) F hF12,
      canonicalPairing_eq_finset_sum A u μ₁ F hF1',
      canonicalPairing_eq_finset_sum A u μ₂ F hF2', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs1 := canonicalPairing_summable_inner (A := A) u μ₁ i
    have hs2 := canonicalPairing_summable_inner (A := A) u μ₂ i
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun p => ?_
    simp [CStarModule.inner_add_right]
  smul_right := by
    intro c u μ
    obtain ⟨F, _, _, _, hF, _⟩ := canonicalPairing_support_and_bound (A := A) μ
    have hFc : ∀ i ∉ F, ∀ p : Fin n → ℤ, (c • μ) (conjSmooth ((makeCubePOU U).basis i p)) = 0 := by
      intro i hi p; simp [hF i hi p]
    rw [canonicalPairing_eq_finset_sum A u (c • μ) F hFc,
      canonicalPairing_eq_finset_sum A u μ F hF, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ((canonicalPairing_summable_inner (A := A) u μ i).hasSum.const_smul c).tsum_eq]
    refine tsum_congr fun p => ?_
    simp [CStarModule.inner_smul_right_complex]
  smulA_right := by
    intro a u μ
    obtain ⟨F, _, _, _, hF, _⟩ := canonicalPairing_support_and_bound (A := A) μ
    have hFa : ∀ i ∉ F, ∀ p : Fin n → ℤ,
        (smulDist A a μ) (conjSmooth ((makeCubePOU U).basis i p)) = 0 := by
      intro i hi p; simp [smulDist, hF i hi p]
    rw [canonicalPairing_eq_finset_sum A u (smulDist A a μ) F hFa,
      canonicalPairing_eq_finset_sum A u μ F hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs := (canonicalPairing_summable_inner (A := A) u μ i).hasSum.mul_left a
    rw [← hs.tsum_eq]
    refine tsum_congr fun p => ?_
    simp [smulDist, actCLM, CStarModule.inner_op_smul_right]
  continuous_left := by
    intro μ
    let P := makeCubePOU U
    obtain ⟨F, d, D, hD0, hF, hbound⟩ := canonicalPairing_support_and_bound (A := A) μ
    let S : ℝ := ∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2
    have hS0 : 0 ≤ S := tsum_nonneg fun p => by positivity
    let hadd : AddMonoidHom (SmoothFun U E) A :=
      { toFun := fun u => canonicalPairing A U E u μ
        map_zero' := by
          rw [canonicalPairing_eq_finset_sum A 0 μ F hF]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hc0 : ∀ p, (makeCubePOU U).coeff i p (0 : SmoothFun U E) = 0 := fun p => by
            have h0 : (makeCubePOU U).coeff i p ((0 : ℂ) • (0 : SmoothFun U E)) =
                (0 : ℂ) • (makeCubePOU U).coeff i p 0 :=
              (makeCubePOU U).coeff_smul i p 0 0
            simpa using h0
          simp [hc0]
        map_add' := fun u₁ u₂ => by
          rw [canonicalPairing_eq_finset_sum A (u₁ + u₂) μ F hF,
            canonicalPairing_eq_finset_sum A u₁ μ F hF,
            canonicalPairing_eq_finset_sum A u₂ μ F hF, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hs1 := canonicalPairing_summable_inner (A := A) u₁ μ i
          have hs2 := canonicalPairing_summable_inner (A := A) u₂ μ i
          rw [← hs1.tsum_add hs2]
          refine tsum_congr fun p => ?_
          rw [P.coeff_add i p u₁ u₂, CStarModule.inner_add_left] }
    refine continuous_of_continuousAt_zero hadd ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := (∑ i ∈ F, D i) * S + 1
    have hMpos : 0 < M := by
      have : 0 ≤ (∑ i ∈ F, D i) * S := mul_nonneg (Finset.sum_nonneg fun i _ => hD0 i) hS0
      linarith
    let s : Finset (CompactIn U × ℕ) :=
      F.biUnion fun i => (Finset.range (n * (d + 2) + 1)).image fun j => (P.boxCompact i, j)
    rw [((withSeminorms_smoothSeminormFamily U E).hasBasis_zero_ball).eventually_iff]
    refine ⟨(s, ε / M), div_pos hε hMpos, fun u hu => ?_⟩
    simp only [Seminorm.mem_ball_zero] at hu
    rw [dist_zero_right]
    change ‖canonicalPairing A U E u μ‖ < ε
    rw [canonicalPairing_eq_finset_sum A u μ F hF]
    have hle : ‖∑ i ∈ F, ∑' p : Fin n → ℤ, inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖ ≤
        ((∑ i ∈ F, D i) * S) * (s.sup (smoothSeminormFamily U E) u) := by
      calc ‖∑ i ∈ F, ∑' p : Fin n → ℤ, inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖
          ≤ ∑ i ∈ F, ‖∑' p : Fin n → ℤ, inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ F, ∑' p : Fin n → ℤ, ‖inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun p => hbound i u p) ((summable_inv_freqWeight_sq n).mul_left _))
        _ ≤ ∑ i ∈ F, D i * (s.sup (smoothSeminormFamily U E) u) * S := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hq : (Finset.range (n * (d + 2) + 1)).sup
                (fun j => smoothSeminorm U E (P.boxCompact i) j) u ≤
                s.sup (smoothSeminormFamily U E) u := by
              refine Seminorm.le_def.mp (Finset.sup_le fun j hj => ?_) u
              have hmem : (P.boxCompact i, j) ∈ s :=
                Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
              exact Finset.le_sup (f := smoothSeminormFamily U E) hmem
            have hterm : ∀ p : Fin n → ℤ,
                ‖inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖ ≤
                  (D i * s.sup (smoothSeminormFamily U E) u) * (freqWeight p)⁻¹ ^ 2 := fun p =>
              (hbound i u p).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hq (hD0 i)) (by positivity))
            have htsum_le := Summable.tsum_le_tsum hterm
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hbound i u p)
                ((summable_inv_freqWeight_sq n).mul_left _))
              ((summable_inv_freqWeight_sq n).mul_left _)
            simpa only [tsum_mul_left, S] using htsum_le
        _ = ((∑ i ∈ F, D i) * S) * (s.sup (smoothSeminormFamily U E) u) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
    have hcoeff_lt : (∑ i ∈ F, D i) * S < M := by simp [M]
    have hnorm_nonneg : 0 ≤ s.sup (smoothSeminormFamily U E) u := apply_nonneg _ _
    calc ‖∑ i ∈ F, ∑' p : Fin n → ℤ, inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖
        ≤ ((∑ i ∈ F, D i) * S) * (s.sup (smoothSeminormFamily U E) u) := hle
      _ ≤ M * (s.sup (smoothSeminormFamily U E) u) :=
          mul_le_mul_of_nonneg_right hcoeff_lt.le hnorm_nonneg
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hu hMpos
      _ = ε := mul_div_cancel₀ ε hMpos.ne'
  continuous_right := by
    intro u
    let P := makeCubePOU U
    let hadd : AddMonoidHom (CompactDist U E) A :=
      { toFun := fun μ => canonicalPairing A U E u μ
        map_zero' := by
          unfold canonicalPairing
          simp
        map_add' := fun μ₁ μ₂ => by
          classical
          obtain ⟨F₁, _, _, _, hF₁, _⟩ := canonicalPairing_support_and_bound (A := A) μ₁
          obtain ⟨F₂, _, _, _, hF₂, _⟩ := canonicalPairing_support_and_bound (A := A) μ₂
          let F := F₁ ∪ F₂
          have hF12 : ∀ i ∉ F, ∀ p : Fin n → ℤ, (μ₁ + μ₂) (conjSmooth ((makeCubePOU U).basis i p)) = 0 := by
            intro i hi p
            rw [add_apply, hF₁ i (fun h => hi (Finset.mem_union_left F₂ h)) p,
              hF₂ i (fun h => hi (Finset.mem_union_right F₁ h)) p, add_zero]
          have hF1' : ∀ i ∉ F, ∀ p : Fin n → ℤ, μ₁ (conjSmooth ((makeCubePOU U).basis i p)) = 0 :=
            fun i hi p => hF₁ i (fun h => hi (Finset.mem_union_left F₂ h)) p
          have hF2' : ∀ i ∉ F, ∀ p : Fin n → ℤ, μ₂ (conjSmooth ((makeCubePOU U).basis i p)) = 0 :=
            fun i hi p => hF₂ i (fun h => hi (Finset.mem_union_right F₁ h)) p
          rw [canonicalPairing_eq_finset_sum A u (μ₁ + μ₂) F hF12,
            canonicalPairing_eq_finset_sum A u μ₁ F hF1',
            canonicalPairing_eq_finset_sum A u μ₂ F hF2', ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← (canonicalPairing_summable_inner (A := A) u μ₁ i).tsum_add
            (canonicalPairing_summable_inner (A := A) u μ₂ i)]
          exact tsum_congr fun p => by simp [CStarModule.inner_add_right] }
    refine continuous_of_continuousAt_zero hadd ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    let _ : Encodable P.ι := P.enc
    -- Construct a single von Neumann bounded set `B ⊆ SmoothFun U ℂ` controlling all terms
    let α : P.ι → (Fin n → ℤ) → ℝ := fun i p =>
      (encWeight i)⁻¹ * (freqWeight p) ^ 2 * ‖P.coeff i p u‖
    let B : Set (SmoothFun U ℂ) :=
      Set.range fun ip : P.ι × (Fin n → ℤ) => ((α ip.1 ip.2 : ℂ) • conjSmooth (P.basis ip.1 ip.2))
    have hB_bdd : IsVonNBounded ℂ B := by
      rw [(withSeminorms_smoothSeminormFamily U ℂ).isVonNBounded_iff_seminorm_bddAbove]
      rintro ⟨K, k⟩
      let FK : Finset P.ι := (P.locally_finite K).toFinset
      have hbi : ∀ i : P.ι, ∃ Mi ≥ 0, ∀ p : Fin n → ℤ,
          smoothSeminorm U ℂ K k ((α i p : ℂ) • conjSmooth (P.basis i p)) ≤ Mi := by
        intro i
        obtain ⟨Cb, hCb0, hCb⟩ := P.basis_seminorm_le i k
        obtain ⟨Cc, hCc0, hCc⟩ := P.coeff_decay (E := E) i (k + 2)
        let q := (Finset.range (n * (k + 2) + 1)).sup (fun j => smoothSeminorm U E (P.boxCompact i) j)
        refine ⟨(encWeight i)⁻¹ * Cb * (Cc * q u),
          mul_nonneg (mul_nonneg (inv_nonneg.mpr (encWeight_pos i).le) hCb0)
            (mul_nonneg hCc0 (apply_nonneg _ _)), fun p => ?_⟩
        rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg (inv_nonneg.mpr (encWeight_pos i).le)
            (pow_nonneg (freqWeight_pos p).le 2)) (norm_nonneg _))]
        calc α i p * smoothSeminorm U ℂ K k (conjSmooth (P.basis i p))
            ≤ α i p * (Cb * (freqWeight p) ^ k) :=
              mul_le_mul_of_nonneg_left (hCb K p).2
                (mul_nonneg (mul_nonneg (inv_nonneg.mpr (encWeight_pos i).le)
                  (pow_nonneg (freqWeight_pos p).le 2)) (norm_nonneg _))
          _ = (encWeight i)⁻¹ * Cb * (‖P.coeff i p u‖ * (freqWeight p) ^ (k + 2)) := by
              simp only [α]; ring
          _ ≤ (encWeight i)⁻¹ * Cb * (Cc * q u) :=
              mul_le_mul_of_nonneg_left (hCc u p)
                (mul_nonneg (inv_nonneg.mpr (encWeight_pos i).le) hCb0)
      choose Mi hMi0 hMi using hbi
      refine ⟨∑ i ∈ FK, Mi i, ?_⟩
      rintro _ ⟨_, ⟨⟨i, p⟩, rfl⟩, rfl⟩
      by_cases hi : i ∈ FK
      · exact (hMi i p).trans (Finset.single_le_sum (fun j _ => hMi0 j) hi)
      · have hdisj : ¬ (K.1 ∩ boxSet (P.c i) (fun _ => P.r i)).Nonempty := fun hne =>
          hi ((Set.Finite.mem_toFinset _).mpr hne)
        change smoothSeminorm U ℂ K k ((α i p : ℂ) • conjSmooth (P.basis i p)) ≤ _
        rw [map_smul_eq_mul, P.conj_basis_seminorm_zero_of_disjoint K i hdisj k p, mul_zero]
        exact Finset.sum_nonneg fun j _ => hMi0 j
    let W : ℝ := (∑' i : P.ι, encWeight i) * (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) + 1
    have hWpos : 0 < W := by
      have h1 : 0 ≤ ∑' i : P.ι, encWeight i := tsum_nonneg fun i => (encWeight_pos i).le
      have h2 : 0 ≤ ∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2 := tsum_nonneg fun p => by positivity
      linarith [mul_nonneg h1 h2]
    have hbasis := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := SmoothFun U ℂ) (F := E)
      (σ := RingHom.id ℂ) (Metric.nhds_basis_ball (x := (0 : E)))
    rw [hbasis.eventually_iff]
    refine ⟨(B, ε / W), ⟨hB_bdd, div_pos hε hWpos⟩, fun μ hμ => ?_⟩
    rw [dist_zero_right]
    change ‖canonicalPairing A U E u μ‖ < ε
    obtain ⟨F, _, _, _, hF, hbound⟩ := canonicalPairing_support_and_bound (A := A) μ
    rw [canonicalPairing_eq_finset_sum A u μ F hF]
    have hterm_le : ∀ (i : P.ι) (p : Fin n → ℤ),
        ‖inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖ ≤
          encWeight i * (freqWeight p)⁻¹ ^ 2 * (ε / W) := by
      intro i p
      by_cases hc : P.coeff i p u = 0
      · simp only [hc, CStarModule.inner_zero_left, norm_zero]
        exact mul_nonneg (mul_nonneg (encWeight_pos i).le (by positivity)) (div_pos hε hWpos).le
      · have hα_pos : 0 < α i p :=
          mul_pos (mul_pos (inv_pos.mpr (encWeight_pos i)) (pow_pos (freqWeight_pos p) 2))
            (norm_pos_iff.mpr hc)
        have hmem : ((α i p : ℂ) • conjSmooth (P.basis i p)) ∈ B := ⟨(i, p), rfl⟩
        have hlt : ‖μ ((α i p : ℂ) • conjSmooth (P.basis i p))‖ < ε / W := by
          simpa [Metric.mem_ball, dist_zero_right] using hμ _ hmem
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hlt
        have h1 : ‖P.coeff i p u‖ * ‖μ (conjSmooth (P.basis i p))‖ ≤
            encWeight i * (freqWeight p)⁻¹ ^ 2 * (ε / W) := by
          have hwi := (encWeight_pos i).ne'
          have hfw := (freqWeight_pos p).ne'
          have hprod : ‖P.coeff i p u‖ * ‖μ (conjSmooth (P.basis i p))‖ =
              encWeight i * (freqWeight p)⁻¹ ^ 2 * (α i p * ‖μ (conjSmooth (P.basis i p))‖) := by
            simp only [α, inv_pow]
            field_simp [hwi, hfw]
          rw [hprod]
          exact mul_le_mul_of_nonneg_left hlt.le (mul_nonneg (encWeight_pos i).le (by positivity))
        exact (CStarModule.norm_inner_le E).trans h1
    have hsum_le : ‖∑ i ∈ F, ∑' p : Fin n → ℤ, inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖ ≤
        (∑' i : P.ι, encWeight i) * (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (ε / W) := by
      calc ‖∑ i ∈ F, ∑' p : Fin n → ℤ, inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖
          ≤ ∑ i ∈ F, ‖∑' p : Fin n → ℤ, inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ F, ∑' p : Fin n → ℤ, ‖inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun p => hbound i u p) ((summable_inv_freqWeight_sq n).mul_left _))
        _ ≤ ∑ i ∈ F, encWeight i * ((∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (ε / W)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle_p := Summable.tsum_le_tsum (fun p => hterm_le i p)
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hbound i u p)
                ((summable_inv_freqWeight_sq n).mul_left _))
              (((summable_inv_freqWeight_sq n).mul_left (encWeight i)).mul_right (ε / W))
            simpa only [tsum_mul_left, tsum_mul_right, mul_assoc] using hle_p
        _ = (∑ i ∈ F, encWeight i) * ((∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (ε / W)) := by
            rw [Finset.sum_mul]
        _ ≤ (∑' i : P.ι, encWeight i) * ((∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (ε / W)) := by
            refine mul_le_mul_of_nonneg_right
              (summable_encWeight.sum_le_tsum F (fun j _ => (encWeight_pos j).le)) ?_
            exact mul_nonneg (tsum_nonneg fun p => by positivity) (div_pos hε hWpos).le
        _ = (∑' i : P.ι, encWeight i) * (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (ε / W) := by
            ring
    have hltW : (∑' i : P.ι, encWeight i) * (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) < W := by
      simp [W]
    calc ‖∑ i ∈ F, ∑' p : Fin n → ℤ, inner A (P.coeff i p u) (μ (conjSmooth (P.basis i p)))‖
        ≤ (∑' i : P.ι, encWeight i) * (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (ε / W) := hsum_le
      _ < W * (ε / W) := mul_lt_mul_of_pos_right hltW (div_pos hε hWpos)
      _ = ε := mul_div_cancel₀ ε hWpos.ne'

end CanonicalPairingSection

end OMA.S_mo_18566.Proof

namespace OMA.S_mo_18566.Proof

open Filter Topology Set Complex MeasureTheory Bornology
open scoped BigOperators Real
open OMA.S_mo_18566.FourierEngine

section KernelHelpers

/-- Casting the dimension index preserves `iterFourierCoeff`. -/
lemma iterFourierCoeff_cast {k l : ℕ} (he : k = l) (c r : Fin l → ℝ)
    (f : (Fin l → ℝ) → ℂ) (p : Fin l → ℤ) :
    iterFourierCoeff (c ∘ Fin.cast he) (r ∘ Fin.cast he)
      (fun z => f (z ∘ Fin.cast he.symm)) (p ∘ Fin.cast he) =
    iterFourierCoeff c r f p := by
  subst he
  rfl

/-- Factorization of iterated Fourier coefficients on a product of two boxes. -/
lemma iterFourierCoeff_append_mul :
    ∀ {n m : ℕ} (c₁ r₁ : Fin n → ℝ) (c₂ r₂ : Fin m → ℝ)
      (g : (Fin n → ℝ) → ℂ) (h : (Fin m → ℝ) → ℂ)
      (p : Fin n → ℤ) (q : Fin m → ℤ),
      Continuous g → Continuous h →
      iterFourierCoeff (Fin.append c₁ c₂) (Fin.append r₁ r₂)
        (fun z => g (fun a => z (Fin.castAdd m a)) * h (fun b => z (Fin.natAdd n b)))
        (Fin.append p q) =
      iterFourierCoeff c₁ r₁ g p * iterFourierCoeff c₂ r₂ h q
  | 0, m, c₁, r₁, c₂, r₂, g, h, p, q, _, hh => by
    have he : 0 + m = m := zero_add m
    have hc : Fin.append c₁ c₂ = c₂ ∘ Fin.cast he := by
      ext k
      have hk : k = Fin.natAdd 0 (Fin.cast he k) := by ext; simp [Fin.natAdd]
      conv_lhs => rw [hk]
      rw [Fin.append_right]
      rfl
    have hr : Fin.append r₁ r₂ = r₂ ∘ Fin.cast he := by
      ext k
      have hk : k = Fin.natAdd 0 (Fin.cast he k) := by ext; simp [Fin.natAdd]
      conv_lhs => rw [hk]
      rw [Fin.append_right]
      rfl
    have hp : Fin.append p q = q ∘ Fin.cast he := by
      ext k
      have hk : k = Fin.natAdd 0 (Fin.cast he k) := by ext; simp [Fin.natAdd]
      conv_lhs => rw [hk]
      rw [Fin.append_right]
      rfl
    have hf : (fun z : Fin (0 + m) → ℝ =>
        g (fun a => z (Fin.castAdd m a)) * h (fun b => z (Fin.natAdd 0 b))) =
        fun z => (g ![] • h) (z ∘ Fin.cast he.symm) := by
      ext z
      have hg : (fun a : Fin 0 => z (Fin.castAdd m a)) = ![] := Subsingleton.elim _ _
      have hh' : (fun b : Fin m => z (Fin.natAdd 0 b)) = z ∘ Fin.cast he.symm := by
        ext b
        simp only [Function.comp_apply]
        congr 1
        ext
        simp [Fin.natAdd]
      rw [hg, hh']
      rfl
    rw [hc, hr, hp, hf, iterFourierCoeff_cast he c₂ r₂ (g ![] • h) q]
    have hsm : iterFourierCoeff c₂ r₂ (g ![] • h) q = g ![] • iterFourierCoeff c₂ r₂ h q :=
      iterFourierCoeff_smul (g ![]) c₂ r₂ h q hh
    simpa [iterFourierCoeff, smul_eq_mul] using hsm
  | n + 1, m, c₁, r₁, c₂, r₂, g, h, p, q, hg, hh => by
    have he : (n + 1) + m = (n + m) + 1 := Nat.succ_add n m
    let c' : Fin ((n + m) + 1) → ℝ := Fin.cons (c₁ 0) (Fin.append (Fin.tail c₁) c₂)
    let r' : Fin ((n + m) + 1) → ℝ := Fin.cons (r₁ 0) (Fin.append (Fin.tail r₁) r₂)
    let p' : Fin ((n + m) + 1) → ℤ := Fin.cons (p 0) (Fin.append (Fin.tail p) q)
    let f' : (Fin ((n + m) + 1) → ℝ) → ℂ := fun w =>
      g (Fin.cons (w 0) (fun a => w (Fin.castAdd m a).succ)) *
        h (fun b => w (Fin.natAdd n b).succ)
    have hcast_append : ∀ {α : Type} (u : Fin (n + 1) → α) (v : Fin m → α),
        Fin.append u v = Fin.cons (u 0) (Fin.append (Fin.tail u) v) ∘ Fin.cast he := by
      intro α u v
      ext k
      refine Fin.addCases (fun a => ?_) (fun b => ?_) k
      · rw [Fin.append_left]
        refine Fin.cases ?_ (fun a' => ?_) a
        · have h0 : Fin.cast he (Fin.castAdd m 0) = 0 := by ext; simp
          simp only [Function.comp_apply, h0, Fin.cons_zero]
        · have hs : Fin.cast he (Fin.castAdd m a'.succ) = (Fin.castAdd m a').succ := by
            ext; simp
          simp only [Function.comp_apply, hs, Fin.cons_succ, Fin.append_left, Fin.tail]
      · rw [Fin.append_right]
        have hs : Fin.cast he (Fin.natAdd (n + 1) b) = (Fin.natAdd n b).succ := by
          ext; simp [Fin.natAdd]; omega
        simp only [Function.comp_apply, hs, Fin.cons_succ, Fin.append_right]
    have hc : Fin.append c₁ c₂ = c' ∘ Fin.cast he := hcast_append c₁ c₂
    have hr : Fin.append r₁ r₂ = r' ∘ Fin.cast he := hcast_append r₁ r₂
    have hp : Fin.append p q = p' ∘ Fin.cast he := hcast_append p q
    have hf : (fun z : Fin ((n + 1) + m) → ℝ =>
        g (fun a => z (Fin.castAdd m a)) * h (fun b => z (Fin.natAdd (n + 1) b))) =
        fun z => f' (z ∘ Fin.cast he.symm) := by
      ext z
      simp only [f', Function.comp_apply]
      congr 1
      · congr 1
        ext a
        refine Fin.cases ?_ (fun a' => ?_) a
        · simp only [Fin.cons_zero]
          rfl
        · simp only [Fin.cons_succ]
          rfl
      · congr 1
        ext b
        congr 1; exact Fin.ext (by simp [Fin.natAdd]; omega)
    rw [hc, hr, hp, hf, iterFourierCoeff_cast he c' r' f' p']
    simp only [iterFourierCoeff, c', r', p', Fin.cons_zero, Fin.tail_cons]
    have hinner : ∀ t : ℝ,
        iterFourierCoeff (Fin.append (Fin.tail c₁) c₂) (Fin.append (Fin.tail r₁) r₂)
          (fun y => f' (Fin.cons t y)) (Fin.append (Fin.tail p) q) =
        iterFourierCoeff (Fin.tail c₁) (Fin.tail r₁) (fun y => g (Fin.cons t y)) (Fin.tail p) *
          iterFourierCoeff c₂ r₂ h q := by
      intro t
      have hfeq : (fun y : Fin (n + m) → ℝ => f' (Fin.cons t y)) =
          fun y => (fun u => g (Fin.cons t u)) (fun a => y (Fin.castAdd m a)) *
            h (fun b => y (Fin.natAdd n b)) := by
        ext y
        simp only [f', Fin.cons_zero, Fin.cons_succ]
      rw [hfeq]
      exact iterFourierCoeff_append_mul (Fin.tail c₁) (Fin.tail r₁) c₂ r₂
        (fun u => g (Fin.cons t u)) h (Fin.tail p) q
        (hg.comp (continuous_fin_cons.comp (continuous_const.prodMk continuous_id))) hh
    simp_rw [hinner]
    rw [smul_mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [smul_eq_mul, mul_assoc]

lemma prodCoeff_tensorProd {n : ℕ} {X Y : TopologicalSpace.Opens (Fin n → ℝ)}
    (PX : CubePOU X) (PY : CubePOU Y) (i : PX.ι) (j : PY.ι) (p q : Fin n → ℤ)
    (φ : SmoothFun X ℂ) (ψ : SmoothFun Y ℂ) :
    prodCoeff PX PY i j p q (tensorProd φ ψ) = PX.coeff i p φ * PY.coeff j q ψ := by
  have hpiece : prodPiece PX PY i j (tensorProd φ ψ) =
      fun z => PX.piece i φ (fun a => z (Fin.castAdd n a)) *
        PY.piece j ψ (fun b => z (Fin.natAdd n b)) := by
    ext z
    simp only [prodPiece, CubePOU.piece, smul_eq_mul]
    let x := ((prodAppendLIE n).symm z).1
    let y := ((prodAppendLIE n).symm z).2
    have hxy_eq : (prodAppendLIE n).symm z = (x, y) := (Prod.eta _).symm
    have hx_eq : (fun a => z (Fin.castAdd n a)) = x := rfl
    have hy_eq : (fun b => z (Fin.natAdd n b)) = y := rfl
    rw [hxy_eq, hx_eq, hy_eq]
    by_cases hx : x ∈ (X : Set (Fin n → ℝ)) <;> by_cases hy : y ∈ (Y : Set (Fin n → ℝ))
    · have hxy : (x, y) ∈ (prodOpens X Y : Set _) := ⟨hx, hy⟩
      simp only [extendZero_of_mem hx, extendZero_of_mem hy, extendZero_of_mem hxy, tensorProd]
      ring
    · have hxy : (x, y) ∉ (prodOpens X Y : Set _) := fun h => hy h.2
      simp [extendZero_of_not_mem hy, extendZero_of_not_mem hxy]
    · have hxy : (x, y) ∉ (prodOpens X Y : Set _) := fun h => hx h.1
      simp [extendZero_of_not_mem hx, extendZero_of_not_mem hxy]
    · have hxy : (x, y) ∉ (prodOpens X Y : Set _) := fun h => hx h.1
      simp [extendZero_of_not_mem hx, extendZero_of_not_mem hxy]
  simp only [prodCoeff, hpiece]
  exact iterFourierCoeff_append_mul (PX.c i) (fun _ => PX.r i) (PY.c j) (fun _ => PY.r j)
    (PX.piece i φ) (PY.piece j ψ) p q (PX.contDiff_piece i φ).continuous (PY.contDiff_piece j ψ).continuous

/-- Compact projections of a compact set in `prodOpens X Y`. -/
def compactFst {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : TopologicalSpace.Opens V} {Y : TopologicalSpace.Opens W}
    (K : CompactIn (prodOpens X Y)) : CompactIn X :=
  ⟨Prod.fst '' K.1, K.2.1.image continuous_fst, by rintro _ ⟨p, hp, rfl⟩; exact (K.2.2 hp).1⟩

def compactSnd {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : TopologicalSpace.Opens V} {Y : TopologicalSpace.Opens W}
    (K : CompactIn (prodOpens X Y)) : CompactIn Y :=
  ⟨Prod.snd '' K.1, K.2.1.image continuous_snd, by rintro _ ⟨p, hp, rfl⟩; exact (K.2.2 hp).2⟩

/-- Seminorm bound on `tensorProd φ ψ`. -/
lemma smoothSeminorm_tensorProd_le {n : ℕ} {X Y : TopologicalSpace.Opens (Fin n → ℝ)}
    (K : CompactIn (prodOpens X Y)) (k : ℕ) (φ : SmoothFun X ℂ) (ψ : SmoothFun Y ℂ) :
    smoothSeminorm (prodOpens X Y) ℂ K k (tensorProd φ ψ) ≤
      (2 : ℝ) ^ k *
        ((Finset.range (k + 1)).sup (fun j => smoothSeminorm X ℂ (compactFst K) j) φ) *
        ((Finset.range (k + 1)).sup (fun j => smoothSeminorm Y ℂ (compactSnd K) j) ψ) := by
  let qX := (Finset.range (k + 1)).sup (fun j => smoothSeminorm X ℂ (compactFst K) j)
  let qY := (Finset.range (k + 1)).sup (fun j => smoothSeminorm Y ℂ (compactSnd K) j)
  refine smoothSeminorm_le_of_forall K k (tensorProd φ ψ)
    (mul_nonneg (mul_nonneg (by positivity) (apply_nonneg qX φ)) (apply_nonneg qY ψ)) fun xy hxy => ?_
  have hEq : extendZero (prodOpens X Y : Set _) (tensorProd φ ψ).toFun =
      fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
        extendZero (X : Set _) φ.toFun w.1 * extendZero (Y : Set _) ψ.toFun w.2 := by
    ext ⟨x, y⟩
    by_cases hx : x ∈ (X : Set _) <;> by_cases hy : y ∈ (Y : Set _) <;>
      simp [extendZero, prodOpens, tensorProd, hx, hy]
  rw [hEq]
  have hcd1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : (Fin n → ℝ) × (Fin n → ℝ) => extendZero (X : Set _) φ.toFun w.1) (prodOpens X Y : Set _) :=
    φ.contDiffOn.comp contDiffOn_fst (fun _ hw => hw.1)
  have hcd2 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : (Fin n → ℝ) × (Fin n → ℝ) => extendZero (Y : Set _) ψ.toFun w.2) (prodOpens X Y : Set _) :=
    ψ.contDiffOn.comp contDiffOn_snd (fun _ hw => hw.2)
  have hleib := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) (n := k)
    hcd1 hcd2 (prodOpens X Y).isOpen.uniqueDiffOn (K.2.2 hxy) (by exact_mod_cast le_top)
  simp_rw [iteratedFDerivWithin_of_isOpen _ (prodOpens X Y).isOpen (K.2.2 hxy)] at hleib
  refine hleib.trans ?_
  have hfst_norm : ‖ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by rw [one_mul]; exact le_max_left ‖w.1‖ ‖w.2‖
  have hsnd_norm : ‖ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by rw [one_mul]; exact le_max_right ‖w.1‖ ‖w.2‖
  calc ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (fun w : (Fin n → ℝ) × (Fin n → ℝ) => extendZero (X : Set _) φ.toFun w.1) xy‖ *
        ‖iteratedFDeriv ℝ (k - j) (fun w : (Fin n → ℝ) × (Fin n → ℝ) => extendZero (Y : Set _) ψ.toFun w.2) xy‖
      ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * qX φ * qY ψ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 : ‖iteratedFDeriv ℝ j (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
            extendZero (X : Set _) φ.toFun w.1) xy‖ ≤ qX φ := by
          have hpre_open : IsOpen ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) ⁻¹' (X : Set _)) :=
            X.isOpen.preimage (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).continuous
          have hcomp := (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).iteratedFDerivWithin_comp_right
            (i := j) (f := extendZero (X : Set _) φ.toFun) (s := (X : Set _))
            φ.contDiffOn X.isOpen.uniqueDiffOn hpre_open.uniqueDiffOn (K.2.2 hxy).1
            (show ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
          simp only [ContinuousLinearMap.coe_fst'] at hpre_open hcomp
          rw [iteratedFDerivWithin_of_isOpen _ hpre_open (K.2.2 hxy).1,
            iteratedFDerivWithin_of_isOpen _ X.isOpen (K.2.2 hxy).1] at hcomp
          have hnorm : ‖iteratedFDeriv ℝ j (extendZero (X : Set _) φ.toFun ∘ Prod.fst) xy‖ ≤
              ‖iteratedFDeriv ℝ j (extendZero (X : Set _) φ.toFun) xy.1‖ *
                ‖ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)‖ ^ j := by
            rw [hcomp]
            simpa [Finset.prod_const] using
              (iteratedFDeriv ℝ j (extendZero (X : Set _) φ.toFun) xy.1).norm_compContinuousLinearMap_le
                (fun _ => ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
          calc ‖iteratedFDeriv ℝ j _ xy‖
              ≤ ‖iteratedFDeriv ℝ j (extendZero (X : Set _) φ.toFun) xy.1‖ * 1 ^ j :=
                hnorm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfst_norm j) (norm_nonneg _))
            _ = ‖iteratedFDeriv ℝ j (extendZero (X : Set _) φ.toFun) xy.1‖ := by simp
            _ ≤ smoothSeminorm X ℂ (compactFst K) j φ :=
                norm_iteratedFDeriv_le_smoothSeminorm (compactFst K) j φ ⟨xy, hxy, rfl⟩
            _ ≤ qX φ := Seminorm.le_def.mp
                (Finset.le_sup (f := fun l => smoothSeminorm X ℂ (compactFst K) l) hj) φ
        have h2 : ‖iteratedFDeriv ℝ (k - j) (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
            extendZero (Y : Set _) ψ.toFun w.2) xy‖ ≤ qY ψ := by
          have hpre_open : IsOpen ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) ⁻¹' (Y : Set _)) :=
            Y.isOpen.preimage (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).continuous
          have hcomp := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).iteratedFDerivWithin_comp_right
            (i := k - j) (f := extendZero (Y : Set _) ψ.toFun) (s := (Y : Set _))
            ψ.contDiffOn Y.isOpen.uniqueDiffOn hpre_open.uniqueDiffOn (K.2.2 hxy).2
            (show (((k - j : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
              WithTop.coe_le_coe.mpr le_top)
          simp only [ContinuousLinearMap.coe_snd'] at hpre_open hcomp
          rw [iteratedFDerivWithin_of_isOpen _ hpre_open (K.2.2 hxy).2,
            iteratedFDerivWithin_of_isOpen _ Y.isOpen (K.2.2 hxy).2] at hcomp
          have hnorm : ‖iteratedFDeriv ℝ (k - j) (extendZero (Y : Set _) ψ.toFun ∘ Prod.snd) xy‖ ≤
              ‖iteratedFDeriv ℝ (k - j) (extendZero (Y : Set _) ψ.toFun) xy.2‖ *
                ‖ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)‖ ^ (k - j) := by
            rw [hcomp]
            simpa [Finset.prod_const] using
              (iteratedFDeriv ℝ (k - j) (extendZero (Y : Set _) ψ.toFun) xy.2).norm_compContinuousLinearMap_le
                (fun _ => ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))
          have hmem : k - j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le k j))
          calc ‖iteratedFDeriv ℝ (k - j) _ xy‖
              ≤ ‖iteratedFDeriv ℝ (k - j) (extendZero (Y : Set _) ψ.toFun) xy.2‖ * 1 ^ (k - j) :=
                hnorm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsnd_norm _) (norm_nonneg _))
            _ = ‖iteratedFDeriv ℝ (k - j) (extendZero (Y : Set _) ψ.toFun) xy.2‖ := by simp
            _ ≤ smoothSeminorm Y ℂ (compactSnd K) (k - j) ψ :=
                norm_iteratedFDeriv_le_smoothSeminorm (compactSnd K) (k - j) ψ ⟨xy, hxy, rfl⟩
            _ ≤ qY ψ := Seminorm.le_def.mp
                (Finset.le_sup (f := fun l => smoothSeminorm Y ℂ (compactSnd K) l) hmem) ψ
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg qX φ))
    _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * qX φ * qY ψ := by
        simp only [Finset.sum_mul]
    _ = (2 : ℝ) ^ k * qX φ * qY ψ := by
        have hbin : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [hbin]

lemma continuous_tensorProd_left {n : ℕ} {X Y : TopologicalSpace.Opens (Fin n → ℝ)}
    (ψ : SmoothFun Y ℂ) :
    Continuous (fun φ : SmoothFun X ℂ => tensorProd φ ψ) := by
  let L : SmoothFun X ℂ →+ SmoothFun (prodOpens X Y) ℂ :=
    { toFun := fun φ => tensorProd φ ψ
      map_zero' := by apply SmoothFun.ext; intro p; simp [tensorProd]
      map_add' := fun φ₁ φ₂ => by apply SmoothFun.ext; intro p; simp [tensorProd, add_mul] }
  refine continuous_of_continuousAt_zero L ?_
  rw [ContinuousAt, map_zero, (withSeminorms_smoothSeminormFamily (prodOpens X Y) ℂ).tendsto_nhds]
  intro ⟨K, k⟩ ε hε
  let qY := (Finset.range (k + 1)).sup (fun j => smoothSeminorm Y ℂ (compactSnd K) j) ψ
  let M : ℝ := (2 : ℝ) ^ k * qY + 1
  have hMpos : 0 < M := by have : 0 ≤ qY := apply_nonneg _ _; positivity
  let s : Finset (CompactIn X × ℕ) := (Finset.range (k + 1)).image fun j => (compactFst K, j)
  rw [((withSeminorms_smoothSeminormFamily X ℂ).hasBasis_zero_ball).eventually_iff]
  refine ⟨(s, ε / M), div_pos hε hMpos, fun φ hφ => ?_⟩
  simp only [Seminorm.mem_ball_zero] at hφ
  change smoothSeminorm (prodOpens X Y) ℂ K k (tensorProd φ ψ - 0) < ε
  rw [sub_zero]
  have hsup : (Finset.range (k + 1)).sup (fun j => smoothSeminorm X ℂ (compactFst K) j) φ ≤
      s.sup (smoothSeminormFamily X ℂ) φ := by
    refine Seminorm.le_def.mp (Finset.sup_le fun j hj => ?_) φ
    have hmem : (compactFst K, j) ∈ s := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    exact Finset.le_sup (f := smoothSeminormFamily X ℂ) hmem
  calc smoothSeminorm (prodOpens X Y) ℂ K k (tensorProd φ ψ)
      ≤ (2 : ℝ) ^ k * ((Finset.range (k + 1)).sup (fun j => smoothSeminorm X ℂ (compactFst K) j) φ) * qY :=
        smoothSeminorm_tensorProd_le K k φ ψ
    _ = ((2 : ℝ) ^ k * qY) * ((Finset.range (k + 1)).sup (fun j => smoothSeminorm X ℂ (compactFst K) j) φ) := by ring
    _ ≤ M * (s.sup (smoothSeminormFamily X ℂ) φ) :=
        mul_le_mul (by linarith) hsup (apply_nonneg _ _) hMpos.le
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hφ hMpos
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

/-- Conjugate-swap `(conjSwap g)(x, y) = star (g(y, x))` from `C^∞(Y × X)` to `C^∞(X × Y)`. -/
noncomputable def conjSwap {n : ℕ} {X Y : TopologicalSpace.Opens (Fin n → ℝ)}
    (g : SmoothFun (prodOpens Y X) ℂ) : SmoothFun (prodOpens X Y) ℂ where
  toFun p := star (g.toFun ⟨(p.1.2, p.1.1), ⟨p.2.2, p.2.1⟩⟩)
  contDiffOn := by
    let swapLIE : ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₗᵢ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
      LinearIsometryEquiv.prodComm ℝ (Fin n → ℝ) (Fin n → ℝ)
    have hEq : extendZero (prodOpens X Y : Set _)
        (fun p : prodOpens X Y => star (g.toFun ⟨(p.1.2, p.1.1), ⟨p.2.2, p.2.1⟩⟩)) =
        Complex.conjCLE ∘ (extendZero (prodOpens Y X : Set _) g.toFun ∘ swapLIE) := by
      ext ⟨x, y⟩
      by_cases hx : x ∈ (X : Set _) <;> by_cases hy : y ∈ (Y : Set _)
      · have hxy : (x, y) ∈ (prodOpens X Y : Set _) := ⟨hx, hy⟩
        have hyx : (y, x) ∈ (prodOpens Y X : Set _) := ⟨hy, hx⟩
        simp [extendZero_of_mem hxy, extendZero_of_mem hyx, swapLIE]
      · have hxy : (x, y) ∉ (prodOpens X Y : Set _) := fun h => hy h.2
        have hyx : (y, x) ∉ (prodOpens Y X : Set _) := fun h => hy h.1
        simp [extendZero_of_not_mem hxy, extendZero_of_not_mem hyx, swapLIE]
      · have hxy : (x, y) ∉ (prodOpens X Y : Set _) := fun h => hx h.1
        have hyx : (y, x) ∉ (prodOpens Y X : Set _) := fun h => hx h.2
        simp [extendZero_of_not_mem hxy, extendZero_of_not_mem hyx, swapLIE]
      · have hxy : (x, y) ∉ (prodOpens X Y : Set _) := fun h => hx h.1
        have hyx : (y, x) ∉ (prodOpens Y X : Set _) := fun h => hx h.2
        simp [extendZero_of_not_mem hxy, extendZero_of_not_mem hyx, swapLIE]
    rw [hEq]
    exact Complex.conjCLE.contDiff.comp_contDiffOn
      (g.contDiffOn.comp swapLIE.contDiff.contDiffOn (fun p hp => ⟨hp.2, hp.1⟩))

lemma conjSwap_add {n : ℕ} {X Y : TopologicalSpace.Opens (Fin n → ℝ)}
    (g₁ g₂ : SmoothFun (prodOpens Y X) ℂ) :
    conjSwap (g₁ + g₂) = conjSwap g₁ + conjSwap g₂ := by
  apply SmoothFun.ext; intro p; simp [conjSwap]

lemma conjSwap_smul {n : ℕ} {X Y : TopologicalSpace.Opens (Fin n → ℝ)}
    (c : ℂ) (g : SmoothFun (prodOpens Y X) ℂ) :
    conjSwap (c • g) = star c • conjSwap g := by
  apply SmoothFun.ext; intro p; simp [conjSwap]

lemma conjSwap_tensorProd {n : ℕ} {X Y : TopologicalSpace.Opens (Fin n → ℝ)}
    (φ : SmoothFun X ℂ) (ψ : SmoothFun Y ℂ) :
    conjSwap (tensorProd ψ (conjSmooth φ)) = tensorProd φ (conjSmooth ψ) := by
  apply SmoothFun.ext; intro p
  simp [conjSwap, tensorProd, conjSmooth, mul_comm]

lemma continuous_conjSwap {n : ℕ} {X Y : TopologicalSpace.Opens (Fin n → ℝ)} :
    Continuous (conjSwap (X := X) (Y := Y)) := by
  let swapLIE : ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₗᵢ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
    LinearIsometryEquiv.prodComm ℝ (Fin n → ℝ) (Fin n → ℝ)
  let L : SmoothFun (prodOpens Y X) ℂ →+ SmoothFun (prodOpens X Y) ℂ :=
    { toFun := conjSwap
      map_zero' := by apply SmoothFun.ext; intro p; simp [conjSwap]
      map_add' := conjSwap_add }
  refine continuous_of_continuousAt_zero L ?_
  rw [ContinuousAt, map_zero, (withSeminorms_smoothSeminormFamily (prodOpens X Y) ℂ).tendsto_nhds]
  intro ⟨K, k⟩ ε hε
  let K' : CompactIn (prodOpens Y X) :=
    ⟨swapLIE '' K.1, K.2.1.image swapLIE.continuous,
      by rintro _ ⟨p, hp, rfl⟩; exact ⟨(K.2.2 hp).2, (K.2.2 hp).1⟩⟩
  rw [((withSeminorms_smoothSeminormFamily (prodOpens Y X) ℂ).hasBasis_zero_ball).eventually_iff]
  refine ⟨({(K', k)}, ε), hε, fun g hg => ?_⟩
  simp only [Seminorm.mem_ball_zero, Finset.sup_singleton, smoothSeminormFamily] at hg
  change smoothSeminorm (prodOpens X Y) ℂ K k (conjSwap g - 0) < ε
  rw [sub_zero]
  have hle : smoothSeminorm (prodOpens X Y) ℂ K k (conjSwap g) ≤
      smoothSeminorm (prodOpens Y X) ℂ K' k g := by
    refine smoothSeminorm_le_of_forall K k (conjSwap g) (apply_nonneg _ _) fun p hp => ?_
    have hEq : extendZero (prodOpens X Y : Set _) (conjSwap g).toFun =
        Complex.conjCLE.toContinuousLinearMap ∘
          (extendZero (prodOpens Y X : Set _) g.toFun ∘ swapLIE) := by
      ext ⟨x, y⟩
      by_cases hx : x ∈ (X : Set _) <;> by_cases hy : y ∈ (Y : Set _)
      · have hxy : (x, y) ∈ (prodOpens X Y : Set _) := ⟨hx, hy⟩
        have hyx : (y, x) ∈ (prodOpens Y X : Set _) := ⟨hy, hx⟩
        simp [extendZero_of_mem hxy, extendZero_of_mem hyx, conjSwap, swapLIE]
      · have hxy : (x, y) ∉ (prodOpens X Y : Set _) := fun h => hy h.2
        have hyx : (y, x) ∉ (prodOpens Y X : Set _) := fun h => hy h.1
        simp [extendZero_of_not_mem hxy, extendZero_of_not_mem hyx, conjSwap, swapLIE]
      · have hxy : (x, y) ∉ (prodOpens X Y : Set _) := fun h => hx h.1
        have hyx : (y, x) ∉ (prodOpens Y X : Set _) := fun h => hx h.2
        simp [extendZero_of_not_mem hxy, extendZero_of_not_mem hyx, conjSwap, swapLIE]
      · have hxy : (x, y) ∉ (prodOpens X Y : Set _) := fun h => hx h.1
        have hyx : (y, x) ∉ (prodOpens Y X : Set _) := fun h => hx h.2
        simp [extendZero_of_not_mem hxy, extendZero_of_not_mem hyx, conjSwap, swapLIE]
    rw [hEq]
    have hcd : ContDiffAt ℝ (k : WithTop ℕ∞) (extendZero (prodOpens Y X : Set _) g.toFun ∘ swapLIE) p :=
      ((g.contDiffOn.contDiffAt ((prodOpens Y X).isOpen.mem_nhds ⟨(K.2.2 hp).2, (K.2.2 hp).1⟩)).comp p
        swapLIE.contDiff.contDiffAt).of_le (by exact_mod_cast le_top)
    rw [Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left hcd le_rfl]
    have hnorm : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
    calc ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap _‖
        ≤ ‖Complex.conjCLE.toContinuousLinearMap‖ *
            ‖iteratedFDeriv ℝ k (extendZero (prodOpens Y X : Set _) g.toFun ∘ swapLIE) p‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ k (extendZero (prodOpens Y X : Set _) g.toFun) (swapLIE p)‖ := by
          rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
          exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ k (extendZero (prodOpens Y X : Set _) g.toFun) (swapLIE p)‖ := one_mul _
      _ ≤ smoothSeminorm (prodOpens Y X) ℂ K' k g :=
          norm_iteratedFDeriv_le_smoothSeminorm K' k g ⟨p, hp, rfl⟩
  exact hle.trans_lt hg

end KernelHelpers

section KernelEquivSection

variable {n : ℕ} {X Y : TopologicalSpace.Opens (Fin n → ℝ)}
variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [SMul A E] [CStarModule A E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [SMul A F] [CStarModule A F]

omit [StarOrderedRing A] [CompleteSpace F] in
/-- Support and decay bound for a kernel `K : CompactDist (prodOpens X Y) (adjointableHom A E F)`. -/
lemma kernel_support_and_bound (K : CompactDist (prodOpens X Y) (adjointableHom A E F)) :
    let PX := makeCubePOU X
    ∃ (FX : Finset PX.ι) (KY : CompactIn Y) (m : ℕ) (D : PX.ι → ℝ),
      (∀ i, 0 ≤ D i) ∧
      (∀ i ∉ FX, ∀ (p : Fin n → ℤ) (ψ : SmoothFun Y ℂ), K (tensorProd (PX.basis i p) ψ) = 0) ∧
      (∀ (i : PX.ι) (u : SmoothFun X E) (p : Fin n → ℤ) (ψ : SmoothFun Y ℂ),
        ‖(K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)‖ ≤
          D i * ((Finset.range (n * (m + 2) + 1)).sup
              (fun j => smoothSeminorm X E (PX.boxCompact i) j) u) *
            ((Finset.range (m + 1)).sup (fun j => smoothSeminorm Y ℂ KY j) ψ) *
            (freqWeight p)⁻¹ ^ 2) := by
  let PX := makeCubePOU X
  obtain ⟨KXY, m, C, hC0, hK⟩ := compactDist_bound K
  let KX := compactFst KXY
  let KY := compactSnd KXY
  let FX : Finset PX.ι := (PX.locally_finite KX).toFinset
  have hbasis_bound : ∀ (i : PX.ι) (j : ℕ), ∃ Cb ≥ 0, ∀ p : Fin n → ℤ,
      smoothSeminorm X ℂ KX j (PX.basis i p) ≤ Cb * (freqWeight p) ^ j := by
    intro i j
    obtain ⟨Cb, hCb0, hCb⟩ := PX.basis_seminorm_le i j
    exact ⟨Cb, hCb0, fun p => (hCb KX p).1⟩
  choose Cb hCb0 hCb using hbasis_bound
  have hcoeff_bound : ∀ i : PX.ι, ∃ Cc ≥ 0, ∀ (u : SmoothFun X E) (p : Fin n → ℤ),
      ‖PX.coeff i p u‖ * (freqWeight p) ^ (m + 2) ≤
        Cc * (Finset.range (n * (m + 2) + 1)).sup (fun j => smoothSeminorm X E (PX.boxCompact i) j) u :=
    fun i => PX.coeff_decay (E := E) i (m + 2)
  choose Cc hCc0 hCc using hcoeff_bound
  let Cmax : PX.ι → ℝ := fun i => (Finset.range (m + 1)).sup' ⟨0, by simp⟩ (fun j => Cb i j)
  have hCmax0 : ∀ i, 0 ≤ Cmax i := fun i => (hCb0 i 0).trans (Finset.le_sup' (fun j => Cb i j) (by simp))
  let D : PX.ι → ℝ := fun i => C * (2 : ℝ) ^ m * Cmax i * Cc i
  refine ⟨FX, KY, m, D, fun i => mul_nonneg (mul_nonneg (mul_nonneg hC0 (by positivity)) (hCmax0 i)) (hCc0 i),
    fun i hi p ψ => ?_, fun i u p ψ => ?_⟩
  · have hdisj : ¬ (KX.1 ∩ boxSet (PX.c i) (fun _ => PX.r i)).Nonempty := fun hne =>
      hi ((Set.Finite.mem_toFinset _).mpr hne)
    have hsup0 : (Finset.range (m + 1)).sup (fun j => smoothSeminorm (prodOpens X Y) ℂ KXY j)
        (tensorProd (PX.basis i p) ψ) ≤ 0 := by
      refine finset_sup_seminorm_apply_le _ _ _ 0 le_rfl fun j _ => ?_
      have hqX0 : (Finset.range (j + 1)).sup (fun l => smoothSeminorm X ℂ KX l) (PX.basis i p) ≤ 0 :=
        finset_sup_seminorm_apply_le _ _ _ 0 le_rfl fun l _ =>
          le_of_eq (PX.basis_seminorm_zero_of_disjoint KX i hdisj l p)
      have hqX_eq : (Finset.range (j + 1)).sup (fun l => smoothSeminorm X ℂ KX l) (PX.basis i p) = 0 :=
        le_antisymm hqX0 (apply_nonneg _ _)
      have hle := smoothSeminorm_tensorProd_le KXY j (PX.basis i p) ψ
      simp only [KX, hqX_eq, mul_zero, zero_mul] at hle
      exact hle
    have hnorm0 : ‖K (tensorProd (PX.basis i p) ψ)‖ ≤ 0 :=
      (hK _).trans (mul_nonpos_of_nonneg_of_nonpos hC0 hsup0)
    exact norm_le_zero_iff.mp hnorm0
  · let qY := (Finset.range (m + 1)).sup (fun j => smoothSeminorm Y ℂ KY j)
    let qX := (Finset.range (n * (m + 2) + 1)).sup (fun j => smoothSeminorm X E (PX.boxCompact i) j)
    have hK_le : ‖K (tensorProd (PX.basis i p) ψ)‖ ≤ C * (2 : ℝ) ^ m * Cmax i * (freqWeight p) ^ m * qY ψ := by
      have hsup : (Finset.range (m + 1)).sup (fun j => smoothSeminorm (prodOpens X Y) ℂ KXY j)
          (tensorProd (PX.basis i p) ψ) ≤ (2 : ℝ) ^ m * Cmax i * (freqWeight p) ^ m * qY ψ := by
        refine finset_sup_seminorm_apply_le _ _ _ _
          (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hCmax0 i))
            (pow_nonneg (freqWeight_pos p).le m)) (apply_nonneg qY ψ)) fun j hj => ?_
        have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hqX_le : (Finset.range (j + 1)).sup (fun l => smoothSeminorm X ℂ KX l) (PX.basis i p) ≤
            Cmax i * (freqWeight p) ^ m := by
          refine finset_sup_seminorm_apply_le _ _ _ _
            (mul_nonneg (hCmax0 i) (pow_nonneg (freqWeight_pos p).le m)) fun l hl => ?_
          have hlm : l ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hjm
          have hl_mem : l ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hlm)
          exact (hCb i l p).trans (mul_le_mul (Finset.le_sup' (fun r => Cb i r) hl_mem)
            (pow_le_pow_right₀ (one_le_freqWeight p) hlm)
            (pow_nonneg (freqWeight_pos p).le l) (hCmax0 i))
        have hqY_le : (Finset.range (j + 1)).sup (fun l => smoothSeminorm Y ℂ KY l) ψ ≤ qY ψ :=
          Seminorm.le_def.mp (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hjm))) ψ
        have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hjm
        calc smoothSeminorm (prodOpens X Y) ℂ KXY j (tensorProd (PX.basis i p) ψ)
            ≤ (2 : ℝ) ^ j * ((Finset.range (j + 1)).sup (fun l => smoothSeminorm X ℂ KX l) (PX.basis i p)) *
                ((Finset.range (j + 1)).sup (fun l => smoothSeminorm Y ℂ KY l) ψ) :=
              smoothSeminorm_tensorProd_le KXY j (PX.basis i p) ψ
          _ ≤ (2 : ℝ) ^ m * (Cmax i * (freqWeight p) ^ m) * qY ψ :=
              mul_le_mul (mul_le_mul h2le hqX_le (apply_nonneg _ _) (by positivity))
                hqY_le (apply_nonneg _ _)
                (mul_nonneg (by positivity) (mul_nonneg (hCmax0 i) (pow_nonneg (freqWeight_pos p).le m)))
          _ = (2 : ℝ) ^ m * Cmax i * (freqWeight p) ^ m * qY ψ := by ring
      calc ‖K (tensorProd (PX.basis i p) ψ)‖
          ≤ C * (Finset.range (m + 1)).sup (fun j => smoothSeminorm (prodOpens X Y) ℂ KXY j)
              (tensorProd (PX.basis i p) ψ) := hK _
        _ ≤ C * ((2 : ℝ) ^ m * Cmax i * (freqWeight p) ^ m * qY ψ) := mul_le_mul_of_nonneg_left hsup hC0
        _ = C * (2 : ℝ) ^ m * Cmax i * (freqWeight p) ^ m * qY ψ := by ring
    have hdec : ‖PX.coeff i p u‖ * (freqWeight p) ^ m ≤ Cc i * qX u * (freqWeight p)⁻¹ ^ 2 := by
      rw [inv_pow, le_mul_inv_iff₀ (pow_pos (freqWeight_pos p) 2)]
      calc ‖PX.coeff i p u‖ * (freqWeight p) ^ m * (freqWeight p) ^ 2
          = ‖PX.coeff i p u‖ * (freqWeight p) ^ (m + 2) := by ring
        _ ≤ Cc i * qX u := hCc i u p
    calc ‖(K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)‖
        ≤ ‖K (tensorProd (PX.basis i p) ψ)‖ * ‖PX.coeff i p u‖ :=
          (K (tensorProd (PX.basis i p) ψ)).1.le_opNorm _
      _ ≤ (C * (2 : ℝ) ^ m * Cmax i * (freqWeight p) ^ m * qY ψ) * ‖PX.coeff i p u‖ :=
          mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)
      _ = (C * (2 : ℝ) ^ m * Cmax i * qY ψ) * (‖PX.coeff i p u‖ * (freqWeight p) ^ m) := by ring
      _ ≤ (C * (2 : ℝ) ^ m * Cmax i * qY ψ) * (Cc i * qX u * (freqWeight p)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left hdec
            (mul_nonneg (mul_nonneg (mul_nonneg hC0 (by positivity)) (hCmax0 i)) (apply_nonneg qY ψ))
      _ = D i * qX u * qY ψ * (freqWeight p)⁻¹ ^ 2 := by ring

/-- Pointwise evaluation of the operator `T_K` associated with a kernel `K`. -/
noncomputable def kernelToOpFun (K : CompactDist (prodOpens X Y) (adjointableHom A E F))
    (u : SmoothFun X E) (ψ : SmoothFun Y ℂ) : F :=
  let PX := makeCubePOU X
  ∑' i : PX.ι, ∑' p : Fin n → ℤ, (K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)

omit [StarOrderedRing A] in
lemma kernelToOpFun_summable_inner (K : CompactDist (prodOpens X Y) (adjointableHom A E F))
    (u : SmoothFun X E) (ψ : SmoothFun Y ℂ) (i : (makeCubePOU X).ι) :
    Summable (fun p : Fin n → ℤ =>
      (K (tensorProd ((makeCubePOU X).basis i p) ψ)).1 ((makeCubePOU X).coeff i p u)) := by
  obtain ⟨_, _, _, _, _, _, hbound⟩ := kernel_support_and_bound A K
  exact Summable.of_norm_bounded ((summable_inv_freqWeight_sq n).mul_left _) (fun p => hbound i u p ψ)

omit [StarOrderedRing A] [CompleteSpace E] [CompleteSpace F] in
lemma kernelToOpFun_eq_finset_sum (K : CompactDist (prodOpens X Y) (adjointableHom A E F))
    (u : SmoothFun X E) (ψ : SmoothFun Y ℂ) (FX : Finset (makeCubePOU X).ι)
    (hFX : ∀ i ∉ FX, ∀ (p : Fin n → ℤ) (ψ' : SmoothFun Y ℂ),
      K (tensorProd ((makeCubePOU X).basis i p) ψ') = 0) :
    kernelToOpFun A K u ψ =
      ∑ i ∈ FX, ∑' p : Fin n → ℤ,
        (K (tensorProd ((makeCubePOU X).basis i p) ψ)).1 ((makeCubePOU X).coeff i p u) := by
  unfold kernelToOpFun
  refine tsum_eq_sum fun i hi => ?_
  simp_rw [hFX i hi]
  simp

omit [StarOrderedRing A] [CompleteSpace F] in
lemma kernelToOpFun_joint_bound (K : CompactDist (prodOpens X Y) (adjointableHom A E F)) :
    ∃ (sX : Finset (CompactIn X × ℕ)) (sY : Finset (CompactIn Y × ℕ)) (C : ℝ),
      0 ≤ C ∧ ∀ (u : SmoothFun X E) (ψ : SmoothFun Y ℂ),
        ‖kernelToOpFun A K u ψ‖ ≤
          C * ((sX.sup (smoothSeminormFamily X E) : Seminorm ℂ (SmoothFun X E)) u) *
            ((sY.sup (smoothSeminormFamily Y ℂ) : Seminorm ℂ (SmoothFun Y ℂ)) ψ) := by
  let PX := makeCubePOU X
  obtain ⟨FX, KY, m, D, hD0, hFX, hbound⟩ := kernel_support_and_bound A K
  let sX : Finset (CompactIn X × ℕ) :=
    FX.biUnion fun i => (Finset.range (n * (m + 2) + 1)).image fun j => (PX.boxCompact i, j)
  let sY : Finset (CompactIn Y × ℕ) := (Finset.range (m + 1)).image fun j => (KY, j)
  let qXtot : Seminorm ℂ (SmoothFun X E) := sX.sup (smoothSeminormFamily X E)
  let qYtot : Seminorm ℂ (SmoothFun Y ℂ) := sY.sup (smoothSeminormFamily Y ℂ)
  let S : ℝ := ∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2
  have hS0 : 0 ≤ S := tsum_nonneg fun p => by positivity
  let C : ℝ := (∑ i ∈ FX, D i) * S
  refine ⟨sX, sY, C, mul_nonneg (Finset.sum_nonneg fun i _ => hD0 i) hS0, fun u ψ => ?_⟩
  rw [kernelToOpFun_eq_finset_sum A K u ψ FX hFX]
  have hqY : (Finset.range (m + 1)).sup (fun j => smoothSeminorm Y ℂ KY j) ψ ≤ qYtot ψ := by
    refine finset_sup_seminorm_apply_le _ _ ψ (qYtot ψ) (apply_nonneg _ _) fun j hj => ?_
    have hmem : (KY, j) ∈ sY := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    exact Seminorm.le_def.mp (Finset.le_sup (f := smoothSeminormFamily Y ℂ) hmem) ψ
  calc ‖∑ i ∈ FX, ∑' p : Fin n → ℤ, (K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)‖
      ≤ ∑ i ∈ FX, ‖∑' p : Fin n → ℤ, (K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ FX, ∑' p : Fin n → ℤ, ‖(K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun p => hbound i u p ψ) ((summable_inv_freqWeight_sq n).mul_left _))
    _ ≤ ∑ i ∈ FX, (D i * qXtot u * qYtot ψ) * S := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hqX : (Finset.range (n * (m + 2) + 1)).sup (fun j => smoothSeminorm X E (PX.boxCompact i) j) u ≤
            qXtot u := by
          refine finset_sup_seminorm_apply_le _ _ u (qXtot u) (apply_nonneg _ _) fun j hj => ?_
          have hmem : (PX.boxCompact i, j) ∈ sX :=
            Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
          exact Seminorm.le_def.mp (Finset.le_sup (f := smoothSeminormFamily X E) hmem) u
        have hterm : ∀ p : Fin n → ℤ,
            ‖(K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)‖ ≤
              (D i * qXtot u * qYtot ψ) * (freqWeight p)⁻¹ ^ 2 := fun p =>
          (hbound i u p ψ).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hqX (hD0 i)) hqY (apply_nonneg _ _)
              (mul_nonneg (hD0 i) (apply_nonneg _ _))) (by positivity))
        have hle := Summable.tsum_le_tsum hterm
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hbound i u p ψ)
            ((summable_inv_freqWeight_sq n).mul_left _))
          ((summable_inv_freqWeight_sq n).mul_left _)
        simpa only [tsum_mul_left, S] using hle
    _ = C * qXtot u * qYtot ψ := by
        have h1 : (∑ i ∈ FX, D i * qXtot u * qYtot ψ * S) =
            (∑ i ∈ FX, D i) * S * qXtot u * qYtot ψ := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        simpa [C] using h1

/-- The distribution `kernelToOpDist K u : CompactDist Y F`. -/
noncomputable def kernelToOpDist (K : CompactDist (prodOpens X Y) (adjointableHom A E F))
    (u : SmoothFun X E) : CompactDist Y F :=
  let PX := makeCubePOU X
  let lin : SmoothFun Y ℂ →ₗ[ℂ] F :=
    { toFun := fun ψ => kernelToOpFun A K u ψ
      map_add' := fun ψ₁ ψ₂ => by
        obtain ⟨FX, _, _, _, _, hFX, _⟩ := kernel_support_and_bound A K
        rw [kernelToOpFun_eq_finset_sum A K u (ψ₁ + ψ₂) FX hFX,
          kernelToOpFun_eq_finset_sum A K u ψ₁ FX hFX,
          kernelToOpFun_eq_finset_sum A K u ψ₂ FX hFX, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← (kernelToOpFun_summable_inner A K u ψ₁ i).tsum_add
          (kernelToOpFun_summable_inner A K u ψ₂ i)]
        refine tsum_congr fun p => ?_
        have htp : tensorProd (PX.basis i p) (ψ₁ + ψ₂) =
            tensorProd (PX.basis i p) ψ₁ + tensorProd (PX.basis i p) ψ₂ := by
          apply SmoothFun.ext; intro q; simp [tensorProd, mul_add]
        rw [htp, map_add]
        rfl
      map_smul' := fun c ψ => by
        obtain ⟨FX, _, _, _, _, hFX, _⟩ := kernel_support_and_bound A K
        simp only [RingHom.id_apply]
        rw [kernelToOpFun_eq_finset_sum A K u (c • ψ) FX hFX,
          kernelToOpFun_eq_finset_sum A K u ψ FX hFX, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ((kernelToOpFun_summable_inner A K u ψ i).hasSum.const_smul c).tsum_eq]
        refine tsum_congr fun p => ?_
        have htp : tensorProd (PX.basis i p) (c • ψ) = c • tensorProd (PX.basis i p) ψ := by
          apply SmoothFun.ext; intro q; simp [tensorProd]; ring
        rw [htp, map_smul]
        rfl }
  { toLinearMap := lin
    cont := by
      refine continuous_of_continuousAt_zero lin.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨sX, sY, C, hC0, hbound⟩ := kernelToOpFun_joint_bound A K
      let M : ℝ := C * (sX.sup (smoothSeminormFamily X E) u) + 1
      have hMpos : 0 < M := by
        have : 0 ≤ C * (sX.sup (smoothSeminormFamily X E) u) := mul_nonneg hC0 (apply_nonneg _ _)
        linarith
      rw [((withSeminorms_smoothSeminormFamily Y ℂ).hasBasis_zero_ball).eventually_iff]
      refine ⟨(sY, ε / M), div_pos hε hMpos, fun ψ hψ => ?_⟩
      simp only [Seminorm.mem_ball_zero] at hψ
      rw [dist_zero_right]
      calc ‖kernelToOpFun A K u ψ‖
          ≤ (C * (sX.sup (smoothSeminormFamily X E) u)) * (sY.sup (smoothSeminormFamily Y ℂ) ψ) := by
            simpa [mul_assoc] using hbound u ψ
        _ ≤ M * (sY.sup (smoothSeminormFamily Y ℂ) ψ) :=
            mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hψ hMpos
        _ = ε := mul_div_cancel₀ ε hMpos.ne' }

/-- The continuous linear map `kernelToOpCLM K : SmoothFun X E →L[ℂ] CompactDist Y F`. -/
noncomputable def kernelToOpCLM (K : CompactDist (prodOpens X Y) (adjointableHom A E F)) :
    SmoothFun X E →L[ℂ] CompactDist Y F :=
  let PX := makeCubePOU X
  let lin : SmoothFun X E →ₗ[ℂ] CompactDist Y F :=
    { toFun := kernelToOpDist A K
      map_add' := fun u₁ u₂ => by
        ext ψ
        obtain ⟨FX, _, _, _, _, hFX, _⟩ := kernel_support_and_bound A K
        change kernelToOpFun A K (u₁ + u₂) ψ = kernelToOpFun A K u₁ ψ + kernelToOpFun A K u₂ ψ
        rw [kernelToOpFun_eq_finset_sum A K (u₁ + u₂) ψ FX hFX,
          kernelToOpFun_eq_finset_sum A K u₁ ψ FX hFX,
          kernelToOpFun_eq_finset_sum A K u₂ ψ FX hFX, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← (kernelToOpFun_summable_inner A K u₁ ψ i).tsum_add
          (kernelToOpFun_summable_inner A K u₂ ψ i)]
        refine tsum_congr fun p => ?_
        rw [PX.coeff_add i p u₁ u₂, map_add]
      map_smul' := fun c u => by
        ext ψ
        obtain ⟨FX, _, _, _, _, hFX, _⟩ := kernel_support_and_bound A K
        simp only [RingHom.id_apply]
        change kernelToOpFun A K (c • u) ψ = c • kernelToOpFun A K u ψ
        rw [kernelToOpFun_eq_finset_sum A K (c • u) ψ FX hFX,
          kernelToOpFun_eq_finset_sum A K u ψ FX hFX, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ((kernelToOpFun_summable_inner A K u ψ i).hasSum.const_smul c).tsum_eq]
        refine tsum_congr fun p => ?_
        rw [PX.coeff_smul i p c u, map_smul] }
  { toLinearMap := lin
    cont := by
      refine continuous_of_continuousAt_zero lin.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero]
      have hbasis := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := SmoothFun Y ℂ) (F := F)
        (σ := RingHom.id ℂ) (Metric.nhds_basis_ball (x := (0 : F)))
      rw [hbasis.tendsto_right_iff]
      rintro ⟨B, ε⟩ ⟨hB, hε⟩
      obtain ⟨sX, sY, C, hC0, hbound⟩ := kernelToOpFun_joint_bound A K
      let qYtot : Seminorm ℂ (SmoothFun Y ℂ) := sY.sup (smoothSeminormFamily Y ℂ)
      have hB_sY : BddAbove (qYtot '' B) := by
        have hbdd := ((withSeminorms_smoothSeminormFamily Y ℂ).isVonNBounded_iff_seminorm_bddAbove).mp hB
        choose M hM using hbdd
        refine ⟨∑ p ∈ sY, max (M p) 0, ?_⟩
        rintro _ ⟨ψ, hψ, rfl⟩
        refine finset_sup_seminorm_apply_le sY (smoothSeminormFamily Y ℂ) ψ _
          (Finset.sum_nonneg fun p _ => le_max_right _ _) fun p hp => ?_
        exact ((hM p ⟨ψ, hψ, rfl⟩).trans (le_max_left _ _)).trans
          (Finset.single_le_sum (fun q _ => le_max_right _ _) hp)
      obtain ⟨MY, hMY⟩ := hB_sY
      let MY' := max MY 0
      let M : ℝ := C * MY' + 1
      have hMpos : 0 < M := by have : 0 ≤ C * MY' := mul_nonneg hC0 (le_max_right _ _); linarith
      rw [((withSeminorms_smoothSeminormFamily X E).hasBasis_zero_ball).eventually_iff]
      refine ⟨(sX, ε / M), div_pos hε hMpos, fun u hu ψ hψ => ?_⟩
      simp only [Seminorm.mem_ball_zero] at hu
      rw [Metric.mem_ball, dist_zero_right]
      change ‖kernelToOpFun A K u ψ‖ < ε
      have hψ_le : sY.sup (smoothSeminormFamily Y ℂ) ψ ≤ MY' :=
        (hMY ⟨ψ, hψ, rfl⟩).trans (le_max_left _ _)
      calc ‖kernelToOpFun A K u ψ‖
          ≤ C * (sX.sup (smoothSeminormFamily X E) u) * (sY.sup (smoothSeminormFamily Y ℂ) ψ) := hbound u ψ
        _ ≤ C * (sX.sup (smoothSeminormFamily X E) u) * MY' :=
            mul_le_mul_of_nonneg_left hψ_le (mul_nonneg hC0 (apply_nonneg _ _))
        _ = (C * MY') * (sX.sup (smoothSeminormFamily X E) u) := by ring
        _ ≤ M * (sX.sup (smoothSeminormFamily X E) u) :=
            mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hu hMpos
        _ = ε := mul_div_cancel₀ ε hMpos.ne' }

omit [StarOrderedRing A] in
lemma kernelToOpCLM_pureTensor (K : CompactDist (prodOpens X Y) (adjointableHom A E F))
    (φ : SmoothFun X ℂ) (ψ : SmoothFun Y ℂ) (e : E) :
    (kernelToOpCLM A K (pureTensor X φ e)) ψ = (K (tensorProd φ ψ)).1 e := by
  let PX := makeCubePOU X
  let L : SmoothFun X ℂ →+ F :=
    { toFun := fun φ' => (K (tensorProd φ' ψ)).1 e
      map_zero' := by
        have hz : tensorProd (0 : SmoothFun X ℂ) ψ = 0 := by apply SmoothFun.ext; intro p; simp [tensorProd]
        simp [hz]
      map_add' := fun φ₁ φ₂ => by
        have ha : tensorProd (φ₁ + φ₂) ψ = tensorProd φ₁ ψ + tensorProd φ₂ ψ := by
          apply SmoothFun.ext; intro p; simp [tensorProd, add_mul]
        simp [ha, map_add] }
  have hL_cont : Continuous L := by
    have h1 : Continuous (fun φ' : SmoothFun X ℂ => K (tensorProd φ' ψ)) :=
      K.continuous.comp (continuous_tensorProd_left ψ)
    have h2 : Continuous (fun S : adjointableHom A E F => S.1 e) :=
      (ContinuousLinearMap.apply ℂ F e).continuous.comp continuous_subtype_val
    exact h2.comp h1
  have hpiece : ∀ i : PX.ι,
      (∑' p : Fin n → ℤ, (K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p (pureTensor X φ e))) =
        L (PX.pieceSmooth i φ) := by
    intro i
    have hs := (PX.hasSum_piece i φ).map L hL_cont
    change HasSum (fun p : Fin n → ℤ => L (pureTensor X (PX.basis i p) (PX.coeff i p φ)))
      (L (PX.pieceSmooth i φ)) at hs
    have hterm : (fun p : Fin n → ℤ => L (pureTensor X (PX.basis i p) (PX.coeff i p φ))) =
        fun p : Fin n → ℤ => (K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p (pureTensor X φ e)) := by
      ext p
      have hpt : pureTensor X (PX.basis i p) (PX.coeff i p φ) = PX.coeff i p φ • PX.basis i p := by
        apply SmoothFun.ext; intro x; simp [pureTensor, mul_comm]
      have htp : tensorProd (PX.coeff i p φ • PX.basis i p) ψ =
          PX.coeff i p φ • tensorProd (PX.basis i p) ψ := by
        apply SmoothFun.ext; intro q; simp [tensorProd]; ring
      rw [hpt]
      simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, htp, map_smul, PX.coeff_pureTensor]
      rfl
    rw [hterm] at hs
    exact hs.tsum_eq
  have htot := (PX.hasSum_pieces φ).map L hL_cont
  change HasSum (fun i : PX.ι => L (PX.pieceSmooth i φ)) (L φ) at htot
  change ∑' i : PX.ι, ∑' p : Fin n → ℤ,
      (K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p (pureTensor X φ e)) = L φ
  rw [← htot.tsum_eq]
  exact tsum_congr hpiece

omit [StarOrderedRing A] in
lemma kernelToOpCLM_smulSmooth (K : CompactDist (prodOpens X Y) (adjointableHom A E F))
    (a : A) (u : SmoothFun X E) :
    kernelToOpCLM A K (smulSmooth A a u) = smulDist A a (kernelToOpCLM A K u) := by
  let PX := makeCubePOU X
  ext ψ
  obtain ⟨FX, _, _, _, _, hFX, _⟩ := kernel_support_and_bound A K
  change kernelToOpFun A K (smulSmooth A a u) ψ = actCLM A F a (kernelToOpFun A K u ψ)
  rw [kernelToOpFun_eq_finset_sum A K (smulSmooth A a u) ψ FX hFX,
    kernelToOpFun_eq_finset_sum A K u ψ FX hFX, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := (kernelToOpFun_summable_inner A K u ψ i).hasSum.map (actCLM A F a).toAddMonoidHom
    (actCLM A F a).continuous
  change HasSum (fun p : Fin n → ℤ => actCLM A F a ((K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)))
    (actCLM A F a (∑' p : Fin n → ℤ, (K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u))) at hs
  rw [← hs.tsum_eq]
  refine tsum_congr fun p => ?_
  rw [PX.coeff_smulSmooth A i p a u, (K (tensorProd (PX.basis i p) ψ)).2.1 a (PX.coeff i p u)]
  rfl

/-- The adjoint kernel `K^*(g) = (K (conjSwap g))^*` in `CompactDist (prodOpens Y X) (adjointableHom A F E)`. -/
noncomputable def adjointKernel (K : CompactDist (prodOpens X Y) (adjointableHom A E F)) :
    CompactDist (prodOpens Y X) (adjointableHom A F E) where
  toFun g := adjointOpHom (K (conjSwap g))
  map_add' g₁ g₂ := by rw [conjSwap_add, map_add, adjointOpHom_add]
  map_smul' c g := by
    simp only [RingHom.id_apply]
    rw [conjSwap_smul, map_smul, adjointOpHom_smul, star_star]
  cont := continuous_adjointOpHom.comp (K.continuous.comp continuous_conjSwap)

/-- `kernelToOp K` lies in `adjointableOpSubmodule`. -/
noncomputable def kernelToOp (K : CompactDist (prodOpens X Y) (adjointableHom A E F)) :
    ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A)) :=
  ⟨kernelToOpCLM A K, kernelToOpCLM_smulSmooth A K, kernelToOpCLM A (adjointKernel A K), by
    let P_X := canonicalPairing A X E
    let P_Y := canonicalPairing A Y F
    let hPX := isCanonicalPairing_canonicalPairing A (U := X) (E := E)
    let hPY := isCanonicalPairing_canonicalPairing A (U := Y) (E := F)
    let T := kernelToOpCLM A K
    let Tstar := kernelToOpCLM A (adjointKernel A K)
    -- Step 1: check on pure tensors
    have hpure : ∀ (φ : SmoothFun X ℂ) (e : E) (ψ : SmoothFun Y ℂ) (f : F),
        P_Y (pureTensor Y ψ f) (T (pureTensor X φ e)) =
          star (P_X (pureTensor X φ e) (Tstar (pureTensor Y ψ f))) := by
      intro φ e ψ f
      dsimp only [P_X, P_Y, T, Tstar]
      rw [hPY.on_pureTensor, hPX.on_pureTensor, kernelToOpCLM_pureTensor, kernelToOpCLM_pureTensor]
      simp only [adjointKernel, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        conjSwap_tensorProd]
      rw [inner_adjointOpHom, CStarModule.star_inner]
    -- Step 2: extend in `v` for fixed `u = pureTensor X φ e`
    have hfixed_u : ∀ (φ : SmoothFun X ℂ) (e : E) (v : SmoothFun Y F),
        P_Y v (T (pureTensor X φ e)) = star (P_X (pureTensor X φ e) (Tstar v)) := by
      intro φ e
      let L₁ : SmoothFun Y F →+ A :=
        { toFun := fun v => P_Y v (T (pureTensor X φ e))
          map_zero' := by have := hPY.smul_left 0 0 (T (pureTensor X φ e)); simpa using this
          map_add' := fun v₁ v₂ => hPY.add_left v₁ v₂ _ }
      let L₂ : SmoothFun Y F →+ A :=
        { toFun := fun v => star (P_X (pureTensor X φ e) (Tstar v))
          map_zero' := by
            have := hPX.smul_right 0 (pureTensor X φ e) 0
            simp only [map_zero]
            rw [show P_X (pureTensor X φ e) 0 = 0 by simpa using this, star_zero]
          map_add' := fun v₁ v₂ => by
            dsimp only [P_X]
            rw [map_add, hPX.add_right, star_add] }
      have hL₁ : Continuous L₁ := hPY.continuous_left _
      have hL₂ : Continuous L₂ :=
        continuous_star.comp ((hPX.continuous_right _).comp Tstar.continuous)
      have heq := eq_of_eq_on_pureTensor L₁ L₂ hL₁ hL₂ (fun ψ f => hpure φ e ψ f)
      intro v
      exact DFunLike.congr_fun heq v
    -- Step 3: extend in `u` for fixed `v`
    intro u v
    let M₁ : SmoothFun X E →+ A :=
      { toFun := fun u' => P_Y v (T u')
        map_zero' := by
          have := hPY.smul_right 0 v 0
          simp only [map_zero]
          simpa using this
        map_add' := fun u₁ u₂ => by
          dsimp only [P_Y]
          rw [map_add, hPY.add_right] }
    let M₂ : SmoothFun X E →+ A :=
      { toFun := fun u' => star (P_X u' (Tstar v))
        map_zero' := by
          have := hPX.smul_left 0 0 (Tstar v)
          rw [show P_X 0 (Tstar v) = 0 by simpa using this, star_zero]
        map_add' := fun u₁ u₂ => by
          dsimp only [P_X]
          rw [hPX.add_left, star_add] }
    have hM₁ : Continuous M₁ := (hPY.continuous_right v).comp T.continuous
    have hM₂ : Continuous M₂ := continuous_star.comp (hPX.continuous_left (Tstar v))
    have heq := eq_of_eq_on_pureTensor M₁ M₂ hM₁ hM₂ (fun φ e => hfixed_u φ e v)
    exact DFunLike.congr_fun heq u⟩

/-- The slice operator `e ↦ (T (pureTensor X φ e)) ψ` in `adjointableHom A E F`. -/
noncomputable def opSlice
    (T : ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A)))
    (φ : SmoothFun X ℂ) (ψ : SmoothFun Y ℂ) : adjointableHom A E F :=
  let hPX := isCanonicalPairing_canonicalPairing A (U := X) (E := E)
  let hPY := isCanonicalPairing_canonicalPairing A (U := Y) (E := F)
  let S : E →L[ℂ] F :=
    { toFun := fun e => (T.1 (pureTensor X φ e)) ψ
      map_add' := fun e₁ e₂ => by
        have hpt : pureTensor X φ (e₁ + e₂) = pureTensor X φ e₁ + pureTensor X φ e₂ := by
          apply SmoothFun.ext; intro x; simp [pureTensor, smul_add]
        rw [hpt, map_add]; rfl
      map_smul' := fun c e => by
        have hpt : pureTensor X φ (c • e) = c • pureTensor X φ e := by
          apply SmoothFun.ext; intro x; simp only [pureTensor, SmoothFun.smul_toFun]; rw [smul_comm]
        rw [hpt, map_smul]; rfl
      cont := ((continuous_eval_const ψ).comp T.1.continuous).comp
        (continuous_pureTensor_right φ) }
  let Tstar := Classical.choose T.2.2
  let hTstar := Classical.choose_spec T.2.2
  let R : F →L[ℂ] E :=
    { toFun := fun f => (Tstar (pureTensor Y (conjSmooth ψ) f)) (conjSmooth φ)
      map_add' := fun f₁ f₂ => by
        have hpt : pureTensor Y (conjSmooth ψ) (f₁ + f₂) =
            pureTensor Y (conjSmooth ψ) f₁ + pureTensor Y (conjSmooth ψ) f₂ := by
          apply SmoothFun.ext; intro y; simp [pureTensor, smul_add]
        rw [hpt, map_add]; rfl
      map_smul' := fun c f => by
        have hpt : pureTensor Y (conjSmooth ψ) (c • f) = c • pureTensor Y (conjSmooth ψ) f := by
          apply SmoothFun.ext; intro y; simp only [pureTensor, SmoothFun.smul_toFun]; rw [smul_comm]
        rw [hpt, map_smul]; rfl
      cont := ((continuous_eval_const (conjSmooth φ)).comp Tstar.continuous).comp
        (continuous_pureTensor_right (conjSmooth ψ)) }
  ⟨S, fun a e => by
    have hpt : pureTensor X φ (a • e) = smulSmooth A a (pureTensor X φ e) := by
      apply SmoothFun.ext; intro x
      simp only [pureTensor, smulSmooth]
      exact (map_smul (actCLM A E a) (φ.toFun x) e).symm
    change (T.1 (pureTensor X φ (a • e))) ψ = a • (T.1 (pureTensor X φ e)) ψ
    rw [hpt, T.2.1 a (pureTensor X φ e)]
    rfl,
   R, fun e f => by
    change inner A f ((T.1 (pureTensor X φ e)) ψ) =
      inner A ((Tstar (pureTensor Y (conjSmooth ψ) f)) (conjSmooth φ)) e
    have h1 : inner A f ((T.1 (pureTensor X φ e)) ψ) =
        canonicalPairing A Y F (pureTensor Y (conjSmooth ψ) f) (T.1 (pureTensor X φ e)) := by
      rw [hPY.on_pureTensor, conjSmooth_conjSmooth]
    rw [h1, hTstar (pureTensor X φ e) (pureTensor Y (conjSmooth ψ) f),
      hPX.on_pureTensor, CStarModule.star_inner]⟩

lemma opSlice_norm_bound
    (T : ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A))) :
    ∃ (KX : CompactIn X) (KY : CompactIn Y) (s r : ℕ) (C : ℝ),
      0 ≤ C ∧ ∀ (φ : SmoothFun X ℂ) (ψ : SmoothFun Y ℂ),
        ‖opSlice A T φ ψ‖ ≤
          C * ((Finset.range (s + 1)).sup (fun j => smoothSeminorm X ℂ KX j) φ) *
            ((Finset.range (r + 1)).sup (fun j => smoothSeminorm Y ℂ KY j) ψ) := by
  obtain ⟨KX, KY, s, r, C, hC0, hT⟩ := joint_continuity_of_clm T.1
  refine ⟨KX, KY, s, r, C, hC0, fun φ ψ => ?_⟩
  let qX := (Finset.range (s + 1)).sup (fun j => smoothSeminorm X ℂ KX j)
  let qY := (Finset.range (r + 1)).sup (fun j => smoothSeminorm Y ℂ KY j)
  change ‖(opSlice A T φ ψ).1‖ ≤ C * qX φ * qY ψ
  refine ContinuousLinearMap.opNorm_le_bound (opSlice A T φ ψ).1
    (mul_nonneg (mul_nonneg hC0 (apply_nonneg qX φ)) (apply_nonneg qY ψ)) fun e => ?_
  change ‖(T.1 (pureTensor X φ e)) ψ‖ ≤ C * qX φ * qY ψ * ‖e‖
  have hpt : (Finset.range (s + 1)).sup (fun j => smoothSeminorm X E KX j) (pureTensor X φ e) ≤
      qX φ * ‖e‖ := by
    refine finset_sup_seminorm_apply_le _ _ _ (qX φ * ‖e‖)
      (mul_nonneg (apply_nonneg qX φ) (norm_nonneg e)) fun j hj => ?_
    exact (smoothSeminorm_pureTensor_le KX j φ e).trans
      (mul_le_mul_of_nonneg_right
        (Seminorm.le_def.mp (Finset.le_sup (f := fun l => smoothSeminorm X ℂ KX l) hj) φ)
        (norm_nonneg e))
  calc ‖(T.1 (pureTensor X φ e)) ψ‖
      ≤ C * ((Finset.range (s + 1)).sup (fun j => smoothSeminorm X E KX j) (pureTensor X φ e)) * qY ψ :=
        hT (pureTensor X φ e) ψ
    _ ≤ C * (qX φ * ‖e‖) * qY ψ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpt hC0) (apply_nonneg qY ψ)
    _ = C * qX φ * qY ψ * ‖e‖ := by ring

/-- Support and decay bound for `opToKernelFun T`. -/
lemma opToKernel_support_and_bound
    (T : ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A))) :
    let PX := makeCubePOU X
    let PY := makeCubePOU Y
    ∃ (FX : Finset PX.ι) (FY : Finset PY.ι) (m : ℕ) (D : PX.ι → PY.ι → ℝ),
      (∀ i j, 0 ≤ D i j) ∧
      (∀ ij ∉ FX ×ˢ FY, ∀ pq : (Fin n → ℤ) × (Fin n → ℤ),
        opSlice A T (PX.basis ij.1 pq.1) (PY.basis ij.2 pq.2) = 0) ∧
      (∀ (i : PX.ι) (j : PY.ι) (f : SmoothFun (prodOpens X Y) ℂ)
        (pq : (Fin n → ℤ) × (Fin n → ℤ)),
        ‖prodCoeff PX PY i j pq.1 pq.2 f • opSlice A T (PX.basis i pq.1) (PY.basis j pq.2)‖ ≤
          D i j * ((Finset.range ((n + n) * (m + 2) + 1)).sup
            (fun l => smoothSeminorm (prodOpens X Y) ℂ (prodBoxCompact PX PY i j) l) f) *
            ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2)) := by
  let PX := makeCubePOU X
  let PY := makeCubePOU Y
  obtain ⟨KX, KY, s, r, C, hC0, hslice⟩ := opSlice_norm_bound A T
  let FX : Finset PX.ι := (PX.locally_finite KX).toFinset
  let FY : Finset PY.ι := (PY.locally_finite KY).toFinset
  let m := max s r
  have hX : ∀ (i : PX.ι) (l : ℕ), ∃ Cx ≥ 0, ∀ p : Fin n → ℤ,
      smoothSeminorm X ℂ KX l (PX.basis i p) ≤ Cx * (freqWeight p) ^ l := by
    intro i l
    obtain ⟨Cx, hCx0, hCx⟩ := PX.basis_seminorm_le i l
    exact ⟨Cx, hCx0, fun p => (hCx KX p).1⟩
  have hY : ∀ (j : PY.ι) (l : ℕ), ∃ Cy ≥ 0, ∀ q : Fin n → ℤ,
      smoothSeminorm Y ℂ KY l (PY.basis j q) ≤ Cy * (freqWeight q) ^ l := by
    intro j l
    obtain ⟨Cy, hCy0, hCy⟩ := PY.basis_seminorm_le j l
    exact ⟨Cy, hCy0, fun q => (hCy KY q).1⟩
  choose Cx hCx0 hCx using hX
  choose Cy hCy0 hCy using hY
  have hpc : ∀ (i : PX.ι) (j : PY.ι), ∃ Cc ≥ 0, ∀ (f : SmoothFun (prodOpens X Y) ℂ) (p q : Fin n → ℤ),
      ‖prodCoeff PX PY i j p q f‖ * (freqWeight p * freqWeight q) ^ (m + 2) ≤
        Cc * (Finset.range ((n + n) * (m + 2) + 1)).sup
          (fun l => smoothSeminorm (prodOpens X Y) ℂ (prodBoxCompact PX PY i j) l) f :=
    fun i j => prodCoeff_decay PX PY i j (m + 2)
  choose Cc hCc0 hCc using hpc
  let Cxmax : PX.ι → ℝ := fun i => (Finset.range (s + 1)).sup' ⟨0, by simp⟩ (fun l => Cx i l)
  let Cymax : PY.ι → ℝ := fun j => (Finset.range (r + 1)).sup' ⟨0, by simp⟩ (fun l => Cy j l)
  have hCxmax0 : ∀ i, 0 ≤ Cxmax i := fun i => (hCx0 i 0).trans (Finset.le_sup' (fun l => Cx i l) (by simp))
  have hCymax0 : ∀ j, 0 ≤ Cymax j := fun j => (hCy0 j 0).trans (Finset.le_sup' (fun l => Cy j l) (by simp))
  let D : PX.ι → PY.ι → ℝ := fun i j => C * Cxmax i * Cymax j * Cc i j
  refine ⟨FX, FY, m, D, fun i j => mul_nonneg (mul_nonneg (mul_nonneg hC0 (hCxmax0 i)) (hCymax0 j)) (hCc0 i j),
    fun ij hij pq => ?_, fun i j f pq => ?_⟩
  · rw [Finset.mem_product, not_and_or] at hij
    have hnorm0 : ‖opSlice A T (PX.basis ij.1 pq.1) (PY.basis ij.2 pq.2)‖ ≤ 0 := by
      rcases hij with hi | hj
      · have hdisj : ¬ (KX.1 ∩ boxSet (PX.c ij.1) (fun _ => PX.r ij.1)).Nonempty := fun hne =>
          hi ((Set.Finite.mem_toFinset _).mpr hne)
        have hqX0 : (Finset.range (s + 1)).sup (fun l => smoothSeminorm X ℂ KX l) (PX.basis ij.1 pq.1) = 0 :=
          le_antisymm (finset_sup_seminorm_apply_le _ _ _ 0 le_rfl fun l _ =>
            le_of_eq (PX.basis_seminorm_zero_of_disjoint KX ij.1 hdisj l pq.1)) (apply_nonneg _ _)
        have hle := hslice (PX.basis ij.1 pq.1) (PY.basis ij.2 pq.2)
        simpa [hqX0] using hle
      · have hdisj : ¬ (KY.1 ∩ boxSet (PY.c ij.2) (fun _ => PY.r ij.2)).Nonempty := fun hne =>
          hj ((Set.Finite.mem_toFinset _).mpr hne)
        have hqY0 : (Finset.range (r + 1)).sup (fun l => smoothSeminorm Y ℂ KY l) (PY.basis ij.2 pq.2) = 0 :=
          le_antisymm (finset_sup_seminorm_apply_le _ _ _ 0 le_rfl fun l _ =>
            le_of_eq (PY.basis_seminorm_zero_of_disjoint KY ij.2 hdisj l pq.2)) (apply_nonneg _ _)
        have hle := hslice (PX.basis ij.1 pq.1) (PY.basis ij.2 pq.2)
        simpa [hqY0] using hle
    exact norm_le_zero_iff.mp hnorm0
  · have hqX : (Finset.range (s + 1)).sup (fun l => smoothSeminorm X ℂ KX l) (PX.basis i pq.1) ≤
        Cxmax i * (freqWeight pq.1) ^ m := by
      refine finset_sup_seminorm_apply_le _ _ _ _
        (mul_nonneg (hCxmax0 i) (pow_nonneg (freqWeight_pos _).le m)) fun l hl => ?_
      have hlm : l ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans (le_max_left s r)
      exact (hCx i l pq.1).trans (mul_le_mul (Finset.le_sup' (fun t => Cx i t) hl)
        (pow_le_pow_right₀ (one_le_freqWeight _) hlm)
        (pow_nonneg (freqWeight_pos _).le l) (hCxmax0 i))
    have hqY : (Finset.range (r + 1)).sup (fun l => smoothSeminorm Y ℂ KY l) (PY.basis j pq.2) ≤
        Cymax j * (freqWeight pq.2) ^ m := by
      refine finset_sup_seminorm_apply_le _ _ _ _
        (mul_nonneg (hCymax0 j) (pow_nonneg (freqWeight_pos _).le m)) fun l hl => ?_
      have hlm : l ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans (le_max_right s r)
      exact (hCy j l pq.2).trans (mul_le_mul (Finset.le_sup' (fun t => Cy j t) hl)
        (pow_le_pow_right₀ (one_le_freqWeight _) hlm)
        (pow_nonneg (freqWeight_pos _).le l) (hCymax0 j))
    have hsl : ‖opSlice A T (PX.basis i pq.1) (PY.basis j pq.2)‖ ≤
        C * Cxmax i * Cymax j * (freqWeight pq.1 * freqWeight pq.2) ^ m := by
      calc ‖opSlice A T (PX.basis i pq.1) (PY.basis j pq.2)‖
          ≤ C * (Cxmax i * (freqWeight pq.1) ^ m) * (Cymax j * (freqWeight pq.2) ^ m) :=
            (hslice _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hqX hC0) hqY
              (apply_nonneg _ _) (mul_nonneg hC0 (mul_nonneg (hCxmax0 i) (pow_nonneg (freqWeight_pos _).le m))))
        _ = C * Cxmax i * Cymax j * (freqWeight pq.1 * freqWeight pq.2) ^ m := by rw [mul_pow]; ring
    let qf := (Finset.range ((n + n) * (m + 2) + 1)).sup
      (fun l => smoothSeminorm (prodOpens X Y) ℂ (prodBoxCompact PX PY i j) l) f
    have hfw : 0 < freqWeight pq.1 * freqWeight pq.2 :=
      mul_pos (freqWeight_pos pq.1) (freqWeight_pos pq.2)
    have hdec : ‖prodCoeff PX PY i j pq.1 pq.2 f‖ * (freqWeight pq.1 * freqWeight pq.2) ^ m ≤
        Cc i j * qf * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) := by
      have hinv : (freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2 =
          ((freqWeight pq.1 * freqWeight pq.2) ^ 2)⁻¹ := by
        rw [mul_pow, mul_inv, inv_pow, inv_pow]
      rw [hinv, le_mul_inv_iff₀ (pow_pos hfw 2)]
      calc ‖prodCoeff PX PY i j pq.1 pq.2 f‖ * (freqWeight pq.1 * freqWeight pq.2) ^ m *
            (freqWeight pq.1 * freqWeight pq.2) ^ 2
          = ‖prodCoeff PX PY i j pq.1 pq.2 f‖ * (freqWeight pq.1 * freqWeight pq.2) ^ (m + 2) := by ring
        _ ≤ Cc i j * qf := hCc i j f pq.1 pq.2
    change ‖prodCoeff PX PY i j pq.1 pq.2 f • (opSlice A T (PX.basis i pq.1) (PY.basis j pq.2)).1‖ ≤ _
    rw [norm_smul]
    calc ‖prodCoeff PX PY i j pq.1 pq.2 f‖ * ‖(opSlice A T (PX.basis i pq.1) (PY.basis j pq.2)).1‖
        ≤ ‖prodCoeff PX PY i j pq.1 pq.2 f‖ *
            (C * Cxmax i * Cymax j * (freqWeight pq.1 * freqWeight pq.2) ^ m) :=
          mul_le_mul_of_nonneg_left hsl (norm_nonneg _)
      _ = (C * Cxmax i * Cymax j) *
            (‖prodCoeff PX PY i j pq.1 pq.2 f‖ * (freqWeight pq.1 * freqWeight pq.2) ^ m) := by ring
      _ ≤ (C * Cxmax i * Cymax j) *
            (Cc i j * qf * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_left hdec (mul_nonneg (mul_nonneg hC0 (hCxmax0 i)) (hCymax0 j))
      _ = D i j * qf * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) := by ring

/-- Pointwise evaluation of the kernel `K_T` associated with an adjointable operator `T`. -/
noncomputable def opToKernelFun
    (T : ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A)))
    (f : SmoothFun (prodOpens X Y) ℂ) : adjointableHom A E F :=
  let PX := makeCubePOU X
  let PY := makeCubePOU Y
  ∑' ij : PX.ι × PY.ι, ∑' pq : (Fin n → ℤ) × (Fin n → ℤ),
    prodCoeff PX PY ij.1 ij.2 pq.1 pq.2 f • opSlice A T (PX.basis ij.1 pq.1) (PY.basis ij.2 pq.2)

lemma opToKernelFun_summable_inner
    (T : ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A)))
    (f : SmoothFun (prodOpens X Y) ℂ) (i : (makeCubePOU X).ι) (j : (makeCubePOU Y).ι) :
    Summable (fun pq : (Fin n → ℤ) × (Fin n → ℤ) =>
      prodCoeff (makeCubePOU X) (makeCubePOU Y) i j pq.1 pq.2 f •
        opSlice A T ((makeCubePOU X).basis i pq.1) ((makeCubePOU Y).basis j pq.2)) := by
  obtain ⟨_, _, _, _, _, _, hbound⟩ := opToKernel_support_and_bound A T
  refine Summable.of_norm_bounded ?_ (fun pq => hbound i j f pq)
  exact ((summable_inv_freqWeight_sq n).mul_of_nonneg (summable_inv_freqWeight_sq n)
    (fun _ => by positivity) (fun _ => by positivity)).mul_left _

lemma opToKernelFun_eq_finset_sum
    (T : ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A)))
    (f : SmoothFun (prodOpens X Y) ℂ)
    (FX : Finset (makeCubePOU X).ι) (FY : Finset (makeCubePOU Y).ι)
    (hF : ∀ ij ∉ FX ×ˢ FY, ∀ pq : (Fin n → ℤ) × (Fin n → ℤ),
      opSlice A T ((makeCubePOU X).basis ij.1 pq.1) ((makeCubePOU Y).basis ij.2 pq.2) = 0) :
    opToKernelFun A T f =
      ∑ ij ∈ FX ×ˢ FY, ∑' pq : (Fin n → ℤ) × (Fin n → ℤ),
        prodCoeff (makeCubePOU X) (makeCubePOU Y) ij.1 ij.2 pq.1 pq.2 f •
          opSlice A T ((makeCubePOU X).basis ij.1 pq.1) ((makeCubePOU Y).basis ij.2 pq.2) := by
  unfold opToKernelFun
  refine tsum_eq_sum fun ij hij => ?_
  simp_rw [hF ij hij]
  simp

/-- The distribution `opToKernel T : CompactDist (prodOpens X Y) (adjointableHom A E F)`. -/
noncomputable def opToKernel
    (T : ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A))) :
    CompactDist (prodOpens X Y) (adjointableHom A E F) :=
  let PX := makeCubePOU X
  let PY := makeCubePOU Y
  let lin : SmoothFun (prodOpens X Y) ℂ →ₗ[ℂ] adjointableHom A E F :=
    { toFun := opToKernelFun A T
      map_add' := fun f g => by
        obtain ⟨FX, FY, _, _, _, hF, _⟩ := opToKernel_support_and_bound A T
        rw [opToKernelFun_eq_finset_sum A T (f + g) FX FY hF,
          opToKernelFun_eq_finset_sum A T f FX FY hF,
          opToKernelFun_eq_finset_sum A T g FX FY hF, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [← (opToKernelFun_summable_inner A T f ij.1 ij.2).tsum_add
          (opToKernelFun_summable_inner A T g ij.1 ij.2)]
        refine tsum_congr fun pq => ?_
        rw [prodCoeff_add, add_smul]
      map_smul' := fun c f => by
        obtain ⟨FX, FY, _, _, _, hF, _⟩ := opToKernel_support_and_bound A T
        simp only [RingHom.id_apply]
        rw [opToKernelFun_eq_finset_sum A T (c • f) FX FY hF,
          opToKernelFun_eq_finset_sum A T f FX FY hF, Finset.smul_sum]
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [← ((opToKernelFun_summable_inner A T f ij.1 ij.2).hasSum.const_smul c).tsum_eq]
        refine tsum_congr fun pq => ?_
        rw [prodCoeff_smul, mul_smul] }
  { toLinearMap := lin
    cont := by
      refine continuous_of_continuousAt_zero lin.toAddMonoidHom ?_
      rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨FX, FY, m, D, hD0, hF, hbound⟩ := opToKernel_support_and_bound A T
      let S2 : ℝ := ∑' pq : (Fin n → ℤ) × (Fin n → ℤ), (freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2
      have hS2_summ : Summable (fun pq : (Fin n → ℤ) × (Fin n → ℤ) =>
          (freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) :=
        (summable_inv_freqWeight_sq n).mul_of_nonneg (summable_inv_freqWeight_sq n)
          (fun _ => by positivity) (fun _ => by positivity)
      have hS2_0 : 0 ≤ S2 := tsum_nonneg fun _ => by positivity
      let M : ℝ := (∑ ij ∈ FX ×ˢ FY, D ij.1 ij.2) * S2 + 1
      have hMpos : 0 < M := by
        have : 0 ≤ (∑ ij ∈ FX ×ˢ FY, D ij.1 ij.2) * S2 :=
          mul_nonneg (Finset.sum_nonneg fun ij _ => hD0 ij.1 ij.2) hS2_0
        linarith
      let s : Finset (CompactIn (prodOpens X Y) × ℕ) :=
        (FX ×ˢ FY).biUnion fun ij =>
          (Finset.range ((n + n) * (m + 2) + 1)).image fun l => (prodBoxCompact PX PY ij.1 ij.2, l)
      let qtot : Seminorm ℂ (SmoothFun (prodOpens X Y) ℂ) :=
        s.sup (smoothSeminormFamily (prodOpens X Y) ℂ)
      rw [((withSeminorms_smoothSeminormFamily (prodOpens X Y) ℂ).hasBasis_zero_ball).eventually_iff]
      refine ⟨(s, ε / M), div_pos hε hMpos, fun f hf => ?_⟩
      simp only [Seminorm.mem_ball_zero] at hf
      rw [dist_zero_right]
      change ‖opToKernelFun A T f‖ < ε
      rw [opToKernelFun_eq_finset_sum A T f FX FY hF]
      have hle : ‖∑ ij ∈ FX ×ˢ FY, ∑' pq : (Fin n → ℤ) × (Fin n → ℤ),
            prodCoeff PX PY ij.1 ij.2 pq.1 pq.2 f • opSlice A T (PX.basis ij.1 pq.1) (PY.basis ij.2 pq.2)‖ ≤
          ((∑ ij ∈ FX ×ˢ FY, D ij.1 ij.2) * S2) * qtot f := by
        calc _ ≤ ∑ ij ∈ FX ×ˢ FY, ‖∑' pq : (Fin n → ℤ) × (Fin n → ℤ),
              prodCoeff PX PY ij.1 ij.2 pq.1 pq.2 f • opSlice A T (PX.basis ij.1 pq.1) (PY.basis ij.2 pq.2)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ ij ∈ FX ×ˢ FY, ∑' pq : (Fin n → ℤ) × (Fin n → ℤ),
              ‖prodCoeff PX PY ij.1 ij.2 pq.1 pq.2 f • opSlice A T (PX.basis ij.1 pq.1) (PY.basis ij.2 pq.2)‖ := by
              refine Finset.sum_le_sum fun ij _ => ?_
              exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
                (fun pq => hbound ij.1 ij.2 f pq) (hS2_summ.mul_left _))
          _ ≤ ∑ ij ∈ FX ×ˢ FY, (D ij.1 ij.2 * qtot f) * S2 := by
              refine Finset.sum_le_sum fun ij hij => ?_
              have hq : (Finset.range ((n + n) * (m + 2) + 1)).sup
                  (fun l => smoothSeminorm (prodOpens X Y) ℂ (prodBoxCompact PX PY ij.1 ij.2) l) f ≤
                  qtot f := by
                refine finset_sup_seminorm_apply_le _ _ f (qtot f) (apply_nonneg _ _) fun l hl => ?_
                have hmem : (prodBoxCompact PX PY ij.1 ij.2, l) ∈ s :=
                  Finset.mem_biUnion.mpr ⟨ij, hij, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩
                exact Seminorm.le_def.mp (Finset.le_sup (f := smoothSeminormFamily (prodOpens X Y) ℂ) hmem) f
              have hterm : ∀ pq : (Fin n → ℤ) × (Fin n → ℤ),
                  ‖prodCoeff PX PY ij.1 ij.2 pq.1 pq.2 f • opSlice A T (PX.basis ij.1 pq.1) (PY.basis ij.2 pq.2)‖ ≤
                    (D ij.1 ij.2 * qtot f) * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) := fun pq =>
                (hbound ij.1 ij.2 f pq).trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hq (hD0 ij.1 ij.2)) (by positivity))
              have hts := Summable.tsum_le_tsum hterm
                (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun pq => hbound ij.1 ij.2 f pq)
                  (hS2_summ.mul_left _))
                (hS2_summ.mul_left _)
              simpa only [tsum_mul_left, S2] using hts
          _ = ((∑ ij ∈ FX ×ˢ FY, D ij.1 ij.2) * S2) * qtot f := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun ij _ => by ring
      calc _ ≤ ((∑ ij ∈ FX ×ˢ FY, D ij.1 ij.2) * S2) * qtot f := hle
        _ ≤ M * qtot f := mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hf hMpos
        _ = ε := mul_div_cancel₀ ε hMpos.ne' }

/-- Key identity: `opToKernel T (tensorProd φ ψ) = opSlice T φ ψ`. -/
lemma opToKernel_tensorProd
    (T : ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A)))
    (φ : SmoothFun X ℂ) (ψ : SmoothFun Y ℂ) :
    opToKernel A T (tensorProd φ ψ) = opSlice A T φ ψ := by
  let PX := makeCubePOU X
  let PY := makeCubePOU Y
  apply Subtype.ext
  ext e
  obtain ⟨FX, FY, _, _, _, hF, hbound⟩ := opToKernel_support_and_bound A T
  have hS2_summ : Summable (fun pq : (Fin n → ℤ) × (Fin n → ℤ) =>
      (freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) :=
    (summable_inv_freqWeight_sq n).mul_of_nonneg (summable_inv_freqWeight_sq n)
      (fun _ => by positivity) (fun _ => by positivity)
  let ev : adjointableHom A E F →+ F :=
    { toFun := fun S => S.1 e
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hev_cont : Continuous ev :=
    (ContinuousLinearMap.apply ℂ F e).continuous.comp continuous_subtype_val
  change ev (opToKernelFun A T (tensorProd φ ψ)) = (T.1 (pureTensor X φ e)) ψ
  rw [opToKernelFun_eq_finset_sum A T (tensorProd φ ψ) FX FY hF, map_sum]
  -- Evaluate each `(i, j)` summand using `PX.hasSum_piece` and `PY.hasSum_piece`
  have hij_eq : ∀ (i : PX.ι) (j : PY.ι),
      ev (∑' pq : (Fin n → ℤ) × (Fin n → ℤ),
        prodCoeff (makeCubePOU X) (makeCubePOU Y) i j pq.1 pq.2 (tensorProd φ ψ) •
          opSlice A T ((makeCubePOU X).basis i pq.1) ((makeCubePOU Y).basis j pq.2)) =
        (T.1 (pureTensor X (PX.pieceSmooth i φ) e)) (PY.pieceSmooth j ψ) := by
    intro i j
    have hs_all : Summable (fun pq : (Fin n → ℤ) × (Fin n → ℤ) =>
        ev (prodCoeff PX PY i j pq.1 pq.2 (tensorProd φ ψ) •
          opSlice A T (PX.basis i pq.1) (PY.basis j pq.2))) :=
      ((opToKernelFun_summable_inner A T (tensorProd φ ψ) i j).hasSum.map ev hev_cont).summable
    have hts_ev := ((opToKernelFun_summable_inner A T (tensorProd φ ψ) i j).hasSum.map ev hev_cont).tsum_eq
    rw [← hts_ev]
    change ∑' pq : (Fin n → ℤ) × (Fin n → ℤ),
      ev (prodCoeff PX PY i j pq.1 pq.2 (tensorProd φ ψ) •
        opSlice A T (PX.basis i pq.1) (PY.basis j pq.2)) = _
    -- Rewrite using `Summable.tsum_prod`
    rw [hs_all.tsum_prod]
    have hinner : ∀ p : Fin n → ℤ,
        (∑' q : Fin n → ℤ, ev (prodCoeff PX PY i j p q (tensorProd φ ψ) •
            opSlice A T (PX.basis i p) (PY.basis j q))) =
          (T.1 (pureTensor X (PX.coeff i p φ • PX.basis i p) e)) (PY.pieceSmooth j ψ) := by
      intro p
      let μp : CompactDist Y F := T.1 (pureTensor X (PX.coeff i p φ • PX.basis i p) e)
      have hhas := (PY.hasSum_piece j ψ).map μp.toAddMonoidHom μp.continuous
      change HasSum (fun q : Fin n → ℤ => μp (pureTensor Y (PY.basis j q) (PY.coeff j q ψ)))
        (μp (PY.pieceSmooth j ψ)) at hhas
      have hterm : (fun q : Fin n → ℤ => μp (pureTensor Y (PY.basis j q) (PY.coeff j q ψ))) =
          fun q : Fin n → ℤ => ev (prodCoeff PX PY i j p q (tensorProd φ ψ) •
            opSlice A T (PX.basis i p) (PY.basis j q)) := by
        ext q
        have hptY : pureTensor Y (PY.basis j q) (PY.coeff j q ψ) = PY.coeff j q ψ • PY.basis j q := by
          apply SmoothFun.ext; intro y; simp [pureTensor, mul_comm]
        have hptX : pureTensor X (PX.coeff i p φ • PX.basis i p) e =
            PX.coeff i p φ • pureTensor X (PX.basis i p) e := by
          apply SmoothFun.ext; intro x; simp [pureTensor, mul_smul]
        rw [hptY, prodCoeff_tensorProd]
        simp only [μp, hptX, map_smul, smul_apply, ev, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, SetLike.val_smul, mul_smul]
        rw [smul_comm]
        rfl
      rw [hterm] at hhas
      exact hhas.tsum_eq
    simp_rw [hinner]
    let Lx : SmoothFun X ℂ →+ F :=
      { toFun := fun φ' => (T.1 (pureTensor X φ' e)) (PY.pieceSmooth j ψ)
        map_zero' := by
          have hz : pureTensor X (0 : SmoothFun X ℂ) e = 0 := by apply SmoothFun.ext; intro x; simp [pureTensor]
          simp [hz]
        map_add' := fun φ₁ φ₂ => by
          have ha : pureTensor X (φ₁ + φ₂) e = pureTensor X φ₁ e + pureTensor X φ₂ e := by
            apply SmoothFun.ext; intro x; simp [pureTensor, add_smul]
          simp [ha, map_add] }
    have hLx_cont : Continuous Lx :=
      ((continuous_eval_const (PY.pieceSmooth j ψ)).comp T.1.continuous).comp
        (continuous_pureTensor_left e)
    have hhasX := (PX.hasSum_piece i φ).map Lx hLx_cont
    change HasSum (fun p : Fin n → ℤ => Lx (pureTensor X (PX.basis i p) (PX.coeff i p φ)))
      (Lx (PX.pieceSmooth i φ)) at hhasX
    have htermX : (fun p : Fin n → ℤ => Lx (pureTensor X (PX.basis i p) (PX.coeff i p φ))) =
        fun p : Fin n → ℤ => (T.1 (pureTensor X (PX.coeff i p φ • PX.basis i p) e)) (PY.pieceSmooth j ψ) := by
      ext p
      have hptX : pureTensor X (PX.basis i p) (PX.coeff i p φ) = PX.coeff i p φ • PX.basis i p := by
        apply SmoothFun.ext; intro x; simp [pureTensor, mul_comm]
      rw [hptX]
      rfl
    rw [htermX] at hhasX
    exact hhasX.tsum_eq
  -- Also note: for `ij ∉ FX ×ˢ FY`, `(T.1 (pureTensor X (PX.pieceSmooth ij.1 φ) e)) (PY.pieceSmooth ij.2 ψ) = 0`!
  have hij_zero : ∀ ij : PX.ι × PY.ι, ij ∉ FX ×ˢ FY →
      (T.1 (pureTensor X (PX.pieceSmooth ij.1 φ) e)) (PY.pieceSmooth ij.2 ψ) = 0 := by
    intro ij hij
    rw [← hij_eq ij.1 ij.2]
    simp_rw [hF ij hij]
    simp
  simp_rw [hij_eq]
  rw [Finset.sum_product]
  -- Sum over `j ∈ FY` first using `PY.hasSum_pieces`
  have hsum_j : ∀ i ∈ FX,
      (∑ j ∈ FY, (T.1 (pureTensor X (PX.pieceSmooth i φ) e)) (PY.pieceSmooth j ψ)) =
        (T.1 (pureTensor X (PX.pieceSmooth i φ) e)) ψ := by
    intro i hi
    let μi : CompactDist Y F := T.1 (pureTensor X (PX.pieceSmooth i φ) e)
    have hhasY := (PY.hasSum_pieces ψ).map μi.toAddMonoidHom μi.continuous
    change HasSum (fun j : PY.ι => μi (PY.pieceSmooth j ψ)) (μi ψ) at hhasY
    rw [← hhasY.tsum_eq]
    symm
    refine tsum_eq_sum fun j hj => ?_
    exact hij_zero (i, j) (by simp [hj])
  have hsum_i : ∑ i ∈ FX, (T.1 (pureTensor X (PX.pieceSmooth i φ) e)) ψ =
      (T.1 (pureTensor X φ e)) ψ := by
    let Ltot : SmoothFun X ℂ →+ F :=
      { toFun := fun φ' => (T.1 (pureTensor X φ' e)) ψ
        map_zero' := by
          have hz : pureTensor X (0 : SmoothFun X ℂ) e = 0 := by apply SmoothFun.ext; intro x; simp [pureTensor]
          simp [hz]
        map_add' := fun φ₁ φ₂ => by
          have ha : pureTensor X (φ₁ + φ₂) e = pureTensor X φ₁ e + pureTensor X φ₂ e := by
            apply SmoothFun.ext; intro x; simp [pureTensor, add_smul]
          simp [ha, map_add] }
    have hLtot_cont : Continuous Ltot :=
      ((continuous_eval_const ψ).comp T.1.continuous).comp
        (continuous_pureTensor_left e)
    have hhasX := (PX.hasSum_pieces φ).map Ltot hLtot_cont
    change HasSum (fun i : PX.ι => Ltot (PX.pieceSmooth i φ)) (Ltot φ) at hhasX
    change ∑ i ∈ FX, Ltot (PX.pieceSmooth i φ) = Ltot φ
    rw [← hhasX.tsum_eq]
    symm
    refine tsum_eq_sum fun i hi => ?_
    -- Show `Ltot (PX.pieceSmooth i φ) = 0` for `i ∉ FX`
    let μi : CompactDist Y F := T.1 (pureTensor X (PX.pieceSmooth i φ) e)
    have hhasY := (PY.hasSum_pieces ψ).map μi.toAddMonoidHom μi.continuous
    change HasSum (fun j : PY.ι => μi (PY.pieceSmooth j ψ)) (μi ψ) at hhasY
    change μi ψ = 0
    rw [← hhasY.tsum_eq]
    simp_rw [show ∀ j : PY.ι, μi (PY.pieceSmooth j ψ) = 0 from fun j => hij_zero (i, j) (by simp [hi])]
    simp
  calc ∑ i ∈ FX, ∑ j ∈ FY, (T.1 (pureTensor X (PX.pieceSmooth i φ) e)) (PY.pieceSmooth j ψ)
      = ∑ i ∈ FX, (T.1 (pureTensor X (PX.pieceSmooth i φ) e)) ψ := Finset.sum_congr rfl hsum_j
    _ = (T.1 (pureTensor X φ e)) ψ := hsum_i

lemma opToKernel_kernelToOp (K : CompactDist (prodOpens X Y) (adjointableHom A E F)) :
    opToKernel A (kernelToOp A K) = K := by
  refine eq_of_eq_on_tensorProd (opToKernel A (kernelToOp A K)) K fun φ ψ => ?_
  rw [opToKernel_tensorProd]
  apply Subtype.ext
  ext e
  exact kernelToOpCLM_pureTensor A K φ ψ e

lemma kernelToOp_opToKernel
    (T : ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A))) :
    kernelToOp A (opToKernel A T) = T := by
  apply Subtype.ext
  have hEq := eq_of_eq_on_pureTensor
    (kernelToOp A (opToKernel A T)).1.toAddMonoidHom T.1.toAddMonoidHom
    (kernelToOp A (opToKernel A T)).1.continuous T.1.continuous fun φ e => by
      ext ψ
      change (kernelToOpCLM A (opToKernel A T) (pureTensor X φ e)) ψ = (T.1 (pureTensor X φ e)) ψ
      rw [kernelToOpCLM_pureTensor, opToKernel_tensorProd]
      rfl
  ext u ψ
  exact DFunLike.congr_fun (DFunLike.congr_fun hEq u) ψ

end KernelEquivSection

end OMA.S_mo_18566.Proof

namespace OMA.S_mo_18566.Proof

open Filter Topology Set Complex MeasureTheory Bornology
open scoped BigOperators Real
open OMA.S_mo_18566.FourierEngine

section ContinuityAndMain

variable {n : ℕ} {X Y : TopologicalSpace.Opens (Fin n → ℝ)}
variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [SMul A E] [CStarModule A E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [SMul A F] [CStarModule A F]

/-- `kernelToOp` is `ℂ`-linear. -/
noncomputable def kernelToOpLinear :
    CompactDist (prodOpens X Y) (adjointableHom A E F) →ₗ[ℂ]
      ↥(adjointableOpSubmodule A X Y E F
        (canonicalPairing A X E) (canonicalPairing A Y F)
        (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A)) where
  toFun := kernelToOp A
  map_add' K₁ K₂ := by
    apply Subtype.ext
    have hEq := eq_of_eq_on_pureTensor
      (kernelToOp A (K₁ + K₂)).1.toAddMonoidHom (kernelToOp A K₁ + kernelToOp A K₂).1.toAddMonoidHom
      (kernelToOp A (K₁ + K₂)).1.continuous (kernelToOp A K₁ + kernelToOp A K₂).1.continuous
      fun φ e => by
        ext ψ
        change (kernelToOpCLM A (K₁ + K₂) (pureTensor X φ e)) ψ =
          (kernelToOpCLM A K₁ (pureTensor X φ e)) ψ + (kernelToOpCLM A K₂ (pureTensor X φ e)) ψ
        rw [kernelToOpCLM_pureTensor, kernelToOpCLM_pureTensor, kernelToOpCLM_pureTensor]
        rfl
    ext u ψ
    exact DFunLike.congr_fun (DFunLike.congr_fun hEq u) ψ
  map_smul' c K := by
    apply Subtype.ext
    simp only [RingHom.id_apply]
    have hEq := eq_of_eq_on_pureTensor
      (kernelToOp A (c • K)).1.toAddMonoidHom (c • kernelToOp A K).1.toAddMonoidHom
      (kernelToOp A (c • K)).1.continuous (c • kernelToOp A K).1.continuous
      fun φ e => by
        ext ψ
        change (kernelToOpCLM A (c • K) (pureTensor X φ e)) ψ =
          c • (kernelToOpCLM A K (pureTensor X φ e)) ψ
        rw [kernelToOpCLM_pureTensor, kernelToOpCLM_pureTensor]
        rfl
    ext u ψ
    exact DFunLike.congr_fun (DFunLike.congr_fun hEq u) ψ

/-- Rapid-decay factorization lemma: any family of nonnegative numbers `D i j p q` on
`ι₁ × ι₂ × (Fin n → ℤ) × (Fin n → ℤ)` (with `Encodable ι₁`, `Encodable ι₂`) that is rapidly
decreasing in `(p, q)` for each fixed `(i, j)` is dominated by a product `a i p * b j q` where
`a i ·` and `b j ·` are rapidly decreasing for every `i` and `j`. -/
lemma rapid_decay_factorization {ι₁ ι₂ : Type*} [Encodable ι₁] [Encodable ι₂]
    (D : ι₁ → ι₂ → (Fin n → ℤ) → (Fin n → ℤ) → ℝ)
    (hD0 : ∀ i j p q, 0 ≤ D i j p q)
    (hdec : ∀ (i : ι₁) (j : ι₂) (N : ℕ), ∃ M ≥ 0, ∀ (p q : Fin n → ℤ),
      D i j p q * (freqWeight p * freqWeight q) ^ N ≤ M) :
    ∃ (a : ι₁ → (Fin n → ℤ) → ℝ) (b : ι₂ → (Fin n → ℤ) → ℝ),
      (∀ i p, 0 ≤ a i p) ∧
      (∀ j q, 0 ≤ b j q) ∧
      (∀ (i : ι₁) (k : ℕ), ∃ Ma ≥ 0, ∀ p : Fin n → ℤ, a i p * (freqWeight p) ^ k ≤ Ma) ∧
      (∀ (j : ι₂) (l : ℕ), ∃ Mb ≥ 0, ∀ q : Fin n → ℤ, b j q * (freqWeight q) ^ l ≤ Mb) ∧
      (∀ i j p q, D i j p q ≤ a i p * b j q) := by
  choose M hM0 hM using hdec
  -- Lift `M` to `ℕ → ℕ → ℕ → ℝ` via `Encodable.decode`, ensuring values ≥ 1
  let Mnat : ℕ → ℕ → ℕ → ℝ := fun a b r =>
    match Encodable.decode (α := ι₁) a, Encodable.decode (α := ι₂) b with
    | some i, some j => max 1 (M i j r)
    | _, _ => 1
  have hMnat_ge_one : ∀ a b r, 1 ≤ Mnat a b r := by
    intro a b r
    simp only [Mnat]
    cases Encodable.decode (α := ι₁) a <;> cases Encodable.decode (α := ι₂) b <;> simp
  have hM_le_Mnat : ∀ i j r, M i j r ≤ Mnat (Encodable.encode i) (Encodable.encode j) r := by
    intro i j r
    simp only [Mnat, Encodable.encodek]
    exact le_max_right _ _
  -- Define monotone dominating envelope `H : ℕ → ℝ` with `1 ≤ H m`
  let H : ℕ → ℝ := fun m =>
    ((Finset.range (m + 1)) ×ˢ ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)))).sup'
      ⟨(0, (0, 0)), by simp⟩ (fun t => Mnat t.1 t.2.1 t.2.2)
  have hH_ge_one : ∀ m, 1 ≤ H m := fun m => by
    have h0 : (0, (0, 0)) ∈
        (Finset.range (m + 1)) ×ˢ ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))) := by simp
    exact (hMnat_ge_one 0 0 0).trans (Finset.le_sup' (fun t : ℕ × ℕ × ℕ => Mnat t.1 t.2.1 t.2.2) h0)
  have hH_pos : ∀ m, 0 < H m := fun m => lt_of_lt_of_le zero_lt_one (hH_ge_one m)
  have hH_mono : Monotone H := by
    intro m₁ m₂ hm
    refine Finset.sup'_le _ _ fun t ht => ?_
    have hmem : t ∈ (Finset.range (m₂ + 1)) ×ˢ ((Finset.range (m₂ + 1)) ×ˢ (Finset.range (m₂ + 1))) := by
      simp only [Finset.mem_product, Finset.mem_range] at ht ⊢
      omega
    exact Finset.le_sup' (fun s : ℕ × ℕ × ℕ => Mnat s.1 s.2.1 s.2.2) hmem
  have hM_le_H : ∀ i j k l,
      M i j (max k l) ≤ H (max (Encodable.encode i) k) * H (max (Encodable.encode j) l) := by
    intro i j k l
    let m₁ := max (Encodable.encode i) k
    let m₂ := max (Encodable.encode j) l
    let m := max m₁ m₂
    have hmem : (Encodable.encode i, (Encodable.encode j, max k l)) ∈
        (Finset.range (m + 1)) ×ˢ ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))) := by
      simp only [Finset.mem_product, Finset.mem_range, m, m₁, m₂]
      omega
    have h1 : M i j (max k l) ≤ H m :=
      (hM_le_Mnat i j (max k l)).trans
        (Finset.le_sup' (fun s : ℕ × ℕ × ℕ => Mnat s.1 s.2.1 s.2.2) hmem)
    have h2 : H m ≤ H m₁ * H m₂ := by
      dsimp only [m]
      rcases le_total m₁ m₂ with hle | hle
      · rw [max_eq_right hle]
        calc H m₂ = 1 * H m₂ := (one_mul _).symm
          _ ≤ H m₁ * H m₂ := mul_le_mul_of_nonneg_right (hH_ge_one m₁) (hH_pos m₂).le
      · rw [max_eq_left hle]
        calc H m₁ = H m₁ * 1 := (mul_one _).symm
          _ ≤ H m₁ * H m₂ := mul_le_mul_of_nonneg_left (hH_ge_one m₂) (hH_pos m₁).le
    exact h1.trans h2
  -- Key separated bound for all `k, l : ℕ`
  have hsep : ∀ i j p q k l,
      D i j p q ≤ (H (max (Encodable.encode i) k) * (freqWeight p)⁻¹ ^ k) *
        (H (max (Encodable.encode j) l) * (freqWeight q)⁻¹ ^ l) := by
    intro i j p q k l
    have hfp : 0 < (freqWeight p) ^ k := pow_pos (freqWeight_pos p) k
    have hfq : 0 < (freqWeight q) ^ l := pow_pos (freqWeight_pos q) l
    have hpow_le : (freqWeight p) ^ k * (freqWeight q) ^ l ≤
        (freqWeight p * freqWeight q) ^ (max k l) := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ (one_le_freqWeight p) (le_max_left k l))
        (pow_le_pow_right₀ (one_le_freqWeight q) (le_max_right k l))
        (pow_nonneg (freqWeight_pos q).le l) (pow_nonneg (freqWeight_pos p).le _)
    have hprod : D i j p q * ((freqWeight p) ^ k * (freqWeight q) ^ l) ≤
        H (max (Encodable.encode i) k) * H (max (Encodable.encode j) l) :=
      calc D i j p q * ((freqWeight p) ^ k * (freqWeight q) ^ l)
          ≤ D i j p q * (freqWeight p * freqWeight q) ^ (max k l) :=
            mul_le_mul_of_nonneg_left hpow_le (hD0 i j p q)
        _ ≤ M i j (max k l) := hM i j (max k l) p q
        _ ≤ H (max (Encodable.encode i) k) * H (max (Encodable.encode j) l) := hM_le_H i j k l
    have hrhs : (H (max (Encodable.encode i) k) * (freqWeight p)⁻¹ ^ k) *
        (H (max (Encodable.encode j) l) * (freqWeight q)⁻¹ ^ l) =
        (H (max (Encodable.encode i) k) * H (max (Encodable.encode j) l)) *
          ((freqWeight p) ^ k * (freqWeight q) ^ l)⁻¹ := by
      rw [mul_inv, inv_pow, inv_pow]; ring
    rw [hrhs, le_mul_inv_iff₀ (mul_pos hfp hfq)]
    exact hprod
  -- Define `a` and `b` via `⨅`
  let a : ι₁ → (Fin n → ℤ) → ℝ := fun i p => ⨅ k : ℕ, H (max (Encodable.encode i) k) * (freqWeight p)⁻¹ ^ k
  let b : ι₂ → (Fin n → ℤ) → ℝ := fun j q => ⨅ l : ℕ, H (max (Encodable.encode j) l) * (freqWeight q)⁻¹ ^ l
  have ha_bdd : ∀ (i : ι₁) (p : Fin n → ℤ),
      BddBelow (Set.range fun k : ℕ => H (max (Encodable.encode i) k) * (freqWeight p)⁻¹ ^ k) :=
    fun i p => ⟨0, by rintro _ ⟨k, rfl⟩; exact mul_nonneg (hH_pos _).le (pow_nonneg (inv_nonneg.mpr (freqWeight_pos p).le) k)⟩
  have hb_bdd : ∀ (j : ι₂) (q : Fin n → ℤ),
      BddBelow (Set.range fun l : ℕ => H (max (Encodable.encode j) l) * (freqWeight q)⁻¹ ^ l) :=
    fun j q => ⟨0, by rintro _ ⟨l, rfl⟩; exact mul_nonneg (hH_pos _).le (pow_nonneg (inv_nonneg.mpr (freqWeight_pos q).le) l)⟩
  have ha0 : ∀ (i : ι₁) (p : Fin n → ℤ), 0 ≤ a i p := fun i p =>
    le_ciInf fun k => mul_nonneg (hH_pos _).le (pow_nonneg (inv_nonneg.mpr (freqWeight_pos p).le) k)
  have hb0 : ∀ (j : ι₂) (q : Fin n → ℤ), 0 ≤ b j q := fun j q =>
    le_ciInf fun l => mul_nonneg (hH_pos _).le (pow_nonneg (inv_nonneg.mpr (freqWeight_pos q).le) l)
  refine ⟨a, b, ha0, hb0, fun i k => ?_, fun j l => ?_, fun i j p q => ?_⟩
  · refine ⟨H (max (Encodable.encode i) k), (hH_pos _).le, fun p => ?_⟩
    have hle : a i p ≤ H (max (Encodable.encode i) k) * (freqWeight p)⁻¹ ^ k :=
      ciInf_le (ha_bdd i p) k
    calc a i p * (freqWeight p) ^ k
        ≤ (H (max (Encodable.encode i) k) * (freqWeight p)⁻¹ ^ k) * (freqWeight p) ^ k :=
          mul_le_mul_of_nonneg_right hle (pow_nonneg (freqWeight_pos p).le k)
      _ = H (max (Encodable.encode i) k) := by
          rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_pos (freqWeight_pos p) k).ne', mul_one]
  · refine ⟨H (max (Encodable.encode j) l), (hH_pos _).le, fun q => ?_⟩
    have hle : b j q ≤ H (max (Encodable.encode j) l) * (freqWeight q)⁻¹ ^ l :=
      ciInf_le (hb_bdd j q) l
    calc b j q * (freqWeight q) ^ l
        ≤ (H (max (Encodable.encode j) l) * (freqWeight q)⁻¹ ^ l) * (freqWeight q) ^ l :=
          mul_le_mul_of_nonneg_right hle (pow_nonneg (freqWeight_pos q).le l)
      _ = H (max (Encodable.encode j) l) := by
          rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_pos (freqWeight_pos q) l).ne', mul_one]
  · -- Prove `D i j p q ≤ a i p * b j q` by taking `⨅` over `l`, then `⨅` over `k`
    have hstep1 : ∀ k : ℕ, D i j p q ≤ (H (max (Encodable.encode i) k) * (freqWeight p)⁻¹ ^ k) * b j q := by
      intro k
      have hpos : 0 < H (max (Encodable.encode i) k) * (freqWeight p)⁻¹ ^ k :=
        mul_pos (hH_pos _) (pow_pos (inv_pos.mpr (freqWeight_pos p)) k)
      rw [← div_le_iff₀' hpos]
      refine le_ciInf fun l => ?_
      rw [div_le_iff₀' hpos]
      exact hsep i j p q k l
    by_cases hb : b j q = 0
    · have h0 := hstep1 0
      rw [hb, mul_zero] at h0
      rw [hb, mul_zero]
      exact h0
    · have hb_pos : 0 < b j q := lt_of_le_of_ne (hb0 j q) (Ne.symm hb)
      rw [← div_le_iff₀ hb_pos]
      refine le_ciInf fun k => ?_
      rw [div_le_iff₀ hb_pos]
      exact hstep1 k

/-- Continuity of `kernelToOp : CompactDist (prodOpens X Y) (adjointableHom A E F) → L_A^*`. -/
lemma continuous_kernelToOp : Continuous (kernelToOpLinear A (X := X) (Y := Y) (E := E) (F := F)) := by
  let PX := makeCubePOU X
  let _ : Encodable PX.ι := PX.enc
  refine continuous_of_continuousAt_zero (kernelToOpLinear A).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, nhds_induced]
  -- Unpack the neighborhood basis of `0` in `SmoothFun X E →L[ℂ] CompactDist Y F`
  have hbasisY := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := SmoothFun Y ℂ) (F := F)
    (σ := RingHom.id ℂ) (Metric.nhds_basis_ball (x := (0 : F)))
  have hbasisXY := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := SmoothFun X E)
    (F := CompactDist Y F) (σ := RingHom.id ℂ) hbasisY
  rw [Filter.tendsto_comap_iff, Submodule.coe_zero, hbasisXY.tendsto_right_iff]
  rintro ⟨B₁, ⟨B₂, ε⟩⟩ ⟨hB₁, hB₂, hε⟩
  -- For each `i, p`, let `d i p = sSup { ‖PX.coeff i p u‖ | u ∈ B₁ }` (0 if `B₁ = ∅`)
  have hB₁_seminorms : ∀ (K : CompactIn X) (k : ℕ), ∃ M ≥ 0, ∀ u ∈ B₁, smoothSeminorm X E K k u ≤ M := by
    intro K k
    obtain ⟨M, hM⟩ := ((withSeminorms_smoothSeminormFamily X E).isVonNBounded_iff_seminorm_bddAbove).mp hB₁ (K, k)
    exact ⟨max M 0, le_max_right _ _, fun u hu => (hM ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
  have hB₂_seminorms : ∀ (K : CompactIn Y) (k : ℕ), ∃ M ≥ 0, ∀ ψ ∈ B₂, smoothSeminorm Y ℂ K k ψ ≤ M := by
    intro K k
    obtain ⟨M, hM⟩ := ((withSeminorms_smoothSeminormFamily Y ℂ).isVonNBounded_iff_seminorm_bddAbove).mp hB₂ (K, k)
    exact ⟨max M 0, le_max_right _ _, fun ψ hψ => (hM ⟨ψ, hψ, rfl⟩).trans (le_max_left _ _)⟩
  have hd_bdd : ∀ (i : PX.ι) (k : ℕ), ∃ M ≥ 0, ∀ (u : SmoothFun X E) (_ : u ∈ B₁) (p : Fin n → ℤ),
      ‖PX.coeff i p u‖ * (freqWeight p) ^ k ≤ M := by
    intro i k
    obtain ⟨Cc, hCc0, hCc⟩ := PX.coeff_decay (E := E) i k
    choose Mj hMj0 hMj using fun j => hB₁_seminorms (PX.boxCompact i) j
    let Mmax : ℝ := ∑ j ∈ Finset.range (n * k + 1), Mj j
    have hMmax0 : 0 ≤ Mmax := Finset.sum_nonneg fun j _ => hMj0 j
    refine ⟨Cc * Mmax, mul_nonneg hCc0 hMmax0, fun u hu p => ?_⟩
    have hsup : (Finset.range (n * k + 1)).sup (fun j => smoothSeminorm X E (PX.boxCompact i) j) u ≤ Mmax :=
      finset_sup_seminorm_apply_le _ _ u Mmax hMmax0 fun j hj =>
        (hMj j u hu).trans (Finset.single_le_sum (fun l _ => hMj0 l) hj)
    exact (hCc u p).trans (mul_le_mul_of_nonneg_left hsup hCc0)
  let d : PX.ι → (Fin n → ℤ) → ℝ := fun i p => sSup ((fun u => ‖PX.coeff i p u‖) '' B₁)
  have hd_bddAbove : ∀ i p, BddAbove ((fun u => ‖PX.coeff i p u‖) '' B₁) := by
    intro i p
    obtain ⟨M, _, hM⟩ := hd_bdd i 0
    refine ⟨M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    simpa using hM u hu p
  have hd_nonneg : ∀ i p, 0 ≤ d i p := by
    intro i p
    by_cases hne : B₁.Nonempty
    · obtain ⟨u, hu⟩ := hne
      exact (norm_nonneg _).trans (le_csSup (hd_bddAbove i p) ⟨u, hu, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [d, hne]
  have hd_le_coeff : ∀ i p u, u ∈ B₁ → ‖PX.coeff i p u‖ ≤ d i p :=
    fun i p u hu => le_csSup (hd_bddAbove i p) ⟨u, hu, rfl⟩
  have hd_decay : ∀ (i : PX.ι) (k : ℕ), ∃ M ≥ 0, ∀ p : Fin n → ℤ, d i p * (freqWeight p) ^ k ≤ M := by
    intro i k
    obtain ⟨M, hM0, hM⟩ := hd_bdd i k
    refine ⟨M, hM0, fun p => ?_⟩
    by_cases hne : B₁.Nonempty
    · rw [← le_div_iff₀ (pow_pos (freqWeight_pos p) k)]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [le_div_iff₀ (pow_pos (freqWeight_pos p) k)]
      exact hM u hu p
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [d, hne, hM0]
  -- Define the single von Neumann bounded set `B ⊆ SmoothFun (prodOpens X Y) ℂ`
  let α : PX.ι → (Fin n → ℤ) → ℝ := fun i p => (encWeight i)⁻¹ * (freqWeight p) ^ 2 * d i p
  have hα0 : ∀ i p, 0 ≤ α i p := fun i p =>
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (encWeight_pos i).le) (pow_nonneg (freqWeight_pos p).le 2))
      (hd_nonneg i p)
  let B : Set (SmoothFun (prodOpens X Y) ℂ) :=
    { f | ∃ (i : PX.ι) (p : Fin n → ℤ) (ψ : SmoothFun Y ℂ), ψ ∈ B₂ ∧
        f = (α i p : ℂ) • tensorProd (PX.basis i p) ψ }
  have hB_bdd : IsVonNBounded ℂ B := by
    rw [(withSeminorms_smoothSeminormFamily (prodOpens X Y) ℂ).isVonNBounded_iff_seminorm_bddAbove]
    rintro ⟨KXY, k⟩
    let KX := compactFst KXY
    let KY := compactSnd KXY
    let FK : Finset PX.ι := (PX.locally_finite KX).toFinset
    choose MYj hMYj0 hMYj using fun j => hB₂_seminorms KY j
    let MY : ℝ := ∑ j ∈ Finset.range (k + 1), MYj j
    have hMY0 : 0 ≤ MY := Finset.sum_nonneg fun j _ => hMYj0 j
    have hbi : ∀ i : PX.ι, ∃ Mi ≥ 0, ∀ (p : Fin n → ℤ) (ψ : SmoothFun Y ℂ), ψ ∈ B₂ →
        smoothSeminorm (prodOpens X Y) ℂ KXY k ((α i p : ℂ) • tensorProd (PX.basis i p) ψ) ≤ Mi := by
      intro i
      choose Cb hCb0 hCb using fun j => PX.basis_seminorm_le i j
      let Cmax : ℝ := (Finset.range (k + 1)).sup' ⟨0, by simp⟩ Cb
      have hCmax0 : 0 ≤ Cmax := (hCb0 0).trans (Finset.le_sup' Cb (by simp))
      obtain ⟨Md, hMd0, hMd⟩ := hd_decay i (k + 2)
      refine ⟨(2 : ℝ) ^ k * MY * (encWeight i)⁻¹ * Cmax * Md,
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hMY0)
          (inv_nonneg.mpr (encWeight_pos i).le)) hCmax0) hMd0, fun p ψ hψ => ?_⟩
      rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (hα0 i p)]
      have hqX : (Finset.range (k + 1)).sup (fun j => smoothSeminorm X ℂ KX j) (PX.basis i p) ≤
          Cmax * (freqWeight p) ^ k := by
        refine finset_sup_seminorm_apply_le _ _ _ _
          (mul_nonneg hCmax0 (pow_nonneg (freqWeight_pos p).le k)) fun j hj => ?_
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact (hCb j KX p).1.trans (mul_le_mul (Finset.le_sup' Cb hj)
          (pow_le_pow_right₀ (one_le_freqWeight p) hjk)
          (pow_nonneg (freqWeight_pos p).le j) hCmax0)
      have hqY : (Finset.range (k + 1)).sup (fun j => smoothSeminorm Y ℂ KY j) ψ ≤ MY :=
        finset_sup_seminorm_apply_le _ _ ψ MY hMY0 fun j hj =>
          (hMYj j ψ hψ).trans (Finset.single_le_sum (fun l _ => hMYj0 l) hj)
      calc α i p * smoothSeminorm (prodOpens X Y) ℂ KXY k (tensorProd (PX.basis i p) ψ)
          ≤ α i p * ((2 : ℝ) ^ k * (Cmax * (freqWeight p) ^ k) * MY) :=
            mul_le_mul_of_nonneg_left ((smoothSeminorm_tensorProd_le KXY k (PX.basis i p) ψ).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left hqX (by positivity)) hqY (apply_nonneg _ _)
                (mul_nonneg (by positivity) (mul_nonneg hCmax0 (pow_nonneg (freqWeight_pos p).le k)))))
              (hα0 i p)
        _ = (2 : ℝ) ^ k * MY * (encWeight i)⁻¹ * Cmax * (d i p * (freqWeight p) ^ (k + 2)) := by
            simp only [α]; ring
        _ ≤ (2 : ℝ) ^ k * MY * (encWeight i)⁻¹ * Cmax * Md :=
            mul_le_mul_of_nonneg_left (hMd p)
              (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hMY0)
                (inv_nonneg.mpr (encWeight_pos i).le)) hCmax0)
    choose Mi hMi0 hMi using hbi
    refine ⟨∑ i ∈ FK, Mi i, ?_⟩
    rintro _ ⟨_, ⟨i, p, ψ, hψ, rfl⟩, rfl⟩
    by_cases hi : i ∈ FK
    · exact (hMi i p ψ hψ).trans (Finset.single_le_sum (fun l _ => hMi0 l) hi)
    · have hdisj : ¬ (KX.1 ∩ boxSet (PX.c i) (fun _ => PX.r i)).Nonempty := fun hne =>
        hi ((Set.Finite.mem_toFinset _).mpr hne)
      change smoothSeminorm (prodOpens X Y) ℂ KXY k ((α i p : ℂ) • tensorProd (PX.basis i p) ψ) ≤ _
      rw [map_smul_eq_mul]
      have hqX0 : (Finset.range (k + 1)).sup (fun j => smoothSeminorm X ℂ KX j) (PX.basis i p) = 0 :=
        le_antisymm (finset_sup_seminorm_apply_le _ _ _ 0 le_rfl fun j _ =>
          le_of_eq (PX.basis_seminorm_zero_of_disjoint KX i hdisj j p)) (apply_nonneg _ _)
      have htp0 : smoothSeminorm (prodOpens X Y) ℂ KXY k (tensorProd (PX.basis i p) ψ) = 0 :=
        le_antisymm (by have h := smoothSeminorm_tensorProd_le KXY k (PX.basis i p) ψ; simpa [KX, hqX0] using h)
          (apply_nonneg _ _)
      rw [htp0, mul_zero]
      exact Finset.sum_nonneg fun l _ => hMi0 l
  -- Now apply `hasBasis_nhds_zero_of_basis` on `CompactDist (prodOpens X Y) (adjointableHom A E F)`
  let W : ℝ := (∑' i : PX.ι, encWeight i) * (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) + 1
  have hWpos : 0 < W := by
    have h1 : 0 ≤ ∑' i : PX.ι, encWeight i := tsum_nonneg fun i => (encWeight_pos i).le
    have h2 : 0 ≤ ∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2 := tsum_nonneg fun p => by positivity
    linarith [mul_nonneg h1 h2]
  have hbasisK := ContinuousLinearMap.hasBasis_nhds_zero_of_basis
    (E := SmoothFun (prodOpens X Y) ℂ) (F := adjointableHom A E F) (σ := RingHom.id ℂ)
    (Metric.nhds_basis_ball (x := (0 : adjointableHom A E F)))
  rw [hbasisK.eventually_iff]
  refine ⟨(B, ε / W), ⟨hB_bdd, div_pos hε hWpos⟩, fun K hK u hu ψ hψ => ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  change ‖kernelToOpFun A K u ψ‖ < ε
  obtain ⟨FX, _, _, _, _, hFX, hbound⟩ := kernel_support_and_bound A K
  rw [kernelToOpFun_eq_finset_sum A K u ψ FX hFX]
  have hterm : ∀ (i : PX.ι) (p : Fin n → ℤ),
      ‖(K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)‖ ≤
        encWeight i * (freqWeight p)⁻¹ ^ 2 * (ε / W) := by
    intro i p
    by_cases hd0 : d i p = 0
    · have hc0 : PX.coeff i p u = 0 := norm_le_zero_iff.mp ((hd_le_coeff i p u hu).trans (le_of_eq hd0))
      simp only [hc0, map_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (encWeight_pos i).le (by positivity)) (div_pos hε hWpos).le
    · have hdpos : 0 < d i p := lt_of_le_of_ne (hd_nonneg i p) (Ne.symm hd0)
      have hαpos : 0 < α i p :=
        mul_pos (mul_pos (inv_pos.mpr (encWeight_pos i)) (pow_pos (freqWeight_pos p) 2)) hdpos
      have hmem : ((α i p : ℂ) • tensorProd (PX.basis i p) ψ) ∈ B := ⟨i, p, ψ, hψ, rfl⟩
      have hlt : ‖K ((α i p : ℂ) • tensorProd (PX.basis i p) ψ)‖ < ε / W := by
        simpa [Metric.mem_ball, dist_zero_right] using hK _ hmem
      rw [map_smul] at hlt
      change ‖(α i p : ℂ) • (K (tensorProd (PX.basis i p) ψ)).1‖ < ε / W at hlt
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hαpos.le] at hlt
      have hprod : ‖(K (tensorProd (PX.basis i p) ψ)).1‖ * d i p =
          encWeight i * (freqWeight p)⁻¹ ^ 2 * (α i p * ‖(K (tensorProd (PX.basis i p) ψ)).1‖) := by
        have hwi := (encWeight_pos i).ne'
        have hfw := (freqWeight_pos p).ne'
        simp only [α, inv_pow]; field_simp [hwi, hfw]
      calc ‖(K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)‖
          ≤ ‖(K (tensorProd (PX.basis i p) ψ)).1‖ * ‖PX.coeff i p u‖ :=
            (K (tensorProd (PX.basis i p) ψ)).1.le_opNorm _
        _ ≤ ‖(K (tensorProd (PX.basis i p) ψ)).1‖ * d i p :=
            mul_le_mul_of_nonneg_left (hd_le_coeff i p u hu) (norm_nonneg _)
        _ = encWeight i * (freqWeight p)⁻¹ ^ 2 * (α i p * ‖(K (tensorProd (PX.basis i p) ψ)).1‖) := hprod
        _ ≤ encWeight i * (freqWeight p)⁻¹ ^ 2 * (ε / W) :=
            mul_le_mul_of_nonneg_left hlt.le (mul_nonneg (encWeight_pos i).le (by positivity))
  have hsum_le : ‖∑ i ∈ FX, ∑' p : Fin n → ℤ, (K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)‖ ≤
      (∑' i : PX.ι, encWeight i) * (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (ε / W) := by
    calc _ ≤ ∑ i ∈ FX, ‖∑' p : Fin n → ℤ, (K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ FX, ∑' p : Fin n → ℤ, ‖(K (tensorProd (PX.basis i p) ψ)).1 (PX.coeff i p u)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun p => hbound i u p ψ) ((summable_inv_freqWeight_sq n).mul_left _))
      _ ≤ ∑ i ∈ FX, encWeight i * ((∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (ε / W)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hle := Summable.tsum_le_tsum (fun p => hterm i p)
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hbound i u p ψ)
              ((summable_inv_freqWeight_sq n).mul_left _))
            (((summable_inv_freqWeight_sq n).mul_left (encWeight i)).mul_right (ε / W))
          simpa only [tsum_mul_left, tsum_mul_right, mul_assoc] using hle
      _ = (∑ i ∈ FX, encWeight i) * ((∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (ε / W)) := by
          rw [Finset.sum_mul]
      _ ≤ (∑' i : PX.ι, encWeight i) * ((∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (ε / W)) :=
          mul_le_mul_of_nonneg_right (summable_encWeight.sum_le_tsum FX (fun l _ => (encWeight_pos l).le))
            (mul_nonneg (tsum_nonneg fun p => by positivity) (div_pos hε hWpos).le)
      _ = (∑' i : PX.ι, encWeight i) * (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (ε / W) := by ring
  have hltW : (∑' i : PX.ι, encWeight i) * (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) < W := by simp [W]
  calc _ ≤ (∑' i : PX.ι, encWeight i) * (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (ε / W) := hsum_le
    _ < W * (ε / W) := mul_lt_mul_of_pos_right hltW (div_pos hε hWpos)
    _ = ε := mul_div_cancel₀ ε hWpos.ne'

/-- `opToKernel` as a `ℂ`-linear equivalence inverse to `kernelToOpLinear`. -/
noncomputable def kernelLinearEquiv :
    ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A)) ≃ₗ[ℂ]
    CompactDist (prodOpens X Y) (adjointableHom A E F) where
  toFun := opToKernel A
  invFun := kernelToOp A
  left_inv := kernelToOp_opToKernel A
  right_inv := opToKernel_kernelToOp A
  map_add' T₁ T₂ := by
    have h1 : kernelToOp A (opToKernel A T₁ + opToKernel A T₂) = T₁ + T₂ := by
      change kernelToOpLinear A (opToKernel A T₁ + opToKernel A T₂) = T₁ + T₂
      rw [map_add]
      exact congrArg₂ (· + ·) (kernelToOp_opToKernel A T₁) (kernelToOp_opToKernel A T₂)
    rw [← h1, opToKernel_kernelToOp]
  map_smul' c T := by
    simp only [RingHom.id_apply]
    have h1 : kernelToOp A (c • opToKernel A T) = c • T := by
      change kernelToOpLinear A (c • opToKernel A T) = c • T
      rw [map_smul]
      exact congrArg (c • ·) (kernelToOp_opToKernel A T)
    rw [← h1, opToKernel_kernelToOp]

lemma kernelLinearEquiv_apply
    (T : ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A))) :
    kernelLinearEquiv A T = opToKernel A T := rfl

set_option maxHeartbeats 800000 in
/-- Continuity of `opToKernel : L_A^* → CompactDist (prodOpens X Y) (adjointableHom A E F)`. -/
lemma continuous_opToKernel :
    Continuous (kernelLinearEquiv A (X := X) (Y := Y) (E := E) (F := F)) := by
  let PX := makeCubePOU X
  let PY := makeCubePOU Y
  let _ : Encodable PX.ι := PX.enc
  let _ : Encodable PY.ι := PY.enc
  refine continuous_of_continuousAt_zero (kernelLinearEquiv A).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero]
  have hbasisK := ContinuousLinearMap.hasBasis_nhds_zero_of_basis
    (E := SmoothFun (prodOpens X Y) ℂ) (F := adjointableHom A E F) (σ := RingHom.id ℂ)
    (Metric.nhds_basis_ball (x := (0 : adjointableHom A E F)))
  rw [hbasisK.tendsto_right_iff]
  rintro ⟨B, ε⟩ ⟨hB, hε⟩
  -- Rapid decay of `d i j p q = sSup { ‖prodCoeff PX PY i j p q f‖ | f ∈ B }`
  have hB_seminorms : ∀ (K : CompactIn (prodOpens X Y)) (k : ℕ),
      ∃ M ≥ 0, ∀ f ∈ B, smoothSeminorm (prodOpens X Y) ℂ K k f ≤ M := by
    intro K k
    obtain ⟨M, hM⟩ := ((withSeminorms_smoothSeminormFamily (prodOpens X Y) ℂ).isVonNBounded_iff_seminorm_bddAbove).mp hB (K, k)
    exact ⟨max M 0, le_max_right _ _, fun f hf => (hM ⟨f, hf, rfl⟩).trans (le_max_left _ _)⟩
  have hd_bdd : ∀ (i : PX.ι) (j : PY.ι) (N : ℕ), ∃ M ≥ 0,
      ∀ (f : SmoothFun (prodOpens X Y) ℂ) (_ : f ∈ B) (p q : Fin n → ℤ),
        ‖prodCoeff PX PY i j p q f‖ * (freqWeight p * freqWeight q) ^ N ≤ M := by
    intro i j N
    obtain ⟨Cc, hCc0, hCc⟩ := prodCoeff_decay PX PY i j N
    choose Ml hMl0 hMl using fun l => hB_seminorms (prodBoxCompact PX PY i j) l
    let Mmax : ℝ := ∑ l ∈ Finset.range ((n + n) * N + 1), Ml l
    have hMmax0 : 0 ≤ Mmax := Finset.sum_nonneg fun l _ => hMl0 l
    refine ⟨Cc * Mmax, mul_nonneg hCc0 hMmax0, fun f hf p q => ?_⟩
    have hsup : (Finset.range ((n + n) * N + 1)).sup
        (fun l => smoothSeminorm (prodOpens X Y) ℂ (prodBoxCompact PX PY i j) l) f ≤ Mmax :=
      finset_sup_seminorm_apply_le _ _ f Mmax hMmax0 fun l hl =>
        (hMl l f hf).trans (Finset.single_le_sum (fun r _ => hMl0 r) hl)
    exact (hCc f p q).trans (mul_le_mul_of_nonneg_left hsup hCc0)
  let d : PX.ι → PY.ι → (Fin n → ℤ) → (Fin n → ℤ) → ℝ :=
    fun i j p q => sSup ((fun f => ‖prodCoeff PX PY i j p q f‖) '' B)
  have hd_bddAbove : ∀ i j p q, BddAbove ((fun f => ‖prodCoeff PX PY i j p q f‖) '' B) := by
    intro i j p q
    obtain ⟨M, _, hM⟩ := hd_bdd i j 0
    refine ⟨M, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    simpa using hM f hf p q
  have hd0 : ∀ i j p q, 0 ≤ d i j p q := by
    intro i j p q
    by_cases hne : B.Nonempty
    · obtain ⟨f, hf⟩ := hne
      exact (norm_nonneg _).trans (le_csSup (hd_bddAbove i j p q) ⟨f, hf, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [d, hne]
  have hd_le_coeff : ∀ i j p q f, f ∈ B → ‖prodCoeff PX PY i j p q f‖ ≤ d i j p q :=
    fun i j p q f hf => le_csSup (hd_bddAbove i j p q) ⟨f, hf, rfl⟩
  let D : PX.ι → PY.ι → (Fin n → ℤ) → (Fin n → ℤ) → ℝ := fun i j p q =>
    (encWeight i)⁻¹ * (encWeight j)⁻¹ * (freqWeight p) ^ 2 * (freqWeight q) ^ 2 * d i j p q
  have hD0 : ∀ i j p q, 0 ≤ D i j p q := fun i j p q =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (encWeight_pos i).le)
      (inv_nonneg.mpr (encWeight_pos j).le)) (pow_nonneg (freqWeight_pos p).le 2))
      (pow_nonneg (freqWeight_pos q).le 2)) (hd0 i j p q)
  have hD_dec : ∀ (i : PX.ι) (j : PY.ι) (N : ℕ), ∃ M ≥ 0, ∀ (p q : Fin n → ℤ),
      D i j p q * (freqWeight p * freqWeight q) ^ N ≤ M := by
    intro i j N
    obtain ⟨M, hM0, hM⟩ := hd_bdd i j (N + 2)
    refine ⟨(encWeight i)⁻¹ * (encWeight j)⁻¹ * M,
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (encWeight_pos i).le)
        (inv_nonneg.mpr (encWeight_pos j).le)) hM0, fun p q => ?_⟩
    have hd_N2 : d i j p q * (freqWeight p * freqWeight q) ^ (N + 2) ≤ M := by
      by_cases hne : B.Nonempty
      · have hpos : 0 < (freqWeight p * freqWeight q) ^ (N + 2) :=
          pow_pos (mul_pos (freqWeight_pos p) (freqWeight_pos q)) (N + 2)
        rw [← le_div_iff₀ hpos]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨f, hf, rfl⟩
        rw [le_div_iff₀ hpos]
        exact hM f hf p q
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        simp [d, hne, hM0]
    have heq : D i j p q * (freqWeight p * freqWeight q) ^ N =
        (encWeight i)⁻¹ * (encWeight j)⁻¹ * (d i j p q * (freqWeight p * freqWeight q) ^ (N + 2)) := by
      simp only [D, mul_pow]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hd_N2
      (mul_nonneg (inv_nonneg.mpr (encWeight_pos i).le) (inv_nonneg.mpr (encWeight_pos j).le))
  -- Apply rapid-decay factorization!
  obtain ⟨a, b, ha0, hb0, ha_dec, hb_dec, hD_le⟩ := rapid_decay_factorization D hD0 hD_dec
  -- Construct von Neumann bounded sets `B_X ⊆ SmoothFun X E` and `B_Y ⊆ SmoothFun Y ℂ`
  let BX : Set (SmoothFun X E) :=
    { u | ∃ (i : PX.ι) (p : Fin n → ℤ) (e : E), ‖e‖ ≤ 1 ∧ u = pureTensor X ((a i p : ℂ) • PX.basis i p) e }
  let BY : Set (SmoothFun Y ℂ) :=
    { ψ | ∃ (j : PY.ι) (q : Fin n → ℤ), ψ = (b j q : ℂ) • PY.basis j q }
  have hBX_bdd : IsVonNBounded ℂ BX := by
    rw [(withSeminorms_smoothSeminormFamily X E).isVonNBounded_iff_seminorm_bddAbove]
    rintro ⟨K, k⟩
    let FK : Finset PX.ι := (PX.locally_finite K).toFinset
    have hbi : ∀ i : PX.ι, ∃ Mi ≥ 0, ∀ (p : Fin n → ℤ) (e : E), ‖e‖ ≤ 1 →
        smoothSeminorm X E K k (pureTensor X ((a i p : ℂ) • PX.basis i p) e) ≤ Mi := by
      intro i
      obtain ⟨Cb, hCb0, hCb⟩ := PX.basis_seminorm_le i k
      obtain ⟨Ma, hMa0, hMa⟩ := ha_dec i k
      refine ⟨Cb * Ma, mul_nonneg hCb0 hMa0, fun p e he => ?_⟩
      calc smoothSeminorm X E K k (pureTensor X ((a i p : ℂ) • PX.basis i p) e)
          ≤ smoothSeminorm X ℂ K k ((a i p : ℂ) • PX.basis i p) * ‖e‖ :=
            smoothSeminorm_pureTensor_le K k _ e
        _ ≤ smoothSeminorm X ℂ K k ((a i p : ℂ) • PX.basis i p) * 1 :=
            mul_le_mul_of_nonneg_left he (apply_nonneg _ _)
        _ = a i p * smoothSeminorm X ℂ K k (PX.basis i p) := by
            rw [mul_one, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (ha0 i p)]
        _ ≤ a i p * (Cb * (freqWeight p) ^ k) := mul_le_mul_of_nonneg_left (hCb K p).1 (ha0 i p)
        _ = Cb * (a i p * (freqWeight p) ^ k) := by ring
        _ ≤ Cb * Ma := mul_le_mul_of_nonneg_left (hMa p) hCb0
    choose Mi hMi0 hMi using hbi
    refine ⟨∑ i ∈ FK, Mi i, ?_⟩
    rintro _ ⟨_, ⟨i, p, e, he, rfl⟩, rfl⟩
    by_cases hi : i ∈ FK
    · exact (hMi i p e he).trans (Finset.single_le_sum (fun l _ => hMi0 l) hi)
    · have hdisj : ¬ (K.1 ∩ boxSet (PX.c i) (fun _ => PX.r i)).Nonempty := fun hne =>
        hi ((Set.Finite.mem_toFinset _).mpr hne)
      change smoothSeminorm X E K k (pureTensor X ((a i p : ℂ) • PX.basis i p) e) ≤ _
      have h0 : smoothSeminorm X E K k (pureTensor X ((a i p : ℂ) • PX.basis i p) e) ≤ 0 := by
        calc _ ≤ smoothSeminorm X ℂ K k ((a i p : ℂ) • PX.basis i p) * ‖e‖ :=
              smoothSeminorm_pureTensor_le K k _ e
          _ = 0 := by
              rw [map_smul_eq_mul, PX.basis_seminorm_zero_of_disjoint K i hdisj k p, mul_zero, zero_mul]
      exact h0.trans (Finset.sum_nonneg fun l _ => hMi0 l)
  have hBY_bdd : IsVonNBounded ℂ BY := by
    rw [(withSeminorms_smoothSeminormFamily Y ℂ).isVonNBounded_iff_seminorm_bddAbove]
    rintro ⟨K, k⟩
    let FK : Finset PY.ι := (PY.locally_finite K).toFinset
    have hbj : ∀ j : PY.ι, ∃ Mj ≥ 0, ∀ q : Fin n → ℤ,
        smoothSeminorm Y ℂ K k ((b j q : ℂ) • PY.basis j q) ≤ Mj := by
      intro j
      obtain ⟨Cb, hCb0, hCb⟩ := PY.basis_seminorm_le j k
      obtain ⟨Mb, hMb0, hMb⟩ := hb_dec j k
      refine ⟨Cb * Mb, mul_nonneg hCb0 hMb0, fun q => ?_⟩
      rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (hb0 j q)]
      calc b j q * smoothSeminorm Y ℂ K k (PY.basis j q)
          ≤ b j q * (Cb * (freqWeight q) ^ k) := mul_le_mul_of_nonneg_left (hCb K q).1 (hb0 j q)
        _ = Cb * (b j q * (freqWeight q) ^ k) := by ring
        _ ≤ Cb * Mb := mul_le_mul_of_nonneg_left (hMb q) hCb0
    choose Mj hMj0 hMj using hbj
    refine ⟨∑ j ∈ FK, Mj j, ?_⟩
    rintro _ ⟨_, ⟨j, q, rfl⟩, rfl⟩
    by_cases hj : j ∈ FK
    · exact (hMj j q).trans (Finset.single_le_sum (fun l _ => hMj0 l) hj)
    · have hdisj : ¬ (K.1 ∩ boxSet (PY.c j) (fun _ => PY.r j)).Nonempty := fun hne =>
        hj ((Set.Finite.mem_toFinset _).mpr hne)
      change smoothSeminorm Y ℂ K k ((b j q : ℂ) • PY.basis j q) ≤ _
      rw [map_smul_eq_mul, PY.basis_seminorm_zero_of_disjoint K j hdisj k q, mul_zero]
      exact Finset.sum_nonneg fun l _ => hMj0 l
  -- Pull back the neighborhood of `0` in `L_A^*` using `BX, BY, ε / W`
  let W : ℝ := (∑' i : PX.ι, encWeight i) * (∑' j : PY.ι, encWeight j) *
      (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (∑' q : Fin n → ℤ, (freqWeight q)⁻¹ ^ 2) + 1
  have hWpos : 0 < W := by
    have h1 : 0 ≤ ∑' i : PX.ι, encWeight i := tsum_nonneg fun i => (encWeight_pos i).le
    have h2 : 0 ≤ ∑' j : PY.ι, encWeight j := tsum_nonneg fun j => (encWeight_pos j).le
    have h3 : 0 ≤ ∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2 := tsum_nonneg fun p => by positivity
    have h4 : 0 ≤ ∑' q : Fin n → ℤ, (freqWeight q)⁻¹ ^ 2 := tsum_nonneg fun q => by positivity
    linarith [mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4]
  have hbasisY := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := SmoothFun Y ℂ) (F := F)
    (σ := RingHom.id ℂ) (Metric.nhds_basis_ball (x := (0 : F)))
  have hbasisXY := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (E := SmoothFun X E)
    (F := CompactDist Y F) (σ := RingHom.id ℂ) hbasisY
  rw [nhds_induced, Submodule.coe_zero, (hbasisXY.comap Subtype.val).eventually_iff]
  refine ⟨(BX, (BY, ε / W)), ⟨hBX_bdd, hBY_bdd, div_pos hε hWpos⟩, fun T hT f hf => ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  change ‖opToKernelFun A T f‖ < ε
  obtain ⟨FX, FY, _, _, _, hF, hbound⟩ := opToKernel_support_and_bound A T
  rw [opToKernelFun_eq_finset_sum A T f FX FY hF]
  have hS2_summ : Summable (fun pq : (Fin n → ℤ) × (Fin n → ℤ) =>
      (freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) :=
    (summable_inv_freqWeight_sq n).mul_of_nonneg (summable_inv_freqWeight_sq n)
      (fun _ => by positivity) (fun _ => by positivity)
  have hslice_le : ∀ (i : PX.ι) (j : PY.ι) (p q : Fin n → ℤ),
      a i p * b j q * ‖opSlice A T (PX.basis i p) (PY.basis j q)‖ ≤ ε / W := by
    intro i j p q
    have hab0 : 0 ≤ a i p * b j q := mul_nonneg (ha0 i p) (hb0 j q)
    by_cases hab : a i p * b j q = 0
    · rw [hab, zero_mul]; exact (div_pos hε hWpos).le
    · have hab_pos : 0 < a i p * b j q := lt_of_le_of_ne hab0 (Ne.symm hab)
      rw [← le_div_iff₀' hab_pos]
      change ‖(opSlice A T (PX.basis i p) (PY.basis j q)).1‖ ≤ (ε / W) / (a i p * b j q)
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (div_pos hε hWpos).le hab_pos.le) fun e => ?_
      by_cases he0 : e = 0
      · simp [he0]
      · have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he0
        let e' : E := (‖e‖⁻¹ : ℂ) • e
        have he'_norm : ‖e'‖ ≤ 1 := by
          simp only [e', norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hepos.le]
          rw [inv_mul_cancel₀ hepos.ne']
        have hu_mem : pureTensor X ((a i p : ℂ) • PX.basis i p) e' ∈ BX := ⟨i, p, e', he'_norm, rfl⟩
        have hψ_mem : ((b j q : ℂ) • PY.basis j q) ∈ BY := ⟨j, q, rfl⟩
        have hlt : ‖(T.1 (pureTensor X ((a i p : ℂ) • PX.basis i p) e')) ((b j q : ℂ) • PY.basis j q)‖ < ε / W := by
          simpa [Metric.mem_ball, dist_zero_right] using hT _ hu_mem _ hψ_mem
        have hpt_eq : pureTensor X ((a i p : ℂ) • PX.basis i p) e' =
            ((a i p : ℂ) * (‖e‖⁻¹ : ℂ)) • pureTensor X (PX.basis i p) e := by
          apply SmoothFun.ext; intro x
          simp only [pureTensor, e']
          change ((a i p : ℂ) * (PX.basis i p).toFun x) • ((‖e‖⁻¹ : ℂ) • e) =
            ((a i p : ℂ) * (‖e‖⁻¹ : ℂ)) • ((PX.basis i p).toFun x • e)
          rw [smul_smul, smul_smul]; congr 1; ring
        rw [hpt_eq, map_smul (T.1), smul_apply, map_smul, norm_smul, norm_smul] at hlt
        simp only [norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (ha0 i p),
          Real.norm_of_nonneg (hb0 j q), Real.norm_of_nonneg hepos.le] at hlt
        change ‖(T.1 (pureTensor X (PX.basis i p) e)) (PY.basis j q)‖ ≤ (ε / W) / (a i p * b j q) * ‖e‖
        have hrew : a i p * ‖e‖⁻¹ * (b j q * ‖(T.1 (pureTensor X (PX.basis i p) e)) (PY.basis j q)‖) =
            (a i p * b j q) * ‖(T.1 (pureTensor X (PX.basis i p) e)) (PY.basis j q)‖ / ‖e‖ := by
          rw [div_eq_mul_inv]; ring
        rw [hrew, div_lt_iff₀ hepos] at hlt
        rw [div_mul_eq_mul_div, le_div_iff₀ hab_pos]
        linarith
  have hterm : ∀ (i : PX.ι) (j : PY.ι) (pq : (Fin n → ℤ) × (Fin n → ℤ)),
      ‖prodCoeff PX PY i j pq.1 pq.2 f • opSlice A T (PX.basis i pq.1) (PY.basis j pq.2)‖ ≤
        encWeight i * encWeight j * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) * (ε / W) := by
    intro i j pq
    change ‖prodCoeff PX PY i j pq.1 pq.2 f • (opSlice A T (PX.basis i pq.1) (PY.basis j pq.2)).1‖ ≤ _
    rw [norm_smul]
    have hd_bound : d i j pq.1 pq.2 ≤
        encWeight i * encWeight j * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) *
          (a i pq.1 * b j pq.2) := by
      have hrew : d i j pq.1 pq.2 =
          encWeight i * encWeight j * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) *
            D i j pq.1 pq.2 := by
        have hwi := (encWeight_pos i).ne'
        have hwj := (encWeight_pos j).ne'
        have hfp := (freqWeight_pos pq.1).ne'
        have hfq := (freqWeight_pos pq.2).ne'
        simp only [D, inv_pow]; field_simp [hwi, hwj, hfp, hfq]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hD_le i j pq.1 pq.2)
        (mul_nonneg (mul_nonneg (encWeight_pos i).le (encWeight_pos j).le) (by positivity))
    calc ‖prodCoeff PX PY i j pq.1 pq.2 f‖ * ‖opSlice A T (PX.basis i pq.1) (PY.basis j pq.2)‖
        ≤ d i j pq.1 pq.2 * ‖opSlice A T (PX.basis i pq.1) (PY.basis j pq.2)‖ :=
          mul_le_mul_of_nonneg_right (hd_le_coeff i j pq.1 pq.2 f hf) (norm_nonneg _)
      _ ≤ (encWeight i * encWeight j * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) *
            (a i pq.1 * b j pq.2)) * ‖opSlice A T (PX.basis i pq.1) (PY.basis j pq.2)‖ :=
          mul_le_mul_of_nonneg_right hd_bound (norm_nonneg _)
      _ = encWeight i * encWeight j * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) *
            (a i pq.1 * b j pq.2 * ‖opSlice A T (PX.basis i pq.1) (PY.basis j pq.2)‖) := by ring
      _ ≤ encWeight i * encWeight j * ((freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) * (ε / W) :=
          mul_le_mul_of_nonneg_left (hslice_le i j pq.1 pq.2)
            (mul_nonneg (mul_nonneg (encWeight_pos i).le (encWeight_pos j).le) (by positivity))
  have hS2_eq : (∑' pq : (Fin n → ℤ) × (Fin n → ℤ), (freqWeight pq.1)⁻¹ ^ 2 * (freqWeight pq.2)⁻¹ ^ 2) =
      (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (∑' q : Fin n → ℤ, (freqWeight q)⁻¹ ^ 2) := by
    rw [hS2_summ.tsum_prod]
    simp only [tsum_mul_left, tsum_mul_right]
  have hsum_le : ‖∑ ij ∈ FX ×ˢ FY, ∑' pq : (Fin n → ℤ) × (Fin n → ℤ),
        prodCoeff PX PY ij.1 ij.2 pq.1 pq.2 f • opSlice A T (PX.basis ij.1 pq.1) (PY.basis ij.2 pq.2)‖ ≤
      (∑' i : PX.ι, encWeight i) * (∑' j : PY.ι, encWeight j) *
        (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (∑' q : Fin n → ℤ, (freqWeight q)⁻¹ ^ 2) * (ε / W) := by
    calc _ ≤ ∑ ij ∈ FX ×ˢ FY, ‖∑' pq : (Fin n → ℤ) × (Fin n → ℤ),
          prodCoeff PX PY ij.1 ij.2 pq.1 pq.2 f • opSlice A T (PX.basis ij.1 pq.1) (PY.basis ij.2 pq.2)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ij ∈ FX ×ˢ FY, ∑' pq : (Fin n → ℤ) × (Fin n → ℤ),
          ‖prodCoeff PX PY ij.1 ij.2 pq.1 pq.2 f • opSlice A T (PX.basis ij.1 pq.1) (PY.basis ij.2 pq.2)‖ := by
          refine Finset.sum_le_sum fun ij _ => ?_
          exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun pq => hbound ij.1 ij.2 f pq) (hS2_summ.mul_left _))
      _ ≤ ∑ ij ∈ FX ×ˢ FY,
          (encWeight ij.1 * encWeight ij.2) *
            ((∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (∑' q : Fin n → ℤ, (freqWeight q)⁻¹ ^ 2) * (ε / W)) := by
          refine Finset.sum_le_sum fun ij _ => ?_
          have hle := Summable.tsum_le_tsum (fun pq => hterm ij.1 ij.2 pq)
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun pq => hbound ij.1 ij.2 f pq)
              (hS2_summ.mul_left _))
            ((hS2_summ.mul_left (encWeight ij.1 * encWeight ij.2)).mul_right (ε / W))
          rw [tsum_mul_right, tsum_mul_left, hS2_eq] at hle
          simpa only [mul_assoc] using hle
      _ = ((∑ i ∈ FX, encWeight i) * (∑ j ∈ FY, encWeight j)) *
            ((∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (∑' q : Fin n → ℤ, (freqWeight q)⁻¹ ^ 2) * (ε / W)) := by
          rw [← Finset.sum_mul, Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ ≤ ((∑' i : PX.ι, encWeight i) * (∑' j : PY.ι, encWeight j)) *
            ((∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (∑' q : Fin n → ℤ, (freqWeight q)⁻¹ ^ 2) * (ε / W)) := by
          refine mul_le_mul_of_nonneg_right ?_ ?_
          · exact mul_le_mul
              (summable_encWeight.sum_le_tsum FX (fun i _ => (encWeight_pos i).le))
              (summable_encWeight.sum_le_tsum FY (fun j _ => (encWeight_pos j).le))
              (Finset.sum_nonneg fun j _ => (encWeight_pos j).le)
              (tsum_nonneg fun i => (encWeight_pos i).le)
          · exact mul_nonneg (mul_nonneg (tsum_nonneg fun _ => by positivity)
              (tsum_nonneg fun _ => by positivity)) (div_pos hε hWpos).le
      _ = (∑' i : PX.ι, encWeight i) * (∑' j : PY.ι, encWeight j) *
            (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (∑' q : Fin n → ℤ, (freqWeight q)⁻¹ ^ 2) * (ε / W) := by
          ring
  have hltW : (∑' i : PX.ι, encWeight i) * (∑' j : PY.ι, encWeight j) *
      (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (∑' q : Fin n → ℤ, (freqWeight q)⁻¹ ^ 2) < W := by
    simp [W]
  calc _ ≤ (∑' i : PX.ι, encWeight i) * (∑' j : PY.ι, encWeight j) *
          (∑' p : Fin n → ℤ, (freqWeight p)⁻¹ ^ 2) * (∑' q : Fin n → ℤ, (freqWeight q)⁻¹ ^ 2) * (ε / W) := hsum_le
    _ < W * (ε / W) := mul_lt_mul_of_pos_right hltW (div_pos hε hWpos)
    _ = ε := mul_div_cancel₀ ε hWpos.ne'

/-- The topological linear isomorphism `L_A^*(C^∞(X, E), ℰ'(Y, F)) ≃L[ℂ] ℰ'(X × Y, Hom_A^*(E, F))`. -/
noncomputable def kernelContinuousLinearEquiv :
    ↥(adjointableOpSubmodule A X Y E F
      (canonicalPairing A X E) (canonicalPairing A Y F)
      (isCanonicalPairing_canonicalPairing A) (isCanonicalPairing_canonicalPairing A)) ≃L[ℂ]
    CompactDist (prodOpens X Y) (adjointableHom A E F) where
  toLinearEquiv := kernelLinearEquiv A
  continuous_toFun := continuous_opToKernel A
  continuous_invFun := continuous_kernelToOp A

theorem main_proof :
    ∀ (n : ℕ) (X Y : TopologicalSpace.Opens (Fin n → ℝ))
      (A E F : Type)
      [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [SMul A E] [CStarModule A E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [SMul A F] [CStarModule A F],
    ∃ (P_X : SmoothFun X E → CompactDist X E → A)
      (P_Y : SmoothFun Y F → CompactDist Y F → A)
      (hPX : IsCanonicalPairing A X E P_X)
      (hPY : IsCanonicalPairing A Y F P_Y),
      ∃ Φ : ↥(adjointableOpSubmodule A X Y E F P_X P_Y hPX hPY) ≃L[ℂ]
            CompactDist (prodOpens X Y) (adjointableHom A E F),
        ∀ (K : CompactDist (prodOpens X Y) (adjointableHom A E F))
          (φ : SmoothFun X ℂ) (ψ : SmoothFun Y ℂ) (e : E),
          ((Φ.symm K).1 (pureTensor X φ e)) ψ = (K (tensorProd φ ψ)).1 e := by
  intro n X Y A E F _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨canonicalPairing A X E, canonicalPairing A Y F,
    isCanonicalPairing_canonicalPairing A, isCanonicalPairing_canonicalPairing A,
    kernelContinuousLinearEquiv A, fun K φ ψ e => ?_⟩
  exact kernelToOpCLM_pureTensor A K φ ψ e

end ContinuityAndMain

end OMA.S_mo_18566.Proof

theorem OMA.solution : type_of% @OMA.S_mo_18566.main :=
  OMA.S_mo_18566.Proof.main_proof
