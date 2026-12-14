import OMAStatements.S_mo_171802

open OMA.S_mo_171802
open Filter TopologicalSpace Set Function
open scoped Topology ENNReal BigOperators

namespace OMA.P_mo_171802

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [SeparableSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

lemma equi (A : ℕ → X →L[𝕜] Y) (h : ∃ C : ℝ, ∀ n, ‖A n‖ ≤ C) :
    Equicontinuous (fun n x ↦ A n x) :=
  (NormedSpace.equicontinuous_TFAE A).out 5 1 |>.mp h

lemma uniform_compact (A : ℕ → X →L[𝕜] Y) (T : X →L[𝕜] Y)
    (hb : ∃ C : ℝ, ∀ n, ‖A n‖ ≤ C)
    (h : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (T x)))
    (K : Set X) (hk : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ A n x) T atTop K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  rw [tendstoUniformlyOn_iff_restrict]
  have he := (equicontinuous_restrict_iff (fun n x ↦ A n x)).mpr
    ((equi A hb).equicontinuousOn K)
  exact UniformFun.tendsto_iff_tendstoUniformly.mp ((he.tendsto_uniformFun_iff_pi atTop (fun x : K ↦ T x)).mpr
    (tendsto_pi_nhds.mpr (fun x ↦ h x)))

lemma sep_range (T : X →L[𝕜] Y) (h : Approximable T) : IsSeparable (Set.range T) := by
  obtain ⟨C, A, hf, hb, ht⟩ := h
  have hs (n : ℕ) : IsSeparable (Set.range (A n)) := by
    obtain ⟨s, hs, he⟩ := Submodule.fg_def.mp ((Submodule.fg_iff_finiteDimensional _).mpr (hf n))
    change IsSeparable (↑(A n).toLinearMap.range : Set Y)
    rw [← he]
    exact hs.isSeparable.span
  apply (IsSeparable.iUnion hs).closure.mono
  rintro _ ⟨x, rfl⟩
  exact mem_closure_of_tendsto (ht x) (Eventually.of_forall fun n ↦ mem_iUnion.mpr ⟨n, mem_range_self x⟩)

lemma from_bap (T : X →L[𝕜] Y) (hB : BoundedApproximation 𝕜 Y)
    (hs : IsSeparable (Set.range T)) : Approximable T := by
  classical
  letI := hs.separableSpace
  haveI : Nonempty (Set.range T) := ⟨⟨T 0, mem_range_self 0⟩⟩
  let d := denseSeq (Set.range T)
  obtain ⟨C, hC, hB⟩ := hB
  have hex (n : ℕ) := hB ((fun i ↦ (d i : Y)) '' (↑(Finset.range (n+1)) : Set ℕ))
    ((Finset.range (n+1)).finite_toSet.image _).isCompact (1 / ((n : ℝ)+1)) (by positivity)
  choose B hfin hnorm happ using hex
  have hh (i : ℕ) : Tendsto (fun n ↦ B n (d i : Y)) atTop (𝓝 (d i : Y)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop i, (Metric.tendsto_nhds.mp ht) ε hε] with n hn hn'
    have ha := happ n (d i) (mem_image_of_mem _ (by simpa using Nat.lt_succ_of_le hn))
    rw [dist_eq_norm]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn'
    exact ha.trans_lt hn'
  have hclosed := (equi B ⟨C, hnorm⟩).isClosed_setOfPred_tendsto
    (continuous_id : Continuous (id : Y → Y)) (l := atTop)
  have hd : ∀ y : Set.range T, (y : Y) ∈ closure (Set.range (fun i ↦ (d i : Y))) := by
    intro y
    have hy := (denseRange_denseSeq (Set.range T)) y
    exact closure_mono (by rintro _ ⟨a, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩)
      (image_closure_subset_closure_image continuous_subtype_val ⟨y, hy, rfl⟩)
  refine ⟨C * ‖T‖, fun n ↦ (B n).comp T, ?_, ?_, ?_⟩
  · intro n
    letI := hfin n
    exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  · intro n
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hnorm n) (norm_nonneg _))
  · intro x
    exact hclosed.closure_subset_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hh i) (hd ⟨T x, mem_range_self x⟩)

lemma id_bap (h : Approximable (ContinuousLinearMap.id 𝕜 X)) :
    SeparableSpace X ∧ BoundedApproximation 𝕜 X := by
  have hs := sep_range _ h
  have hu : Set.range (ContinuousLinearMap.id 𝕜 X) = univ := by simp
  rw [hu, isSeparable_univ_iff] at hs
  obtain ⟨C, A, hf, hb, ht⟩ := h
  refine ⟨hs, C, (norm_nonneg (A 0)).trans (hb 0), ?_⟩
  intro K hk ε hε
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp
    (uniform_compact A _ ⟨C, hb⟩ ht K hk)) ε hε).exists
  exact ⟨A n, hf n, hb n, fun y hy ↦ by simpa [dist_eq_norm, norm_sub_rev] using (hn y hy).le⟩

lemma comp_left (T : X →L[𝕜] Y) (h : Approximable (ContinuousLinearMap.id 𝕜 X)) :
    Approximable T := by
  obtain ⟨C, A, hf, hb, ht⟩ := h
  refine ⟨‖T‖ * C, fun n ↦ T.comp (A n), ?_, ?_, ?_⟩
  · intro n
    letI := hf n
    rw [show (T.comp (A n)).toLinearMap.range = ((A n).toLinearMap.range).map T.toLinearMap from LinearMap.range_comp _ _]
    infer_instance
  · intro n
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
  · intro x
    exact T.continuous.continuousAt.tendsto.comp (ht x)

lemma lp_id : Approximable (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  classical
  let A (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    ∑ i ∈ Finset.range n, (lp.singleContinuousLinearMap ℝ _ 1 i).comp (lp.evalCLM ℝ _ 1 i)
  have ha (n) (x : lp (fun _ : ℕ ↦ ℝ) 1) : A n x = ∑ i ∈ Finset.range n, lp.single 1 i (x i) := by
    simp [A, ContinuousLinearMap.sum_apply, lp.evalCLM, lp.evalₗ]
    rfl
  refine ⟨1, A, ?_, ?_, ?_⟩
  · intro n
    let s : Set (lp (fun _ : ℕ ↦ ℝ) 1) := (fun i ↦ lp.single 1 i (1 : ℝ)) '' (↑(Finset.range n) : Set ℕ)
    letI : FiniteDimensional ℝ (Submodule.span ℝ s) := FiniteDimensional.span_of_finite ℝ ((Finset.range n).finite_toSet.image _)
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ s)
    rintro _ ⟨x, rfl⟩
    change A n x ∈ _
    rw [ha]
    apply Submodule.sum_mem
    intro i hi
    rw [← mul_one (x i), ← smul_eq_mul, lp.single_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hi))
  · intro n
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    rw [ha, one_mul]
    have h := lp.norm_sum_single (p := 1) (by simp) (fun i ↦ x i) (Finset.range n)
    have hh := lp.sum_rpow_le_norm_rpow (p := 1) (by simp) x (Finset.range n)
    simp at h hh
    linarith
  · intro x
    simpa only [ha, ContinuousLinearMap.id_apply] using (lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ⊤) x).tendsto_sum_nat

lemma lp_nonsep : ¬ SeparableSpace (lp (fun _ : ℝ ↦ ℝ) 1) := by
  classical
  intro h
  let d : ℝ → lp (fun _ : ℝ ↦ ℝ) 1 := fun i ↦ lp.single 1 i 1
  have hd {i j : ℝ} (hij : i ≠ j) : 1 ≤ dist (d i) (d j) := by
    rw [dist_eq_norm]
    have h := lp.norm_apply_le_norm (by simp : (1 : ℝ≥0∞) ≠ 0) (d i - d j) i
    simpa [d, lp.coeFn_sub, lp.single_apply_self, Pi.single_eq_of_ne hij] using h
  have hdis : Pairwise (Disjoint on fun i ↦ Metric.ball (d i) (1/2)) := by
    intro i j hij
    change Disjoint (Metric.ball (d i) (1/2)) (Metric.ball (d j) (1/2))
    rw [Set.disjoint_left]
    intro x hx hy
    have hh := dist_triangle (d i) x (d j)
    rw [Metric.mem_ball, dist_comm x] at hx
    rw [Metric.mem_ball] at hy
    linarith [hd hij]
  have hc : Countable ℝ := hdis.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.2 (by norm_num))
  exact not_countable hc

end OMA.P_mo_171802

open OMA.P_mo_171802

theorem OMA.solution : type_of% @OMA.S_mo_171802.main := by
  refine ⟨?_, ?_, lp_nonsep, ?_⟩
  · intro 𝕜 _ _ X Y _ _ _ _ _ _
    refine ⟨?_, fun hB T ↦ ⟨sep_range T, from_bap T hB⟩⟩
    intro A T
    constructor
    · intro h
      have hb := banach_steinhaus (g := A) fun x ↦ by
        obtain ⟨C, hc⟩ := (Metric.isBounded_range_of_tendsto _ (h x)).exists_norm_le
        exact ⟨C, fun n ↦ hc _ (mem_range_self n)⟩
      exact ⟨hb, uniform_compact A T hb h⟩
    · rintro ⟨hb, hu⟩ x
      exact (hu {x} isCompact_singleton).tendsto_at (mem_singleton x)
  · intro 𝕜 _ _ E _ _ _
    constructor <;> constructor
    · intro h
      exact id_bap (h E (ContinuousLinearMap.id 𝕜 E))
    · rintro ⟨hs, hb⟩ F _ _ _ T
      exact comp_left T (from_bap _ hb (isSeparable_range (ContinuousLinearMap.id 𝕜 E).continuous))
    · intro h
      exact id_bap (h E (ContinuousLinearMap.id 𝕜 E))
    · rintro ⟨hs, hb⟩ F _ _ _ T
      exact from_bap T hb (IsSeparable.of_separableSpace _)
  · intro T
    obtain ⟨hs, hb⟩ := id_bap lp_id
    exact from_bap T hb (IsSeparable.of_separableSpace _)
