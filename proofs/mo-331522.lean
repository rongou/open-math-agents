/-
SPDX-License-Identifier: Apache-2.0
Formal statement by jeremyfo (upstream commit 3c1f0d4246795d50ccfda707addedce064638a92).
Proof from @StartupBros (PR #182112, commit f5fc5e77fe8c23157fcb8cc236ba07edda584d03).
Source: https://github.com/lefttosolve2/open-math-agents/blob/f5fc5e77fe8c23157fcb8cc236ba07edda584d03/proofs/mo-331522.lean
Changes: added source attribution and normalized line endings, and resolved Lean linter and deprecation warnings.
-/

import OMAStatements.S_mo_331522

open OMA.S_mo_331522
open MeasureTheory

private instance finMu : IsFiniteMeasure μ := by unfold μ; infer_instance

private structure Ptn where
  k : ℝ → ℕ
  hk : Measurable k

private instance partPre : Preorder Ptn where
  le a b := ∀ s t, b.k s = b.k t → a.k s = a.k t
  le_refl a := fun _ _ h => h
  le_trans a b c hab hbc := fun s t h => hab s t (hbc s t h)

private lemma pair_meas (a b : Ptn) : Measurable (fun t => Nat.pair (a.k t) (b.k t)) := by
  exact (measurable_of_countable (fun p : ℕ × ℕ => Nat.pair p.1 p.2)).comp (a.hk.prodMk b.hk)

private instance partDir : IsDirected Ptn (· ≤ ·) where
  directed a b := ⟨⟨fun t => Nat.pair (a.k t) (b.k t), pair_meas a b⟩,
    fun _ _ h => ((Nat.pair_eq_pair.1 h).1), fun _ _ h => ((Nat.pair_eq_pair.1 h).2)⟩

private noncomputable def Hf (P : Ptn) (n : ℕ) : L1 :=
  indicatorConstLp 1 (P.hk (measurableSet_singleton n)) (measure_ne_top μ _)
    ((μ.real (P.k ⁻¹' {n}))⁻¹)

private noncomputable def hP (P : Ptn) (t : ℝ) : L1 := Hf P (P.k t)

private lemma hP_meas (P : Ptn) : AEStronglyMeasurable (hP P) μ := by
  exact ((continuous_of_discreteTopology (f := Hf P)).stronglyMeasurable.comp_measurable
    P.hk).aestronglyMeasurable

private lemma Hf_bound (P : Ptn) (n : ℕ) : ‖Hf P n‖ ≤ 1 := by
  unfold Hf
  rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, norm_inv, Real.norm_eq_abs]
  rw [abs_of_nonneg measureReal_nonneg]
  rcases eq_or_ne (μ.real (P.k ⁻¹' {n})) 0 with h | h
  · rw [h]; norm_num
  · rw [inv_mul_cancel₀ h]

private lemma hP_bound (P : Ptn) (t : ℝ) : ‖hP P t‖ ≤ 1 := Hf_bound P (P.k t)

private lemma Hf_int (P : Ptn) (n : ℕ) (hn : μ (P.k ⁻¹' {n}) ≠ 0) :
    ∫ s, Hf P n s ∂μ = 1 := by
  have hreal : μ.real (P.k ⁻¹' {n}) ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨hn, measure_ne_top μ _⟩
  unfold Hf
  rw [integral_congr_ae indicatorConstLp_coeFn,
    integral_indicator_const _ (P.hk (measurableSet_singleton n))]
  rw [smul_eq_mul, mul_inv_cancel₀ hreal]

private lemma Hf_supp (P : Ptn) (n : ℕ) : ∀ᵐ s ∂μ, Hf P n s ≠ 0 → P.k s = n := by
  unfold Hf
  filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := P.hk (measurableSet_singleton n))
    (hμs := measure_ne_top μ _) (c := (μ.real (P.k ⁻¹' {n}))⁻¹)] with s hs
  rw [hs]
  intro h
  by_contra hne
  simp [hne] at h

private lemma ae_pos (P : Ptn) : ∀ᵐ t ∂μ, μ (P.k ⁻¹' {P.k t}) ≠ 0 := by
  rw [ae_iff]
  have hsub : {t | ¬ μ (P.k ⁻¹' {P.k t}) ≠ 0} ⊆
      ⋃ n : ℕ, ⋃ (_ : μ (P.k ⁻¹' {n}) = 0), P.k ⁻¹' {n} := by
    intro t ht
    simp only [Set.mem_ofPred_eq, not_not] at ht
    exact Set.mem_iUnion₂.2 ⟨P.k t, ht, by simp⟩
  exact measure_mono_null hsub (measure_iUnion_null fun n => measure_iUnion_null fun h => h)

private lemma integ_smul (ξ : L1) {φ : ℝ → L1} (hφ : AEStronglyMeasurable φ μ) {C : ℝ}
    (hC : ∀ᵐ t ∂μ, ‖φ t‖ ≤ C) : Integrable (fun t => ξ t • φ t) μ := by
  refine Integrable.mono' ((L1.integrable_coeFn ξ).norm.mul_const C) ?_ ?_
  · exact (Lp.aestronglyMeasurable ξ).smul hφ
  · filter_upwards [hC] with t ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

private lemma norm_int_le (ξ : L1) {φ : ℝ → L1} {C : ℝ} (hC : ∀ᵐ t ∂μ, ‖φ t‖ ≤ C) :
    ‖∫ t, ξ t • φ t ∂μ‖ ≤ C * ‖ξ‖ := by
  rw [L1.norm_eq_integral_norm ξ, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn ξ).norm.const_mul C)
  filter_upwards [hC] with t ht
  rw [norm_smul]
  nlinarith [norm_nonneg (ξ t)]

private lemma exists_op {h : ℝ → L1} (hm : AEStronglyMeasurable h μ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ t ∂μ, ‖h t‖ ≤ C) :
    ∃ e : L1 →L[ℝ] L1, (∀ ξ, e ξ = ∫ t, ξ t • h t ∂μ) ∧ ‖e‖ ≤ C := by
  let f : L1 →ₗ[ℝ] L1 :=
    { toFun := fun ξ => ∫ t, ξ t • h t ∂μ
      map_add' := by
        intro a b
        rw [← integral_add (integ_smul a hm hC) (integ_smul b hm hC)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add a b] with t ht
        rw [ht, Pi.add_apply, add_smul]
      map_smul' := by
        intro c a
        rw [RingHom.id_apply, ← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c a] with t ht
        rw [ht, Pi.smul_apply, smul_eq_mul, mul_smul] }
  refine ⟨f.mkContinuous C (fun ξ => norm_int_le ξ hC), fun ξ => rfl, ?_⟩
  exact LinearMap.mkContinuous_norm_le _ hC0 _

private noncomputable def E (P : Ptn) : L1 →L[ℝ] L1 :=
  Classical.choose (exists_op (hP_meas P) zero_le_one (Filter.Eventually.of_forall (hP_bound P)))

private lemma E_spec (P : Ptn) : (∀ ξ, E P ξ = ∫ t, ξ t • hP P t ∂μ) ∧ ‖E P‖ ≤ 1 :=
  Classical.choose_spec
    (exists_op (hP_meas P) zero_le_one (Filter.Eventually.of_forall (hP_bound P)))

private lemma approx_delta (η : L1) {g : ℝ → L1} (hg : AEStronglyMeasurable g μ) {C : ℝ}
    (hC : ∀ᵐ t ∂μ, ‖g t‖ ≤ C) (v : L1) {ε : ℝ} (h1 : ∫ s, η s ∂μ = 1) (hn : ‖η‖ ≤ 1)
    (hε : 0 ≤ ε) (hδ : ∀ᵐ s ∂μ, η s ≠ 0 → ‖g s - v‖ ≤ ε) :
    ‖∫ s, η s • g s ∂μ - v‖ ≤ ε := by
  have hi1 := integ_smul η hg hC
  have hi2 : Integrable (fun s => η s • v) μ := (L1.integrable_coeFn η).smul_const v
  have e1 : ∫ s, η s • (g s - v) ∂μ = ∫ s, η s • g s ∂μ - v := by
    simp_rw [smul_sub]
    rw [integral_sub hi1 hi2, integral_smul_const, h1, one_smul]
  rw [← e1]
  calc ‖∫ s, η s • (g s - v) ∂μ‖ ≤ ∫ s, ε * ‖η s‖ ∂μ := by
        apply norm_integral_le_of_norm_le ((L1.integrable_coeFn η).norm.const_mul ε)
        filter_upwards [hδ] with s hs
        rw [norm_smul]
        by_cases h0 : η s = 0
        · simp [h0]
        · nlinarith [hs h0, norm_nonneg (η s)]
    _ = ε * ‖η‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]
    _ ≤ ε := mul_le_of_le_one_right hε hn

private lemma exists_part {g : ℝ → L1} (hg : AEStronglyMeasurable g μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Ptn, ∀ᵐ t ∂μ, ∀ᵐ s ∂μ, P.k s = P.k t → ‖g s - g t‖ ≤ ε := by
  obtain ⟨c, hc, hcd⟩ := hg.stronglyMeasurable_mk.isSeparable_range
  have hne : c.Nonempty := by
    obtain ⟨y, hy⟩ := Metric.mem_closure_iff.1 (hcd (Set.mem_range_self 0)) 1 one_pos
    exact ⟨y, hy.1⟩
  obtain ⟨v, rfl⟩ := hc.exists_eq_range hne
  have hex : ∀ t, ∃ n, dist (hg.mk g t) (v n) < ε / 2 := by
    intro t
    obtain ⟨y, ⟨n, rfl⟩, hy⟩ :=
      Metric.mem_closure_iff.1 (hcd (Set.mem_range_self t)) (ε / 2) (by linarith)
    exact ⟨n, hy⟩
  classical
  have hkm : Measurable (fun t => Nat.find (hex t)) := by
    apply measurable_find hex
    intro n
    have hd : StronglyMeasurable (fun x => dist (hg.mk g x) (v n)) :=
      (continuous_id.dist continuous_const).comp_stronglyMeasurable hg.stronglyMeasurable_mk
    exact measurableSet_lt hd.measurable measurable_const
  refine ⟨⟨fun t => Nat.find (hex t), hkm⟩, ?_⟩
  filter_upwards [hg.ae_eq_mk] with t ht
  filter_upwards [hg.ae_eq_mk] with s hs hks
  rw [ht, hs]
  have h1 := Nat.find_spec (hex s)
  have h2 := Nat.find_spec (hex t)
  change Nat.find (hex s) = Nat.find (hex t) at hks
  rw [hks] at h1
  rw [← dist_eq_norm]
  linarith [dist_triangle_right (hg.mk g s) (hg.mk g t) (v (Nat.find (hex t)))]

private lemma key (P : Ptn) (T : L1 →L[ℝ] L1) (g : ℝ → L1) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hC : ∀ᵐ t ∂μ, ‖g t‖ ≤ C) (hT : ∀ ξ : L1, T ξ = ∫ t, ξ t • g t ∂μ) (ε : ℝ)
    (hε : 0 ≤ ε) (hosc : ∀ᵐ t ∂μ, ∀ᵐ s ∂μ, P.k s = P.k t → ‖g s - g t‖ ≤ ε) :
    ‖T ∘L E P - T‖ ≤ ε := by
  have hb : ∀ᵐ t ∂μ, ‖T (hP P t) - g t‖ ≤ ε := by
    filter_upwards [hosc, ae_pos P] with t ht htpos
    rw [show hP P t = Hf P (P.k t) from rfl, hT]
    apply approx_delta _ hg hC _ (Hf_int P _ htpos) (hP_bound P t) hε
    filter_upwards [ht, Hf_supp P (P.k t)] with s hs1 hs2 hne
    exact hs1 (hs2 hne)
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro ξ
  have hI0 := integ_smul ξ (hP_meas P) (Filter.Eventually.of_forall (hP_bound P))
  have hI1 : Integrable (fun t => ξ t • T (hP P t)) μ :=
    integ_smul ξ (T.continuous.comp_aestronglyMeasurable (hP_meas P)) (C := ‖T‖ * 1)
      (Filter.Eventually.of_forall (fun t => T.le_opNorm_of_le (hP_bound P t)))
  have hI2 := integ_smul ξ hg hC
  have eq : (T ∘L E P - T) ξ = ∫ t, ξ t • (T (hP P t) - g t) ∂μ := by
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, (E_spec P).1, hT ξ,
      ← ContinuousLinearMap.integral_comp_comm T hI0]
    simp_rw [ContinuousLinearMap.map_smul, smul_sub]
    rw [integral_sub hI1 hI2]
  rw [eq]
  exact norm_int_le ξ hb

theorem OMA.solution : type_of% @OMA.S_mo_331522.main := by
  refine ⟨Ptn, partPre, partDir, ⟨⟨fun _ => 0, measurable_const⟩⟩, E, ?_,
    ⟨1, fun i => (E_spec i).2⟩, ?_⟩
  · intro i
    exact ⟨hP i, hP_meas i, ⟨1, Filter.Eventually.of_forall (hP_bound i)⟩, (E_spec i).1⟩
  · rintro T ⟨g, hg, ⟨C, hC⟩, hT⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨P0, hP0⟩ := exists_part hg (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop P0] with P hP
    rw [dist_eq_norm]
    have hosc : ∀ᵐ t ∂μ, ∀ᵐ s ∂μ, P.k s = P.k t → ‖g s - g t‖ ≤ ε / 2 := by
      filter_upwards [hP0] with t ht
      filter_upwards [ht] with s hs h
      exact hs (hP s t h)
    have := key P T g hg C hC hT (ε / 2) (by linarith) hosc
    linarith
