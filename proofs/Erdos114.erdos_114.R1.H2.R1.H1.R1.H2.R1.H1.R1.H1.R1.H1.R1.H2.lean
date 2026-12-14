import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace Erdos114NewParsevalH2

open Polynomial MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Pointwise

private lemma mem_slitPlane_of_norm_sub_one_lt {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : 1 - w.re ≤ ‖w - 1‖ := by
    have hre : (1 - w).re ≤ ‖1 - w‖ := Complex.re_le_norm (1 - w)
    rw [norm_sub_rev] at hre
    simpa [Complex.sub_re] using hre
  linarith

private lemma monic_eval_div_pow_sub_one_le {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdp : p.natDegree = n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖p.eval z / z ^ n - 1‖ ≤ (∑ k ∈ Finset.range n, ‖p.coeff k‖) / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hzn_ne : z ^ n ≠ 0 := pow_ne_zero n hz_ne
  have heval : p.eval z = (∑ k ∈ Finset.range n, p.coeff k * z ^ k) + z ^ n := by
    rw [Polynomial.eval_eq_sum_range, hdp, Finset.sum_range_succ]
    have hlc : p.coeff n = 1 := by
      simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
    rw [hlc, one_mul]
  have hsub : p.eval z / z ^ n - 1 = (∑ k ∈ Finset.range n, p.coeff k * z ^ k) / z ^ n := by
    rw [heval, add_div, div_self hzn_ne, add_sub_cancel_right]
  rw [hsub, norm_div, norm_pow]
  have hsum : ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ ≤
      (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖p.coeff k‖ * ‖z‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_pow]
          have hk_le : k ≤ n - 1 := by
            have := Finset.mem_range.mp hk
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hk_le) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 1) := by
          rw [Finset.sum_mul]
  have hpow : ‖z‖ ^ n = ‖z‖ ^ (n - 1) * ‖z‖ := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  calc ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ / ‖z‖ ^ n
      ≤ ((∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 1)) / (‖z‖ ^ (n - 1) * ‖z‖) := by
        rw [← hpow]
        exact div_le_div_of_nonneg_right hsum (pow_nonneg hz_pos.le n)
    _ = (∑ k ∈ Finset.range n, ‖p.coeff k‖) / ‖z‖ := by
        have hne : ‖z‖ ^ (n - 1) ≠ 0 := pow_ne_zero _ hz_pos.ne'
        field_simp [hne, hz_pos.ne']

/- ## Section 2: Curve arclength, weighted pullback, and normalized exterior map -/

private lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

private lemma hausdorffMeasure_one_image_le_of_norm_le {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ c * ‖x - y‖) :
    (μH[1] : Measure ℂ) (f '' s) ≤ ENNReal.ofReal c * volume s := by
  have hlip : LipschitzOnWith (Real.toNNReal c) f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa [dist_eq_norm, Real.coe_toNNReal c hc] using hf x hx y hy
  have h := hlip.hausdorffMeasure_image_le zero_le_one
  rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
  exact h

private lemma hausdorffMeasure_one_image_Icc_eq_integral {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (hc : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  let arc (x y : ℝ) := γ '' Icc x y
  let L (t : ℝ) := (μH[1] : Measure ℂ).real (arc a t)
  have cont : ContinuousOn γ (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have upper {x y : ℝ} (sub : Icc x y ⊆ Icc a b) {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ t ∈ Icc x y, ‖γ' t‖ ≤ C) :
      (μH[1] : Measure ℂ) (arc x y) ≤ ENNReal.ofReal C * ENNReal.ofReal (y - x) := by
    rw [← Real.volume_Icc]
    apply hausdorffMeasure_one_image_le_of_norm_le hC
    intro u hu v hv
    exact (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t (sub ht)).hasDerivWithinAt) h hv hu
  obtain ⟨u, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.norm
  have finite {x y : ℝ} (sub : Icc x y ⊆ Icc a b) : (μH[1] : Measure ℂ) (arc x y) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (upper sub (norm_nonneg _) (fun t ht => hmax (sub ht)))
  have inc {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      L y - L x = (μH[1] : Measure ℂ).real (arc x y) := by
    have S := Icc_subset_Icc hx hy
    have A : Icc a x ⊆ Icc a b := Icc_subset_Icc_right (hxy.trans hy)
    have null : (μH[1] : Measure ℂ) (arc a x ∩ arc x y) = 0 := by
      apply measure_mono_null _ (hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton (γ x)))
      rintro _ ⟨⟨v, hv, rfl⟩, w, hw, eqn⟩
      obtain rfl := hinj (S hw) (A hv) eqn
      rw [le_antisymm hv.2 hw.1]; rfl
    have add := measure_union_add_inter (μ := (μH[1] : Measure ℂ)) (arc a x)
      (isCompact_Icc.image_of_continuousOn (cont.mono S)).measurableSet
    rw [null, add_zero, show arc a x ∪ arc x y = arc a y by
      simp only [arc, ← image_union, Icc_union_Icc_eq_Icc hx hxy]] at add
    change (μH[1] : Measure ℂ) (arc a y) = (μH[1] : Measure ℂ) (arc a x) + (μH[1] : Measure ℂ) (arc x y) at add
    exact sub_eq_iff_eq_add'.mpr (by simp only [L, Measure.real, add, ENNReal.toReal_add (finite A) (finite S)])
  have ub {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ t ∈ Icc x y, ‖γ' t‖ ≤ C) : L y - L x ≤ C * (y - x) := by
    rw [inc hx hxy hy]
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] using
      ENNReal.toReal_mono (by finiteness) (upper (Icc_subset_Icc hx hy) hC h)
  have LC : ContinuousOn L (Icc a b) := by
    apply LipschitzOnWith.continuousOn (K := ‖γ' u‖₊)
    apply LipschitzOnWith.of_le_add_mul
    intro x hx y hy
    change L x ≤ L y + ‖γ' u‖ * dist x y
    rcases le_total x y with h | h
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]
      have := inc hx.1 h hy.2
      rw [neg_sub]; linarith [show 0 ≤ (μH[1] : Measure ℂ).real (arc x y) from MeasureTheory.measureReal_nonneg,
        mul_nonneg (norm_nonneg (γ' u)) (sub_nonneg.mpr h)]
    · have H := ub hy.1 h hx.2 (norm_nonneg _) (fun t ht => hmax (Icc_subset_Icc hy.1 hx.2 ht))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have right (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivWithinAt L ‖γ' x‖ (Ioi x) x := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)]
    have S := Ioo_subset_Icc_self hx
    have chord := ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).mp
      ((hd x S).hasDerivWithinAt (s := Ioi x))).norm
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have localBound := ((hc.norm.continuousAt (Icc_mem_nhds hx.1 hx.2)).eventually_lt_const
      (lt_add_of_pos_right _ (half_pos hε)))
    obtain ⟨δ, hδ, B⟩ := Metric.mem_nhds_iff.mp localBound
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2),
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ), Metric.tendsto_nhds.mp chord ε hε]
      with y (hxy : x < y) (hy : y < b) hball hch
    have pos := sub_pos.mpr hxy
    have UP := ub hx.1.le hxy.le hy.le (by positivity : 0 ≤ ‖γ' x‖ + ε / 2) (fun t ht => B (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg pos.le] at hball; linarith [ht.2]) |>.le)
    have im := intermediate_value_Icc hxy.le
      ((LipschitzWith.dist_left (γ x)).continuous.comp_continuousOn (cont.mono (Icc_subset_Icc hx.1.le hy.le)))
    change Icc (dist (γ x) (γ x)) (dist (γ y) (γ x)) ⊆ ((fun z => dist z (γ x)) ∘ γ) '' Icc x y at im
    rw [dist_self, Set.image_comp] at im
    have lower : ENNReal.ofReal (dist (γ y) (γ x)) ≤ (μH[1] : Measure ℂ) (arc x y) := by
      have H := measure_mono (μ := volume) im
      rw [Real.volume_Icc, sub_zero, ← hausdorffMeasure_real] at H
      apply H.trans
      simpa only [ENNReal.coe_one, ENNReal.rpow_one, one_mul] using
        (LipschitzWith.dist_left (γ x)).hausdorffMeasure_image_le (d := 1) zero_le_one (arc x y)
    have lo := ENNReal.toReal_mono (finite (Icc_subset_Icc hx.1.le hy.le)) lower
    rw [ENNReal.toReal_ofReal dist_nonneg] at lo
    change _ ≤ (μH[1] : Measure ℂ).real (arc x y) at lo
    rw [← inc hx.1.le hxy.le hy.le, dist_eq_norm] at lo
    rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos pos, Real.dist_eq, abs_lt] at hch
    rw [slope_def_field, Real.dist_eq, abs_lt]
    constructor
    · have h := mul_le_mul_of_nonneg_left lo (inv_nonneg.mpr pos.le)
      rw [div_eq_mul_inv]; linarith [hch.1]
    · linarith [(div_le_iff₀ pos).mpr UP]
  have eqn := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab LC right
    (hc.norm.intervalIntegrable_of_Icc hab)
  have zero : L a = 0 := by
    simp [L, arc, Measure.real, hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton (γ a))]
  rw [eqn, zero, sub_zero]
  exact (ENNReal.ofReal_toReal (finite Subset.rfl)).symm

private lemma curve_length_measurable {a b : ℝ} {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (hc : ContinuousOn γ' (Icc a b))
    {T : Set ℝ} (hm : MeasurableSet T) (hT : T ⊆ Icc a b) :
    (μH[1] : Measure ℂ) (γ '' T) = ∫⁻ t in T, ENNReal.ofReal ‖γ' t‖ := by
  let I := Icc a b
  let f : I → ℂ := fun x => γ x.val
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn γ I from fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have he := hf.measurableEmbedding hinj.injective
  let μ : Measure ℝ := ((μH[1] : Measure ℂ).comap f).map ((↑) : I → ℝ)
  let ν : Measure ℝ := (volume.withDensity (fun t => ENNReal.ofReal ‖γ' t‖)).restrict I
  have hμ {S : Set ℝ} (hs : MeasurableSet S) : μ S = (μH[1] : Measure ℂ) (γ '' (I ∩ S)) := by
    rw [show μ S = _ from Measure.map_apply measurable_subtype_coe hs,
      Measure.comap_apply f he.injective (fun s h => he.measurableSet_image.mpr h) _
        (hs.preimage measurable_subtype_coe)]
    simp only [f, ← image_comp, Function.comp_def, ← Subtype.image_preimage_coe I S]
  have hν {S : Set ℝ} (hs : MeasurableSet S) : ν S = ∫⁻ t in I ∩ S, ENNReal.ofReal ‖γ' t‖ := by
    dsimp only [ν]
    rw [Measure.restrict_apply hs, withDensity_apply _ (hs.inter measurableSet_Icc), inter_comm]
  have hI (x y : ℝ) (hxy : Icc x y ⊆ I) :
      (μH[1] : Measure ℂ) (γ '' Icc x y) = ∫⁻ t in Icc x y, ENNReal.ofReal ‖γ' t‖ := by
    by_cases hh : x ≤ y
    · rw [hausdorffMeasure_one_image_Icc_eq_integral hh (hinj.mono hxy) (fun t ht => hd t (hxy ht)) (hc.mono hxy),
        intervalIntegral.integral_of_le hh, ← integral_Icc_eq_integral_Ioc,
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal ((hc.mono hxy).norm.integrableOn_compact isCompact_Icc)
          (Eventually.of_forall fun _ => norm_nonneg _)]
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge hh)]
  have hfin : (μH[1] : Measure ℂ) (γ '' I) ≠ ⊤ := by
    by_cases h : a ≤ b
    · rw [hausdorffMeasure_one_image_Icc_eq_integral h hinj hd hc]; exact ENNReal.ofReal_ne_top
    · simp [I, Icc_eq_empty_of_lt (lt_of_not_ge h)]
  have heq : μ = ν := by
    apply Measure.ext_of_Icc'
    · intro x y _
      rw [hμ measurableSet_Icc]
      exact ((measure_mono (image_mono inter_subset_left)).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
    · intro x y _
      rw [hμ measurableSet_Icc, hν measurableSet_Icc]
      have hs : I ∩ Icc x y ⊆ I := inter_subset_left
      dsimp only [I] at hs ⊢
      rw [Icc_inter_Icc] at hs ⊢
      exact hI _ _ hs
  have h := (hμ hm).symm.trans ((congrArg (fun m : Measure ℝ => m T) heq).trans (hν hm))
  rwa [inter_eq_right.mpr (show T ⊆ I from hT)] at h

private lemma curve_setIntegral_eq {a b : ℝ} (hab : a ≤ b) {γ γ' : ℝ → ℂ}
    (hinj : InjOn γ (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (hc : ContinuousOn γ' (Icc a b))
    {T : Set ℝ} (hm : MeasurableSet T) (hT : T ⊆ Icc a b)
    {w : ℂ → ℝ} (hw_cont : ContinuousOn w (γ '' Icc a b)) (hw_nn : ∀ z, 0 ≤ w z) :
    ∫ z in γ '' T, w z ∂(μH[1] : Measure ℂ) = ∫ t in T, w (γ t) * ‖γ' t‖ := by
  let I := Icc a b
  have cont : ContinuousOn γ I := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hK_cpt : IsCompact (γ '' I) := isCompact_Icc.image_of_continuousOn cont
  let γ₀ : ℝ → ℂ := fun t => γ (Set.projIcc a b hab t)
  have hγ₀_cont : Continuous γ₀ :=
    (continuousOn_iff_continuous_domRestrict.mp cont).comp continuous_projIcc
  let f₀ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ‖γ' (Set.projIcc a b hab t)‖
  have hf₀_cont : Continuous f₀ :=
    ENNReal.continuous_ofReal.comp ((continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc).norm
  have hf₀_meas : Measurable f₀ := hf₀_cont.measurable
  let ν : Measure ℝ := (volume.withDensity f₀).restrict T
  have hγ₀_mem : ∀ t ∈ T, γ₀ t = γ t := fun t ht => by
    dsimp only [γ₀]
    rw [Set.projIcc_of_mem hab (hT ht)]
  have hf₀_mem : ∀ t ∈ I, f₀ t = ENNReal.ofReal ‖γ' t‖ := fun t ht => by
    dsimp only [f₀]
    rw [Set.projIcc_of_mem hab ht]
  have hmeas_eq : (μH[1] : Measure ℂ).restrict (γ '' T) = Measure.map γ₀ ν := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.map_apply hγ₀_cont.measurable hA]
    have him_eq : (γ '' T) ∩ A = γ '' (T ∩ γ₀ ⁻¹' A) := by
      ext z
      simp only [mem_inter_iff, mem_image, mem_preimage]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hzA⟩
        exact ⟨t, ⟨ht, by rwa [hγ₀_mem t ht]⟩, rfl⟩
      · rintro ⟨t, ⟨ht, htz⟩, rfl⟩
        exact ⟨⟨t, ht, rfl⟩, by rwa [← hγ₀_mem t ht]⟩
    have hm_sub : MeasurableSet (T ∩ γ₀ ⁻¹' A) := hm.inter (hA.preimage hγ₀_cont.measurable)
    rw [Set.inter_comm, him_eq, curve_length_measurable hinj hd hc hm_sub (inter_subset_left.trans hT)]
    dsimp only [ν]
    rw [Measure.restrict_apply (hA.preimage hγ₀_cont.measurable),
      Set.inter_comm (γ₀ ⁻¹' A) T, withDensity_apply _ hm_sub]
    refine setLIntegral_congr_fun hm_sub (fun t ht => ?_)
    exact (hf₀_mem t (hT ht.1)).symm
  have hT_len_fin : (μH[1] : Measure ℂ) (γ '' T) ≠ ⊤ := by
    have hK_fin : (μH[1] : Measure ℂ) (γ '' I) ≠ ⊤ := by
      rw [hausdorffMeasure_one_image_Icc_eq_integral hab hinj hd hc]
      exact ENNReal.ofReal_ne_top
    exact ((measure_mono (image_mono hT)).trans_lt (lt_top_iff_ne_top.mpr hK_fin)).ne
  have hw_aesm : AEStronglyMeasurable w ((μH[1] : Measure ℂ).restrict (γ '' T)) := by
    have ha : AEStronglyMeasurable w ((μH[1] : Measure ℂ).restrict (γ '' I)) :=
      hw_cont.aestronglyMeasurable hK_cpt.isClosed.measurableSet
    exact ha.mono_measure (Measure.restrict_mono (image_mono hT) le_rfl)
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hw_cont
  have : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict (γ '' T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hT_len_fin⟩
  have hw_int : IntegrableOn w (γ '' T) (μH[1]) := by
    refine (integrable_const M).mono' hw_aesm ?_
    have hf : Continuous (fun x : I => γ x.val) :=
      continuousOn_iff_continuous_domRestrict.mp cont
    have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
    have he := hf.measurableEmbedding hinj.injective
    let T' : Set I := (↑) ⁻¹' T
    have hT'_meas : MeasurableSet T' := hm.preimage measurable_subtype_coe
    have hγT_meas : MeasurableSet (γ '' T) := by
      have him_T : γ '' T = (fun x : I => γ x.val) '' T' := by
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, hT ht⟩, ht, rfl⟩
        · rintro ⟨⟨t, _⟩, ht, rfl⟩; exact ⟨t, ht, rfl⟩
      rw [him_T]
      exact he.measurableSet_image.mpr hT'_meas
    rw [ae_restrict_iff' hγT_meas]
    exact Eventually.of_forall fun z hz => hM z (image_mono hT hz)
  have hRHS_int : IntegrableOn (fun t => w (γ t) * ‖γ' t‖) T := by
    have hcont_r : ContinuousOn (fun t => w (γ t) * ‖γ' t‖) I :=
      (hw_cont.comp cont (mapsTo_image γ I)).mul hc.norm
    exact (hcont_r.integrableOn_compact isCompact_Icc).mono_set hT
  have hlint : ∫⁻ z in γ '' T, ENNReal.ofReal (w z) ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in T, ENNReal.ofReal (w (γ t) * ‖γ' t‖) := by
    have hw_aesm' : AEStronglyMeasurable w (Measure.map γ₀ ν) := hmeas_eq ▸ hw_aesm
    rw [hmeas_eq, lintegral_map' (hw_aesm'.aemeasurable.ennreal_ofReal) hγ₀_cont.measurable.aemeasurable]
    have hw0_meas : Measurable (fun t : ℝ => ENNReal.ofReal (w (γ₀ t))) := by
      have hcont_w0 : Continuous (fun t : ℝ => w (γ₀ t)) :=
        (continuousOn_iff_continuous_domRestrict.mp
          (hw_cont.comp cont (mapsTo_image γ I))).comp continuous_projIcc
      exact ENNReal.continuous_ofReal.comp hcont_w0 |>.measurable
    dsimp only [ν]
    rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hf₀_meas hw0_meas hm]
    refine setLIntegral_congr_fun hm (fun t ht => ?_)
    dsimp only [Pi.mul_apply]
    rw [hf₀_mem t (hT ht), hγ₀_mem t ht, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
  have hLHS_nn : 0 ≤ ∫ z in γ '' T, w z ∂(μH[1] : Measure ℂ) :=
    setIntegral_nonneg (by
      have hf : Continuous (fun x : I => γ x.val) :=
        continuousOn_iff_continuous_domRestrict.mp cont
      have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
      have he := hf.measurableEmbedding hinj.injective
      have him_T : γ '' T = (fun x : I => γ x.val) '' ((↑) ⁻¹' T) := by
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, hT ht⟩, ht, rfl⟩
        · rintro ⟨⟨t, _⟩, ht, rfl⟩; exact ⟨t, ht, rfl⟩
      rw [him_T]
      exact he.measurableSet_image.mpr (hm.preimage measurable_subtype_coe))
      fun z _ => hw_nn z
  have hRHS_nn : 0 ≤ ∫ t in T, w (γ t) * ‖γ' t‖ :=
    setIntegral_nonneg hm fun t _ => mul_nonneg (hw_nn _) (norm_nonneg _)
  rw [← ENNReal.ofReal_eq_ofReal_iff hLHS_nn hRHS_nn,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw_nn),
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hRHS_int
      (Eventually.of_forall fun t => mul_nonneg (hw_nn _) (norm_nonneg _))]
  exact hlint

private lemma exterior_inverse_germ {p : ℂ[X]} {n : ℕ} (hn : 0 < n) (hp : p.Monic)
    (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 1 ∧ HasDerivAt G 0 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), p.eval (G t / t) = t⁻¹ ^ n := by
  let q := p.reverse
  have hq : q.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hp.leadingCoeff]
  have hq' : q.derivative.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simpa [q, coeff_one_reverse, nextCoeff, hd, hn.ne'] using hc
  let B (u : ℂ) : ℂ := (q.eval u) ^ ((n : ℂ)⁻¹)
  have hB0 : B 0 = 1 := by simp [B, hq]
  have hsl : q.eval 0 ∈ Complex.slitPlane := by simp [hq]
  have hqA : AnalyticAt ℂ q.eval 0 := q.differentiable.analyticAt _
  have hBA : AnalyticAt ℂ B 0 := hqA.cpow analyticAt_const hsl
  have hBD : HasDerivAt B 0 0 := by
    simpa [B, hq'] using (q.hasDerivAt 0).cpow_const (c := (n : ℂ)⁻¹) hsl
  let F (u : ℂ) : ℂ := u / B u
  have hF0 : F 0 = 0 := by simp [F]
  have hFA : AnalyticAt ℂ F 0 := analyticAt_id.div hBA (by simp [hB0])
  have hFD : HasDerivAt F 1 0 := by
    simpa [F, hB0, Pi.div_def, id_def] using (hasDerivAt_id (0 : ℂ)).div hBD (by simp [hB0])
  have hFne : deriv F 0 ≠ 0 := hFD.deriv.trans_ne one_ne_zero
  let H := hFA.hasStrictDerivAt.localInverse F _ 0 hFne
  have hH0 : H 0 = 0 := by
    have h : H (F 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
    rwa [hF0] at h
  have hHA : AnalyticAt ℂ H 0 := hF0 ▸ hFA.analyticAt_localInverse hFne
  have hInv : ∀ᶠ t in 𝓝 (0 : ℂ), F (H t) = t := by
    simpa only [hF0] using (hFA.hasStrictDerivAt.eventually_right_inverse hFne)
  let G (t : ℂ) : ℂ := (B (H t))⁻¹
  have hBA' : AnalyticAt ℂ B (H 0) := by rw [hH0]; exact hBA
  have hBD' : HasDerivAt B 0 (H 0) := by rw [hH0]; exact hBD
  have hbh : B (H 0) = 1 := by rw [hH0, hB0]
  refine ⟨G, (hBA'.comp hHA).inv (by simpa only [Function.comp_apply, hbh] using one_ne_zero),
    by simp [G, hbh], ?_, ?_⟩
  · simpa [G, Pi.inv_def, Function.comp_def] using (hBD'.comp 0 hHA.differentiableAt.hasDerivAt).inv (by simp [hbh])
  filter_upwards [hInv.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
  have htne : t ≠ 0 := ht0
  have hu : H t ≠ 0 := by intro h; rw [h, hF0] at ht; exact htne ht.symm
  have hBne : B (H t) ≠ 0 := by
    intro h; change H t / B (H t) = t at ht; rw [h, div_zero] at ht; exact htne ht.symm
  have hBpo : B (H t) ^ n = q.eval (H t) := by
    dsimp [B]; rw [← Complex.cpow_mul_nat, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Complex.cpow_one]
  have hid : G t / t = (H t)⁻¹ := by
    change (B (H t))⁻¹ / t = _
    conv_lhs => arg 2; rw [← ht]
    dsimp [F]; field_simp
  rw [hid]
  letI : Invertible (H t)⁻¹ := invertibleOfNonzero (inv_ne_zero hu)
  have hev := p.eval₂_reverse_mul_pow (RingHom.id ℂ) (H t)⁻¹
  simp only [invOf_eq_inv, inv_inv, eval₂_id, hd] at hev
  rw [← hev, ← hBpo, ← mul_pow]
  congr 1
  change H t / B (H t) = t at ht
  conv_rhs => rw [← ht, inv_div]
  exact (div_eq_mul_inv _ _).symm

private lemma extend_exterior_branch {p : ℂ[X]} {n : ℕ} (hn : 0 < n)
    (hcrit : ∀ z, p.derivative.eval z = 0 → ‖p.eval z‖ ≤ 1)
    {R : ℝ} (g : ℂ → ℂ) (hg : ContinuousOn g {w | R ≤ ‖w‖})
    (hpg : ∀ w, R ≤ ‖w‖ → p.eval (g w) = w ^ n) :
    ∃ φ : ℂ → ℂ, AnalyticOnNhd ℂ φ {w | 1 < ‖w‖} ∧
      (∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n) ∧
      ∀ w, 1 < ‖w‖ → R ≤ ‖w‖ → φ w = g w := by
  let D : Set ℂ := {w : ℂ | 1 < ‖w‖}
  let P := D.restrictPreimage p.eval
  have hc : IsCoveringMap P := (p.isCoveringMapOn_eval.mono (s := _) (t := D) (by
    rintro _ h ⟨z, hz, rfl⟩; exact (not_lt_of_ge (hcrit z hz)) h)).isCoveringMap_restrictPreimage
  let scale (w : D) : ℝ := max 1 (R / ‖(w : ℂ)‖)
  have hwpo (w : D) : 0 < ‖(w : ℂ)‖ := zero_lt_one.trans w.property
  have hsc : Continuous scale := continuous_const.max
    (continuous_const.div (continuous_norm.comp continuous_subtype_val) fun w => (hwpo w).ne')
  let m (v : unitInterval × D) : ℝ := 1 + (1 - (v.1 : ℝ)) * (scale v.2 - 1)
  let T (v : unitInterval × D) : ℂ := (m v : ℂ) * (v.2 : ℂ)
  have hm (v : unitInterval × D) : 1 ≤ m v := by
    have h := mul_nonneg (sub_nonneg.mpr v.1.property.2) (sub_nonneg.mpr (le_max_left 1 (R / ‖(v.2 : ℂ)‖)))
    dsimp [m, scale]; linarith
  have hT : Continuous T := by dsimp [T, m]; fun_prop
  have hnm (v : unitInterval × D) : ‖T v‖ = m v * ‖(v.2 : ℂ)‖ := by
    simp [T, abs_of_pos (zero_lt_one.trans_le (hm v))]
  have hD (v : unitInterval × D) : T v ^ n ∈ D := by
    change 1 < ‖T v ^ n‖; rw [norm_pow, hnm]
    exact one_lt_pow₀ (v.2.property.trans_le (le_mul_of_one_le_left (hwpo v.2).le (hm v))) hn.ne'
  have hR (w : D) : R ≤ ‖T (0, w)‖ := by
    rw [hnm, show m (0, w) = scale w by simp [m]]
    exact (div_le_iff₀ (hwpo w)).mp (le_max_right _ _)
  let H : C(unitInterval × D, D) := ⟨fun v => ⟨T v ^ n, hD v⟩, (hT.pow n).subtype_mk _⟩
  let f (w : D) : p.eval ⁻¹' D := ⟨g (T (0, w)), by
    change p.eval (g _) ∈ D; rw [hpg _ (hR w)]; exact hD _⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact hg.comp_continuous (hT.comp (continuous_const.prodMk continuous_id)) hR
  let f' : C(D, p.eval ⁻¹' D) := ⟨f, hf⟩
  have h0 (w : D) : H (0, w) = P (f' w) := Subtype.ext (hpg _ (hR w)).symm
  let L := hc.liftHomotopy H f' h0
  have hl (v : unitInterval × D) : P (L v) = H v := congr_fun (hc.liftHomotopy_lifts H f' h0) v
  let Φ (w : D) : ℂ := L (1, w)
  have hΦ : Continuous Φ := continuous_subtype_val.comp (L.continuous.comp (continuous_const.prodMk continuous_id))
  let φ : ℂ → ℂ := fun w => if h : w ∈ D then Φ ⟨w, h⟩ else 0
  have hφ (w : D) : φ w = Φ w := dif_pos w.property
  have hCt : ContinuousOn φ D := continuousOn_iff_continuous_domRestrict.mpr (by
    convert hΦ using 1; ext w; exact hφ w)
  have hpro (w : ℂ) (hw : w ∈ D) : p.eval (φ w) = w ^ n := by
    rw [← Subtype.coe_mk w hw, hφ]; simpa [P, H, T, m, Φ] using congrArg Subtype.val (hl (1, ⟨w, hw⟩))
  refine ⟨φ, ?_, hpro, ?_⟩
  · intro w hw
    have hop : IsOpen D := isOpen_lt continuous_const continuous_norm
    have hder : p.derivative.eval (φ w) ≠ 0 := by
      intro h
      have h' := hcrit _ h
      rw [hpro w hw, norm_pow] at h'
      exact (one_lt_pow₀ hw hn.ne').not_ge h'
    have hA : AnalyticAt ℂ p.eval (φ w) := p.differentiable.analyticAt _
    have hne : deriv p.eval (φ w) ≠ 0 := (p.hasDerivAt _).deriv.trans_ne hder
    let j := hA.hasStrictDerivAt.localInverse p.eval _ _ hne
    have hj : AnalyticAt ℂ j (w ^ n) := hpro w hw ▸ hA.analyticAt_localInverse hne
    have hpow : AnalyticAt ℂ (fun u : ℂ => u ^ n) w := analyticAt_id.pow n
    apply (hj.comp (f := fun u : ℂ => u ^ n) hpow).congr
    filter_upwards [hop.mem_nhds hw, (hCt.continuousAt (hop.mem_nhds hw)).eventually
      (hA.hasStrictDerivAt.eventually_left_inverse hne)] with u hu hinv
    change j (u ^ n) = φ u
    rwa [← hpro u hu]
  · intro w hw hRw
    let u : D := ⟨w, hw⟩
    have hscale : scale u = 1 := max_eq_left ((div_le_one (hwpo u)).mpr hRw)
    have hTu (t : unitInterval) : T (t, u) = w := by simp [T, m, hscale, u]
    have eq := hc.const_of_comp (g := fun t : unitInterval => L (t, u))
      (L.continuous.comp (continuous_id.prodMk continuous_const)) (fun a b => by
        rw [hl, hl]; apply Subtype.ext; change T (a, u) ^ n = T (b, u) ^ n; rw [hTu, hTu]) 1 0
    change φ u = g w
    rw [hφ]; change (L (1, u)).val = g w
    rw [eq, show L (0, u) = f' u from hc.liftHomotopy_zero ..]
    exact congrArg g (hTu 0)

private lemma exterior_normalized_branch {p : ℂ[X]} {n : ℕ} (hn : 0 < n) (hp : p.Monic)
    (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0)
    (hcrit : ∀ z, p.derivative.eval z = 0 → ‖p.eval z‖ ≤ 1) :
    ∃ φ G : ℂ → ℂ, AnalyticOnNhd ℂ φ {w | 1 < ‖w‖} ∧
      (∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n) ∧ AnalyticAt ℂ G 0 ∧ G 0 = 1 ∧
      HasDerivAt G 0 0 ∧ ∀ᶠ w in Bornology.cobounded ℂ, φ w = w * G w⁻¹ := by
  obtain ⟨G, hG, hG0, hG', hpow⟩ := exterior_inverse_germ hn hp hd hc
  let g (w : ℂ) := w * G w⁻¹
  have hev : ∀ᶠ w in Bornology.cobounded ℂ, ContinuousAt g w ∧ p.eval (g w) = w ^ n := by
    filter_upwards [tendsto_inv₀_cobounded.eventually hG.eventually_continuousAt,
      tendsto_inv₀_cobounded'.eventually hpow, eventually_cobounded_le_norm (E := ℂ) 1]
      with w h1 h2 hw
    have hw0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
    exact ⟨continuousAt_id.mul (h1.comp (continuousAt_inv₀ hw0)), by
      simpa [g, div_eq_mul_inv, mul_comm] using h2⟩
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hev
  obtain ⟨φ, hφ, he, hφg⟩ := extend_exterior_branch hn hcrit g (R := R)
    (fun w hw => (hR hw).1.continuousWithinAt) (fun w hw => (hR hw).2)
  refine ⟨φ, G, hφ, he, hG, hG0, hG', ?_⟩
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 2, eventually_cobounded_le_norm (E := ℂ) R]
    with w hw hwR using hφg w (by linarith) hwR

private lemma exteriorBranchInj {p : ℂ[X]} {n : ℕ} (hn : 0 < n)
    (hcrit : ∀ z, p.derivative.eval z = 0 → ‖p.eval z‖ ≤ 1)
    {φ G : ℂ → ℂ} (hc : ContinuousOn φ {w | 1 < ‖w‖})
    (he : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n)
    (hG : ContinuousAt G 0) (hG0 : G 0 = 1)
    (hinfty : ∀ᶠ w in Bornology.cobounded ℂ, φ w = w * G w⁻¹) :
    InjOn φ {w | 1 < ‖w‖} := by
  let D : Set ℂ := {w : ℂ | 1 < ‖w‖}
  have cov : IsCoveringMap (D.restrictPreimage p.eval) :=
    (p.isCoveringMapOn_eval.mono (t := D) (by
      rintro _ h ⟨z, hz, rfl⟩; exact (not_lt_of_ge (hcrit z hz)) h)).isCoveringMap_restrictPreimage
  let J := Ici (1 : ℝ)
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let W (w : ℂ) (r : ℝ) : ℂ := (r : ℂ) * w
  have hWD (w : D) (r : J) : W w r ∈ D := by
    change 1 < ‖(r.val : ℂ) * w.val‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le r.property)]
    exact w.property.trans_le (le_mul_of_one_le_left (norm_nonneg _) r.property)
  let F (w : D) (r : J) : p.eval ⁻¹' D := ⟨φ (W w r), by
    change 1 < ‖p.eval (φ _)‖; rw [he _ (hWD w r), norm_pow]; exact one_lt_pow₀ (hWD w r) hn.ne'⟩
  have hF (w : D) : Continuous (F w) := by
    apply Continuous.subtype_mk; apply hc.comp_continuous _ (hWD w); dsimp [W]; fun_prop
  have hlim (w : D) : Tendsto (fun r : ℝ => φ (W w r) / (r : ℂ)) atTop (𝓝 w.val) := by
    have hW : Tendsto (W w) atTop (Bornology.cobounded ℂ) := by
      apply tendsto_norm_atTop_iff_cobounded.mp
      apply (tendsto_id.atTop_mul_const (zero_lt_one.trans w.property)).congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      simp [W, abs_of_nonneg hr]
    have hGli := hG.tendsto.comp (tendsto_inv₀_cobounded.comp hW)
    have H : Tendsto (fun r => w.val * G (W w r)⁻¹) atTop (𝓝 w.val) := by simpa [hG0] using hGli.const_mul w.val
    apply H.congr'
    filter_upwards [hW.eventually hinfty, eventually_gt_atTop (0 : ℝ)] with r hr hr0
    rw [hr, eq_div_iff (Complex.ofReal_ne_zero.mpr hr0.ne')]; dsimp [W]; ring
  intro x hx y hy hxy
  let u : D := ⟨x, hx⟩
  let v : D := ⟨y, hy⟩
  have hpow : x ^ n = y ^ n := (he x hx).symm.trans ((congrArg p.eval hxy).trans (he y hy))
  have hmap : F u = F v := by
    apply cov.eq_of_comp_eq (hF u) (hF v) _ (⟨1, show (1 : ℝ) ≤ 1 from le_rfl⟩ : J)
    · apply Subtype.ext; simpa [F, W, u, v] using hxy
    · funext r; apply Subtype.ext
      change p.eval (φ (W u r)) = p.eval (φ (W v r))
      rw [he _ (hWD u r), he _ (hWD v r)]; simp [W, u, v, mul_pow, hpow]
  apply tendsto_nhds_unique_of_eventuallyEq (hlim u) (hlim v)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact congrArg (fun a : p.eval ⁻¹' D => a.val / (r : ℂ)) (congrFun hmap ⟨r, hr⟩)

private lemma exteriorBranchSurj {p : ℂ[X]} {n : ℕ} (hd : p.natDegree = n)
    (hn : 0 < n) {φ : ℂ → ℂ} (hi : InjOn φ {w | 1 < ‖w‖})
    (he : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n) :
    SurjOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖} := by
  classical
  intro z hz
  let b := p.eval z
  have hb : 1 < ‖b‖ := hz
  have hb0 := norm_pos_iff.mp (zero_lt_one.trans hb)
  let T := (nthRoots n b).toFinset
  let U := (p - C b).roots.toFinset
  have hpri := Complex.isPrimitiveRoot_exp n hn.ne'
  have hc : T.card = n := by
    rw [show T.card = (nthRoots n b).card from Multiset.toFinset_card_of_nodup (hpri.nthRoots_nodup hb0)]
    rw [hpri.card_nthRoots, if_pos ⟨b ^ ((n : ℂ)⁻¹), by
      rw [← Complex.cpow_mul_nat, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Complex.cpow_one]⟩]
  have hpow {w} (hw : w ∈ T) : w ^ n = b := (mem_nthRoots hn).mp (Multiset.mem_toFinset.mp hw)
  have hD {w} (hw : w ∈ T) : 1 < ‖w‖ := by
    by_contra! h
    have H := pow_le_one₀ (norm_nonneg w) h (n := n)
    rw [← norm_pow, hpow hw] at H
    exact hb.not_ge H
  have hdeg : (p - C b).natDegree = n := by rw [Polynomial.natDegree_sub_C, hd]
  have hne : p - C b ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hrt (y : ℂ) : y ∈ U ↔ p.eval y = b := by
    simp [U, Polynomial.mem_roots hne, Polynomial.IsRoot, sub_eq_zero]
  have hTU : T.image φ ⊆ U := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
    exact (hrt _).mpr ((he _ (hD hw)).trans (hpow hw))
  have hcd : U.card ≤ (T.image φ).card := by
    rw [Finset.card_image_of_injOn (hi.mono (fun w hw => hD hw)), hc]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg)
  have heq := Finset.eq_of_subset_of_card_le hTU hcd
  obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp (heq.symm ▸ (hrt z).mpr rfl)
  exact ⟨w, hD hw, hwz⟩

private lemma normalized_exterior_map {p : ℂ[X]} {n : ℕ} (hn : 0 < n) (hp : p.Monic)
    (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0)
    (hcrit : ∀ z, p.derivative.eval z = 0 → ‖p.eval z‖ ≤ 1) :
    ∃ φ G : ℂ → ℂ, AnalyticOnNhd ℂ φ {w | 1 < ‖w‖} ∧
      BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖} ∧
      (∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n) ∧ AnalyticAt ℂ G 0 ∧ G 0 = 1 ∧
      HasDerivAt G 0 0 ∧ ∀ᶠ w in Bornology.cobounded ℂ, φ w = w * G w⁻¹ := by
  obtain ⟨φ, G, hφ, he, hG, hG0, hG', hinfty⟩ := exterior_normalized_branch hn hp hd hc hcrit
  have hi := exteriorBranchInj hn hcrit hφ.continuousOn he hG.continuousAt hG0 hinfty
  refine ⟨φ, G, hφ, ⟨?_, hi, exteriorBranchSurj hd hn hi he⟩, he, hG, hG0, hG', hinfty⟩
  intro w hw; change 1 < ‖p.eval (φ w)‖; rw [he _ hw, norm_pow]; exact one_lt_pow₀ hw hn.ne'

private lemma exterior_level_weighted_integral {p : ℂ[X]} {n : ℕ} (hn : 0 < n) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (hb : BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖})
    (he : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n) {r : ℝ} (hr : 1 < r)
    {w : ℂ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ z, 0 ≤ w z) :
    ∫ z in {z : ℂ | ‖p.eval z‖ = r ^ n}, w z ∂(μH[1] : Measure ℂ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), w (φ (circleMap 0 r θ)) * (r * ‖deriv φ (circleMap 0 r θ)‖) := by
  let W := circleMap 0 r
  let γ (θ : ℝ) := φ (W θ)
  let v (θ : ℝ) := deriv φ (W θ) * (W θ * Complex.I)
  have hrp := zero_lt_one.trans hr
  have hW (θ : ℝ) : ‖W θ‖ = r := by simp [W, circleMap_zero, abs_of_pos hrp]
  have hWin (θ : ℝ) : 1 < ‖W θ‖ := hr.trans_eq (hW θ).symm
  have hd (θ : ℝ) : HasDerivAt γ (v θ) θ :=
    ((hφ (W θ) (hWin θ)).differentiableAt.hasDerivAt).comp θ (hasDerivAt_circleMap 0 r θ)
  have hv : Continuous v := by
    apply continuous_iff_continuousAt.mpr; intro θ
    exact (((hφ _ (hWin θ)).deriv.continuousAt.comp
      (hasDerivAt_circleMap 0 r θ).continuousAt)).mul
        ((hasDerivAt_circleMap 0 r θ).continuousAt.mul continuousAt_const)
  have him : γ '' Ioc 0 (2 * Real.pi) = {z : ℂ | ‖p.eval z‖ = r ^ n} := by
    rw [show γ '' Ioc 0 (2 * Real.pi) = φ '' (W '' Ioc 0 (2 * Real.pi)) from (image_image ..).symm,
      show W '' Ioc 0 (2 * Real.pi) = Metric.sphere 0 r from
        (image_circleMap_Ioc 0 r).trans (by rw [abs_of_pos hrp])]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h : ‖w‖ = r := by simpa using hw
      change ‖p.eval (φ w)‖ = r ^ n
      rw [he _ (h.symm ▸ hr), norm_pow, h]
    · intro hz
      change ‖p.eval z‖ = r ^ n at hz
      obtain ⟨w, hw, rfl⟩ := hb.surjOn (show 1 < ‖p.eval z‖ from (one_lt_pow₀ hr hn.ne').trans_eq hz.symm)
      rw [he w hw, norm_pow] at hz
      exact ⟨w, by simpa using (pow_left_inj₀ (norm_nonneg _) hrp.le hn.ne').mp hz, rfl⟩
  have hsam {x y : ℝ} (h : γ x = γ y) : W x = W y :=
    hb.injOn (hWin x) (hWin y) h
  have hg : Continuous γ := continuous_iff_continuousAt.mpr fun θ => (hd θ).continuousAt
  have hi : InjOn γ (Ioc 0 (2 * Real.pi)) := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ h
    exact eq_of_circleMap_eq hrp.ne' (abs_lt.mpr ⟨by linarith, by linarith⟩) (hsam h)
  have piece {a b : ℝ} (hab : a ≤ b) (hba : b - a < 2 * Real.pi) :
      ∫ z in γ '' Ioc a b, w z ∂(μH[1] : Measure ℂ) =
        ∫ θ in Ioc a b, w (γ θ) * ‖v θ‖ := by
    have hinj_ab : InjOn γ (Icc a b) := by
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ h
      exact eq_of_circleMap_eq hrp.ne' (abs_lt.mpr ⟨by linarith, by linarith⟩) (hsam h)
    exact curve_setIntegral_eq hab hinj_ab (fun t _ => hd t) hv.continuousOn
      measurableSet_Ioc Ioc_subset_Icc_self hw_cont.continuousOn hw_nn
  let A := Ioc (0 : ℝ) Real.pi
  let B := Ioc Real.pi (2 * Real.pi)
  have hAB : A ∪ B = Ioc 0 (2 * Real.pi) := Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])
  have hA : A ⊆ Ioc 0 (2 * Real.pi) := hAB ▸ subset_union_left
  have hB : B ⊆ Ioc 0 (2 * Real.pi) := hAB ▸ subset_union_right
  have hdis : Disjoint A B := disjoint_left.mpr fun _ h k => k.1.not_ge h.2
  have hdis' : Disjoint (γ '' A) (γ '' B) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    exact disjoint_left.mp hdis hx ((hi (hB hy) (hA hx) heq) ▸ hy)
  have hmeas_A : MeasurableSet (γ '' A) :=
    measurableSet_Ioc.image_of_continuousOn_injOn hg.continuousOn (hi.mono hA)
  have hmeas_B : MeasurableSet (γ '' B) :=
    measurableSet_Ioc.image_of_continuousOn_injOn hg.continuousOn (hi.mono hB)
  have hfin_set : ∀ (a b : ℝ), a ≤ b → b - a < 2 * Real.pi →
      IntegrableOn w (γ '' Ioc a b) (μH[1] : Measure ℂ) := by
    intro a b hab hba
    have hinj_ab : InjOn γ (Icc a b) := by
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ h
      exact eq_of_circleMap_eq hrp.ne' (abs_lt.mpr ⟨by linarith, by linarith⟩) (hsam h)
    have hK_cpt : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hg.continuousOn
    obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hw_cont.continuousOn
    have hlen_fin : (μH[1] : Measure ℂ) (γ '' Ioc a b) < ⊤ := by
      refine (measure_mono (image_mono Ioc_subset_Icc_self)).trans_lt ?_
      rw [hausdorffMeasure_one_image_Icc_eq_integral hab hinj_ab (fun t _ => hd t) hv.continuousOn]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict (γ '' Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hlen_fin⟩
    refine (integrable_const M).mono'
      (hw_cont.aestronglyMeasurable.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)) ?_
    have hmeas_ab : MeasurableSet (γ '' Ioc a b) :=
      measurableSet_Ioc.image_of_continuousOn_injOn hg.continuousOn (hinj_ab.mono Ioc_subset_Icc_self)
    rw [ae_restrict_iff' hmeas_ab]
    exact Eventually.of_forall fun z hz => hM z (image_mono Ioc_subset_Icc_self hz)
  have hint_A := hfin_set 0 Real.pi Real.pi_pos.le (by linarith [Real.pi_pos])
  have hint_B := hfin_set Real.pi (2 * Real.pi) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hint_r_A : IntegrableOn (fun θ => w (γ θ) * ‖v θ‖) A :=
    ((hw_cont.comp hg).mul hv.norm).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_r_B : IntegrableOn (fun θ => w (γ θ) * ‖v θ‖) B :=
    ((hw_cont.comp hg).mul hv.norm).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← him, ← hAB, image_union, setIntegral_union hdis' hmeas_B hint_A hint_B,
    piece Real.pi_pos.le (by linarith [Real.pi_pos]),
    piece (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    ← setIntegral_union hdis measurableSet_Ioc hint_r_A hint_r_B,
    hAB, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [γ, v, norm_mul, hW, Complex.norm_I, mul_one]
  ring

private lemma circle_power_series_energy {b : ℕ → ℂ} (hb : Summable (fun k => ‖b k‖))
    {g : ℂ → ℂ} (hg : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℕ => b k * z ^ k) (g z)) :
    HasSum (fun k => ‖b k‖ ^ 2) (Real.circleAverage (fun z => ‖g z‖ ^ 2) 0 1) := by
  classical
  let P (N : ℕ) : ℂ[X] := ∑ k ∈ Finset.range N, Polynomial.monomial k (b k)
  have hcf (N k : ℕ) : (P N).coeff k = if k < N then b k else 0 := by
    simp [P, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  have hEva (N : ℕ) (z : ℂ) : (P N).eval z = ∑ k ∈ Finset.range N, b k * z ^ k := by
    simp [P, Polynomial.eval_finsetSum]
  have hpol (N : ℕ) : Real.circleAverage (fun z => ‖(P N).eval z‖ ^ 2) 0 1 =
      ∑ k ∈ Finset.range N, ‖b k‖ ^ 2 := by
    rw [← Polynomial.sum_sq_norm_coeff_eq_circleAverage]
    have hs : (P N).support ⊆ Finset.range N := by
      intro k hk; by_contra h
      exact (Polynomial.mem_support_iff.mp hk) (by simp [hcf, Finset.mem_range.mpr.mt h])
    calc ∑ k ∈ (P N).support, ‖(P N).coeff k‖ ^ 2
        = ∑ k ∈ Finset.range N, ‖(P N).coeff k‖ ^ 2 := Finset.sum_subset hs
          (fun k _ hk => by simp [Polynomial.notMem_support_iff.mp hk])
      _ = ∑ k ∈ Finset.range N, ‖b k‖ ^ 2 := Finset.sum_congr rfl (fun k hk => by rw [hcf, if_pos (Finset.mem_range.mp hk)])
  let W := circleMap 0 1
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hw (t : ℝ) : ‖W t‖ = 1 := by simp [W, circleMap_zero]
  have hc (N : ℕ) : Continuous (fun t : ℝ => ‖(P N).eval (W t)‖ ^ 2) := by dsimp [W]; fun_prop
  have hbnd (N : ℕ) (t : ℝ) : ‖(P N).eval (W t)‖ ≤ ∑' k, ‖b k‖ := by
    rw [hEva]; apply (norm_sum_le ..).trans
    simpa [norm_mul, norm_pow, hw] using hb.sum_le_tsum (Finset.range N) (fun k _ => norm_nonneg _)
  have H : Tendsto (fun N => ∫ t, ‖(P N).eval (W t)‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ t, ‖g (W t)‖ ^ 2 ∂μ)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (∑' k, ‖b k‖) ^ 2)
      (fun N => (hc N).aestronglyMeasurable) (integrable_const _)
    · intro N; exact ae_of_all μ fun t => by simp; gcongr; exact hbnd N t
    · exact ae_of_all μ fun t => by
        simpa only [hEva] using ((hg (W t) (hw t)).tendsto_sum_nat.norm.pow 2)
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg _) _).mpr
  simp_rw [← hpol]
  simpa only [Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul] using
    H.const_mul (2 * Real.pi)⁻¹

/- ## Section 3: Analytic square root of φ', hInt invariant, and A₁ Laurent Parseval bound -/

private lemma exterior_poly_deriv_mul {p : ℂ[X]} {n : ℕ} (hn : 0 < n) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (he : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n) {w : ℂ} (hw : 1 < ‖w‖) :
    p.derivative.eval (φ w) * deriv φ w = (n : ℂ) * w ^ (n - 1) := by
  have hop : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hd1 : HasDerivAt (fun z => p.eval (φ z)) (p.derivative.eval (φ w) * deriv φ w) w :=
    (p.hasDerivAt (φ w)).comp w (hφ w hw).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (fun z : ℂ => z ^ n) ((n : ℂ) * w ^ (n - 1)) w := by
    simpa using hasDerivAt_pow n w
  exact hd1.unique (hd2.congr_of_eventuallyEq
    (Eventually.mono (hop.mem_nhds hw) fun u hu => he u hu))

private lemma exterior_deriv_ne_zero {p : ℂ[X]} {n : ℕ} (hn : 0 < n) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (he : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n) {w : ℂ} (hw : 1 < ‖w‖) :
    deriv φ w ≠ 0 := by
  have hmul := exterior_poly_deriv_mul hn hφ he hw
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hw).ne'
  have hrhs : (n : ℂ) * w ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hw0)
  intro h0
  rw [h0, mul_zero] at hmul
  exact hrhs hmul.symm

private lemma exists_exterior_deriv_sqrt {p : ℂ[X]} {n : ℕ} (hn : 0 < n) {φ G : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (he : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n)
    (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = 1) (hG' : HasDerivAt G 0 0)
    (hinfty : ∀ᶠ w in Bornology.cobounded ℂ, φ w = w * G w⁻¹) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {w | 1 < ‖w‖} ∧
      (∀ w, 1 < ‖w‖ → g w ^ 2 = deriv φ w) ∧
      Tendsto g (Bornology.cobounded ℂ) (𝓝 1) := by
  let D : Set ℂ := {w : ℂ | 1 < ‖w‖}
  have hD_open : IsOpen D := isOpen_lt continuous_const continuous_norm
  let F : ℂ → ℂ := deriv φ
  have hF_an : AnalyticOnNhd ℂ F D := fun w hw => (hφ w hw).deriv
  have hF_ne : ∀ w ∈ D, F w ≠ 0 := fun w hw => exterior_deriv_ne_zero hn hφ he hw
  have hF_lim : Tendsto F (Bornology.cobounded ℂ) (𝓝 1) := by
    have hev_an : ∀ᶠ w in Bornology.cobounded ℂ, AnalyticAt ℂ G w⁻¹ :=
      tendsto_inv₀_cobounded.eventually hG.eventually_analyticAt
    obtain ⟨R₀, _, hR₀⟩ := hasBasis_cobounded_norm.eventually_iff.mp
      (hinfty.and (hev_an.and (eventually_cobounded_le_norm (E := ℂ) 2)))
    have hEq : ∀ᶠ w in Bornology.cobounded ℂ, F w = G w⁻¹ - w⁻¹ * deriv G w⁻¹ := by
      filter_upwards [eventually_cobounded_le_norm (E := ℂ) (R₀ + 1)] with w hw
      have hopen : IsOpen {z : ℂ | R₀ < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hw_gt : R₀ < ‖w‖ := lt_of_lt_of_le (lt_add_one R₀) hw
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by
        have := (hR₀ (le_of_lt hw_gt)).2.2; linarith)
      have hev_eq : φ =ᶠ[𝓝 w] fun z => z * G z⁻¹ := by
        filter_upwards [hopen.mem_nhds hw_gt] with z hz
        exact (hR₀ (le_of_lt hz)).1
      have hGa := (hR₀ (le_of_lt hw_gt)).2.1.differentiableAt.hasDerivAt
      have hinv : HasDerivAt (fun z : ℂ => z⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw_ne
      have hd_prod : HasDerivAt (fun z : ℂ => z * G z⁻¹)
          (1 * G w⁻¹ + w * (deriv G w⁻¹ * -(w ^ 2)⁻¹)) w :=
        (hasDerivAt_id w).mul (hGa.comp w hinv)
      have hderiv_eq : F w = 1 * G w⁻¹ + w * (deriv G w⁻¹ * -(w ^ 2)⁻¹) :=
        (hd_prod.congr_of_eventuallyEq hev_eq).deriv
      rw [hderiv_eq]
      field_simp [hw_ne]
      ring
    have hG_lim : Tendsto (fun w : ℂ => G w⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
      rw [← hG0]
      exact hG.continuousAt.tendsto.comp tendsto_inv₀_cobounded
    have hGd_lim : Tendsto (fun w : ℂ => deriv G w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
      have hGa_deriv : ContinuousAt (deriv G) 0 := hG.deriv.continuousAt
      rw [← hG'.deriv]
      exact hGa_deriv.tendsto.comp tendsto_inv₀_cobounded
    have h_rhs : Tendsto (fun w : ℂ => G w⁻¹ - w⁻¹ * deriv G w⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
      simpa using hG_lim.sub (tendsto_inv₀_cobounded.mul hGd_lim)
    exact h_rhs.congr' (hEq.mono fun _ h => h.symm)
  obtain ⟨R₁_raw, _, hR₁_raw⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (hF_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)))
  let R₁ : ℝ := max R₁_raw 2
  have hR₁_gt : 1 < R₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hR₁_ball : ∀ w, R₁ ≤ ‖w‖ → ‖F w - 1‖ < 1 / 2 := fun w hw => by
    simpa only [Complex.dist_eq] using Metric.mem_ball.mp (hR₁_raw ((le_max_left R₁_raw 2).trans hw))
  have hR₁_slit : ∀ w, R₁ ≤ ‖w‖ → F w ∈ Complex.slitPlane := fun w hw =>
    mem_slitPlane_of_norm_sub_one_lt ((hR₁_ball w hw).trans (by norm_num))
  let K : ℝ := R₁ + 1
  have hK_gt : 1 < K := by dsimp [K]; linarith
  let q : ℂ → ℂ := fun z => deriv F z / F z
  have hq_an : AnalyticOnNhd ℂ q D := fun z hz =>
    (hF_an z hz).deriv.div (hF_an z hz) (hF_ne z hz)
  have hq_cont : ContinuousOn q D := hq_an.continuousOn
  have hqd_cont : ContinuousOn (deriv q) D :=
    AnalyticOnNhd.continuousOn (fun z hz => (hq_an z hz).deriv)
  let L : ℂ → ℂ := fun w =>
    Complex.log (F ((K : ℂ) * w)) - ∫ t in (1 : ℝ)..K, w * q ((t : ℂ) * w)
  have hL_deriv : ∀ w₀ ∈ D, HasDerivAt L (q w₀) w₀ := by
    intro w₀ hw₀
    have hw₀_gt : 1 < ‖w₀‖ := hw₀
    let δ : ℝ := (‖w₀‖ - 1) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let s : Set ℂ := Metric.closedBall w₀ δ
    have hs_sub : s ⊆ D := by
      intro w hw
      change 1 < ‖w‖
      have hd : ‖w₀ - w‖ ≤ δ := by
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_closedBall.mp hw
      have := norm_sub_norm_le w₀ w
      dsimp [δ] at hd ⊢; linarith [hw₀_gt]
    have hmul_in : ∀ t ∈ Icc (1 : ℝ) K, ∀ w ∈ s, (t : ℂ) * w ∈ D := by
      intro t ht w hw
      change 1 < ‖(t : ℂ) * w‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le ht.1)]
      exact (hs_sub hw).trans_le (le_mul_of_one_le_left (norm_nonneg _) ht.1)
    let Kset : Set (ℝ × ℂ) := Icc (1 : ℝ) K ×ˢ s
    have hKset_cpt : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall w₀ δ)
    let ψ : ℝ × ℂ → ℝ := fun p => ‖q ((p.1 : ℂ) * p.2) + (p.1 : ℂ) * p.2 * deriv q ((p.1 : ℂ) * p.2)‖
    have hψ_cont : ContinuousOn ψ Kset := by
      have hmap : ContinuousOn (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) Kset := by
        refine Continuous.continuousOn ?_; fun_prop
      have hmaps : MapsTo (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) Kset D :=
        fun p hp => hmul_in p.1 hp.1 p.2 hp.2
      exact ((hq_cont.comp hmap hmaps).add (hmap.mul (hqd_cont.comp hmap hmaps))).norm
    obtain ⟨M, hM⟩ := hKset_cpt.exists_bound_of_continuousOn hψ_cont
    let F_int : ℂ → ℝ → ℂ := fun w t => w * q ((t : ℂ) * w)
    let F'_int : ℂ → ℝ → ℂ := fun w t => q ((t : ℂ) * w) + (t : ℂ) * w * deriv q ((t : ℂ) * w)
    have h_meas_int : ∀ x ∈ s, ContinuousOn (fun t : ℝ => F_int x t) (Icc 1 K) := by
      intro x hx
      have hmap : ContinuousOn (fun t : ℝ => (t : ℂ) * x) (Icc 1 K) := by
        refine Continuous.continuousOn ?_; fun_prop
      have hmaps : MapsTo (fun t : ℝ => (t : ℂ) * x) (Icc 1 K) D :=
        fun t ht => hmul_in t ht x hx
      exact continuousOn_const.mul (hq_cont.comp hmap hmaps)
    have hs_nhds : s ∈ 𝓝 w₀ := Metric.closedBall_mem_nhds w₀ hδ
    have hF_meas : ∀ᶠ x in 𝓝 w₀, AEStronglyMeasurable (F_int x) (volume.restrict (Set.uIoc 1 K)) := by
      filter_upwards [hs_nhds] with x hx
      rw [Set.uIoc_of_le hK_gt.le]
      exact ((h_meas_int x hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_int : IntervalIntegrable (F_int w₀) volume 1 K :=
      (h_meas_int w₀ (Metric.mem_closedBall_self hδ.le)).intervalIntegrable_of_Icc hK_gt.le
    have hF'_meas : AEStronglyMeasurable (F'_int w₀) (volume.restrict (Set.uIoc 1 K)) := by
      rw [Set.uIoc_of_le hK_gt.le]
      have hcont' : ContinuousOn (F'_int w₀) (Icc 1 K) := by
        intro t ht
        have := hψ_cont ⟨t, w₀⟩ ⟨ht, Metric.mem_closedBall_self hδ.le⟩
        have hmap : ContinuousOn (fun τ : ℝ => (τ : ℂ) * w₀) (Icc 1 K) := by
          refine Continuous.continuousOn ?_; fun_prop
        have hmaps : MapsTo (fun τ : ℝ => (τ : ℂ) * w₀) (Icc 1 K) D :=
          fun τ hτ => hmul_in τ hτ w₀ (Metric.mem_closedBall_self hδ.le)
        exact ((hq_cont.comp hmap hmaps).add (hmap.mul (hqd_cont.comp hmap hmaps))) t ht
      exact (hcont'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 1 K → ∀ x ∈ s, ‖F'_int x t‖ ≤ M := by
      refine Eventually.of_forall fun t ht x hx => ?_
      rw [Set.uIoc_of_le hK_gt.le] at ht
      have h := hM (t, x) ⟨Ioc_subset_Icc_self ht, hx⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
      exact h
    have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc 1 K → ∀ x ∈ s, HasDerivAt (fun w => F_int w t) (F'_int x t) x := by
      refine Eventually.of_forall fun t ht x hx => ?_
      rw [Set.uIoc_of_le hK_gt.le] at ht
      have hmx := hmul_in t (Ioc_subset_Icc_self ht) x hx
      have hqd := (hq_an ((t : ℂ) * x) hmx).differentiableAt.hasDerivAt
      have harg : HasDerivAt (fun w : ℂ => (t : ℂ) * w) (t : ℂ) x := by
        simpa using (hasDerivAt_id x).const_mul (t : ℂ)
      have hcomp := hqd.comp x harg
      exact ((hasDerivAt_id x).mul hcomp).congr_deriv (by dsimp [F'_int]; ring)
    have hLeib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
    have hFTC : ∫ t in (1 : ℝ)..K, F'_int w₀ t = (K : ℂ) * q ((K : ℂ) * w₀) - q w₀ := by
      have hder_t : ∀ t ∈ Set.uIcc 1 K, HasDerivAt (fun τ : ℝ => (τ : ℂ) * q ((τ : ℂ) * w₀)) (F'_int w₀ t) t := by
        intro t ht
        rw [Set.uIcc_of_le hK_gt.le] at ht
        have hmt := hmul_in t ht w₀ (Metric.mem_closedBall_self hδ.le)
        have hqd := (hq_an ((t : ℂ) * w₀) hmt).differentiableAt.hasDerivAt
        have hq_t : HasDerivAt (fun τ : ℝ => q ((τ : ℂ) * w₀)) (deriv q ((t : ℂ) * w₀) * w₀) t := by
          have h1 : HasDerivAt (fun z : ℂ => z * w₀) w₀ (t : ℂ) := by
            simpa using (hasDerivAt_id (t : ℂ)).mul_const w₀
          exact (hqd.comp (t : ℂ) h1).comp_ofReal
        exact ((Complex.ofRealCLM.hasDerivAt).mul hq_t).congr_deriv (by dsimp [F'_int]; ring)
      have hint_t : IntervalIntegrable (F'_int w₀) volume 1 K := by
        have hmap : ContinuousOn (fun τ : ℝ => (τ : ℂ) * w₀) (Icc 1 K) := by
          refine Continuous.continuousOn ?_; fun_prop
        have hmaps : MapsTo (fun τ : ℝ => (τ : ℂ) * w₀) (Icc 1 K) D :=
          fun τ hτ => hmul_in τ hτ w₀ (Metric.mem_closedBall_self hδ.le)
        exact ((hq_cont.comp hmap hmaps).add (hmap.mul (hqd_cont.comp hmap hmaps))).intervalIntegrable_of_Icc hK_gt.le
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hder_t hint_t
      simpa using heq
    rw [hFTC] at hLeib
    have hKw_norm : R₁ ≤ ‖(K : ℂ) * w₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hK_gt)]
      nlinarith [hw₀_gt]
    have hKw_in : (K : ℂ) * w₀ ∈ D := by
      change 1 < ‖(K : ℂ) * w₀‖; linarith
    have hlog_d : HasDerivAt (fun w : ℂ => Complex.log (F ((K : ℂ) * w)))
        ((K : ℂ) * q ((K : ℂ) * w₀)) w₀ := by
      have hlog := Complex.hasDerivAt_log (hR₁_slit _ hKw_norm)
      have hF' := (hF_an _ hKw_in).differentiableAt.hasDerivAt
      have hmul' : HasDerivAt (fun w : ℂ => (K : ℂ) * w) (K : ℂ) w₀ := by
        simpa using (hasDerivAt_id w₀).const_mul (K : ℂ)
      have hcomp : HasDerivAt (fun w : ℂ => Complex.log (F ((K : ℂ) * w)))
          ((F ((K : ℂ) * w₀))⁻¹ * (deriv F ((K : ℂ) * w₀) * (K : ℂ))) w₀ :=
        hlog.comp_of_eq w₀ (hF'.comp_of_eq w₀ hmul' rfl) rfl
      exact hcomp.congr_deriv (by dsimp [q]; ring)
    exact (hlog_d.sub hLeib).congr_deriv (by ring)
  let H : ℂ → ℂ := fun w => F w * Complex.exp (-L w)
  have hH_deriv : ∀ w ∈ D, HasDerivAt H 0 w := by
    intro w hw
    have hFd := (hF_an w hw).differentiableAt.hasDerivAt
    have hLd := hL_deriv w hw
    have hEd := hLd.neg.cexp
    exact (hFd.mul hEd).congr_deriv (by dsimp [q]; field_simp [hF_ne w hw]; ring)
  have hL_large : ∀ w, R₁ ≤ ‖w‖ → L w = Complex.log (F w) := by
    intro w hw
    have hder_t : ∀ t ∈ Set.uIcc 1 K, HasDerivAt (fun τ : ℝ => Complex.log (F ((τ : ℂ) * w)))
        (w * q ((t : ℂ) * w)) t := by
      intro t ht
      rw [Set.uIcc_of_le hK_gt.le] at ht
      have htn : R₁ ≤ ‖(t : ℂ) * w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le ht.1)]
        exact hw.trans (le_mul_of_one_le_left (norm_nonneg _) ht.1)
      have htd : (t : ℂ) * w ∈ D := by change 1 < ‖(t : ℂ) * w‖; linarith
      have hF' := (hF_an _ htd).differentiableAt.hasDerivAt
      have harg : HasDerivAt (fun τ : ℝ => (τ : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const w
      have hlog := Complex.hasDerivAt_log (hR₁_slit _ htn)
      exact (hlog.comp t ((hF'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t harg)).congr_deriv
        (by dsimp [q]; ring)
    have hint_t : IntervalIntegrable (fun τ : ℝ => w * q ((τ : ℂ) * w)) volume 1 K := by
      have hmap : ContinuousOn (fun τ : ℝ => (τ : ℂ) * w) (Icc 1 K) := by
        refine Continuous.continuousOn ?_; fun_prop
      have hmaps : MapsTo (fun τ : ℝ => (τ : ℂ) * w) (Icc 1 K) D := by
        intro τ hτ; change 1 < ‖(τ : ℂ) * w‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hτ.1)]
        have h1 : 1 < ‖w‖ := by linarith
        exact h1.trans_le (le_mul_of_one_le_left (norm_nonneg _) hτ.1)
      exact (continuousOn_const.mul (hq_cont.comp hmap hmaps)).intervalIntegrable_of_Icc hK_gt.le
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder_t hint_t
    dsimp [L]
    rw [hFTC]
    simp
  have hH_large : ∀ w, R₁ ≤ ‖w‖ → H w = 1 := by
    intro w hw
    dsimp [H]
    rw [hL_large w hw, Complex.exp_neg, Complex.exp_log (hF_ne w (by change 1 < ‖w‖; linarith))]
    exact mul_inv_cancel₀ (hF_ne w (by change 1 < ‖w‖; linarith))
  have hH_one : ∀ w ∈ D, H w = 1 := by
    intro w hw
    by_cases hwr : R₁ ≤ ‖w‖
    · exact hH_large w hwr
    push_neg at hwr
    have hw_pos : 0 < ‖w‖ := zero_lt_one.trans hw
    let u : ℂ := ((‖w‖ : ℂ)⁻¹) * w
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos,
        inv_mul_cancel₀ hw_pos.ne']
    have h_ray : ∀ t ∈ Set.uIcc ‖w‖ R₁,
        HasDerivAt (fun τ : ℝ => H ((τ : ℂ) * u)) 0 t := by
      intro t ht
      rw [Set.uIcc_of_le hwr.le] at ht
      have htd : (t : ℂ) * u ∈ D := by
        change 1 < ‖(t : ℂ) * u‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one,
          abs_of_pos (hw_pos.trans_le ht.1)]
        exact hw.trans_le ht.1
      have h1 : HasDerivAt (fun z : ℂ => z * u) u (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).mul_const u
      simpa using ((hH_deriv _ htd).comp (t : ℂ) h1).comp_ofReal
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt h_ray (intervalIntegrable_const)
    simp only [intervalIntegral.integral_zero] at hFTC
    have huR : ‖(R₁ : ℂ) * u‖ = R₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hR₁_gt), hu_norm, mul_one]
    have huw : (‖w‖ : ℂ) * u = w := by
      dsimp [u]; rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw_pos.ne'), one_mul]
    rw [huw] at hFTC
    have hR := hH_large ((R₁ : ℂ) * u) (le_of_eq huR.symm)
    rw [hR] at hFTC
    exact (sub_eq_zero.mp hFTC.symm).symm
  let g : ℂ → ℂ := fun w => Complex.exp (L w / 2)
  refine ⟨g, ?_, ?_, ?_⟩
  · have hL_diff : DifferentiableOn ℂ L D := fun w hw => (hL_deriv w hw).differentiableAt.differentiableWithinAt
    have hL_an : AnalyticOnNhd ℂ L D := hL_diff.analyticOnNhd hD_open
    exact fun w hw => ((hL_an w hw).div analyticAt_const two_ne_zero).cexp
  · intro w hw
    dsimp [g]
    rw [← Complex.exp_nat_mul, show (2 : ℕ) * (L w / 2) = L w by ring]
    have h1 := hH_one w hw
    dsimp [H] at h1
    rw [Complex.exp_neg] at h1
    have h2 : F w = Complex.exp (L w) := by
      calc F w = F w * ((Complex.exp (L w))⁻¹ * Complex.exp (L w)) := by
            rw [inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
        _ = (F w * (Complex.exp (L w))⁻¹) * Complex.exp (L w) := (mul_assoc _ _ _).symm
        _ = 1 * Complex.exp (L w) := by rw [h1]
        _ = Complex.exp (L w) := one_mul _
    exact h2.symm
  · have hg_lim : Tendsto (fun w : ℂ => Complex.exp (Complex.log (F w) / 2))
        (Bornology.cobounded ℂ) (𝓝 1) := by
      have hlog_cont : ContinuousAt Complex.log 1 :=
        (Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt
      have hlog_lim : Tendsto (fun w : ℂ => Complex.log (F w)) (Bornology.cobounded ℂ) (𝓝 0) := by
        rw [← Complex.log_one]
        exact hlog_cont.tendsto.comp hF_lim
      simpa using (hlog_lim.div_const 2).cexp
    refine hg_lim.congr' ?_
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) R₁] with w hw
    dsimp [g]; rw [hL_large w hw]

private noncomputable def gridPt (a b : ℝ) (M k : ℕ) : ℝ :=
  a + ((k : ℝ) / (M : ℝ)) * (b - a)

private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

private lemma gridPt_self (a b : ℝ) {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  simp [gridPt, div_self (Nat.cast_ne_zero.mpr hM.ne' : (M : ℝ) ≠ 0)]

private lemma gridPt_lt_succ {a b : ℝ} (hab : a < b) {M k : ℕ} (hM : 0 < M) :
    gridPt a b M k < gridPt a b M (k + 1) := by
  dsimp [gridPt]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hba : 0 < b - a := sub_pos.mpr hab
  have hk : ((k : ℝ) / (M : ℝ)) < (((k + 1 : ℕ) : ℝ) / (M : ℝ)) := by
    apply div_lt_div_of_pos_right _ hM_pos
    exact_mod_cast Nat.lt_succ_self k
  nlinarith

private lemma gridPt_le_of_le {a b : ℝ} (hab : a ≤ b) (M : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    gridPt a b M k ≤ gridPt a b M l := by
  rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hMpos
  · simp [gridPt, ← hM0]
  · dsimp [gridPt]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
    have hk : ((k : ℝ) / (M : ℝ)) ≤ ((l : ℝ) / (M : ℝ)) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hkl) hM_pos.le
    nlinarith [sub_nonneg.mpr hab]

private lemma gridPt_mem_Icc {a b : ℝ} (hab : a ≤ b) {M k : ℕ} (hM : 0 < M) (hk : k ≤ M) :
    gridPt a b M k ∈ Icc a b :=
  ⟨calc a = gridPt a b M 0 := (gridPt_zero a b M).symm
     _ ≤ gridPt a b M k := gridPt_le_of_le hab M (Nat.zero_le k),
   calc gridPt a b M k ≤ gridPt a b M M := gridPt_le_of_le hab M hk
     _ = b := gridPt_self a b hM⟩

private lemma gridPt_step_eq (a b : ℝ) {M k : ℕ} (hM : 0 < M) :
    gridPt a b M (k + 1) - gridPt a b M k = (b - a) / (M : ℝ) := by
  dsimp [gridPt]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  push_cast
  field_simp [hM_ne]
  ring

private lemma Ioc_eq_biUnion_gridPt {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Ioc a b = ⋃ k ∈ Finset.range M, Ioc (gridPt a b M k) (gridPt a b M (k + 1)) := by
  ext t
  simp only [mem_Ioc, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨hat, htb⟩
    have ht_nonneg : 0 ≤ (t - a) / ((b - a) / (M : ℝ)) := by
      have hba : 0 < b - a := sub_pos.mpr (hat.trans_le htb)
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      positivity
    let N : ℕ := Nat.ceil ((t - a) / ((b - a) / (M : ℝ)))
    have hba : 0 < b - a := sub_pos.mpr (hat.trans_le htb)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos hba hM_pos
    have hratio_pos : 0 < (t - a) / ((b - a) / (M : ℝ)) := div_pos (sub_pos.mpr hat) hstep_pos
    have hN_pos : 0 < N := Nat.ceil_pos.mpr hratio_pos
    have hN_le_M : N ≤ M := by
      refine Nat.ceil_le.mpr ?_
      rw [div_div_eq_mul_div, div_le_iff₀ hba]
      have h1 : t - a ≤ b - a := sub_le_sub_right htb a
      nlinarith
    refine ⟨N - 1, by omega, ?_, ?_⟩
    · have hk_lt : ((N - 1 : ℕ) : ℝ) < (t - a) / ((b - a) / (M : ℝ)) := by
        have := Nat.lt_ceil.mp (by omega : N - 1 < N)
        exact this
      dsimp [gridPt]
      rw [lt_div_iff₀ hstep_pos] at hk_lt
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      have hmul : ((N - 1 : ℕ) : ℝ) * ((b - a) / (M : ℝ)) = ((N - 1 : ℕ) : ℝ) / (M : ℝ) * (b - a) := by
        ring
      linarith
    · have h_le : (t - a) / ((b - a) / (M : ℝ)) ≤ (N : ℝ) := Nat.le_ceil _
      rw [show N - 1 + 1 = N by omega]
      dsimp [gridPt]
      rw [div_le_iff₀ hstep_pos] at h_le
      have hmul : (N : ℝ) * ((b - a) / (M : ℝ)) = (N : ℝ) / (M : ℝ) * (b - a) := by ring
      linarith
  · rintro ⟨k, hk, h1, h2⟩
    refine ⟨lt_of_le_of_lt (calc a = gridPt a b M 0 := (gridPt_zero a b M).symm
      _ ≤ gridPt a b M k := gridPt_le_of_le hab M (Nat.zero_le k)) h1, ?_⟩
    exact h2.trans (calc gridPt a b M (k + 1) ≤ gridPt a b M M := gridPt_le_of_le hab M (Nat.succ_le_of_lt hk)
      _ = b := gridPt_self a b hM)

private lemma pairwiseDisjoint_Ioc_gridPt (a b : ℝ) (M : ℕ) :
    Pairwise fun i j : ℕ => Disjoint (Ioc (gridPt a b M i) (gridPt a b M (i + 1)))
      (Ioc (gridPt a b M j) (gridPt a b M (j + 1))) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · apply disjoint_left.mpr
    intro t hi hj
    have hle : gridPt a b M (i + 1) ≤ gridPt a b M j := by
      rcases le_total a b with hab | hba
      · exact gridPt_le_of_le hab M (Nat.succ_le_of_lt hlt)
      · exact absurd (hi.1.trans_le hi.2) (not_lt_of_ge (by
          rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hMpos
          · simp [gridPt, ← hM0]
          · dsimp [gridPt]
            have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
            have hk : ((i : ℝ) / (M : ℝ)) ≤ (((i + 1 : ℕ) : ℝ) / (M : ℝ)) := by
              apply div_le_div_of_nonneg_right _ hM_pos.le; exact_mod_cast Nat.le_succ i
            nlinarith [sub_nonpos.mpr hba]))
    exact (le_trans hi.2 hle).not_gt hj.1
  · exact absurd rfl hij
  · apply disjoint_left.mpr
    intro t hi hj
    have hle : gridPt a b M (j + 1) ≤ gridPt a b M i := by
      rcases le_total a b with hab | hba
      · exact gridPt_le_of_le hab M (Nat.succ_le_of_lt hgt)
      · exact absurd (hi.1.trans_le hi.2) (not_lt_of_ge (by
          rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hMpos
          · simp [gridPt, ← hM0]
          · dsimp [gridPt]
            have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
            have hk : ((i : ℝ) / (M : ℝ)) ≤ (((i + 1 : ℕ) : ℝ) / (M : ℝ)) := by
              apply div_le_div_of_nonneg_right _ hM_pos.le; exact_mod_cast Nat.le_succ i
            nlinarith [sub_nonpos.mpr hba]))
    exact (le_trans hj.2 hle).not_gt hi.1

private lemma exp_mul_I_injOn_Ioo {a b : ℝ} (hba : b - a ≤ 2 * Real.pi) :
    InjOn (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) (Ioo a b) := by
  intro x hx y hy hxy
  have hcm : circleMap 0 1 x = circleMap 0 1 y := by
    simpa [circleMap] using hxy
  exact eq_of_circleMap_eq one_ne_zero (abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) hcm

private lemma exp_mul_I_surj_circle {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), Complex.exp ((t : ℂ) * Complex.I) = w := by
  have hw_sph : w ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hw
  have him : circleMap 0 1 '' Ioc (0 : ℝ) (2 * Real.pi) = Metric.sphere (0 : ℂ) 1 := by
    simp
  obtain ⟨θ, hθ, hθ_eq⟩ := him ▸ hw_sph
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · refine ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, ?_⟩
    simpa [circleMap] using hθ_eq
  · refine ⟨θ, ⟨hθ.1.le, hlt⟩, ?_⟩
    simpa [circleMap] using hθ_eq

private lemma finite_preimage_eval (p : ℂ[X]) (hp : 0 < p.natDegree) (w : ℂ) :
    {z : ℂ | p.eval z = w}.Finite := by
  have hdeg : (p - C w).natDegree = p.natDegree := Polynomial.natDegree_sub_C
  have hne : p - C w ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  refine ((p - C w).roots.toFinset.finite_toSet).subset fun z hz => ?_
  simpa [Polynomial.mem_roots hne, Polynomial.IsRoot, sub_eq_zero] using hz

private def arcSet (p : ℂ[X]) (S : Set ℝ) : Set ℂ :=
  {z : ℂ | ∃ t ∈ S, p.eval z = Complex.exp ((t : ℂ) * Complex.I)}

private lemma arcSet_isClosed {p : ℂ[X]} {S : Set ℝ} (hS : IsClosed S) (hS_bdd : Bornology.IsBounded S) :
    IsClosed (arcSet p S) := by
  rw [Metric.isBounded_iff_subset_closedBall 0] at hS_bdd
  obtain ⟨R, hR⟩ := hS_bdd
  have hS_cpt : IsCompact S := (isCompact_closedBall 0 R).of_isClosed_subset hS hR
  have him_eq : arcSet p S = p.eval ⁻¹' ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' S) := by
    ext z; simp [arcSet, mem_preimage, mem_image, eq_comm]
  rw [him_eq]
  refine (hS_cpt.image (by fun_prop)).isClosed.preimage p.continuous

private lemma arcSet_measurableSet_Ioc {p : ℂ[X]} {u v : ℝ} :
    MeasurableSet (arcSet p (Ioc u v)) := by
  rcases le_or_gt v u with hvu | huv
  · rw [Ioc_eq_empty_of_le hvu]
    simp [arcSet]
  have hIoc : Ioc u v = ⋃ m : ℕ, Icc (u + (v - u) / ((m + 2 : ℕ) : ℝ)) v := by
    ext t; simp only [mem_Ioc, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨hut, htv⟩
      obtain ⟨m, hm⟩ := exists_nat_gt ((v - u) / (t - u))
      refine ⟨m, ?_, htv⟩
      have hpos : 0 < t - u := sub_pos.mpr hut
      have hm2 : (v - u) / (t - u) < ((m + 2 : ℕ) : ℝ) := hm.trans (by push_cast; linarith)
      have hdiv := (div_lt_iff₀' (by positivity : (0 : ℝ) < (m + 2 : ℕ))).mpr
        ((div_lt_iff₀ hpos).mp hm2)
      linarith
    · rintro ⟨m, h1, h2⟩
      have hpos : 0 < (v - u) / ((m + 2 : ℕ) : ℝ) := div_pos (sub_pos.mpr huv) (by positivity)
      exact ⟨by linarith, h2⟩
  have harc_eq : arcSet p (Ioc u v) = ⋃ m : ℕ, arcSet p (Icc (u + (v - u) / ((m + 2 : ℕ) : ℝ)) v) := by
    ext z
    simp only [arcSet, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨t, ht, hpz⟩
      rw [hIoc, mem_iUnion] at ht
      obtain ⟨m, hm⟩ := ht
      exact ⟨m, t, hm, hpz⟩
    · rintro ⟨m, t, hm, hpz⟩
      exact ⟨t, hIoc.symm ▸ mem_iUnion.mpr ⟨m, hm⟩, hpz⟩
  rw [harc_eq]
  exact MeasurableSet.iUnion fun m => (arcSet_isClosed isClosed_Icc isCompact_Icc.isBounded).measurableSet

private lemma lemniscate_inter_re_subset_finset {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.Monic) (hdp : p.natDegree = n) (y : ℝ) :
    ∃ F : Finset ℂ, F.card ≤ 2 * n ∧ {z : ℂ | ‖p.eval z‖ = 1 ∧ z.re = y} ⊆ (F : Set ℂ) := by
  let q₁ : ℂ[X] := C (y : ℂ) + C Complex.I * X
  let q₂ : ℂ[X] := C (y : ℂ) - C Complex.I * X
  let A_poly : ℂ[X] := p.comp q₁
  let B_poly : ℂ[X] := (p.map (starRingEnd ℂ)).comp q₂
  let P_poly : ℂ[X] := A_poly * B_poly - 1
  have hP_eval : ∀ t : ℝ, P_poly.eval (t : ℂ) =
      (‖p.eval ((y : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) - 1 := by
    intro t
    have hA : A_poly.eval (t : ℂ) = p.eval ((y : ℂ) + (t : ℂ) * Complex.I) := by
      simp only [A_poly, q₁, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hB : B_poly.eval (t : ℂ) = starRingEnd ℂ (p.eval ((y : ℂ) + (t : ℂ) * Complex.I)) := by
      have harg : q₂.eval (t : ℂ) = starRingEnd ℂ ((y : ℂ) + (t : ℂ) * Complex.I) := by
        simp only [q₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      have hhom : Polynomial.eval₂ (starRingEnd ℂ) (starRingEnd ℂ ((y : ℂ) + (t : ℂ) * Complex.I)) p =
          starRingEnd ℂ (p.eval ((y : ℂ) + (t : ℂ) * Complex.I)) :=
        (Polynomial.hom_eval₂ p (RingHom.id ℂ) (starRingEnd ℂ) ((y : ℂ) + (t : ℂ) * Complex.I)).symm
      rw [show B_poly.eval (t : ℂ) = (p.map (starRingEnd ℂ)).eval (q₂.eval (t : ℂ)) from
        Polynomial.eval_comp .., harg, Polynomial.eval_map, hhom]
    dsimp [P_poly]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, hA, hB, Complex.mul_conj',
      Complex.ofReal_pow]
  have hP_ne : P_poly ≠ 0 := by
    intro h0
    let S : ℝ := ∑ k ∈ Finset.range n, ‖p.coeff k‖
    let T : ℝ := 2 * S + 3
    have h2T : 2 ≤ T := by
      dsimp [T]; linarith [Finset.sum_nonneg (s := Finset.range n) (fun k _ => norm_nonneg (p.coeff k))]
    have hT_le : T ≤ ‖(y : ℂ) + (T : ℂ) * Complex.I‖ := by
      calc T = |((y : ℂ) + (T : ℂ) * Complex.I).im| := by
            simp [abs_of_pos (by linarith : 0 < T)]
        _ ≤ ‖(y : ℂ) + (T : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    have hz_norm : 1 ≤ ‖(y : ℂ) + (T : ℂ) * Complex.I‖ := by linarith [h2T, hT_le]
    have h1 := monic_eval_div_pow_sub_one_le hn hp hdp hz_norm
    have hpos : 0 < ‖(y : ℂ) + (T : ℂ) * Complex.I‖ := by linarith
    have hS_div : S / ‖(y : ℂ) + (T : ℂ) * Complex.I‖ ≤ 1 / 2 :=
      (div_le_iff₀ hpos).mpr (by dsimp [T] at hT_le; linarith)
    have hlow : 1 / 2 ≤ ‖p.eval ((y : ℂ) + (T : ℂ) * Complex.I) / ((y : ℂ) + (T : ℂ) * Complex.I) ^ n‖ := by
      have := norm_sub_norm_le 1 (p.eval ((y : ℂ) + (T : ℂ) * Complex.I) / ((y : ℂ) + (T : ℂ) * Complex.I) ^ n)
      rw [norm_one, norm_sub_rev] at this; linarith
    rw [norm_div, norm_pow, le_div_iff₀ (pow_pos hpos n)] at hlow
    have hzn : (3 : ℝ) ≤ ‖(y : ℂ) + (T : ℂ) * Complex.I‖ ^ n :=
      (by dsimp [T] at hT_le; linarith [Finset.sum_nonneg (s := Finset.range n) (fun k _ => norm_nonneg (p.coeff k))] : (3 : ℝ) ≤ ‖(y : ℂ) + (T : ℂ) * Complex.I‖).trans (le_self_pow₀ hz_norm (by omega))
    have h_gt1 : 1 < ‖p.eval ((y : ℂ) + (T : ℂ) * Complex.I)‖ := by nlinarith
    have hev0 := congrArg (fun f : ℂ[X] => f.eval (T : ℂ)) h0
    rw [Polynomial.eval_zero, hP_eval T] at hev0
    have hsq1 : (‖p.eval ((y : ℂ) + (T : ℂ) * Complex.I)‖ ^ 2 : ℝ) - 1 = 0 := by
      exact_mod_cast hev0
    nlinarith
  have hP_deg : P_poly.natDegree ≤ 2 * n := by
    have hCIX : (C Complex.I * X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    have hq1 : q₁.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C _).le.trans zero_le_one) hCIX)
    have hq2 : q₂.natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C _).le.trans zero_le_one) hCIX)
    have hA_deg : A_poly.natDegree ≤ n :=
      (Polynomial.natDegree_comp_le).trans (by rw [hdp]; exact (Nat.mul_le_mul_left n hq1).trans_eq (mul_one n))
    have hB_deg : B_poly.natDegree ≤ n :=
      (Polynomial.natDegree_comp_le).trans (by
        have hm : (p.map (starRingEnd ℂ)).natDegree ≤ n := Polynomial.natDegree_map_le.trans_eq hdp
        exact (Nat.mul_le_mul hm hq2).trans_eq (mul_one n))
    have hAB_deg : (A_poly * B_poly).natDegree ≤ 2 * n :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp [hAB_deg])
  let F := P_poly.roots.toFinset.image (fun t : ℂ => (y : ℂ) + t * Complex.I)
  refine ⟨F, ?_, ?_⟩
  · exact (Finset.card_image_le).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P_poly).trans hP_deg))
  · rintro z ⟨hz_n, hz_re⟩
    have hz_eq : z = (y : ℂ) + (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz_re]
    have hroot : (z.im : ℂ) ∈ P_poly.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot, hP_eval z.im]
      rw [← hz_eq, hz_n]; simp
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(z.im : ℂ), hroot, hz_eq.symm⟩)

private lemma lemniscate_inter_im_subset_finset {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.Monic) (hdp : p.natDegree = n) (y : ℝ) :
    ∃ F : Finset ℂ, F.card ≤ 2 * n ∧ {z : ℂ | ‖p.eval z‖ = 1 ∧ z.im = y} ⊆ (F : Set ℂ) := by
  let q₁ : ℂ[X] := X + C ((y : ℂ) * Complex.I)
  let q₂ : ℂ[X] := X - C ((y : ℂ) * Complex.I)
  let A_poly : ℂ[X] := p.comp q₁
  let B_poly : ℂ[X] := (p.map (starRingEnd ℂ)).comp q₂
  let P_poly : ℂ[X] := A_poly * B_poly - 1
  have hP_eval : ∀ t : ℝ, P_poly.eval (t : ℂ) =
      (‖p.eval ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 : ℝ) - 1 := by
    intro t
    have hA : A_poly.eval (t : ℂ) = p.eval ((t : ℂ) + (y : ℂ) * Complex.I) := by
      simp only [A_poly, q₁, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    have hB : B_poly.eval (t : ℂ) = starRingEnd ℂ (p.eval ((t : ℂ) + (y : ℂ) * Complex.I)) := by
      have harg : q₂.eval (t : ℂ) = starRingEnd ℂ ((t : ℂ) + (y : ℂ) * Complex.I) := by
        simp only [q₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      have hhom : Polynomial.eval₂ (starRingEnd ℂ) (starRingEnd ℂ ((t : ℂ) + (y : ℂ) * Complex.I)) p =
          starRingEnd ℂ (p.eval ((t : ℂ) + (y : ℂ) * Complex.I)) :=
        (Polynomial.hom_eval₂ p (RingHom.id ℂ) (starRingEnd ℂ) ((t : ℂ) + (y : ℂ) * Complex.I)).symm
      rw [show B_poly.eval (t : ℂ) = (p.map (starRingEnd ℂ)).eval (q₂.eval (t : ℂ)) from
        Polynomial.eval_comp .., harg, Polynomial.eval_map, hhom]
    dsimp [P_poly]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, hA, hB, Complex.mul_conj',
      Complex.ofReal_pow]
  have hP_ne : P_poly ≠ 0 := by
    intro h0
    let S : ℝ := ∑ k ∈ Finset.range n, ‖p.coeff k‖
    let T : ℝ := 2 * S + 3
    have h2T : 2 ≤ T := by
      dsimp [T]; linarith [Finset.sum_nonneg (s := Finset.range n) (fun k _ => norm_nonneg (p.coeff k))]
    have hT_le : T ≤ ‖(T : ℂ) + (y : ℂ) * Complex.I‖ := by
      calc T = |((T : ℂ) + (y : ℂ) * Complex.I).re| := by
            simp [abs_of_pos (by linarith : 0 < T)]
        _ ≤ ‖(T : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    have hz_norm : 1 ≤ ‖(T : ℂ) + (y : ℂ) * Complex.I‖ := by linarith [h2T, hT_le]
    have h1 := monic_eval_div_pow_sub_one_le hn hp hdp hz_norm
    have hpos : 0 < ‖(T : ℂ) + (y : ℂ) * Complex.I‖ := by linarith
    have hS_div : S / ‖(T : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 / 2 :=
      (div_le_iff₀ hpos).mpr (by dsimp [T] at hT_le; linarith)
    have hlow : 1 / 2 ≤ ‖p.eval ((T : ℂ) + (y : ℂ) * Complex.I) / ((T : ℂ) + (y : ℂ) * Complex.I) ^ n‖ := by
      have := norm_sub_norm_le 1 (p.eval ((T : ℂ) + (y : ℂ) * Complex.I) / ((T : ℂ) + (y : ℂ) * Complex.I) ^ n)
      rw [norm_one, norm_sub_rev] at this; linarith
    rw [norm_div, norm_pow, le_div_iff₀ (pow_pos hpos n)] at hlow
    have hzn : (3 : ℝ) ≤ ‖(T : ℂ) + (y : ℂ) * Complex.I‖ ^ n :=
      (by dsimp [T] at hT_le; linarith [Finset.sum_nonneg (s := Finset.range n) (fun k _ => norm_nonneg (p.coeff k))] : (3 : ℝ) ≤ ‖(T : ℂ) + (y : ℂ) * Complex.I‖).trans (le_self_pow₀ hz_norm (by omega))
    have h_gt1 : 1 < ‖p.eval ((T : ℂ) + (y : ℂ) * Complex.I)‖ := by nlinarith
    have hev0 := congrArg (fun f : ℂ[X] => f.eval (T : ℂ)) h0
    rw [Polynomial.eval_zero, hP_eval T] at hev0
    have hsq1 : (‖p.eval ((T : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 : ℝ) - 1 = 0 := by
      exact_mod_cast hev0
    nlinarith
  have hP_deg : P_poly.natDegree ≤ 2 * n := by
    have hq1 : q₁.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le ((Polynomial.natDegree_C _).le.trans zero_le_one))
    have hq2 : q₂.natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le ((Polynomial.natDegree_C _).le.trans zero_le_one))
    have hA_deg : A_poly.natDegree ≤ n :=
      (Polynomial.natDegree_comp_le).trans (by rw [hdp]; exact (Nat.mul_le_mul_left n hq1).trans_eq (mul_one n))
    have hB_deg : B_poly.natDegree ≤ n :=
      (Polynomial.natDegree_comp_le).trans (by
        have hm : (p.map (starRingEnd ℂ)).natDegree ≤ n := Polynomial.natDegree_map_le.trans_eq hdp
        exact (Nat.mul_le_mul hm hq2).trans_eq (mul_one n))
    have hAB_deg : (A_poly * B_poly).natDegree ≤ 2 * n :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp [hAB_deg])
  let F := P_poly.roots.toFinset.image (fun t : ℂ => t + (y : ℂ) * Complex.I)
  refine ⟨F, ?_, ?_⟩
  · exact (Finset.card_image_le).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P_poly).trans hP_deg))
  · rintro z ⟨hz_n, hz_im⟩
    have hz_eq : z = (z.re : ℂ) + (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz_im]
    have hroot : (z.re : ℂ) ∈ P_poly.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot, hP_eval z.re]
      rw [← hz_eq, hz_n]; simp
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(z.re : ℂ), hroot, hz_eq.symm⟩)

private lemma monic_sub_eval_le_exists_root {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.Monic) (hdp : p.natDegree = n) (z w : ℂ) :
    ∃ r ∈ (p - C w).roots.toFinset, ‖z - r‖ ^ n ≤ ‖p.eval z - w‖ := by
  have hdeg : (p - C w).natDegree = n := by rw [Polynomial.natDegree_sub_C, hdp]
  have hmon : (p - C w).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_sub,
      Polynomial.coeff_C, if_neg (by omega : n ≠ 0), sub_zero]
    simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
  have hspl : (p - C w).Splits := IsAlgClosed.splits _
  have hcard : (p - C w).roots.card = n := by rw [← hdeg]; exact IsAlgClosed.card_roots_eq_natDegree
  have hne : (p - C w).roots ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  have hprod : p - C w = ((p - C w).roots.map fun r => X - C r).prod := by
    have h := hspl.eq_prod_roots
    rw [hmon.leadingCoeff, Polynomial.C_1, one_mul] at h
    exact h
  have hev : p.eval z - w = ((p - C w).roots.map fun r => z - r).prod := by
    calc p.eval z - w = (p - C w).eval z := by simp
      _ = ((p - C w).roots.map fun r => z - r).prod := by
        conv_lhs => rw [hprod]
        rw [Polynomial.eval_multiset_prod, Multiset.map_map]
        simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hne_fin : (p - C w).roots.toFinset.Nonempty := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨r, Multiset.mem_toFinset.mpr hr⟩
  obtain ⟨r₀, hr₀_fin, hmin_fin⟩ := (p - C w).roots.toFinset.exists_min_image (fun r : ℂ => ‖z - r‖) hne_fin
  have hr₀ : r₀ ∈ (p - C w).roots := Multiset.mem_toFinset.mp hr₀_fin
  have hmin : ∀ r ∈ (p - C w).roots, ‖z - r₀‖ ≤ ‖z - r‖ := fun r hr =>
    hmin_fin r (Multiset.mem_toFinset.mpr hr)
  refine ⟨r₀, Multiset.mem_toFinset.mpr hr₀, ?_⟩
  have hnorm_m : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map norm).prod := by
    intro m; induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  rw [hev, hnorm_m, Multiset.map_map]
  calc ‖z - r₀‖ ^ n
      = ‖z - r₀‖ ^ (p - C w).roots.card := by rw [hcard]
    _ = ((p - C w).roots.map fun _ => ‖z - r₀‖).prod := by simp
    _ ≤ ((p - C w).roots.map (fun r => ‖z - r‖)).prod := by
        have hpr : ∀ s : Multiset ℂ, (∀ r ∈ s, ‖z - r₀‖ ≤ ‖z - r‖) →
            (s.map fun _ => ‖z - r₀‖).prod ≤ (s.map fun r => ‖z - r‖).prod := by
          intro s; induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons a s ih =>
            intro h
            simp only [Multiset.map_cons, Multiset.prod_cons]
            exact mul_le_mul (h a (Multiset.mem_cons_self a s))
              (ih fun r hr => h r (Multiset.mem_cons_of_mem hr))
              (Multiset.prod_nonneg fun x hx => by
                rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact norm_nonneg _)
              (norm_nonneg _)
        exact hpr _ hmin

private lemma sum_integral_abs_deriv_le {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hc : ContinuousOn f' (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ∫ t in a..b, |f' t| ≤ (∑ r ∈ Finset.range K, |f (gridPt a b K (r + 1)) - f (gridPt a b K r)|) + ε := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (b - a)) (div_pos hε hba)
  let K₀ : ℕ := Nat.ceil ((b - a) / δ) + 1
  refine ⟨K₀, Nat.succ_pos _, fun K hK => ?_⟩
  have hK_pos : 0 < K := lt_of_lt_of_le (Nat.succ_pos _) hK
  have hstep_lt : (b - a) / (K : ℝ) < δ := by
    have hK0_lt : (b - a) / δ < (K : ℝ) := by
      have h1 : (b - a) / δ ≤ Nat.ceil ((b - a) / δ) := Nat.le_ceil _
      have h2 : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
      dsimp [K₀] at h2; push_cast at h2; linarith
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)]
    rw [div_lt_iff₀ hδ] at hK0_lt
    linarith
  have hadj : ∫ t in a..b, |f' t| =
      ∑ r ∈ Finset.range K, ∫ t in (gridPt a b K r)..(gridPt a b K (r + 1)), |f' t| := by
    have hint_r : ∀ r < K, IntervalIntegrable (fun t => |f' t|) volume (gridPt a b K r) (gridPt a b K (r + 1)) :=
      fun r hr =>
        (hc.abs.mono (Icc_subset_Icc (gridPt_mem_Icc hab.le hK_pos (Nat.le_of_lt hr)).1
          (gridPt_mem_Icc hab.le hK_pos hr).2)).intervalIntegrable_of_Icc
          (gridPt_le_of_le hab.le K (Nat.le_succ r))
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint_r
    rw [gridPt_zero a b K, gridPt_self a b hK_pos] at hsplit
    exact hsplit.symm
  have hterm : ∀ r ∈ Finset.range K,
      ∫ t in (gridPt a b K r)..(gridPt a b K (r + 1)), |f' t| ≤
        |f (gridPt a b K (r + 1)) - f (gridPt a b K r)| + ε / (K : ℝ) := by
    intro r hr
    have hr_lt : r < K := Finset.mem_range.mp hr
    let yr := gridPt a b K r
    let yr1 := gridPt a b K (r + 1)
    have hyr_le : yr ≤ yr1 := gridPt_le_of_le hab.le K (Nat.le_succ r)
    have hsub_ab : Icc yr yr1 ⊆ Icc a b :=
      Icc_subset_Icc (gridPt_mem_Icc hab.le hK_pos hr_lt.le).1 (gridPt_mem_Icc hab.le hK_pos hr_lt).2
    have hd_sub : ∀ t ∈ Set.uIcc yr yr1, HasDerivAt f (f' t) t := by
      intro t ht; rw [Set.uIcc_of_le hyr_le] at ht; exact hd t (hsub_ab ht)
    have hint_f' : IntervalIntegrable f' volume yr yr1 :=
      (hc.mono hsub_ab).intervalIntegrable_of_Icc hyr_le
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sub hint_f'
    by_cases hpos : ∀ t ∈ Icc yr yr1, 0 ≤ f' t
    · have hcongr : ∫ t in yr..yr1, |f' t| = ∫ t in yr..yr1, f' t := by
        refine intervalIntegral.integral_congr_ae ?_
        exact Eventually.of_forall fun t ht => by
          rw [Set.uIoc_of_le hyr_le] at ht; exact abs_of_nonneg (hpos t (Ioc_subset_Icc_self ht))
      rw [hcongr, hFTC]
      linarith [le_abs_self (f yr1 - f yr), show (0 : ℝ) ≤ ε / (K : ℝ) by positivity]
    · by_cases hneg : ∀ t ∈ Icc yr yr1, f' t ≤ 0
      · have hcongr : ∫ t in yr..yr1, |f' t| = ∫ t in yr..yr1, -f' t := by
          refine intervalIntegral.integral_congr_ae ?_
          exact Eventually.of_forall fun t ht => by
            rw [Set.uIoc_of_le hyr_le] at ht; exact abs_of_nonpos (hneg t (Ioc_subset_Icc_self ht))
        rw [hcongr, intervalIntegral.integral_neg, hFTC]
        linarith [neg_le_abs (f yr1 - f yr), show (0 : ℝ) ≤ ε / (K : ℝ) by positivity]
      · push_neg at hpos hneg
        obtain ⟨t₁, ht₁, ht₁_lt⟩ := hpos
        obtain ⟨t₂, ht₂, ht₂_gt⟩ := hneg
        obtain ⟨t₀, ht₀, ht₀_eq⟩ : ∃ t₀ ∈ Icc yr yr1, f' t₀ = 0 := by
          rcases le_total t₁ t₂ with h12 | h21
          · have hmem : (0 : ℝ) ∈ Icc (f' t₁) (f' t₂) := ⟨ht₁_lt.le, ht₂_gt.le⟩
            obtain ⟨t₀, ht₀', hfeq⟩ := intermediate_value_Icc h12 (hc.mono (Icc_subset_Icc (hsub_ab ht₁).1 (hsub_ab ht₂).2)) hmem
            exact ⟨t₀, ⟨ht₁.1.trans ht₀'.1, ht₀'.2.trans ht₂.2⟩, hfeq⟩
          · have hmem : (0 : ℝ) ∈ Icc (f' t₁) (f' t₂) := ⟨ht₁_lt.le, ht₂_gt.le⟩
            obtain ⟨t₀, ht₀', hfeq⟩ := intermediate_value_Icc' h21 (hc.mono (Icc_subset_Icc (hsub_ab ht₂).1 (hsub_ab ht₁).2)) hmem
            exact ⟨t₀, ⟨ht₂.1.trans ht₀'.1, ht₀'.2.trans ht₁.2⟩, hfeq⟩
        have hbnd_step : ∀ t ∈ Icc yr yr1, |f' t| ≤ ε / (b - a) := by
          intro t ht
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq]
            have h1 : |t - t₀| ≤ yr1 - yr := abs_le.mpr ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
            have hstep : yr1 - yr = (b - a) / (K : ℝ) := gridPt_step_eq a b hK_pos
            linarith
          have hlt := hδ_unif t (hsub_ab ht) t₀ (hsub_ab ht₀) hdist
          rw [Real.dist_eq, ht₀_eq, sub_zero] at hlt
          exact hlt.le
        have hint_le : ∫ t in yr..yr1, |f' t| ≤ ∫ _ in yr..yr1, (ε / (b - a)) :=
          intervalIntegral.integral_mono_on hyr_le ((hc.abs.mono hsub_ab).intervalIntegrable_of_Icc hyr_le)
            intervalIntegrable_const hbnd_step
        rw [intervalIntegral.integral_const, smul_eq_mul, gridPt_step_eq a b hK_pos] at hint_le
        have hcalc : ((b - a) / (K : ℝ)) * (ε / (b - a)) = ε / (K : ℝ) := by
          field_simp [hba.ne', (Nat.cast_pos.mpr hK_pos).ne']
        rw [hcalc] at hint_le
        linarith [abs_nonneg (f yr1 - f yr)]
  rw [hadj]
  calc ∑ r ∈ Finset.range K, ∫ t in (gridPt a b K r)..(gridPt a b K (r + 1)), |f' t|
      ≤ ∑ r ∈ Finset.range K, (|f (gridPt a b K (r + 1)) - f (gridPt a b K r)| + ε / (K : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (∑ r ∈ Finset.range K, |f (gridPt a b K (r + 1)) - f (gridPt a b K r)|) + (K : ℝ) * (ε / (K : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (∑ r ∈ Finset.range K, |f (gridPt a b K (r + 1)) - f (gridPt a b K r)|) + ε := by
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hK_pos.ne')]

private noncomputable def critVals_finset (p : ℂ[X]) : Finset ℂ :=
  by classical exact p.derivative.roots.toFinset.image p.eval

private lemma mem_critVals_finset {p : ℂ[X]} (hp' : p.derivative ≠ 0) {w : ℂ} :
    w ∈ critVals_finset p ↔ ∃ z : ℂ, p.derivative.eval z = 0 ∧ p.eval z = w := by
  classical
  simp [critVals_finset, Polynomial.mem_roots hp', Polynomial.IsRoot]

private noncomputable def badAngles_finset (p : ℂ[X]) : Finset ℝ := by
  classical
  exact ((critVals_finset p).image fun w : ℂ =>
    if hw : ‖w‖ = 1 then (exp_mul_I_surj_circle hw).choose else 0).filter
      fun t : ℝ => 0 < t ∧ t < 2 * Real.pi

private lemma badAngles_finset_subset_Ioo (p : ℂ[X]) :
    ∀ t ∈ badAngles_finset p, t ∈ Ioo 0 (2 * Real.pi) := by
  classical
  intro t ht
  exact (Finset.mem_filter.mp ht).2

private lemma not_mem_critVals_of_not_mem_badAngles {p : ℂ[X]} {t : ℝ}
    (ht_in : t ∈ Ioo 0 (2 * Real.pi)) (ht_not : t ∉ badAngles_finset p) :
    Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset p := by
  classical
  intro hcrit
  have hnorm : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  let t₀ := (exp_mul_I_surj_circle hnorm).choose
  have ht₀_spec := (exp_mul_I_surj_circle hnorm).choose_spec
  have ht₀_eq : t₀ = t := by
    have hcm : circleMap 0 1 t₀ = circleMap 0 1 t := by
      simpa [circleMap, t₀] using ht₀_spec.2
    exact eq_of_circleMap_eq one_ne_zero
      (abs_lt.mpr ⟨by linarith [ht₀_spec.1.1, ht_in.2], by linarith [ht₀_spec.1.2, ht_in.1]⟩) hcm
  apply ht_not
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Complex.exp ((t : ℂ) * Complex.I), hcrit, ?_⟩, ht_in⟩
  simp only [dif_pos hnorm]
  exact ht₀_eq

private lemma regularFiberChart {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.Monic) (hdp : p.natDegree = n)
    {w₀ : ℂ} (hreg : ∀ z : ℂ, p.eval z = w₀ → p.derivative.eval z ≠ 0) :
    ∃ (δ ρ : ℝ) (z_rt : Fin n → ℂ) (g : Fin n → ℂ → ℂ),
      0 < δ ∧ 0 < ρ ∧
      (∀ j : Fin n, p.eval (z_rt j) = w₀) ∧
      Pairwise (fun i j => Disjoint (Metric.ball (z_rt i) ρ) (Metric.ball (z_rt j) ρ)) ∧
      (∀ z : ℂ, p.eval z ∈ Metric.ball w₀ δ → ∃ j : Fin n, z ∈ Metric.ball (z_rt j) ρ) ∧
      (∀ j : Fin n, MapsTo (g j) (Metric.ball w₀ δ) (Metric.ball (z_rt j) ρ)) ∧
      (∀ j : Fin n, ∀ w ∈ Metric.ball w₀ δ, p.eval (g j w) = w) ∧
      (∀ j : Fin n, ∀ z ∈ Metric.ball (z_rt j) ρ, p.eval z ∈ Metric.ball w₀ δ → g j (p.eval z) = z) ∧
      (∀ j : Fin n, ContinuousOn (g j) (Metric.ball w₀ δ)) ∧
      (∀ j : Fin n, ∀ w ∈ Metric.ball w₀ δ, HasDerivAt (g j) ((p.derivative.eval (g j w))⁻¹) w) := by
  classical
  let f : ℂ[X] := p - C w₀
  have hf_deg : f.natDegree = n := by dsimp [f]; rw [Polynomial.natDegree_sub_C, hdp]
  have hf_mon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg, Polynomial.coeff_sub,
      Polynomial.coeff_C, if_neg (by omega : n ≠ 0), sub_zero]
    simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
  have hf_spl : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = n := by rw [← hf_deg]; exact IsAlgClosed.card_roots_eq_natDegree
  have hnodup : f.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    by_contra! hgt
    have hz1 : z ∈ f.roots := Multiset.count_pos.mp (by omega)
    let s₁ := f.roots.erase z
    have hs₁ : f.roots = z ::ₘ s₁ := (Multiset.cons_erase hz1).symm
    have hz2 : z ∈ s₁ := by
      have hc1 : s₁.count z = f.roots.count z - 1 := Multiset.count_erase_self z f.roots
      exact Multiset.count_pos.mp (by omega)
    let s₂ := s₁.erase z
    have hs₂ : s₁ = z ::ₘ s₂ := (Multiset.cons_erase hz2).symm
    have hf_prod : f = (f.roots.map fun r => X - C r).prod := by
      have h := hf_spl.eq_prod_roots
      rw [hf_mon.leadingCoeff, Polynomial.C_1, one_mul] at h
      exact h
    rw [hs₁, hs₂, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons] at hf_prod
    let Q := (s₂.map (fun r => X - C r)).prod
    have hfd : f.derivative = (X - C z) * Q + (X - C z) * ((X - C z) * Q).derivative := by
      rw [hf_prod]
      simp [Q, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C]
    have hz_rt : p.eval z = w₀ := by
      have : f.eval z = 0 := (Polynomial.mem_roots hf_mon.ne_zero).mp hz1
      simpa [f, sub_eq_zero] using this
    have hpz_d : p.derivative.eval z = 0 := by
      have heq_d : f.derivative = p.derivative := by dsimp [f]; simp
      rw [← heq_d, hfd]
      simp
    exact hreg z hz_rt hpz_d
  have hfin_card : f.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  let eqv := (Fintype.equivFinOfCardEq (by simpa using hfin_card : Fintype.card f.roots.toFinset = n)).symm
  let z_rt : Fin n → ℂ := fun j => (eqv j).1
  have hz_rt_eval : ∀ j : Fin n, p.eval (z_rt j) = w₀ := fun j => by
    have hm := Multiset.mem_toFinset.mp (eqv j).2
    simpa [f, sub_eq_zero] using (Polynomial.mem_roots hf_mon.ne_zero).mp hm
  have hz_inj : Function.Injective z_rt := fun i j hij =>
    eqv.injective (Subtype.ext hij)
  have h_e : ∀ j : Fin n, ∃ e : OpenPartialHomeomorph ℂ ℂ,
      (e : ℂ → ℂ) = p.eval ∧ z_rt j ∈ e.source ∧ w₀ ∈ e.target := by
    intro j
    have hpd : p.derivative.eval (z_rt j) ≠ 0 := hreg (z_rt j) (hz_rt_eval j)
    have hstrict := (p.hasStrictDerivAt (z_rt j)).hasStrictFDerivAt_equiv hpd
    refine ⟨hstrict.toOpenPartialHomeomorph p.eval, rfl,
      hstrict.mem_toOpenPartialHomeomorph_source, ?_⟩
    simpa [hz_rt_eval j] using hstrict.image_mem_toOpenPartialHomeomorph_target
  choose e he_coe he_src he_tgt using h_e
  have h_rho : ∃ ρ > 0,
      (∀ i j : Fin n, i ≠ j → 2 * ρ < dist (z_rt i) (z_rt j)) ∧
      (∀ j : Fin n, Metric.ball (z_rt j) ρ ⊆ (e j).source) ∧
      (∀ j : Fin n, ∀ z ∈ Metric.ball (z_rt j) ρ, p.derivative.eval z ≠ 0) := by
    have h_each : ∀ j : Fin n, ∃ ρ_j > 0,
        Metric.ball (z_rt j) ρ_j ⊆ (e j).source ∧
        ∀ z ∈ Metric.ball (z_rt j) ρ_j, p.derivative.eval z ≠ 0 := by
      intro j
      have hop1 : IsOpen ((e j).source ∩ {z | p.derivative.eval z ≠ 0}) :=
        (e j).open_source.inter (isOpen_ne.preimage p.derivative.continuous)
      have hmem : z_rt j ∈ (e j).source ∩ {z | p.derivative.eval z ≠ 0} :=
        ⟨he_src j, hreg (z_rt j) (hz_rt_eval j)⟩
      obtain ⟨ρ_j, hρ_j, hsub⟩ := Metric.isOpen_iff.mp hop1 (z_rt j) hmem
      exact ⟨ρ_j, hρ_j, fun z hz => (hsub hz).1, fun z hz => (hsub hz).2⟩
    choose ρ_j hρ_j_pos hρ_j_src hρ_j_pd using h_each
    let ρ_min_src : ℝ := (Finset.univ.image ρ_j).min' ⟨ρ_j ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hρ_min_pos : 0 < ρ_min_src :=
      (Finset.lt_min'_iff _ _).mpr fun x hx => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact hρ_j_pos j
    let offDiag := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
    by_cases hne_off : offDiag.Nonempty
    · let d_min : ℝ := (offDiag.image fun p : Fin n × Fin n => dist (z_rt p.1) (z_rt p.2)).min'
        (hne_off.image _)
      have hd_min_pos : 0 < d_min := by
        rw [Finset.lt_min'_iff]; intro x hx
        obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hx
        have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
        exact dist_pos.mpr (fun heq => hne (hz_inj heq))
      let ρ := min ρ_min_src (d_min / 3)
      have hρ_pos : 0 < ρ := lt_min hρ_min_pos (by positivity)
      refine ⟨ρ, hρ_pos, ?_, ?_, ?_⟩
      · intro i j hij
        have hij_in : (i, j) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        have hle : d_min ≤ dist (z_rt i) (z_rt j) :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ hij_in)
        have h1 : ρ ≤ d_min / 3 := min_le_right _ _
        linarith
      · intro j
        have h1 : ρ ≤ ρ_j j := (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        exact (Metric.ball_subset_ball h1).trans (hρ_j_src j)
      · intro j z hz
        have h1 : ρ ≤ ρ_j j := (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        exact hρ_j_pd j z (Metric.ball_subset_ball h1 hz)
    · refine ⟨ρ_min_src, hρ_min_pos, ?_, ?_, ?_⟩
      · intro i j hij
        exfalso; exact hne_off ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
      · intro j
        have h1 : ρ_min_src ≤ ρ_j j := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        exact (Metric.ball_subset_ball h1).trans (hρ_j_src j)
      · intro j z hz
        have h1 : ρ_min_src ≤ ρ_j j := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        exact hρ_j_pd j z (Metric.ball_subset_ball h1 hz)
  obtain ⟨ρ, hρ_pos, hρ_dist, hρ_src, hρ_pd⟩ := h_rho
  let R₀ : ℝ := 2 * (1 + ‖w₀‖ + ∑ k ∈ Finset.range n, ‖p.coeff k‖) + 1
  have hR₀_bnd : ∀ z : ℂ, p.eval z ∈ Metric.ball w₀ 1 → z ∈ Metric.closedBall (0 : ℂ) R₀ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hgt
    have hz1 : 1 ≤ ‖z‖ := by
      have : 1 ≤ R₀ := by dsimp [R₀]; linarith [norm_nonneg w₀, Finset.sum_nonneg (s := Finset.range n) fun k _ => norm_nonneg (p.coeff k)]
      linarith
    have hz_pos : 0 < ‖z‖ := by linarith
    have hdiv := monic_eval_div_pow_sub_one_le hn hp hdp hz1
    let S := ∑ k ∈ Finset.range n, ‖p.coeff k‖
    have hS_div : S / ‖z‖ < 1 / 2 := by
      rw [div_lt_iff₀ hz_pos]
      have hgt' : 2 * (1 + ‖w₀‖ + S) + 1 < ‖z‖ := by dsimp [R₀, S] at hgt; linarith
      have := norm_nonneg w₀
      nlinarith [Finset.sum_nonneg (s := Finset.range n) fun k _ => norm_nonneg (p.coeff k)]
    have hlow : 1 / 2 < ‖p.eval z / z ^ n‖ := by
      have := norm_sub_norm_le 1 (p.eval z / z ^ n); rw [norm_one, norm_sub_rev] at this; linarith
    rw [norm_div, norm_pow, lt_div_iff₀ (pow_pos hz_pos n)] at hlow
    have hzn : ‖z‖ ≤ ‖z‖ ^ n := le_self_pow₀ hz1 (by omega : n ≠ 0)
    have hpz_gt : ‖z‖ / 2 < ‖p.eval z‖ := by nlinarith
    have hpz_le : ‖p.eval z‖ ≤ ‖w₀‖ + 1 := by
      have h1 : ‖p.eval z - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have := norm_sub_norm_le (p.eval z) w₀
      linarith
    have hgt' : 2 * (1 + ‖w₀‖ + S) + 1 < ‖z‖ := hgt
    have : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R₀ \ ⋃ j : Fin n, Metric.ball (z_rt j) ρ
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall 0 R₀).diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have h_delta_K : ∃ δ_K > 0, ∀ z : ℂ, p.eval z ∈ Metric.ball w₀ δ_K → ∃ j : Fin n, z ∈ Metric.ball (z_rt j) ρ := by
    by_cases hK_emp : K.Nonempty
    · obtain ⟨z_m, hz_m_in, hz_m_min⟩ := hK_cpt.exists_isMinOn hK_emp (p.continuous.sub continuous_const).norm.continuousOn
      have hz_m_ne : p.eval z_m - w₀ ≠ 0 := by
        intro h0
        have hm : z_m ∈ f.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_mon.ne_zero, Polynomial.IsRoot]
          simpa [f] using h0
        obtain ⟨j, hj⟩ := eqv.surjective ⟨z_m, hm⟩
        have hz_eq : z_rt j = z_m := congrArg Subtype.val hj
        exact hz_m_in.2 (mem_iUnion.mpr ⟨j, hz_eq ▸ Metric.mem_ball_self hρ_pos⟩)
      let δ_K := min 1 ‖p.eval z_m - w₀‖
      have hδ_K : 0 < δ_K := lt_min one_pos (norm_pos_iff.mpr hz_m_ne)
      refine ⟨δ_K, hδ_K, fun z hz => ?_⟩
      have hz_ball1 : p.eval z ∈ Metric.ball w₀ 1 := Metric.ball_subset_ball (min_le_left _ _) hz
      have hz_cb := hR₀_bnd z hz_ball1
      by_contra hnot
      have hz_K : z ∈ K := ⟨hz_cb, by simpa using hnot⟩
      have hmin := hz_m_min hz_K
      have hlt : ‖p.eval z - w₀‖ < ‖p.eval z_m - w₀‖ :=
        lt_of_lt_of_le (by simpa only [Metric.mem_ball, Complex.dist_eq] using hz) (min_le_right _ _)
      exact hlt.not_ge hmin
    · rw [Set.not_nonempty_iff_eq_empty] at hK_emp
      refine ⟨1, one_pos, fun z hz => ?_⟩
      have hz_cb := hR₀_bnd z hz
      by_contra hnot
      have hz_K : z ∈ K := ⟨hz_cb, by simpa using hnot⟩
      rw [hK_emp] at hz_K
      exact hz_K
  obtain ⟨δ_K, hδ_K, hcontain⟩ := h_delta_K
  have h_delta_e : ∃ δ > 0, δ ≤ δ_K ∧
      (∀ j : Fin n, Metric.ball w₀ δ ⊆ (e j).target) ∧
      (∀ j : Fin n, MapsTo (e j).symm (Metric.ball w₀ δ) (Metric.ball (z_rt j) ρ)) := by
    have h_each : ∀ j : Fin n, ∃ δ_j > 0,
        Metric.ball w₀ δ_j ⊆ (e j).target ∧
        MapsTo (e j).symm (Metric.ball w₀ δ_j) (Metric.ball (z_rt j) ρ) := by
      intro j
      have hval : (e j).symm w₀ = z_rt j := by
        simpa [he_coe j, hz_rt_eval j] using (e j).left_inv (he_src j)
      have hopen : IsOpen ((e j).target ∩ (e j).symm ⁻¹' Metric.ball (z_rt j) ρ) :=
        (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target Metric.isOpen_ball
      have hmem : w₀ ∈ (e j).target ∩ (e j).symm ⁻¹' Metric.ball (z_rt j) ρ := by
        refine ⟨he_tgt j, ?_⟩
        rw [Set.mem_preimage, hval]
        exact Metric.mem_ball_self hρ_pos
      obtain ⟨δ_j, hδ_j, hsub⟩ := Metric.isOpen_iff.mp hopen w₀ hmem
      exact ⟨δ_j, hδ_j, fun w hw => (hsub hw).1, fun w hw => (hsub hw).2⟩
    choose δ_j hδ_j_pos hδ_j_tgt hδ_j_map using h_each
    let δ_min := (Finset.univ.image δ_j).min' ⟨δ_j ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hδ_min_pos : 0 < δ_min :=
      (Finset.lt_min'_iff _ _).mpr fun x hx => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact hδ_j_pos j
    let δ := min δ_K δ_min
    refine ⟨δ, lt_min hδ_K hδ_min_pos, min_le_left _ _, ?_, ?_⟩
    · intro j
      have h1 : δ ≤ δ_j j := (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      exact (Metric.ball_subset_ball h1).trans (hδ_j_tgt j)
    · intro j
      have h1 : δ ≤ δ_j j := (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      exact (hδ_j_map j).mono_left (Metric.ball_subset_ball h1)
  obtain ⟨δ, hδ_pos, hδ_le_K, hδ_tgt, hδ_map⟩ := h_delta_e
  refine ⟨δ, ρ, z_rt, fun j => (e j).symm, hδ_pos, hρ_pos, hz_rt_eval, ?_, ?_, hδ_map, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro z hzi hzj
    have h1 : dist (z_rt i) (z_rt j) ≤ dist (z_rt i) z + dist z (z_rt j) := dist_triangle _ _ _
    have h2 : dist (z_rt i) z < ρ := by simpa [dist_comm] using hzi
    have h3 : dist z (z_rt j) < ρ := hzj
    linarith [hρ_dist i j hij]
  · exact fun z hz => hcontain z (Metric.ball_subset_ball hδ_le_K hz)
  · intro j w hw
    simpa [he_coe j] using (e j).right_inv (hδ_tgt j hw)
  · intro j z hz _
    simpa [he_coe j] using (e j).left_inv (hρ_src j hz)
  · intro j
    exact (e j).continuousOn_symm.mono (hδ_tgt j)
  · intro j w hw
    have hmaps := hδ_map j hw
    have hleft_loc : ∀ᶠ x in 𝓝 ((e j).symm w), (e j).symm (p.eval x) = x :=
      Eventually.mono (Metric.isOpen_ball.mem_nhds hmaps) fun x hx => by
        simpa [he_coe j] using (e j).left_inv (hρ_src j hx)
    have h1 := (p.hasStrictDerivAt ((e j).symm w)).to_local_left_inverse (hρ_pd j _ hmaps) hleft_loc
    rw [show p.eval ((e j).symm w) = w by simpa [he_coe j] using (e j).right_inv (hδ_tgt j hw)] at h1
    exact h1.hasDerivAt

private noncomputable def rescaledPoly (p : ℂ[X]) (r : ℝ) : ℂ[X] :=
  C ((r : ℂ)⁻¹ ^ p.natDegree) * p.comp (C (r : ℂ) * X)

private lemma rescaledPoly_props {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.Monic) (hdp : p.natDegree = n)
    {r : ℝ} (hr : 1 ≤ r) :
    let Q_r := rescaledPoly p r
    Q_r.Monic ∧ Q_r.natDegree = n ∧
      (∀ w : ℂ, p.eval ((r : ℂ) * w) = (r : ℂ) ^ n * Q_r.eval w) ∧
      (∑ k ∈ Finset.range n, ‖Q_r.coeff k‖ ≤ ∑ k ∈ Finset.range n, ‖p.coeff k‖) := by
  intro Q_r
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hev : ∀ w : ℂ, p.eval ((r : ℂ) * w) = (r : ℂ) ^ n * Q_r.eval w := by
    intro w
    dsimp [Q_r, rescaledPoly]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, hdp, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hrc_ne,
      one_pow, one_mul]
  have hq_comp_deg : (p.comp (C (r : ℂ) * X)).natDegree = n := by
    have hcx : (C (r : ℂ) * X).natDegree = 1 := by simp [hrc_ne]
    rw [Polynomial.natDegree_comp, hdp, hcx, mul_one]
  have hq_coeff : ∀ k : ℕ, Q_r.coeff k = (r : ℂ)⁻¹ ^ (n - k) * p.coeff k := by
    intro k
    dsimp [Q_r, rescaledPoly]
    rw [hdp, Polynomial.coeff_C_mul]
    have hcomp_coeff : (p.comp (C (r : ℂ) * X)).coeff k = (r : ℂ) ^ k * p.coeff k := by
      have heq_sum : p.comp (C (r : ℂ) * X) =
          ∑ j ∈ Finset.range (n + 1), C (p.coeff j * (r : ℂ) ^ j) * X ^ j := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, hdp]
        simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, mul_pow, C_mul, C_pow, mul_assoc]
      rw [heq_sum, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k ∈ Finset.range (n + 1)
      · rw [Finset.sum_eq_single k (fun j _ hjk => if_neg hjk.symm) (fun h => absurd hk h),
          if_pos rfl, mul_comm]
      · have h0 : ∑ j ∈ Finset.range (n + 1), (if k = j then p.coeff j * (r : ℂ) ^ j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => if_neg (fun heq => by subst heq; exact hk hj)
        rw [h0]
        have hgt : p.natDegree < k := by rw [hdp]; have := Finset.mem_range.not.mp hk; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    rw [hcomp_coeff]
    by_cases hk : k ≤ n
    · have hpow : (r : ℂ)⁻¹ ^ n = (r : ℂ)⁻¹ ^ (n - k) * (r : ℂ)⁻¹ ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      calc (r : ℂ)⁻¹ ^ n * ((r : ℂ) ^ k * p.coeff k)
          = ((r : ℂ)⁻¹ ^ (n - k) * (r : ℂ)⁻¹ ^ k) * ((r : ℂ) ^ k * p.coeff k) := by rw [hpow]
        _ = (r : ℂ)⁻¹ ^ (n - k) * (((r : ℂ)⁻¹ * (r : ℂ)) ^ k * p.coeff k) := by rw [mul_pow]; ring
        _ = (r : ℂ)⁻¹ ^ (n - k) * p.coeff k := by rw [inv_mul_cancel₀ hrc_ne, one_pow, one_mul]
    · have hgt : p.natDegree < k := by rw [hdp]; omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hQ_coeff_n : Q_r.coeff n = 1 := by
    rw [hq_coeff n, Nat.sub_self, pow_zero, one_mul]
    simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
  have hQ_deg_le : Q_r.natDegree ≤ n := by
    dsimp [Q_r, rescaledPoly]
    exact (Polynomial.natDegree_C_mul_le _ _).trans hq_comp_deg.le
  have hQ_deg : Q_r.natDegree = n :=
    le_antisymm hQ_deg_le (Polynomial.le_natDegree_of_ne_zero (hQ_coeff_n.trans_ne one_ne_zero))
  have hQ_mon : Q_r.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg]; exact hQ_coeff_n
  refine ⟨hQ_mon, hQ_deg, hev, ?_⟩
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hq_coeff k, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hinv_le : r⁻¹ ^ (n - k) ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hr_pos.le) (inv_le_one_of_one_le₀ hr)
  exact mul_le_of_le_one_left (norm_nonneg _) hinv_le

private lemma arcSet_Icc_measure_le {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.Monic)
    (hdp : p.natDegree = n) {u v : ℝ} (huv : u ≤ v) (hvu : v - u < 2 * Real.pi)
    (hreg : ∀ t ∈ Icc u v, Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset p) :
    (μH[1] : Measure ℂ) (arcSet p (Icc u v)) ≤
      ENNReal.ofReal (8 * (n : ℝ) ^ 2 * (v - u) ^ (1 / (n : ℝ))) := by
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · have harc_eq : arcSet p (Icc u u) = {z : ℂ | p.eval z = Complex.exp ((u : ℂ) * Complex.I)} := by
      ext z; simp [arcSet]
    rw [harc_eq, hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval p (by omega) _)]
    positivity
  have hp_deriv_ne : p.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : ℂ[X] => f.coeff (n - 1)) h0
    rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega,
      show p.coeff n = 1 from by simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff] at hc
    simp only [Polynomial.coeff_zero, one_mul] at hc
    have : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
    rw [this] at hc
    exact Nat.cast_ne_zero.mpr (show n ≠ 0 by omega) hc
  have hchart_at : ∀ t ∈ Icc u v, ∃ (η : ℝ) (δ ρ : ℝ) (z_rt : Fin n → ℂ) (g : Fin n → ℂ → ℂ),
      0 < η ∧ 0 < δ ∧ 0 < ρ ∧
      (∀ τ ∈ Metric.ball t η, Complex.exp ((τ : ℂ) * Complex.I) ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ) ∧
      Pairwise (fun i j => Disjoint (Metric.ball (z_rt i) ρ) (Metric.ball (z_rt j) ρ)) ∧
      (∀ z : ℂ, p.eval z ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ → ∃ j : Fin n, z ∈ Metric.ball (z_rt j) ρ) ∧
      (∀ j : Fin n, MapsTo (g j) (Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ) (Metric.ball (z_rt j) ρ)) ∧
      (∀ j : Fin n, ∀ w ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ, p.eval (g j w) = w) ∧
      (∀ j : Fin n, ∀ z ∈ Metric.ball (z_rt j) ρ,
        p.eval z ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ → g j (p.eval z) = z) ∧
      (∀ j : Fin n, ContinuousOn (g j) (Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ)) ∧
      (∀ j : Fin n, ∀ w ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ,
        HasDerivAt (g j) ((p.derivative.eval (g j w))⁻¹) w) := by
    intro t ht
    have hreg_t : ∀ z : ℂ, p.eval z = Complex.exp ((t : ℂ) * Complex.I) → p.derivative.eval z ≠ 0 := by
      intro z hz hpd
      exact hreg t ht ((mem_critVals_finset hp_deriv_ne).mpr ⟨z, hpd, hz⟩)
    obtain ⟨δ, ρ, z_rt, g, hδ, hρ, _, hdisj, hcont, hmaps, hright, hleft, hgc, hgd⟩ :=
      regularFiberChart hn hp hdp hreg_t
    refine ⟨δ / 2, δ, ρ, z_rt, g, half_pos hδ, hδ, hρ, ?_, hdisj, hcont, hmaps, hright, hleft, hgc, hgd⟩
    intro τ hτ
    rw [Metric.mem_ball, dist_eq_norm] at hτ ⊢
    have hlip : ‖Complex.exp ((τ : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ ≤ ‖τ - t‖ := by
      have hd : ∀ s ∈ Icc (min τ t) (max τ t),
          HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
            (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := fun s _ => by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) s :=
          Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
        exact ((Complex.hasDerivAt_exp _).comp s h1).congr_deriv (by ring)
      have hle := (convex_Icc (min τ t) (max τ t)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => (hd s hs).hasDerivWithinAt)
        (fun s _ => by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one])
        (⟨min_le_right _ _, le_max_right _ _⟩ : t ∈ Icc (min τ t) (max τ t))
        (⟨min_le_left _ _, le_max_left _ _⟩ : τ ∈ Icc (min τ t) (max τ t))
      simpa using hle
    exact hlip.trans_lt (by linarith)
  let U_cov : Set ℝ → ℝ := fun _ => 0
  have hcov : Icc u v ⊆ ⋃ t : Icc u v, Metric.ball t.1 (hchart_at t.1 t.2).choose := fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hchart_at t ht).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun (_ : Icc u v) => Metric.isOpen_ball) hcov
  let M : ℕ := Nat.ceil ((v - u) / η) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hstep_lt : (v - u) / (M : ℝ) < η := by
    have h1 : (v - u) / η < (M : ℝ) := by
      have h2 := Nat.le_ceil ((v - u) / η)
      dsimp [M]; push_cast; linarith
    have h1' := (div_lt_iff₀ hη_pos).mp h1
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr (by linarith)
  have hchart_k : ∀ k ∈ Finset.range M,
      ∃ (w₀ : ℂ) (δ ρ : ℝ) (z_rt : Fin n → ℂ) (g : Fin n → ℂ → ℂ),
        0 < δ ∧ 0 < ρ ∧
        (∀ t ∈ Icc (gridPt u v M k) (gridPt u v M (k + 1)),
          Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball w₀ δ) ∧
        Pairwise (fun i j => Disjoint (Metric.ball (z_rt i) ρ) (Metric.ball (z_rt j) ρ)) ∧
        (∀ z : ℂ, p.eval z ∈ Metric.ball w₀ δ → ∃ j : Fin n, z ∈ Metric.ball (z_rt j) ρ) ∧
        (∀ j : Fin n, MapsTo (g j) (Metric.ball w₀ δ) (Metric.ball (z_rt j) ρ)) ∧
        (∀ j : Fin n, ∀ w ∈ Metric.ball w₀ δ, p.eval (g j w) = w) ∧
        (∀ j : Fin n, ∀ z ∈ Metric.ball (z_rt j) ρ, p.eval z ∈ Metric.ball w₀ δ → g j (p.eval z) = z) ∧
        (∀ j : Fin n, ContinuousOn (g j) (Metric.ball w₀ δ)) ∧
        (∀ j : Fin n, ∀ w ∈ Metric.ball w₀ δ, HasDerivAt (g j) ((p.derivative.eval (g j w))⁻¹) w) := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hxk_in : gridPt u v M k ∈ Icc u v := gridPt_mem_Icc huv_lt.le hM_pos hk_lt.le
    obtain ⟨t₀, hball_sub⟩ := hη_sub (gridPt u v M k) hxk_in
    let spec := hchart_at t₀.1 t₀.2
    obtain ⟨δ, ρ, z_rt, g, hη0, hδ, hρ, hball_exp, hdisj, hcont, hmaps, hright, hleft, hgc, hgd⟩ :=
      spec.choose_spec
    refine ⟨Complex.exp ((t₀.1 : ℂ) * Complex.I), δ, ρ, z_rt, g, hδ, hρ, ?_, hdisj, hcont, hmaps, hright, hleft, hgc, hgd⟩
    intro t ht
    apply hball_exp
    apply hball_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hle : t - gridPt u v M k ≤ gridPt u v M (k + 1) - gridPt u v M k := sub_le_sub_right ht.2 _
    rw [gridPt_step_eq u v hM_pos] at hle
    exact hle.trans_lt hstep_lt
  choose w₀ δ_k ρ_k z_rt_k g_k hδ_k hρ_k hexp_k hdisj_k hcont_k hmaps_k hright_k hleft_k hgc_k hgd_k
    using fun k : Fin M => hchart_k k.1 (Finset.mem_range.mpr k.2)
  let γ (k : Fin M) (j : Fin n) (t : ℝ) : ℂ := g_k k j (Complex.exp ((t : ℂ) * Complex.I))
  let γ' (k : Fin M) (j : Fin n) (t : ℝ) : ℂ :=
    (p.derivative.eval (γ k j t))⁻¹ * (Complex.I * Complex.exp ((t : ℂ) * Complex.I))
  have hγ_deriv : ∀ (k : Fin M) (j : Fin n) (t : ℝ), t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) →
      HasDerivAt (γ k j) (γ' k j t) t := by
    intro k j t ht
    have hw_in := hexp_k k t ht
    have hgd' := hgd_k k j _ hw_in
    have hexp_d : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) t :=
        Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
      exact ((Complex.hasDerivAt_exp _).comp t h1).congr_deriv (by ring)
    exact hgd'.comp t hexp_d
  have hγ'_cont : ∀ (k : Fin M) (j : Fin n),
      ContinuousOn (γ' k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
    intro k j
    have hγc : ContinuousOn (γ k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :=
      (hgc_k k j).comp (by fun_prop) fun t ht => hexp_k k t ht
    have hpd_ne : ∀ t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
        p.derivative.eval (γ k j t) ≠ 0 := by
      intro t ht hpd
      have ht_in : t ∈ Icc u v :=
        (Icc_subset_Icc (gridPt_mem_Icc huv_lt.le hM_pos k.2.le).1
          (gridPt_mem_Icc huv_lt.le hM_pos k.2).2) ht
      exact hreg t ht_in ((mem_critVals_finset hp_deriv_ne).mpr
        ⟨γ k j t, hpd, hright_k k j _ (hexp_k k t ht)⟩)
    exact ((p.derivative.continuous.continuousOn.comp hγc (mapsTo_univ _ _)).inv₀ hpd_ne).mul
      (by fun_prop)
  have hγ_inj : ∀ (k : Fin M) (j : Fin n),
      InjOn (γ k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
    intro k j t₁ ht₁ t₂ ht₂ heq
    have h1 := hright_k k j _ (hexp_k k t₁ ht₁)
    have h2 := hright_k k j _ (hexp_k k t₂ ht₂)
    have hexp_eq : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) := by
      rw [← h1, ← h2]
      exact congrArg p.eval heq
    have ht1_in : t₁ ∈ Icc u v :=
      (Icc_subset_Icc (gridPt_mem_Icc huv_lt.le hM_pos k.2.le).1
        (gridPt_mem_Icc huv_lt.le hM_pos k.2).2) ht₁
    have ht2_in : t₂ ∈ Icc u v :=
      (Icc_subset_Icc (gridPt_mem_Icc huv_lt.le hM_pos k.2.le).1
        (gridPt_mem_Icc huv_lt.le hM_pos k.2).2) ht₂
    exact eq_of_circleMap_eq (c := 0) one_ne_zero (abs_lt.mpr ⟨by linarith [ht1_in.1, ht2_in.2],
      by linarith [ht1_in.2, ht2_in.1]⟩) (by simpa [circleMap] using hexp_eq)
  have harc_cov : arcSet p (Icc u v) ⊆
      ⋃ k : Fin M, ⋃ j : Fin n, γ k j '' Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) := by
    intro z hz
    obtain ⟨t, ht, hpz⟩ := hz
    have hk_ex : ∃ k : Fin M, t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) := by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact ⟨⟨0, hM_pos⟩, ⟨(gridPt_zero u v M).le, by simpa [gridPt_zero] using gridPt_le_of_le huv_lt.le M (Nat.zero_le 1)⟩⟩
      · have ht_ioc : t ∈ Ioc u v := ⟨hgt, ht.2⟩
        rw [Ioc_eq_biUnion_gridPt huv_lt.le hM_pos] at ht_ioc
        simp only [mem_iUnion, Finset.mem_range, exists_prop] at ht_ioc
        obtain ⟨k, hk, htk⟩ := ht_ioc
        exact ⟨⟨k, hk⟩, Ioc_subset_Icc_self htk⟩
    obtain ⟨k, htk⟩ := hk_ex
    have hpz_in : p.eval z ∈ Metric.ball (w₀ k) (δ_k k) := hpz.symm ▸ hexp_k k t htk
    obtain ⟨j, hj⟩ := hcont_k k z hpz_in
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨j, t, htk, ?_⟩⟩
    dsimp [γ]; rw [← hpz]; exact hleft_k k j z hj hpz_in
  have hmeas_union : (μH[1] : Measure ℂ) (arcSet p (Icc u v)) ≤
      ENNReal.ofReal (∑ k : Fin M, ∑ j : Fin n,
        ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖γ' k j t‖) := by
    refine (measure_mono harc_cov).trans ?_
    refine (measure_iUnion_le _).trans ?_
    have hsum_k : (∑' k : Fin M, (μH[1] : Measure ℂ)
          (⋃ j : Fin n, γ k j '' Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)))) ≤
        ∑ k : Fin M, ∑ j : Fin n,
          ENNReal.ofReal (∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖γ' k j t‖) := by
      rw [tsum_fintype]
      refine Finset.sum_le_sum fun k _ => ?_
      refine (measure_iUnion_le _).trans ?_
      rw [tsum_fintype]
      refine Finset.sum_le_sum fun j _ => ?_
      have hk_le : gridPt u v M k.1 ≤ gridPt u v M (k.1 + 1) :=
        gridPt_le_of_le huv_lt.le M (Nat.le_succ _)
      rw [hausdorffMeasure_one_image_Icc_eq_integral hk_le (hγ_inj k j) (hγ_deriv k j) (hγ'_cont k j)]
    refine hsum_k.trans_eq ?_
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      intervalIntegral.integral_nonneg (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) fun _ _ => norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg fun j _ =>
      intervalIntegral.integral_nonneg (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) fun _ _ => norm_nonneg _)]
  let L_tot : ℝ := ∑ k : Fin M, ∑ j : Fin n,
    ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖γ' k j t‖
  have hL_bound : L_tot ≤ 8 * (n : ℝ) ^ 2 * (v - u) ^ (1 / (n : ℝ)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let ε₁ := ε / (2 * (M : ℝ) * (n : ℝ))
    have hε₁_pos : 0 < ε₁ := by positivity
    have hK_re : ∀ k : Fin M, ∀ j : Fin n, ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K ≥ K₀,
        ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).re| ≤
          (∑ r ∈ Finset.range K, |(γ k j (gridPt (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) K (r + 1))).re -
            (γ k j (gridPt (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) K r)).re|) + ε₁ := by
      intro k j
      exact sum_integral_abs_deriv_le (gridPt_lt_succ huv_lt hM_pos)
        (fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hγ_deriv k j t ht))
        (Complex.continuous_re.comp_continuousOn (hγ'_cont k j)) hε₁_pos
    have hK_im : ∀ k : Fin M, ∀ j : Fin n, ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K ≥ K₀,
        ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).im| ≤
          (∑ r ∈ Finset.range K, |(γ k j (gridPt (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) K (r + 1))).im -
            (γ k j (gridPt (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) K r)).im|) + ε₁ := by
      intro k j
      exact sum_integral_abs_deriv_le (gridPt_lt_succ huv_lt hM_pos)
        (fun t ht => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ_deriv k j t ht))
        (Complex.continuous_im.comp_continuousOn (hγ'_cont k j)) hε₁_pos
    choose K₀_re _ hK₀_re using hK_re
    choose K₀_im _ hK₀_im using hK_im
    let K : ℕ := max 1 (max (Finset.univ.sup fun p : Fin M × Fin n => K₀_re p.1 p.2)
      (Finset.univ.sup fun p : Fin M × Fin n => K₀_im p.1 p.2))
    have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hK_ge_re : ∀ k j, K₀_re k j ≤ K := fun k j =>
      (Finset.le_sup (f := fun p : Fin M × Fin n => K₀_re p.1 p.2) (Finset.mem_univ (k, j))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hK_ge_im : ∀ k j, K₀_im k j ≤ K := fun k j =>
      (Finset.le_sup (f := fun p : Fin M × Fin n => K₀_im p.1 p.2) (Finset.mem_univ (k, j))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    let y_pt (k : Fin M) (r : ℕ) : ℝ := gridPt (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) K r
    let w_u : ℂ := Complex.exp ((u : ℂ) * Complex.I)
    let rad : ℝ := (v - u) ^ (1 / (n : ℝ))
    have hrad_nn : 0 ≤ rad := Real.rpow_nonneg (sub_nonneg.mpr huv_lt.le) _
    have hz_near_root : ∀ (k : Fin M) (j : Fin n) (t : ℝ), t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) →
        ∃ r₀ ∈ (p - C w_u).roots.toFinset, ‖γ k j t - r₀‖ ≤ rad := by
      intro k j t ht
      have ht_in : t ∈ Icc u v :=
        (Icc_subset_Icc (gridPt_mem_Icc huv_lt.le hM_pos k.2.le).1
          (gridPt_mem_Icc huv_lt.le hM_pos k.2).2) ht
      have hp_eq : p.eval (γ k j t) = Complex.exp ((t : ℂ) * Complex.I) := hright_k k j _ (hexp_k k t ht)
      obtain ⟨r₀, hr₀, hr_pow⟩ := monic_sub_eval_le_exists_root hn hp hdp (γ k j t) w_u
      refine ⟨r₀, hr₀, ?_⟩
      have hexp_lip : ‖Complex.exp ((t : ℂ) * Complex.I) - w_u‖ ≤ t - u := by
        have hd : ∀ s ∈ Icc u v,
            HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
              (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := fun s _ => by
          have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) s :=
            Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
          exact ((Complex.hasDerivAt_exp _).comp s h1).congr_deriv (by ring)
        have hle := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs => (hd s hs).hasDerivWithinAt)
          (fun s _ => by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one])
          ⟨le_rfl, huv_lt.le⟩ ht_in
        simpa [w_u, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_in.1)] using hle
      have hpow_le : ‖γ k j t - r₀‖ ^ n ≤ v - u := by
        calc ‖γ k j t - r₀‖ ^ n ≤ ‖p.eval (γ k j t) - w_u‖ := hr_pow
          _ = ‖Complex.exp ((t : ℂ) * Complex.I) - w_u‖ := by rw [hp_eq]
          _ ≤ t - u := hexp_lip
          _ ≤ v - u := sub_le_sub_right ht_in.2 u
      have h1 : (‖γ k j t - r₀‖ ^ n) ^ (1 / (n : ℝ)) ≤ rad :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow_le (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)),
        Real.rpow_one] at h1
      exact h1
    have hcoord_bnd : ∀ (coord : ℂ → ℝ) (hcoord_cont : Continuous coord)
        (hcoord_lip : ∀ z w : ℂ, |coord z - coord w| ≤ ‖z - w‖)
        (hcoord_fin : ∀ y : ℝ, ∃ F : Finset ℂ, F.card ≤ 2 * n ∧ {z : ℂ | ‖p.eval z‖ = 1 ∧ coord z = y} ⊆ (F : Set ℂ)),
        (∑ k : Fin M, ∑ j : Fin n, ∑ r ∈ Finset.range K,
          |coord (γ k j (y_pt k (r + 1))) - coord (γ k j (y_pt k r))|) ≤
            4 * (n : ℝ) ^ 2 * rad := by
      intro coord hcoord_cont hcoord_lip hcoord_fin
      let I_triples : Finset (Fin M × Fin n × Fin K) := Finset.univ
      let lo (p3 : Fin M × Fin n × Fin K) : ℝ :=
        min (coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1))) (coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1))))
      let hi (p3 : Fin M × Fin n × Fin K) : ℝ :=
        max (coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1))) (coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1))))
      let ind (p3 : Fin M × Fin n × Fin K) : ℝ → ℝ :=
        (Ioo (lo p3) (hi p3)).indicator (fun _ => (1 : ℝ))
      have hind_int : ∀ p3, Integrable (ind p3) := fun p3 =>
        (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp [Real.volume_Ioo]))
      have hind_eq : ∀ p3 : Fin M × Fin n × Fin K,
          (∫ y : ℝ, ind p3 y) =
            |coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1))) - coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1))| := by
        intro p3
        dsimp [ind, lo, hi]
        rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max),
          max_sub_min_eq_abs, abs_sub_comm]
      have hsum_eq_int :
          (∑ k : Fin M, ∑ j : Fin n, ∑ r ∈ Finset.range K,
            |coord (γ k j (y_pt k (r + 1))) - coord (γ k j (y_pt k r))|) =
            ∫ y : ℝ, (∑ p3 ∈ I_triples, ind p3 y) := by
        rw [MeasureTheory.integral_finsetSum _ (fun p3 _ => hind_int p3)]
        simp_rw [hind_eq]
        have h1 : (∑ k : Fin M, ∑ j : Fin n, ∑ r : Fin K,
            |coord (γ k j (y_pt k (r.1 + 1))) - coord (γ k j (y_pt k r.1))|) =
            ∑ p3 ∈ I_triples,
              |coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1))) - coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1))| := by
          dsimp [I_triples]; simp only [Fintype.sum_prod_type]
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        exact (Fin.sum_univ_eq_sum_range (fun r =>
          |coord (γ k j (y_pt k (r + 1))) - coord (γ k j (y_pt k r))|) K).symm
      let S_supp : Set ℝ :=
        ⋃ r₀ ∈ (p - C w_u).roots.toFinset, Icc (coord r₀ - rad) (coord r₀ + rad)
      have hS_meas : MeasurableSet S_supp :=
        Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
      have hS_vol : volume S_supp ≤ ENNReal.ofReal (2 * (n : ℝ) * rad) := by
        refine (measure_biUnion_finset_le _ _).trans ?_
        have hcard_le : (p - C w_u).roots.toFinset.card ≤ n := by
          have hdeg : (p - C w_u).natDegree = n := by rw [Polynomial.natDegree_sub_C, hdp]
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg)
        calc ∑ r₀ ∈ (p - C w_u).roots.toFinset, volume (Icc (coord r₀ - rad) (coord r₀ + rad))
            = ∑ _r₀ ∈ (p - C w_u).roots.toFinset, ENNReal.ofReal (2 * rad) := by
                refine Finset.sum_congr rfl fun r₀ _ => ?_
                rw [Real.volume_Icc]; congr 1; ring
          _ = ((p - C w_u).roots.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (2 * rad) := by simp
          _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (2 * rad) := by gcongr
          _ = ENNReal.ofReal (2 * (n : ℝ) * rad) := by
                rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                congr 1; ring
      have hpt_bnd : ∀ y : ℝ, (∑ p3 ∈ I_triples, ind p3 y) ≤ S_supp.indicator (fun _ => (2 * (n : ℝ))) y := by
        intro y
        let active := I_triples.filter fun p3 => y ∈ Ioo (lo p3) (hi p3)
        have hsum_active : (∑ p3 ∈ I_triples, ind p3 y) = (active.card : ℝ) := by
          simp_rw [ind, Set.indicator_apply]
          rw [← Finset.sum_filter (p := fun p3 => y ∈ Ioo (lo p3) (hi p3))]
          simp [active]
        rw [hsum_active]
        by_cases hact : active.Nonempty
        · have hmem_choose : ∀ p3 ∈ active,
              ∃ t ∈ Ioo (y_pt p3.1 p3.2.2.1) (y_pt p3.1 (p3.2.2.1 + 1)),
                coord (γ p3.1 p3.2.1 t) = y := by
            intro p3 hp3
            have hy_in := (Finset.mem_filter.mp hp3).2
            have hy_lt : y_pt p3.1 p3.2.2.1 < y_pt p3.1 (p3.2.2.1 + 1) :=
              gridPt_lt_succ (gridPt_lt_succ huv_lt hM_pos) hK_pos
            have hsub_k : Icc (y_pt p3.1 p3.2.2.1) (y_pt p3.1 (p3.2.2.1 + 1)) ⊆
                Icc (gridPt u v M p3.1.1) (gridPt u v M (p3.1.1 + 1)) :=
              Icc_subset_Icc (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p3.2.2.2.le).1
                (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p3.2.2.2).2
            have hc_p : ContinuousOn (fun t => coord (γ p3.1 p3.2.1 t))
                (Icc (y_pt p3.1 p3.2.2.1) (y_pt p3.1 (p3.2.2.1 + 1))) :=
              hcoord_cont.comp_continuousOn
                (fun t ht => (hγ_deriv p3.1 p3.2.1 t (hsub_k ht)).continuousAt.continuousWithinAt)
            rcases le_total (coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1)))
                (coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1)))) with hle | hge
            · have hy_mem : y ∈ Ioo (coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1)))
                  (coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1)))) := by
                simpa [lo, hi, min_eq_left hle, max_eq_right hle] using hy_in
              exact intermediate_value_Ioo hy_lt.le hc_p hy_mem
            · have hy_mem : y ∈ Ioo (coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1))))
                  (coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1))) := by
                simpa [lo, hi, min_eq_right hge, max_eq_left hge] using hy_in
              exact intermediate_value_Ioo' hy_lt.le hc_p hy_mem
          choose t_of ht_in_of ht_eq_of using hmem_choose
          obtain ⟨p₀, hp₀⟩ := hact
          have hy_S : y ∈ S_supp := by
            have ht0_sub : t_of p₀ hp₀ ∈ Icc (gridPt u v M p₀.1.1) (gridPt u v M (p₀.1.1 + 1)) :=
              (Icc_subset_Icc (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₀.2.2.2.le).1
                (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₀.2.2.2).2)
                (Ioo_subset_Icc_self (ht_in_of p₀ hp₀))
            obtain ⟨r₀, hr₀, hrad⟩ := hz_near_root p₀.1 p₀.2.1 (t_of p₀ hp₀) ht0_sub
            refine mem_biUnion hr₀ ⟨?_, ?_⟩
            · have := abs_le.mp ((hcoord_lip _ _).trans hrad)
              rw [ht_eq_of p₀ hp₀] at this; linarith [this.1]
            · have := abs_le.mp ((hcoord_lip _ _).trans hrad)
              rw [ht_eq_of p₀ hp₀] at this; linarith [this.2]
          rw [Set.indicator_of_mem hy_S]
          obtain ⟨F_y, hFy_card, hFy_sub⟩ := hcoord_fin y
          have hcard_le : active.card ≤ F_y.card := by
            let f_inj : (p3 : Fin M × Fin n × Fin K) → p3 ∈ active → ℂ := fun p3 hp3 =>
              γ p3.1 p3.2.1 (t_of p3 hp3)
            refine Finset.card_le_card_of_injOn (fun p3 => if hp3 : p3 ∈ active then f_inj p3 hp3 else 0) ?_ ?_
            · intro p3 hp3
              dsimp only
              rw [dif_pos (Finset.mem_coe.mp hp3)]
              apply hFy_sub
              have hsub_k : t_of p3 hp3 ∈ Icc (gridPt u v M p3.1.1) (gridPt u v M (p3.1.1 + 1)) :=
                (Icc_subset_Icc (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p3.2.2.2.le).1
                  (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p3.2.2.2).2)
                  (Ioo_subset_Icc_self (ht_in_of p3 hp3))
              refine ⟨?_, ht_eq_of p3 hp3⟩
              rw [hright_k p3.1 p3.2.1 _ (hexp_k p3.1 _ hsub_k), Complex.norm_exp_ofReal_mul_I]
            · intro p₁ hp₁ p₂ hp₂ heq
              dsimp only at heq
              rw [dif_pos (Finset.mem_coe.mp hp₁), dif_pos (Finset.mem_coe.mp hp₂)] at heq
              have hsub1 : t_of p₁ hp₁ ∈ Icc (gridPt u v M p₁.1.1) (gridPt u v M (p₁.1.1 + 1)) :=
                (Icc_subset_Icc (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₁.2.2.2.le).1
                  (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₁.2.2.2).2)
                  (Ioo_subset_Icc_self (ht_in_of p₁ hp₁))
              have hsub2 : t_of p₂ hp₂ ∈ Icc (gridPt u v M p₂.1.1) (gridPt u v M (p₂.1.1 + 1)) :=
                (Icc_subset_Icc (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₂.2.2.2.le).1
                  (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₂.2.2.2).2)
                  (Ioo_subset_Icc_self (ht_in_of p₂ hp₂))
              have hexp_eq : Complex.exp ((t_of p₁ hp₁ : ℂ) * Complex.I) =
                  Complex.exp ((t_of p₂ hp₂ : ℂ) * Complex.I) := by
                have hg_eq : g_k p₁.1 p₁.2.1 (Complex.exp ((t_of p₁ hp₁ : ℂ) * Complex.I)) =
                    g_k p₂.1 p₂.2.1 (Complex.exp ((t_of p₂ hp₂ : ℂ) * Complex.I)) := heq
                rw [← hright_k p₁.1 p₁.2.1 _ (hexp_k p₁.1 _ hsub1),
                  ← hright_k p₂.1 p₂.2.1 _ (hexp_k p₂.1 _ hsub2), hg_eq]
              have ht1_uv : t_of p₁ hp₁ ∈ Ioo u v := by
                have hlt1 : u < t_of p₁ hp₁ :=
                  ((gridPt_mem_Icc huv_lt.le hM_pos p₁.1.2.le).1.trans
                    (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₁.2.2.2.le).1).trans_lt
                    (ht_in_of p₁ hp₁).1
                have hlt2 : t_of p₁ hp₁ < v := (ht_in_of p₁ hp₁).2.trans_le
                  ((gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₁.2.2.2).2.trans
                    (gridPt_mem_Icc huv_lt.le hM_pos p₁.1.2).2)
                exact ⟨hlt1, hlt2⟩
              have ht2_uv : t_of p₂ hp₂ ∈ Ioo u v := by
                have hlt1 : u < t_of p₂ hp₂ :=
                  ((gridPt_mem_Icc huv_lt.le hM_pos p₂.1.2.le).1.trans
                    (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₂.2.2.2.le).1).trans_lt
                    (ht_in_of p₂ hp₂).1
                have hlt2 : t_of p₂ hp₂ < v := (ht_in_of p₂ hp₂).2.trans_le
                  ((gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₂.2.2.2).2.trans
                    (gridPt_mem_Icc huv_lt.le hM_pos p₂.1.2).2)
                exact ⟨hlt1, hlt2⟩
              have ht_eq : t_of p₁ hp₁ = t_of p₂ hp₂ := exp_mul_I_injOn_Ioo hvu.le ht1_uv ht2_uv hexp_eq
              have hk_eq : p₁.1 = p₂.1 := by
                by_contra hkne
                have hdisj := pairwiseDisjoint_Ioc_gridPt u v M (Fin.val_ne_iff.mpr hkne)
                have h1_ioc : t_of p₁ hp₁ ∈ Ioc (gridPt u v M p₁.1.1) (gridPt u v M (p₁.1.1 + 1)) :=
                  ⟨(gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₁.2.2.2.le).1.trans_lt
                    (ht_in_of p₁ hp₁).1, hsub1.2⟩
                have h2_ioc : t_of p₂ hp₂ ∈ Ioc (gridPt u v M p₂.1.1) (gridPt u v M (p₂.1.1 + 1)) :=
                  ⟨(gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₂.2.2.2.le).1.trans_lt
                    (ht_in_of p₂ hp₂).1, hsub2.2⟩
                exact disjoint_left.mp hdisj h1_ioc (ht_eq ▸ h2_ioc)
              have hr_eq : p₁.2.2 = p₂.2.2 := by
                by_contra hrne
                have hdisj := pairwiseDisjoint_Ioc_gridPt (gridPt u v M p₁.1.1) (gridPt u v M (p₁.1.1 + 1)) K
                  (Fin.val_ne_iff.mpr hrne)
                have h1_ioc : t_of p₁ hp₁ ∈ Ioc (y_pt p₁.1 p₁.2.2.1) (y_pt p₁.1 (p₁.2.2.1 + 1)) :=
                  Ioo_subset_Ioc_self (ht_in_of p₁ hp₁)
                have h2_ioc : t_of p₂ hp₂ ∈ Ioc (y_pt p₁.1 p₂.2.2.1) (y_pt p₁.1 (p₂.2.2.1 + 1)) := by
                  rw [hk_eq]; exact Ioo_subset_Ioc_self (ht_in_of p₂ hp₂)
                exact disjoint_left.mp hdisj h1_ioc (ht_eq ▸ h2_ioc)
              have hj_eq : p₁.2.1 = p₂.2.1 := by
                by_contra hjne
                have hdisj := hdisj_k p₁.1 hjne
                have h1_ball : f_inj p₁ hp₁ ∈ Metric.ball (z_rt_k p₁.1 p₁.2.1) (ρ_k p₁.1) :=
                  hmaps_k p₁.1 p₁.2.1 (hexp_k p₁.1 _ hsub1)
                have h2_ball : f_inj p₂ hp₂ ∈ Metric.ball (z_rt_k p₁.1 p₂.2.1) (ρ_k p₁.1) := by
                  rw [hk_eq]; exact hmaps_k p₂.1 p₂.2.1 (hexp_k p₂.1 _ hsub2)
                exact disjoint_left.mp hdisj h1_ball (heq ▸ h2_ball)
              exact Prod.ext hk_eq (Prod.ext hj_eq hr_eq)
          exact_mod_cast hcard_le.trans hFy_card
        · rw [Finset.not_nonempty_iff_eq_empty] at hact
          rw [hact, Finset.card_empty, Nat.cast_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) _
      rw [hsum_eq_int]
      have hint_ind : Integrable (S_supp.indicator (fun _ : ℝ => (2 * (n : ℝ)))) :=
        (integrable_indicator_iff hS_meas).mpr
          (integrableOn_const (lt_of_le_of_lt hS_vol ENNReal.ofReal_lt_top).ne)
      have hmono := MeasureTheory.integral_mono
        (integrable_finsetSum _ fun p3 _ => hind_int p3) hint_ind hpt_bnd
      refine hmono.trans ?_
      rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm]
      have hvol_real : volume.real S_supp ≤ 2 * (n : ℝ) * rad := by
        rw [Measure.real]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_vol).trans_eq
          (ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (n : ℝ) * rad))
      nlinarith [show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity]
    have hre_bnd := hcoord_bnd Complex.re Complex.continuous_re
      (fun z w => by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _)
      (lemniscate_inter_re_subset_finset hn hp hdp)
    have him_bnd := hcoord_bnd Complex.im Complex.continuous_im
      (fun z w => by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _)
      (lemniscate_inter_im_subset_finset hn hp hdp)
    have hnorm_sum : L_tot ≤
        (∑ k : Fin M, ∑ j : Fin n, ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).re|) +
        (∑ k : Fin M, ∑ j : Fin n, ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).im|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hk_le : gridPt u v M k.1 ≤ gridPt u v M (k.1 + 1) :=
        gridPt_le_of_le huv_lt.le M (Nat.le_succ _)
      have h1 : IntervalIntegrable (fun t => |(γ' k j t).re|) volume (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) :=
        (Complex.continuous_re.comp_continuousOn (hγ'_cont k j)).abs.intervalIntegrable_of_Icc hk_le
      have h2 : IntervalIntegrable (fun t => |(γ' k j t).im|) volume (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) :=
        (Complex.continuous_im.comp_continuousOn (hγ'_cont k j)).abs.intervalIntegrable_of_Icc hk_le
      rw [← intervalIntegral.integral_add h1 h2]
      refine intervalIntegral.integral_mono_on hk_le ((hγ'_cont k j).norm.intervalIntegrable_of_Icc hk_le)
        (h1.add h2) fun t _ => Complex.norm_le_abs_re_add_abs_im _
    have hre_tot : (∑ k : Fin M, ∑ j : Fin n,
          ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).re|) ≤
        4 * (n : ℝ) ^ 2 * rad + ε / 2 := by
      have h1 : (∑ k : Fin M, ∑ j : Fin n,
            ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).re|) ≤
          (∑ k : Fin M, ∑ j : Fin n, (∑ r ∈ Finset.range K,
            |(γ k j (y_pt k (r + 1))).re - (γ k j (y_pt k r)).re| + ε₁)) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hK₀_re k j K (hK_ge_re k j)
      have hsum_eps : (∑ _k : Fin M, ∑ _j : Fin n, ε₁) = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε₁]
        have hMn_ne : (M : ℝ) * (n : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hM_pos.ne') (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
        field_simp [hMn_ne] <;> ring
      rw [Finset.sum_congr rfl (fun k _ => Finset.sum_add_distrib), Finset.sum_add_distrib, hsum_eps] at h1
      linarith
    have him_tot : (∑ k : Fin M, ∑ j : Fin n,
          ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).im|) ≤
        4 * (n : ℝ) ^ 2 * rad + ε / 2 := by
      have h1 : (∑ k : Fin M, ∑ j : Fin n,
            ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).im|) ≤
          (∑ k : Fin M, ∑ j : Fin n, (∑ r ∈ Finset.range K,
            |(γ k j (y_pt k (r + 1))).im - (γ k j (y_pt k r)).im| + ε₁)) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hK₀_im k j K (hK_ge_im k j)
      have hsum_eps : (∑ _k : Fin M, ∑ _j : Fin n, ε₁) = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε₁]
        have hMn_ne : (M : ℝ) * (n : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hM_pos.ne') (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
        field_simp [hMn_ne] <;> ring
      rw [Finset.sum_congr rfl (fun k _ => Finset.sum_add_distrib), Finset.sum_add_distrib, hsum_eps] at h1
      linarith
    linarith
  exact hmeas_union.trans (ENNReal.ofReal_le_ofReal hL_bound)

private lemma arcSet_Ioo_measure_le {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.Monic)
    (hdp : p.natDegree = n) {a b : ℝ} (hab : a ≤ b) (hba : b - a < 2 * Real.pi)
    (hreg : ∀ t ∈ Ioo a b, Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset p) :
    (μH[1] : Measure ℂ) (arcSet p (Ioo a b)) ≤
      ENNReal.ofReal (8 * (n : ℝ) ^ 2 * (b - a) ^ (1 / (n : ℝ))) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [arcSet]
  let u_m (m : ℕ) : ℝ := a + (b - a) / ((m + 3 : ℕ) : ℝ)
  let v_m (m : ℕ) : ℝ := b - (b - a) / ((m + 3 : ℕ) : ℝ)
  have hsub_m : ∀ m : ℕ, Icc (u_m m) (v_m m) ⊆ Ioo a b := fun m t ht => by
    have hpos : 0 < (b - a) / ((m + 3 : ℕ) : ℝ) := div_pos (sub_pos.mpr hab_lt) (by positivity)
    exact ⟨by dsimp [u_m] at ht; linarith [ht.1], by dsimp [v_m] at ht; linarith [ht.2]⟩
  have hIoo_eq : Ioo a b = ⋃ m : ℕ, Icc (u_m m) (v_m m) := by
    ext t
    simp only [mem_Ioo, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨hat, htb⟩
      let d := min (t - a) (b - t)
      have hd_pos : 0 < d := lt_min (sub_pos.mpr hat) (sub_pos.mpr htb)
      obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / d)
      refine ⟨m, ?_, ?_⟩
      · have hm3 : (b - a) / d < ((m + 3 : ℕ) : ℝ) := hm.trans (by push_cast; linarith)
        have hstep : (b - a) / ((m + 3 : ℕ) : ℝ) < d :=
          (div_lt_comm₀ hd_pos (by positivity : (0 : ℝ) < ((m + 3 : ℕ) : ℝ))).mp hm3
        dsimp [u_m]; linarith [min_le_left (t - a) (b - t)]
      · have hm3 : (b - a) / d < ((m + 3 : ℕ) : ℝ) := hm.trans (by push_cast; linarith)
        have hstep : (b - a) / ((m + 3 : ℕ) : ℝ) < d :=
          (div_lt_comm₀ hd_pos (by positivity : (0 : ℝ) < ((m + 3 : ℕ) : ℝ))).mp hm3
        dsimp [v_m]; linarith [min_le_right (t - a) (b - t)]
    · rintro ⟨m, hm⟩
      exact hsub_m m hm
  have harc_eq : arcSet p (Ioo a b) = ⋃ m : ℕ, arcSet p (Icc (u_m m) (v_m m)) := by
    ext z
    simp only [arcSet, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨t, ht, hpz⟩
      rw [hIoo_eq, mem_iUnion] at ht
      obtain ⟨m, hm⟩ := ht
      exact ⟨m, t, hm, hpz⟩
    · rintro ⟨m, t, hm, hpz⟩
      exact ⟨t, hIoo_eq.symm ▸ mem_iUnion.mpr ⟨m, hm⟩, hpz⟩
  have hmono : Monotone fun m : ℕ => arcSet p (Icc (u_m m) (v_m m)) := by
    intro m₁ m₂ hm z ⟨t, ht, hpz⟩
    refine ⟨t, ⟨?_, ?_⟩, hpz⟩
    · have h1 : (b - a) / ((m₂ + 3 : ℕ) : ℝ) ≤ (b - a) / ((m₁ + 3 : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab_lt.le) (by positivity)
        exact_mod_cast Nat.add_le_add_right hm 3
      dsimp [u_m] at ht ⊢; linarith [ht.1]
    · have h1 : (b - a) / ((m₂ + 3 : ℕ) : ℝ) ≤ (b - a) / ((m₁ + 3 : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab_lt.le) (by positivity)
        exact_mod_cast Nat.add_le_add_right hm 3
      dsimp [v_m] at ht ⊢; linarith [ht.2]
  rw [harc_eq, hmono.measure_iUnion]
  refine iSup_le fun m => ?_
  have huv_m : u_m m ≤ v_m m := by
    dsimp [u_m, v_m]
    have hm3 : (2 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 3)
    have hdiv : (b - a) / ((m + 3 : ℕ) : ℝ) ≤ (b - a) / 2 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab_lt.le) (by norm_num) hm3
    linarith
  have hle := arcSet_Icc_measure_le hn hp hdp huv_m
    (by
      have hpos : 0 < (b - a) / ((m + 3 : ℕ) : ℝ) := div_pos (sub_pos.mpr hab_lt) (by positivity)
      dsimp [u_m, v_m]; linarith)
    (fun t ht => hreg t (hsub_m m ht))
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsub_le : v_m m - u_m m ≤ b - a := by
    have hpos : 0 < (b - a) / ((m + 3 : ℕ) : ℝ) := div_pos (sub_pos.mpr hab_lt) (by positivity)
    dsimp [u_m, v_m]; linarith
  gcongr

private lemma exterior_poly_weighted_parseval_ge {Q : ℂ[X]} {n : ℕ} (hn : 0 < n)
    (hQ : Q.Monic) (hdQ : Q.natDegree = n) (hcQ : Q.coeff (n - 1) = 0)
    (hcrit : ∀ z : ℂ, Q.derivative.eval z = 0 → ‖Q.eval z‖ ≤ 1)
    {φ G g : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (hb : BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖Q.eval z‖})
    (he : ∀ w, 1 < ‖w‖ → Q.eval (φ w) = w ^ n)
    (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = 1)
    (hinfty : ∀ᶠ w in Bornology.cobounded ℂ, φ w = w * G w⁻¹)
    (hg_an : AnalyticOnNhd ℂ g {w | 1 < ‖w‖})
    (hg_sq : ∀ w, 1 < ‖w‖ → g w ^ 2 = deriv φ w)
    (hg_lim : Tendsto g (Bornology.cobounded ℂ) (𝓝 1))
    {r : ℝ} (hr : 1 < r) (A : ℂ[X]) (d : ℕ) (hAd : A.natDegree ≤ d) :
    2 * Real.pi * ‖A.coeff d‖ ^ 2 ≤
      ∫ z in {z : ℂ | ‖Q.eval z‖ = r ^ n}, ‖A.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) := by
  have hrp : 0 < r := zero_lt_one.trans hr
  let r₀ : ℝ := (1 + r) / 2
  have hr₀_gt1 : 1 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt_r : r₀ < r := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt1
  let h : ℂ → ℂ := fun w => w⁻¹ ^ d * A.eval (φ w) * g w
  let K : ℂ → ℂ := fun u => if u = 0 then A.coeff d else h u⁻¹
  have hK_cont0 : ContinuousAt K 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let L₀ : ℂ := A.coeff d
    let P_sum : ℂ → ℂ := fun u =>
      ∑ k ∈ Finset.range (d + 1), A.coeff k * u ^ (d - k) * (G u) ^ k
    have hP_cont : ContinuousAt P_sum 0 := by
      dsimp only [P_sum]
      exact tendsto_finset_sum _ fun k _ =>
        (continuousAt_const.mul (continuousAt_id.pow (d - k))).mul (hG.continuousAt.pow k)
    have hP0 : P_sum 0 = L₀ := by
      dsimp only [P_sum, L₀]
      rw [Finset.sum_range_succ]
      have hsub : ∑ k ∈ Finset.range d, A.coeff k * (0 : ℂ) ^ (d - k) * (G 0) ^ k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkd : 0 < d - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
        simp [zero_pow hkd.ne']
      rw [hsub, zero_add, Nat.sub_self, pow_zero, mul_one, hG0, one_pow, mul_one]
    let Q_lim : ℂ → ℂ := fun u => P_sum u * (if u = 0 then 1 else g u⁻¹)
    have hQ_cont : ContinuousAt (fun u => if u = 0 then (1 : ℂ) else g u⁻¹) 0 := by
      rw [Metric.continuousAt_iff]
      intro δ₀ hδ₀
      obtain ⟨R₁, _, hR₁⟩ := hasBasis_cobounded_norm.eventually_iff.mp
        (Metric.tendsto_nhds.mp hg_lim δ₀ hδ₀)
      let R₁' : ℝ := max R₁ 1
      refine ⟨R₁'⁻¹, inv_pos.mpr (by positivity), fun {u} hu => ?_⟩
      rw [Complex.dist_eq, sub_zero] at hu
      by_cases hu0 : u = 0
      · subst hu0; simp [hδ₀]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hu_inv : R₁ ≤ ‖u⁻¹‖ := by
          rw [norm_inv]
          have h1 : R₁' < ‖u‖⁻¹ := (lt_inv_comm₀ hu_pos (by positivity)).mp hu
          exact (le_max_left R₁ 1).trans h1.le
        simpa [hu0, Complex.dist_eq] using hR₁ hu_inv
    have hPQ_cont : ContinuousAt Q_lim 0 := hP_cont.mul hQ_cont
    have hPQ0 : Q_lim 0 = L₀ := by simp [Q_lim, hP0]
    obtain ⟨Rinf, _, hRinf⟩ := hasBasis_cobounded_norm.eventually_iff.mp hinfty
    let Rinf' : ℝ := max Rinf 2
    obtain ⟨δ₁, hδ₁, hPQ_bd⟩ := Metric.continuousAt_iff.mp hPQ_cont ε hε
    refine ⟨min δ₁ Rinf'⁻¹, lt_min hδ₁ (inv_pos.mpr (by positivity)), fun {u} hu => ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; simp [K, hε]
    · have hu_δ₁ : dist u 0 < δ₁ := hu.trans_le (min_le_left _ _)
      have hu_R : dist u 0 < Rinf'⁻¹ := hu.trans_le (min_le_right _ _)
      rw [Complex.dist_eq, sub_zero] at hu_R
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hu_inv : Rinf ≤ ‖u⁻¹‖ := by
        rw [norm_inv]
        have h1 : Rinf' < ‖u‖⁻¹ := (lt_inv_comm₀ hu_pos (by positivity)).mp hu_R
        exact (le_max_left Rinf 2).trans h1.le
      have hφ_eq : φ u⁻¹ = u⁻¹ * G u := by simpa [inv_inv] using hRinf hu_inv
      have hKu_eq : K u = Q_lim u := by
        simp only [K, if_neg hu0, h, inv_inv, Q_lim, if_neg hu0, P_sum]
        have hA_eq : A.eval (φ u⁻¹) =
            ∑ k ∈ Finset.range (d + 1), A.coeff k * (u⁻¹) ^ k * (G u) ^ k := by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hAd)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hφ_eq, mul_pow]
          ring
        rw [hA_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : u ^ d * (u⁻¹) ^ k = u ^ (d - k) := by
          conv_lhs => rw [← Nat.sub_add_cancel hkd]
          rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, mul_one]
        calc u ^ d * (A.coeff k * (u⁻¹) ^ k * (G u) ^ k) * g u⁻¹
            = A.coeff k * (u ^ d * (u⁻¹) ^ k) * (G u) ^ k * g u⁻¹ := by ring
          _ = A.coeff k * u ^ (d - k) * (G u) ^ k * g u⁻¹ := by rw [hpow]
      rw [hKu_eq, show K 0 = Q_lim 0 by simp [K, hPQ0, L₀]]
      exact hPQ_bd hu_δ₁
  have hK_diff_punct : DifferentiableOn ℂ K (Metric.ball (0 : ℂ) r₀⁻¹ \ {0}) := by
    intro u hu
    have hu_ball : u ∈ Metric.ball (0 : ℂ) r₀⁻¹ := hu.1
    have hu0 : u ≠ 0 := by simpa using hu.2
    rw [Metric.mem_ball, dist_zero_right] at hu_ball
    have hu_inv : r₀ < ‖u⁻¹‖ := by
      rw [norm_inv]
      exact (lt_inv_comm₀ hr₀_pos (norm_pos_iff.mpr hu0)).mpr hu_ball
    have hu_inv1 : 1 < ‖u⁻¹‖ := hr₀_gt1.trans hu_inv
    have hd_inv : DifferentiableAt ℂ (fun x : ℂ => x⁻¹) u := differentiableAt_inv hu0
    have hd_φ : DifferentiableAt ℂ (fun x : ℂ => φ x⁻¹) u :=
      (hφ u⁻¹ hu_inv1).differentiableAt.comp u hd_inv
    have hd_g : DifferentiableAt ℂ (fun x : ℂ => g x⁻¹) u :=
      (hg_an u⁻¹ hu_inv1).differentiableAt.comp u hd_inv
    have hd_A : DifferentiableAt ℂ (fun x : ℂ => A.eval (φ x⁻¹)) u :=
      (A.differentiable.differentiableAt).comp u hd_φ
    have hd_h : DifferentiableAt ℂ (fun x : ℂ => h x⁻¹) u := by
      have : (fun x : ℂ => h x⁻¹) = fun x => x ^ d * A.eval (φ x⁻¹) * g x⁻¹ := by
        ext x; simp [h]
      rw [this]
      exact (((differentiableAt_id.pow d).mul hd_A).mul hd_g)
    exact (hd_h.congr_of_eventuallyEq ((eventually_ne_nhds hu0).mono fun x hx => by
      simp [K, hx])).differentiableWithinAt
  have hK_diff : DifferentiableOn ℂ K (Metric.ball (0 : ℂ) r₀⁻¹) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (inv_pos.mpr hr₀_pos)))).mp
      ⟨hK_diff_punct, hK_cont0⟩
  let b : ℕ → ℂ := fun m => (m.factorial : ℂ)⁻¹ * iteratedDeriv m K 0 * (r : ℂ)⁻¹ ^ m
  have hb0 : b 0 = A.coeff d := by simp [b, K]
  have hr_inv_lt : (r : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) r₀⁻¹ := by
    rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_real, Real.norm_of_nonneg hrp.le]
    exact inv_strictAnti₀ hr₀_pos hr₀_lt_r
  have hb_sum : Summable (fun m => ‖b m‖) := by
    let r' : ℝ := (r₀ + r) / 2
    have hr'0 : r₀ < r' := by dsimp [r']; linarith
    have hr'r : r' < r := by dsimp [r']; linarith
    have hr'p : 0 < r' := hr₀_pos.trans hr'0
    have hr'inv : (r' : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) r₀⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr'p.le]
      exact inv_strictAnti₀ hr₀_pos hr'0
    have hs := (Complex.hasSum_taylorSeries_on_ball hK_diff hr'inv).summable
    have hlim0 : Tendsto (fun m : ℕ =>
        (m.factorial : ℂ)⁻¹ * iteratedDeriv m K 0 * (r' : ℂ)⁻¹ ^ m) atTop (𝓝 0) := by
      simpa only [sub_zero, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
        hs.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 1 one_pos
    let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun m => ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m K 0 * (r' : ℂ)⁻¹ ^ m‖)
    let M : ℝ := max M₀ 1
    have hbd : ∀ m : ℕ, ‖b m‖ ≤ M * (r' / r) ^ m := fun m => by
      have h1 : ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m K 0 * (r' : ℂ)⁻¹ ^ m‖ ≤ M := by
        by_cases hm : m < N + 1
        · exact (Finset.le_sup' (fun m => ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m K 0 * (r' : ℂ)⁻¹ ^ m‖) (Finset.mem_range.mpr hm)).trans (le_max_left M₀ 1)
        · have hm' := hN m (by omega)
          rw [dist_zero_right] at hm'; exact hm'.le.trans (le_max_right _ _)
      have hnorm : ‖b m‖ = ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m K 0 * (r' : ℂ)⁻¹ ^ m‖ *
          (r' / r) ^ m := by
        dsimp only [b]
        have hnr : ‖(r : ℂ)⁻¹ ^ m‖ = (r ^ m)⁻¹ := by
          rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hrp.le, inv_pow]
        have hnr' : ‖(r' : ℂ)⁻¹ ^ m‖ = (r' ^ m)⁻¹ := by
          rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr'p.le, inv_pow]
        have h1_eq : ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m K 0 * (r : ℂ)⁻¹ ^ m‖ =
            ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m K 0‖ * (r ^ m)⁻¹ := by
          rw [norm_mul, hnr]
        have h2_eq : ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m K 0 * (r' : ℂ)⁻¹ ^ m‖ =
            ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m K 0‖ * (r' ^ m)⁻¹ := by
          rw [norm_mul, hnr']
        rw [h1_eq, h2_eq, mul_assoc]
        congr 1
        rw [div_pow r' r m, div_eq_mul_inv (r' ^ m) (r ^ m), inv_mul_cancel_left₀ (pow_ne_zero m hr'p.ne')]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact ((summable_geometric_of_lt_one (by positivity)
      ((div_lt_one hrp).mpr hr'r)).mul_left M).of_norm_bounded
      (fun k => by rw [norm_norm]; exact hbd k)
  have hK_sum : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun m : ℕ => b m * z ^ m) (K ((r : ℂ)⁻¹ * z)) := by
    intro z hz
    have hmem : (r : ℂ)⁻¹ * z ∈ Metric.ball (0 : ℂ) r₀⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hrp.le, hz, mul_one]
      exact inv_strictAnti₀ hr₀_pos hr₀_lt_r
    have hs := Complex.hasSum_taylorSeries_on_ball hK_diff hmem
    refine hs.congr_fun fun m => ?_
    dsimp only [b]
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_pow]
    ring
  have henergy := circle_power_series_energy hb_sum hK_sum
  have h0_le : ‖b 0‖ ^ 2 ≤ Real.circleAverage (fun z => ‖K ((r : ℂ)⁻¹ * z)‖ ^ 2) 0 1 := by
    rw [← henergy.tsum_eq]
    exact henergy.summable.le_tsum 0 (fun _ _ => sq_nonneg _)
  rw [hb0] at h0_le
  have havg_eq : Real.circleAverage (fun z => ‖K ((r : ℂ)⁻¹ * z)‖ ^ 2) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖h (circleMap 0 r θ)‖ ^ 2 := by
    rw [Real.circleAverage, smul_eq_mul]
    congr 1
    have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖K ((r : ℂ)⁻¹ * circleMap 0 1 θ)‖ ^ 2 =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖K ((r : ℂ)⁻¹ * circleMap 0 1 (2 * Real.pi - θ))‖ ^ 2 := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun θ => ‖K ((r : ℂ)⁻¹ * circleMap 0 1 θ)‖ ^ 2) (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
      simp only [sub_self, sub_zero] at h
      exact h.symm
    rw [hsub]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcm_inv : (r : ℂ)⁻¹ * circleMap 0 1 (2 * Real.pi - θ) = (circleMap 0 r θ)⁻¹ := by
      rw [circleMap_zero, circleMap_zero, Complex.ofReal_one, one_mul]
      have hce : Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
          (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
        rw [← Complex.exp_neg]
        have harg : (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
            -((θ : ℂ) * Complex.I) + ((1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
      rw [hce, mul_inv]
    have hcm_ne : (circleMap 0 r θ)⁻¹ ≠ 0 := by
      simp [circleMap_zero, hrp.ne', Complex.exp_ne_zero]
    rw [hcm_inv]
    simp [K, hcm_ne]
  have h0_mul : 2 * Real.pi * ‖A.coeff d‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h (circleMap 0 r θ)‖ ^ 2 := by
    rw [havg_eq] at h0_le
    have := mul_le_mul_of_nonneg_left h0_le Real.two_pi_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at this
  have hh_eq : ∀ θ : ℝ,
      ‖h (circleMap 0 r θ)‖ ^ 2 =
        (r ^ (2 * d + 1))⁻¹ *
          (‖A.eval (φ (circleMap 0 r θ))‖ ^ 2 * (r * ‖deriv φ (circleMap 0 r θ)‖)) := by
    intro θ
    have hW : ‖circleMap 0 r θ‖ = r := by simp [circleMap_zero, abs_of_pos hrp]
    have hWin : 1 < ‖circleMap 0 r θ‖ := hr.trans_eq hW.symm
    dsimp only [h]
    have hg2 : ‖g (circleMap 0 r θ)‖ ^ 2 = ‖deriv φ (circleMap 0 r θ)‖ := by
      rw [← norm_pow, hg_sq _ hWin]
    rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_pow, norm_inv, hW, ← pow_mul, inv_pow, hg2]
    have hd2 : r ^ (d * 2) * r = r ^ (2 * d + 1) := by rw [← pow_succ, mul_comm 2 d]
    field_simp [hrp.ne', (pow_pos hrp (d * 2)).ne', (pow_pos hrp (2 * d + 1)).ne']
    rw [show r ^ (2 * d + 1) = r ^ (d * 2) * r from hd2.symm]; ring
  have hlevel := exterior_level_weighted_integral hn hφ hb he hr
    (A.continuous.norm.pow 2) (fun _ => sq_nonneg _)
  have hpow_ge1 : 1 ≤ r ^ (2 * d + 1) := one_le_pow₀ hr.le
  have hpow_pos : 0 < r ^ (2 * d + 1) := pow_pos hrp _
  have hrhs_int_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h (circleMap 0 r θ)‖ ^ 2 =
      (r ^ (2 * d + 1))⁻¹ *
        ∫ z in {z : ℂ | ‖Q.eval z‖ = r ^ n}, ‖A.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) := by
    simp_rw [hh_eq, intervalIntegral.integral_const_mul]
    congr 1
    exact hlevel.symm
  rw [hrhs_int_eq] at h0_mul
  have hmul : r ^ (2 * d + 1) * (2 * Real.pi * ‖A.coeff d‖ ^ 2) ≤
      ∫ z in {z : ℂ | ‖Q.eval z‖ = r ^ n}, ‖A.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) := by
    calc r ^ (2 * d + 1) * (2 * Real.pi * ‖A.coeff d‖ ^ 2)
        ≤ r ^ (2 * d + 1) * ((r ^ (2 * d + 1))⁻¹ *
            ∫ z in {z : ℂ | ‖Q.eval z‖ = r ^ n}, ‖A.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) :=
          mul_le_mul_of_nonneg_left h0_mul hpow_pos.le
      _ = ∫ z in {z : ℂ | ‖Q.eval z‖ = r ^ n}, ‖A.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul]
  have h1_le : 2 * Real.pi * ‖A.coeff d‖ ^ 2 ≤ r ^ (2 * d + 1) * (2 * Real.pi * ‖A.coeff d‖ ^ 2) :=
    le_mul_of_one_le_left (by positivity) hpow_ge1
  exact h1_le.trans hmul

private lemma strictMonoOn_Icc_bounds {c : ℕ → ℝ} {a b : ℝ} {N : ℕ}
    (hc0 : c 0 = a) (hcN : c N = b) (hmono : StrictMonoOn c (Icc 0 N)) {s : ℕ} (hs : s < N) :
    a ≤ c s ∧ c (s + 1) ≤ b := by
  refine ⟨hc0 ▸ (if h0 : s = 0 then h0 ▸ le_rfl else
      (hmono ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.pos_of_ne_zero h0)).le),
    hcN ▸ (if h1 : s + 1 = N then h1 ▸ le_rfl else
      (hmono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, le_rfl⟩ (by omega)).le)⟩

private lemma partition_Ioo_diff_finset_ab {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ (N : ℕ) (c : ℕ → ℝ), 0 < N ∧ N ≤ S.card + 1 ∧ c 0 = a ∧ c N = b ∧
      StrictMonoOn c (Icc 0 N) ∧
      (∀ s < N, (Ioo (c s) (c (s + 1))) ∩ (S : Set ℝ) = ∅) ∧
      (Ioo a b \ (S : Set ℝ)) = ⋃ s ∈ Finset.range N, Ioo (c s) (c (s + 1)) := by
  classical
  let S₀ : Finset ℝ := S.filter (fun x => x ∈ Ioo a b)
  have hind : ∀ (T : Finset ℝ), (∀ x ∈ T, x ∈ Ioo a b) →
      ∃ (N : ℕ) (c : ℕ → ℝ), 0 < N ∧ N ≤ T.card + 1 ∧ c 0 = a ∧ c N = b ∧
        StrictMonoOn c (Icc 0 N) ∧
        (∀ s < N, (Ioo (c s) (c (s + 1))) ∩ (T : Set ℝ) = ∅) ∧
        (Ioo a b \ (T : Set ℝ)) = ⋃ s ∈ Finset.range N, Ioo (c s) (c (s + 1)) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1, fun k => if k = 0 then a else b, one_pos, by simp, rfl, rfl,
        fun i hi j hj hij => by have := hi.2; have := hj.2; simp [show i = 0 by omega, show j = 1 by omega, hab],
        fun s _ => by simp, by simp⟩
    | @insert x T hx ih =>
      obtain ⟨N, c, hN, hN_card, hc0, hcN, hmono, hdisj, hcov⟩ := ih fun y hy => hT y (Finset.mem_insert_of_mem hy)
      have hx_in : x ∈ Ioo a b \ (T : Set ℝ) := ⟨hT x (Finset.mem_insert_self x T), fun h => hx (Finset.mem_coe.mp h)⟩
      rw [hcov] at hx_in
      obtain ⟨s₀, hs₀, hx_s₀⟩ := by simpa only [mem_iUnion, Finset.mem_range, exists_prop] using hx_in
      let c' : ℕ → ℝ := fun k => if k ≤ s₀ then c k else if k = s₀ + 1 then x else c (k - 1)
      have hc'_lt : ∀ k < N + 1, c' k < c' (k + 1) := fun k hk => by
        by_cases h1 : k < s₀
        · dsimp [c']; simp only [if_pos h1.le, if_pos (show k + 1 ≤ s₀ from h1)]
          exact hmono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.lt_succ_self k)
        · by_cases h2 : k = s₀
          · subst h2; dsimp [c']; simp only [le_refl, ↓reduceIte, show ¬ k + 1 ≤ k by omega]; exact hx_s₀.1
          · by_cases h3 : k = s₀ + 1
            · subst h3; dsimp [c']; simp only [show ¬ s₀ + 1 ≤ s₀ by omega, ↓reduceIte,
                show ¬ s₀ + 1 + 1 ≤ s₀ by omega, show s₀ + 1 + 1 ≠ s₀ + 1 by omega, Nat.add_sub_cancel]; exact hx_s₀.2
            · dsimp [c']; simp only [if_neg (show ¬ k ≤ s₀ by omega), if_neg h3,
                if_neg (show ¬ k + 1 ≤ s₀ by omega), if_neg (show k + 1 ≠ s₀ + 1 by omega),
                show k + 1 - 1 = (k - 1) + 1 by omega]
              exact hmono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)
      have hc'_mono : StrictMonoOn c' (Icc 0 (N + 1)) := fun i hi j hj hij => by
        have hstep : ∀ d m : ℕ, m + d ≤ N + 1 → 0 < d → c' m < c' (m + d) := fun d => by
          induction d with
          | zero => intro _ _ hd; omega
          | succ d ihd =>
            intro m hmd _; rcases Nat.eq_zero_or_pos d with rfl | hdp
            · simpa using hc'_lt m (by omega)
            · exact (ihd m (by omega) hdp).trans (hc'_lt (m + d) (by omega))
        have hadd : i + (j - i) = j := Nat.add_sub_cancel' hij.le
        exact hadd ▸ hstep (j - i) i (by rw [hadd]; exact hj.2) (Nat.sub_pos_of_lt hij)
      have hc'0 : c' 0 = a := by dsimp [c']; simp [hc0]
      have hc'N : c' (N + 1) = b := by
        dsimp [c']; rw [if_neg (by omega), if_neg (by omega)]; simpa using hcN
      have hsub_old : ∀ s < N + 1, ∃ s' < N, Ioo (c' s) (c' (s + 1)) ⊆ Ioo (c s') (c (s' + 1)) := fun s hs => by
        by_cases h1 : s < s₀
        · exact ⟨s, by omega, fun u hu => by dsimp [c'] at hu; simpa [show s ≤ s₀ by omega, show s + 1 ≤ s₀ by omega] using hu⟩
        · by_cases h2 : s = s₀
          · exact ⟨s₀, hs₀, fun u hu => by
              dsimp [c'] at hu; simp only [h2, le_refl, ↓reduceIte, show ¬ s₀ + 1 ≤ s₀ by omega] at hu; exact ⟨hu.1, hu.2.trans hx_s₀.2⟩⟩
          · by_cases h3 : s = s₀ + 1
            · exact ⟨s₀, hs₀, fun u hu => by
                dsimp [c'] at hu; simp only [h3, show ¬ s₀ + 1 ≤ s₀ by omega, ↓reduceIte, show ¬ s₀ + 1 + 1 ≤ s₀ by omega,
                  show s₀ + 1 + 1 ≠ s₀ + 1 by omega, Nat.add_sub_cancel] at hu; exact ⟨hx_s₀.1.trans hu.1, hu.2⟩⟩
            · exact ⟨s - 1, by omega, fun u hu => by
                dsimp [c'] at hu
                simp only [if_neg (show ¬ s ≤ s₀ by omega), if_neg h3, if_neg (show ¬ s + 1 ≤ s₀ by omega),
                  if_neg (show s + 1 ≠ s₀ + 1 by omega)] at hu
                rwa [show s - 1 + 1 = s by omega]⟩
      have hnex : ∀ s < N + 1, x ∉ Ioo (c' s) (c' (s + 1)) := fun s hs hmem => by
        rw [show x = c' (s₀ + 1) by dsimp [c']; simp [show ¬ s₀ + 1 ≤ s₀ by omega]] at hmem
        rcases lt_or_ge s (s₀ + 1) with h1 | h1
        · exact (hc'_mono.le_iff_le ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ |>.mpr (by omega : s + 1 ≤ s₀ + 1)).not_gt hmem.2
        · exact (hc'_mono.le_iff_le ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ |>.mpr h1).not_gt hmem.1
      refine ⟨N + 1, c', Nat.succ_pos N, by rw [Finset.card_insert_of_notMem hx]; omega, hc'0, hc'N, hc'_mono, fun s hs => ?_, ?_⟩
      · ext t; simp only [mem_inter_iff, Finset.coe_insert, mem_insert_iff, Finset.mem_coe, mem_empty_iff_false, iff_false, not_and]
        rintro hts (rfl | htT)
        · exact hnex s hs hts
        · obtain ⟨s', hs', hsub⟩ := hsub_old s hs
          have hm : t ∈ Ioo (c s') (c (s' + 1)) ∩ (T : Set ℝ) := ⟨hsub hts, htT⟩
          rwa [hdisj s' hs'] at hm
      · ext t; simp only [mem_diff, Finset.coe_insert, mem_insert_iff, Finset.mem_coe, not_or, mem_iUnion, Finset.mem_range, exists_prop]
        constructor
        · rintro ⟨⟨ht_a, ht_b⟩, ht_nex, ht_nT⟩
          have ht_u : t ∈ ⋃ s ∈ Finset.range N, Ioo (c s) (c (s + 1)) :=
            hcov ▸ (⟨⟨ht_a, ht_b⟩, ht_nT⟩ : t ∈ Ioo a b \ (T : Set ℝ))
          obtain ⟨s, hs, ht_s⟩ := by simpa only [mem_iUnion, Finset.mem_range, exists_prop] using ht_u
          by_cases h1 : s < s₀
          · refine ⟨s, by omega, ?_⟩; dsimp [c']; simpa [show s ≤ s₀ by omega, show s + 1 ≤ s₀ by omega] using ht_s
          · by_cases h2 : s = s₀
            · subst h2; rcases lt_trichotomy t x with hlt | rfl | hgt
              · refine ⟨s, by omega, ?_⟩; dsimp [c']; simp only [le_refl, ↓reduceIte, show ¬ s + 1 ≤ s by omega]; exact ⟨ht_s.1, hlt⟩
              · exact absurd rfl ht_nex
              · refine ⟨s + 1, by omega, ?_⟩; dsimp [c']; simp only [show ¬ s + 1 ≤ s by omega, ↓reduceIte,
                  show ¬ s + 1 + 1 ≤ s by omega, show s + 1 + 1 ≠ s + 1 by omega, Nat.add_sub_cancel]; exact ⟨hgt, ht_s.2⟩
            · refine ⟨s + 1, by omega, ?_⟩; dsimp [c']
              simp only [if_neg (show ¬ s + 1 ≤ s₀ by omega), if_neg (show s + 1 ≠ s₀ + 1 by omega),
                if_neg (show ¬ s + 1 + 1 ≤ s₀ by omega), if_neg (show s + 1 + 1 ≠ s₀ + 1 by omega), Nat.add_sub_cancel]; exact ht_s
        · rintro ⟨s, hs, ht_s⟩
          have hb := strictMonoOn_Icc_bounds hc'0 hc'N hc'_mono hs
          refine ⟨⟨hb.1.trans_lt ht_s.1, ht_s.2.trans_le hb.2⟩, fun h => hnex s hs (h ▸ ht_s), fun htT => ?_⟩
          obtain ⟨s', hs', hsub⟩ := hsub_old s hs
          have hm : t ∈ Ioo (c s') (c (s' + 1)) ∩ (T : Set ℝ) := ⟨hsub ht_s, htT⟩
          rwa [hdisj s' hs'] at hm
  obtain ⟨N, c, hN, hN_card, hc0, hcN, hmono, hdisj, hcov⟩ := hind S₀ fun _ hx => (Finset.mem_filter.mp hx).2
  refine ⟨N, c, hN, hN_card.trans (Nat.succ_le_succ (Finset.card_filter_le _ _)), hc0, hcN, hmono, fun s hs => ?_, ?_⟩
  · ext t; simp only [mem_inter_iff, Finset.mem_coe, mem_empty_iff_false, iff_false, not_and]
    intro ht_s htS
    have hb := strictMonoOn_Icc_bounds hc0 hcN hmono hs
    have hm : t ∈ Ioo (c s) (c (s + 1)) ∩ (S₀ : Set ℝ) := ⟨ht_s, Finset.mem_filter.mpr ⟨htS, hb.1.trans_lt ht_s.1, ht_s.2.trans_le hb.2⟩⟩
    rwa [hdisj s hs] at hm
  · ext t; simp only [mem_diff, Finset.mem_coe]
    exact ⟨fun ⟨h1, h2⟩ => hcov ▸ ⟨h1, fun h => h2 (Finset.mem_filter.mp h).1⟩,
      fun h => by rw [← hcov] at h; exact ⟨h.1, fun hs => h.2 (Finset.mem_filter.mpr ⟨hs, h.1⟩)⟩⟩

private lemma arcSet_Ioo_measure_le_any {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.Monic)
    (hdp : p.natDegree = n) {a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) (hb2pi : b ≤ 2 * Real.pi)
    (hba : b - a < 2 * Real.pi) :
    (μH[1] : Measure ℂ) (arcSet p (Ioo a b)) ≤
      ENNReal.ofReal (8 * (n : ℝ) ^ 3 * (b - a) ^ (1 / (n : ℝ))) := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [arcSet]
  let S : Finset ℝ := badAngles_finset p
  have hS_card : S.card ≤ n - 1 := by
    have hp'_deg : p.derivative.natDegree ≤ n - 1 := by
      rw [← hdp]; exact Polynomial.natDegree_derivative_le p
    have hcard1 : S.card ≤ (critVals_finset p).card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    have hcard2 : (critVals_finset p).card ≤ p.derivative.roots.toFinset.card :=
      Finset.card_image_le
    have hcard3 : p.derivative.roots.toFinset.card ≤ p.derivative.roots.card :=
      Multiset.toFinset_card_le _
    have hp'_ne : p.derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : ℂ[X] => f.coeff (n - 1)) h0
      rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega,
        show p.coeff n = 1 from by simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff] at hc
      simp only [Polynomial.coeff_zero, one_mul] at hc
      have : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
      rw [this] at hc
      exact Nat.cast_ne_zero.mpr (show n ≠ 0 by omega) hc
    have hcard4 : p.derivative.roots.card ≤ p.derivative.natDegree := Polynomial.card_roots' _
    omega
  obtain ⟨N, c, hN_pos, hN_card, hc0, hcN, hmono, hdisj, hcov⟩ :=
    partition_Ioo_diff_finset_ab hab_lt S
  have hN_le : N ≤ n := by omega
  let E_pts : Set ℂ := ⋃ t ∈ S, {z : ℂ | p.eval z = Complex.exp ((t : ℂ) * Complex.I)}
  have hE_zero : (μH[1] : Measure ℂ) E_pts = 0 :=
    (measure_biUnion_null_iff S.countable_toSet).mpr fun t _ =>
      hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval p (by rw [hdp]; exact hn) _)
  have harc_sub : arcSet p (Ioo a b) ⊆
      (⋃ s ∈ Finset.range N, arcSet p (Ioo (c s) (c (s + 1)))) ∪ E_pts := by
    rintro z ⟨t, ht_ab, hzt⟩
    by_cases htS : t ∈ S
    · exact Or.inr (mem_biUnion htS hzt)
    · have ht_diff : t ∈ Ioo a b \ (S : Set ℝ) := ⟨ht_ab, htS⟩
      rw [hcov] at ht_diff
      simp only [mem_iUnion, Finset.mem_range, exists_prop] at ht_diff
      obtain ⟨s, hs, hts⟩ := ht_diff
      exact Or.inl (mem_biUnion (Finset.mem_range.mpr hs) ⟨t, hts, hzt⟩)
  have hsub_meas : ∀ s ∈ Finset.range N,
      (μH[1] : Measure ℂ) (arcSet p (Ioo (c s) (c (s + 1)))) ≤
        ENNReal.ofReal (8 * (n : ℝ) ^ 2 * (b - a) ^ (1 / (n : ℝ))) := by
    intro s hs
    have hs_lt : s < N := Finset.mem_range.mp hs
    have hcs_lt : c s < c (s + 1) :=
      hmono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.lt_succ_self s)
    have hcs_ge_a : a ≤ c s := by
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · rw [hc0]
      · exact hc0 ▸ (hmono ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, by omega⟩ hs0).le
    have hcs1_le_b : c (s + 1) ≤ b := by
      by_cases hsn : s + 1 = N
      · rw [hsn, hcN]
      · exact hcN ▸ (hmono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, le_rfl⟩ (by omega)).le
    have hsub_Ioo : Ioo (c s) (c (s + 1)) ⊆ Ioo 0 (2 * Real.pi) := fun t ht =>
      ⟨lt_of_le_of_lt (ha0.trans hcs_ge_a) ht.1, lt_of_lt_of_le ht.2 (hcs1_le_b.trans hb2pi)⟩
    have hreg : ∀ t ∈ Ioo (c s) (c (s + 1)), Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset p := by
      intro t ht
      refine not_mem_critVals_of_not_mem_badAngles (hsub_Ioo ht) fun hmem => ?_
      have hm : t ∈ Ioo (c s) (c (s + 1)) ∩ (S : Set ℝ) := ⟨ht, Finset.mem_coe.mpr hmem⟩
      rw [hdisj s hs_lt] at hm
      exact hm
    have hle := arcSet_Ioo_measure_le hn hp hdp hcs_lt.le (by linarith) hreg
    refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiff_le : c (s + 1) - c s ≤ b - a := by linarith
    gcongr
  calc (μH[1] : Measure ℂ) (arcSet p (Ioo a b))
      ≤ (μH[1] : Measure ℂ) ((⋃ s ∈ Finset.range N, arcSet p (Ioo (c s) (c (s + 1)))) ∪ E_pts) :=
        measure_mono harc_sub
    _ ≤ (μH[1] : Measure ℂ) (⋃ s ∈ Finset.range N, arcSet p (Ioo (c s) (c (s + 1)))) +
          (μH[1] : Measure ℂ) E_pts := measure_union_le _ _
    _ = (μH[1] : Measure ℂ) (⋃ s ∈ Finset.range N, arcSet p (Ioo (c s) (c (s + 1)))) := by
        rw [hE_zero, add_zero]
    _ ≤ ∑ s ∈ Finset.range N, (μH[1] : Measure ℂ) (arcSet p (Ioo (c s) (c (s + 1)))) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Finset.range N, ENNReal.ofReal (8 * (n : ℝ) ^ 2 * (b - a) ^ (1 / (n : ℝ))) :=
        Finset.sum_le_sum hsub_meas
    _ = ENNReal.ofReal ((N : ℝ) * (8 * (n : ℝ) ^ 2 * (b - a) ^ (1 / (n : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast N,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ ≤ ENNReal.ofReal (8 * (n : ℝ) ^ 3 * (b - a) ^ (1 / (n : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hN_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hN_le
        have hpow_nn : 0 ≤ (b - a) ^ (1 / (n : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr hab) _
        calc (N : ℝ) * (8 * (n : ℝ) ^ 2 * (b - a) ^ (1 / (n : ℝ)))
            ≤ (n : ℝ) * (8 * (n : ℝ) ^ 2 * (b - a) ^ (1 / (n : ℝ))) := by gcongr
          _ = 8 * (n : ℝ) ^ 3 * (b - a) ^ (1 / (n : ℝ)) := by ring

private lemma lemniscateLength_finite_of_monic {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.Monic) (hdp : p.natDegree = n) :
    Erdos114.lemniscateLength p ≠ ⊤ := by
  let E_fin : Set ℂ := {z : ℂ | p.eval z = 1} ∪ {z : ℂ | p.eval z = -1}
  have hE_zero : (μH[1] : Measure ℂ) E_fin = 0 := by
    rw [measure_union_null_iff]
    exact ⟨hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval p (by rw [hdp]; exact hn) 1),
      hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval p (by rw [hdp]; exact hn) (-1))⟩
  have hcov : Erdos114.lemniscate p ⊆
      arcSet p (Ioo 0 Real.pi) ∪ arcSet p (Ioo Real.pi (2 * Real.pi)) ∪ E_fin := by
    intro z hz
    obtain ⟨t, ht, htz⟩ := exp_mul_I_surj_circle hz
    rcases lt_trichotomy t Real.pi with hlt | rfl | hgt
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact Or.inr (Or.inl (by simpa using htz.symm))
      · exact Or.inl (Or.inl ⟨t, ⟨ht0, hlt⟩, htz.symm⟩)
    · exact Or.inr (Or.inr (by simpa using htz.symm))
    · exact Or.inl (Or.inr ⟨t, ⟨hgt, ht.2⟩, htz.symm⟩)
  have h1 : (μH[1] : Measure ℂ) (arcSet p (Ioo 0 Real.pi)) < ⊤ :=
    (arcSet_Ioo_measure_le_any hn hp hdp Real.pi_pos.le le_rfl (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).trans_lt ENNReal.ofReal_lt_top
  have h2 : (μH[1] : Measure ℂ) (arcSet p (Ioo Real.pi (2 * Real.pi))) < ⊤ :=
    (arcSet_Ioo_measure_le_any hn hp hdp (by linarith [Real.pi_pos]) Real.pi_pos.le le_rfl
      (by linarith [Real.pi_pos])).trans_lt ENNReal.ofReal_lt_top
  have hlt : Erdos114.lemniscateLength p < ⊤ := by
    refine (measure_mono hcov).trans_lt ?_
    refine (measure_union_le _ _).trans_lt ?_
    rw [hE_zero, add_zero]
    exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
  exact hlt.ne

private lemma exp_I_lip (t₁ t₂ : ℝ) :
    ‖Complex.exp ((t₁ : ℂ) * Complex.I) - Complex.exp ((t₂ : ℂ) * Complex.I)‖ ≤ |t₁ - t₂| := by
  have hd : ∀ s ∈ Icc (min t₁ t₂) (max t₁ t₂),
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := fun s _ => by
    have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.I) (1 * Complex.I) s :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    exact ((Complex.hasDerivAt_exp _).comp s h1).congr_deriv (by ring)
  have hle := (convex_Icc (min t₁ t₂) (max t₁ t₂)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt)
    (fun s _ => by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one])
    (⟨min_le_right _ _, le_max_right _ _⟩ : t₂ ∈ Icc (min t₁ t₂) (max t₁ t₂))
    (⟨min_le_left _ _, le_max_left _ _⟩ : t₁ ∈ Icc (min t₁ t₂) (max t₁ t₂))
  simpa [Real.norm_eq_abs] using hle

private lemma monic_unit_level_mem_closedBall {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.Monic) (hdp : p.natDegree = n) {M R : ℝ}
    (hM : ∑ m ∈ Finset.range n, ‖p.coeff m‖ ≤ M) (hM_nn : 0 ≤ M) (hR : 2 + M < R)
    (hR_ge1 : 1 ≤ R) {z : ℂ} (hz : ‖p.eval z‖ = 1) : z ∈ Metric.closedBall (0 : ℂ) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hgt
  have hz1 : 1 ≤ ‖z‖ := hR_ge1.trans hgt.le
  have hdiff := (monic_eval_div_pow_sub_one_le hn hp hdp hz1).trans
    (div_le_div_of_nonneg_right hM (by positivity))
  have hnorm_z_gt : 2 + M < ‖z‖ := hR.trans hgt
  have hz_pos : 0 < ‖z‖ := by positivity
  have hz2 : 2 < ‖z‖ - M := by linarith
  have hdiff' : 1 - M / ‖z‖ ≤ 1 / ‖z‖ ^ n := by
    have h1 := norm_sub_norm_le 1 (p.eval z / z ^ n)
    rw [norm_one, norm_sub_rev, norm_div, norm_pow, hz] at h1
    linarith
  have h2_div : 2 / ‖z‖ < 1 / ‖z‖ ^ n := by
    have hlt : 2 / ‖z‖ < 1 - M / ‖z‖ := by
      have : 1 - M / ‖z‖ = (‖z‖ - M) / ‖z‖ := by field_simp [hz_pos.ne']
      rw [this]
      exact div_lt_div_of_pos_right hz2 hz_pos
    exact hlt.trans_le hdiff'
  have hmul : 2 * ‖z‖ ^ (n - 1) < 1 := by
    have hpow_pos : 0 < ‖z‖ ^ n := pow_pos hz_pos n
    have h1 := mul_lt_mul_of_pos_right h2_div hpow_pos
    have hpow_eq : 2 / ‖z‖ * ‖z‖ ^ n = 2 * ‖z‖ ^ (n - 1) := by
      have hne : n = n - 1 + 1 := (Nat.sub_add_cancel hn).symm
      conv_lhs => rw [hne, pow_succ]
      field_simp [hz_pos.ne']
    have h2 := div_mul_cancel₀ (1 : ℝ) hpow_pos.ne'
    linarith
  have hz_ge1 : 1 ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ (by linarith)
  linarith

private lemma poly_lower_bound_on_ball {r_poly p : ℂ[X]} {z₀ : ℂ} {ρ m_deriv : ℝ}
    (hm : 0 < m_deriv) (hc₀ : m_deriv ≤ ‖p.derivative.eval z₀‖)
    (hbd : ∀ z ∈ Metric.ball z₀ ρ, ‖r_poly.derivative.eval z - p.derivative.eval z₀‖ < ‖p.derivative.eval z₀‖ / 2)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.ball z₀ ρ) (hz₂ : z₂ ∈ Metric.ball z₀ ρ) :
    m_deriv / 2 ≤ ‖r_poly.derivative.eval z₁‖ ∧
    (m_deriv / 2) * ‖z₂ - z₁‖ ≤ ‖r_poly.eval z₂ - r_poly.eval z₁‖ := by
  let c₀ : ℂ := p.derivative.eval z₀
  refine ⟨by
    have h1 := norm_sub_norm_le c₀ (r_poly.derivative.eval z₁)
    rw [norm_sub_rev] at h1
    dsimp [c₀] at h1
    linarith [hbd z₁ hz₁, hc₀], ?_⟩
  let seg : ℝ → ℂ := fun s => z₁ + (s : ℂ) * (z₂ - z₁)
  have hseg_mem : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ Metric.ball z₀ ρ := fun s hs => by
    rw [Metric.mem_ball, Complex.dist_eq] at hz₁ hz₂ ⊢
    have hconv : seg s - z₀ = (1 - (s : ℂ)) * (z₁ - z₀) + (s : ℂ) * (z₂ - z₀) := by dsimp [seg]; ring
    rw [hconv]
    calc ‖(1 - (s : ℂ)) * (z₁ - z₀) + (s : ℂ) * (z₂ - z₀)‖
        ≤ (1 - s) * ‖z₁ - z₀‖ + s * ‖z₂ - z₀‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
      _ < (1 - s) * ρ + s * ρ := by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simp [hz₁]
          · rcases eq_or_lt_of_le hs.2 with rfl | hs1
            · simp [hz₂]
            · exact add_lt_add (mul_lt_mul_of_pos_left hz₁ (by linarith)) (mul_lt_mul_of_pos_left hz₂ hs0)
      _ = ρ := by ring
  have hcont_seg : Continuous (fun s : ℝ => (r_poly.derivative.eval (seg s) - c₀) * (z₂ - z₁)) :=
    ((r_poly.derivative.continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).sub continuous_const).mul continuous_const
  have hcont_f' : Continuous (fun s : ℝ => r_poly.derivative.eval (seg s) * (z₂ - z₁)) :=
    (r_poly.derivative.continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => r_poly.eval (seg s))
    (f' := fun s => r_poly.derivative.eval (seg s) * (z₂ - z₁))
    (fun s _ => (((r_poly.hasDerivAt (seg s)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
      ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (z₂ - z₁) |>.const_add z₁)).congr_deriv
      (by simp [smul_eq_mul, mul_comm]))
    (hcont_f'.intervalIntegrable 0 1)
  have herr_int : ‖∫ s in (0 : ℝ)..1, (r_poly.derivative.eval (seg s) - c₀) * (z₂ - z₁)‖ ≤
      (‖c₀‖ / 2) * ‖z₂ - z₁‖ := by
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖(r_poly.derivative.eval (seg s) - c₀) * (z₂ - z₁)‖ ≤ (‖c₀‖ / 2) * ‖z₂ - z₁‖ := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbd _ (hseg_mem s (Ioc_subset_Icc_self hs))).le (norm_nonneg _)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hsplit : r_poly.eval z₂ - r_poly.eval z₁ =
      c₀ * (z₂ - z₁) + ∫ s in (0 : ℝ)..1, (r_poly.derivative.eval (seg s) - c₀) * (z₂ - z₁) := by
    have h0 : seg 0 = z₁ := by simp [seg]
    have h1 : seg 1 = z₂ := by simp [seg]
    have hsplit_int : c₀ * (z₂ - z₁) + ∫ s in (0 : ℝ)..1, (r_poly.derivative.eval (seg s) - c₀) * (z₂ - z₁) =
        ∫ s in (0 : ℝ)..1, r_poly.derivative.eval (seg s) * (z₂ - z₁) := by
      rw [← (by simp [intervalIntegral.integral_const] :
          ∫ _ in (0 : ℝ)..1, c₀ * (z₂ - z₁) = c₀ * (z₂ - z₁)),
        ← intervalIntegral.integral_add intervalIntegrable_const (hcont_seg.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun s _ => by ring
    rw [hsplit_int, hftc, h0, h1]
  have hnorm_c₀ : ‖c₀‖ * ‖z₂ - z₁‖ ≤ ‖r_poly.eval z₂ - r_poly.eval z₁‖ + (‖c₀‖ / 2) * ‖z₂ - z₁‖ := by
    have h1 : c₀ * (z₂ - z₁) = (r_poly.eval z₂ - r_poly.eval z₁) -
        ∫ s in (0 : ℝ)..1, (r_poly.derivative.eval (seg s) - c₀) * (z₂ - z₁) := by linear_combination -hsplit
    calc ‖c₀‖ * ‖z₂ - z₁‖ = ‖c₀ * (z₂ - z₁)‖ := (norm_mul _ _).symm
      _ ≤ ‖r_poly.eval z₂ - r_poly.eval z₁‖ + ‖∫ s in (0 : ℝ)..1, (r_poly.derivative.eval (seg s) - c₀) * (z₂ - z₁)‖ := by
          rw [h1]; exact norm_sub_le _ _
      _ ≤ ‖r_poly.eval z₂ - r_poly.eval z₁‖ + (‖c₀‖ / 2) * ‖z₂ - z₁‖ := add_le_add_right herr_int _
  linarith [mul_le_mul_of_nonneg_right hc₀ (norm_nonneg (z₂ - z₁))]

private lemma branch_hasDerivAt_of_exp {r_poly p : ℂ[X]} {γ : ℝ → ℂ} {z₀ : ℂ} {ρ m_deriv a b t₀ : ℝ}
    (hm : 0 < m_deriv) (hc₀ : m_deriv ≤ ‖p.derivative.eval z₀‖)
    (hbd : ∀ z ∈ Metric.ball z₀ ρ, ‖r_poly.derivative.eval z - p.derivative.eval z₀‖ < ‖p.derivative.eval z₀‖ / 2)
    (ht₀ : t₀ ∈ Ioo a b) (hopen : ∀ t ∈ Ioo a b, γ t ∈ Metric.ball z₀ ρ ∧ r_poly.eval (γ t) = Complex.exp ((t : ℂ) * Complex.I)) :
    m_deriv / 2 ≤ ‖r_poly.derivative.eval (γ t₀)‖ ∧
    HasDerivAt γ (Complex.I * Complex.exp ((t₀ : ℂ) * Complex.I) / r_poly.derivative.eval (γ t₀)) t₀ := by
  have hmem₀ := (hopen t₀ ht₀).1
  have hev₀ := (hopen t₀ ht₀).2
  have hderiv_lb := (poly_lower_bound_on_ball hm hc₀ hbd hmem₀ hmem₀).1
  have hderiv_ne : r_poly.derivative.eval (γ t₀) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hderiv_lb)
  refine ⟨hderiv_lb, ?_⟩
  have hlip_loc : ∀ t ∈ Ioo a b, ‖γ t - γ t₀‖ ≤ (2 / m_deriv) * |t - t₀| := fun t ht => by
    have hlo := (poly_lower_bound_on_ball hm hc₀ hbd hmem₀ (hopen t ht).1).2
    rw [(hopen t ht).2, hev₀] at hlo
    calc ‖γ t - γ t₀‖ = (2 / m_deriv) * ((m_deriv / 2) * ‖γ t - γ t₀‖) := by field_simp [hm.ne']
      _ ≤ (2 / m_deriv) * |t - t₀| := mul_le_mul_of_nonneg_left (hlo.trans (exp_I_lip t t₀)) (by positivity)
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let D := r_poly.derivative.eval (γ t₀)
  have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr hderiv_ne
  let c₁ : ℝ := c * ‖D‖ / (2 * (2 / m_deriv + 1))
  have hc₁_pos : 0 < c₁ := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp (r_poly.hasDerivAt (γ t₀)).isLittleO) hc₁_pos)
  have hexp_d : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) (Complex.I * Complex.exp ((t₀ : ℂ) * Complex.I)) t₀ := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) t₀ :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    exact ((Complex.hasDerivAt_exp _).comp t₀ h1).congr_deriv (by ring)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp hexp_d.isLittleO) (show 0 < c * ‖D‖ / 2 by positivity))
  let δ_lim : ℝ := min (min (t₀ - a) (b - t₀)) (min (δ₁ / (2 / m_deriv + 1)) δ₂)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ_lim, lt_min (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)) (lt_min (div_pos hδ₁_pos (by positivity)) hδ₂_pos), fun {h} hh => ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  have ht_mem : t₀ + h ∈ Ioo a b := by
    have h1 := hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 := hh.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [abs_lt] at h1 h2; exact ⟨by linarith, by linarith⟩
  have hlip_h : ‖γ (t₀ + h) - γ t₀‖ ≤ (2 / m_deriv) * ‖h‖ := by simpa [Real.norm_eq_abs] using hlip_loc (t₀ + h) ht_mem
  have hz_ball : dist (γ (t₀ + h)) (γ t₀) < δ₁ := by
    rw [Complex.dist_eq]
    have h1 : (2 / m_deriv + 1) * ‖h‖ < δ₁ := (lt_div_iff₀' (by positivity)).mp (hh.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    calc ‖γ (t₀ + h) - γ t₀‖ ≤ (2 / m_deriv) * ‖h‖ := hlip_h
      _ ≤ (2 / m_deriv + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < δ₁ := h1
  have he1 := hδ₁ hz_ball
  have he2 := hδ₂ (y := t₀ + h) (by simpa [Real.dist_eq, add_sub_cancel_left] using hh.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [(hopen (t₀ + h) ht_mem).2, hev₀] at he1
  have hid : D * (γ (t₀ + h) - γ t₀ - h • (Complex.I * Complex.exp ((t₀ : ℂ) * Complex.I) / D)) =
      (Complex.exp ((t₀ + h : ℂ) * Complex.I) - Complex.exp ((t₀ : ℂ) * Complex.I) - h • (Complex.I * Complex.exp ((t₀ : ℂ) * Complex.I))) -
      (Complex.exp (((t₀ + h : ℝ) : ℂ) * Complex.I) - Complex.exp ((t₀ : ℂ) * Complex.I) - (γ (t₀ + h) - γ t₀) • D) := by
    simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_add]
    rw [mul_sub, show D * ((h : ℂ) * (Complex.I * Complex.exp ((t₀ : ℂ) * Complex.I) / D)) =
      (h : ℂ) * (D * (Complex.I * Complex.exp ((t₀ : ℂ) * Complex.I) / D)) by ring, mul_div_cancel₀ _ hderiv_ne]
    dsimp [D]; ring
  have hboundD : ‖D‖ * ‖γ (t₀ + h) - γ t₀ - h • (Complex.I * Complex.exp ((t₀ : ℂ) * Complex.I) / D)‖ ≤ (c * ‖D‖) * ‖h‖ := by
    rw [← norm_mul, hid]
    have he1_le : ‖Complex.exp (((t₀ + h : ℝ) : ℂ) * Complex.I) - Complex.exp ((t₀ : ℂ) * Complex.I) - (γ (t₀ + h) - γ t₀) • D‖ ≤ (c * ‖D‖ / 2) * ‖h‖ := by
      have hcalc : c₁ * ((2 / m_deriv + 1) * ‖h‖) = (c * ‖D‖ / 2) * ‖h‖ := by
        dsimp [c₁]; field_simp [show 2 / m_deriv + 1 ≠ 0 by positivity]
      exact he1.trans ((mul_le_mul_of_nonneg_left (hlip_h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) hc₁_pos.le).trans_eq hcalc)
    have he2' : ‖Complex.exp ((t₀ + h : ℂ) * Complex.I) - Complex.exp ((t₀ : ℂ) * Complex.I) - h • (Complex.I * Complex.exp ((t₀ : ℂ) * Complex.I))‖ ≤ (c * ‖D‖ / 2) * ‖h‖ := by
      simpa [Complex.ofReal_add] using he2
    exact (norm_sub_le _ _).trans ((add_le_add he2' he1_le).trans_eq (by ring))
  exact le_of_mul_le_mul_left (hboundD.trans_eq (by ring)) hD_pos

private lemma poly_diff_eval_deriv_bound {q p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hq : q.Monic) (hqd : q.natDegree = n) (hp : p.Monic) (hdp : p.natDegree = n)
    {R δ : ℝ} (hR : 1 ≤ R) (hc : ∀ m < n, ‖q.coeff m - p.coeff m‖ ≤ δ) (hδ : 0 ≤ δ)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖q.eval z - p.eval z‖ ≤ δ * (n : ℝ) * R ^ n ∧
    ‖q.derivative.eval z - p.derivative.eval z‖ ≤ δ * (n : ℝ) ^ 2 * R ^ n := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hqn : q.coeff n = 1 := by simpa [Polynomial.leadingCoeff, hqd] using hq.leadingCoeff
  have hpn : p.coeff n = 1 := by simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
  have hsub : q - p = ∑ m ∈ Finset.range n, C (q.coeff m - p.coeff m) * X ^ m := by
    apply Polynomial.ext; intro m
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < n
    · rw [Finset.sum_eq_single m (fun j _ hjm => if_neg hjm.symm) (fun h => absurd (Finset.mem_range.mpr hm) h), if_pos rfl]
    · rw [Finset.sum_eq_zero (fun j hj => if_neg (fun heq => by subst heq; exact hm (Finset.mem_range.mp hj)))]
      by_cases hmn : m = n
      · subst hmn; rw [hqn, hpn, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show q.natDegree < m by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < m by omega), sub_self]
  have hsub' : q.derivative - p.derivative =
      ∑ m ∈ Finset.range (n - 1), C (((m + 1 : ℕ) : ℂ) * (q.coeff (m + 1) - p.coeff (m + 1))) * X ^ m := by
    apply Polynomial.ext; intro m
    rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_derivative, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < n - 1
    · rw [Finset.sum_eq_single m (fun j _ hjm => if_neg hjm.symm) (fun h => absurd (Finset.mem_range.mpr hm) h), if_pos rfl]; simp only [Nat.cast_add, Nat.cast_one]; ring
    · rw [Finset.sum_eq_zero (fun j hj => if_neg (fun heq => by subst heq; exact hm (Finset.mem_range.mp hj)))]
      by_cases hmn : m = n - 1
      · subst hmn; rw [show n - 1 + 1 = n by omega, hqn, hpn]; simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show q.natDegree < m + 1 by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < m + 1 by omega)]; simp
  refine ⟨?_, ?_⟩
  · calc ‖q.eval z - p.eval z‖ = ‖(q - p).eval z‖ := by simp
      _ ≤ ∑ m ∈ Finset.range n, ‖q.coeff m - p.coeff m‖ * R ^ m := by
          rw [hsub, Polynomial.eval_finsetSum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz m) (norm_nonneg _)
      _ ≤ ∑ _ ∈ Finset.range n, (δ * R ^ n) := Finset.sum_le_sum fun m hm =>
          mul_le_mul (hc m (Finset.mem_range.mp hm)) (pow_le_pow_right₀ hR (Finset.mem_range.mp hm).le) (by positivity) hδ
      _ = δ * (n : ℝ) * R ^ n := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  · calc ‖q.derivative.eval z - p.derivative.eval z‖ = ‖(q.derivative - p.derivative).eval z‖ := by simp
      _ ≤ ∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℝ) * ‖q.coeff (m + 1) - p.coeff (m + 1)‖ * R ^ m := by
          rw [hsub', Polynomial.eval_finsetSum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz m) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      _ ≤ ∑ _ ∈ Finset.range (n - 1), ((n : ℝ) * δ * R ^ n) := Finset.sum_le_sum fun m hm => by
          have hm' := Finset.mem_range.mp hm
          have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
          have hc1 := hc (m + 1) (by omega)
          have hpow : R ^ m ≤ R ^ n := pow_le_pow_right₀ hR (by omega)
          exact mul_le_mul (mul_le_mul hm1 hc1 (norm_nonneg _) (Nat.cast_nonneg _)) hpow (by positivity) (by positivity)
      _ ≤ (n : ℝ) * ((n : ℝ) * δ * R ^ n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity)
      _ = δ * (n : ℝ) ^ 2 * R ^ n := by ring

private lemma arcSet_Ioc_piece_measure {r_poly : ℂ[X]} {u v m_deriv : ℝ} {M n : ℕ}
    (huv : u < v) (hvu : v - u < 2 * Real.pi) (hM_pos : 0 < M) (hm : 0 < m_deriv)
    (z_rt_k : Fin M → Fin n → ℂ) (ρ_k : Fin M → ℝ)
    (hdisj_balls : ∀ k : Fin M, Pairwise (fun i j => Disjoint (Metric.ball (z_rt_k k i) (ρ_k k)) (Metric.ball (z_rt_k k j) (ρ_k k))))
    (γ : Fin M → Fin n → ℝ → ℂ)
    (hγ_prop : ∀ k : Fin M, ∀ j : Fin n, ∀ t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
      γ k j t ∈ Metric.ball (z_rt_k k j) (ρ_k k) ∧
      r_poly.eval (γ k j t) = Complex.exp ((t : ℂ) * Complex.I) ∧
      m_deriv / 2 ≤ ‖r_poly.derivative.eval (γ k j t)‖ ∧
      HasDerivAt (γ k j) (Complex.I * Complex.exp ((t : ℂ) * Complex.I) / r_poly.derivative.eval (γ k j t)) t)
    (harc_k_eq : ∀ k : Fin M, arcSet r_poly (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) =
      ⋃ j : Fin n, γ k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :
    (μH[1] (arcSet r_poly (Ioc u v))).toReal =
      ∑ k : Fin M, ∑ j : Fin n, ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)),
        ‖r_poly.derivative.eval (γ k j t)‖⁻¹ := by
  have hdecomp : arcSet r_poly (Ioc u v) =
      ⋃ k : Fin M, arcSet r_poly (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
    rw [Ioc_eq_biUnion_gridPt huv.le hM_pos]; ext z
    simp only [arcSet, mem_setOf_eq, mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨t, ⟨k, hk, htk⟩, hzt⟩ => ⟨⟨k, hk⟩, t, htk, hzt⟩, fun ⟨k, t, htk, hzt⟩ => ⟨t, ⟨k.1, k.2, htk⟩, hzt⟩⟩
  have hdisj_k : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
      (fun k : Fin M => arcSet r_poly (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)))) := by
    intro k₁ _ k₂ _ hk; apply disjoint_left.mpr; rintro z ⟨t₁, ht1, hz1⟩ ⟨t₂, ht2, hz2⟩
    have ht1_in : t₁ ∈ Ioc u v := Ioc_eq_biUnion_gridPt huv.le hM_pos ▸ mem_biUnion (Finset.mem_range.mpr k₁.2) ht1
    have ht2_in : t₂ ∈ Ioc u v := Ioc_eq_biUnion_gridPt huv.le hM_pos ▸ mem_biUnion (Finset.mem_range.mpr k₂.2) ht2
    have hcm : circleMap (0 : ℂ) 1 t₁ = circleMap (0 : ℂ) 1 t₂ := by
      simpa [circleMap] using hz1.symm.trans hz2
    have ht_eq : t₁ = t₂ := eq_of_circleMap_eq one_ne_zero
      (abs_lt.mpr ⟨by linarith [ht1_in.1, ht2_in.2], by linarith [ht1_in.2, ht2_in.1]⟩)
      hcm
    exact disjoint_left.mp (pairwiseDisjoint_Ioc_gridPt u v M (Fin.val_ne_iff.mpr hk)) ht1 (ht_eq ▸ ht2)
  have harc_kj_prop : ∀ k : Fin M, ∀ j : Fin n,
      MeasurableSet (γ k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) ∧
      (μH[1] : Measure ℂ) (γ k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) =
        ENNReal.ofReal (∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖r_poly.derivative.eval (γ k j t)‖⁻¹) := by
    intro k j
    have hk_le : gridPt u v M k.1 ≤ gridPt u v M (k.1 + 1) := gridPt_le_of_le huv.le M (Nat.le_succ k.1)
    have hinj : InjOn (γ k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ht1_uv : t₁ ∈ Icc u v := Icc_subset_Icc (gridPt_mem_Icc huv.le hM_pos k.2.le).1 (gridPt_mem_Icc huv.le hM_pos k.2).2 ht₁
      have ht2_uv : t₂ ∈ Icc u v := Icc_subset_Icc (gridPt_mem_Icc huv.le hM_pos k.2.le).1 (gridPt_mem_Icc huv.le hM_pos k.2).2 ht₂
      have hcm : circleMap (0 : ℂ) 1 t₁ = circleMap (0 : ℂ) 1 t₂ := by
        simpa [circleMap] using (hγ_prop k j t₁ ht₁).2.1.symm.trans ((congrArg r_poly.eval heq).trans (hγ_prop k j t₂ ht₂).2.1)
      exact eq_of_circleMap_eq one_ne_zero
        (abs_lt.mpr ⟨by linarith [ht1_uv.1, ht2_uv.2], by linarith [ht1_uv.2, ht2_uv.1]⟩)
        hcm
    have hd_icc : ∀ t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
        HasDerivAt (γ k j) (Complex.I * Complex.exp ((t : ℂ) * Complex.I) / r_poly.derivative.eval (γ k j t)) t :=
      fun t ht => (hγ_prop k j t ht).2.2.2
    have hγ_cont : ContinuousOn (γ k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :=
      fun t ht => (hd_icc t ht).continuousAt.continuousWithinAt
    have hc_cont : ContinuousOn (fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I) / r_poly.derivative.eval (γ k j t))
        (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :=
      (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn.div
        (r_poly.derivative.continuous.comp_continuousOn hγ_cont)
        (fun t ht => norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hγ_prop k j t ht).2.2.1))
    have him_diff : γ k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) =
        (γ k j '' Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) \ {γ k j (gridPt u v M k.1)} := by
      ext z; simp only [mem_image, mem_Ioc, mem_diff, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨t, ⟨h1.le, h2⟩, rfl⟩, fun heq => by linarith [hinj ⟨h1.le, h2⟩ (left_mem_Icc.mpr hk_le) heq]⟩
      · rintro ⟨⟨t, ⟨h1, h2⟩, rfl⟩, hne⟩
        exact ⟨t, ⟨lt_of_le_of_ne h1 (fun heq => hne (by rw [heq])), h2⟩, rfl⟩
    have hmeas : MeasurableSet (γ k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :=
      him_diff ▸ (isCompact_Icc.image_of_continuousOn hγ_cont).isClosed.measurableSet.diff (measurableSet_singleton _)
    have hmeas_ioc : (μH[1] : Measure ℂ) (γ k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) =
        (μH[1] : Measure ℂ) (γ k j '' Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
      refine le_antisymm (measure_mono (image_mono Ioc_subset_Icc_self)) ?_
      have hsub : γ k j '' Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) ⊆
          (γ k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) ∪ {γ k j (gridPt u v M k.1)} := by
        rintro _ ⟨t, ht, rfl⟩
        rcases eq_or_lt_of_le ht.1 with rfl | h1
        · exact Or.inr rfl
        · exact Or.inl ⟨t, ⟨h1, ht.2⟩, rfl⟩
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq
        (by rw [hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton _), add_zero]))
    rw [hmeas_ioc, hausdorffMeasure_one_image_Icc_eq_integral hk_le hinj hd_icc hc_cont]
    exact ⟨hmeas, congrArg ENNReal.ofReal (intervalIntegral.integral_congr fun t _ => by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, one_div])⟩
  have hmeas_piece : ∀ k : Fin M,
      MeasurableSet (arcSet r_poly (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)))) ∧
      (μH[1] : Measure ℂ) (arcSet r_poly (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)))) =
        ∑ j : Fin n, ENNReal.ofReal (∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖r_poly.derivative.eval (γ k j t)‖⁻¹) := by
    intro k
    have heq_u : arcSet r_poly (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) =
        ⋃ j ∈ (Finset.univ : Finset (Fin n)), γ k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) := by
      rw [harc_k_eq k]; simp
    have hdisj_j : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun j : Fin n => γ k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
      intro j₁ _ j₂ _ hj
      refine (hdisj_balls k hj).mono ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩; exact (hγ_prop k j₁ t (Ioc_subset_Icc_self ht)).1
      · rintro _ ⟨t, ht, rfl⟩; exact (hγ_prop k j₂ t (Ioc_subset_Icc_self ht)).1
    have hm_j : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        MeasurableSet (γ k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := fun j _ => (harc_kj_prop k j).1
    refine ⟨heq_u ▸ Finset.measurableSet_biUnion _ hm_j, ?_⟩
    rw [heq_u, measure_biUnion_finset (by simpa using hdisj_j) hm_j]
    exact Finset.sum_congr rfl fun j _ => (harc_kj_prop k j).2
  have htot_eq : (μH[1] : Measure ℂ) (arcSet r_poly (Ioc u v)) =
      ∑ k : Fin M, ∑ j : Fin n, ENNReal.ofReal (∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)),
        ‖r_poly.derivative.eval (γ k j t)‖⁻¹) := by
    rw [hdecomp, show (⋃ k : Fin M, arcSet r_poly (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)))) =
        ⋃ k ∈ (Finset.univ : Finset (Fin M)), arcSet r_poly (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) by simp]
    rw [measure_biUnion_finset (by simpa using hdisj_k) (fun k _ => (hmeas_piece k).1)]
    exact Finset.sum_congr rfl fun k _ => (hmeas_piece k).2
  have hne_top_k : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      (∑ j : Fin n, ENNReal.ofReal (∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)),
        ‖r_poly.derivative.eval (γ k j t)‖⁻¹)) ≠ ⊤ := fun k _ =>
    ENNReal.sum_ne_top.mpr fun j _ => ENNReal.ofReal_ne_top
  rw [htot_eq, ENNReal.toReal_sum hne_top_k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.toReal_sum (fun j _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun j _ => ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg (gridPt_le_of_le huv.le M (Nat.le_succ k.1)) fun _ _ => by positivity)

private lemma arcSet_Ioc_branch_builder {p r_poly : ℂ[X]} {n M : ℕ} (hn : 1 ≤ n) (hM_pos : 0 < M)
    {u v m_deriv R_src δ_ev ε_q'_half : ℝ} (huv : u < v) (hvu : v - u < 2 * Real.pi)
    (hm_deriv_pos : 0 < m_deriv) (hε_le : ε_q'_half < m_deriv / 4)
    (hr_mon : r_poly.Monic) (hr_deg : r_poly.natDegree = n)
    (w₀_k : Fin M → ℂ) (δ_k ρ_k : Fin M → ℝ) (z_rt_k : Fin M → Fin n → ℂ)
    (hδ_k : ∀ k : Fin M, 0 < δ_k k) (hδ_ev_le : ∀ k : Fin M, δ_ev ≤ δ_k k / 4)
    (hexp_k : ∀ k : Fin M, ∀ t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
      Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball (w₀_k k) (δ_k k / 2))
    (hpd_ge : ∀ (k : Fin M) (j : Fin n), m_deriv ≤ ‖p.derivative.eval (z_rt_k k j)‖)
    (hdisj_k : ∀ k : Fin M, Pairwise (fun i j => Disjoint (Metric.ball (z_rt_k k i) (ρ_k k)) (Metric.ball (z_rt_k k j) (ρ_k k))))
    (hcont_k : ∀ (k : Fin M) (z : ℂ), p.eval z ∈ Metric.ball (w₀_k k) (δ_k k) → ∃ j, z ∈ Metric.ball (z_rt_k k j) (ρ_k k))
    (hbd_k : ∀ (k : Fin M) (j : Fin n), ∀ z ∈ Metric.ball (z_rt_k k j) (ρ_k k),
      ‖p.derivative.eval z - p.derivative.eval (z_rt_k k j)‖ ≤ ‖p.derivative.eval (z_rt_k k j)‖ / 4)
    (hball_sub_src : ∀ (k : Fin M) (j : Fin n), Metric.ball (z_rt_k k j) (ρ_k k) ⊆ Metric.closedBall (0 : ℂ) R_src)
    (hr_ev : ∀ z ∈ Metric.closedBall (0 : ℂ) R_src, ‖r_poly.eval z - p.eval z‖ < δ_ev)
    (hr_der : ∀ z ∈ Metric.closedBall (0 : ℂ) R_src, ‖r_poly.derivative.eval z - p.derivative.eval z‖ < ε_q'_half)
    (hr_src : ∀ z : ℂ, ‖r_poly.eval z‖ = 1 → z ∈ Metric.closedBall (0 : ℂ) R_src) :
    ∃ γ : Fin M → Fin n → ℝ → ℂ,
      (∀ k : Fin M, ∀ j : Fin n, ∀ t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
        γ k j t ∈ Metric.ball (z_rt_k k j) (ρ_k k) ∧
        r_poly.eval (γ k j t) = Complex.exp ((t : ℂ) * Complex.I) ∧
        m_deriv / 2 ≤ ‖r_poly.derivative.eval (γ k j t)‖ ∧
        HasDerivAt (γ k j) (Complex.I * Complex.exp ((t : ℂ) * Complex.I) /
          r_poly.derivative.eval (γ k j t)) t) ∧
      (μH[1] (arcSet r_poly (Ioc u v))).toReal =
        ∑ k : Fin M, ∑ j : Fin n, ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)),
          ‖r_poly.derivative.eval (γ k j t)‖⁻¹ := by
  classical
  have hr_bd : ∀ k j, ∀ z ∈ Metric.ball (z_rt_k k j) (ρ_k k),
      ‖r_poly.derivative.eval z - p.derivative.eval (z_rt_k k j)‖ < ‖p.derivative.eval (z_rt_k k j)‖ / 2 := by
    intro k j z hz
    have h1 := hr_der z (hball_sub_src k j hz)
    have h2 := hbd_k k j z hz
    linarith [hpd_ge k j, norm_sub_le_norm_sub_add_norm_sub (r_poly.derivative.eval z) (p.derivative.eval z) (p.derivative.eval (z_rt_k k j))]
  have hr_lower : ∀ (k : Fin M) (j : Fin n),
      ∀ z₁ ∈ Metric.ball (z_rt_k k j) (ρ_k k), ∀ z₂ ∈ Metric.ball (z_rt_k k j) (ρ_k k),
        m_deriv / 2 ≤ ‖r_poly.derivative.eval z₁‖ ∧
        (m_deriv / 2) * ‖z₂ - z₁‖ ≤ ‖r_poly.eval z₂ - r_poly.eval z₁‖ := fun k j z₁ hz₁ z₂ hz₂ =>
    poly_lower_bound_on_ball hm_deriv_pos (hpd_ge k j) (hr_bd k j) hz₁ hz₂
  have hex_unique : ∀ (k : Fin M) (w : ℂ), ‖w‖ = 1 → w ∈ Metric.ball (w₀_k k) (3 * δ_k k / 4) →
      ∀ j : Fin n, ∃! z : ℂ, z ∈ Metric.ball (z_rt_k k j) (ρ_k k) ∧ r_poly.eval z = w := by
    intro k w hw_norm hw_ball j
    let f : ℂ[X] := r_poly - C w
    have hf_deg : f.natDegree = n := by dsimp [f]; rw [Polynomial.natDegree_sub_C, hr_deg]
    have hf_mon : f.Monic := hr_mon.sub_of_left
      (Polynomial.degree_C_le.trans_lt (by rw [Polynomial.degree_eq_natDegree hr_mon.ne_zero, hr_deg]; exact_mod_cast hn))
    have hf_spl : f.Splits := IsAlgClosed.splits f
    have hf_card : f.roots.card = n := by rw [← hf_deg]; exact IsAlgClosed.card_roots_eq_natDegree
    have hmem_ball_all : ∀ z : ℂ, r_poly.eval z = w → ∃ j' : Fin n, z ∈ Metric.ball (z_rt_k k j') (ρ_k k) := by
      intro z hz
      have hp_dist : ‖p.eval z - w₀_k k‖ < δ_k k := by
        have h1 := hr_ev z (hr_src z (by rw [hz, hw_norm]))
        have h3 : ‖w - w₀_k k‖ < 3 * δ_k k / 4 := by simpa [Metric.mem_ball, Complex.dist_eq] using hw_ball
        calc ‖p.eval z - w₀_k k‖ = ‖(p.eval z - r_poly.eval z) + (w - w₀_k k)‖ := by rw [hz]; ring_nf
          _ ≤ ‖p.eval z - r_poly.eval z‖ + ‖w - w₀_k k‖ := norm_add_le _ _
          _ = ‖r_poly.eval z - p.eval z‖ + ‖w - w₀_k k‖ := by rw [norm_sub_rev]
          _ < δ_k k / 4 + 3 * δ_k k / 4 := add_lt_add (h1.trans_le (hδ_ev_le k)) h3
          _ = δ_k k := by ring
      exact hcont_k k z (by simpa [Metric.mem_ball, Complex.dist_eq] using hp_dist)
    have hf_nodup : f.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro z
      by_contra! hgt
      have hz1 : z ∈ f.roots := Multiset.count_pos.mp (by omega)
      let s₁ := f.roots.erase z
      have hs₁ : f.roots = z ::ₘ s₁ := (Multiset.cons_erase hz1).symm
      have hz2 : z ∈ s₁ := by
        have hc1 : s₁.count z = f.roots.count z - 1 := Multiset.count_erase_self z f.roots
        exact Multiset.count_pos.mp (by omega)
      let s₂ := s₁.erase z
      have hs₂ : s₁ = z ::ₘ s₂ := (Multiset.cons_erase hz2).symm
      have hf_prod : f = (f.roots.map fun r => X - C r).prod := by
        have h := hf_spl.eq_prod_roots
        rw [hf_mon.leadingCoeff, Polynomial.C_1, one_mul] at h
        exact h
      rw [hs₁, hs₂, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons] at hf_prod
      let Q := (s₂.map (fun r => X - C r)).prod
      have hfd : f.derivative = (X - C z) * Q + (X - C z) * ((X - C z) * Q).derivative := by
        rw [hf_prod]
        simp [Q, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C]
      have hz_ev : r_poly.eval z = w := by
        have : f.eval z = 0 := (Polynomial.mem_roots hf_mon.ne_zero).mp hz1
        simpa [f, sub_eq_zero] using this
      obtain ⟨j', hj'⟩ := hmem_ball_all z hz_ev
      have hdz : f.derivative.eval z ≠ 0 := by
        rw [show f.derivative = r_poly.derivative by simp [f]]
        exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hr_lower k j' z hj' z hj').1)
      have hdz0 : f.derivative.eval z = 0 := by rw [hfd]; simp
      exact hdz hdz0
    have hfin_card : f.roots.toFinset.card = n := by rw [Multiset.toFinset_card_of_nodup hf_nodup, hf_card]
    have hroot_ev : ∀ z : f.roots.toFinset, r_poly.eval z.1 = w := fun z => by
      simpa [f, sub_eq_zero] using (Polynomial.mem_roots hf_mon.ne_zero).mp (Multiset.mem_toFinset.mp z.2)
    let g_idx : f.roots.toFinset → Fin n := fun z => (hmem_ball_all z.1 (hroot_ev z)).choose
    have hg_mem : ∀ z : f.roots.toFinset, z.1 ∈ Metric.ball (z_rt_k k (g_idx z)) (ρ_k k) :=
      fun z => (hmem_ball_all z.1 (hroot_ev z)).choose_spec
    have hg_inj : Function.Injective g_idx := fun z₁ z₂ heq => by
      have hlo := (hr_lower k (g_idx z₁) z₁.1 (hg_mem z₁) z₂.1 (heq ▸ hg_mem z₂)).2
      rw [hroot_ev z₁, hroot_ev z₂, sub_self, norm_zero] at hlo
      have hm_pos : 0 < m_deriv / 2 := by positivity
      have h0 : ‖z₂.1 - z₁.1‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (z₂.1 - z₁.1)]) (norm_nonneg _)
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    obtain ⟨z₀, hz₀⟩ := ((Fintype.bijective_iff_injective_and_card g_idx).mpr ⟨hg_inj, by simp [hfin_card]⟩).2 j
    refine ⟨z₀.1, ⟨hz₀ ▸ hg_mem z₀, hroot_ev z₀⟩, fun z ⟨hz_b, hz_ev⟩ => ?_⟩
    have hlo := (hr_lower k j z₀.1 (hz₀ ▸ hg_mem z₀) z hz_b).2
    rw [hroot_ev z₀, hz_ev, sub_self, norm_zero] at hlo
    have hm_pos : 0 < m_deriv / 2 := by positivity
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (z - z₀.1)]) (norm_nonneg _)))
  have hnbd_exp : ∀ (k : Fin M) (t : ℝ),
      t ∈ Ioo (gridPt u v M k.1 - δ_k k / 8) (gridPt u v M (k.1 + 1) + δ_k k / 8) →
      Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball (w₀_k k) (3 * δ_k k / 4) := by
    intro k t ht
    have hk_le : gridPt u v M k.1 ≤ gridPt u v M (k.1 + 1) := gridPt_le_of_le huv.le M (Nat.le_succ k.1)
    let t' : ℝ := min (max t (gridPt u v M k.1)) (gridPt u v M (k.1 + 1))
    have hclamp : t' ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) := ⟨le_min (le_max_right _ _) hk_le, min_le_right _ _⟩
    have ht'_dist : |t - t'| < δ_k k / 8 := by
      dsimp [t']; rw [abs_lt]
      rcases le_total t (gridPt u v M k.1) with h1 | h1
      · rw [max_eq_right h1, min_eq_left hk_le]; constructor <;> linarith [ht.1, hδ_k k]
      · rcases le_total t (gridPt u v M (k.1 + 1)) with h2 | h2
        · rw [max_eq_left h1, min_eq_left h2, sub_self]; constructor <;> linarith [hδ_k k]
        · rw [max_eq_left h1, min_eq_right h2]; constructor <;> linarith [ht.2, hδ_k k]
    have hhex := hexp_k k t' hclamp
    rw [Metric.mem_ball, Complex.dist_eq] at hhex ⊢
    calc ‖Complex.exp ((t : ℂ) * Complex.I) - w₀_k k‖
        ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((t' : ℂ) * Complex.I)‖ + ‖Complex.exp ((t' : ℂ) * Complex.I) - w₀_k k‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ_k k / 8 + δ_k k / 2 := add_lt_add ((exp_I_lip t t').trans_lt ht'_dist) hhex
      _ < 3 * δ_k k / 4 := by linarith [hδ_k k]
  let γ : Fin M → Fin n → ℝ → ℂ := fun k j t =>
    if h : t ∈ Ioo (gridPt u v M k.1 - δ_k k / 8) (gridPt u v M (k.1 + 1) + δ_k k / 8) then
      (hex_unique k (Complex.exp ((t : ℂ) * Complex.I)) (Complex.norm_exp_ofReal_mul_I t) (hnbd_exp k t h) j).choose
    else 0
  have hγ_open : ∀ (k : Fin M) (j : Fin n), ∀ t ∈ Ioo (gridPt u v M k.1 - δ_k k / 8) (gridPt u v M (k.1 + 1) + δ_k k / 8),
      γ k j t ∈ Metric.ball (z_rt_k k j) (ρ_k k) ∧ r_poly.eval (γ k j t) = Complex.exp ((t : ℂ) * Complex.I) := fun k j t ht => by
    simp only [γ, dif_pos ht]
    exact (hex_unique k _ (Complex.norm_exp_ofReal_mul_I t) (hnbd_exp k t ht) j).choose_spec.1
  have hγ_icc_sub : ∀ k : Fin M, Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) ⊆
      Ioo (gridPt u v M k.1 - δ_k k / 8) (gridPt u v M (k.1 + 1) + δ_k k / 8) := fun k t ht =>
    ⟨by linarith [ht.1, hδ_k k], by linarith [ht.2, hδ_k k]⟩
  have hγ_prop : ∀ (k : Fin M) (j : Fin n), ∀ t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
      γ k j t ∈ Metric.ball (z_rt_k k j) (ρ_k k) ∧
      r_poly.eval (γ k j t) = Complex.exp ((t : ℂ) * Complex.I) ∧
      m_deriv / 2 ≤ ‖r_poly.derivative.eval (γ k j t)‖ ∧
      HasDerivAt (γ k j) (Complex.I * Complex.exp ((t : ℂ) * Complex.I) / r_poly.derivative.eval (γ k j t)) t := by
    intro k j t ht
    have hd := branch_hasDerivAt_of_exp hm_deriv_pos (hpd_ge k j) (hr_bd k j) (hγ_icc_sub k ht) (hγ_open k j)
    exact ⟨(hγ_open k j t (hγ_icc_sub k ht)).1, (hγ_open k j t (hγ_icc_sub k ht)).2, hd.1, hd.2⟩
  have harc_k_eq : ∀ k : Fin M, arcSet r_poly (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) =
      ⋃ j : Fin n, γ k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) := by
    intro k; ext z; simp only [arcSet, mem_setOf_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨t, ht, hzt⟩
      have hball_w := hnbd_exp k t (hγ_icc_sub k (Ioc_subset_Icc_self ht))
      have hp_dist : ‖p.eval z - w₀_k k‖ < δ_k k := by
        have h1 := hr_ev z (hr_src z (by rw [hzt, Complex.norm_exp_ofReal_mul_I]))
        have h3 : ‖Complex.exp ((t : ℂ) * Complex.I) - w₀_k k‖ < 3 * δ_k k / 4 := by
          simpa [Metric.mem_ball, Complex.dist_eq] using hball_w
        calc ‖p.eval z - w₀_k k‖ = ‖(p.eval z - r_poly.eval z) + (Complex.exp ((t : ℂ) * Complex.I) - w₀_k k)‖ := by rw [hzt]; ring_nf
          _ ≤ ‖p.eval z - r_poly.eval z‖ + ‖Complex.exp ((t : ℂ) * Complex.I) - w₀_k k‖ := norm_add_le _ _
          _ = ‖r_poly.eval z - p.eval z‖ + ‖Complex.exp ((t : ℂ) * Complex.I) - w₀_k k‖ := by rw [norm_sub_rev]
          _ < δ_k k / 4 + 3 * δ_k k / 4 := add_lt_add (h1.trans_le (hδ_ev_le k)) h3
          _ = δ_k k := by ring
      obtain ⟨j, hj⟩ := hcont_k k z (by simpa [Metric.mem_ball, Complex.dist_eq] using hp_dist)
      have hu := (hex_unique k _ (Complex.norm_exp_ofReal_mul_I t) hball_w j).unique ⟨hj, hzt⟩
        ⟨(hγ_open k j t (hγ_icc_sub k (Ioc_subset_Icc_self ht))).1, (hγ_open k j t (hγ_icc_sub k (Ioc_subset_Icc_self ht))).2⟩
      exact ⟨j, t, ht, hu.symm⟩
    · rintro ⟨j, t, ht, rfl⟩; exact ⟨t, ht, (hγ_open k j t (hγ_icc_sub k (Ioc_subset_Icc_self ht))).2⟩
  exact ⟨γ, hγ_prop, arcSet_Ioc_piece_measure huv hvu hM_pos hm_deriv_pos z_rt_k ρ_k hdisj_k γ hγ_prop harc_k_eq⟩

private lemma arcSet_regular_cover {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.Monic) (hdp : p.natDegree = n) {u v : ℝ} (huv : u < v)
    (hreg : ∀ t ∈ Icc u v, Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset p) :
    ∃ (M : ℕ) (w₀_k : Fin M → ℂ) (δ_k ρ_k : Fin M → ℝ) (z_rt_k : Fin M → Fin n → ℂ),
      0 < M ∧ (∀ k, 0 < δ_k k) ∧ (∀ k, 0 < ρ_k k) ∧
      (∀ k : Fin M, ∀ t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)), Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball (w₀_k k) (δ_k k / 2)) ∧
      (∀ k (j : Fin n), p.eval (z_rt_k k j) = w₀_k k) ∧ (∀ k (j : Fin n), p.derivative.eval (z_rt_k k j) ≠ 0) ∧
      (∀ k, Pairwise (fun i j => Disjoint (Metric.ball (z_rt_k k i) (ρ_k k)) (Metric.ball (z_rt_k k j) (ρ_k k)))) ∧
      (∀ k (z : ℂ), p.eval z ∈ Metric.ball (w₀_k k) (δ_k k) → ∃ j : Fin n, z ∈ Metric.ball (z_rt_k k j) (ρ_k k)) ∧
      (∀ k (j : Fin n), ∀ z ∈ Metric.ball (z_rt_k k j) (ρ_k k),
        ‖p.derivative.eval z - p.derivative.eval (z_rt_k k j)‖ ≤ ‖p.derivative.eval (z_rt_k k j)‖ / 4) := by
  classical
  have hp_deriv_ne : p.derivative ≠ 0 := by
    intro h0; have hc := congrArg (fun f : ℂ[X] => f.coeff (n - 1)) h0
    rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega,
      show p.coeff n = 1 from by simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff,
      Polynomial.coeff_zero, one_mul,
      show ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) by exact_mod_cast (by omega : n - 1 + 1 = n)] at hc
    exact Nat.cast_ne_zero.mpr (show n ≠ 0 by omega) hc
  have hchart_at : ∀ t ∈ Icc u v, ∃ η > 0, ∃ (δ ρ' : ℝ) (z_rt : Fin n → ℂ),
      0 < δ ∧ 0 < ρ' ∧
      (∀ τ ∈ Metric.ball t η, Complex.exp ((τ : ℂ) * Complex.I) ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) (δ / 2)) ∧
      (∀ j : Fin n, p.eval (z_rt j) = Complex.exp ((t : ℂ) * Complex.I)) ∧ (∀ j : Fin n, p.derivative.eval (z_rt j) ≠ 0) ∧
      Pairwise (fun i j => Disjoint (Metric.ball (z_rt i) ρ') (Metric.ball (z_rt j) ρ')) ∧
      (∀ z : ℂ, p.eval z ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ → ∃ j : Fin n, z ∈ Metric.ball (z_rt j) ρ') ∧
      (∀ j : Fin n, ∀ z ∈ Metric.ball (z_rt j) ρ', ‖p.derivative.eval z - p.derivative.eval (z_rt j)‖ ≤ ‖p.derivative.eval (z_rt j)‖ / 4) := by
    intro t ht
    have hreg_t : ∀ z : ℂ, p.eval z = Complex.exp ((t : ℂ) * Complex.I) → p.derivative.eval z ≠ 0 :=
      fun z hz hpd => hreg t ht ((mem_critVals_finset hp_deriv_ne).mpr ⟨z, hpd, hz⟩)
    obtain ⟨δ₀, ρ₀, z_rt, g, hδ₀, hρ₀, hz_eval, hdisj, hcont, _, _, hleft, hgc, _⟩ := regularFiberChart hn hp hdp hreg_t
    have hpd_ne : ∀ j : Fin n, p.derivative.eval (z_rt j) ≠ 0 := fun j => hreg_t (z_rt j) (hz_eval j)
    have hρj_ex : ∀ j : Fin n, ∃ ρj > 0, ρj ≤ ρ₀ ∧
        ∀ z ∈ Metric.ball (z_rt j) ρj, ‖p.derivative.eval z - p.derivative.eval (z_rt j)‖ ≤ ‖p.derivative.eval (z_rt j)‖ / 4 := fun j => by
      obtain ⟨ρj, h1, h2⟩ := Metric.continuousAt_iff.mp (p.derivative.continuous.continuousAt (x := z_rt j))
        (‖p.derivative.eval (z_rt j)‖ / 4) (div_pos (norm_pos_iff.mpr (hpd_ne j)) (by norm_num))
      exact ⟨min ρj ρ₀, lt_min h1 hρ₀, min_le_right _ _, fun z hz => by
        rw [← Complex.dist_eq]; exact (h2 (hz.trans_le (min_le_left _ _))).le⟩
    choose ρj hρj_pos hρj_le hρj_bd using hρj_ex
    let ρ' : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ ρj
    have hρ'_pos : 0 < ρ' := (Finset.lt_inf'_iff _).mpr fun j _ => hρj_pos j
    have hρ'_le : ρ' ≤ ρ₀ := (Finset.inf'_le _ (Finset.mem_univ ⟨0, hn⟩)).trans (hρj_le _)
    have hδj_ex : ∀ j : Fin n, ∃ δj > 0, δj ≤ δ₀ ∧
        ∀ w ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δj, g j w ∈ Metric.ball (z_rt j) ρ' := fun j => by
      have hgw₀ : g j (Complex.exp ((t : ℂ) * Complex.I)) = z_rt j := by
        have hin := hleft j (z_rt j) (Metric.mem_ball_self hρ₀) (by rw [hz_eval j]; exact Metric.mem_ball_self hδ₀)
        simpa [hz_eval j] using hin
      obtain ⟨δj, h1, h2⟩ := Metric.continuousAt_iff.mp ((hgc j).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))) ρ' hρ'_pos
      exact ⟨min δj δ₀, lt_min h1 hδ₀, min_le_right _ _, fun w hw => by rw [Metric.mem_ball, ← hgw₀]; exact h2 (hw.trans_le (min_le_left _ _))⟩
    choose δj hδj_pos hδj_le hδj_maps using hδj_ex
    let δ : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ δj
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ => hδj_pos j
    have hδ_le : δ ≤ δ₀ := (Finset.inf'_le _ (Finset.mem_univ ⟨0, hn⟩)).trans (hδj_le _)
    refine ⟨δ / 2, half_pos hδ_pos, δ, ρ', z_rt, hδ_pos, hρ'_pos, fun τ hτ => by
        rw [Metric.mem_ball, dist_eq_norm] at hτ ⊢; exact (exp_I_lip τ t).trans_lt (by simpa [Real.norm_eq_abs] using hτ),
      hz_eval, hpd_ne, hdisj.mono (fun i j hij => hij.mono (Metric.ball_subset_ball hρ'_le) (Metric.ball_subset_ball hρ'_le)),
      fun z hz => by obtain ⟨j, hj⟩ := hcont z (Metric.ball_subset_ball hδ_le hz); exact ⟨j, (hleft j z hj (Metric.ball_subset_ball hδ_le hz)) ▸ hδj_maps j _ (Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ j)) hz)⟩,
      fun j z hz => hρj_bd j z (Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ j)) hz)⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun (t : Icc u v) => Metric.isOpen_ball (x := t.1) (ε := (hchart_at t.1 t.2).choose))
    (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hchart_at t ht).choose_spec.1⟩)
  let M : ℕ := Nat.ceil ((v - u) / η) + 1; have hM_pos : 0 < M := Nat.succ_pos _
  have hstep_lt : (v - u) / (M : ℝ) < η := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
    have h1 := Nat.le_ceil ((v - u) / η)
    dsimp [M]; push_cast
    rw [div_le_iff₀ hη_pos] at h1
    nlinarith [hη_pos]
  have hk_ex : ∀ k : Fin M, ∃ (w₀ : ℂ) (δ ρ' : ℝ) (z_rt : Fin n → ℂ), 0 < δ ∧ 0 < ρ' ∧
      (∀ t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)), Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball w₀ (δ / 2)) ∧
      (∀ j : Fin n, p.eval (z_rt j) = w₀) ∧ (∀ j : Fin n, p.derivative.eval (z_rt j) ≠ 0) ∧
      Pairwise (fun i j => Disjoint (Metric.ball (z_rt i) ρ') (Metric.ball (z_rt j) ρ')) ∧
      (∀ z : ℂ, p.eval z ∈ Metric.ball w₀ δ → ∃ j : Fin n, z ∈ Metric.ball (z_rt j) ρ') ∧
      (∀ j : Fin n, ∀ z ∈ Metric.ball (z_rt j) ρ', ‖p.derivative.eval z - p.derivative.eval (z_rt j)‖ ≤ ‖p.derivative.eval (z_rt j)‖ / 4) := fun k => by
    obtain ⟨t₀, hball_sub⟩ := hη_sub (gridPt u v M k) (gridPt_mem_Icc huv.le hM_pos k.2.le)
    obtain ⟨_, δ, ρ', z_rt, hδ, hρ', hball_exp, hz_eval, hpd_ne, hdisj, hcont, hbd⟩ := (hchart_at t₀.1 t₀.2).choose_spec
    exact ⟨Complex.exp ((t₀.1 : ℂ) * Complex.I), δ, ρ', z_rt, hδ, hρ', fun t ht => hball_exp t (hball_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact ((sub_le_sub_right ht.2 _).trans_eq (gridPt_step_eq u v hM_pos)).trans_lt hstep_lt)), hz_eval, hpd_ne, hdisj, hcont, hbd⟩
  choose w₀_k δ_k ρ_k z_rt_k hδ_k hρ_k hexp_k hz_k hpd_ne_k hdisj_k hcont_k hbd_k using hk_ex
  exact ⟨M, w₀_k, δ_k, ρ_k, z_rt_k, hM_pos, hδ_k, hρ_k, hexp_k, hz_k, hpd_ne_k, hdisj_k, hcont_k, hbd_k⟩

private lemma arcSet_Ioc_tendsto_of_coeff {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.Monic) (hdp : p.natDegree = n) {u v : ℝ} (huv : u < v) (hvu : v - u < 2 * Real.pi)
    (hreg : ∀ t ∈ Icc u v, Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ_q > 0, ∀ q : ℂ[X], q.Monic → q.natDegree = n → (∀ m < n, ‖q.coeff m - p.coeff m‖ < δ_q) →
      |(μH[1] (arcSet q (Ioc u v))).toReal - (μH[1] (arcSet p (Ioc u v))).toReal| < ε := by
  classical
  obtain ⟨M, w₀_k, δ_k, ρ_k, z_rt_k, hM_pos, hδ_k, _, hexp_k, _, hpd_ne_k, hdisj_k, hcont_k, hbd_k⟩ :=
    arcSet_regular_cover hn hp hdp huv hreg
  let δ_min : ℝ := (Finset.univ.image δ_k).min' ⟨δ_k ⟨0, hM_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hδ_min_pos : 0 < δ_min :=
    (Finset.lt_min'_iff _ _).mpr fun x hx => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact hδ_k k
  let m_deriv : ℝ := (Finset.univ : Finset (Fin M × Fin n)).inf' ⟨(⟨0, hM_pos⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    (fun kj => ‖p.derivative.eval (z_rt_k kj.1 kj.2)‖)
  have hm_deriv_pos : 0 < m_deriv := (Finset.lt_inf'_iff _).mpr fun kj _ => norm_pos_iff.mpr (hpd_ne_k kj.1 kj.2)
  let R_balls : ℝ := (Finset.univ : Finset (Fin M × Fin n)).sup' ⟨(⟨0, hM_pos⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    (fun kj => ‖z_rt_k kj.1 kj.2‖ + ρ_k kj.1)
  let S_p : ℝ := ∑ m ∈ Finset.range n, ‖p.coeff m‖
  let R_src : ℝ := max (2 + S_p + (n : ℝ) + 1) (R_balls + 1)
  have hR_src_ge1 : 1 ≤ R_src := by linarith [le_max_left (2 + S_p + (n : ℝ) + 1) (R_balls + 1), show (0 : ℝ) ≤ S_p by positivity, show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  let poly_bd_eval : ℝ := (n : ℝ) * R_src ^ n + 1
  let poly_bd_deriv : ℝ := (n : ℝ) ^ 2 * R_src ^ n + 1
  let ε_int : ℝ := ε / (4 * (M : ℝ) * (n : ℝ) * (v - u) + 1)
  have hε_int_pos : 0 < ε_int := by positivity
  let ε_q'_target : ℝ := min (m_deriv / 4) (ε_int * (m_deriv ^ 2 / 4))
  have hε_q'_pos : 0 < ε_q'_target := lt_min (by positivity) (by positivity)
  obtain ⟨δ_p', hδ_p'_pos, hδ_p'⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) R_src).uniformContinuousOn_of_continuous p.derivative.continuous.continuousOn)
    (ε_q'_target / 2) (half_pos hε_q'_pos)
  let δ_ev : ℝ := min (δ_min / 4) ((m_deriv / 2) * (δ_p' / 2))
  let ε_q'_half : ℝ := ε_q'_target / 2
  have hδ_ev_pos : 0 < δ_ev := lt_min (by positivity) (by positivity)
  have hε_q'_half_pos : 0 < ε_q'_half := half_pos hε_q'_pos
  let δ_q : ℝ := min 1 (min (δ_ev / poly_bd_eval) (ε_q'_half / poly_bd_deriv))
  have hδ_q_pos : 0 < δ_q := lt_min one_pos (lt_min (div_pos hδ_ev_pos (by positivity)) (div_pos hε_q'_half_pos (by positivity)))
  have hδ_ev_le : ∀ k : Fin M, δ_ev ≤ δ_k k / 4 := fun k => (min_le_left _ _).trans
    (div_le_div_of_nonneg_right (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) (by norm_num))
  have hpd_ge : ∀ k j, m_deriv ≤ ‖p.derivative.eval (z_rt_k k j)‖ := fun k j =>
    Finset.inf'_le (fun kj : Fin M × Fin n => ‖p.derivative.eval (z_rt_k kj.1 kj.2)‖) (Finset.mem_univ (k, j))
  have hball_sub_src : ∀ k j, Metric.ball (z_rt_k k j) (ρ_k k) ⊆ Metric.closedBall (0 : ℂ) R_src := fun k j z hz => by
    rw [Metric.mem_ball, Complex.dist_eq] at hz; rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖z_rt_k k j‖ + ρ_k k ≤ R_balls :=
      Finset.le_sup' (fun kj : Fin M × Fin n => ‖z_rt_k kj.1 kj.2‖ + ρ_k kj.1) (Finset.mem_univ (k, j))
    have h2 : R_balls + 1 ≤ R_src := le_max_right _ _
    calc ‖z‖ ≤ ‖z - z_rt_k k j‖ + ‖z_rt_k k j‖ := by simpa using norm_add_le (z - z_rt_k k j) (z_rt_k k j)
      _ ≤ R_src := by linarith
  have hε_lt_m : ε_q'_half < m_deriv / 4 := by have := min_le_left (m_deriv / 4) (ε_int * (m_deriv ^ 2 / 4)); dsimp [ε_q'_half]; linarith
  refine ⟨δ_q, hδ_q_pos, fun q hq hqd hcoeff => ?_⟩
  have hdiff_eval : ∀ z ∈ Metric.closedBall (0 : ℂ) R_src, ‖q.eval z - p.eval z‖ < δ_ev := fun z hz => by
    have hbd := (poly_diff_eval_deriv_bound hn hq hqd hp hdp hR_src_ge1 (fun m hm => (hcoeff m hm).le) hδ_q_pos.le hz).1
    have hmul : δ_q * (n : ℝ) * R_src ^ n ≤ (δ_ev / poly_bd_eval) * ((n : ℝ) * R_src ^ n) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
    have hlt : (δ_ev / poly_bd_eval) * ((n : ℝ) * R_src ^ n) < δ_ev := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < poly_bd_eval)]
      exact mul_lt_mul_of_pos_left (by dsimp [poly_bd_eval]; linarith) hδ_ev_pos
    linarith
  have hdiff_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) R_src, ‖q.derivative.eval z - p.derivative.eval z‖ < ε_q'_half := fun z hz => by
    have hbd := (poly_diff_eval_deriv_bound hn hq hqd hp hdp hR_src_ge1 (fun m hm => (hcoeff m hm).le) hδ_q_pos.le hz).2
    have hmul : δ_q * (n : ℝ) ^ 2 * R_src ^ n ≤ (ε_q'_half / poly_bd_deriv) * ((n : ℝ) ^ 2 * R_src ^ n) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
    have hlt : (ε_q'_half / poly_bd_deriv) * ((n : ℝ) ^ 2 * R_src ^ n) < ε_q'_half := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < poly_bd_deriv)]
      exact mul_lt_mul_of_pos_left (by dsimp [poly_bd_deriv]; linarith) hε_q'_half_pos
    linarith
  have hbd_q : ∑ m ∈ Finset.range n, ‖q.coeff m‖ ≤ S_p + (n : ℝ) := by
    calc ∑ m ∈ Finset.range n, ‖q.coeff m‖
        ≤ ∑ m ∈ Finset.range n, (‖p.coeff m‖ + 1) := Finset.sum_le_sum fun m hm => by
          have h1 := (hcoeff m (Finset.mem_range.mp hm)).le.trans (min_le_left _ _)
          calc ‖q.coeff m‖ = ‖p.coeff m + (q.coeff m - p.coeff m)‖ := by ring_nf
            _ ≤ ‖p.coeff m‖ + ‖q.coeff m - p.coeff m‖ := norm_add_le _ _
            _ ≤ ‖p.coeff m‖ + 1 := add_le_add le_rfl h1
      _ = S_p + (n : ℝ) := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hR_gt : 2 + (S_p + (n : ℝ)) < R_src := by linarith [le_max_left (2 + S_p + (n : ℝ) + 1) (R_balls + 1)]
  have hroot_mem_R_src : ∀ z : ℂ, ‖q.eval z‖ = 1 → z ∈ Metric.closedBall (0 : ℂ) R_src := fun z hz =>
    monic_unit_level_mem_closedBall hn hq hqd hbd_q (by positivity) hR_gt hR_src_ge1 hz
  have hp_src : ∀ z : ℂ, ‖p.eval z‖ = 1 → z ∈ Metric.closedBall (0 : ℂ) R_src := fun z hz =>
    monic_unit_level_mem_closedBall hn hp hdp (le_trans (le_refl _) (by dsimp [S_p]; linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])) (by positivity) hR_gt hR_src_ge1 hz
  obtain ⟨γ_q, hγ_q_prop, hlen_q⟩ := arcSet_Ioc_branch_builder hn hM_pos huv hvu hm_deriv_pos hε_lt_m hq hqd
    w₀_k δ_k ρ_k z_rt_k hδ_k hδ_ev_le hexp_k hpd_ge hdisj_k hcont_k hbd_k hball_sub_src hdiff_eval hdiff_deriv hroot_mem_R_src
  obtain ⟨γ_p, hγ_p_prop, hlen_p⟩ := arcSet_Ioc_branch_builder hn hM_pos huv hvu hm_deriv_pos hε_lt_m hp hdp
    w₀_k δ_k ρ_k z_rt_k hδ_k hδ_ev_le hexp_k hpd_ge hdisj_k hcont_k hbd_k hball_sub_src
    (fun _ _ => by simpa using hδ_ev_pos) (fun _ _ => by simpa using hε_q'_half_pos) hp_src
  rw [hlen_q, hlen_p, ← Finset.sum_sub_distrib]
  have hterm_diff : ∀ (k : Fin M) (j : Fin n),
      |(∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖q.derivative.eval (γ_q k j t)‖⁻¹) -
       (∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖p.derivative.eval (γ_p k j t)‖⁻¹)| ≤ 2 * ε_int * ((v - u) / (M : ℝ)) := by
    intro k j
    have hk_le : gridPt u v M k.1 ≤ gridPt u v M (k.1 + 1) := gridPt_le_of_le huv.le M (Nat.le_succ k.1)
    have hcont_q : ContinuousOn (fun t => ‖q.derivative.eval (γ_q k j t)‖⁻¹) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :=
      (q.derivative.continuous.comp_continuousOn fun t ht => (hγ_q_prop k j t ht).2.2.2.continuousAt.continuousWithinAt).norm.inv₀
        fun t ht => (lt_of_lt_of_le (by positivity) (hγ_q_prop k j t ht).2.2.1).ne'
    have hcont_p : ContinuousOn (fun t => ‖p.derivative.eval (γ_p k j t)‖⁻¹) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :=
      (p.derivative.continuous.comp_continuousOn fun t ht => (hγ_p_prop k j t ht).2.2.2.continuousAt.continuousWithinAt).norm.inv₀
        fun t ht => (lt_of_lt_of_le (by positivity) (hγ_p_prop k j t ht).2.2.1).ne'
    have hq_int : IntervalIntegrable (fun t => ‖q.derivative.eval (γ_q k j t)‖⁻¹) volume (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) :=
      hcont_q.intervalIntegrable_of_Icc hk_le
    have hp_int : IntervalIntegrable (fun t => ‖p.derivative.eval (γ_p k j t)‖⁻¹) volume (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) :=
      hcont_p.intervalIntegrable_of_Icc hk_le
    rw [← intervalIntegral.integral_sub hq_int hp_int]
    have hpt : ∀ t ∈ Set.uIoc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
        ‖‖q.derivative.eval (γ_q k j t)‖⁻¹ - ‖p.derivative.eval (γ_p k j t)‖⁻¹‖ ≤ 2 * ε_int := by
      intro t ht
      rw [Set.uIoc_of_le hk_le] at ht
      have hqp := hγ_q_prop k j t (Ioc_subset_Icc_self ht)
      have hpp := hγ_p_prop k j t (Ioc_subset_Icc_self ht)
      have hp_bd : ∀ z ∈ Metric.ball (z_rt_k k j) (ρ_k k),
          ‖p.derivative.eval z - p.derivative.eval (z_rt_k k j)‖ < ‖p.derivative.eval (z_rt_k k j)‖ / 2 := fun z hz => by
        linarith [hbd_k k j z hz, hpd_ge k j, hm_deriv_pos]
      have hp_low := (poly_lower_bound_on_ball hm_deriv_pos (hpd_ge k j) hp_bd hpp.1 hqp.1).2
      have hγ_dist : ‖γ_q k j t - γ_p k j t‖ < δ_p' := by
        have hp_diff : ‖p.eval (γ_q k j t) - p.eval (γ_p k j t)‖ < δ_ev := by
          rw [hpp.2.1, ← hqp.2.1, norm_sub_rev]; exact hdiff_eval _ (hball_sub_src k j hqp.1)
        have hmul_lt : (m_deriv / 2) * ‖γ_q k j t - γ_p k j t‖ < (m_deriv / 2) * δ_p' := by
          calc (m_deriv / 2) * ‖γ_q k j t - γ_p k j t‖ ≤ ‖p.eval (γ_q k j t) - p.eval (γ_p k j t)‖ := hp_low
            _ < δ_ev := hp_diff
            _ ≤ (m_deriv / 2) * (δ_p' / 2) := min_le_right _ _
            _ < (m_deriv / 2) * δ_p' := mul_lt_mul_of_pos_left (half_lt_self hδ_p'_pos) (by positivity)
        exact lt_of_mul_lt_mul_left hmul_lt (by positivity)
      have hp'_near := hδ_p' (γ_q k j t) (hball_sub_src k j hqp.1) (γ_p k j t) (hball_sub_src k j hpp.1)
        (by simpa [Complex.dist_eq] using hγ_dist)
      have hderiv_diff : ‖q.derivative.eval (γ_q k j t) - p.derivative.eval (γ_p k j t)‖ < ε_q'_target := by
        rw [Complex.dist_eq] at hp'_near
        calc ‖q.derivative.eval (γ_q k j t) - p.derivative.eval (γ_p k j t)‖
            ≤ ‖q.derivative.eval (γ_q k j t) - p.derivative.eval (γ_q k j t)‖ +
              ‖p.derivative.eval (γ_q k j t) - p.derivative.eval (γ_p k j t)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < ε_q'_half + ε_q'_target / 2 := add_lt_add (hdiff_deriv _ (hball_sub_src k j hqp.1)) hp'_near
          _ = ε_q'_target := by dsimp [ε_q'_half]; ring
      have hq_pos : 0 < ‖q.derivative.eval (γ_q k j t)‖ := lt_of_lt_of_le (by positivity) hqp.2.2.1
      have hp_pos : 0 < ‖p.derivative.eval (γ_p k j t)‖ := lt_of_lt_of_le (by positivity) hpp.2.2.1
      have hinv_diff : |‖q.derivative.eval (γ_q k j t)‖⁻¹ - ‖p.derivative.eval (γ_p k j t)‖⁻¹| ≤
          ‖q.derivative.eval (γ_q k j t) - p.derivative.eval (γ_p k j t)‖ / ((m_deriv / 2) ^ 2) := by
        rw [inv_sub_inv hq_pos.ne' hp_pos.ne', abs_div, abs_of_pos (mul_pos hq_pos hp_pos)]
        exact div_le_div₀ (norm_nonneg _) (by rw [norm_sub_rev]; exact abs_norm_sub_norm_le _ _)
          (by positivity) (by rw [sq]; exact mul_le_mul hqp.2.2.1 hpp.2.2.1 (by positivity) hq_pos.le)
      have hε_le : ε_q'_target / ((m_deriv / 2) ^ 2) ≤ ε_int :=
        (div_le_iff₀ (by positivity)).mpr (by linarith [min_le_right (m_deriv / 4) (ε_int * (m_deriv ^ 2 / 4)),
          show ε_int * (m_deriv ^ 2 / 4) = ε_int * ((m_deriv / 2) ^ 2) by ring])
      rw [Real.norm_eq_abs]
      exact (hinv_diff.trans ((div_le_div_of_nonneg_right hderiv_diff.le (by positivity)).trans hε_le)).trans (by linarith [hε_int_pos])
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hk_le), gridPt_step_eq u v hM_pos] at hle
    exact hle
  calc |∑ k : Fin M, ((∑ j : Fin n, ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖q.derivative.eval (γ_q k j t)‖⁻¹) -
         (∑ j : Fin n, ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖p.derivative.eval (γ_p k j t)‖⁻¹))|
      ≤ ∑ k : Fin M, |(∑ j : Fin n, ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖q.derivative.eval (γ_q k j t)‖⁻¹) -
         (∑ j : Fin n, ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖p.derivative.eval (γ_p k j t)‖⁻¹)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin M, ∑ j : Fin n, (2 * ε_int * ((v - u) / (M : ℝ))) := Finset.sum_le_sum fun k _ => by
        rw [← Finset.sum_sub_distrib]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm_diff k j)
    _ = 2 * ε_int * (n : ℝ) * (v - u) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [Nat.cast_ne_zero.mpr hM_pos.ne']; try ring
    _ < ε := by
        dsimp [ε_int]; have hden : 0 < 4 * (M : ℝ) * (n : ℝ) * (v - u) + 1 := by positivity
        rw [show 2 * (ε / (4 * (M : ℝ) * (n : ℝ) * (v - u) + 1)) * (n : ℝ) * (v - u) =
          (2 * (n : ℝ) * (v - u) * ε) / (4 * (M : ℝ) * (n : ℝ) * (v - u) + 1) by ring, div_lt_iff₀ hden]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        have hvu_pos : 0 < v - u := sub_pos.mpr huv
        have h24 : 2 * (n : ℝ) * (v - u) ≤ 4 * (M : ℝ) * (n : ℝ) * (v - u) := by
          have : 2 ≤ 4 * (M : ℝ) := by linarith
          nlinarith [mul_pos hn_pos hvu_pos]
        nlinarith [hε]

private lemma lemniscate_split_good_tail {r_poly : ℂ[X]} {n N : ℕ} (hn : 1 ≤ n)
    (hr_mon : r_poly.Monic) (hr_deg : r_poly.natDegree = n)
    (S_bad : Finset ℝ) (c u_s v_s : ℕ → ℝ) (hN_pos : 0 < N)
    (hc0 : c 0 = 0) (hcN : c N = 2 * Real.pi) (hc_mono : StrictMonoOn c (Icc 0 N))
    (hc_cov : (Ioo 0 (2 * Real.pi) \ (S_bad : Set ℝ)) = ⋃ s ∈ Finset.range N, Ioo (c s) (c (s + 1)))
    {η ε : ℝ} (hη_pos : 0 < η) (hε : 0 < ε) (hη_gap : ∀ s < N, 4 * η < c (s + 1) - c s)
    (hu_def : ∀ s, u_s s = c s + η) (hv_def : ∀ s, v_s s = c (s + 1) - η)
    (hc_sub_Ioo : ∀ s < N, Icc (u_s s) (v_s s) ⊆ Ioo 0 (2 * Real.pi))
    (hsmall_bd : 8 * (n : ℝ) ^ 3 * (2 * η) ^ (1 / (n : ℝ)) ≤ ε / (16 * (N : ℝ))) :
    ∃ tail_err : ℝ, 0 ≤ tail_err ∧ tail_err ≤ ε / 4 ∧
      (Erdos114.lemniscateLength r_poly).toReal =
        (∑ s : Fin N, (μH[1] (arcSet r_poly (Ioc (u_s s) (v_s s)))).toReal) + tail_err := by
  classical
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let F_angles : Finset ℝ := insert 0 (S_bad ∪ Finset.image (fun s : Fin N => u_s s.1) Finset.univ ∪
    Finset.image (fun s : Fin N => v_s s.1) Finset.univ)
  let E_fin : Set ℂ := ⋃ θ ∈ F_angles, {z : ℂ | r_poly.eval z = Complex.exp ((θ : ℂ) * Complex.I)}
  have hE_zero : (μH[1] : Measure ℂ) E_fin = 0 :=
    (measure_biUnion_null_iff F_angles.countable_toSet).mpr fun θ _ =>
      hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval r_poly (by rw [hr_deg]; omega) _)
  let A_good : Set ℂ := ⋃ s : Fin N, arcSet r_poly (Ioc (u_s s) (v_s s))
  let A_tail_L : Fin N → Set ℂ := fun s => arcSet r_poly (Ioo (c s) (u_s s))
  let A_tail_R : Fin N → Set ℂ := fun s => arcSet r_poly (Ioo (v_s s) (c (s + 1)))
  let A_tail : Set ℂ := (⋃ s : Fin N, A_tail_L s) ∪ (⋃ s : Fin N, A_tail_R s)
  have hcov_lem : Erdos114.lemniscate r_poly ⊆ A_good ∪ A_tail ∪ E_fin := by
    intro z hz; obtain ⟨t, ht_ico, htz⟩ := exp_mul_I_surj_circle hz
    by_cases ht_F : t ∈ F_angles
    · exact Or.inr (mem_biUnion ht_F htz.symm)
    · have ht_diff : t ∈ Ioo 0 (2 * Real.pi) \ (S_bad : Set ℝ) := ⟨⟨lt_of_le_of_ne ht_ico.1 (fun h0 : 0 = t => ht_F (h0 ▸ Finset.mem_insert_self 0 _)), ht_ico.2⟩,
        fun hS => ht_F (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hS)))⟩
      rw [hc_cov] at ht_diff
      obtain ⟨s, hs, ht_s⟩ := by simpa only [mem_iUnion, Finset.mem_range, exists_prop] using ht_diff
      have ht_nu : t ≠ u_s s := fun hu => ht_F (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, hu.symm⟩))))
      have ht_nv : t ≠ v_s s := fun hv => ht_F (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, hv.symm⟩)))
      rcases lt_or_gt_of_ne ht_nu with hL | hgt_u
      · exact Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨s, hs⟩, t, ⟨ht_s.1, hL⟩, htz.symm⟩)))
      · rcases lt_or_gt_of_ne ht_nv with hmid | hR
        · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨s, hs⟩, t, ⟨hgt_u, hmid.le⟩, htz.symm⟩))
        · exact Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨s, hs⟩, t, ⟨hR, ht_s.2⟩, htz.symm⟩)))
  have hdisj_good : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint (fun s : Fin N => arcSet r_poly (Ioc (u_s s.1) (v_s s.1))) := by
    intro s₁ _ s₂ _ hne; apply disjoint_left.mpr; rintro z ⟨t₁, ht1, hp1⟩ ⟨t₂, ht2, hp2⟩
    have ht_eq := exp_mul_I_injOn_Ioo (by linarith [Real.pi_pos] : 2 * Real.pi - 0 ≤ 2 * Real.pi)
      (hc_sub_Ioo s₁.1 s₁.2 (Ioc_subset_Icc_self ht1)) (hc_sub_Ioo s₂.1 s₂.2 (Ioc_subset_Icc_self ht2)) (hp1.symm.trans hp2)
    subst ht_eq
    have hlt_absurd : ∀ {a b : Fin N}, a.1 < b.1 → t₁ ∈ Ioc (u_s a) (v_s a) → t₁ ∈ Ioc (u_s b) (v_s b) → False := fun {a b} hab ha hb => by
      have hle : c (a.1 + 1) ≤ c b.1 := if he : a.1 + 1 = b.1 then he ▸ le_rfl else
        (hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)).le
      have := ha.2; have := hb.1; rw [hu_def, hv_def] at *; linarith [hη_gap a.1 a.2]
    rcases lt_trichotomy s₁.1 s₂.1 with h12 | heq | h21
    · exact hlt_absurd h12 ht1 ht2
    · exact hne (Fin.ext heq)
    · exact hlt_absurd h21 ht2 ht1
  have hmeas_good_s : ∀ s : Fin N, MeasurableSet (arcSet r_poly (Ioc (u_s s) (v_s s))) := fun s => by
    have huv_s : u_s s < v_s s := by rw [hu_def, hv_def]; linarith [hη_gap s.1 s.2]
    have heq : arcSet r_poly (Ioc (u_s s) (v_s s)) =
        arcSet r_poly (Icc (u_s s) (v_s s)) \ {z : ℂ | r_poly.eval z = Complex.exp ((u_s s : ℂ) * Complex.I)} := by
      ext z; simp only [arcSet, mem_setOf_eq, mem_diff]; constructor
      · rintro ⟨t, ht, htz⟩; refine ⟨⟨t, Ioc_subset_Icc_self ht, htz⟩, fun hz0 => ?_⟩
        have := exp_mul_I_injOn_Ioo (by linarith [Real.pi_pos] : 2 * Real.pi - 0 ≤ 2 * Real.pi)
          (hc_sub_Ioo s.1 s.2 (Ioc_subset_Icc_self ht)) (hc_sub_Ioo s.1 s.2 (left_mem_Icc.mpr huv_s.le)) (htz.symm.trans hz0)
        linarith [ht.1]
      · rintro ⟨⟨t, ht, htz⟩, hne⟩; exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun he => hne (htz.trans (congrArg (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) he.symm))), ht.2⟩, htz⟩
    exact heq ▸ (arcSet_isClosed isClosed_Icc isCompact_Icc.isBounded).measurableSet.diff (isClosed_eq r_poly.continuous continuous_const).measurableSet
  have hmeas_good : MeasurableSet A_good := by
    rw [show A_good = ⋃ s ∈ (Finset.univ : Finset (Fin N)), arcSet r_poly (Ioc (u_s s) (v_s s)) by simp [A_good]]
    exact Finset.measurableSet_biUnion _ (fun s _ => hmeas_good_s s)
  have hA_good_eq : (μH[1] : Measure ℂ) A_good = ∑ s : Fin N, (μH[1] : Measure ℂ) (arcSet r_poly (Ioc (u_s s) (v_s s))) := by
    rw [show A_good = ⋃ s ∈ (Finset.univ : Finset (Fin N)), arcSet r_poly (Ioc (u_s s) (v_s s)) by simp [A_good]]
    exact measure_biUnion_finset (by simpa using hdisj_good) (fun s _ => hmeas_good_s s)
  have hgood_sub : A_good ⊆ Erdos114.lemniscate r_poly := fun z hz => by
    obtain ⟨s, t, _, htz⟩ := mem_iUnion.mp hz
    simp only [Erdos114.lemniscate, mem_setOf_eq, htz, Complex.norm_exp_ofReal_mul_I]
  have hgood_fin : (μH[1] : Measure ℂ) A_good ≠ ⊤ :=
    ((measure_mono hgood_sub).trans_lt (lt_top_iff_ne_top.mpr (lemniscateLength_finite_of_monic hn hr_mon hr_deg))).ne
  have htail_one : ∀ a₁ b₁, a₁ ≤ b₁ → 0 ≤ a₁ → b₁ ≤ 2 * Real.pi → b₁ - a₁ ≤ 2 * η →
      (μH[1] : Measure ℂ) (arcSet r_poly (Ioo a₁ b₁)) ≤ ENNReal.ofReal (ε / (16 * (N : ℝ))) := fun a₁ b₁ hab ha0 hb2pi hdiff =>
    have hb0 := strictMonoOn_Icc_bounds hc0 hcN hc_mono hN_pos
    (arcSet_Ioo_measure_le_any hn hr_mon hr_deg hab ha0 hb2pi (by linarith [Real.pi_pos, hdiff, hη_gap 0 hN_pos, hb0.1, hb0.2])).trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hab) hdiff (by positivity)) (by positivity)).trans hsmall_bd))
  have htail_bd : (μH[1] : Measure ℂ) A_tail ≤ ENNReal.ofReal (ε / 4) := by
    have hL : ∀ s : Fin N, (μH[1] : Measure ℂ) (A_tail_L s) ≤ ENNReal.ofReal (ε / (16 * (N : ℝ))) := fun s => by
      have hb := strictMonoOn_Icc_bounds hc0 hcN hc_mono s.2
      exact htail_one (c s) (u_s s) (by rw [hu_def]; linarith [hη_gap s.1 s.2]) hb.1
        (by rw [hu_def]; linarith [hη_gap s.1 s.2, hb.2]) (by rw [hu_def]; linarith)
    have hR : ∀ s : Fin N, (μH[1] : Measure ℂ) (A_tail_R s) ≤ ENNReal.ofReal (ε / (16 * (N : ℝ))) := fun s => by
      have hb := strictMonoOn_Icc_bounds hc0 hcN hc_mono s.2
      exact htail_one (v_s s) (c (s + 1)) (by rw [hv_def]; linarith [hη_gap s.1 s.2])
        (by rw [hv_def]; linarith [hη_gap s.1 s.2, hb.1]) hb.2 (by rw [hv_def]; linarith)
    calc (μH[1] : Measure ℂ) A_tail
        ≤ ∑ s : Fin N, (μH[1] : Measure ℂ) (A_tail_L s) + ∑ s : Fin N, (μH[1] : Measure ℂ) (A_tail_R s) :=
          (measure_union_le _ _).trans (add_le_add ((measure_iUnion_le _).trans (by rw [tsum_fintype]))
            ((measure_iUnion_le _).trans (by rw [tsum_fintype])))
      _ ≤ ∑ _ : Fin N, ENNReal.ofReal (ε / (16 * (N : ℝ))) + ∑ _ : Fin N, ENNReal.ofReal (ε / (16 * (N : ℝ))) :=
          add_le_add (Finset.sum_le_sum fun s _ => hL s) (Finset.sum_le_sum fun s _ => hR s)
      _ = ENNReal.ofReal (ε / 16) + ENNReal.ofReal (ε / 16) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1 <;> (field_simp [hN_real.ne']; try ring)
      _ ≤ ENNReal.ofReal (ε / 4) := by
          rw [← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ ε / 16) (by positivity : (0 : ℝ) ≤ ε / 16)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  have hdiff_fin : (μH[1] : Measure ℂ) (Erdos114.lemniscate r_poly \ A_good) ≤ ENNReal.ofReal (ε / 4) := by
    refine (measure_mono (show Erdos114.lemniscate r_poly \ A_good ⊆ A_tail ∪ E_fin from fun z hz => ?_)).trans
      ((measure_union_le _ _).trans (by rw [hE_zero, add_zero]; exact htail_bd))
    rcases hcov_lem hz.1 with (hg | ht) | he
    · exact absurd hg hz.2
    · exact Or.inl ht
    · exact Or.inr he
  have hsplit_meas : Erdos114.lemniscateLength r_poly = (μH[1] : Measure ℂ) A_good + (μH[1] : Measure ℂ) (Erdos114.lemniscate r_poly \ A_good) := by
    have h1 := measure_inter_add_diff (Erdos114.lemniscate r_poly) hmeas_good (μ := (μH[1] : Measure ℂ))
    rw [inter_eq_right.mpr hgood_sub] at h1; exact h1.symm
  refine ⟨((μH[1] : Measure ℂ) (Erdos114.lemniscate r_poly \ A_good)).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hdiff_fin, ?_⟩
  rw [hsplit_meas, ENNReal.toReal_add hgood_fin (hdiff_fin.trans_lt ENNReal.ofReal_lt_top).ne, hA_good_eq,
    ENNReal.toReal_sum fun s _ => ((measure_mono (subset_iUnion (fun s : Fin N => arcSet r_poly (Ioc (u_s s) (v_s s))) s)).trans_lt
      (lt_top_iff_ne_top.mpr hgood_fin)).ne]

private lemma lemniscateLength_continuous_of_monic {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.Monic) (hdp : p.natDegree = n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ m < n, ‖q.coeff m - p.coeff m‖ < δ) →
      |(Erdos114.lemniscateLength q).toReal - (Erdos114.lemniscateLength p).toReal| < ε := by
  classical
  let S_bad : Finset ℝ := insert Real.pi (badAngles_finset p)
  obtain ⟨N, c, hN_pos, _, hc0, hcN, hc_mono, hc_disj, hc_cov⟩ :=
    partition_Ioo_diff_finset_ab (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi) S_bad
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hc_lt : ∀ s < N, c s < c (s + 1) := fun s hs =>
    hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.lt_succ_self s)
  let gap_min : ℝ := (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ (fun s => (c (s + 1) - c s) / 4)
  have hgap_pos : 0 < gap_min := (Finset.lt_inf'_iff _).mpr fun s _ => by have := hc_lt s.1 s.2; positivity
  let α_sm : ℝ := (ε / (16 * (N : ℝ) * (8 * (n : ℝ) ^ 3 + 1))) ^ n
  let η : ℝ := min (gap_min / 2) (min (α_sm / 2) (1 / 4))
  have hη_pos : 0 < η := lt_min (half_pos hgap_pos) (lt_min (half_pos (pow_pos (by positivity) n)) (by norm_num))
  have hη_gap : ∀ s < N, 4 * η < c (s + 1) - c s := fun s hs => by
    have h2 : gap_min ≤ (c (s + 1) - c s) / 4 := Finset.inf'_le _ (Finset.mem_univ (⟨s, hs⟩ : Fin N))
    linarith [min_le_left (gap_min / 2) (min (α_sm / 2) (1 / 4))]
  have hsmall_bd : 8 * (n : ℝ) ^ 3 * (2 * η) ^ (1 / (n : ℝ)) ≤ ε / (16 * (N : ℝ)) := by
    have h2η_le : 2 * η ≤ α_sm := by
      have h1 : η ≤ min (α_sm / 2) (1 / 4) := min_le_right (gap_min / 2) (min (α_sm / 2) (1 / 4))
      have h2 : min (α_sm / 2) (1 / 4) ≤ α_sm / 2 := min_le_left (α_sm / 2) (1 / 4)
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) h2η_le (by positivity : 0 ≤ 1 / (n : ℝ))
    have hα : α_sm ^ (1 / (n : ℝ)) = ε / (16 * (N : ℝ) * (8 * (n : ℝ) ^ 3 + 1)) := by
      dsimp [α_sm]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)), Real.rpow_one]
    calc 8 * (n : ℝ) ^ 3 * (2 * η) ^ (1 / (n : ℝ))
        ≤ (8 * (n : ℝ) ^ 3 + 1) * (ε / (16 * (N : ℝ) * (8 * (n : ℝ) ^ 3 + 1))) :=
          mul_le_mul (by linarith) (hrpow.trans_eq hα) (by positivity) (by positivity)
      _ = ε / (16 * (N : ℝ)) := by field_simp [hN_real.ne', (by positivity : 8 * (n : ℝ) ^ 3 + 1 ≠ 0)]
  let u_s : ℕ → ℝ := fun s => c s + η; let v_s : ℕ → ℝ := fun s => c (s + 1) - η
  have huv_lt : ∀ s < N, u_s s < v_s s := fun s hs => by dsimp [u_s, v_s]; linarith [hη_gap s hs]
  have hc_sub_Ioo : ∀ s < N, Icc (u_s s) (v_s s) ⊆ Ioo 0 (2 * Real.pi) := fun s hs t ht => by
    have hb := strictMonoOn_Icc_bounds hc0 hcN hc_mono hs
    have ht1 : u_s s ≤ t := ht.1; have ht2 : t ≤ v_s s := ht.2
    dsimp [u_s] at ht1; dsimp [v_s] at ht2
    exact ⟨by linarith [hb.1, hη_pos], by linarith [hb.2, hη_pos]⟩
  have hba_lt_2pi : ∀ s < N, v_s s - u_s s < 2 * Real.pi := fun s hs => by
    have h1 := hc_sub_Ioo s hs ⟨le_rfl, (huv_lt s hs).le⟩; have h2 := hc_sub_Ioo s hs ⟨(huv_lt s hs).le, le_rfl⟩; linarith [h1.1, h2.2]
  have hreg_s : ∀ s < N, ∀ t ∈ Icc (u_s s) (v_s s), Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset p := fun s hs t ht =>
    not_mem_critVals_of_not_mem_badAngles (hc_sub_Ioo s hs ht) fun hmem => by
      have hm : t ∈ Ioo (c s) (c (s + 1)) ∩ (S_bad : Set ℝ) := ⟨⟨by dsimp [u_s] at ht; linarith [ht.1], by dsimp [v_s] at ht; linarith [ht.2]⟩,
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmem)⟩
      rwa [hc_disj s hs] at hm
  choose δ_f hδ_pos hδ_bd using fun s : Fin N => arcSet_Ioc_tendsto_of_coeff hn hp hdp (huv_lt s.1 s.2) (hba_lt_2pi s.1 s.2) (hreg_s s.1 s.2) (by positivity : 0 < ε / (4 * (N : ℝ)))
  refine ⟨(Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ δ_f, (Finset.lt_inf'_iff _).mpr (fun s _ => hδ_pos s), fun q hq hqd hcoeff => ?_⟩
  obtain ⟨err_q, herr_q_nn, herr_q_le, hlen_q_eq⟩ := lemniscate_split_good_tail hn hq hqd S_bad c u_s v_s hN_pos hc0 hcN hc_mono hc_cov hη_pos hε hη_gap (fun _ => rfl) (fun _ => rfl) hc_sub_Ioo hsmall_bd
  obtain ⟨err_p, herr_p_nn, herr_p_le, hlen_p_eq⟩ := lemniscate_split_good_tail hn hp hdp S_bad c u_s v_s hN_pos hc0 hcN hc_mono hc_cov hη_pos hε hη_gap (fun _ => rfl) (fun _ => rfl) hc_sub_Ioo hsmall_bd
  have hsum_diff : |∑ s : Fin N, (μH[1] (arcSet q (Ioc (u_s s) (v_s s)))).toReal - ∑ s : Fin N, (μH[1] (arcSet p (Ioc (u_s s) (v_s s)))).toReal| < ε / 4 := by
    rw [← Finset.sum_sub_distrib]
    have hlt_s : ∀ s : Fin N, |(μH[1] (arcSet q (Ioc (u_s s) (v_s s)))).toReal - (μH[1] (arcSet p (Ioc (u_s s) (v_s s)))).toReal| < ε / (4 * (N : ℝ)) :=
      fun s => hδ_bd s q hq hqd fun m hm => (hcoeff m hm).trans_le (Finset.inf'_le _ (Finset.mem_univ s))
    calc |∑ s : Fin N, ((μH[1] (arcSet q (Ioc (u_s s) (v_s s)))).toReal - (μH[1] (arcSet p (Ioc (u_s s) (v_s s)))).toReal)|
        ≤ ∑ s : Fin N, |(μH[1] (arcSet q (Ioc (u_s s) (v_s s)))).toReal - (μH[1] (arcSet p (Ioc (u_s s) (v_s s)))).toReal| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _ : Fin N, (ε / (4 * (N : ℝ))) := Finset.sum_lt_sum (fun s _ => (hlt_s s).le) ⟨⟨0, hN_pos⟩, Finset.mem_univ _, hlt_s _⟩
      _ = ε / 4 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_real.ne']; try ring
  rw [hlen_q_eq, hlen_p_eq, abs_lt] at *; constructor <;> linarith

private lemma weighted_good_Ioc_tendsto {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.Monic)
    (hdp : p.natDegree = n) {u v : ℝ} (huv : u < v) (hvu : v - u < 2 * Real.pi)
    (hreg : ∀ t ∈ Icc u v, Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset p)
    {w : ℂ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ z : ℂ, 0 ≤ w z) :
    let G : ℝ → Set ℝ → Set ℂ := fun r S =>
      {z : ℂ | ∃ t ∈ S, p.eval z = (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I)}
    Tendsto (fun r : ℝ => ∫ z in G r (Ioc u v), w z ∂(μH[1] : Measure ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (∫ z in arcSet p (Ioc u v), w z ∂(μH[1] : Measure ℂ))) := by
  intro G
  have hp_deriv_ne : p.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : ℂ[X] => f.coeff (n - 1)) h0
    rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega,
      show p.coeff n = 1 from by simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff] at hc
    simp only [Polynomial.coeff_zero, one_mul] at hc
    have : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
    rw [this] at hc
    exact (Nat.cast_ne_zero (R := ℂ)).mpr (by omega : n ≠ 0) hc
  have hchart_at : ∀ t ∈ Icc u v, ∃ (η : ℝ) (δ ρ : ℝ) (z_rt : Fin n → ℂ) (g : Fin n → ℂ → ℂ),
      0 < η ∧ 0 < δ ∧ 0 < ρ ∧
      (∀ τ ∈ Metric.ball t η,
        Complex.exp ((τ : ℂ) * Complex.I) ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) (δ / 2)) ∧
      Pairwise (fun i j => Disjoint (Metric.ball (z_rt i) ρ) (Metric.ball (z_rt j) ρ)) ∧
      (∀ z : ℂ, p.eval z ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ → ∃ j : Fin n, z ∈ Metric.ball (z_rt j) ρ) ∧
      (∀ j : Fin n, MapsTo (g j) (Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ) (Metric.ball (z_rt j) ρ)) ∧
      (∀ j : Fin n, ∀ ζ ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ, p.eval (g j ζ) = ζ) ∧
      (∀ j : Fin n, ∀ z ∈ Metric.ball (z_rt j) ρ,
        p.eval z ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ → g j (p.eval z) = z) ∧
      (∀ j : Fin n, ContinuousOn (g j) (Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ)) ∧
      (∀ j : Fin n, ∀ ζ ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ,
        HasDerivAt (g j) ((p.derivative.eval (g j ζ))⁻¹) ζ) ∧
      (∀ j : Fin n, ∀ ζ ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ,
        p.derivative.eval (g j ζ) ≠ 0) := by
    intro t ht
    have hreg_t : ∀ z : ℂ, p.eval z = Complex.exp ((t : ℂ) * Complex.I) → p.derivative.eval z ≠ 0 := by
      intro z hz hpd
      exact hreg t ht ((mem_critVals_finset hp_deriv_ne).mpr ⟨z, hpd, hz⟩)
    obtain ⟨δ, ρ, z_rt, g, hδ, hρ, _, hdisj, hcont, hmaps, hright, hleft, hgc, hgd⟩ :=
      regularFiberChart hn hp hdp hreg_t
    have hpd_g : ∀ j : Fin n, ∀ ζ ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ,
        p.derivative.eval (g j ζ) ≠ 0 := by
      intro j ζ hζ h0
      have hev_eq : (fun ξ : ℂ => p.eval (g j ξ)) =ᶠ[𝓝 ζ] id :=
        Eventually.mono (Metric.isOpen_ball.mem_nhds hζ) fun ξ hξ => hright j ξ hξ
      have hd1 : HasDerivAt (fun ξ : ℂ => p.eval (g j ξ))
          (p.derivative.eval (g j ζ) * (p.derivative.eval (g j ζ))⁻¹) ζ :=
        (p.hasDerivAt (g j ζ)).comp ζ (hgd j ζ hζ)
      have heq1 := hd1.unique ((hasDerivAt_id ζ).congr_of_eventuallyEq hev_eq)
      rw [h0, zero_mul] at heq1
      exact one_ne_zero heq1.symm
    refine ⟨δ / 2, δ, ρ, z_rt, g, half_pos hδ, hδ, hρ, ?_, hdisj, hcont, hmaps, hright, hleft, hgc, hgd, hpd_g⟩
    intro τ hτ
    rw [Metric.mem_ball, dist_eq_norm] at hτ ⊢
    have hlip : ‖Complex.exp ((τ : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ ≤ ‖τ - t‖ := by
      have hd : ∀ s ∈ Icc (min τ t) (max τ t),
          HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
            (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := fun s _ => by
        have h1 : HasDerivAt (fun z : ℂ => z * Complex.I) Complex.I (s : ℂ) := by
          simpa using (hasDerivAt_id (s : ℂ)).mul_const Complex.I
        exact ((Complex.hasDerivAt_exp _).comp (s : ℂ) h1).comp_ofReal.congr_deriv (by ring)
      have hle := (convex_Icc (min τ t) (max τ t)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => (hd s hs).hasDerivWithinAt)
        (fun s _ => by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one])
        (⟨min_le_right _ _, le_max_right _ _⟩ : t ∈ Icc (min τ t) (max τ t))
        (⟨min_le_left _ _, le_max_left _ _⟩ : τ ∈ Icc (min τ t) (max τ t))
      simpa using hle
    exact hlip.trans_lt (by linarith)
  have hcov : Icc u v ⊆ ⋃ t : Icc u v, Metric.ball t.1 (hchart_at t.1 t.2).choose := fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hchart_at t ht).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun (_ : Icc u v) => Metric.isOpen_ball) hcov
  let M : ℕ := Nat.ceil ((v - u) / η) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hstep_lt : (v - u) / (M : ℝ) < η := by
    have h1 : (v - u) / η < (M : ℝ) := by
      have h2 := Nat.le_ceil ((v - u) / η)
      dsimp [M]; push_cast; linarith
    have h1' := (div_lt_iff₀ hη_pos).mp h1
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr (by linarith)
  have hchart_k : ∀ k ∈ Finset.range M,
      ∃ (w₀ : ℂ) (δ ρ : ℝ) (z_rt : Fin n → ℂ) (g : Fin n → ℂ → ℂ),
        0 < δ ∧ 0 < ρ ∧
        (∀ t ∈ Icc (gridPt u v M k) (gridPt u v M (k + 1)),
          Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball w₀ (δ / 2)) ∧
        Pairwise (fun i j => Disjoint (Metric.ball (z_rt i) ρ) (Metric.ball (z_rt j) ρ)) ∧
        (∀ z : ℂ, p.eval z ∈ Metric.ball w₀ δ → ∃ j : Fin n, z ∈ Metric.ball (z_rt j) ρ) ∧
        (∀ j : Fin n, MapsTo (g j) (Metric.ball w₀ δ) (Metric.ball (z_rt j) ρ)) ∧
        (∀ j : Fin n, ∀ ζ ∈ Metric.ball w₀ δ, p.eval (g j ζ) = ζ) ∧
        (∀ j : Fin n, ∀ z ∈ Metric.ball (z_rt j) ρ, p.eval z ∈ Metric.ball w₀ δ → g j (p.eval z) = z) ∧
        (∀ j : Fin n, ContinuousOn (g j) (Metric.ball w₀ δ)) ∧
        (∀ j : Fin n, ∀ ζ ∈ Metric.ball w₀ δ, HasDerivAt (g j) ((p.derivative.eval (g j ζ))⁻¹) ζ) ∧
        (∀ j : Fin n, ∀ ζ ∈ Metric.ball w₀ δ, p.derivative.eval (g j ζ) ≠ 0) := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hxk_in : gridPt u v M k ∈ Icc u v := gridPt_mem_Icc huv.le hM_pos hk_lt.le
    obtain ⟨t₀, hball_sub⟩ := hη_sub (gridPt u v M k) hxk_in
    let spec := hchart_at t₀.1 t₀.2
    obtain ⟨δ, ρ, z_rt, g, hη0, hδ, hρ, hball_exp, hdisj, hcont, hmaps, hright, hleft, hgc, hgd, hpd_g⟩ :=
      spec.choose_spec
    refine ⟨Complex.exp ((t₀.1 : ℂ) * Complex.I), δ, ρ, z_rt, g, hδ, hρ, ?_, hdisj, hcont, hmaps,
      hright, hleft, hgc, hgd, hpd_g⟩
    intro t ht
    apply hball_exp
    apply hball_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hle : t - gridPt u v M k ≤ gridPt u v M (k + 1) - gridPt u v M k := sub_le_sub_right ht.2 _
    rw [gridPt_step_eq u v hM_pos] at hle
    exact hle.trans_lt hstep_lt
  choose w₀ δ_k ρ_k z_rt_k g_k hδ_k hρ_k hexp_k hdisj_k hcont_k hmaps_k hright_k hleft_k hgc_k hgd_k hpd_k
    using fun k : Fin M => hchart_k k.1 (Finset.mem_range.mpr k.2)
  let δ_min : ℝ := (Finset.univ.image δ_k).min'
    ⟨δ_k ⟨0, hM_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hδ_min_pos : 0 < δ_min :=
    (Finset.lt_min'_iff _ _).mpr fun x hx => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact hδ_k k
  have hδ_min_le : ∀ k : Fin M, δ_min ≤ δ_k k := fun k =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  let r₀ : ℝ := (1 + δ_min / 4) ^ (1 / (n : ℝ))
  have hr₀_gt1 : 1 < r₀ := by
    dsimp [r₀]; exact Real.one_lt_rpow (by linarith) (by positivity)
  have hr₀_pow : r₀ ^ n - 1 = δ_min / 4 := by
    dsimp [r₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      (by field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)] : (1 / (n : ℝ)) * (n : ℝ) = 1),
      Real.rpow_one]
    ring
  have hball_r : ∀ (k : Fin M) {r : ℝ} (hr1 : 1 ≤ r) (hrr₀ : r ≤ r₀)
      {t : ℝ} (ht : t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))),
      (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.closedBall (w₀ k) (3 * δ_k k / 4) := by
    intro k r hr1 hrr₀ t ht
    have h1 := hexp_k k t ht
    rw [Metric.mem_ball, dist_eq_norm] at h1
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) - w₀ k =
        ((r : ℂ) ^ n - 1) * Complex.exp ((t : ℂ) * Complex.I) +
          (Complex.exp ((t : ℂ) * Complex.I) - w₀ k) := by ring
    rw [hdiff]
    calc ‖((r : ℂ) ^ n - 1) * Complex.exp ((t : ℂ) * Complex.I) +
          (Complex.exp ((t : ℂ) * Complex.I) - w₀ k)‖
        ≤ ‖((r : ℂ) ^ n - 1) * Complex.exp ((t : ℂ) * Complex.I)‖ +
            ‖Complex.exp ((t : ℂ) * Complex.I) - w₀ k‖ := norm_add_le _ _
      _ = |r ^ n - 1| + ‖Complex.exp ((t : ℂ) * Complex.I) - w₀ k‖ := by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
              show ((r : ℂ) ^ n - 1) = ((r ^ n - 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (r ^ n - 1) + δ_k k / 2 := by
            rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hr1))]
            linarith
      _ ≤ δ_min / 4 + δ_k k / 2 := by
            have : r ^ n ≤ r₀ ^ n := pow_le_pow_left₀ (by linarith) hrr₀ n
            linarith [hr₀_pow]
      _ ≤ δ_k k / 4 + δ_k k / 2 := by linarith [hδ_min_le k]
      _ = 3 * δ_k k / 4 := by ring
  have hclosed_sub : ∀ k : Fin M,
      Metric.closedBall (w₀ k) (3 * δ_k k / 4) ⊆ Metric.ball (w₀ k) (δ_k k) := fun k ζ hζ =>
    Metric.closedBall_subset_ball (by linarith [hδ_k k]) hζ
  let integrand (r : ℝ) (k : Fin M) (j : Fin n) (t : ℝ) : ℂ :=
    g_k k j ((r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I))
  let integr_deriv (r : ℝ) (k : Fin M) (j : Fin n) (t : ℝ) : ℂ :=
    (p.derivative.eval (integrand r k j t))⁻¹ *
      ((r : ℂ) ^ n * Complex.I * Complex.exp ((t : ℂ) * Complex.I))
  have hpiece_eq : ∀ {r : ℝ}, 1 ≤ r → r ≤ r₀ →
      ∫ z in G r (Ioc u v), w z ∂(μH[1] : Measure ℂ) =
        ∑ k : Fin M, ∑ j : Fin n,
          ∫ t in Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
            w (integrand r k j t) * ‖integr_deriv r k j t‖ := by
    intro r hr1 hrr₀
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hrc_ne : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hdecomp_G : G r (Ioc u v) = ⋃ k : Fin M, G r (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
      have h1 := Ioc_eq_biUnion_gridPt huv.le hM_pos
      ext z
      simp only [G, mem_iUnion]
      constructor
      · rintro ⟨t, ht, hpz⟩
        rw [h1] at ht
        simp only [mem_iUnion, Finset.mem_range, exists_prop] at ht
        obtain ⟨k, hk, htk⟩ := ht
        exact ⟨⟨k, hk⟩, t, htk, hpz⟩
      · rintro ⟨k, t, htk, hpz⟩
        refine ⟨t, ?_, hpz⟩
        rw [h1]; exact mem_biUnion (Finset.mem_range.mpr k.2) htk
    have hdisj_G : Pairwise fun k₁ k₂ : Fin M =>
        Disjoint (G r (Ioc (gridPt u v M k₁.1) (gridPt u v M (k₁.1 + 1))))
          (G r (Ioc (gridPt u v M k₂.1) (gridPt u v M (k₂.1 + 1)))) := by
      intro k₁ k₂ hk
      apply disjoint_left.mpr
      rintro z ⟨t₁, ht1, hp1⟩ ⟨t₂, ht2, hp2⟩
      have hexp_eq : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
        mul_left_cancel₀ hrc_ne (hp1.symm.trans hp2)
      have hIoc_sub : ∀ k : Fin M, Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) ⊆ Ioo u v ∪ {v} := by
        intro k t ht
        have hlt_u : u < t :=
          (gridPt_mem_Icc huv.le hM_pos k.2.le).1.trans_lt ht.1
        have hle_v : t ≤ v :=
          ht.2.trans (gridPt_mem_Icc huv.le hM_pos k.2).2
        rcases eq_or_lt_of_le hle_v with rfl | hlt_v
        · exact Or.inr rfl
        · exact Or.inl ⟨hlt_u, hlt_v⟩
      have ht1_mem : t₁ ∈ Ioc u v := by
        rw [Ioc_eq_biUnion_gridPt huv.le hM_pos]
        exact mem_biUnion (Finset.mem_range.mpr k₁.2) ht1
      have ht2_mem : t₂ ∈ Ioc u v := by
        rw [Ioc_eq_biUnion_gridPt huv.le hM_pos]
        exact mem_biUnion (Finset.mem_range.mpr k₂.2) ht2
      have ht_eq : t₁ = t₂ := by
        have hcm : circleMap 0 1 t₁ = circleMap 0 1 t₂ := by simpa [circleMap] using hexp_eq
        exact eq_of_circleMap_eq one_ne_zero (abs_lt.mpr ⟨by linarith [ht1_mem.1, ht2_mem.2],
          by linarith [ht1_mem.2, ht2_mem.1]⟩) hcm
      exact disjoint_left.mp (pairwiseDisjoint_Ioc_gridPt u v M (Fin.val_ne_iff.mpr hk)) ht1 (ht_eq ▸ ht2)
    have hk_eq : ∀ k : Fin M,
        G r (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) =
          ⋃ j : Fin n, integrand r k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) := by
      intro k
      ext z
      simp only [G, mem_iUnion, mem_image]
      constructor
      · rintro ⟨t, ht, hpz⟩
        have hsub := hclosed_sub k (hball_r k hr1 hrr₀ (Ioc_subset_Icc_self ht))
        have hpz_in : p.eval z ∈ Metric.ball (w₀ k) (δ_k k) := hpz.symm ▸ hsub
        obtain ⟨j, hj⟩ := hcont_k k z hpz_in
        refine ⟨j, t, ht, ?_⟩
        dsimp [integrand]; rw [← hpz]; exact hleft_k k j z hj hpz_in
      · rintro ⟨j, t, ht, rfl⟩
        have hsub := hclosed_sub k (hball_r k hr1 hrr₀ (Ioc_subset_Icc_self ht))
        exact ⟨t, ht, hright_k k j _ hsub⟩
    have hdisj_kj : ∀ k : Fin M, Pairwise fun j₁ j₂ : Fin n =>
        Disjoint (integrand r k j₁ '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)))
          (integrand r k j₂ '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
      intro k j₁ j₂ hj
      refine (hdisj_k k hj).mono ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact hmaps_k k j₁ (hclosed_sub k (hball_r k hr1 hrr₀ (Ioc_subset_Icc_self ht)))
      · rintro _ ⟨t, ht, rfl⟩
        exact hmaps_k k j₂ (hclosed_sub k (hball_r k hr1 hrr₀ (Ioc_subset_Icc_self ht)))
    have hcurve_props : ∀ (k : Fin M) (j : Fin n),
        InjOn (integrand r k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) ∧
        (∀ t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
          HasDerivAt (integrand r k j) (integr_deriv r k j t) t) ∧
        ContinuousOn (integr_deriv r k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
      intro k j
      refine ⟨?_, ?_, ?_⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 := hright_k k j _ (hclosed_sub k (hball_r k hr1 hrr₀ ht₁))
        have h2 := hright_k k j _ (hclosed_sub k (hball_r k hr1 hrr₀ ht₂))
        have hexp_eq : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
          mul_left_cancel₀ hrc_ne (h1.symm.trans (congrArg p.eval heq |>.trans h2))
        have ht1_uv := (Icc_subset_Icc (gridPt_mem_Icc huv.le hM_pos k.2.le).1
          (gridPt_mem_Icc huv.le hM_pos k.2).2) ht₁
        have ht2_uv := (Icc_subset_Icc (gridPt_mem_Icc huv.le hM_pos k.2.le).1
          (gridPt_mem_Icc huv.le hM_pos k.2).2) ht₂
        exact eq_of_circleMap_eq (c := 0) one_ne_zero (abs_lt.mpr ⟨by linarith [ht1_uv.1, ht2_uv.2],
          by linarith [ht1_uv.2, ht2_uv.1]⟩) (by simpa [circleMap] using hexp_eq)
      · intro t ht
        have hw_in := hclosed_sub k (hball_r k hr1 hrr₀ ht)
        have hgd' := hgd_k k j _ hw_in
        have hexp_d : HasDerivAt (fun s : ℝ => (r : ℂ) ^ n * Complex.exp ((s : ℂ) * Complex.I))
            ((r : ℂ) ^ n * (Complex.I * Complex.exp ((t : ℂ) * Complex.I))) t := by
          have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) t :=
            Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
          exact (((Complex.hasDerivAt_exp _).comp t h1).congr_deriv (by ring)).const_mul ((r : ℂ) ^ n)
        exact (hgd'.comp t hexp_d).congr_deriv (by dsimp [integr_deriv, integrand]; ring)
      · have hcont_g : ContinuousOn (integrand r k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :=
          (hgc_k k j).comp (by fun_prop) fun t ht => hclosed_sub k (hball_r k hr1 hrr₀ ht)
        have hpd_ne : ∀ t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
            p.derivative.eval (integrand r k j t) ≠ 0 := fun t ht =>
          hpd_k k j _ (hclosed_sub k (hball_r k hr1 hrr₀ ht))
        exact ((p.derivative.continuous.continuousOn.comp hcont_g (mapsTo_univ _ _)).inv₀ hpd_ne).mul
          (by fun_prop)
    have hmeas_kj : ∀ (k : Fin M) (j : Fin n),
        MeasurableSet (integrand r k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
      intro k j
      obtain ⟨hinj, hd, _⟩ := hcurve_props k j
      have hc : ContinuousOn (integrand r k j) (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :=
        fun t ht => (hd t (Ioc_subset_Icc_self ht)).continuousAt.continuousWithinAt
      exact measurableSet_Ioc.image_of_continuousOn_injOn hc (hinj.mono Ioc_subset_Icc_self)
    have hint_kj : ∀ (k : Fin M) (j : Fin n),
        IntegrableOn w (integrand r k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) (μH[1] : Measure ℂ) := by
      intro k j
      obtain ⟨hinj, hd, hc'⟩ := hcurve_props k j
      have hk_le : gridPt u v M k.1 ≤ gridPt u v M (k.1 + 1) := gridPt_le_of_le huv.le M (Nat.le_succ _)
      have hc : ContinuousOn (integrand r k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :=
        fun t ht => (hd t ht).continuousAt.continuousWithinAt
      have hK_cpt : IsCompact (integrand r k j '' Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :=
        isCompact_Icc.image_of_continuousOn hc
      obtain ⟨M_w, hMw⟩ := hK_cpt.exists_bound_of_continuousOn hw_cont.continuousOn
      have hfin : (μH[1] : Measure ℂ) (integrand r k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) < ⊤ := by
        refine (measure_mono (image_mono Ioc_subset_Icc_self)).trans_lt ?_
        rw [hausdorffMeasure_one_image_Icc_eq_integral hk_le hinj hd hc']
        exact ENNReal.ofReal_lt_top
      have : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict
          (integrand r k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      refine (integrable_const M_w).mono'
        (hw_cont.aestronglyMeasurable.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)) ?_
      rw [ae_restrict_iff' (hmeas_kj k j)]
      exact Eventually.of_forall fun z hz => hMw z (image_mono Ioc_subset_Icc_self hz)
    have hmeas_Gk : ∀ k : Fin M, MeasurableSet (G r (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)))) := by
      intro k; rw [hk_eq k]; exact MeasurableSet.iUnion fun j => hmeas_kj k j
    have hint_Gk : ∀ k : Fin M,
        IntegrableOn w (G r (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)))) (μH[1] : Measure ℂ) := by
      intro k; rw [hk_eq k, ← Set.biUnion_univ, ← Finset.coe_univ]
      exact integrableOn_finset_iUnion.mpr fun j _ => hint_kj k j
    have hcov_fin1 : (⋃ k : Fin M, G r (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)))) =
        ⋃ k ∈ (Finset.univ : Finset (Fin M)), G r (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by simp
    rw [hdecomp_G, hcov_fin1,
      MeasureTheory.integral_biUnion_finset Finset.univ (fun k _ => hmeas_Gk k)
        (fun k₁ _ k₂ _ hk => hdisj_G hk) (fun k _ => hint_Gk k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcov_fin2 : (⋃ j : Fin n, integrand r k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) =
        ⋃ j ∈ (Finset.univ : Finset (Fin n)), integrand r k j '' Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) := by simp
    rw [hk_eq k, hcov_fin2,
      MeasureTheory.integral_biUnion_finset Finset.univ (fun j _ => hmeas_kj k j)
        (fun j₁ _ j₂ _ hj => hdisj_kj k hj) (fun j _ => hint_kj k j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨hinj, hd, hc'⟩ := hcurve_props k j
    exact curve_setIntegral_eq (gridPt_le_of_le huv.le M (Nat.le_succ _)) hinj hd hc'
      measurableSet_Ioc Ioc_subset_Icc_self hw_cont.continuousOn hw_nn
  have harc_eq_G1 : arcSet p (Ioc u v) = G 1 (Ioc u v) := by
    ext z; simp [arcSet, G]
  rw [harc_eq_G1, hpiece_eq le_rfl hr₀_gt1.le]
  have hpiece_tendsto : ∀ (k : Fin M) (j : Fin n),
      Tendsto (fun r : ℝ =>
        ∫ t in Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
          w (integrand r k j t) * ‖integr_deriv r k j t‖)
        (𝓝[>] (1 : ℝ))
        (𝓝 (∫ t in Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
          w (integrand 1 k j t) * ‖integr_deriv 1 k j t‖)) := by
    intro k j
    let μ := volume.restrict (Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)))
    let K_cb := Metric.closedBall (w₀ k) (3 * δ_k k / 4)
    have hK_cpt : IsCompact K_cb := isCompact_closedBall _ _
    have hsub_ball : K_cb ⊆ Metric.ball (w₀ k) (δ_k k) := hclosed_sub k
    let φ_w (ζ : ℂ) : ℝ := w (g_k k j ζ) * ‖(p.derivative.eval (g_k k j ζ))⁻¹‖ * r₀ ^ n
    have hφ_cont : ContinuousOn φ_w K_cb := by
      have hgc := (hgc_k k j).mono hsub_ball
      have hpd_ne : ∀ ζ ∈ K_cb, p.derivative.eval (g_k k j ζ) ≠ 0 := fun ζ hζ =>
        hpd_k k j ζ (hsub_ball hζ)
      exact (((hw_cont.continuousOn.comp hgc (mapsTo_univ _ _)).mul
        ((p.derivative.continuous.continuousOn.comp hgc (mapsTo_univ _ _)).inv₀ hpd_ne).norm)).mul
        continuousOn_const
    obtain ⟨C_kj, hC_kj⟩ := hK_cpt.exists_bound_of_continuousOn hφ_cont
    have hnhds_Ioo : Ioo (1 : ℝ) r₀ ∈ 𝓝[>] (1 : ℝ) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₀_gt1))
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ => max C_kj 0) ?_ ?_ (integrableOn_const (by simp [Real.volume_Ioc])) ?_
    · filter_upwards [hnhds_Ioo] with r hr
      have hc_t : ContinuousOn (fun t : ℝ => w (integrand r k j t) * ‖integr_deriv r k j t‖)
          (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
        have hg_c : ContinuousOn (integrand r k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :=
          (hgc_k k j).comp (by fun_prop) fun t ht => hclosed_sub k (hball_r k hr.1.le hr.2.le ht)
        have hpd_ne : ∀ t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
            p.derivative.eval (integrand r k j t) ≠ 0 := fun t ht =>
          hpd_k k j _ (hclosed_sub k (hball_r k hr.1.le hr.2.le ht))
        exact (hw_cont.continuousOn.comp hg_c (mapsTo_univ _ _)).mul
          (((p.derivative.continuous.continuousOn.comp hg_c (mapsTo_univ _ _)).inv₀ hpd_ne).mul
            (by fun_prop)).norm
      exact (hc_t.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hnhds_Ioo] with r hr
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht => ?_
      have hζ := hball_r k hr.1.le hr.2.le (Ioc_subset_Icc_self ht)
      have h1 : w (integrand r k j t) * ‖integr_deriv r k j t‖ ≤
          φ_w ((r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I)) := by
        dsimp [integr_deriv, integrand, φ_w]
        rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (zero_lt_one.trans hr.1).le, Complex.norm_I, mul_one,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have hrn_le : r ^ n ≤ r₀ ^ n := pow_le_pow_left₀ (zero_lt_one.trans hr.1).le hr.2.le n
        have hnn : 0 ≤ w (g_k k j ((r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I))) *
            ‖(p.derivative.eval (g_k k j ((r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I))))⁻¹‖ :=
          mul_nonneg (hw_nn _) (norm_nonneg _)
        nlinarith
      have h2 := hC_kj _ hζ
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn _) (norm_nonneg _))]
      exact h1.trans ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h2).trans (le_max_left C_kj 0)))
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht => ?_
      have hζ1 : Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball (w₀ k) (δ_k k) :=
        hclosed_sub k (by simpa using hball_r k (r := 1) le_rfl hr₀_gt1.le (Ioc_subset_Icc_self ht))
      have hcont_g_at : ContinuousAt (g_k k j) (Complex.exp ((t : ℂ) * Complex.I)) :=
        (hgc_k k j).continuousAt (Metric.isOpen_ball.mem_nhds hζ1)
      have hlim_arg : Tendsto (fun r : ℝ => (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I))
          (𝓝[>] (1 : ℝ)) (𝓝 (Complex.exp ((t : ℂ) * Complex.I))) := by
        have h1 : ContinuousAt (fun r : ℝ => (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I)) 1 := by
          fun_prop
        simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_g : Tendsto (fun r : ℝ => integrand r k j t) (𝓝[>] (1 : ℝ)) (𝓝 (integrand 1 k j t)) := by
        simpa [integrand, Function.comp_def] using hcont_g_at.tendsto.comp hlim_arg
      have hpd_1 : p.derivative.eval (integrand 1 k j t) ≠ 0 := by
        simpa [integrand] using hpd_k k j _ hζ1
      have hlim_d : Tendsto (fun r : ℝ => integr_deriv r k j t) (𝓝[>] (1 : ℝ)) (𝓝 (integr_deriv 1 k j t)) := by
        have h1 : Tendsto (fun r : ℝ => (p.derivative.eval (integrand r k j t))⁻¹)
            (𝓝[>] (1 : ℝ)) (𝓝 (p.derivative.eval (integrand 1 k j t))⁻¹) :=
          ((p.derivative.continuous.continuousAt.tendsto.comp hlim_g).inv₀ hpd_1)
        have h2 : Tendsto (fun r : ℝ => (r : ℂ) ^ n * Complex.I * Complex.exp ((t : ℂ) * Complex.I))
            (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℂ) ^ n * Complex.I * Complex.exp ((t : ℂ) * Complex.I))) := by
          have hc : ContinuousAt (fun r : ℝ => (r : ℂ) ^ n * Complex.I * Complex.exp ((t : ℂ) * Complex.I)) 1 := by
            fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        exact h1.mul h2
      exact ((hw_cont.continuousAt.tendsto.comp hlim_g).mul hlim_d.norm)
  have htot_tendsto : Tendsto (fun r : ℝ => ∑ k : Fin M, ∑ j : Fin n,
        ∫ t in Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
          w (integrand r k j t) * ‖integr_deriv r k j t‖)
      (𝓝[>] (1 : ℝ))
      (𝓝 (∑ k : Fin M, ∑ j : Fin n,
        ∫ t in Ioc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
          w (integrand 1 k j t) * ‖integr_deriv 1 k j t‖)) :=
    tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun j _ => hpiece_tendsto k j
  refine htot_tendsto.congr' ?_
  filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₀_gt1))] with r hr
  exact (hpiece_eq hr.1.le hr.2.le).symm

lemma continuousOn_intervalIntegral_two_pi {E : Type*} [PseudoMetricSpace E]
    {F : ℝ → E → ℝ} {K : Set E} (hK : IsCompact K)
    (hF : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc (0 : ℝ) (2 * Real.pi) ×ˢ K)) :
    ContinuousOn (fun z => ∫ t in (0 : ℝ)..(2 * Real.pi), F t z) K := by
  rw [Metric.continuousOn_iff]
  intro z₀ hz₀ ε hε
  have hunif := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (2 * (2 * Real.pi))) (by positivity)
  refine ⟨δ, hδ_pos, fun z hz hdist => ?_⟩
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖F t z - F t z₀‖ ≤ ε / (2 * (2 * Real.pi)) := by
    intro t ht
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at ht
    have hpd : dist (t, z) (t, z₀) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]; exact hdist
    exact (hδ (t, z) ⟨Ioc_subset_Icc_self ht, hz⟩ (t, z₀) ⟨Ioc_subset_Icc_self ht, hz₀⟩ hpd).le
  have hcz : ContinuousOn (fun t => F t z) (Icc 0 (2 * Real.pi)) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, hz⟩)
  have hcz0 : ContinuousOn (fun t => F t z₀) (Icc 0 (2 * Real.pi)) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, hz₀⟩)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hcz.intervalIntegrable_of_Icc Real.two_pi_pos.le)
    (hcz0.intervalIntegrable_of_Icc Real.two_pi_pos.le)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg Real.two_pi_pos.le] at hle
  calc |∫ t in (0 : ℝ)..(2 * Real.pi), F t z - F t z₀|
      ≤ ε / (2 * (2 * Real.pi)) * (2 * Real.pi) := hle
    _ = ε / 2 := by field_simp [Real.two_pi_pos.ne']
    _ < ε := half_lt_self hε

lemma coeff_comp_C_mul_X (p : ℂ[X]) (σ : ℂ) (m : ℕ) :
    (p.comp (C σ * X)).coeff m = p.coeff m * σ ^ m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp, coeff_add, hp, hq, add_mul]
  | monomial d a =>
    simp only [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    simp only [coeff_C_mul_X_pow]
    by_cases h : m = d <;> simp [h]

lemma norm_mobius_circle_eq {κ r : ℝ} (hκ : 1 < κ) (hr0 : 0 < r) (hrκ : r * κ < 1)
    {β w : ℂ} (hβ : ‖β‖ = r) (hw : ‖w‖ = κ) :
    let u := starRingEnd ℂ β
    let c_R : ℂ := (((κ ^ 2 - 1) / (1 - r ^ 2 * κ ^ 2) : ℝ) : ℂ) * u
    let ρ_R : ℝ := κ * (1 - r ^ 2) / (1 - r ^ 2 * κ ^ 2)
    1 - β * w ≠ 0 ∧ ‖(w - u) / (1 - β * w) - c_R‖ = ρ_R := by
  intro u c_R ρ_R
  have hprod : ‖β * w‖ = r * κ := by rw [norm_mul, hβ, hw]
  have hden_ne : 1 - β * w ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) = β * w := sub_eq_zero.mp h0
    have hn : ‖(1 : ℂ)‖ = r * κ := by rw [h1, hprod]
    rw [norm_one] at hn; linarith
  refine ⟨hden_ne, ?_⟩
  have h1rk_pos : 0 < 1 - r ^ 2 * κ ^ 2 := by
    nlinarith [mul_pos hr0 (zero_lt_one.trans hκ)]
  have h1rk_ne : (1 - r ^ 2 * κ ^ 2 : ℝ) ≠ 0 := h1rk_pos.ne'
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hrκ, hκ]
  have hbu : β * u = ((r ^ 2 : ℝ) : ℂ) := by
    dsimp only [u]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hβ]
  have hid : (w - u) / (1 - β * w) - c_R =
      (((1 - r ^ 2) / (1 - r ^ 2 * κ ^ 2) : ℝ) : ℂ) * ((w - ((κ ^ 2 : ℝ) : ℂ) * u) / (1 - β * w)) := by
    rw [mul_div_assoc', eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]
    dsimp only [c_R]
    have hden_c : (1 - (r : ℂ) ^ 2 * (κ : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast Complex.ofReal_ne_zero.mpr h1rk_ne
    have hden_c' : (1 - (κ : ℂ) ^ 2 * (r : ℂ) ^ 2) ≠ 0 := by convert hden_c using 1; ring
    calc (w - u) - (((κ ^ 2 - 1 : ℝ) / (1 - r ^ 2 * κ ^ 2) : ℝ) : ℂ) * u * (1 - β * w)
        = (((1 - (r : ℂ) ^ 2 * (κ : ℂ) ^ 2) * (w - u) -
            ((κ : ℂ) ^ 2 - 1) * u * (1 - β * w)) / (1 - (r : ℂ) ^ 2 * (κ : ℂ) ^ 2)) := by
            push_cast; field_simp [hden_c, hden_c']
      _ = (((1 - (r : ℂ) ^ 2) * (w - (κ : ℂ) ^ 2 * u)) / (1 - (r : ℂ) ^ 2 * (κ : ℂ) ^ 2)) := by
            congr 1
            calc (1 - (r : ℂ) ^ 2 * (κ : ℂ) ^ 2) * (w - u) - ((κ : ℂ) ^ 2 - 1) * u * (1 - β * w)
                = (1 - (r : ℂ) ^ 2 * (κ : ℂ) ^ 2) * (w - u) - ((κ : ℂ) ^ 2 - 1) * u +
                    ((κ : ℂ) ^ 2 - 1) * w * (β * u) := by ring
              _ = (1 - (r : ℂ) ^ 2 * (κ : ℂ) ^ 2) * (w - u) - ((κ : ℂ) ^ 2 - 1) * u +
                    ((κ : ℂ) ^ 2 - 1) * w * ((r : ℂ) ^ 2) := by rw [hbu]; push_cast; rfl
              _ = (1 - (r : ℂ) ^ 2) * (w - (κ : ℂ) ^ 2 * u) := by ring
      _ = (((1 - r ^ 2) / (1 - r ^ 2 * κ ^ 2) : ℝ) : ℂ) * (w - ((κ ^ 2 : ℝ) : ℂ) * u) := by
            push_cast; ring
  have hnorm_rat : ‖(w - ((κ ^ 2 : ℝ) : ℂ) * u) / (1 - β * w)‖ = κ := by
    rw [norm_div, div_eq_iff (norm_ne_zero_iff.mpr hden_ne), ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
      mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hw_sq : w.re ^ 2 + w.im ^ 2 = κ ^ 2 := by
      have h := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply, hw, ← sq, ← sq] at h
      exact h
    have hβ_sq : β.re ^ 2 + β.im ^ 2 = r ^ 2 := by
      have h := Complex.normSq_eq_norm_sq β
      rw [Complex.normSq_apply, hβ, ← sq, ← sq] at h
      exact h
    dsimp only [u]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    calc (w.re - (κ ^ 2 * β.re - 0 * -β.im)) * (w.re - (κ ^ 2 * β.re - 0 * -β.im)) +
          (w.im - (κ ^ 2 * -β.im + 0 * β.re)) * (w.im - (κ ^ 2 * -β.im + 0 * β.re))
        = (w.re ^ 2 + w.im ^ 2) + κ ^ 4 * (β.re ^ 2 + β.im ^ 2) - 2 * κ ^ 2 * (β.re * w.re - β.im * w.im) := by ring
      _ = κ ^ 2 + κ ^ 4 * r ^ 2 - 2 * κ ^ 2 * (β.re * w.re - β.im * w.im) := by rw [hw_sq, hβ_sq]
      _ = κ ^ 2 * (1 - 2 * (β.re * w.re - β.im * w.im) + (β.re ^ 2 + β.im ^ 2) * (w.re ^ 2 + w.im ^ 2)) := by
            rw [hw_sq, hβ_sq]; ring
      _ = κ ^ 2 * ((1 - (β.re * w.re - β.im * w.im)) * (1 - (β.re * w.re - β.im * w.im)) +
            (0 - (β.re * w.im + β.im * w.re)) * (0 - (β.re * w.im + β.im * w.re))) := by ring
  rw [hid, norm_mul, hnorm_rat, Complex.norm_real, Real.norm_of_nonneg (div_nonneg h1r2_pos.le h1rk_pos.le)]
  dsimp only [ρ_R]; ring

private lemma poly_sub_C_monic_natDegree {P : ℂ[X]} {n : ℕ} (hn : 0 < n)
    (hPm : P.Monic) (hPd : P.natDegree = n) (c : ℂ) :
    (P - C c).Monic ∧ (P - C c).natDegree = n := by
  have hlt : (C c).degree < P.degree := by
    rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPd]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hn)
  have hm : (P - C c).Monic := hPm.sub_of_left hlt
  have h1 : (P - C c).degree = P.degree := by
    rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt]
    rw [degree_neg, Polynomial.degree_eq_natDegree hPm.ne_zero, hPd]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hn)
  exact ⟨hm, by rw [natDegree_sub_C, hPd]⟩

private lemma rescaledPoly_sub_C_coeff_eq {P : ℂ[X]} {n m : ℕ} (hn : 0 < n) (hm : m < n)
    (hPm : P.Monic) (hPd : P.natDegree = n) {σ : ℝ} (hσ : 0 < σ) (c : ℂ) :
    (rescaledPoly (P - C c) σ).coeff m = (P.coeff m - (if m = 0 then c else 0)) * ((σ⁻¹ ^ (n - m) : ℝ) : ℂ) := by
  have hnd := (poly_sub_C_monic_natDegree hn hPm hPd c).2
  dsimp only [rescaledPoly]; rw [hnd, coeff_C_mul, coeff_comp_C_mul_X, coeff_sub, coeff_C]
  have hpow_c : ((σ : ℂ)⁻¹ ^ n) * ((σ : ℂ) ^ m) = ((σ⁻¹ ^ (n - m) : ℝ) : ℂ) := by
    push_cast
    have hpow_m : (σ : ℂ) ^ n = (σ : ℂ) ^ (n - m) * (σ : ℂ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm.le]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    rw [inv_pow, inv_pow, hpow_m]
    field_simp [hσc]
  calc ((σ : ℂ)⁻¹ ^ n) * ((P.coeff m - (if m = 0 then c else 0)) * (σ : ℂ) ^ m)
      = (P.coeff m - (if m = 0 then c else 0)) * (((σ : ℂ)⁻¹ ^ n) * (σ : ℂ) ^ m) := by ring
    _ = (P.coeff m - (if m = 0 then c else 0)) * ((σ⁻¹ ^ (n - m) : ℝ) : ℂ) := by rw [hpow_c]

private lemma hausdorffMeasure_level_sub_eq_smul {P : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hPm : P.Monic) (hPd : P.natDegree = n) {σ : ℝ} (hσ : 1 ≤ σ) (c : ℂ) :
    {y : ℂ | ‖P.eval y - c‖ = σ ^ n} = (σ : ℂ) • Erdos114.lemniscate (rescaledPoly (P - C c) σ) ∧
    (μH[1] : Measure ℂ) {y : ℂ | ‖P.eval y - c‖ = σ ^ n} =
      ENNReal.ofReal σ * Erdos114.lemniscateLength (rescaledPoly (P - C c) σ) := by
  have hσ_pos : 0 < σ := zero_lt_one.trans_le hσ
  have ⟨hcm, hcd⟩ := poly_sub_C_monic_natDegree hn hPm hPd c
  have hres := rescaledPoly_props hn hcm hcd hσ
  have heq : {y : ℂ | ‖P.eval y - c‖ = σ ^ n} = (σ : ℂ) • Erdos114.lemniscate (rescaledPoly (P - C c) σ) := by
    ext y; rw [Set.mem_smul_set]; constructor
    · intro hy; refine ⟨(σ : ℂ)⁻¹ * y, ?_, by simp [smul_eq_mul, Complex.ofReal_ne_zero.mpr hσ_pos.ne']⟩
      change ‖(rescaledPoly (P - C c) σ).eval ((σ : ℂ)⁻¹ * y)‖ = 1
      have he := hres.2.2.1 ((σ : ℂ)⁻¹ * y)
      rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'), eval_sub, eval_C] at he
      rw [mem_setOf_eq] at hy
      rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le] at hy
      exact mul_left_cancel₀ (pow_pos hσ_pos n).ne' (hy.trans (mul_one _).symm)
    · rintro ⟨w, hw, rfl⟩; rw [mem_setOf_eq]
      have he := hres.2.2.1 w; rw [eval_sub, eval_C] at he
      change ‖(rescaledPoly (P - C c) σ).eval w‖ = 1 at hw
      simp only [smul_eq_mul]
      rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le, hw, mul_one]
  refine ⟨heq, ?_⟩
  rw [heq, MeasureTheory.Measure.hausdorffMeasure_smul₀ zero_le_one (Complex.ofReal_ne_zero.mpr hσ_pos.ne')]
  simp only [ENNReal.smul_def, smul_eq_mul, NNReal.rpow_one, ENNReal.rpow_one, Complex.nnnorm_real,
    Real.nnnorm_of_nonneg hσ_pos.le, ENNReal.ofReal_eq_coe_nnreal hσ_pos.le, Erdos114.lemniscateLength]

private lemma hausdorffMeasure_one_image_Ico_eq_integral {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hinj : InjOn γ (Icc a b)) (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Ico a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  rw [← hausdorffMeasure_one_image_Icc_eq_integral hab hinj hderiv hcont]
  refine le_antisymm (measure_mono (image_mono Ico_subset_Icc_self)) ?_
  have hsub : γ '' Icc a b ⊆ (γ '' Ico a b) ∪ {γ b} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨t, ⟨ht.1, hlt⟩, rfl⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq
    (by rw [hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton _), add_zero]))

private lemma mobius_P_unif_cover {n : ℕ} (hn1 : 1 ≤ n) (P : ℝ → ℂ[X])
    (hP_md : ∀ t : ℝ, (P t).Monic ∧ (P t).natDegree = n)
    (hP_coeff_cont : ∀ m : ℕ, Continuous (fun t : ℝ => (P t).coeff m))
    {ρ_r ε : ℝ} (hρr_pos : 0 < ρ_r) (hε : 0 < ε) :
    ∃ δ_unif > 0, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ m < n, ‖q.coeff m - (P t).coeff m‖ < δ_unif) →
      |(Erdos114.lemniscateLength q).toReal - (Erdos114.lemniscateLength (P t)).toReal| < ρ_r * (ε / 4) := by
  have hn0 : 0 < n := by omega
  have hδ_t : ∀ t : ℝ, ∃ δ > 0, ∀ q : ℂ[X], q.Monic → q.natDegree = n → (∀ m < n, ‖q.coeff m - (P t).coeff m‖ < δ) →
      |(Erdos114.lemniscateLength q).toReal - (Erdos114.lemniscateLength (P t)).toReal| < ρ_r * (ε / 8) :=
    fun t => lemniscateLength_continuous_of_monic hn1 (hP_md t).1 (hP_md t).2 (by positivity : 0 < ρ_r * (ε / 8))
  have hη_t : ∀ t : Icc (0 : ℝ) (2 * Real.pi), ∃ η > 0, ∃ δ_h > 0,
      (∀ τ ∈ Metric.ball t.1 η, ∀ m < n, ‖(P τ).coeff m - (P t.1).coeff m‖ < δ_h / 2) ∧
      (∀ q : ℂ[X], q.Monic → q.natDegree = n → (∀ m < n, ‖q.coeff m - (P t.1).coeff m‖ < δ_h) →
        |(Erdos114.lemniscateLength q).toReal - (Erdos114.lemniscateLength (P t.1)).toReal| < ρ_r * (ε / 8)) := fun t => by
    obtain ⟨δ_h, hδh_pos, hδh⟩ := hδ_t t.1
    choose η_m hηm_pos hηm using fun m : Fin n => Metric.continuousAt_iff.mp (hP_coeff_cont m.1).continuousAt (δ_h / 2) (half_pos hδh_pos)
    let η : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ η_m
    refine ⟨η, (Finset.lt_inf'_iff _).mpr (fun m _ => hηm_pos m), δ_h, hδh_pos,
      fun τ hτ m hm => by
        have hm_lt := hηm ⟨m, hm⟩ ((Metric.mem_ball.mp hτ).trans_le (Finset.inf'_le η_m (Finset.mem_univ (⟨m, hm⟩ : Fin n))))
        simpa [Complex.dist_eq] using hm_lt, hδh⟩
  obtain ⟨α, hα_pos, hα_cov⟩ := lebesgue_number_lemma_of_metric isCompact_Icc (fun (t : Icc (0 : ℝ) (2 * Real.pi)) => Metric.isOpen_ball (x := t.1) (ε := (hη_t t).choose))
    (fun t ht => mem_iUnion.mpr ⟨(⟨t, ht⟩ : Icc (0 : ℝ) (2 * Real.pi)), Metric.mem_ball_self (hη_t ⟨t, ht⟩).choose_spec.1⟩)
  let N_cov : ℕ := Nat.ceil ((2 * Real.pi) / α) + 1; have hN_pos : 0 < N_cov := Nat.succ_pos _
  choose t_cov htcov_sub using fun k : Fin N_cov => hα_cov (gridPt 0 (2 * Real.pi) N_cov k)
    (gridPt_mem_Icc Real.two_pi_pos.le hN_pos k.2.le)
  let δ_cov : Fin N_cov → ℝ := fun k => (hη_t (t_cov k)).choose_spec.2.choose
  refine ⟨(Finset.univ : Finset (Fin N_cov)).inf' ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ δ_cov / 2,
    half_pos ((Finset.lt_inf'_iff _).mpr fun k _ => (hη_t (t_cov k)).choose_spec.2.choose_spec.1), fun t ht q hqm hqd hq_bd => ?_⟩
  have hstep : (2 * Real.pi - 0) / (N_cov : ℝ) < α := by
    rw [sub_zero]
    exact (div_lt_comm₀ (Nat.cast_pos.mpr hN_pos) hα_pos).mpr
      (by have := Nat.le_ceil ((2 * Real.pi) / α); dsimp [N_cov]; push_cast; linarith)
  have hex_k : ∃ k : Fin N_cov, t ∈ Icc (gridPt 0 (2 * Real.pi) N_cov k.1) (gridPt 0 (2 * Real.pi) N_cov (k.1 + 1)) := by
    let S_idx : Finset ℕ := (Finset.range N_cov).filter fun j => gridPt 0 (2 * Real.pi) N_cov j ≤ t
    have h0_mem : 0 ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN_pos, by rw [gridPt_zero]; exact ht.1⟩
    let k0 : ℕ := S_idx.max' ⟨0, h0_mem⟩; have hk0_mem := Finset.mem_filter.mp (S_idx.max'_mem ⟨0, h0_mem⟩)
    have hk0_lt : k0 < N_cov := Finset.mem_range.mp hk0_mem.1
    refine ⟨⟨k0, hk0_lt⟩, hk0_mem.2, ?_⟩
    by_cases htop : k0 + 1 = N_cov
    · rw [htop, gridPt_self 0 (2 * Real.pi) hN_pos]; exact ht.2
    · by_contra! hgt; exact absurd (Finset.le_max' S_idx (k0 + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt.le⟩)) (by omega)
  obtain ⟨k, hk_icc⟩ := hex_k
  have ht_ball := htcov_sub k (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk_icc.1)]
    exact ((sub_le_sub_right hk_icc.2 _).trans_eq (gridPt_step_eq 0 (2 * Real.pi) hN_pos)).trans_lt (by simpa using hstep))
  obtain ⟨hδ_pos_k, hP_half, hq_ball⟩ := (hη_t (t_cov k)).choose_spec.2.choose_spec
  have h1 := hq_ball (P t) (hP_md t).1 (hP_md t).2 (fun m hm => (hP_half t ht_ball m hm).trans (half_lt_self hδ_pos_k))
  have h2 := hq_ball q hqm hqd fun m hm => by
    calc ‖q.coeff m - (P (t_cov k).1).coeff m‖
        ≤ ‖q.coeff m - (P t).coeff m‖ + ‖(P t).coeff m - (P (t_cov k).1).coeff m‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ_cov k / 2 + δ_cov k / 2 := add_lt_add
          ((hq_bd m hm).trans_le (div_le_div_of_nonneg_right (Finset.inf'_le δ_cov (Finset.mem_univ k)) (by norm_num))) (hP_half t ht_ball m hm)
      _ = δ_cov k := by ring
  have htri := abs_sub_le (Erdos114.lemniscateLength q).toReal (Erdos114.lemniscateLength (P (t_cov k).1)).toReal
    (Erdos114.lemniscateLength (P t)).toReal
  rw [abs_sub_comm (Erdos114.lemniscateLength (P (t_cov k).1)).toReal] at htri
  linarith

private lemma mobius_inner_arc_bound {n : ℕ} (hn1 : 1 ≤ n) (Q P_t : ℂ[X])
    (hPm : P_t.Monic) (hPd : P_t.natDegree = n)
    {r s R ρ_r ρ_R ρ_R_root ε M_L' δ_ρ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hR_gt1 : 1 < R) (hκ_gt1 : 1 < R ^ n) (hκ_lt_s : R ^ n < s) (hrκ : r * R ^ n < 1)
    (hρr_pos : 0 < ρ_r) (hρR_gt1 : 1 < ρ_R)
    (hρ_R_def : ρ_R = R ^ n * (1 - r ^ 2) / (1 - r ^ 2 * (R ^ n) ^ 2))
    (hρR_root_eq : ρ_R_root = ρ_R ^ (1 / (n : ℝ)))
    (hρ_close : ρ_R_root - 1 < δ_ρ) (hM_L'_pos : 0 < M_L')
    (hδρ_def : δ_ρ = (ρ_r * (ε / 4)) / (M_L' + ρ_r * (ε / 4) + 1)) (hPt_ub : (Erdos114.lemniscateLength P_t).toReal ≤ M_L')
    (hε : 0 < ε) (β_t c_R : ℂ) (hβ_norm : ‖β_t‖ = r)
    (hc_R_def : c_R = ((((R ^ n) ^ 2 - 1) / (1 - r ^ 2 * (R ^ n) ^ 2) : ℝ) : ℂ) * starRingEnd ℂ β_t)
    (φ_Q Φ_t : ℂ → ℂ)
    (hφQ_an : ∀ w, 1 < ‖w‖ → AnalyticAt ℂ φ_Q w) (hφQ_bij : Set.BijOn φ_Q {w | 1 < ‖w‖} {z | 1 < ‖Q.eval z‖})
    (hφQ_eval : ∀ w, 1 < ‖w‖ → Q.eval (φ_Q w) = w ^ n)
    (hΦ_inj : InjOn Φ_t {z : ℂ | ‖Q.eval z‖ < s})
    (hΦ_eval : ∀ z : ℂ, ‖Q.eval z‖ < s → P_t.eval ((ρ_r : ℂ) * Φ_t z) = (Q.eval z - starRingEnd ℂ β_t) / (1 - β_t * Q.eval z))
    (hΦ_diff : ∀ z ∈ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}, DifferentiableAt ℂ Φ_t z)
    (hΦ'_cont : ContinuousOn (fun θ => deriv Φ_t (φ_Q (circleMap 0 R θ))) univ)
    (hP_tilde_close : |(Erdos114.lemniscateLength (rescaledPoly (P_t - C c_R) ρ_R_root)).toReal - (Erdos114.lemniscateLength P_t).toReal| < ρ_r * (ε / 4)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv Φ_t (φ_Q (circleMap 0 R θ))‖ * (R * ‖deriv φ_Q (circleMap 0 R θ)‖) ≤
      ρ_r⁻¹ * (Erdos114.lemniscateLength P_t).toReal + ε / 2 := by
  have hn0 : 0 < n := by omega
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  have hρR_pos : 0 < ρ_R := zero_lt_one.trans hρR_gt1
  have hρR_root_gt1 : 1 < ρ_R_root := hρR_root_eq ▸ Real.one_lt_rpow hρR_gt1 (by positivity)
  have hρR_root_pos : 0 < ρ_R_root := zero_lt_one.trans hρR_root_gt1
  have hρR_pow : ρ_R_root ^ n = ρ_R := by
    rw [hρR_root_eq, ← Real.rpow_natCast, ← Real.rpow_mul hρR_pos.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'), Real.rpow_one]
  let γ : ℝ → ℂ := fun θ => (ρ_r : ℂ) * Φ_t (φ_Q (circleMap 0 R θ))
  let γ' : ℝ → ℂ := fun θ => (ρ_r : ℂ) * deriv Φ_t (φ_Q (circleMap 0 R θ)) * deriv φ_Q (circleMap 0 R θ) * (circleMap 0 R θ * Complex.I)
  have hcm_gt1 : ∀ θ : ℝ, 1 < ‖circleMap 0 R θ‖ := fun θ => by simpa [circleMap_zero, abs_of_pos hR_pos] using hR_gt1
  have hφ_Uext : ∀ θ : ℝ, 1 < ‖Q.eval (φ_Q (circleMap 0 R θ))‖ ∧ ‖Q.eval (φ_Q (circleMap 0 R θ))‖ < s := fun θ => by
    rw [hφQ_eval _ (hcm_gt1 θ), norm_pow, circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact ⟨hκ_gt1, hκ_lt_s⟩
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (γ' θ) θ := fun θ => by
    have hcm_d : HasDerivAt (circleMap 0 R) (circleMap 0 R θ * Complex.I) θ :=
      (hasDerivAt_circleMap 0 R θ).congr_deriv (by simp [deriv_circleMap, circleMap])
    have hcomp_c := (hΦ_diff _ (hφ_Uext θ)).hasDerivAt.comp (circleMap 0 R θ) (hφQ_an (circleMap 0 R θ) (hcm_gt1 θ)).differentiableAt.hasDerivAt
    exact ((hcomp_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hcm_d).const_mul (ρ_r : ℂ) |>.congr_deriv (by
      dsimp [γ, γ']
      ring)
  have hc_cm : Continuous (fun θ : ℝ => circleMap 0 R θ) :=
    continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have hγ'_cont : Continuous γ' :=
    ((continuous_const.mul (continuousOn_univ.mp hΦ'_cont)).mul
      (continuous_iff_continuousAt.mpr fun θ => (hφQ_an (circleMap 0 R θ) (hcm_gt1 θ)).deriv.continuousAt.comp hc_cm.continuousAt)).mul
      (hc_cm.mul continuous_const)
  have hγ_inj : ∀ S : Set ℝ, (∀ θ₁ ∈ S, ∀ θ₂ ∈ S, |θ₁ - θ₂| < 2 * Real.pi) → InjOn γ S := fun S hS θ₁ hθ₁ θ₂ hθ₂ heq =>
    eq_of_circleMap_eq hR_pos.ne' (hS θ₁ hθ₁ θ₂ hθ₂)
      (hφQ_bij.injOn (hcm_gt1 θ₁) (hcm_gt1 θ₂) (hΦ_inj (hφ_Uext θ₁).2 (hφ_Uext θ₂).2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρr_pos.ne') heq)))
  have hγ_inj_half : ∀ a b : ℝ, b - a < 2 * Real.pi → InjOn γ (Icc a b) := fun a b hba =>
    hγ_inj _ fun θ₁ h1 θ₂ h2 => abs_lt.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hγ_inj_Ico : InjOn γ (Ico 0 (2 * Real.pi)) :=
    hγ_inj _ fun θ₁ h1 θ₂ h2 => abs_lt.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hnorm_γ' : ∀ θ : ℝ, ‖γ' θ‖ = ρ_r * (‖deriv Φ_t (φ_Q (circleMap 0 R θ))‖ * (R * ‖deriv φ_Q (circleMap 0 R θ)‖)) := fun θ => by
    dsimp [γ']; rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρr_pos.le, norm_mul, Complex.norm_I, mul_one,
      circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]; ring
  have hm1 := hausdorffMeasure_one_image_Ico_eq_integral Real.pi_pos.le (hγ_inj_half 0 Real.pi (by linarith [Real.pi_pos])) (fun θ _ => hγ_deriv θ) hγ'_cont.continuousOn
  have hm2 := hausdorffMeasure_one_image_Ico_eq_integral (by linarith [Real.pi_pos]) (hγ_inj_half Real.pi (2 * Real.pi) (by linarith [Real.pi_pos])) (fun θ _ => hγ_deriv θ) hγ'_cont.continuousOn
  have hdisj : Disjoint (γ '' Ico 0 Real.pi) (γ '' Ico Real.pi (2 * Real.pi)) := Set.disjoint_iff.mpr fun y ⟨⟨θ₁, h1, hy1⟩, ⟨θ₂, h2, hy2⟩⟩ => by
    subst hy1
    linarith [h1.2, h2.1, hγ_inj_Ico ⟨h1.1, h1.2.trans (by linarith [Real.pi_pos])⟩ ⟨Real.pi_pos.le.trans h2.1, h2.2⟩ hy2.symm]
  have hmeas2 : MeasurableSet (γ '' Ico Real.pi (2 * Real.pi)) := by
    have heq_s : γ '' Ico Real.pi (2 * Real.pi) = (γ '' Icc Real.pi (2 * Real.pi)) \ {γ (2 * Real.pi)} := by
      ext y; simp only [mem_image, mem_Ico, mem_diff, mem_Icc, mem_singleton_iff]; constructor
      · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨θ, ⟨h1, h2.le⟩, rfl⟩, fun heq => by linarith [hγ_inj_half Real.pi (2 * Real.pi) (by linarith [Real.pi_pos]) ⟨h1, h2.le⟩ (right_mem_Icc.mpr (by linarith [Real.pi_pos])) heq]⟩
      · rintro ⟨⟨θ, ⟨h1, h2⟩, rfl⟩, hne⟩; exact ⟨θ, ⟨h1, lt_of_le_of_ne h2 fun heq => hne (by rw [heq])⟩, rfl⟩
    rw [heq_s]; exact (isCompact_Icc.image_of_continuousOn fun θ _ => (hγ_deriv θ).continuousAt.continuousWithinAt).isClosed.measurableSet.diff (measurableSet_singleton _)
  let target_set : Set ℂ := {y : ℂ | ‖P_t.eval y - c_R‖ = ρ_R}
  have hlen_union : ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖γ' θ‖) ≤ (μH[1] : Measure ℂ) target_set := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hγ'_cont.norm.intervalIntegrable 0 Real.pi) (hγ'_cont.norm.intervalIntegrable Real.pi (2 * Real.pi)),
      ENNReal.ofReal_add (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => norm_nonneg _) (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => norm_nonneg _),
      ← hm1, ← hm2, ← measure_union hdisj hmeas2]
    refine measure_mono ?_; rintro y (⟨θ, _, rfl⟩ | ⟨θ, _, rfl⟩) <;>
    · rw [mem_setOf_eq, hΦ_eval _ (hφ_Uext θ).2, hc_R_def, hρ_R_def]
      exact (norm_mobius_circle_eq (w := Q.eval (φ_Q (circleMap 0 R θ))) hκ_gt1 hr.1 hrκ hβ_norm (by rw [hφQ_eval _ (hcm_gt1 θ), norm_pow, circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one])).2
  let P_tilde := rescaledPoly (P_t - C c_R) ρ_R_root
  have ⟨hPc_monic, hPc_nd⟩ := poly_sub_C_monic_natDegree hn0 hPm hPd c_R
  have hPtilde_props := rescaledPoly_props hn1 hPc_monic hPc_nd hρR_root_gt1.le
  have htoReal_le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lemniscateLength_finite_of_monic hn1 hPtilde_props.1 hPtilde_props.2.1))
    (hlen_union.trans_eq (by simpa [target_set, hρR_pow] using (hausdorffMeasure_level_sub_eq_smul hn1 hPm hPd hρR_root_gt1.le c_R).2))
  rw [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => norm_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hρR_root_pos.le,
    show ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖γ' θ‖ = ρ_r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv Φ_t (φ_Q (circleMap 0 R θ))‖ * (R * ‖deriv φ_Q (circleMap 0 R θ)‖)
      from by simp_rw [hnorm_γ', intervalIntegral.integral_const_mul]] at htoReal_le
  have hPtilde_ub : (Erdos114.lemniscateLength P_tilde).toReal ≤ (Erdos114.lemniscateLength P_t).toReal + ρ_r * (ε / 4) := by linarith [abs_lt.mp hP_tilde_close]
  have hmul_ub : ρ_R_root * (Erdos114.lemniscateLength P_tilde).toReal ≤ (Erdos114.lemniscateLength P_t).toReal + ρ_r * (ε / 2) := by
    have h1 : (ρ_R_root - 1) * (Erdos114.lemniscateLength P_tilde).toReal ≤ ρ_r * (ε / 4) :=
      (mul_le_mul hρ_close.le (by linarith) ENNReal.toReal_nonneg (by rw [hδρ_def]; positivity) :
        (ρ_R_root - 1) * (Erdos114.lemniscateLength P_tilde).toReal ≤ δ_ρ * (M_L' + ρ_r * (ε / 4) + 1)).trans_eq
        (by rw [hδρ_def]; field_simp [(by positivity : M_L' + ρ_r * (ε / 4) + 1 ≠ 0)])
    nlinarith
  have hdiv_r := mul_le_mul_of_nonneg_left (htoReal_le.trans hmul_ub) (inv_nonneg.mpr hρr_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hρr_pos.ne', one_mul] at hdiv_r
  exact hdiv_r.trans_eq (by rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hρr_pos.ne', one_mul])

section WeightedBoundaryAndMain

open MeasureTheory Metric Set Filter Topology

private lemma weighted_boundary_le_liminf_nhds {q A₁ : ℂ[X]} {n : ℕ} (hn : 3 ≤ n)
    (hq_mon : q.Monic) (hq_deg : q.natDegree = n)
    (hq_crit : ∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ),
      (∫ z in {z : ℂ | ‖q.eval z‖ = 1}, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) - ε ≤
        ∫ z in {z : ℂ | ‖q.eval z‖ = r ^ n}, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) := by
  have hn_pos : 0 < n := by omega
  let S_bad := insert Real.pi (badAngles_finset q)
  have hS_bad_sub : ∀ t ∈ S_bad, t ∈ Ioo 0 (2 * Real.pi) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    · exact badAngles_finset_subset_Ioo q t ht'
  obtain ⟨N, c, hN_pos, _, hc0, hcN, hc_mono, hc_disj, hc_cov⟩ :=
    partition_Ioo_diff_finset_ab (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi) S_bad
  have hc_lt_step : ∀ s < N, c s < c (s + 1) := fun s hs =>
    hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.lt_succ_self s)
  have hc_sub_Ioo : ∀ s < N, Ioo (c s) (c (s + 1)) ⊆ Ioo 0 (2 * Real.pi) := by
    intro s hs t ht
    have h0 : c 0 ≤ c s := by
      rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hsp
      · exact le_rfl
      · exact (hc_mono ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, by omega⟩ hsp).le
    have hN : c (s + 1) ≤ c N := by
      rcases eq_or_lt_of_le (show s + 1 ≤ N by omega) with heq | hlt
      · rw [heq]
      · exact (hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, le_rfl⟩ hlt).le
    exact ⟨by linarith [hc0, ht.1], by linarith [hcN, ht.2]⟩
  have hreg_s : ∀ s < N, ∀ t ∈ Ioo (c s) (c (s + 1)),
      Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset q := by
    intro s hs t ht
    apply not_mem_critVals_of_not_mem_badAngles (hc_sub_Ioo s hs ht)
    intro hmem
    have h_empty : t ∈ Ioo (c s) (c (s + 1)) ∩ (S_bad : Set ℝ) :=
      ⟨ht, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmem)⟩
    rw [hc_disj s hs] at h_empty
    exact h_empty
  have hba_lt_2pi : ∀ s < N, c (s + 1) - c s < 2 * Real.pi := by
    intro s hs
    have h0 : c 0 ≤ c s := by
      rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hsp
      · exact le_rfl
      · exact (hc_mono ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, by omega⟩ hsp).le
    have hN : c (s + 1) ≤ c N := by
      rcases eq_or_lt_of_le (show s + 1 ≤ N by omega) with heq | hlt
      · rw [heq]
      · exact (hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, le_rfl⟩ hlt).le
    by_contra! hge
    have hcs0 : c s = 0 := by linarith [hc0, hcN]
    have hcs1 : c (s + 1) = 2 * Real.pi := by linarith [hc0, hcN]
    have hpi_in : Real.pi ∈ Ioo (c s) (c (s + 1)) ∩ (S_bad : Set ℝ) :=
      ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
    rw [hc_disj s hs] at hpi_in
    exact hpi_in
  have h_bd_fin : (μH[1] : Measure ℂ) {z : ℂ | ‖q.eval z‖ = 1} < ⊤ := by
    let F_angles : Finset ℝ := insert 0 S_bad
    let E_fin : Set ℂ := ⋃ θ ∈ F_angles, {z : ℂ | q.eval z = Complex.exp ((θ : ℂ) * Complex.I)}
    have hE_fin : E_fin.Finite :=
      F_angles.finite_toSet.biUnion fun θ _ => finite_preimage_eval q (by rw [hq_deg]; omega) _
    have hcov_bd : {z : ℂ | ‖q.eval z‖ = 1} ⊆
        (⋃ s ∈ Finset.range N, arcSet q (Ioo (c s) (c (s + 1)))) ∪ E_fin := by
      intro z hz
      obtain ⟨t, ht_ico, ht_eq⟩ := exp_mul_I_surj_circle hz
      by_cases ht_mem : t ∈ F_angles
      · exact Or.inr (mem_biUnion ht_mem ht_eq.symm)
      · have ht0 : t ≠ 0 := fun h0 => ht_mem (h0 ▸ Finset.mem_insert_self 0 S_bad)
        have ht_not_bad : t ∉ S_bad := fun hb => ht_mem (Finset.mem_insert_of_mem hb)
        have ht_diff : t ∈ Ioo 0 (2 * Real.pi) \ (S_bad : Set ℝ) :=
          ⟨⟨lt_of_le_of_ne ht_ico.1 ht0.symm, ht_ico.2⟩, ht_not_bad⟩
        rw [hc_cov] at ht_diff
        simp only [mem_iUnion, Finset.mem_range, exists_prop] at ht_diff
        obtain ⟨s, hs, hts⟩ := ht_diff
        exact Or.inl (mem_biUnion (Finset.mem_range.mpr hs) ⟨t, hts, ht_eq.symm⟩)
    refine (measure_mono hcov_bd).trans_lt ?_
    refine (measure_union_le _ _).trans_lt ?_
    rw [hausdorffMeasure_one_finite_eq_zero hE_fin, add_zero]
    refine (measure_biUnion_finset_le _ _).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr fun s hs =>
      (arcSet_Ioo_measure_le (by omega) hq_mon hq_deg (hc_lt_step s (Finset.mem_range.mp hs)).le
        (hba_lt_2pi s (Finset.mem_range.mp hs)) (hreg_s s (Finset.mem_range.mp hs))).trans_lt
        ENNReal.ofReal_lt_top
  have h_bd_cpt : IsCompact {z : ℂ | ‖q.eval z‖ = 1} := by
    let S_q := ∑ k ∈ Finset.range n, ‖q.coeff k‖
    let R_bd := 2 * S_q + 2
    have hsub : {z : ℂ | ‖q.eval z‖ = 1} ⊆ Metric.closedBall (0 : ℂ) R_bd := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hgt
      have hz1 : 1 ≤ ‖z‖ := by
        have : 2 ≤ R_bd := by dsimp [R_bd, S_q]; linarith [Finset.sum_nonneg (s := Finset.range n) fun k _ => norm_nonneg (q.coeff k)]
        linarith
      have hz_pos : 0 < ‖z‖ := by linarith
      have hdiv := monic_eval_div_pow_sub_one_le (by omega) hq_mon hq_deg hz1
      have hS_div : S_q / ‖z‖ < 1 / 2 := (div_lt_iff₀ hz_pos).mpr (by dsimp [R_bd, S_q] at hgt ⊢; linarith)
      have hlow : 1 / 2 < ‖q.eval z / z ^ n‖ := by
        have := norm_sub_norm_le 1 (q.eval z / z ^ n); rw [norm_one, norm_sub_rev] at this; linarith
      rw [norm_div, norm_pow, lt_div_iff₀ (pow_pos hz_pos n)] at hlow
      have hzn : ‖z‖ ≤ ‖z‖ ^ n := le_self_pow₀ hz1 hn_pos.ne'
      have h2 : 2 < ‖z‖ := by dsimp [R_bd, S_q] at hgt; linarith [Finset.sum_nonneg (s := Finset.range n) fun k _ => norm_nonneg (q.coeff k)]
      have h1 : 1 < ‖q.eval z‖ := by nlinarith
      change ‖q.eval z‖ = 1 at hz; linarith
    exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 R_bd)
      (isClosed_eq q.continuous.norm continuous_const) hsub
  have h_bd_int : IntegrableOn (fun z => ‖A₁.eval z‖ ^ 2) {z : ℂ | ‖q.eval z‖ = 1} (μH[1] : Measure ℂ) := by
    obtain ⟨M_bd, hM_bd⟩ := h_bd_cpt.exists_bound_of_continuousOn (A₁.continuous.norm.pow 2).continuousOn
    haveI : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict {z : ℂ | ‖q.eval z‖ = 1}) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact h_bd_fin⟩
    refine (integrable_const M_bd).mono'
      ((A₁.continuous.norm.pow 2).aestronglyMeasurable.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)) ?_
    rw [ae_restrict_iff' h_bd_cpt.isClosed.measurableSet]
    exact Eventually.of_forall fun z hz => hM_bd z hz
  let S_q : ℝ := ∑ k ∈ Finset.range n, ‖q.coeff k‖
  let R_max : ℝ := 2 * (2 * S_q + 2)
  have hR_max_pos : 0 < R_max := by
    dsimp [R_max, S_q]; linarith [Finset.sum_nonneg (s := Finset.range n) fun k _ => norm_nonneg (q.coeff k)]
  obtain ⟨M_A_raw, hM_A_raw⟩ := (isCompact_closedBall (0 : ℂ) R_max).exists_bound_of_continuousOn
    (A₁.continuous.norm.pow 2).continuousOn
  let M_A : ℝ := max M_A_raw 1
  have hM_A_pos : 0 < M_A := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM_A_bnd : ∀ {r : ℝ}, 1 ≤ r → r ≤ 2 → ∀ z : ℂ, ‖q.eval z‖ = r ^ n → ‖A₁.eval z‖ ^ 2 ≤ M_A := by
    intro r hr1 hr2 z hz
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R_max := by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hgt
      have hz1 : 1 ≤ ‖z‖ := by
        have : 2 ≤ R_max := by dsimp [R_max, S_q]; linarith [Finset.sum_nonneg (s := Finset.range n) fun k _ => norm_nonneg (q.coeff k)]
        linarith
      have hz_pos : 0 < ‖z‖ := by linarith
      have hdiv := monic_eval_div_pow_sub_one_le (by omega) hq_mon hq_deg hz1
      have hS_div : S_q / ‖z‖ < 1 / 2 := by
        rw [div_lt_iff₀ hz_pos]; dsimp [R_max, S_q] at hgt ⊢; linarith
      have hlow : 1 / 2 < ‖q.eval z / z ^ n‖ := by
        have := norm_sub_norm_le 1 (q.eval z / z ^ n); rw [norm_one, norm_sub_rev] at this; linarith
      rw [norm_div, norm_pow, lt_div_iff₀ (pow_pos hz_pos n), hz] at hlow
      have h2r : 2 * r < ‖z‖ := by
        have : 4 ≤ R_max := by dsimp [R_max, S_q]; linarith [Finset.sum_nonneg (s := Finset.range n) fun k _ => norm_nonneg (q.coeff k)]
        linarith
      have hpow_zr : (2 * r) ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ h2r (by linarith) hn_pos.ne'
      rw [mul_pow] at hpow_zr
      have h23 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      have h8 : 8 * r ^ n ≤ 2 ^ n * r ^ n := mul_le_mul_of_nonneg_right h23 (pow_nonneg (by linarith) n)
      have hrn_pos : 0 < r ^ n := pow_pos (by linarith) n
      linarith [h8, hpow_zr, hlow, hrn_pos]
    have h1 := hM_A_raw z hz_cb
    dsimp only [Pi.pow_apply] at h1
    have hnn : ‖‖A₁.eval z‖ ^ 2‖ = ‖A₁.eval z‖ ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
    rw [hnn] at h1
    exact h1.trans (le_max_left _ _)
  let d_min_s : ℝ := (Finset.range N).attach.image (fun s => c (s.1 + 1) - c s.1) |>.min'
    ⟨c 1 - c 0, Finset.mem_image.mpr ⟨⟨0, Finset.mem_range.mpr hN_pos⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hd_min_pos : 0 < d_min_s :=
    (Finset.lt_min'_iff _ _).mpr fun x hx => by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
      exact sub_pos.mpr (hc_lt_step s.1 (Finset.mem_range.mp s.2))
  let C_tail1 : ℝ := M_A * 2 * (N : ℝ) * (8 * (n : ℝ) ^ 2)
  have hC_tail1_pos : 0 < C_tail1 := by positivity
  let δ₀ : ℝ := min (d_min_s / 3) ((ε / (2 * C_tail1)) ^ n)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (pow_pos (by positivity) n)
  have hδ₀_rpow : δ₀ ^ (1 / (n : ℝ)) ≤ ε / (2 * C_tail1) := by
    have h1 : δ₀ ≤ (ε / (2 * C_tail1)) ^ n := min_le_right _ _
    have h2 := Real.rpow_le_rpow hδ₀_pos.le h1 (by positivity : 0 ≤ 1 / (n : ℝ))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel (Nat.cast_ne_zero.mpr hn_pos.ne'),
      Real.rpow_one] at h2
  let u_s (s : ℕ) : ℝ := c s + δ₀
  let v_s (s : ℕ) : ℝ := c (s + 1) - δ₀
  have huv_lt : ∀ s < N, u_s s < v_s s := fun s hs => by
    have h1 : d_min_s ≤ c (s + 1) - c s :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨s, Finset.mem_range.mpr hs⟩, Finset.mem_attach _ _, rfl⟩)
    have h2 : δ₀ ≤ d_min_s / 3 := min_le_left _ _
    dsimp [u_s, v_s]; linarith
  have hIoc_sub : ∀ s < N, Ioc (u_s s) (v_s s) ⊆ Ioo (c s) (c (s + 1)) := fun s _ t ht =>
    ⟨by dsimp [u_s] at ht; linarith [ht.1], by dsimp [v_s] at ht; linarith [ht.2]⟩
  have hIcc_sub : ∀ s < N, Icc (u_s s) (v_s s) ⊆ Ioo (c s) (c (s + 1)) := fun s _ t ht =>
    ⟨by dsimp [u_s] at ht; linarith [ht.1], by dsimp [v_s] at ht; linarith [ht.2]⟩
  let S_pts : Finset ℝ := insert 0 (S_bad ∪ (Finset.range N).image u_s)
  let E_fin1 : Set ℂ := ⋃ θ ∈ S_pts, {z : ℂ | q.eval z = Complex.exp ((θ : ℂ) * Complex.I)}
  have hE_fin1 : E_fin1.Finite := S_pts.finite_toSet.biUnion fun θ _ => finite_preimage_eval q (by rw [hq_deg]; omega) _
  let E_good1 : Set ℂ := ⋃ s ∈ Finset.range N, arcSet q (Ioc (u_s s) (v_s s))
  let E_tail1 : Set ℂ := ⋃ s ∈ Finset.range N, (arcSet q (Ioo (c s) (u_s s)) ∪ arcSet q (Ioo (v_s s) (c (s + 1))))
  have hcov_1 : {z : ℂ | ‖q.eval z‖ = 1} ⊆ E_good1 ∪ E_tail1 ∪ E_fin1 := by
    intro z hz
    obtain ⟨t, ht_ico, ht_eq⟩ := exp_mul_I_surj_circle hz
    have hpz_eq : q.eval z = Complex.exp ((t : ℂ) * Complex.I) := ht_eq.symm
    by_cases ht_pts : t ∈ S_pts
    · exact Or.inr (mem_biUnion ht_pts hpz_eq)
    · have ht0 : t ≠ 0 := fun h0 => ht_pts (h0 ▸ Finset.mem_insert_self 0 _)
      have ht_bad : t ∉ S_bad := fun hb => ht_pts (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb))
      have ht_diff : t ∈ Ioo 0 (2 * Real.pi) \ (S_bad : Set ℝ) :=
        ⟨⟨lt_of_le_of_ne ht_ico.1 ht0.symm, ht_ico.2⟩, ht_bad⟩
      rw [hc_cov] at ht_diff
      simp only [mem_iUnion, Finset.mem_range, exists_prop] at ht_diff
      obtain ⟨s, hs, hts⟩ := ht_diff
      have htu' : t ≠ u_s s := fun htu => ht_pts (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, htu.symm⟩)))
      rcases lt_trichotomy t (u_s s) with hlt_u | rfl | hgt_u
      · exact Or.inl (Or.inr (mem_biUnion (Finset.mem_range.mpr hs) (Or.inl ⟨t, ⟨hts.1, hlt_u⟩, hpz_eq⟩)))
      · exact absurd rfl htu'
      · rcases le_or_gt t (v_s s) with hle_v | hgt_v
        · exact Or.inl (Or.inl (mem_biUnion (Finset.mem_range.mpr hs) ⟨t, ⟨hgt_u, hle_v⟩, hpz_eq⟩))
        · exact Or.inl (Or.inr (mem_biUnion (Finset.mem_range.mpr hs) (Or.inr ⟨t, ⟨hgt_v, hts.2⟩, hpz_eq⟩)))
  have hE_good1_sub : E_good1 ⊆ {z : ℂ | ‖q.eval z‖ = 1} := by
    rintro z hz; simp only [E_good1, mem_iUnion, Finset.mem_range, exists_prop] at hz
    obtain ⟨s, _, t, _, hpz⟩ := hz; change ‖q.eval z‖ = 1; rw [hpz, Complex.norm_exp_ofReal_mul_I]
  have hE_tail1_sub : E_tail1 ⊆ {z : ℂ | ‖q.eval z‖ = 1} := by
    rintro z hz; simp only [E_tail1, mem_iUnion, Finset.mem_range, exists_prop] at hz
    obtain ⟨s, _, ⟨t, _, hpz⟩ | ⟨t, _, hpz⟩⟩ := hz <;>
      (change ‖q.eval z‖ = 1; rw [hpz, Complex.norm_exp_ofReal_mul_I])
  have hE_fin1_sub : E_fin1 ⊆ {z : ℂ | ‖q.eval z‖ = 1} := by
    rintro z hz; simp only [E_fin1, mem_iUnion, exists_prop] at hz
    obtain ⟨θ, _, hpz⟩ := hz; change ‖q.eval z‖ = 1; rw [hpz, Complex.norm_exp_ofReal_mul_I]
  have h1_split : {z : ℂ | ‖q.eval z‖ = 1} = (E_good1 ∪ E_tail1) ∪ E_fin1 :=
    Subset.antisymm hcov_1 (union_subset (union_subset hE_good1_sub hE_tail1_sub) hE_fin1_sub)
  have hres1_eq : (μH[1] : Measure ℂ).restrict {z : ℂ | ‖q.eval z‖ = 1} =
      (μH[1] : Measure ℂ).restrict (E_good1 ∪ E_tail1) := by
    rw [h1_split]
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, inter_union_distrib_left]
    have hnull : (μH[1] : Measure ℂ) (A ∩ E_fin1) = 0 :=
      measure_mono_null inter_subset_right (hausdorffMeasure_one_finite_eq_zero hE_fin1)
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero])) (measure_mono subset_union_left)
  have hmeas_E_good1 : MeasurableSet E_good1 :=
    Finset.measurableSet_biUnion _ fun _ _ => arcSet_measurableSet_Ioc
  have harc_ioo_meas : ∀ a b : ℝ, MeasurableSet (arcSet q (Ioo a b)) := fun a b => by
    rcases le_or_gt b a with hba | hab
    · rw [show arcSet q (Ioo a b) = ∅ by rw [Ioo_eq_empty_of_le hba]; ext z; simp [arcSet]]
      exact MeasurableSet.empty
    · have hIoo_eq : Ioo a b = ⋃ m : ℕ, Icc (a + (b - a) / ((m + 3 : ℕ) : ℝ)) (b - (b - a) / ((m + 3 : ℕ) : ℝ)) := by
        ext t; simp only [mem_Ioo, mem_iUnion, mem_Icc]; constructor
        · rintro ⟨hat, htb⟩
          let d := min (t - a) (b - t)
          have hd_pos : 0 < d := lt_min (sub_pos.mpr hat) (sub_pos.mpr htb)
          obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / d)
          refine ⟨m, ?_, ?_⟩
          · have hm3 : (b - a) / d < ((m + 3 : ℕ) : ℝ) := hm.trans (by push_cast; linarith)
            have hstep := (div_lt_comm₀ hd_pos (by positivity : (0 : ℝ) < (m + 3 : ℕ))).mp hm3
            linarith [min_le_left (t - a) (b - t)]
          · have hm3 : (b - a) / d < ((m + 3 : ℕ) : ℝ) := hm.trans (by push_cast; linarith)
            have hstep := (div_lt_comm₀ hd_pos (by positivity : (0 : ℝ) < (m + 3 : ℕ))).mp hm3
            linarith [min_le_right (t - a) (b - t)]
        · rintro ⟨m, h1, h2⟩
          have hpos : 0 < (b - a) / ((m + 3 : ℕ) : ℝ) := div_pos (sub_pos.mpr hab) (by positivity)
          exact ⟨by linarith, by linarith⟩
      have harc : arcSet q (Ioo a b) = ⋃ m : ℕ, arcSet q (Icc (a + (b - a) / ((m + 3 : ℕ) : ℝ)) (b - (b - a) / ((m + 3 : ℕ) : ℝ))) := by
        ext z; simp only [arcSet, hIoo_eq, mem_iUnion, mem_setOf_eq]
        exact ⟨fun ⟨t, ⟨i, hi⟩, hzt⟩ => ⟨i, t, hi, hzt⟩, fun ⟨i, t, hi, hzt⟩ => ⟨t, ⟨i, hi⟩, hzt⟩⟩
      rw [harc]
      exact MeasurableSet.iUnion fun m => (arcSet_isClosed isClosed_Icc isCompact_Icc.isBounded).measurableSet
  have hmeas_E_tail1 : MeasurableSet E_tail1 :=
    Finset.measurableSet_biUnion _ fun _ _ => (harc_ioo_meas _ _).union (harc_ioo_meas _ _)
  have hsplit_bd : ∫ z in {z : ℂ | ‖q.eval z‖ = 1}, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) ≤
      (∫ z in E_good1, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) +
        ∫ z in E_tail1, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) := by
    have h1 : ∫ z in {z : ℂ | ‖q.eval z‖ = 1}, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) =
        ∫ z in E_good1 ∪ (E_tail1 \ E_good1), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) := by
      rw [hres1_eq, union_diff_self]
    rw [h1, setIntegral_union disjoint_sdiff_self_right (hmeas_E_tail1.diff hmeas_E_good1)
      (h_bd_int.mono_set hE_good1_sub) ((h_bd_int.mono_set hE_tail1_sub).mono_set sdiff_subset)]
    exact add_le_add le_rfl (setIntegral_mono_set (h_bd_int.mono_set hE_tail1_sub) (Eventually.of_forall fun _ => sq_nonneg _)
      (LE.le.eventuallyLE sdiff_subset))
  have hdisj_1 : (Finset.range N : Set ℕ).PairwiseDisjoint (fun s => arcSet q (Ioc (u_s s) (v_s s))) := by
    intro s₁ hs₁ s₂ hs₂ hne
    have hs1_lt : s₁ < N := Finset.mem_range.mp (Finset.mem_coe.mp hs₁)
    have hs2_lt : s₂ < N := Finset.mem_range.mp (Finset.mem_coe.mp hs₂)
    apply disjoint_left.mpr
    rintro z ⟨t₁, ht₁, hp1⟩ ⟨t₂, ht₂, hp2⟩
    have ht1_in : t₁ ∈ Ioo 0 (2 * Real.pi) := hc_sub_Ioo s₁ hs1_lt (hIoc_sub s₁ hs1_lt ht₁)
    have ht2_in : t₂ ∈ Ioo 0 (2 * Real.pi) := hc_sub_Ioo s₂ hs2_lt (hIoc_sub s₂ hs2_lt ht₂)
    have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo (by linarith [Real.pi_pos] : 2 * Real.pi - 0 ≤ 2 * Real.pi)
      ht1_in ht2_in (hp1.symm.trans hp2)
    rcases lt_trichotomy s₁ s₂ with h12 | rfl | h21
    · have hs12 : c (s₁ + 1) ≤ c s₂ := by
        rcases eq_or_lt_of_le (show s₁ + 1 ≤ s₂ from h12) with heq | hlt
        · rw [heq]
        · exact (hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hlt).le
      have hlt1 := (hIoc_sub s₁ hs1_lt ht₁).2
      have hlt2 := (hIoc_sub s₂ hs2_lt ht₂).1
      linarith
    · exact absurd rfl hne
    · have hs21 : c (s₂ + 1) ≤ c s₁ := by
        rcases eq_or_lt_of_le (show s₂ + 1 ≤ s₁ from h21) with heq | hlt
        · rw [heq]
        · exact (hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hlt).le
      have hlt1 := (hIoc_sub s₁ hs1_lt ht₁).1
      have hlt2 := (hIoc_sub s₂ hs2_lt ht₂).2
      linarith
  have hsum_1_eq : ∫ z in E_good1, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) =
      ∑ s ∈ Finset.range N, ∫ z in arcSet q (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) :=
    MeasureTheory.integral_biUnion_finset (Finset.range N) (fun _ _ => arcSet_measurableSet_Ioc)
      hdisj_1 (fun s hs => h_bd_int.mono_set fun z hz => hE_good1_sub (mem_biUnion hs hz))
  have htail1_meas : (μH[1] : Measure ℂ) E_tail1 ≤
      ENNReal.ofReal (2 * (N : ℝ) * (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ)))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm_le : ∀ s ∈ Finset.range N,
        (μH[1] : Measure ℂ) (arcSet q (Ioo (c s) (u_s s)) ∪ arcSet q (Ioo (v_s s) (c (s + 1)))) ≤
          ENNReal.ofReal (2 * (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ)))) := by
      intro s hs
      have hlen_u : u_s s - c s = δ₀ := by dsimp [u_s]; ring
      have hlen_v : c (s + 1) - v_s s = δ₀ := by dsimp [v_s]; ring
      have hdu_lt : u_s s - c s < 2 * Real.pi := by
        linarith [hba_lt_2pi s (Finset.mem_range.mp hs), huv_lt s (Finset.mem_range.mp hs), hδ₀_pos]
      have hdv_lt : c (s + 1) - v_s s < 2 * Real.pi := by
        linarith [hba_lt_2pi s (Finset.mem_range.mp hs), huv_lt s (Finset.mem_range.mp hs), hδ₀_pos]
      have h1 : (μH[1] : Measure ℂ) (arcSet q (Ioo (c s) (u_s s))) ≤
          ENNReal.ofReal (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ))) := by
        simpa [hlen_u] using arcSet_Ioo_measure_le (by omega) hq_mon hq_deg
          (by linarith [hδ₀_pos] : c s ≤ u_s s) hdu_lt (fun t ht => hreg_s s (Finset.mem_range.mp hs) t
            ⟨ht.1, ht.2.trans (by linarith [huv_lt s (Finset.mem_range.mp hs), hδ₀_pos])⟩)
      have h2 : (μH[1] : Measure ℂ) (arcSet q (Ioo (v_s s) (c (s + 1)))) ≤
          ENNReal.ofReal (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ))) := by
        simpa [hlen_v] using arcSet_Ioo_measure_le (by omega) hq_mon hq_deg
          (by linarith [hδ₀_pos] : v_s s ≤ c (s + 1)) hdv_lt (fun t ht => hreg_s s (Finset.mem_range.mp hs) t
            ⟨by have := huv_lt s (Finset.mem_range.mp hs); dsimp [u_s, v_s] at this; linarith [ht.1, hδ₀_pos], ht.2⟩)
      refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; ring
  have htail1_int : ∫ z in E_tail1, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) ≤ ε / 2 := by
    have htail_fin : (μH[1] : Measure ℂ) E_tail1 < ⊤ := htail1_meas.trans_lt ENNReal.ofReal_lt_top
    haveI : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict E_tail1) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact htail_fin⟩
    have hle_const : ∫ z in E_tail1, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) ≤
        ∫ _ in E_tail1, M_A ∂(μH[1] : Measure ℂ) :=
      setIntegral_mono_on (h_bd_int.mono_set hE_tail1_sub) (integrableOn_const htail_fin.ne) hmeas_E_tail1
        fun z hz => hM_A_bnd le_rfl one_le_two z (by simpa using hE_tail1_sub hz)
    rw [setIntegral_const, smul_eq_mul] at hle_const
    have hreal_le : (μH[1] : Measure ℂ).real E_tail1 ≤
        2 * (N : ℝ) * (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ))) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail1_meas).trans_eq (ENNReal.toReal_ofReal (by positivity))
    have hprod_le : (μH[1] : Measure ℂ).real E_tail1 * M_A ≤
        (2 * (N : ℝ) * (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ)))) * M_A :=
      mul_le_mul_of_nonneg_right hreal_le hM_A_pos.le
    have halg : (2 * (N : ℝ) * (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ)))) * M_A =
        C_tail1 * δ₀ ^ (1 / (n : ℝ)) := by dsimp [C_tail1]; ring
    have h1 : C_tail1 * δ₀ ^ (1 / (n : ℝ)) ≤ C_tail1 * (ε / (2 * C_tail1)) :=
      mul_le_mul_of_nonneg_left hδ₀_rpow hC_tail1_pos.le
    have h2 : C_tail1 * (ε / (2 * C_tail1)) = ε / 2 := by field_simp [hC_tail1_pos.ne']
    linarith
  have hbd_sum_ub : ∫ z in {z : ℂ | ‖q.eval z‖ = 1}, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) ≤
      (∑ s ∈ Finset.range N, ∫ z in arcSet q (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) + ε / 2 := by
    linarith
  let G : ℝ → Set ℝ → Set ℂ := fun r S =>
    {z : ℂ | ∃ t ∈ S, q.eval z = (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I)}
  have hsum_tendsto : Tendsto (fun r : ℝ =>
        ∑ s ∈ Finset.range N, ∫ z in G r (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∑ s ∈ Finset.range N, ∫ z in arcSet q (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ))) := by
    refine tendsto_finset_sum _ fun s hs => ?_
    have hs_lt := Finset.mem_range.mp hs
    exact weighted_good_Ioc_tendsto hn_pos hq_mon hq_deg (huv_lt s hs_lt)
      (by linarith [hba_lt_2pi s hs_lt, hIcc_sub s hs_lt (⟨le_rfl, (huv_lt s hs_lt).le⟩),
        hIcc_sub s hs_lt (⟨(huv_lt s hs_lt).le, le_rfl⟩)] : v_s s - u_s s < 2 * Real.pi)
      (fun t ht => hreg_s s hs_lt t (hIcc_sub s hs_lt ht))
      (A₁.continuous.norm.pow 2) (fun _ => sq_nonneg _)
  have hev_close : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ),
      (∑ s ∈ Finset.range N, ∫ z in arcSet q (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) - ε / 2 ≤
        ∑ s ∈ Finset.range N, ∫ z in G r (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) := by
    have hball := (Metric.tendsto_nhds.mp hsum_tendsto (ε / 2) (half_pos hε))
    exact hball.mono fun r hr => by rw [Real.dist_eq, abs_lt] at hr; linarith
  have hev_range : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), 1 < r ∧ r ≤ 2 :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Filter.Eventually.mono (Iio_mem_nhds one_lt_two) fun _ h => h.le))
  filter_upwards [hev_range, hev_close] with r ⟨hr1, hr2⟩ hsum_r
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  let Q_r := rescaledPoly q r
  obtain ⟨hQr_mon, hQr_deg, hQr_ev, _⟩ := rescaledPoly_props (by omega) hq_mon hq_deg hr1.le
  have hQr_deriv_ne : Q_r.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : ℂ[X] => f.coeff (n - 1)) h0
    rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega,
      show Q_r.coeff n = 1 from by simpa [Polynomial.leadingCoeff, hQr_deg] using hQr_mon.leadingCoeff] at hc
    simp only [Polynomial.coeff_zero, one_mul] at hc
    have : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
    rw [this] at hc
    exact Nat.cast_ne_zero.mpr (by omega) hc
  have hQr_reg' : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset Q_r := by
    intro t hcrit
    rw [mem_critVals_finset hQr_deriv_ne] at hcrit
    obtain ⟨w₀, hdw₀, hew₀⟩ := hcrit
    have hqd_ev : q.derivative.eval ((r : ℂ) * w₀) = 0 := by
      have hd1 : HasDerivAt (fun ξ => q.eval ((r : ℂ) * ξ)) (q.derivative.eval ((r : ℂ) * w₀) * (r : ℂ)) w₀ :=
        (q.hasDerivAt ((r : ℂ) * w₀)).comp w₀ (by simpa using (hasDerivAt_id w₀).const_mul (r : ℂ))
      have hd2 : HasDerivAt (fun ξ => (r : ℂ) ^ n * Q_r.eval ξ) ((r : ℂ) ^ n * Q_r.derivative.eval w₀) w₀ :=
        (Q_r.hasDerivAt w₀).const_mul ((r : ℂ) ^ n)
      have heq := hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall hQr_ev))
      rw [hdw₀, mul_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_right (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hcrit_val := hq_crit ((r : ℂ) * w₀) hqd_ev
    rw [hQr_ev w₀, hew₀, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hcrit_val
    exact (one_lt_pow₀ hr1 hn_pos.ne').ne' hcrit_val
  have hscale_G : ∀ S : Set ℝ, G r S = (fun w : ℂ => (r : ℂ) * w) '' arcSet Q_r S := by
    intro S; ext z; constructor
    · rintro ⟨t, ht, hpz⟩
      refine ⟨(r : ℂ)⁻¹ * z, ⟨t, ht, ?_⟩, ?_⟩
      · have h1 := hQr_ev ((r : ℂ)⁻¹ * z)
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul, hpz] at h1
        exact mul_left_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr_pos.ne')) h1.symm
      · dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul]
    · rintro ⟨w, ⟨t, ht, hqw⟩, rfl⟩; exact ⟨t, ht, by rw [hQr_ev w, hqw]⟩
  have hlev_eq : {z : ℂ | ‖q.eval z‖ = r ^ n} = (fun w : ℂ => (r : ℂ) * w) '' {w : ℂ | ‖Q_r.eval w‖ = 1} := by
    ext z; constructor
    · intro hz
      refine ⟨(r : ℂ)⁻¹ * z, ?_, by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul]⟩
      change ‖Q_r.eval ((r : ℂ)⁻¹ * z)‖ = 1
      have h1 := hQr_ev ((r : ℂ)⁻¹ * z)
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul] at h1
      have hnr : ‖q.eval z‖ = r ^ n * ‖Q_r.eval ((r : ℂ)⁻¹ * z)‖ := by
        rw [h1, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      change ‖q.eval z‖ = r ^ n at hz; rw [hz] at hnr
      exact (mul_left_cancel₀ (pow_pos hr_pos n).ne' (by linarith)).symm
    · rintro ⟨w, hw, rfl⟩
      change ‖q.eval ((r : ℂ) * w)‖ = r ^ n; change ‖Q_r.eval w‖ = 1 at hw
      rw [hQr_ev w, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hw, mul_one]
  have hQr_bd_fin : (μH[1] : Measure ℂ) {w : ℂ | ‖Q_r.eval w‖ = 1} < ⊤ := by
    let E_fin_r : Set ℂ := {w | Q_r.eval w = 1} ∪ {w | Q_r.eval w = -1}
    have hE_fin : E_fin_r.Finite :=
      (finite_preimage_eval Q_r (by rw [hQr_deg]; omega) 1).union (finite_preimage_eval Q_r (by rw [hQr_deg]; omega) (-1))
    have hcov : {w : ℂ | ‖Q_r.eval w‖ = 1} ⊆
        arcSet Q_r (Ioo 0 Real.pi) ∪ arcSet Q_r (Ioo Real.pi (2 * Real.pi)) ∪ E_fin_r := by
      intro w hw
      obtain ⟨t, ht, hteq⟩ := exp_mul_I_surj_circle hw
      rcases lt_trichotomy t Real.pi with hlt | rfl | hgt
      · rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · exact Or.inr (Or.inl (by simpa using hteq.symm))
        · exact Or.inl (Or.inl ⟨t, ⟨ht0, hlt⟩, hteq.symm⟩)
      · exact Or.inr (Or.inr (by simpa using hteq.symm))
      · exact Or.inl (Or.inr ⟨t, ⟨hgt, ht.2⟩, hteq.symm⟩)
    refine (measure_mono hcov).trans_lt ?_
    refine (measure_union_le _ _).trans_lt ?_
    rw [hausdorffMeasure_one_finite_eq_zero hE_fin, add_zero]
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · exact (arcSet_Ioo_measure_le (by omega) hQr_mon hQr_deg Real.pi_pos.le
        (by linarith [Real.pi_pos]) (fun t _ => hQr_reg' t)).trans_lt ENNReal.ofReal_lt_top
    · exact (arcSet_Ioo_measure_le (by omega) hQr_mon hQr_deg (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (fun t _ => hQr_reg' t)).trans_lt ENNReal.ofReal_lt_top
  have hlev_fin : (μH[1] : Measure ℂ) {z : ℂ | ‖q.eval z‖ = r ^ n} < ⊤ := by
    rw [hlev_eq]
    have hlip : LipschitzOnWith (Real.toNNReal r) (fun w : ℂ => (r : ℂ) * w) {w : ℂ | ‖Q_r.eval w‖ = 1} :=
      LipschitzOnWith.of_dist_le_mul fun x _ y _ => by
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Real.coe_toNNReal r hr_pos.le]
    have h := hlip.hausdorffMeasure_image_le zero_le_one
    simpa only [ENNReal.rpow_one, ENNReal.ofReal] using h.trans_lt (ENNReal.mul_lt_top (by simp) hQr_bd_fin)
  have hlev_int : IntegrableOn (fun z => ‖A₁.eval z‖ ^ 2) {z : ℂ | ‖q.eval z‖ = r ^ n} (μH[1] : Measure ℂ) := by
    haveI : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict {z : ℂ | ‖q.eval z‖ = r ^ n}) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hlev_fin⟩
    refine (integrable_const M_A).mono'
      ((A₁.continuous.norm.pow 2).aestronglyMeasurable.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)) ?_
    rw [ae_restrict_iff' ((isClosed_eq q.continuous.norm continuous_const).measurableSet)]
    exact Eventually.of_forall fun z hz => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hM_A_bnd hr1.le hr2 z hz
  let e_r := Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  have hmeas_G_ioc : ∀ s : ℕ, MeasurableSet (G r (Ioc (u_s s) (v_s s))) := fun s => by
    rw [hscale_G]; exact e_r.measurableEmbedding.measurableSet_image.mpr arcSet_measurableSet_Ioc
  have hdisj_G : (Finset.range N : Set ℕ).PairwiseDisjoint (fun s => G r (Ioc (u_s s) (v_s s))) := by
    intro s₁ hs₁ s₂ hs₂ hne
    have hs1_lt : s₁ < N := Finset.mem_range.mp (Finset.mem_coe.mp hs₁)
    have hs2_lt : s₂ < N := Finset.mem_range.mp (Finset.mem_coe.mp hs₂)
    apply disjoint_left.mpr
    rintro z ⟨t₁, ht₁, hp1⟩ ⟨t₂, ht₂, hp2⟩
    have hexp_eq : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
      mul_left_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr_pos.ne')) (hp1.symm.trans hp2)
    have ht1_in : t₁ ∈ Ioo 0 (2 * Real.pi) := hc_sub_Ioo s₁ hs1_lt (hIoc_sub s₁ hs1_lt ht₁)
    have ht2_in : t₂ ∈ Ioo 0 (2 * Real.pi) := hc_sub_Ioo s₂ hs2_lt (hIoc_sub s₂ hs2_lt ht₂)
    have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo (by linarith [Real.pi_pos] : 2 * Real.pi - 0 ≤ 2 * Real.pi)
      ht1_in ht2_in hexp_eq
    rcases lt_trichotomy s₁ s₂ with h12 | rfl | h21
    · have hs12 : c (s₁ + 1) ≤ c s₂ := by
        rcases eq_or_lt_of_le (show s₁ + 1 ≤ s₂ from h12) with heq | hlt
        · rw [heq]
        · exact (hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hlt).le
      have hlt1 := (hIoc_sub s₁ hs1_lt ht₁).2
      have hlt2 := (hIoc_sub s₂ hs2_lt ht₂).1
      linarith
    · exact absurd rfl hne
    · have hs21 : c (s₂ + 1) ≤ c s₁ := by
        rcases eq_or_lt_of_le (show s₂ + 1 ≤ s₁ from h21) with heq | hlt
        · rw [heq]
        · exact (hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hlt).le
      have hlt1 := (hIoc_sub s₁ hs1_lt ht₁).1
      have hlt2 := (hIoc_sub s₂ hs2_lt ht₂).2
      linarith
  let E_good : Set ℂ := ⋃ s ∈ Finset.range N, G r (Ioc (u_s s) (v_s s))
  have hE_good_sub : E_good ⊆ {z : ℂ | ‖q.eval z‖ = r ^ n} := by
    rintro z hz; simp only [E_good, mem_iUnion, Finset.mem_range, exists_prop] at hz
    obtain ⟨s, _, t, _, hpz⟩ := hz
    change ‖q.eval z‖ = r ^ n
    rw [hpz, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hgood_sum : ∑ s ∈ Finset.range N, ∫ z in G r (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) =
      ∫ z in E_good, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) :=
    (MeasureTheory.integral_biUnion_finset (Finset.range N) (fun s _ => hmeas_G_ioc s)
      hdisj_G (fun s hs => hlev_int.mono_set fun z hz => hE_good_sub (mem_biUnion hs hz))).symm
  have hgood_le_lev : ∫ z in E_good, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) ≤
      ∫ z in {z : ℂ | ‖q.eval z‖ = r ^ n}, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) :=
    setIntegral_mono_set hlev_int (Eventually.of_forall fun _ => sq_nonneg _) (LE.le.eventuallyLE hE_good_sub)
  linarith

set_option maxHeartbeats 1600000 in
lemma h2_parseval_main :
    ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n; let a_par : ℝ := (1 + x) / 2;
    ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
      (∀ z : ℂ, Q.derivative.IsRoot z → ‖Q.eval z‖ = 1) →
      ∀ P : ℝ → ℝ → ℂ[X],
        (∀ r ∈ Ioo (0 : ℝ) 1,
          (∀ t : ℝ, (P r t).Monic ∧ (P r t).natDegree = n) ∧
          (∀ m : Fin n, Continuous (fun t : ℝ => (P r t).coeff m)) ∧
          ∃ (s : ℝ) (Φ : ℝ → ℂ → ℂ) (A_poly : ℕ → ℂ[X]),
            1 < s ∧ r * s < 1 ∧
            (∀ t : ℝ, InjOn (Φ t) {z : ℂ | ‖Q.eval z‖ < s}) ∧
            (∀ t : ℝ, ∀ z : ℂ, ‖Q.eval z‖ < s →
              (P r t).eval ((((1 - r ^ 2) ^ x : ℝ) : ℂ) * Φ t z) =
                (Q.eval z - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) /
                  (1 - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Q.eval z)) ∧
            (∀ t : ℝ, ∀ z : ℂ, 1 < ‖Q.eval z‖ → ‖Q.eval z‖ < s → DifferentiableAt ℂ (Φ t) z) ∧
            ContinuousOn (fun p : ℝ × ℂ => deriv (Φ p.1) p.2)
              (univ ×ˢ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}) ∧
            A_poly 0 = 1 ∧
            A_poly 1 = C (1 / 2 : ℂ) *
              (C ((n : ℂ)⁻¹) * (Q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * Q.derivative))).derivative ∧
            (∀ k : ℕ, (A_poly k).natDegree ≤ n * k ∧
              ‖(A_poly k).coeff (n * k)‖ ^ 2 =
                ((∏ i ∈ Finset.range k, (a_par + (i : ℝ))) / (k.factorial : ℝ)) ^ 2) ∧
            (∀ z : ℂ, 1 < ‖Q.eval z‖ → ‖Q.eval z‖ < s →
              HasSum (fun k : ℕ => ‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k)
                ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (Φ t) z‖))) →
        Erdos114.lemniscateLength Q ≠ ⊤ ∧
        ∀ r ∈ Ioo (0 : ℝ) 1,
          IntegrableOn (fun t => (Erdos114.lemniscateLength (P r t)).toReal) (Ioo 0 (2 * Real.pi)) ∧
          (Erdos114.lemniscateLength Q).toReal +
            ((∫ z in {z : ℂ | ‖Q.eval z‖ = 1},
                ‖(1 / 2 : ℂ) *
                  (C ((n : ℂ)⁻¹) * (Q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * Q.derivative))).derivative.eval z‖ ^ 2
                  ∂(μH[1])) - 2 * Real.pi * a_par ^ 2) * r ^ 2 ≤
            2 * Real.pi + (1 - r ^ 2) ^ (-x) *
              ((1 / (2 * Real.pi)) * ∫ t in Ioo 0 (2 * Real.pi), (Erdos114.lemniscateLength (P r t)).toReal) -
            2 * Real.pi * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a_par + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 *
              (r ^ 2) ^ j := by
  classical
  intro n hn x a_par Q hQm hQd hQc hQcrit P hP_in
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hQcv : ∀ z : ℂ, Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1 := fun z hz => (hQcrit z hz).le
  have hQ_len_fin : Erdos114.lemniscateLength Q ≠ ⊤ := lemniscateLength_finite_of_monic hn1 hQm hQd
  refine ⟨hQ_len_fin, fun r hr => ?_⟩
  obtain ⟨hP_props, hP_coeff_fin, s, Φ_t, A_poly, hs_gt1, hrs, hΦ_inj, hΦ_eval, hΦ_diff,
      hderiv_Φ_cont, hA0_eq1, hA1_eq, hA_deg_lead, hparseval_z⟩ := hP_in r hr
  have hP_coeff_cont : ∀ m : ℕ, Continuous (fun t : ℝ => (P r t).coeff m) := fun m => by
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · exact hP_coeff_fin ⟨m, hmn⟩
    · have hc : (fun t : ℝ => (P r t).coeff m) = fun _ => 1 := by
        ext t; simpa [Polynomial.leadingCoeff, (hP_props t).2] using (hP_props t).1.leadingCoeff
      rw [hc]; exact continuous_const
    · have hc : (fun t : ℝ => (P r t).coeff m) = fun _ => 0 := by
        ext t; exact coeff_eq_zero_of_natDegree_lt ((hP_props t).2 ▸ hmn)
      rw [hc]; exact continuous_const
  let ρ_r : ℝ := (1 - r ^ 2) ^ (1 / (n : ℝ))
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hρr_pos : 0 < ρ_r := Real.rpow_pos_of_pos h1r2_pos _
  have hρr_pow : ρ_r ^ n = 1 - r ^ 2 := by
    dsimp only [ρ_r]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1r2_pos.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'), Real.rpow_one]
  have hlen_P_cont : Continuous (fun t : ℝ => (Erdos114.lemniscateLength (P r t)).toReal) := by
    rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := lemniscateLength_continuous_of_monic hn1 (hP_props t₀).1 (hP_props t₀).2 hε
    choose η_m hη_pos hη_bd using fun m : Fin n => Metric.continuousAt_iff.mp (hP_coeff_cont m).continuousAt δ hδ_pos
    let η : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ η_m
    refine ⟨η, (Finset.lt_inf'_iff _).mpr (fun m _ => hη_pos m), fun {t} ht => ?_⟩
    rw [Real.dist_eq]
    exact hδ (P r t) (hP_props t).1 (hP_props t).2 fun m hm => by
      have hm_dist := hη_bd ⟨m, hm⟩ (ht.trans_le (Finset.inf'_le η_m (Finset.mem_univ (⟨m, hm⟩ : Fin n))))
      rw [Complex.dist_eq] at hm_dist; exact hm_dist
  refine ⟨(hlen_P_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self, ?_⟩
  let term_a : ℕ → ℝ := fun j => ((∏ i ∈ Finset.range j, (a_par + (i : ℝ))) / (j.factorial : ℝ)) ^ 2
  have hterm_coeff_eq : ∀ j : ℕ, ‖(A_poly j).coeff (n * j)‖ ^ 2 = term_a j := fun j => (hA_deg_lead j).2
  have hterm_le_one : ∀ j : ℕ, 0 ≤ term_a j ∧ term_a j ≤ 1 := fun j => by
    refine ⟨sq_nonneg _, ?_⟩
    rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg (Finset.prod_nonneg fun i _ => by dsimp [a_par, x]; positivity) (Nat.cast_nonneg _)), div_le_one (by positivity)]
    have ha_le1 : a_par ≤ 1 := by dsimp only [a_par, x]; linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hn : (3 : ℝ) ≤ (n : ℝ))]
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
      calc (∏ i ∈ Finset.range m, (a_par + (i : ℝ))) * (a_par + (m : ℝ)) ≤ (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) :=
            mul_le_mul ih (by push_cast; linarith) (by dsimp [a_par, x]; positivity) (Nat.cast_nonneg _)
        _ = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by push_cast; ring
  have hterm1_eq : term_a 1 = a_par ^ 2 := by
    simp [term_a, Finset.range_one]
  have htsum_summable : Summable (fun j => term_a j * (r ^ 2) ^ j) := by
    have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r; have hr2_lt1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    exact (summable_geometric_of_lt_one hr2_nn hr2_lt1).of_norm_bounded fun j => by
      rw [Real.norm_of_nonneg (mul_nonneg (hterm_le_one j).1 (pow_nonneg hr2_nn j))]
      exact mul_le_of_le_one_left (pow_nonneg hr2_nn j) (hterm_le_one j).2
  have hrpow_inv : (1 - r ^ 2) ^ (-x) = ρ_r⁻¹ := by rw [Real.rpow_neg h1r2_pos.le]
  have hIoo_eq_int : ∫ t in Ioo 0 (2 * Real.pi), (Erdos114.lemniscateLength (P r t)).toReal =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (Erdos114.lemniscateLength (P r t)).toReal := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  let E_A1 : ℝ := ∫ z in {z : ℂ | ‖Q.eval z‖ = 1}, ‖(A_poly 1).eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)
  have hfinite_sum_bd : ∀ K : ℕ, 1 ≤ K →
      (Erdos114.lemniscateLength Q).toReal + (E_A1 - 2 * Real.pi * a_par ^ 2) * r ^ 2 +
        2 * Real.pi * (∑ k ∈ Finset.Ico 1 (K + 1), term_a k * (r ^ 2) ^ k) ≤
      (1 - r ^ 2) ^ (-x) * ((1 / (2 * Real.pi)) * ∫ t in Ioo 0 (2 * Real.pi), (Erdos114.lemniscateLength (P r t)).toReal) := by
    intro K hK1; refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨φ_Q, G_Q, hφQ_an, hφQ_bij, hφQ_eval, hGQ_an, hGQ_0, hGQ_d, hφQ_inf⟩ := normalized_exterior_map hn0 hQm hQd hQc hQcv
    obtain ⟨g_Q, hgQ_an, hgQ_sq, hgQ_lim⟩ := exists_exterior_deriv_sqrt hn0 hφQ_an hφQ_eval hGQ_an hGQ_0 hGQ_d hφQ_inf
    obtain ⟨δ_unif, hδ_unif_pos, hP_unif⟩ := mobius_P_unif_cover hn1 (P r) hP_props hP_coeff_cont hρr_pos (half_pos hε)
    choose M_m hM_m using fun m : Fin n => isCompact_Icc.exists_bound_of_continuousOn (hP_coeff_cont m).continuousOn
    let M_P : ℝ := max 1 ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ M_m)
    have hP_M_bd : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ m < n, ‖(P r t).coeff m‖ ≤ M_P := fun t ht m hm =>
      (hM_m ⟨m, hm⟩ t ht).trans ((Finset.le_sup' M_m (Finset.mem_univ ⟨m, hm⟩)).trans (le_max_right _ _))
    obtain ⟨M_L, hM_L⟩ := isCompact_Icc.exists_bound_of_continuousOn hlen_P_cont.continuousOn
    let M_L' : ℝ := max 1 M_L; have hM_L'_pos : 0 < M_L' := by positivity
    obtain ⟨δ_Q, hδQ_pos, hQ_cont_eps⟩ := lemniscateLength_continuous_of_monic hn1 hQm hQd (by positivity : 0 < ε / 4)
    let M_Q : ℝ := max 1 ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ fun m : Fin n => ‖Q.coeff m‖)
    have hQ_M_bd : ∀ m < n, ‖Q.coeff m‖ ≤ M_Q := fun m hm =>
      (Finset.le_sup' (fun m : Fin n => ‖Q.coeff m‖) (Finset.mem_univ ⟨m, hm⟩)).trans (le_max_right _ _)
    let ρ_R_fn : ℝ → ℝ := fun R => (R ^ n) * (1 - r ^ 2) / (1 - r ^ 2 * (R ^ n) ^ 2)
    let ρ_R_root_fn : ℝ → ℝ := fun R => (ρ_R_fn R) ^ (1 / (n : ℝ))
    let c_R_fn : ℝ → ℝ → ℂ := fun R t => ((((R ^ n) ^ 2 - 1) / (1 - r ^ 2 * (R ^ n) ^ 2) : ℝ) : ℂ) *
      starRingEnd ℂ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have htend_κ : Tendsto (fun R : ℝ => R ^ n) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      simpa using ((continuous_pow n : Continuous fun R : ℝ => R ^ n).continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htend_ρR : Tendsto ρ_R_fn (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      have hval : (1 : ℝ) * (1 - r ^ 2) / (1 - r ^ 2 * 1 ^ 2) = 1 := by field_simp [h1r2_pos.ne']
      dsimp only [ρ_R_fn]
      have hdiv_t : Tendsto (fun R : ℝ => R ^ n * (1 - r ^ 2) / (1 - r ^ 2 * (R ^ n) ^ 2)) (𝓝[>] (1 : ℝ)) (𝓝 ((1 * (1 - r ^ 2)) / (1 - r ^ 2 * 1 ^ 2))) :=
        (htend_κ.mul_const (1 - r ^ 2)).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := r ^ 2)).mul (htend_κ.pow 2)))
          (by simpa using h1r2_pos.ne')
      rw [hval] at hdiv_t
      exact hdiv_t
    have htend_ρR_root : Tendsto ρ_R_root_fn (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      dsimp only [ρ_R_root_fn]
      simpa only [one_div, Function.comp_def, Real.one_rpow] using
        (Real.continuousAt_rpow_const 1 (n : ℝ)⁻¹ (Or.inl zero_ne_one.symm)).tendsto.comp htend_ρR
    have hev_s : ∀ᶠ R in 𝓝[>] (1 : ℝ), 1 < R ∧ R < s ^ (1 / (n : ℝ)) :=
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hR => hR)).and
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Real.one_lt_rpow hs_gt1 (by positivity))))
    have hev_ρ_gt1 : ∀ᶠ R in 𝓝[>] (1 : ℝ), 1 < ρ_R_fn R := hev_s.mono fun R ⟨hR1, hRs_lt⟩ => by
      have hκ : 1 < R ^ n := one_lt_pow₀ hR1 hn0.ne'
      have hκ_lt : R ^ n < s := by
        calc R ^ n < (s ^ (1 / (n : ℝ))) ^ n := pow_lt_pow_left₀ hRs_lt (by positivity) hn0.ne'
          _ = s := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'), Real.rpow_one]
      have hrκ : r * R ^ n < 1 := (mul_lt_mul_of_pos_left hκ_lt hr.1).trans hrs
      have h1rk_pos : 0 < 1 - r ^ 2 * (R ^ n) ^ 2 := by nlinarith [mul_pos hr.1 (zero_lt_one.trans hκ)]
      have hdiff_pos : 0 < (R ^ n - 1) * (1 + r ^ 2 * R ^ n) :=
        mul_pos (sub_pos.mpr hκ) (by positivity)
      dsimp only [ρ_R_fn]; rw [one_lt_div h1rk_pos]
      linarith [show R ^ n * (1 - r ^ 2) - (1 - r ^ 2 * (R ^ n) ^ 2) = (R ^ n - 1) * (1 + r ^ 2 * R ^ n) by ring, hdiff_pos]
    have hev_Q : ∀ᶠ R in 𝓝[>] (1 : ℝ), ∀ m < n, ‖(rescaledPoly Q R).coeff m - Q.coeff m‖ < δ_Q := by
      have hev_m : ∀ m : Fin n, ∀ᶠ R in 𝓝[>] (1 : ℝ), |R⁻¹ ^ (n - (m : ℕ)) - 1| * M_Q < δ_Q := fun m => by
        have ht : Tendsto (fun R : ℝ => |R⁻¹ ^ (n - (m : ℕ)) - 1| * M_Q) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
          simpa using ((((continuousAt_id (x := (1 : ℝ))).inv₀ one_ne_zero).pow (n - (m : ℕ))).sub
            (continuousAt_const (y := (1 : ℝ)))).abs.mul_const M_Q |>.tendsto.mono_left nhdsWithin_le_nhds
        exact (Metric.tendsto_nhds.mp ht δ_Q hδQ_pos).mono fun R hR => by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) (zero_le_one.trans (le_max_left 1 _)))] at hR; exact hR
      filter_upwards [Filter.eventually_all.mpr hev_m, eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hR => hR)] with R hm hR1
      intro m hm_lt
      have hQ0 : rescaledPoly Q R = rescaledPoly (Q - C 0) R := by simp
      rw [hQ0, rescaledPoly_sub_C_coeff_eq hn0 hm_lt hQm hQd (zero_lt_one.trans hR1) 0]
      simp only [map_zero, sub_zero, ite_self, ← mul_sub_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hQ_M_bd m hm_lt) (abs_nonneg _)).trans_lt (by rw [mul_comm]; exact hm ⟨m, hm_lt⟩)
    have hev_P_coeff : ∀ᶠ R in 𝓝[>] (1 : ℝ), ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ m < n,
        ‖(rescaledPoly (P r t - C (c_R_fn R t)) (ρ_R_root_fn R)).coeff m - (P r t).coeff m‖ < δ_unif := by
      have ht_m : ∀ m : Fin n, ∀ᶠ R in 𝓝[>] (1 : ℝ),
          |(ρ_R_root_fn R)⁻¹ ^ (n - (m : ℕ)) - 1| * M_P +
          |(ρ_R_fn R)⁻¹| * (r * |((R ^ n) ^ 2 - 1)| / |1 - r ^ 2 * (R ^ n) ^ 2|) < δ_unif := fun m => by
        have ht1 : Tendsto (fun R : ℝ => |(ρ_R_root_fn R)⁻¹ ^ (n - (m : ℕ)) - 1| * M_P) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
          simpa using (((htend_ρR_root.inv₀ one_ne_zero).pow (n - (m : ℕ))).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.mul_const M_P
        have ht2 : Tendsto (fun R : ℝ => |(ρ_R_fn R)⁻¹| * (r * |((R ^ n) ^ 2 - 1)| / |1 - r ^ 2 * (R ^ n) ^ 2|)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
          have ha : Tendsto (fun R : ℝ => |(ρ_R_fn R)⁻¹|) (𝓝[>] (1 : ℝ)) (𝓝 1) := by simpa using (htend_ρR.inv₀ one_ne_zero).abs
          have hb : Tendsto (fun R : ℝ => r * |((R ^ n) ^ 2 - 1)| / |1 - r ^ 2 * (R ^ n) ^ 2|) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
            have hnum : Tendsto (fun R : ℝ => r * |((R ^ n) ^ 2 - 1)|) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
              simpa using ((tendsto_const_nhds (x := r)).mul ((htend_κ.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs)
            have hden : Tendsto (fun R : ℝ => |1 - r ^ 2 * (R ^ n) ^ 2|) (𝓝[>] (1 : ℝ)) (𝓝 |1 - r ^ 2|) := by
              simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := r ^ 2)).mul (htend_κ.pow 2))).abs
            have hdiv_hb : Tendsto (fun R : ℝ => r * |((R ^ n) ^ 2 - 1)| / |1 - r ^ 2 * (R ^ n) ^ 2|) (𝓝[>] (1 : ℝ)) (𝓝 (0 / |1 - r ^ 2|)) :=
              hnum.div hden (abs_pos.mpr h1r2_pos.ne').ne'
            simpa using hdiv_hb
          simpa using ha.mul hb
        exact (Metric.tendsto_nhds.mp (by simpa only [add_zero] using ht1.add ht2) δ_unif hδ_unif_pos).mono fun R hR => by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (zero_le_one.trans (le_max_left 1 _)))
            (mul_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg hr.1.le (abs_nonneg _)) (abs_nonneg _))))] at hR; exact hR
      filter_upwards [Filter.eventually_all.mpr ht_m, hev_ρ_gt1] with R hm hρR_gt1 t ht m hm_lt
      have hρR_pos : 0 < ρ_R_fn R := zero_lt_one.trans hρR_gt1
      have hρR_root_pos : 0 < ρ_R_root_fn R := Real.rpow_pos_of_pos hρR_pos _
      have hρR_root_pow : (ρ_R_root_fn R) ^ n = ρ_R_fn R := by
        dsimp only [ρ_R_root_fn]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρR_pos.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'), Real.rpow_one]
      rw [rescaledPoly_sub_C_coeff_eq hn0 hm_lt (hP_props t).1 (hP_props t).2 hρR_root_pos (c_R_fn R t)]
      have hdiff_eq : ((P r t).coeff m - (if m = 0 then c_R_fn R t else 0)) * (((ρ_R_root_fn R)⁻¹ ^ (n - m) : ℝ) : ℂ) - (P r t).coeff m =
          (P r t).coeff m * (((ρ_R_root_fn R)⁻¹ ^ (n - m) - 1 : ℝ) : ℂ) -
            (if m = 0 then c_R_fn R t * (((ρ_R_root_fn R)⁻¹ ^ (n - m) : ℝ) : ℂ) else 0) := by
        split_ifs <;> push_cast <;> ring
      have hcR_bd2 : ‖if m = 0 then c_R_fn R t * (((ρ_R_root_fn R)⁻¹ ^ (n - m) : ℝ) : ℂ) else 0‖ ≤
          |(ρ_R_fn R)⁻¹| * (r * |((R ^ n) ^ 2 - 1)| / |1 - r ^ 2 * (R ^ n) ^ 2|) := by
        split_ifs with hm0
        · subst hm0; rw [Nat.sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hρR_root_pos.le) _),
            inv_pow, hρR_root_pow]
          dsimp only [c_R_fn]; rw [norm_mul, Complex.norm_real, Complex.norm_conj, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_div,
            abs_of_pos (inv_pos.mpr hρR_pos)]
          ring_nf; exact le_rfl
        · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg hr.1.le (abs_nonneg _)) (abs_nonneg _))
      have hterm1 : ‖(P r t).coeff m * (((ρ_R_root_fn R)⁻¹ ^ (n - m) - 1 : ℝ) : ℂ)‖ ≤ |(ρ_R_root_fn R)⁻¹ ^ (n - m) - 1| * M_P := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]; exact mul_le_mul_of_nonneg_left (hP_M_bd t ht m hm_lt) (abs_nonneg _)
      rw [hdiff_eq]; exact (norm_sub_le _ _).trans_lt ((add_le_add hterm1 hcR_bd2).trans_lt (hm ⟨m, hm_lt⟩))
    let δ_ρ : ℝ := (ρ_r * ((ε / 2) / 4)) / (M_L' + ρ_r * ((ε / 2) / 4) + 1)
    have hδρ_pos : 0 < δ_ρ := by positivity
    have hev_ρ_close : ∀ᶠ R in 𝓝[>] (1 : ℝ), ρ_R_root_fn R - 1 < δ_ρ :=
      (Metric.tendsto_nhds.mp (by simpa using htend_ρR_root.sub (tendsto_const_nhds (x := (1 : ℝ)))) δ_ρ hδρ_pos).mono fun R hR => by
        rw [Real.dist_eq, sub_zero] at hR; exact (le_abs_self _).trans_lt hR
    have hev_A1 := weighted_boundary_le_liminf_nhds (A₁ := A_poly 1) hn hQm hQd hQcrit (by positivity : 0 < ε / 4)
    obtain ⟨R, ⟨hR_gt1, hR_lt_s⟩, hρR_gt1, hQ_near, hP_near, hρ_close, hA1_R⟩ :=
      (hev_s.and (hev_ρ_gt1.and (hev_Q.and (hev_P_coeff.and (hev_ρ_close.and hev_A1))))).exists
    have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
    let κ : ℝ := R ^ n
    have hκ_gt1 : 1 < κ := one_lt_pow₀ hR_gt1 hn0.ne'
    have hκ_lt_s : κ < s := by
      calc κ < (s ^ (1 / (n : ℝ))) ^ n := pow_lt_pow_left₀ hR_lt_s (by positivity) hn0.ne'
        _ = s := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'), Real.rpow_one]
    have hrκ : r * κ < 1 := (mul_lt_mul_of_pos_left hκ_lt_s hr.1).trans hrs
    let S_Q : Set ℂ := {z : ℂ | ‖Q.eval z‖ = κ}
    have hSQ_sub_Uext : ∀ z ∈ S_Q, 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s := fun z hz => by rw [mem_setOf_eq] at hz; rw [hz]; exact ⟨hκ_gt1, hκ_lt_s⟩
    have hSQ_meas : MeasurableSet S_Q := (isClosed_eq Q.continuous.norm continuous_const).measurableSet
    have hQR_props := rescaledPoly_props hn1 hQm hQd hR_gt1.le
    have hQR_fin : Erdos114.lemniscateLength (rescaledPoly Q R) ≠ ⊤ := lemniscateLength_finite_of_monic hn1 hQR_props.1 hQR_props.2.1
    have hSQ_len_eq : (μH[1] : Measure ℂ) S_Q = ENNReal.ofReal R * Erdos114.lemniscateLength (rescaledPoly Q R) := by
      simpa [S_Q] using (hausdorffMeasure_level_sub_eq_smul hn1 hQm hQd hR_gt1.le 0).2
    have hSQ_fin : (μH[1] : Measure ℂ) S_Q ≠ ⊤ := hSQ_len_eq ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQR_fin
    have hSQ_toReal_ge : (Erdos114.lemniscateLength Q).toReal - ε / 4 ≤ ((μH[1] : Measure ℂ) S_Q).toReal := by
      have h1 := hQ_cont_eps (rescaledPoly Q R) hQR_props.1 hQR_props.2.1 hQ_near
      rw [hSQ_len_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR_pos.le]
      exact (by linarith [abs_lt.mp h1] : (Erdos114.lemniscateLength Q).toReal - ε / 4 ≤ (Erdos114.lemniscateLength (rescaledPoly Q R)).toReal).trans
        (le_mul_of_one_le_left ENNReal.toReal_nonneg hR_gt1.le)
    have hSQ_cpt : IsCompact S_Q := by
      refine isCompact_iff_isClosed_bounded.mpr ⟨isClosed_eq Q.continuous.norm continuous_const, ?_⟩
      let S_coeff : ℝ := ∑ m ∈ Finset.range n, ‖Q.coeff m‖
      let R_bd : ℝ := max 1 (2 * (S_coeff + κ + 1))
      refine isBounded_iff_forall_norm_le.mpr ⟨R_bd, fun z hz => ?_⟩
      by_contra! hgt; have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hgt.le
      have hdiv := monic_eval_div_pow_sub_one_le hn1 hQm hQd hz1
      have hlt_half : ‖Q.eval z / z ^ n - 1‖ < 1 / 2 := hdiv.trans_lt (by
        rw [div_lt_iff₀ (by linarith), mul_comm]; have := le_max_right (1 : ℝ) (2 * (S_coeff + κ + 1))
        nlinarith [show (0 : ℝ) ≤ S_coeff by positivity])
      have hge_half : 1 / 2 < ‖Q.eval z / z ^ n‖ := by have htri := norm_sub_norm_le 1 (Q.eval z / z ^ n); rw [norm_one, norm_sub_rev] at htri; linarith
      rw [mem_setOf_eq] at hz
      have hzn_ge : R_bd ≤ ‖z‖ ^ n := calc R_bd ≤ ‖z‖ := hgt.le
        _ = ‖z‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖z‖ ^ n := pow_le_pow_right₀ hz1 hn1
      rw [norm_div, norm_pow, hz, lt_div_iff₀ (pow_pos (by linarith) n)] at hge_half
      have h2 : 2 * (S_coeff + κ + 1) ≤ R_bd := le_max_right _ _
      nlinarith [show (0 : ℝ) ≤ S_coeff by positivity]
    haveI : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict S_Q) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hSQ_fin⟩
    have hSQ_int_cont : ∀ f : ℂ → ℝ, ContinuousOn f S_Q → IntegrableOn f S_Q (μH[1] : Measure ℂ) := fun f hf => by
      obtain ⟨M_f, hM_f⟩ := hSQ_cpt.exists_bound_of_continuousOn hf
      refine (integrable_const M_f).mono' (hf.aestronglyMeasurable hSQ_meas) ?_
      rw [ae_restrict_iff' hSQ_meas]; exact Eventually.of_forall fun z hz => by simpa [Real.norm_eq_abs] using hM_f z hz
    let g_z : ℂ → ℝ := fun z => (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (Φ_t t) z‖
    have hU_ext_open : IsOpen {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s} := isOpen_Ioo.preimage Q.continuous.norm
    have hgz_cont_U : ContinuousOn g_z {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s} := by
      rw [Metric.continuousOn_iff]; intro z₀ hz₀ ε_g hε_g
      obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hU_ext_open z₀ hz₀
      let δ₁ : ℝ := δ₀ / 2; have hδ₁_pos : 0 < δ₁ := half_pos hδ₀_pos
      have hcb_sub : closedBall z₀ δ₁ ⊆ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s} := fun z hz =>
        hδ₀_sub (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (half_lt_self hδ₀_pos)))
      let F_norm : ℝ × ℂ → ℝ := fun p => ‖deriv (Φ_t p.1) p.2‖
      have hF_cont : ContinuousOn F_norm (Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall z₀ δ₁) :=
        (hderiv_Φ_cont.mono (Set.prod_mono (subset_univ _) hcb_sub)).norm
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp
        (continuousOn_intervalIntegral_two_pi (F := fun t z => F_norm (t, z)) (isCompact_closedBall z₀ δ₁) hF_cont)
        z₀ (mem_closedBall_self hδ₁_pos.le) (ε_g * (2 * Real.pi)) (mul_pos hε_g Real.two_pi_pos)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z _ hdist => ?_⟩
      have h2 := hδ₂ z (mem_closedBall.mpr (hdist.le.trans (min_le_left _ _))) (hdist.trans_le (min_le_right _ _))
      dsimp only [g_z]; rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]; rw [Real.dist_eq] at h2
      calc (2 * Real.pi)⁻¹ * |(∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (Φ_t t) z‖) - ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (Φ_t t) z₀‖|
          < (2 * Real.pi)⁻¹ * (ε_g * (2 * Real.pi)) := mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ε_g := by field_simp [Real.two_pi_pos.ne']
    have hgz_cont : ContinuousOn g_z S_Q := hgz_cont_U.mono hSQ_sub_Uext
    have hparseval_SQ : (Erdos114.lemniscateLength Q).toReal - ε / 4 +
        (E_A1 - ε / 4) * r ^ 2 +
        2 * Real.pi * (∑ k ∈ Finset.Ico 2 (K + 1), term_a k * (r ^ 2) ^ k) ≤ ∫ z in S_Q, g_z z ∂(μH[1] : Measure ℂ) := by
      have hk0_int : ((μH[1] : Measure ℂ) S_Q).toReal = ∫ z in S_Q, (‖(A_poly 0).eval z‖ ^ 2 * (r ^ 2) ^ 0) ∂(μH[1] : Measure ℂ) := by
        simp [hA0_eq1, setIntegral_const, Measure.real_def]
      have hk1_int : (E_A1 - ε / 4) * r ^ 2 ≤ ∫ z in S_Q, (‖(A_poly 1).eval z‖ ^ 2 * (r ^ 2) ^ 1) ∂(μH[1] : Measure ℂ) := by
        rw [pow_one, MeasureTheory.integral_mul_const]
        exact mul_le_mul_of_nonneg_right (by simpa [E_A1, S_Q, κ] using hA1_R) (sq_nonneg r)
      have hk_ge2 : ∀ k ∈ Finset.Ico 2 (K + 1), 2 * Real.pi * term_a k * (r ^ 2) ^ k ≤
          ∫ z in S_Q, (‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k) ∂(μH[1] : Measure ℂ) := fun k _ => by
        have hparse := exterior_poly_weighted_parseval_ge hn0 hQm hQd hQc hQcv
          hφQ_an hφQ_bij hφQ_eval hGQ_an hGQ_0 hφQ_inf hgQ_an hgQ_sq hgQ_lim hR_gt1 (A_poly k) (n * k) (hA_deg_lead k).1
        rw [hterm_coeff_eq k] at hparse; rw [MeasureTheory.integral_mul_const]
        exact mul_le_mul_of_nonneg_right hparse (by positivity)
      have hsplit_range : Finset.range (K + 1) = insert 0 (insert 1 (Finset.Ico 2 (K + 1))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hnot0 : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 (K + 1)) := by simp
      have hnot1 : (1 : ℕ) ∉ Finset.Ico 2 (K + 1) := by simp
      have hsum_terms : ((μH[1] : Measure ℂ) S_Q).toReal +
          ∫ z in S_Q, (‖(A_poly 1).eval z‖ ^ 2 * (r ^ 2) ^ 1) ∂(μH[1] : Measure ℂ) +
          2 * Real.pi * (∑ k ∈ Finset.Ico 2 (K + 1), term_a k * (r ^ 2) ^ k) ≤
          ∑ k ∈ Finset.range (K + 1), ∫ z in S_Q, (‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k) ∂(μH[1] : Measure ℂ) := by
        rw [hsplit_range, Finset.sum_insert hnot0, Finset.sum_insert hnot1, ← hk0_int, Finset.mul_sum]
        have hsum2 : ∑ k ∈ Finset.Ico 2 (K + 1), 2 * Real.pi * (term_a k * (r ^ 2) ^ k) ≤
            ∑ k ∈ Finset.Ico 2 (K + 1), ∫ z in S_Q, (‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k) ∂(μH[1] : Measure ℂ) :=
          Finset.sum_le_sum fun k hk => by rw [← mul_assoc]; exact hk_ge2 k hk
        linarith
      have hint_k : ∀ k ∈ Finset.range (K + 1), IntegrableOn (fun z => ‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k) S_Q (μH[1] : Measure ℂ) :=
        fun k _ => hSQ_int_cont _ (((A_poly k).continuous.norm.pow 2).mul continuous_const).continuousOn
      have hmono_int : ∫ z in S_Q, (∑ k ∈ Finset.range (K + 1), ‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k) ∂(μH[1] : Measure ℂ) ≤
          ∫ z in S_Q, g_z z ∂(μH[1] : Measure ℂ) := by
        refine setIntegral_mono_on (MeasureTheory.integrable_finsetSum _ hint_k) (hSQ_int_cont g_z hgz_cont) hSQ_meas fun z hz => ?_
        have hhs := hparseval_z z (hSQ_sub_Uext z hz).1 (hSQ_sub_Uext z hz).2
        dsimp only [g_z]; rw [← hhs.tsum_eq]; exact hhs.summable.sum_le_tsum (Finset.range (K + 1)) (fun _ _ => by positivity)
      have heq_sum := MeasureTheory.integral_finsetSum (Finset.range (K + 1)) hint_k
      calc (Erdos114.lemniscateLength Q).toReal - ε / 4 + (E_A1 - ε / 4) * r ^ 2 +
              2 * Real.pi * (∑ k ∈ Finset.Ico 2 (K + 1), term_a k * (r ^ 2) ^ k)
          ≤ ((μH[1] : Measure ℂ) S_Q).toReal +
              ∫ z in S_Q, (‖(A_poly 1).eval z‖ ^ 2 * (r ^ 2) ^ 1) ∂(μH[1] : Measure ℂ) +
              2 * Real.pi * (∑ k ∈ Finset.Ico 2 (K + 1), term_a k * (r ^ 2) ^ k) :=
            add_le_add (add_le_add hSQ_toReal_ge hk1_int) le_rfl
        _ ≤ ∑ k ∈ Finset.range (K + 1), ∫ z in S_Q, (‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k) ∂(μH[1] : Measure ℂ) :=
            hsum_terms
        _ = ∫ z in S_Q, (∑ k ∈ Finset.range (K + 1), ‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k) ∂(μH[1] : Measure ℂ) :=
            heq_sum.symm
        _ ≤ ∫ z in S_Q, g_z z ∂(μH[1] : Measure ℂ) := hmono_int
    let u₁ : ℝ := (1 + κ) / 2; let u₂ : ℝ := (κ + s) / 2
    let ψ : ℝ → ℝ := fun u => max 0 (min 1 (min ((u - u₁) / (κ - u₁)) ((u₂ - u) / (u₂ - κ))))
    let w_clean : ℂ → ℝ := fun z => if 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s then ψ ‖Q.eval z‖ * g_z z else 0
    have hψ_cont : Continuous ψ := continuous_const.max (continuous_const.min
      (((continuous_id.sub continuous_const).div_const _).min ((continuous_const.sub continuous_id).div_const _)))
    have hw_clean_cont : Continuous w_clean := by
      let V_out : Set ℂ := {z : ℂ | ‖Q.eval z‖ < u₁ ∨ u₂ < ‖Q.eval z‖}
      have hV_open : IsOpen V_out := (isOpen_Iio.union isOpen_Ioi).preimage Q.continuous.norm
      have hw_on_U : ContinuousOn w_clean {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s} :=
        ((hψ_cont.comp Q.continuous.norm).continuousOn.mul hgz_cont_U).congr fun z hz => by
          dsimp only [w_clean]; rw [if_pos (show 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s from hz)]; rfl
      have hw_on_V : ContinuousOn w_clean V_out := continuousOn_const.congr fun z hz => by
        have hψ0 : ψ ‖Q.eval z‖ = 0 := by
          dsimp only [ψ]; rcases hz with hlt | hgt
          · exact max_eq_left ((min_le_right _ _).trans (min_le_left _ _ |>.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp [u₁]; linarith))))
          · exact max_eq_left ((min_le_right _ _).trans (min_le_right _ _ |>.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp [u₂]; linarith))))
        dsimp only [w_clean]; split_ifs <;> [rw [hψ0, zero_mul]; rfl]
      rw [continuous_iff_continuousAt]; intro z
      by_cases hzU : 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s
      · exact hw_on_U.continuousAt (hU_ext_open.mem_nhds hzU)
      · refine hw_on_V.continuousAt (hV_open.mem_nhds ?_)
        dsimp only [V_out, mem_setOf_eq]
        by_cases h1 : ‖Q.eval z‖ ≤ 1
        · left; dsimp [u₁]; linarith
        · right; push_neg at h1; have h2 : s ≤ ‖Q.eval z‖ := not_lt.mp (fun hlt => hzU ⟨h1, hlt⟩); dsimp [u₂]; linarith
    have hw_clean_nn : ∀ z, 0 ≤ w_clean z := fun z => by
      dsimp only [w_clean]; split_ifs with hz
      · exact mul_nonneg (le_max_left _ _) (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => norm_nonneg _))
      · exact le_rfl
    have hw_clean_eq_SQ : EqOn w_clean g_z S_Q := fun z hz => by
      have hzU := hSQ_sub_Uext z hz; rw [mem_setOf_eq] at hz
      have hψκ : ψ κ = 1 := by dsimp only [ψ]; rw [div_self (by dsimp [u₁]; linarith), div_self (by dsimp [u₂]; linarith)]; norm_num
      dsimp only [w_clean]; rw [if_pos hzU, hz, hψκ, one_mul]
    have hcm_gt1 : ∀ θ : ℝ, 1 < ‖circleMap 0 R θ‖ := fun θ => by simpa [circleMap_zero, abs_of_pos hR_pos] using hR_gt1
    have hc_cm : Continuous (fun θ : ℝ => circleMap 0 R θ) :=
      continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
    have hφ_c : Continuous (fun θ : ℝ => φ_Q (circleMap 0 R θ)) :=
      continuous_iff_continuousAt.mpr fun θ => (hφQ_an (circleMap 0 R θ) (hcm_gt1 θ)).continuousAt.comp hc_cm.continuousAt
    have hφ'_c : Continuous (fun θ : ℝ => R * ‖deriv φ_Q (circleMap 0 R θ)‖) :=
      continuous_const.mul ((continuous_iff_continuousAt.mpr fun θ => (hφQ_an (circleMap 0 R θ) (hcm_gt1 θ)).deriv.continuousAt.comp hc_cm.continuousAt).norm)
    let K_fn : ℝ → ℝ → ℝ := fun θ t => ‖deriv (Φ_t t) (φ_Q (circleMap 0 R θ))‖ * (R * ‖deriv φ_Q (circleMap 0 R θ)‖)
    have hK_cont : ContinuousOn K_fn.uncurry (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) := by
      have hmap : MapsTo (fun p : ℝ × ℝ => (p.2, φ_Q (circleMap 0 R p.1)))
          (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) (univ ×ˢ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}) := fun ⟨θ, t⟩ _ => by
        refine ⟨trivial, ?_⟩
        rw [mem_setOf_eq, hφQ_eval _ (hcm_gt1 θ), norm_pow, circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact ⟨hκ_gt1, hκ_lt_s⟩
      have hc_pair : Continuous (fun p : ℝ × ℝ => (p.2, φ_Q (circleMap 0 R p.1))) :=
        continuous_snd.prodMk (hφ_c.comp continuous_fst)
      exact (hderiv_Φ_cont.comp hc_pair.continuousOn hmap).norm.mul (hφ'_c.comp continuous_fst).continuousOn
    have hgz_level : ∫ z in S_Q, g_z z ∂(μH[1] : Measure ℂ) =
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi), K_fn θ t := by
      have h1 : ∫ z in S_Q, g_z z ∂(μH[1] : Measure ℂ) = ∫ z in S_Q, w_clean z ∂(μH[1] : Measure ℂ) :=
        setIntegral_congr_fun hSQ_meas fun z hz => (hw_clean_eq_SQ hz).symm
      rw [h1, exterior_level_weighted_integral hn0 hφQ_an hφQ_bij hφQ_eval hR_gt1 hw_clean_cont hw_clean_nn]
      have hsub_eq : ∀ θ : ℝ, w_clean (φ_Q (circleMap 0 R θ)) = g_z (φ_Q (circleMap 0 R θ)) := fun θ => hw_clean_eq_SQ (by
        change ‖Q.eval (φ_Q (circleMap 0 R θ))‖ = κ
        rw [hφQ_eval _ (hcm_gt1 θ), norm_pow, circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one])
      simp_rw [hsub_eq, g_z]
      have hpull : ∀ θ : ℝ, ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (Φ_t t) (φ_Q (circleMap 0 R θ))‖) *
            (R * ‖deriv φ_Q (circleMap 0 R θ)‖) =
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), K_fn θ t :=
        fun θ => by rw [mul_assoc, ← intervalIntegral.integral_mul_const]
      simp_rw [hpull, intervalIntegral.integral_const_mul]; congr 1
      exact intervalIntegral_intervalIntegral_swap ((hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (by rw [Set.uIoc_of_le Real.two_pi_pos.le]; exact Ioc_subset_Icc_self)
          (by rw [Set.uIoc_of_le Real.two_pi_pos.le]; exact Ioc_subset_Icc_self)))
    have hinner_bd : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        ∫ θ in (0 : ℝ)..(2 * Real.pi), K_fn θ t ≤ ρ_r⁻¹ * (Erdos114.lemniscateLength (P r t)).toReal + (ε / 2) / 2 := fun t ht => by
      let β_t : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
      have hβ_norm : ‖β_t‖ = r := by simp [β_t, Complex.norm_real, Real.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I]
      have hΦ'_cont : ContinuousOn (fun θ => deriv (Φ_t t) (φ_Q (circleMap 0 R θ))) univ := by
        have hmap : MapsTo (fun θ : ℝ => (t, φ_Q (circleMap 0 R θ))) univ (univ ×ˢ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}) :=
          fun θ _ => ⟨trivial, by
            rw [mem_setOf_eq, hφQ_eval _ (hcm_gt1 θ), norm_pow, circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact ⟨hκ_gt1, hκ_lt_s⟩⟩
        exact hderiv_Φ_cont.comp (continuous_const.prodMk hφ_c).continuousOn hmap
      have hΦ_t_eval' : ∀ z : ℂ, ‖Q.eval z‖ < s → (P r t).eval ((ρ_r : ℂ) * Φ_t t z) =
          (Q.eval z - starRingEnd ℂ β_t) / (1 - β_t * Q.eval z) := fun z hz => by
        have hconj_β : starRingEnd ℂ β_t = (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) := by
          dsimp only [β_t]; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
          congr 1; congr 1; ring
        rw [hconj_β]
        simpa [ρ_r, x, β_t] using hΦ_eval t z hz
      have ⟨hPcm, hPcd⟩ := poly_sub_C_monic_natDegree hn0 (hP_props t).1 (hP_props t).2 (c_R_fn R t)
      have hPtilde_props := rescaledPoly_props hn1 hPcm hPcd (Real.one_lt_rpow hρR_gt1 (by positivity : (0 : ℝ) < 1 / (n : ℝ))).le
      have hML_bd : (Erdos114.lemniscateLength (P r t)).toReal ≤ M_L' := by
        have h1 := hM_L t ht
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg] at h1
        exact h1.trans (le_max_right _ _)
      exact mobius_inner_arc_bound hn1 Q (P r t) (hP_props t).1 (hP_props t).2 hr hR_gt1 hκ_gt1 hκ_lt_s hrκ hρr_pos hρR_gt1
        rfl rfl hρ_close hM_L'_pos rfl hML_bd (half_pos hε) β_t (c_R_fn R t) hβ_norm rfl φ_Q (Φ_t t)
        hφQ_an hφQ_bij hφQ_eval (hΦ_inj t) hΦ_t_eval' (fun z hz => hΦ_diff t z hz.1 hz.2) hΦ'_cont
        (hP_unif t ht _ hPtilde_props.1 hPtilde_props.2.1 (hP_near t ht))
    have hRHS_int_bd : ∫ z in S_Q, g_z z ∂(μH[1] : Measure ℂ) ≤
        ρ_r⁻¹ * ((1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), (Erdos114.lemniscateLength (P r t)).toReal) + ε / 4 := by
      rw [hgz_level]
      have hint_left : IntervalIntegrable (fun t => ∫ θ in (0 : ℝ)..(2 * Real.pi), K_fn θ t) volume 0 (2 * Real.pi) :=
        (continuousOn_intervalIntegral_two_pi (F := K_fn) isCompact_Icc hK_cont).intervalIntegrable_of_Icc Real.two_pi_pos.le
      have hint_right : IntervalIntegrable (fun t => ρ_r⁻¹ * (Erdos114.lemniscateLength (P r t)).toReal + (ε / 2) / 2) volume 0 (2 * Real.pi) :=
        ((hlen_P_cont.continuousOn.const_mul ρ_r⁻¹).add continuousOn_const).intervalIntegrable_of_Icc Real.two_pi_pos.le
      have hmono2 := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_left hint_right hinner_bd) (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
      have hrhs_simp : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), (ρ_r⁻¹ * (Erdos114.lemniscateLength (P r t)).toReal + (ε / 2) / 2) =
          ρ_r⁻¹ * ((1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), (Erdos114.lemniscateLength (P r t)).toReal) + ε / 4 := by
        rw [intervalIntegral.integral_add ((hlen_P_cont.continuousOn.const_mul ρ_r⁻¹).intervalIntegrable_of_Icc Real.two_pi_pos.le)
            (continuousOn_const.intervalIntegrable_of_Icc Real.two_pi_pos.le),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        field_simp [Real.two_pi_pos.ne']; ring
      exact hmono2.trans_eq hrhs_simp
    have hIco_split : Finset.Ico 1 (K + 1) = insert 1 (Finset.Ico 2 (K + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hIco1_eq : 2 * Real.pi * (∑ k ∈ Finset.Ico 1 (K + 1), term_a k * (r ^ 2) ^ k) =
        2 * Real.pi * a_par ^ 2 * r ^ 2 + 2 * Real.pi * (∑ k ∈ Finset.Ico 2 (K + 1), term_a k * (r ^ 2) ^ k) := by
      rw [hIco_split, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Ico 2 (K + 1)), hterm1_eq, pow_one]
      ring
    have hr2_le1 : (ε / 4) * r ^ 2 ≤ ε / 4 := mul_le_of_le_one_right (by positivity) (by nlinarith [hr.1, hr.2])
    have hcomb := hparseval_SQ.trans hRHS_int_bd
    rw [hrpow_inv, hIoo_eq_int]
    rw [hIco1_eq]
    linarith
  have hrange_bd : ∀ K : ℕ, 1 ≤ K →
      (Erdos114.lemniscateLength Q).toReal + (E_A1 - 2 * Real.pi * a_par ^ 2) * r ^ 2 +
        2 * Real.pi * (∑ j ∈ Finset.range (K + 1), term_a j * (r ^ 2) ^ j) ≤
      2 * Real.pi + (1 - r ^ 2) ^ (-x) * ((1 / (2 * Real.pi)) * ∫ t in Ioo 0 (2 * Real.pi), (Erdos114.lemniscateLength (P r t)).toReal) := fun K hK1 => by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K), show term_a 0 * (r ^ 2) ^ 0 = 1 by simp [term_a], mul_add, mul_one]
    linarith [hfinite_sum_bd K hK1]
  have hev_range_bd : ∀ᶠ K : ℕ in atTop,
      (Erdos114.lemniscateLength Q).toReal + (E_A1 - 2 * Real.pi * a_par ^ 2) * r ^ 2 +
        2 * Real.pi * (∑ j ∈ Finset.range (K + 1), term_a j * (r ^ 2) ^ j) ≤
      2 * Real.pi + (1 - r ^ 2) ^ (-x) * ((1 / (2 * Real.pi)) * ∫ t in Ioo 0 (2 * Real.pi), (Erdos114.lemniscateLength (P r t)).toReal) :=
    eventually_atTop.mpr ⟨1, hrange_bd⟩
  have htend_sum : Tendsto (fun K : ℕ => (Erdos114.lemniscateLength Q).toReal + (E_A1 - 2 * Real.pi * a_par ^ 2) * r ^ 2 +
        2 * Real.pi * (∑ j ∈ Finset.range (K + 1), term_a j * (r ^ 2) ^ j))
      atTop (𝓝 ((Erdos114.lemniscateLength Q).toReal + (E_A1 - 2 * Real.pi * a_par ^ 2) * r ^ 2 +
        2 * Real.pi * ∑' j : ℕ, term_a j * (r ^ 2) ^ j)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul ((htsum_summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)))
  have htsum_le := le_of_tendsto htend_sum hev_range_bd
  have hA1_int_eq : E_A1 = ∫ z in {z : ℂ | ‖Q.eval z‖ = 1},
      ‖(1 / 2 : ℂ) * (C ((n : ℂ)⁻¹) * (Q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * Q.derivative))).derivative.eval z‖ ^ 2
        ∂(μH[1] : Measure ℂ) := by
    dsimp only [E_A1]
    refine setIntegral_congr_fun ((isClosed_eq Q.continuous.norm continuous_const).measurableSet) fun z _ => ?_
    rw [hA1_eq, eval_mul, eval_C]
  rw [hA1_int_eq] at htsum_le
  dsimp only [term_a] at htsum_le
  linarith

end WeightedBoundaryAndMain

end Erdos114NewParsevalH2

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  Erdos114NewParsevalH2.h2_parseval_main
