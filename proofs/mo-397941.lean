import OMAStatements.S_mo_397941

/-
Crux (bounded one-dimensional Prékopa–Leindler for log-concave slices).
For every f, g, h : ℝ → ℝ≥0∞, C D : ℝ≥0∞, and t : ℝ, assume f and g are
measurable, C ≠ ∞, D ≠ ∞, ∀ x : ℝ, f x ≤ C, ∀ y : ℝ, g y ≤ D, and 0 < t < 1.
For each k ∈ {f, g}, assume ∀ x y u : ℝ, 0 < u → u < 1 →
  k x ^ (1 - u) * k y ^ u ≤ k ((1 - u) • x + u • y).
If ∀ x y : ℝ, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y), then
  (∫⁻ x, f x) ^ (1 - t) * (∫⁻ y, g y) ^ t ≤ ∫⁻ z, h z
with Lebesgue measure.
-/

open OMA.S_mo_397941 Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

private def LogConcave {E : Type*} [Add E] [SMul ℝ E] (f : E → ℝ≥0∞) : Prop :=
  ∀ x y : E, ∀ t : ℝ, 0 < t → t < 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

private theorem exists_quantile {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfm : Measurable f) (hfc : ContinuousOn f (Icc a b))
    (hfp : ∀ x ∈ Icc a b, 0 < f x) :
    let M := ∫ x in a..b, f x
    0 < M ∧ ∃ X : ℝ → ℝ, MonotoneOn X (Ioo 0 1) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, X u ∈ Ioo a b ∧ HasDerivAt X (M / f (X u)) u := by
  intro M
  have hM : 0 < M := intervalIntegral.integral_pos hab hfc
    (fun x hx => (hfp x (Ioc_subset_Icc_self hx)).le) ⟨a, ⟨le_rfl, hab.le⟩, hfp a ⟨le_rfl, hab.le⟩⟩
  let F (x : ℝ) := (∫ r in a..x, f r) / M
  have hFc : ContinuousOn F (Icc a b) := by
    have hi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab.le
    have hh := intervalIntegral.continuousOn_primitive_interval' hi (a := a) left_mem_uIcc
    rw [uIcc_of_le hab.le] at hh
    exact hh.div_const M
  have hFd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt F (f x / M) x := by
    have hfx : ContinuousAt f x := hfc.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hi : IntervalIntegrable f volume a x :=
      (hfc.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    exact (intervalIntegral.integral_hasDerivAt_right hi
      hfm.stronglyMeasurable.stronglyMeasurableAtFilter hfx).div_const M
  have hF : StrictMonoOn F (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hFc ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hFd x hx).deriv]
    exact div_pos (hfp x (Ioo_subset_Icc_self hx)) hM
  have hFa : F a = 0 := by simp [F]
  have hFb : F b = 1 := div_self hM.ne'
  have hIm : F '' Ioo a b = Ioo (0 : ℝ) 1 := by
    rw [hFc.image_Ioo_of_strictMonoOn hab.le hF, hFa, hFb]
  let e : Ioo a b ≃o Ioo (0 : ℝ) 1 :=
    ((hF.mono Ioo_subset_Icc_self).orderIso F (Ioo a b)).trans (OrderIso.setCongr _ _ hIm)
  let X (u : ℝ) : ℝ := if hu : u ∈ Ioo (0 : ℝ) 1 then (e.symm ⟨u, hu⟩).val else a
  have hXeq (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : X u = (e.symm ⟨u, hu⟩).val := dif_pos hu
  have hXc : ContinuousOn X (Ioo (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun u => (hXeq u u.2).symm
  have hXinv (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : F (X u) = u := by
    rw [hXeq u hu]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
  refine ⟨hM, X, ?_, ?_⟩
  · intro u hu v hv huv
    rw [hXeq u hu, hXeq v hv]
    exact e.symm.monotone (show (⟨u, hu⟩ : Ioo (0 : ℝ) 1) ≤ ⟨v, hv⟩ from huv)
  · intro u hu
    have hx : X u ∈ Ioo a b := hXeq u hu ▸ (e.symm ⟨u, hu⟩).2
    refine ⟨hx, ?_⟩
    have hInv : (f (X u) / M) ≠ 0 := (div_pos (hfp _ (Ioo_subset_Icc_self hx)) hM).ne'
    have hd := HasDerivAt.of_local_left_inverse
      (hXc.continuousAt (isOpen_Ioo.mem_nhds hu)) (hFd _ hx) hInv
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hu) fun v hv => hXinv v hv)
    simpa only [inv_div] using hd

private theorem prekopa_intervals {f g h : ℝ → ℝ≥0∞} {a b c d t : ℝ}
    (hab : a < b) (hcd : c < d) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hf : Measurable f) (hg : Measurable g)
    (hfc : ContinuousOn (fun x => (f x).toReal) (Icc a b))
    (hgc : ContinuousOn (fun y => (g y).toReal) (Icc c d))
    (hfp : ∀ x ∈ Icc a b, 0 < (f x).toReal)
    (hgp : ∀ y ∈ Icc c d, 0 < (g y).toReal)
    (hmix : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d,
      f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    (∫⁻ x in Icc a b, f x) ^ (1 - t) * (∫⁻ y in Icc c d, g y) ^ t ≤ ∫⁻ z, h z := by
  let M := ∫ x in a..b, (f x).toReal
  let N := ∫ y in c..d, (g y).toReal
  obtain ⟨hM, X, hXm, hXd⟩ := exists_quantile hab hf.ennreal_toReal hfc hfp
  obtain ⟨hN, Y, hYm, hYd⟩ := exists_quantile hcd hg.ennreal_toReal hgc hgp
  have mass {v : ℝ → ℝ≥0∞} {l r : ℝ} (hlr : l < r)
      (hvc : ContinuousOn (fun x => (v x).toReal) (Icc l r))
      (hvp : ∀ x ∈ Icc l r, 0 < (v x).toReal) :
      (∫⁻ x in Icc l r, v x) = ENNReal.ofReal (∫ x in l..r, (v x).toReal) := by
    rw [intervalIntegral.integral_of_le hlr.le, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal (hvc.integrableOn_Icc)
        (ae_of_all _ fun x => ENNReal.toReal_nonneg)]
    exact setLIntegral_congr_fun measurableSet_Icc fun x hx =>
      (ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp (hvp x hx)).2.ne).symm
  let Z (u : ℝ) := (1 - t) * X u + t * Y u
  let Z' (u : ℝ) := (1 - t) * (M / (f (X u)).toReal) + t * (N / (g (Y u)).toReal)
  have hZm : MonotoneOn Z (Ioo 0 1) := fun u hu v hv huv => add_le_add
    (mul_le_mul_of_nonneg_left (hXm hu hv huv) (sub_nonneg.mpr ht₁.le))
    (mul_le_mul_of_nonneg_left (hYm hu hv huv) ht₀.le)
  have hZd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivWithinAt Z (Z' u) (Ioo 0 1) u :=
    (((hXd u hu).2.const_mul (1 - t)).add ((hYd u hu).2.const_mul t)).hasDerivWithinAt
  rw [mass hab hfc hfp, mass hcd hgc hgp]
  calc
    _ = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal M ^ (1 - t) * ENNReal.ofReal N ^ t := by
      simp only [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, M, N]
    _ ≤ ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (Z' u) * h (Z u) := by
      refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
      have hx := (hXd u hu).1
      have hy := (hYd u hu).1
      have hx' := hfp _ (Ioo_subset_Icc_self hx)
      have hy' := hgp _ (Ioo_subset_Icc_self hy)
      have hf' := ENNReal.toReal_pos_iff.mp hx'
      have hg' := ENNReal.toReal_pos_iff.mp hy'
      have hd := ENNReal.ofReal_le_ofReal (Real.geom_mean_le_arith_mean2_weighted
        (sub_nonneg.mpr ht₁.le) ht₀.le (div_pos hM hx').le (div_pos hN hy').le (sub_add_cancel 1 t))
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hM hx').le _),
        ← ENNReal.ofReal_rpow_of_pos (div_pos hM hx'),
        ← ENNReal.ofReal_rpow_of_pos (div_pos hN hy'),
        ENNReal.ofReal_div_of_pos hx', ENNReal.ofReal_div_of_pos hy',
        ENNReal.ofReal_toReal hf'.2.ne, ENNReal.ofReal_toReal hg'.2.ne] at hd
      have hh := mul_le_mul' hd (hmix _ hx _ hy)
      rw [mul_mul_mul_comm, ← ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr ht₁.le),
        ← ENNReal.mul_rpow_of_nonneg _ _ ht₀.le, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.inv_mul_cancel_right hf'.1.ne' hf'.2.ne,
        ENNReal.inv_mul_cancel_right hg'.1.ne' hg'.2.ne] at hh
      exact hh
    _ = ∫⁻ z in Z '' Ioo (0 : ℝ) 1, h z :=
      (lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo hZd hZm h).symm
    _ ≤ ∫⁻ z, h z := lintegral_mono' Measure.restrict_le_self le_rfl

private theorem concave_log_of_logConcave {f : ℝ → ℝ≥0∞} {S : Set ℝ} (hl : LogConcave f)
    (hS : Convex ℝ S) (hp : ∀ x ∈ S, 0 < (f x).toReal) (hfin : ∀ x ∈ S, f x ≠ ∞) :
    ConcaveOn ℝ S (fun x => Real.log (f x).toReal) := by
  refine ⟨hS, ?_⟩
  intro x hx y hy a b ha hb hab
  by_cases ha₀ : a = 0
  · have hb₁ : b = 1 := by linarith
    simp [ha₀, hb₁]
  by_cases hb₀ : b = 0
  · have ha₁ : a = 1 := by linarith
    simp [hb₀, ha₁]
  have ha' : a = 1 - b := by linarith
  have hmix := hl x y b (lt_of_le_of_ne hb (Ne.symm hb₀)) (by
    have : 0 < a := lt_of_le_of_ne ha (Ne.symm ha₀)
    linarith)
  rw [← ha'] at hmix
  have he := ENNReal.toReal_mono (hfin _ (hS hx hy ha hb hab)) hmix
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at he
  have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (hp x hx) _)
    (Real.rpow_pos_of_pos (hp y hy) _)) he
  rwa [Real.log_mul (Real.rpow_pos_of_pos (hp x hx) _).ne'
    (Real.rpow_pos_of_pos (hp y hy) _).ne', Real.log_rpow (hp x hx), Real.log_rpow (hp y hy)] at hlog

private theorem convex_support {f : ℝ → ℝ≥0∞} (hl : LogConcave f) :
    Convex ℝ (Function.support f) := by
  intro x hx y hy a b ha hb hab
  by_cases ha₀ : a = 0
  · have hb₁ : b = 1 := by linarith
    simpa only [ha₀, hb₁, zero_smul, one_smul, zero_add] using hy
  by_cases hb₀ : b = 0
  · have ha₁ : a = 1 := by linarith
    simpa only [ha₁, hb₀, zero_smul, one_smul, add_zero] using hx
  have ha' : a = 1 - b := by linarith
  have hmix := hl x y b (lt_of_le_of_ne hb (Ne.symm hb₀)) (by
    have : 0 < a := lt_of_le_of_ne ha (Ne.symm ha₀)
    linarith)
  rw [← ha'] at hmix
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hx) ha).ne'
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hy) hb).ne')) hmix)

private theorem continuousOn_support_interior {f : ℝ → ℝ≥0∞} (hl : LogConcave f)
    (hfin : ∀ x, f x ≠ ∞) : ContinuousOn (fun x => (f x).toReal) (interior (Function.support f)) := by
  have hp (x : ℝ) (hx : x ∈ Function.support f) : 0 < (f x).toReal := ENNReal.toReal_pos hx (hfin x)
  have hc := (concave_log_of_logConcave hl (convex_support hl) hp (fun x _ => hfin x)).continuousOn_interior
  exact (Real.continuous_exp.comp_continuousOn hc).congr fun x hx => (Real.exp_log (hp x (interior_subset hx))).symm

private theorem lintegral_eq_iSup_intervals {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hl : LogConcave f)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ x, f x ≤ C) :
    (∫⁻ x, f x) = ⨆ a : ℝ, ⨆ b : ℝ, ⨆ _ : Icc a b ⊆ interior (Function.support f),
      ∫⁻ x in Icc a b, f x := by
  let S := Function.support f
  let μ := (volume : Measure ℝ).withDensity f
  have hfront : (volume : Measure ℝ) (frontier S) = 0 := (convex_support hl).addHaar_frontier volume
  have hSi : MeasurableSet (interior S) := isOpen_interior.measurableSet
  have hrestrict : (∫⁻ x, f x) = ∫⁻ x in interior S, f x := by
    rw [← lintegral_indicator hSi f]
    apply lintegral_congr_ae
    have he : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ frontier S := compl_mem_ae_iff.mpr hfront
    filter_upwards [he] with x hx
    by_cases hxi : x ∈ interior S
    · exact (indicator_of_mem hxi _).symm
    · rw [indicator_of_notMem hxi]
      by_contra hne
      exact hx ⟨subset_closure (show x ∈ S from hne), hxi⟩
  have hdom : μ ≤ (volume : Measure ℝ).withDensity (fun _ => ENNReal.ofReal C.toReal) := by
    rw [ENNReal.ofReal_toReal hC]
    exact withDensity_mono (ae_of_all _ hb)
  haveI : IsLocallyFiniteMeasure ((volume : Measure ℝ).withDensity (fun _ => ENNReal.ofReal C.toReal)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal continuous_const
  haveI : IsLocallyFiniteMeasure μ := Measure.isLocallyFiniteMeasure_of_le hdom
  have hw : μ (interior S) = ∫⁻ x in interior S, f x := withDensity_apply _ hSi
  rw [hrestrict, ← hw, hSi.measure_eq_iSup_isCompact μ]
  apply le_antisymm
  · refine iSup_le fun K => iSup_le fun hK => iSup_le fun hKc => ?_
    rcases K.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨a, ha⟩ := hKc.exists_isLeast h
    obtain ⟨b, hb⟩ := hKc.exists_isGreatest h
    have hI : Icc a b ⊆ interior S := (convex_support hl).interior.ordConnected.out (hK ha.1) (hK hb.1)
    have hsub : K ⊆ Icc a b := fun x hx => ⟨ha.2 hx, hb.2 hx⟩
    have hle : μ K ≤ ∫⁻ x in Icc a b, f x := by
      rw [← withDensity_apply _ measurableSet_Icc]
      exact measure_mono hsub
    exact hle.trans (le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hI le_rfl)))
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun hI => ?_
    rw [← withDensity_apply _ measurableSet_Icc]
    exact le_iSup_of_le (Icc a b) (le_iSup_of_le hI (le_iSup_of_le isCompact_Icc le_rfl))

private theorem rpow_iSup {ι : Sort*} (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, f i) ^ p = ⨆ i, f i ^ p := by
  apply le_antisymm
  · rw [← ENNReal.le_rpow_inv_iff hp]
    exact iSup_le fun i => (ENNReal.le_rpow_inv_iff hp).mpr (le_iSup (fun i => f i ^ p) i)
  · exact iSup_le fun i => ENNReal.rpow_le_rpow (le_iSup f i) hp.le

private theorem prekopa_bounded {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hfl : LogConcave f) (hgl : LogConcave g)
    {C D : ℝ≥0∞} (hC : C ≠ ∞) (hD : D ≠ ∞) (hfb : ∀ x, f x ≤ C) (hgb : ∀ y, g y ≤ D)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hmix : ∀ x y : ℝ, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ y, g y) ^ t ≤ ∫⁻ z, h z := by
  have hA := sub_pos.mpr ht₁
  rw [lintegral_eq_iSup_intervals hf hfl hC hfb, lintegral_eq_iSup_intervals hg hgl hD hgb]
  simp only [rpow_iSup _ hA, rpow_iSup _ ht₀]
  simp only [ENNReal.iSup_mul]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab =>
    iSup_le fun c => iSup_le fun d => iSup_le fun hcd => ?_
  by_cases h₁ : a < b
  swap
  · rw [← restrict_Ioo_eq_restrict_Icc (a := a) (b := b), Ioo_eq_empty h₁, Measure.restrict_empty,
      lintegral_zero_measure, ENNReal.zero_rpow_of_pos hA, zero_mul]
    exact bot_le
  by_cases h₂ : c < d
  swap
  · rw [← restrict_Ioo_eq_restrict_Icc (a := c) (b := d), Ioo_eq_empty h₂, Measure.restrict_empty,
      lintegral_zero_measure, ENNReal.zero_rpow_of_pos ht₀, mul_zero]
    exact bot_le
  have hf' (x : ℝ) : f x ≠ ∞ := ((hfb x).trans_lt hC.lt_top).ne
  have hg' (y : ℝ) : g y ≠ ∞ := ((hgb y).trans_lt hD.lt_top).ne
  exact prekopa_intervals h₁ h₂ ht₀ ht₁ hf hg
    ((continuousOn_support_interior hfl hf').mono hab) ((continuousOn_support_interior hgl hg').mono hcd)
    (fun x hx => ENNReal.toReal_pos (interior_subset (hab hx)) (hf' x))
    (fun y hy => ENNReal.toReal_pos (interior_subset (hcd hy)) (hg' y)) (fun x _ y _ => hmix x y)

private theorem prekopa_real {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfl : LogConcave f) (hgl : LogConcave g) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hmix : ∀ x y : ℝ, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ y, g y) ^ t ≤ ∫⁻ z, h z := by
  have hA := sub_pos.mpr ht₁
  have hmin {u : ℝ → ℝ≥0∞} (hl : LogConcave u) (C : ℝ≥0∞) : LogConcave (fun x => min (u x) C) := by
    intro x y s hs₀ hs₁
    refine le_min ?_ ?_
    · exact (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) (sub_nonneg.mpr hs₁.le))
        (ENNReal.rpow_le_rpow (min_le_left _ _) hs₀.le)).trans (hl x y s hs₀ hs₁)
    · have hle := mul_le_mul' (ENNReal.rpow_le_rpow (min_le_right (u x) C) (sub_nonneg.mpr hs₁.le))
        (ENNReal.rpow_le_rpow (min_le_right (u y) C) hs₀.le)
      rwa [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hs₁.le) hs₀.le, sub_add_cancel,
        ENNReal.rpow_one] at hle
  have hmass {u : ℝ → ℝ≥0∞} (hu : Measurable u) :
      (∫⁻ x, u x) = ⨆ n : ℕ, ∫⁻ x, min (u x) (n : ℝ≥0∞) := by
    rw [← lintegral_iSup (fun n => hu.min measurable_const) (fun n m hnm x =>
      min_le_min_left _ (by exact_mod_cast hnm))]
    have he (x : ℝ) : (⨆ n : ℕ, min (u x) (n : ℝ≥0∞)) = u x := by
      change (⨆ n : ℕ, u x ⊓ (n : ℝ≥0∞)) = u x
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    simp only [he]
  rw [hmass hf, hmass hg, rpow_iSup _ hA, rpow_iSup _ ht₀, ENNReal.iSup_mul]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun n => iSup_le fun m => ?_
  exact prekopa_bounded (hf.min measurable_const) (hg.min measurable_const) (hmin hfl n) (hmin hgl m)
    (ENNReal.natCast_ne_top n) (ENNReal.natCast_ne_top m) (fun _ => min_le_right _ _)
    (fun _ => min_le_right _ _) ht₀ ht₁ fun x y =>
      (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) hA.le)
        (ENNReal.rpow_le_rpow (min_le_left _ _) ht₀.le)).trans (hmix x y)

private theorem logConcave_sections {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : ℝ × E → ℝ≥0∞} (hl : LogConcave f) (p : E) :
    LogConcave (fun x : ℝ => f (x, p)) := by
  intro x y t ht₀ ht₁
  have he : (1 - t) • p + t • p = p := by
    rw [← add_smul, sub_add_cancel, one_smul]
  simpa only [Prod.smul_mk, Prod.mk_add_mk, he] using hl (x, p) (y, p) t ht₀ ht₁

private theorem logConcave_lintegral_real {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] {f : ℝ × E → ℝ≥0∞} (hf : Measurable f) (hl : LogConcave f) :
    LogConcave (fun p : E => ∫⁻ x : ℝ, f (x, p)) := by
  intro p q t ht₀ ht₁
  refine prekopa_real (hf.comp measurable_prodMk_right) (hf.comp measurable_prodMk_right)
    (hf.comp measurable_prodMk_right) (logConcave_sections hl p) (logConcave_sections hl q)
    ht₀ ht₁ ?_
  intro x y
  exact hl (x, p) (y, q) t ht₀ ht₁

private theorem logConcave_lintegral_fin (n : ℕ) {E : Type} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] {f : (Fin n → ℝ) × E → ℝ≥0∞}
    (hf : Measurable f) (hl : LogConcave f) :
    LogConcave (fun p : E => ∫⁻ x : Fin n → ℝ, f (x, p)) := by
  induction n generalizing E with
  | zero =>
    have he (p : E) : (∫⁻ x : Fin 0 → ℝ, f (x, p)) = f (0, p) := by
      rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ), lintegral_dirac]
    intro p q t ht₀ ht₁
    simp only [he]
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using
      hl (0, p) (0, q) t ht₀ ht₁
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    let g : (Fin n → ℝ) × (ℝ × E) → ℝ≥0∞ :=
      fun u => f (e (u.2.1, u.1), u.2.2)
    have hg : Measurable g :=
      hf.comp ((e.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
        measurable_fst)).prodMk (measurable_snd.comp measurable_snd))
    have hglog : LogConcave g := by
      intro x y t ht₀ ht₁
      have he (a b : ℝ × (Fin n → ℝ)) (r s : ℝ) :
          e (r • a + s • b) = r • e a + s • e b := by
        ext i
        cases i using Fin.cases with
        | zero =>
          rcases a with ⟨a, u⟩
          rcases b with ⟨b, v⟩
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        | succ i =>
          rcases a with ⟨a, u⟩
          rcases b with ⟨b, v⟩
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      change _ ≤ f (e ((1 - t) • (x.2.1, x.1) + t • (y.2.1, y.1)),
        (1 - t) • x.2.2 + t • y.2.2)
      rw [he]
      exact hl (e (x.2.1, x.1), x.2.2) (e (y.2.1, y.1), y.2.2) t ht₀ ht₁
    have hEq (p : E) : (∫⁻ x : Fin (n + 1) → ℝ, f (x, p)) =
        ∫⁻ r : ℝ, ∫⁻ v : Fin n → ℝ, g (v, (r, p)) := by
      have hp : Measurable (fun x : Fin (n + 1) → ℝ => f (x, p)) :=
        hf.comp measurable_prodMk_right
      have hcomp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ)
        0).symm.lintegral_comp hp
      rw [← hcomp]
      exact lintegral_prod _ ((hf.comp (e.measurable.prodMk measurable_const)).aemeasurable)
    simpa only [hEq] using logConcave_lintegral_real hg.lintegral_prod_left'
      (ih hg hglog)

private theorem logConcave_mul {E : Type*} [Add E] [SMul ℝ E]
    {f g : E → ℝ≥0∞} (hf : LogConcave f) (hg : LogConcave g) :
    LogConcave (fun x => f x * g x) := by
  intro x y t ht₀ ht₁
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr ht₁.le),
    ENNReal.mul_rpow_of_nonneg _ _ ht₀.le]
  rw [mul_mul_mul_comm]
  exact mul_le_mul' (hf x y t ht₀ ht₁) (hg x y t ht₀ ht₁)

private theorem logConcave_prod {E ι : Type*} [Add E] [SMul ℝ E]
    (s : Finset ι) (f : ι → E → ℝ≥0∞)
    (hf : ∀ i ∈ s, LogConcave (f i)) :
    LogConcave (fun x => ∏ i ∈ s, f i x) := by
  intro x y t ht₀ ht₁
  rw [← ENNReal.prod_rpow_of_nonneg (sub_nonneg.mpr ht₁.le),
    ← ENNReal.prod_rpow_of_nonneg ht₀.le, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' fun i hi => hf i hi x y t ht₀ ht₁

private theorem logConcave_gaussian (N : ℕ) :
    LogConcave (fun x : Fin N → ℝ => ENNReal.ofReal (Real.exp (-∑ i, (x i)^2))) := by
  intro x y t ht₀ ht₁
  simp only [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hs : (∑ i, ((1 - t) * x i + t * y i)^2) ≤
      ∑ i, ((x i)^2 * (1 - t) + (y i)^2 * t) := by
    apply Finset.sum_le_sum
    intro i _
    have hi := mul_nonneg (mul_nonneg ht₀.le (sub_nonneg.mpr ht₁.le)) (sq_nonneg (x i - y i))
    nlinarith only [hi]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs
  linarith only [hs]

private theorem logConcave_gap (N : ℕ) (i j : Fin N) :
    LogConcave (fun x : Fin N → ℝ => ENNReal.ofReal ((max (x j - x i) 0)^2)) := by
  intro x y t ht₀ ht₁
  by_cases hx : x j - x i ≤ 0
  · simp [max_eq_right hx, ENNReal.zero_rpow_of_pos (sub_pos.mpr ht₁)]
  by_cases hy : y j - y i ≤ 0
  · simp [max_eq_right hy, ENNReal.zero_rpow_of_pos ht₀]
  have hx' : 0 < x j - x i := lt_of_not_ge hx
  have hy' : 0 < y j - y i := lt_of_not_ge hy
  have hsum : 0 ≤ (1-t) * (x j - x i) + t * (y j - y i) := by positivity
  have he : (((1 - t) • x + t • y) : Fin N → ℝ) j -
      (((1 - t) • x + t • y) : Fin N → ℝ) i =
      (1-t) * (x j - x i) + t * (y j - y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [max_eq_left hx'.le, max_eq_left hy'.le, he, max_eq_left hsum,
    ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos hx'),
    ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos hy'),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  have hp {z : ℝ} (hz : 0 ≤ z) (a : ℝ) : (z ^ (2 : ℕ)) ^ a = (z ^ a) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast_mul hz, mul_comm, Real.rpow_mul_natCast hz]
  rw [hp hx'.le, hp hy'.le, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht₁.le) ht₀.le
      hx'.le hy'.le (sub_add_cancel 1 t)) _

private theorem orderedGUEDensity_eq (N : ℕ) (x : Fin N → ℝ) :
    orderedGUEDensity N x = ENNReal.ofReal (Real.exp (-∑ i, (x i)^2)) *
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ENNReal.ofReal ((max (x j - x i) 0)^2) := by
  classical
  by_cases hx : Monotone x
  · rw [orderedGUEDensity, Set.indicator_of_mem hx, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)]
    apply Finset.prod_congr rfl
    intro i _
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _)]
    apply Finset.prod_congr rfl
    intro j hj
    rw [max_eq_left (sub_nonneg.mpr (hx (Finset.mem_Ioi.mp hj).le))]
  · rw [orderedGUEDensity, Set.indicator_of_notMem hx]
    have hbad : ∃ i j, i ≤ j ∧ x j < x i := by
      simpa only [Monotone, not_forall, not_le, exists_prop] using hx
    obtain ⟨i, j, hij, hji⟩ := hbad
    have hj : j ∈ Finset.Ioi i := Finset.mem_Ioi.mpr
      (hij.lt_of_ne fun h => (h ▸ hji).false)
    have hprod : (∏ k ∈ Finset.Ioi i, ENNReal.ofReal ((max (x k - x i) 0)^2)) = 0 :=
      Finset.prod_eq_zero hj (by simp [max_eq_right (sub_nonpos.mpr hji.le)])
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hprod, mul_zero]

private theorem orderedGUEDensity_logConcave (N : ℕ) : LogConcave (orderedGUEDensity N) := by
  rw [funext (orderedGUEDensity_eq N)]
  exact logConcave_mul (logConcave_gaussian N)
    (logConcave_prod Finset.univ _ fun i _ =>
      logConcave_prod (Finset.Ioi i) _ fun j _ => logConcave_gap N i j)

private theorem orderedGUEDensity_measurable (N : ℕ) : Measurable (orderedGUEDensity N) := by
  rw [funext (orderedGUEDensity_eq N)]
  fun_prop

private def cdfReal (ν : Measure ℝ) (x : ℝ) : ℝ := ν.real (Iic x)

private theorem cdfReal_mono (ν : Measure ℝ) [IsFiniteMeasure ν] : Monotone (cdfReal ν) :=
  fun _ _ hab => measureReal_mono (Iic_subset_Iic.mpr hab)

private theorem cdfReal_eq_density (ν : Measure ℝ) [IsFiniteMeasure ν]
    (h : LocallyLipschitz (cdfReal ν)) :
    ν = volume.withDensity (fun x => ENNReal.ofReal (deriv (cdfReal ν) x)) := by
  apply ν.ext_of_Ioc
  intro a b hab
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_uIcc (h.locallyLipschitzOn (s := uIcc a b))
  have hac := hK.absolutelyContinuousOnInterval
  rw [withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hac.intervalIntegrable_deriv.1
      (ae_of_all _ fun _ => (cdfReal_mono ν).deriv_nonneg),
    ← intervalIntegral.integral_of_le hab.le, hac.integral_deriv_eq_sub]
  have hdiff : ν.real (Ioc a b) = cdfReal ν b - cdfReal ν a := by
    unfold cdfReal
    rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic]
  rw [← hdiff, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem deriv_tendsto_of_concave {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hg : ∀ n, ConcaveOn ℝ univ (g n)) (hdg : ∀ n, DifferentiableAt ℝ (g n) x)
    (hdf : DifferentiableAt ℝ f x) (hlim : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (f y))) :
    Tendsto (fun n => deriv (g n) x) atTop (𝓝 (deriv f x)) := by
  have hs := hdf.hasDerivAt.tendsto_slope
  have hL : Tendsto (slope f x) (𝓝[<] x) (𝓝 (deriv f x)) :=
    hs.mono_left (nhdsLT_le_nhdsNE x)
  have hR : Tendsto (slope f x) (𝓝[>] x) (𝓝 (deriv f x)) :=
    hs.mono_left (nhdsGT_le_nhdsNE x)
  have hsec (y : ℝ) : Tendsto (fun n => slope (g n) x y) atTop (𝓝 (slope f x y)) := by
    simpa only [slope_def_field] using ((hlim y).sub (hlim x)).div_const (y - x)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨y, hy, huy⟩ := ((hR.eventually_const_lt hu).and
      (self_mem_nhdsWithin : Ioi x ∈ 𝓝[>] x)).exists
    filter_upwards [(hsec y).eventually_const_lt hy] with n hn
    exact hn.trans_le ((hg n).slope_le_deriv (mem_univ _) (mem_univ _) huy (hdg n))
  · intro u hu
    obtain ⟨y, hy, hyx⟩ := ((hL.eventually_lt_const hu).and
      (self_mem_nhdsWithin : Iio x ∈ 𝓝[<] x)).exists
    filter_upwards [(hsec y).eventually_lt_const hy] with n hn
    exact ((hg n).deriv_le_slope (mem_univ _) (mem_univ _) hyx (hdg n)).trans_lt
      (by simpa only [slope_comm] using hn)

private theorem tv_of_ae_density {νn : ℕ → Measure ℝ} {ν : Measure ℝ}
    [∀ n, IsProbabilityMeasure (νn n)] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ≥0∞} {g : ℕ → ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    (hν : ν = volume.withDensity f) (hνn : ∀ n, νn n = volume.withDensity (g n))
    (ht : ∀ᵐ x ∂(volume : Measure ℝ), Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    ConvergesInTotalVariation νn ν := by
  let η (n : ℕ) := volume.withDensity (fun x => min (g n x) (f x))
  have hle (n : ℕ) : η n ≤ νn n := by
    rw [hνn n]
    exact withDensity_mono (ae_of_all _ fun x => min_le_left _ _)
  have hle' (n : ℕ) : η n ≤ ν := by
    rw [hν]
    exact withDensity_mono (ae_of_all _ fun x => min_le_right _ _)
  have hmass : (∫⁻ x, f x) = 1 := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] using
      (congrArg (fun m : Measure ℝ => m univ) hν).symm
  have hlim : Tendsto (fun n => η n univ) atTop (𝓝 1) := by
    simp only [η, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hmass]
    exact tendsto_lintegral_of_dominated_convergence f (fun n => (hg n).min hf)
      (fun n => ae_of_all _ fun _ => min_le_right _ _) (by simp [hmass])
      (ht.mono fun x hx => by
        have hh : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)) := tendsto_const_nhds
        simpa only [min_self] using hx.min hh)
  have hlim' : Tendsto (fun n => (η n).real univ) atTop (𝓝 1) := by
    simpa only [measureReal_def, ENNReal.toReal_one, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
  intro ε hε
  filter_upwards [hlim'.eventually_const_lt (sub_lt_self 1 hε)] with n hn
  intro A hA
  letI : IsFiniteMeasure (η n) := ⟨lt_of_le_of_lt (hle' n univ) (measure_lt_top ν univ)⟩
  have hcomp := measureReal_add_measureReal_compl (μ := η n) hA
  have hcompn := measureReal_add_measureReal_compl (μ := νn n) hA
  have hcomp' := measureReal_add_measureReal_compl (μ := ν) hA
  have h₁ (s : Set ℝ) : (η n).real s ≤ (νn n).real s :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hle n s)
  have h₂ (s : Set ℝ) : (η n).real s ≤ ν.real s :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hle' n s)
  have hN : (νn n).real univ = 1 := by simp [measureReal_def]
  have hV : ν.real univ = 1 := by simp [measureReal_def]
  rw [hN] at hcompn
  rw [hV] at hcomp'
  simp only [abs_lt]
  constructor <;> linarith [h₁ A, h₁ Aᶜ, h₂ A, h₂ Aᶜ]

private theorem tv_of_logConcave_cdf {νn : ℕ → Measure ℝ} {ν : Measure ℝ}
    [∀ n, IsProbabilityMeasure (νn n)] [IsProbabilityMeasure ν]
    (hp : ∀ x, 0 < cdfReal ν x) (hpn : ∀ n x, 0 < cdfReal (νn n) x)
    (hcn : ∀ n, ConcaveOn ℝ univ (Real.log ∘ cdfReal (νn n)))
    (hw : ∀ x, Tendsto (fun n => cdfReal (νn n) x) atTop (𝓝 (cdfReal ν x))) :
    ConvergesInTotalVariation νn ν := by
  let f := Real.log ∘ cdfReal ν
  let g (n : ℕ) := Real.log ∘ cdfReal (νn n)
  have hlog (x : ℝ) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) :=
    (Real.continuousAt_log (hp x).ne').tendsto.comp (hw x)
  have hc : ConcaveOn ℝ univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    exact le_of_tendsto_of_tendsto' (((hlog x).const_mul a).add ((hlog y).const_mul b))
      (hlog (a • x + b • y)) (fun n => (hcn n).2 hx hy ha hb hab)
  have hMon (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ x, 0 < cdfReal ρ x) :
      Monotone (Real.log ∘ cdfReal ρ) :=
    fun x y hxy => Real.log_le_log (hρ x) (cdfReal_mono ρ hxy)
  have hlip {ρ : Measure ℝ} (hρ : ∀ x, 0 < cdfReal ρ x)
      (hconc : ConcaveOn ℝ univ (Real.log ∘ cdfReal ρ)) : LocallyLipschitz (cdfReal ρ) := by
    have he : Real.exp ∘ Real.log ∘ cdfReal ρ = cdfReal ρ :=
      funext fun x => Real.exp_log (hρ x)
    rw [← he]
    exact (Real.contDiff_exp : ContDiff ℝ 1 Real.exp).locallyLipschitz.comp hconc.locallyLipschitz
  have hder {ρ : Measure ℝ} (hρ : ∀ x, 0 < cdfReal ρ x) {x : ℝ}
      (hd : DifferentiableAt ℝ (Real.log ∘ cdfReal ρ) x) :
      deriv (cdfReal ρ) x = cdfReal ρ x * deriv (Real.log ∘ cdfReal ρ) x := by
    have he : (fun y => Real.exp ((Real.log ∘ cdfReal ρ) y)) = cdfReal ρ :=
      funext fun y => Real.exp_log (hρ y)
    have hh := hd.hasDerivAt.exp
    rw [he] at hh
    simpa only [Function.comp_apply, Real.exp_log (hρ x)] using hh.deriv
  refine tv_of_ae_density (measurable_deriv _).ennreal_ofReal
    (fun n => (measurable_deriv _).ennreal_ofReal)
    (cdfReal_eq_density ν (hlip hp hc)) (fun n => cdfReal_eq_density _ (hlip (hpn n) (hcn n))) ?_
  filter_upwards [(hMon ν hp).ae_differentiableAt,
    ae_all_iff.2 (fun n => (hMon (νn n) (hpn n)).ae_differentiableAt)] with x hx hnx
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  simp only [hder hp hx, hder (hpn _) (hnx _)]
  exact (hw x).mul (deriv_tendsto_of_concave hcn hnx hx hlog)

private noncomputable def scaledCoord (n : ℕ) (x : Fin (n + 1) → ℝ) : ℝ :=
  let N : ℝ := ↑(n + 1 : ℕ)
  N ^ (1 / 6 : ℝ) * (x (Fin.last n) - Real.sqrt (2 * N))

private theorem scaledCoord_continuous (n : ℕ) : Continuous (scaledCoord n) := by
  unfold scaledCoord
  fun_prop

private noncomputable def cappedDensity (n : ℕ) : ((Fin (n + 1) → ℝ) × ℝ) → ℝ≥0∞ :=
  {p | scaledCoord n p.1 ≤ p.2}.indicator (fun p => orderedGUEDensity (n + 1) p.1)

private theorem cappedDensity_measurable (n : ℕ) : Measurable (cappedDensity n) :=
  ((orderedGUEDensity_measurable _).comp measurable_fst).indicator
    (measurableSet_le ((scaledCoord_continuous n).measurable.comp measurable_fst) measurable_snd)

private theorem cappedDensity_logConcave (n : ℕ) : LogConcave (cappedDensity n) := by
  intro x y t ht₀ ht₁
  unfold cappedDensity
  by_cases hx : scaledCoord n x.1 ≤ x.2
  · by_cases hy : scaledCoord n y.1 ≤ y.2
    · have he : scaledCoord n ((1 - t) • x.1 + t • y.1) =
          (1 - t) * scaledCoord n x.1 + t * scaledCoord n y.1 := by
        simp only [scaledCoord, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hxy : scaledCoord n (((1 - t) • x + t • y).1) ≤
          ((1 - t) • x + t • y).2 := by
        change scaledCoord n ((1 - t) • x.1 + t • y.1) ≤ (1 - t) * x.2 + t * y.2
        rw [he]
        exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁.le))
          (mul_le_mul_of_nonneg_left hy ht₀.le)
      rw [indicator_of_mem (show x ∈ {p | scaledCoord n p.1 ≤ p.2} from hx),
        indicator_of_mem (show y ∈ {p | scaledCoord n p.1 ≤ p.2} from hy),
        indicator_of_mem (show (1 - t) • x + t • y ∈ {p | scaledCoord n p.1 ≤ p.2} from hxy)]
      exact orderedGUEDensity_logConcave _ x.1 y.1 t ht₀ ht₁
    · rw [indicator_of_notMem (show y ∉ {p | scaledCoord n p.1 ≤ p.2} from hy),
        ENNReal.zero_rpow_of_pos ht₀, mul_zero]
      exact bot_le
  · rw [indicator_of_notMem (show x ∉ {p | scaledCoord n p.1 ≤ p.2} from hx),
      ENNReal.zero_rpow_of_pos (sub_pos.mpr ht₁), zero_mul]
    exact bot_le

private noncomputable def gueMass (n : ℕ) : ℝ≥0∞ :=
  (volume.withDensity (orderedGUEDensity (n + 1))) univ

private theorem scaledLaw_apply (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    scaledLargestEigenvalueLaw n A = (gueMass n)⁻¹ *
      (volume.withDensity (orderedGUEDensity (n + 1))) (scaledCoord n ⁻¹' A) := by
  change ((gueMass n)⁻¹ • volume.withDensity (orderedGUEDensity (n + 1))).map (scaledCoord n) A = _
  rw [Measure.map_apply (scaledCoord_continuous n).measurable hA, Measure.smul_apply]
  rfl

private theorem scaledLaw_Iic (n : ℕ) (s : ℝ) :
    scaledLargestEigenvalueLaw n (Iic s) = (gueMass n)⁻¹ * ∫⁻ x, cappedDensity n (x, s) := by
  rw [scaledLaw_apply n measurableSet_Iic, withDensity_apply _
    ((scaledCoord_continuous n).measurable measurableSet_Iic)]
  congr 1
  exact (lintegral_indicator ((scaledCoord_continuous n).measurable
    (measurableSet_Iic (a := s))) (orderedGUEDensity (n + 1))).symm

private theorem scaledLaw_Iic_logConcave (n : ℕ) :
    LogConcave (fun s => scaledLargestEigenvalueLaw n (Iic s)) := by
  simp only [scaledLaw_Iic]
  refine logConcave_mul ?_ (logConcave_lintegral_fin (n + 1)
    (cappedDensity_measurable n) (cappedDensity_logConcave n))
  intro x y t ht₀ ht₁
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr ht₁.le) ht₀.le, sub_add_cancel, ENNReal.rpow_one]

private theorem scaledLaw_Iic_pos (n : ℕ) (hN : gueMass n ≠ ∞) (s : ℝ) :
    0 < scaledLargestEigenvalueLaw n (Iic s) := by
  rw [scaledLaw_Iic]
  apply pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr hN) ?_)
  apply pos_iff_ne_zero.mp
  have hm : Measurable (fun x => cappedDensity n (x, s)) :=
    (cappedDensity_measurable n).comp measurable_prodMk_right
  rw [lintegral_pos_iff_support hm]
  let U : Set (Fin (n + 1) → ℝ) := {x | StrictMono x} ∩ {x | scaledCoord n x < s}
  have ho : IsOpen U := by
    refine IsOpen.inter ?_ (isOpen_lt (scaledCoord_continuous n) continuous_const)
    have he : ({x : Fin (n + 1) → ℝ | StrictMono x}) =
        ⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1), {x | i < j → x i < x j} := by
      ext x
      simp [StrictMono]
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases hij : i < j
    · simpa only [hij, true_implies] using
        isOpen_lt (continuous_apply i : Continuous fun x : Fin (n + 1) → ℝ => x i)
          (continuous_apply j)
    · simp [hij]
  have hne : U.Nonempty := by
    let c : ℝ := (↑(n + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ)
    let b : ℝ := Real.sqrt (2 * (↑(n + 1 : ℕ) : ℝ))
    have hc : 0 < c := by dsimp [c]; positivity
    refine ⟨fun i => (i.val : ℝ) - n + b + s / c - 1, ?_, ?_⟩
    · intro i j hij
      have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
      dsimp
      linarith only [hij']
    · change c * (((Fin.last n).val : ℝ) - n + b + s / c - 1 - b) < s
      have he : c * (s / c) = s := by field_simp
      simp only [Fin.val_last]
      calc
        _ = c * (s / c) - c := by ring
        _ < s := by linarith only [he, hc]
  refine lt_of_lt_of_le (ho.measure_pos volume hne) (measure_mono ?_)
  intro x hx
  have hx' : StrictMono x ∧ scaledCoord n x < s := hx
  rw [Function.mem_support, cappedDensity, indicator_of_mem
    (show (x, s) ∈ {p | scaledCoord n p.1 ≤ p.2} from hx'.2.le), orderedGUEDensity_eq]
  refine mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)) ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hj' := sub_pos.mpr (hx'.1 (Finset.mem_Ioi.mp hj))
  rw [max_eq_left hj'.le]
  exact ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hj')

theorem OMA.solution : type_of% @OMA.S_mo_397941.main := by
  intro μ _ hμ hw
  have hp (s : ℝ) : 0 < cdfReal μ s := by
    obtain ⟨q, _, hq⟩ := hμ
    change 0 < μ.real (Iic s)
    rw [hq]
    exact Real.exp_pos _
  have he : ∀ᶠ n in atTop, 0 < cdfReal (scaledLargestEigenvalueLaw n) 0 :=
    (hw 0).eventually_const_lt (hp 0)
  obtain ⟨k, hk⟩ := eventually_atTop.mp he
  let νn (n : ℕ) := scaledLargestEigenvalueLaw (n + k)
  have hmass (n : ℕ) (hn : k ≤ n) : gueMass n ≠ 0 ∧ gueMass n ≠ ∞ := by
    have hne : scaledLargestEigenvalueLaw n (Iic 0) ≠ 0 := by
      intro hz
      simpa [cdfReal, measureReal_def, hz] using hk n hn
    rw [scaledLaw_apply n measurableSet_Iic] at hne
    refine ⟨fun hz => hne ?_, fun hz => hne ?_⟩
    · have hzero : volume.withDensity (orderedGUEDensity (n + 1)) = 0 :=
        Measure.measure_univ_eq_zero.mp hz
      simp [hzero]
    · simp [hz]
  letI (n : ℕ) : IsProbabilityMeasure (νn n) := by
    have hn := hmass (n + k) (by omega)
    refine ⟨?_⟩
    change scaledLargestEigenvalueLaw (n + k) univ = 1
    rw [scaledLaw_apply _ MeasurableSet.univ, preimage_univ]
    exact ENNReal.inv_mul_cancel hn.1 hn.2
  have hpn (n : ℕ) (x : ℝ) : 0 < cdfReal (νn n) x :=
    ENNReal.toReal_pos (scaledLaw_Iic_pos _ (hmass _ (by omega)).2 x).ne'
      (measure_ne_top (νn n) _)
  have hcn (n : ℕ) : ConcaveOn ℝ univ (Real.log ∘ cdfReal (νn n)) :=
    concave_log_of_logConcave (scaledLaw_Iic_logConcave _) convex_univ (fun x _ => hpn n x)
      (fun _ _ => measure_ne_top (νn n) _)
  have hwn (x : ℝ) : Tendsto (fun n => cdfReal (νn n) x) atTop (𝓝 (cdfReal μ x)) :=
    (hw x).comp (tendsto_add_atTop_nat k)
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tv_of_logConcave_cdf hp hpn hcn hwn ε hε)
  refine eventually_atTop.mpr ⟨M + k, fun n hn => ?_⟩
  have h := hM (n - k) (by omega)
  simpa only [νn, Nat.sub_add_cancel (show k ≤ n by omega)] using h
