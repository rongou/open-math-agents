import OMAStatements.S_mo_497566

open OMA.S_mo_497566
open MeasureTheory ProbabilityTheory Metric Filter Set Function
open scoped NNReal ENNReal Topology

private theorem ratio_meas {A : Type*} [MeasurableSpace A]
    (ν : A → Measure ℝ) (hm : Measurable ν)
    (hf : ∀ a, IsFiniteMeasure (ν a)) (r : ℝ) :
    Measurable (fun p : A × ℝ => intervalRatio (ν p.1) p.2 r) := by
  let κ : Kernel (A × ℝ) ℝ := ⟨ν ∘ Prod.fst, hm.comp measurable_fst⟩
  have hs : MeasurableSet {p : (A × ℝ) × ℝ | dist p.1.2 p.2 ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  have h := Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hs
    (fun a => hf a.1)
  simp only [intervalRatio, Real.volume_closedBall]
  exact (show Measurable (fun p : A × ℝ => ν p.1 (closedBall p.2 r)) by
    convert h using 1
    ext p
    congr 1
    ext y
    simp [Metric.mem_closedBall, dist_comm]).div_const _

private theorem compact_le_ratio (ν : Measure ℝ) [IsFiniteMeasure ν]
    (s : Set ℝ) (hs : IsCompact s) (r : ℝ) (hr : 0 < r) :
    ν s ≤ ∫⁻ x in cthickening r s, intervalRatio ν x r := by
  let d := ENNReal.ofReal (2 * r)
  let t : Set (ℝ × ℝ) := {p | dist p.1 p.2 ≤ r}
  have ht : MeasurableSet t := measurableSet_le (by fun_prop) measurable_const
  let F : ℝ → ℝ → ℝ≥0∞ := fun x y => t.indicator (fun _ => d⁻¹) (x,y)
  have hm : Measurable (uncurry F) := measurable_const.indicator ht
  have hx (x : ℝ) : (∫⁻ y, F x y ∂ν) = intervalRatio ν x r := by
    have he : F x = (closedBall x r).indicator (fun _ => d⁻¹) := by
      ext y
      simp [F, t, Set.indicator, Set.piecewise, Metric.mem_closedBall, dist_comm]
    rw [he, lintegral_indicator_const measurableSet_closedBall, intervalRatio,
      Real.volume_closedBall, div_eq_mul_inv, mul_comm]
  have hy (y : ℝ) (hys : y ∈ s) :
      (∫⁻ x in cthickening r s, F x y) = 1 := by
    have he : (fun x => F x y) = (closedBall y r).indicator (fun _ => d⁻¹) := by
      ext x
      simp [F, t, Set.indicator, Set.piecewise, Metric.mem_closedBall]
    have hsub : closedBall y r ⊆ cthickening r s := by
      rw [hs.cthickening_eq_biUnion_closedBall hr.le]
      exact subset_biUnion_of_mem (u := fun x => closedBall x r) hys
    rw [he, lintegral_indicator_const measurableSet_closedBall,
      Measure.restrict_apply measurableSet_closedBall, inter_eq_left.mpr hsub,
      Real.volume_closedBall]
    exact ENNReal.inv_mul_cancel (by simp [d, hr]) ENNReal.ofReal_ne_top
  calc
    ν s = ∫⁻ y, 1 ∂ν.restrict s := by simp [hs.isClosed.measurableSet]
    _ = ∫⁻ y in s, (∫⁻ x in cthickening r s, F x y) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hs.isClosed.measurableSet] with y hy'
      exact (hy y hy').symm
    _ = ∫⁻ x in cthickening r s, ∫⁻ y, F x y ∂ν.restrict s :=
      (lintegral_lintegral_swap (μ := volume.restrict (cthickening r s)) (ν := ν.restrict s) hm.aemeasurable).symm
    _ ≤ ∫⁻ x in cthickening r s, intervalRatio ν x r := by
      apply lintegral_mono
      intro x
      change (∫⁻ y, F x y ∂ν.restrict s) ≤ intervalRatio ν x r
      rw [← hx]
      exact lintegral_mono' Measure.restrict_le_self le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_497566.main := by
  intro Ω _ P _ μ hμ hmean hbound
  classical
  have hfin : ∀ᵐ ω ∂P, μ ω univ < ⊤ := by
    apply ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp hμ)
    change (∫⁻ ω, μ ω univ ∂P) ≠ ⊤
    rw [hmean univ MeasurableSet.univ]
    simp
  let ν : Ω → Measure ℝ := fun ω => if μ ω univ < ⊤ then μ ω else 0
  have hν : Measurable ν := hμ.ite
    (measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hμ)
      measurable_const) measurable_const
  have hνfin (ω : Ω) : IsFiniteMeasure (ν ω) := by
    by_cases h : μ ω univ < ⊤
    · exact ⟨by simpa [ν, h]⟩
    · simpa only [ν,h,if_false] using (inferInstance : IsFiniteMeasure (0 : Measure ℝ))
  have heq : ∀ᵐ ω ∂P, ν ω = μ ω := hfin.mono (fun ω h => by simp [ν, h])
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨r, _, hr, hrt⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  let f (n : ℕ) (ω : Ω) (x : ℝ) := intervalRatio (ν ω) x (r n)
  have hm (n : ℕ) : Measurable (uncurry (f n)) := ratio_meas ν hν hνfin _
  let E (m n : ℕ) (ω : Ω) := ∫⁻ x in closedBall (0 : ℝ) m, f n ω x * f n ω x
  have hE (m n : ℕ) : Measurable (E m n) := ((hm n).mul (hm n)).lintegral_prod_right'
  have hEB (m : ℕ) : ∀ᶠ n in atTop, (∫⁻ ω, E m n ω ∂P) ≤
      (C : ℝ≥0∞) * volume (closedBall (0 : ℝ) m) := by
    filter_upwards [hrt.eventually hC] with n hn
    unfold E
    rw [lintegral_lintegral_swap ((hm n).mul (hm n)).aemeasurable]
    calc
      _ ≤ ∫⁻ x in closedBall (0 : ℝ) (m : ℝ), (C : ℝ≥0∞) := by
        apply lintegral_mono
        intro x
        change (∫⁻ ω, f n ω x * f n ω x ∂P) ≤ (C : ℝ≥0∞)
        refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hn x x)
        filter_upwards [heq] with ω hω
        simp [f, hω]
      _ = _ := by simp [Measure.restrict_apply, measurableSet_closedBall]
  have hgood (m : ℕ) : ∀ᵐ ω ∂P, liminf (fun n => E m n ω) atTop < ⊤ := by
    apply ae_lt_top (Measurable.liminf (hE m))
    apply ne_top_of_le_ne_top _ ((lintegral_liminf_le (hE m)).trans
      (liminf_le_of_frequently_le' (hEB m).frequently))
    simp [Real.volume_closedBall, ENNReal.mul_ne_top]
  rw [← ae_all_iff] at hgood
  filter_upwards [heq, hgood] with ω hω hgood
  rw [← hω]
  letI := hνfin ω
  refine ⟨(ν ω).rnDeriv volume, Measure.measurable_rnDeriv _ _,
    Measure.withDensity_rnDeriv_eq _ _ ?_⟩
  apply Measure.AbsolutelyContinuous.mk
  intro u hu hu0
  rw [hu.measure_eq_iSup_isCompact]
  apply le_antisymm _ bot_le
  refine iSup_le fun s => iSup_le fun hsu => iSup_le fun hs => ?_
  have hs0 : volume s = 0 := measure_mono_null hsu hu0
  obtain ⟨a, ha⟩ := hs.isBounded.subset_ball (0 : ℝ)
  obtain ⟨m, hm'⟩ := exists_nat_gt a
  have hsub : s ⊆ ball (0 : ℝ) (m : ℝ) := ha.trans (ball_subset_ball hm'.le)
  obtain ⟨δ, hδ, hδsub⟩ := hs.exists_cthickening_subset_open isOpen_ball hsub
  obtain ⟨B, hB, hBt⟩ := exists_between (hgood m)
  have hfq : ∃ᶠ n in atTop, E m n ω < B := frequently_lt_of_liminf_lt (h := hB)
  have hsmall : ∀ᶠ n in atTop, r n < δ :=
    (hrt.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)
  have hb : ∃ᶠ n in atTop, (ν ω) s ≤
      B ^ (1 / 2 : ℝ) * volume (cthickening (r n) s) ^ (1 / 2 : ℝ) := by
    refine (hfq.and_eventually hsmall).mono fun n hn => ?_
    have hmeas : Measurable (f n ω) := (hm n).comp measurable_prodMk_left
    have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (volume.restrict (cthickening (r n) s))
      (p := 2) (q := 2) (by rw [Real.holderConjugate_iff]; norm_num)
      hmeas.aemeasurable (g := fun _ => 1) measurable_const.aemeasurable
    apply (compact_le_ratio (ν ω) s hs _ (hr n)).trans
    apply (show (∫⁻ x in cthickening (r n) s, f n ω x) ≤
      (∫⁻ x in cthickening (r n) s, f n ω x * f n ω x) ^ (1 / 2 : ℝ) *
        volume (cthickening (r n) s) ^ (1 / 2 : ℝ) by
      simpa [Pi.mul_apply, ENNReal.rpow_two, pow_two] using hHolder).trans
    gcongr
    refine (lintegral_mono_set (μ := volume) ?_).trans hn.1.le
    exact (cthickening_mono hn.2.le s).trans (hδsub.trans ball_subset_closedBall)
  have hlim : Tendsto (fun n => B ^ (1 / 2 : ℝ) *
      volume (cthickening (r n) s) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_measure_cthickening_of_isCompact (μ := volume) hs).comp
      (hrt.mono_right nhdsWithin_le_nhds)
    rw [hs0] at hh
    exact (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBt.ne) (by norm_num : 0 < (1 / 2 : ℝ))).comp hh
  exact ge_of_tendsto_of_frequently hlim hb
