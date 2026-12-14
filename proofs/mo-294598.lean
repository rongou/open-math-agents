import OMAStatements.S_mo_294598
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_294598.main := by
  intro U₀ U₁ ρ ρ' hU₀ hU hρ₀ hρ₁ hderiv hcont
  have hU₁ : 0 < U₁ := lt_trans hU₀ hU
  have hL_pos : 0 < Real.log (U₁ / U₀) := Real.log_pos ((one_lt_div hU₀).mpr hU)
  set L : ℝ := Real.log (U₁ / U₀) with hL_def
  set c : ℝ := -(1 / L) with hc_def
  have hlog_int : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫ t in a..b, (1 : ℝ) / t = Real.log (b / a) := by
    intro a b ha hab
    have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt Real.log ((1 : ℝ) / t) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha ht.1)
      simpa [one_div] using Real.hasDerivAt_log ht0
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.div continuousOn_id
        (fun t ht => ne_of_gt (lt_of_lt_of_le ha ht.1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
      ← Real.log_div (ne_of_gt (lt_of_lt_of_le ha hab)) (ne_of_gt ha)]
  have hρ_int : ∫ t in U₀..U₁, ρ' t = -1 := by
    have hd : ∀ t ∈ Set.uIcc U₀ U₁, HasDerivAt ρ (ρ' t) t := by
      intro t ht; rw [Set.uIcc_of_le hU.le] at ht; exact hderiv t ht
    have hci : IntervalIntegrable ρ' MeasureTheory.volume U₀ U₁ := by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le hU.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci, hρ₁, hρ₀]
    ring
  have hint1 : IntervalIntegrable (fun t : ℝ => t * (ρ' t) ^ 2) MeasureTheory.volume U₀ U₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hU.le]
    exact continuousOn_id.mul (hcont.pow 2)
  have hint2 : IntervalIntegrable (fun t : ℝ => 2 * c * ρ' t) MeasureTheory.volume U₀ U₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hU.le]
    exact continuousOn_const.mul hcont
  have hint3 : IntervalIntegrable (fun t : ℝ => c ^ 2 * ((1 : ℝ) / t)) MeasureTheory.volume U₀ U₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hU.le]
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun t ht => ne_of_gt (lt_of_lt_of_le hU₀ ht.1)))
  have hident : ∫ t in U₀..U₁, t * (ρ' t - c / t) ^ 2 =
      (∫ t in U₀..U₁, t * (ρ' t) ^ 2) - 1 / L := by
    have heq : Set.EqOn (fun t : ℝ => t * (ρ' t - c / t) ^ 2)
        (fun t : ℝ => t * (ρ' t) ^ 2 - 2 * c * ρ' t + c ^ 2 * ((1 : ℝ) / t))
        (Set.uIcc U₀ U₁) := by
      intro t ht
      rw [Set.uIcc_of_le hU.le] at ht
      have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hU₀ ht.1)
      field_simp [ht0]
      ring
    rw [intervalIntegral.integral_congr heq]
    rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hρ_int, hlog_int U₀ U₁ hU₀ hU.le, ← hL_def, hc_def]
    field_simp [hL_pos.ne']
    ring
  have hnonneg : ∀ t ∈ Set.Icc U₀ U₁, 0 ≤ t * (ρ' t - c / t) ^ 2 := by
    intro t ht
    exact mul_nonneg (lt_of_lt_of_le hU₀ ht.1).le (sq_nonneg _)
  have hcont_sq : ContinuousOn (fun t : ℝ => t * (ρ' t - c / t) ^ 2) (Set.Icc U₀ U₁) := by
    refine continuousOn_id.mul ?_
    refine (hcont.sub ?_).pow 2
    exact continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le hU₀ ht.1))
  have hint_nonneg : 0 ≤ ∫ t in U₀..U₁, t * (ρ' t - c / t) ^ 2 :=
    intervalIntegral.integral_nonneg hU.le hnonneg
  constructor
  · linarith
  · constructor
    · intro heq_val t ht
      have hzero : ∫ s in U₀..U₁, s * (ρ' s - c / s) ^ 2 = 0 := by linarith
      have hpoint : ∀ s ∈ Set.Icc U₀ U₁, ρ' s = c / s := by
        intro s hs
        by_contra hne
        have hpos : 0 < s * (ρ' s - c / s) ^ 2 :=
          mul_pos (lt_of_lt_of_le hU₀ hs.1) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
        have hgt : 0 < ∫ x in U₀..U₁, x * (ρ' x - c / x) ^ 2 :=
          intervalIntegral.integral_pos hU hcont_sq
            (fun x hx => hnonneg x ⟨hx.1.le, hx.2⟩) ⟨s, hs, hpos⟩
        linarith
      have ht_pos : 0 < t := lt_of_lt_of_le hU₀ ht.1
      have hsub : Set.uIcc t U₁ ⊆ Set.Icc U₀ U₁ := by
        rw [Set.uIcc_of_le ht.2]
        intro s hs; exact ⟨le_trans ht.1 hs.1, hs.2⟩
      have hd_sub : ∀ s ∈ Set.uIcc t U₁, HasDerivAt ρ (c * ((1 : ℝ) / s)) s := by
        intro s hs
        have hsI := hsub hs
        have hd0 := hderiv s hsI
        rw [hpoint s hsI] at hd0
        simpa [div_eq_mul_inv] using hd0
      have hc_sub : ContinuousOn (fun s : ℝ => c * ((1 : ℝ) / s)) (Set.uIcc t U₁) := by
        rw [Set.uIcc_of_le ht.2]
        exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
          (fun s hs => ne_of_gt (lt_of_lt_of_le ht_pos hs.1)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sub hc_sub.intervalIntegrable
      rw [intervalIntegral.integral_const_mul, hlog_int t U₁ ht_pos ht.2, hρ₁] at hftc
      rw [hc_def] at hftc
      field_simp [hL_pos.ne'] at hftc ⊢
      linarith
    · intro hρ_eq
      have hpoint : ∀ t ∈ Set.Icc U₀ U₁, ρ' t = c / t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hU₀ ht.1
        have hρ0_deriv : HasDerivAt (fun x : ℝ => Real.log (U₁ / x) / L) (c / t) t := by
          have h1 : HasDerivAt (fun x : ℝ => (Real.log U₁ - Real.log x) / L) (c / t) t := by
            have hlog := (hasDerivAt_const t (Real.log U₁)).sub (Real.hasDerivAt_log ht_pos.ne')
            have hdiv := hlog.div_const L
            refine hdiv.congr_deriv ?_
            rw [hc_def]
            field_simp [ht_pos.ne', hL_pos.ne']
            ring
          refine h1.congr_of_eventuallyEq ?_
          filter_upwards [Filter.eventually_mem_set.mpr (Ioi_mem_nhds ht_pos)] with x hx
          rw [Real.log_div hU₁.ne' (ne_of_gt hx)]
        have hderiv_within : HasDerivWithinAt ρ (ρ' t) (Set.Icc U₀ U₁) t :=
          (hderiv t ht).hasDerivWithinAt
        have hderiv0_within : HasDerivWithinAt (fun x : ℝ => Real.log (U₁ / x) / L)
            (c / t) (Set.Icc U₀ U₁) t :=
          hρ0_deriv.hasDerivWithinAt
        have heq_within : HasDerivWithinAt ρ (c / t) (Set.Icc U₀ U₁) t :=
          hderiv0_within.congr (fun x hx => hρ_eq x hx) (hρ_eq t ht)
        exact (hderiv_within.derivWithin (uniqueDiffOn_Icc hU t ht)).symm.trans
          (heq_within.derivWithin (uniqueDiffOn_Icc hU t ht))
      have hzero : ∫ t in U₀..U₁, t * (ρ' t - c / t) ^ 2 = 0 := by
        have hcongr : Set.EqOn (fun t : ℝ => t * (ρ' t - c / t) ^ 2) (fun _ => (0 : ℝ))
            (Set.uIcc U₀ U₁) := by
          intro t ht
          rw [Set.uIcc_of_le hU.le] at ht
          simp [hpoint t ht]
        rw [intervalIntegral.integral_congr hcongr]
        simp
      linarith
