import OMAStatements.S_mo_108398
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_108398.main := by
  open MeasureTheory in
  intro lam a f u u' hlam ha hcont_a hcont_f hcont_u' hdu hdau hu_per hau_per hmean
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hcont_u : ContinuousOn u (Set.Icc 0 1) := by
    intro x hx
    exact (hdu x hx).continuousAt.continuousWithinAt
  have hu_ii : IntervalIntegrable u volume 0 1 := by
    rw [← Set.uIcc_of_le h01] at hcont_u
    exact hcont_u.intervalIntegrable
  have hu'_ii : IntervalIntegrable u' volume 0 1 := by
    have hc : ContinuousOn u' (Set.uIcc 0 1) := by rwa [Set.uIcc_of_le h01]
    exact hc.intervalIntegrable
  have hu'_abs_ii : IntervalIntegrable (fun t => |u' t|) volume 0 1 := by
    have hc : ContinuousOn (fun t => |u' t|) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le h01]
      exact hcont_u'.abs
    exact hc.intervalIntegrable
  have hu'_sq_ii : IntervalIntegrable (fun t => u' t ^ 2) volume 0 1 := by
    have hc : ContinuousOn (fun t => u' t ^ 2) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le h01]
      exact hcont_u'.pow 2
    exact hc.intervalIntegrable
  have hu_sq_ii : IntervalIntegrable (fun t => u t ^ 2) volume 0 1 := by
    have hc : ContinuousOn (fun t => u t ^ 2) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le h01]
      exact hcont_u.pow 2
    exact hc.intervalIntegrable
  have hf_sq_ii : IntervalIntegrable (fun t => f t ^ 2) volume 0 1 := by
    have hc : ContinuousOn (fun t => f t ^ 2) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le h01]
      exact hcont_f.pow 2
    exact hc.intervalIntegrable
  have hfu_ii : IntervalIntegrable (fun t => f t * u t) volume 0 1 := by
    have hc : ContinuousOn (fun t => f t * u t) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le h01]
      exact hcont_f.mul hcont_u
    exact hc.intervalIntegrable
  have hau'2_ii : IntervalIntegrable (fun t => a t * u' t ^ 2) volume 0 1 := by
    have hc : ContinuousOn (fun t => a t * u' t ^ 2) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le h01]
      exact hcont_a.mul (hcont_u'.pow 2)
    exact hc.intervalIntegrable
  -- Step 1: u attains 0 at some x₀ ∈ [0, 1]
  have hx0_exists : ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, u x₀ = 0 := by
    have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
    rcases isCompact_Icc.exists_isMinOn hne hcont_u with ⟨xmin, hxmin_mem, hxmin⟩
    rcases isCompact_Icc.exists_isMaxOn hne hcont_u with ⟨xmax, hxmax_mem, hxmax⟩
    have hmin_le : u xmin ≤ 0 := by
      have hle : ∫ _t in (0 : ℝ)..1, u xmin ≤ ∫ t in (0 : ℝ)..1, u t :=
        intervalIntegral.integral_mono_on h01 intervalIntegrable_const hu_ii (fun t ht => hxmin ht)
      rw [intervalIntegral.integral_const, smul_eq_mul, hmean] at hle
      linarith
    have hmax_ge : 0 ≤ u xmax := by
      have hle : ∫ t in (0 : ℝ)..1, u t ≤ ∫ _t in (0 : ℝ)..1, u xmax :=
        intervalIntegral.integral_mono_on h01 hu_ii intervalIntegrable_const (fun t ht => hxmax ht)
      rw [intervalIntegral.integral_const, smul_eq_mul, hmean] at hle
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (u xmin) (u xmax) := ⟨hmin_le, hmax_ge⟩
    rcases le_total xmin xmax with hle | hle
    · have hsub : Set.Icc xmin xmax ⊆ Set.Icc 0 1 :=
        Set.Icc_subset_Icc hxmin_mem.1 hxmax_mem.2
      rcases intermediate_value_Icc hle (hcont_u.mono hsub) h0_mem with ⟨x₀, hx₀_mem, hx₀_eq⟩
      exact ⟨x₀, hsub hx₀_mem, hx₀_eq⟩
    · have hsub : Set.Icc xmax xmin ⊆ Set.Icc 0 1 :=
        Set.Icc_subset_Icc hxmax_mem.1 hxmin_mem.2
      rcases intermediate_value_Icc' hle (hcont_u.mono hsub) h0_mem with ⟨x₀, hx₀_mem, hx₀_eq⟩
      exact ⟨x₀, hsub hx₀_mem, hx₀_eq⟩
  rcases hx0_exists with ⟨x₀, hx₀_mem, hx₀_zero⟩
  -- Step 2: (∫_0^1 |u'|)² ≤ ∫_0^1 (u')²
  have hcs_abs : (∫ t in (0 : ℝ)..1, |u' t|) ^ 2 ≤ ∫ t in (0 : ℝ)..1, u' t ^ 2 := by
    set s : ℝ := ∫ t in (0 : ℝ)..1, |u' t|
    have hsq_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (|u' t| - s) ^ 2 :=
      intervalIntegral.integral_nonneg h01 (fun t _ => sq_nonneg _)
    have hexp : ∀ t, (|u' t| - s) ^ 2 = u' t ^ 2 - 2 * s * |u' t| + s ^ 2 := by
      intro t; rw [sub_sq, sq_abs]; ring
    simp_rw [hexp] at hsq_nonneg
    have h1 : IntervalIntegrable (fun t => u' t ^ 2 - 2 * s * |u' t|) volume 0 1 :=
      hu'_sq_ii.sub (hu'_abs_ii.const_mul (2 * s))
    rw [intervalIntegral.integral_add h1 intervalIntegrable_const,
      intervalIntegral.integral_sub hu'_sq_ii (hu'_abs_ii.const_mul (2 * s)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hsq_nonneg
    have hs : ∫ t in (0 : ℝ)..1, |u' t| = s := rfl
    rw [hs] at hsq_nonneg
    linarith
  -- Step 3: For every x ∈ [0, 1], |u x| ≤ ∫_0^1 |u'| ≤ √(∫_0^1 (u')²)
  have hu_le_L2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ Real.sqrt (∫ t in (0 : ℝ)..1, u' t ^ 2) := by
    intro x hx
    have hsub_uIcc : Set.uIcc x₀ x ⊆ Set.Icc 0 1 :=
      Set.uIcc_subset_Icc hx₀_mem hx
    have hftc : ∫ t in x₀..x, u' t = u x - u x₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hdu t (hsub_uIcc ht))
        ((hcont_u'.mono hsub_uIcc).intervalIntegrable)
    rw [hx₀_zero, sub_zero] at hftc
    have habs_le : |u x| ≤ ∫ t in (0 : ℝ)..1, |u' t| := by
      rw [← hftc]
      rcases le_total x₀ x with hle | hle
      · calc
          |∫ t in x₀..x, u' t| ≤ ∫ t in x₀..x, |u' t| :=
            intervalIntegral.abs_integral_le_integral_abs hle
          _ ≤ ∫ t in (0 : ℝ)..1, |u' t| := by
            have h1 : ∫ t in (0 : ℝ)..x₀, |u' t| ≥ 0 :=
              intervalIntegral.integral_nonneg hx₀_mem.1 (fun t _ => abs_nonneg _)
            have h2 : ∫ t in x..1, |u' t| ≥ 0 :=
              intervalIntegral.integral_nonneg hx.2 (fun t _ => abs_nonneg _)
            have hadd1 := intervalIntegral.integral_add_adjacent_intervals
              (hu'_abs_ii.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le h01]; exact hx₀_mem)))
              (hu'_abs_ii.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le h01]; exact hx₀_mem) (by rw [Set.uIcc_of_le h01]; exact hx)))
            have hadd2 := intervalIntegral.integral_add_adjacent_intervals
              (hu'_abs_ii.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le h01]; exact hx)))
              (hu'_abs_ii.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le h01]; exact hx) (Set.right_mem_uIcc)))
            linarith
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc
          |∫ t in x..x₀, u' t| ≤ ∫ t in x..x₀, |u' t| :=
            intervalIntegral.abs_integral_le_integral_abs hle
          _ ≤ ∫ t in (0 : ℝ)..1, |u' t| := by
            have h1 : ∫ t in (0 : ℝ)..x, |u' t| ≥ 0 :=
              intervalIntegral.integral_nonneg hx.1 (fun t _ => abs_nonneg _)
            have h2 : ∫ t in x₀..1, |u' t| ≥ 0 :=
              intervalIntegral.integral_nonneg hx₀_mem.2 (fun t _ => abs_nonneg _)
            have hadd1 := intervalIntegral.integral_add_adjacent_intervals
              (hu'_abs_ii.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le h01]; exact hx)))
              (hu'_abs_ii.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le h01]; exact hx) (by rw [Set.uIcc_of_le h01]; exact hx₀_mem)))
            have hadd2 := intervalIntegral.integral_add_adjacent_intervals
              (hu'_abs_ii.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le h01]; exact hx₀_mem)))
              (hu'_abs_ii.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le h01]; exact hx₀_mem) (Set.right_mem_uIcc)))
            linarith
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, |u' t| :=
      intervalIntegral.integral_nonneg h01 (fun t _ => abs_nonneg _)
    calc
      |u x| ≤ ∫ t in (0 : ℝ)..1, |u' t| := habs_le
      _ = Real.sqrt ((∫ t in (0 : ℝ)..1, |u' t|) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (∫ t in (0 : ℝ)..1, u' t ^ 2) := Real.sqrt_le_sqrt hcs_abs
  -- Step 4: Poincare inequality ∫_0^1 u² ≤ ∫_0^1 (u')²
  have hpoincare : ∫ t in (0 : ℝ)..1, u t ^ 2 ≤ ∫ t in (0 : ℝ)..1, u' t ^ 2 := by
    have hpw : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t ^ 2 ≤ ∫ s in (0 : ℝ)..1, u' s ^ 2 := by
      intro t ht
      have h1 := hu_le_L2 t ht
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, u' s ^ 2 :=
        intervalIntegral.integral_nonneg h01 (fun s _ => sq_nonneg _)
      have h2 := mul_self_le_mul_self (abs_nonneg (u t)) h1
      rw [← sq, ← sq, sq_abs, Real.sq_sqrt hnn] at h2
      exact h2
    have hle := intervalIntegral.integral_mono_on h01 hu_sq_ii intervalIntegrable_const hpw
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  -- Step 5: Periodic IBP: ∫_0^1 a (u')² = ∫_0^1 f u
  have hibp : ∫ t in (0 : ℝ)..1, a t * u' t ^ 2 = ∫ t in (0 : ℝ)..1, f t * u t := by
    have hprod_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => (a s * u' s) * u s) (a t * u' t ^ 2 - f t * u t) t := by
      intro t ht
      rw [Set.uIcc_of_le h01] at ht
      have hring : -f t * u t + a t * u' t * u' t = a t * u' t ^ 2 - f t * u t := by ring
      rw [← hring]
      exact (hdau t ht).mul (hdu t ht)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
      (hau'2_ii.sub hfu_ii)
    rw [intervalIntegral.integral_sub hau'2_ii hfu_ii, hu_per, hau_per, sub_self] at hftc
    linarith
  -- Step 6: Energy bound via Young's inequality
  have henergy : Real.sqrt (∫ t in (0 : ℝ)..1, u' t ^ 2) ≤
      (1 / lam) * Real.sqrt (∫ t in (0 : ℝ)..1, f t ^ 2) := by
    have hlower : lam * ∫ t in (0 : ℝ)..1, u' t ^ 2 ≤ ∫ t in (0 : ℝ)..1, a t * u' t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on h01 (hu'_sq_ii.const_mul lam) hau'2_ii
        (fun t ht => mul_le_mul_of_nonneg_right (ha t ht) (sq_nonneg _))
    have hyoung : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f t * u t ≤ (1 / (2 * lam)) * f t ^ 2 + (lam / 2) * u t ^ 2 := by
      intro t _
      have hsq : 0 ≤ (f t - lam * u t) ^ 2 := sq_nonneg _
      have h2lam : 0 < 2 * lam := by linarith
      have hmul : 2 * lam * (f t * u t) ≤ f t ^ 2 + lam ^ 2 * u t ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt h2lam)
      have h1 : 2 * lam * (f t * u t) / (2 * lam) = f t * u t := by
        field_simp [ne_of_gt hlam]
      have h2 : (f t ^ 2 + lam ^ 2 * u t ^ 2) / (2 * lam) =
          (1 / (2 * lam)) * f t ^ 2 + (lam / 2) * u t ^ 2 := by
        field_simp [ne_of_gt hlam]
      linarith
    have hupper : ∫ t in (0 : ℝ)..1, f t * u t ≤
        (1 / (2 * lam)) * (∫ t in (0 : ℝ)..1, f t ^ 2) +
        (lam / 2) * (∫ t in (0 : ℝ)..1, u t ^ 2) := by
      have hle := intervalIntegral.integral_mono_on h01 hfu_ii
        ((hf_sq_ii.const_mul (1 / (2 * lam))).add (hu_sq_ii.const_mul (lam / 2))) hyoung
      rw [intervalIntegral.integral_add (hf_sq_ii.const_mul _) (hu_sq_ii.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
      exact hle
    have hsq_bound : ∫ t in (0 : ℝ)..1, u' t ^ 2 ≤
        (1 / lam) ^ 2 * ∫ t in (0 : ℝ)..1, f t ^ 2 := by
      have h1 : (lam / 2) * ∫ t in (0 : ℝ)..1, u' t ^ 2 ≤
          (1 / (2 * lam)) * ∫ t in (0 : ℝ)..1, f t ^ 2 := by
        nlinarith [hlower, hibp, hupper, hpoincare]
      have hmul : lam * ((lam / 2) * ∫ t in (0 : ℝ)..1, u' t ^ 2) ≤
          lam * ((1 / (2 * lam)) * ∫ t in (0 : ℝ)..1, f t ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hlam)
      have hsimp1 : lam * ((1 / (2 * lam)) * ∫ t in (0 : ℝ)..1, f t ^ 2) =
          (1 / 2) * ∫ t in (0 : ℝ)..1, f t ^ 2 := by
        field_simp [ne_of_gt hlam]
      have hsimp2 : (1 / lam) ^ 2 * (lam ^ 2 * ∫ t in (0 : ℝ)..1, u' t ^ 2) =
          ∫ t in (0 : ℝ)..1, u' t ^ 2 := by
        field_simp [ne_of_gt hlam]
      have h2 : lam ^ 2 * ∫ t in (0 : ℝ)..1, u' t ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
        nlinarith [hmul, hsimp1]
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 / lam))
      linarith [h3, hsimp2]
    have hnn_f : 0 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 :=
      intervalIntegral.integral_nonneg h01 (fun t _ => sq_nonneg _)
    calc
      Real.sqrt (∫ t in (0 : ℝ)..1, u' t ^ 2)
          ≤ Real.sqrt ((1 / lam) ^ 2 * ∫ t in (0 : ℝ)..1, f t ^ 2) :=
            Real.sqrt_le_sqrt hsq_bound
      _ = Real.sqrt ((1 / lam) ^ 2) * Real.sqrt (∫ t in (0 : ℝ)..1, f t ^ 2) :=
            Real.sqrt_mul (sq_nonneg _) _
      _ = (1 / lam) * Real.sqrt (∫ t in (0 : ℝ)..1, f t ^ 2) := by
            rw [Real.sqrt_sq (by positivity)]
  intro x hx
  exact ⟨hu_le_L2 x hx, henergy⟩
