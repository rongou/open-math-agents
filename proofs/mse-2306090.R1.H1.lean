import OMAReductions.R_mse_2306090_R1
import Mathlib

open scoped BigOperators
open MeasureTheory Set

private lemma choose_neg_mul_neg_one_pow (b : ℝ) (n : ℕ) :
    Ring.choose (-b) n * (-1 : ℝ) ^ n =
      ∏ k ∈ Finset.range n, (b + (k : ℝ)) / ((k : ℝ) + 1) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-b) (n + 1)
    have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-b) n
    have hstep : (descPochhammer ℤ (n + 1)).smeval (-b) =
        (descPochhammer ℤ n).smeval (-b) * (-b - (n : ℝ)) := by
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast]
      simp [pow_one, pow_zero]
    rw [h1, h2] at hstep
    simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hstep
    have hfact_ne : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hchoose : Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - (n : ℝ)) / ((n : ℝ) + 1) := by
      apply eq_div_of_mul_eq hn1_ne
      apply mul_left_cancel₀ hfact_ne
      linarith
    rw [Finset.prod_range_succ, ← ih, hchoose, pow_succ]
    ring

private lemma hasSum_one_sub_rpow_neg (b w : ℝ) (hw : |w| < 1) :
    HasSum
      (fun n : ℕ => (∏ k ∈ Finset.range n, (b + (k : ℝ)) / ((k : ℝ) + 1)) * w ^ n)
      ((1 - w) ^ (-b)) := by
  have hmem : (-w : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs, abs_neg,
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hw
  have hsum := (@Real.one_add_rpow_hasFPowerSeriesOnBall_zero (-b)).hasSum hmem
  have h0 : (1 + (0 + -w) : ℝ) ^ (-b) = (1 - w) ^ (-b) := by ring_nf
  rw [h0] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [binomialSeries_apply, smul_eq_mul]
  have hprod : (List.ofFn (fun _ : Fin n => -w)).prod = (-w) ^ n := by
    simp
  rw [hprod]
  have hpow : (-w : ℝ) ^ n = (-1 : ℝ) ^ n * w ^ n := by
    rw [← mul_pow, neg_one_mul]
  rw [hpow, ← mul_assoc, choose_neg_mul_neg_one_pow]

private lemma summable_norm_binom_mul_pow (b z : ℝ) (hz : |z| < 1) :
    Summable
      (fun n : ℕ => |∏ k ∈ Finset.range n, (b + (k : ℝ)) / ((k : ℝ) + 1)| * |z| ^ n) := by
  have hmem : (-z : ℝ) ∈ Metric.eball (0 : ℝ) (binomialSeries ℝ (-b)).radius := by
    refine Metric.eball_subset_eball
      (@Real.one_add_rpow_hasFPowerSeriesOnBall_zero (-b)).r_le ?_
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs, abs_neg,
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hz
  have hsum := (binomialSeries ℝ (-b)).summable_norm_apply hmem
  refine hsum.congr fun n => ?_
  rw [binomialSeries_apply, smul_eq_mul]
  have hprod : (List.ofFn (fun _ : Fin n => -z)).prod = (-z) ^ n := by
    simp
  rw [hprod]
  have hpow : (-z : ℝ) ^ n = (-1 : ℝ) ^ n * z ^ n := by
    rw [← mul_pow, neg_one_mul]
  rw [hpow, ← mul_assoc, choose_neg_mul_neg_one_pow, Real.norm_eq_abs, abs_mul, abs_pow]

private lemma beta_moment_integral (x : ℝ) (hx : 0 < x) (n : ℕ) :
    (x + 1) * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ x =
      ∏ k ∈ Finset.range n, (((k : ℝ) + 1) / (2 + x + (k : ℝ))) := by
  have hx1_pos : 0 < x + 1 := by linarith
  have hx1_ne : x + 1 ≠ 0 := ne_of_gt hx1_pos
  have hcont_pow : ∀ m : ℕ, ContinuousOn (fun t : ℝ => t ^ m * (1 - t) ^ x) (Set.Icc 0 1) := by
    intro m
    refine (continuous_pow m).continuousOn.mul ?_
    exact (continuous_const.sub continuous_id).continuousOn.rpow_const fun t _ => Or.inr (le_of_lt hx)
  have hint_pow : ∀ m : ℕ, IntervalIntegrable (fun t : ℝ => t ^ m * (1 - t) ^ x) volume 0 1 := by
    intro m
    exact (hcont_pow m).intervalIntegrable_of_Icc zero_le_one
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.prod_empty]
    let F : ℝ → ℝ := fun t => -((1 - t) ^ (x + 1)) / (x + 1)
    have hcontF : ContinuousOn F (Set.Icc 0 1) := by
      refine (ContinuousOn.neg ?_).div_const _
      exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun t _ => Or.inr (le_of_lt hx1_pos)
    have hderivF : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F ((1 - t) ^ x) t := by
      intro t ht
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := h1.rpow_const (p := x + 1) (Or.inl (ne_of_gt h1mt))
      have h3 : HasDerivAt F (-((x + 1) * (1 - t) ^ (x + 1 - 1) * -1) / (x + 1)) t := by
        refine ((h2.neg).div_const (x + 1)).congr_deriv ?_
        ring
      refine h3.congr_deriv ?_
      have hsub : x + 1 - 1 = x := by ring
      rw [hsub]
      field_simp [hx1_ne]
    have hint0 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ x) volume 0 1 := by
      simpa using hint_pow 0
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcontF hderivF hint0
    rw [heval]
    simp only [F, sub_self, sub_zero, Real.zero_rpow hx1_ne, Real.one_rpow]
    field_simp [hx1_ne]
    ring
  | succ n ih =>
    let c1 : ℝ := 1 + ((n : ℝ) + 1) / (x + 1)
    let c2 : ℝ := ((n : ℝ) + 1) / (x + 1)
    let g : ℝ → ℝ := fun t => -(t ^ (n + 1) * (1 - t) ^ (x + 1)) / (x + 1)
    have hcontg : ContinuousOn g (Set.Icc 0 1) := by
      refine (ContinuousOn.neg ?_).div_const _
      refine (continuous_pow (n + 1)).continuousOn.mul ?_
      exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun t _ => Or.inr (le_of_lt hx1_pos)
    have hderivg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt g (c1 * (t ^ (n + 1) * (1 - t) ^ x) - c2 * (t ^ n * (1 - t) ^ x)) t := by
      intro t ht
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun s : ℝ => s ^ (n + 1)) (((n : ℝ) + 1) * t ^ n) t := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (n + 1) t
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := hlin.rpow_const (p := x + 1) (Or.inl (ne_of_gt h1mt))
      have h3 : HasDerivAt g
          (-(((n : ℝ) + 1) * t ^ n * (1 - t) ^ (x + 1) +
            t ^ (n + 1) * ((x + 1) * (1 - t) ^ (x + 1 - 1) * -1)) / (x + 1)) t := by
        refine (((h1.mul h2).neg).div_const (x + 1)).congr_deriv ?_
        ring
      refine h3.congr_deriv ?_
      have hrpow : (1 - t) ^ (x + 1) = (1 - t) ^ x * (1 - t) := by
        rw [Real.rpow_add h1mt, Real.rpow_one]
      have hsub : x + 1 - 1 = x := by ring
      rw [hrpow, hsub]
      dsimp only [c1, c2]
      rw [pow_succ]
      field_simp [hx1_ne]
      ring
    have hintg : IntervalIntegrable
        (fun t : ℝ => c1 * (t ^ (n + 1) * (1 - t) ^ x) - c2 * (t ^ n * (1 - t) ^ x)) volume 0 1 :=
      ((hint_pow (n + 1)).const_mul c1).sub ((hint_pow n).const_mul c2)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcontg hderivg hintg
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = 0 := by simp [g, Real.zero_rpow hx1_ne]
    rw [hg1, hg0, sub_self] at heval
    rw [intervalIntegral.integral_sub ((hint_pow (n + 1)).const_mul c1) ((hint_pow n).const_mul c2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at heval
    have hrel : c1 * ∫ t in (0 : ℝ)..1, t ^ (n + 1) * (1 - t) ^ x =
        c2 * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ x := sub_eq_zero.mp heval
    have hden_ne : 2 + x + (n : ℝ) ≠ 0 := by positivity
    rw [Finset.prod_range_succ, ← ih]
    have hc1 : c1 = (2 + x + (n : ℝ)) / (x + 1) := by
      dsimp only [c1]
      field_simp [hx1_ne]
      ring
    have hmul0 : (2 + x + (n : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (n + 1) * (1 - t) ^ x =
        ((n : ℝ) + 1) * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ x := by
      have := congrArg (fun u => (x + 1) * u) hrel
      rw [hc1] at this
      dsimp only [c2] at this
      field_simp [hx1_ne] at this
      linarith
    have hmul : (2 + x + (n : ℝ)) * ((x + 1) * ∫ t in (0 : ℝ)..1, t ^ (n + 1) * (1 - t) ^ x) =
        ((n : ℝ) + 1) * ((x + 1) * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ x) := by
      calc
        (2 + x + (n : ℝ)) * ((x + 1) * ∫ t in (0 : ℝ)..1, t ^ (n + 1) * (1 - t) ^ x)
            = (x + 1) * ((2 + x + (n : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (n + 1) * (1 - t) ^ x) := by
              ring
        _ = (x + 1) * (((n : ℝ) + 1) * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ x) := by rw [hmul0]
        _ = ((n : ℝ) + 1) * ((x + 1) * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ x) := by ring
    apply mul_left_cancel₀ hden_ne
    calc
      (2 + x + (n : ℝ)) * ((x + 1) * ∫ t in (0 : ℝ)..1, t ^ (n + 1) * (1 - t) ^ x)
          = ((n : ℝ) + 1) * ((x + 1) * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ x) := hmul
      _ = (2 + x + (n : ℝ)) *
          ((x + 1) * (∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ x) * (((n : ℝ) + 1) / (2 + x + (n : ℝ)))) := by
        field_simp [hden_ne]

private lemma hyp2F1_1_eq_integral (b x z : ℝ) (hx : 0 < x) (hz : |z| < 1) :
    OMA.S_mse_2306090.hyp2F1_1 b (2 + x) z =
      (x + 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ x * (1 - z * t) ^ (-b) := by
  let coeff : ℕ → ℝ := fun n => ∏ k ∈ Finset.range n, (b + (k : ℝ)) / ((k : ℝ) + 1)
  let F : ℕ → ℝ → ℝ := fun n t => (1 - t) ^ x * (coeff n * (z * t) ^ n)
  let bound : ℕ → ℝ → ℝ := fun n _ => |coeff n| * |z| ^ n
  let f : ℝ → ℝ := fun t => (1 - t) ^ x * (1 - z * t) ^ (-b)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    intro n
    have hcont : ContinuousOn (F n) (Set.Icc 0 1) := by
      refine ContinuousOn.mul ?_ ?_
      · exact (continuous_const.sub continuous_id).continuousOn.rpow_const
          fun t _ => Or.inr (le_of_lt hx)
      · exact (continuous_const.mul ((continuous_const.mul continuous_id).pow n)).continuousOn
    exact (hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ‖F n t‖ ≤ bound n t := by
    intro n
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := ht.2
    have h1mt0 : 0 ≤ 1 - t := by linarith
    have h1mt1 : 1 - t ≤ 1 := by linarith
    have hrpow_le : (1 - t) ^ x ≤ 1 := Real.rpow_le_one h1mt0 h1mt1 (le_of_lt hx)
    have hrpow_nn : 0 ≤ (1 - t) ^ x := Real.rpow_nonneg h1mt0 x
    have htpow_le : |t| ^ n ≤ 1 := by
      rw [abs_of_nonneg ht0]
      exact pow_le_one₀ ht0 ht1
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrpow_nn, abs_mul, abs_pow, abs_mul, mul_pow]
    calc
      (1 - t) ^ x * (|coeff n| * (|z| ^ n * |t| ^ n))
          ≤ 1 * (|coeff n| * (|z| ^ n * 1)) := by
            gcongr
      _ = |coeff n| * |z| ^ n := by ring
  have hsummable_bound : Summable (fun n : ℕ => |coeff n| * |z| ^ n) :=
    summable_norm_binom_mul_pow b z hz
  have hsum_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → Summable (fun n => bound n t) :=
    Filter.Eventually.of_forall fun _ _ => hsummable_bound
  have hint_bound : IntervalIntegrable (fun t => ∑' n, bound n t) volume (0 : ℝ) 1 := by
    simpa only [bound] using (intervalIntegrable_const (c := ∑' n, |coeff n| * |z| ^ n))
  have hhasSum_pt : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → HasSum (fun n => F n t) (f t) := by
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hzt : |z * t| < 1 := by
      rw [abs_mul, abs_of_pos ht.1]
      calc
        |z| * t ≤ |z| * 1 := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg z)
        _ = |z| := mul_one _
        _ < 1 := hz
    exact (hasSum_one_sub_rpow_neg b (z * t) hzt).mul_left ((1 - t) ^ x)
  have hhasSum_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    bound hmeas hbound hsum_bound hint_bound hhasSum_pt
  have hhasSum_scaled := hhasSum_int.mul_left (x + 1)
  rw [← hhasSum_scaled.tsum_eq]
  unfold OMA.S_mse_2306090.hyp2F1_1
  refine tsum_congr fun n => ?_
  have hterm : (∫ t in (0 : ℝ)..1, F n t) =
      coeff n * z ^ n * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ x := by
    have hfun : F n = fun t => (coeff n * z ^ n) * (t ^ n * (1 - t) ^ x) := by
      ext t
      dsimp only [F]
      rw [mul_pow]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hterm]
  have hrearr : (x + 1) * (coeff n * z ^ n * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ x) =
      coeff n * ((x + 1) * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ x) * z ^ n := by ring
  rw [hrearr, beta_moment_integral x hx n]
  congr 1
  dsimp only [coeff]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]

private lemma second_integral_subst (a x : ℝ) (ha : 2 < a) (hx : 0 < x) :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ x * (1 - (1 / (1 - a)) * u) ^ (-((1 - a) * x)) =
      (1 - 1 / a) * ∫ t in (0 : ℝ)..1, (1 - t) ^ x * (1 - t / a) ^ (-a * x - 2) := by
  have ha_pos : 0 < a := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have ha1_pos : 0 < a - 1 := by linarith
  have ha1_ne : a - 1 ≠ 0 := ne_of_gt ha1_pos
  have h1ma_ne : 1 - a ≠ 0 := by linarith
  let φ : ℝ → ℝ := fun t => (a - 1) * t / (a - t)
  let φ' : ℝ → ℝ := fun t => (a - 1) * a / (a - t) ^ 2
  let g : ℝ → ℝ := fun u => (1 - u) ^ x * (1 - (1 / (1 - a)) * u) ^ (-((1 - a) * x))
  have hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a - t := by
    intro t ht
    linarith [ht.2]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hden_ne : a - t ≠ 0 := ne_of_gt (hden_pos t ht)
    have hnum : HasDerivAt (fun s : ℝ => (a - 1) * s) (a - 1) t := by
      simpa using (hasDerivAt_id t).const_mul (a - 1)
    have hden : HasDerivAt (fun s : ℝ => a - s) (-1) t :=
      (hasDerivAt_id t).const_sub a
    have hq : HasDerivAt φ (((a - 1) * (a - t) - (a - 1) * t * -1) / (a - t) ^ 2) t :=
      hnum.div hden hden_ne
    refine hq.congr_deriv ?_
    dsimp only [φ']
    field_simp [hden_ne]
    ring
  have hcont_deriv : ContinuousOn φ' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_const.div ?_ fun t ht => pow_ne_zero 2 (ne_of_gt (hden_pos t ht))
    exact ((continuous_const.sub continuous_id).pow 2).continuousOn
  have hmap : φ '' Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro u ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hden : 0 < a - t := hden_pos t ht
    constructor
    · exact div_nonneg (mul_nonneg (le_of_lt ha1_pos) ht.1) (le_of_lt hden)
    · rw [div_le_one hden]
      nlinarith [ht.2]
  have hcont_g : ContinuousOn g (φ '' Set.uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.mono ?_ hmap
    refine ContinuousOn.mul ?_ ?_
    · exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun u _ => Or.inr (le_of_lt hx)
    · refine (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.rpow_const
        fun u hu => Or.inl ?_
      have hu0 : 0 ≤ u := hu.1
      have hpos : 0 < 1 - (1 / (1 - a)) * u := by
        have : 1 - (1 / (1 - a)) * u = 1 + u / (a - 1) := by
          field_simp [h1ma_ne, ha1_ne]
          ring
        rw [this]
        have : 0 ≤ u / (a - 1) := div_nonneg hu0 (le_of_lt ha1_pos)
        linarith
      exact ne_of_gt hpos
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_deriv hcont_g
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by
    dsimp only [φ]
    rw [mul_one, div_self ha1_ne]
  rw [hφ0, hφ1] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hden : 0 < a - t := hden_pos t ht
  have hden_ne : a - t ≠ 0 := ne_of_gt hden
  have hv_pos : 0 < 1 - t / a := by
    have : 1 - t / a = (a - t) / a := by field_simp [ha_ne]
    rw [this]
    exact div_pos hden ha_pos
  have hv_ne : 1 - t / a ≠ 0 := ne_of_gt hv_pos
  have h1mt_nn : 0 ≤ 1 - t := by linarith [ht.2]
  have h1mφ : 1 - φ t = (1 - t) / (1 - t / a) := by
    dsimp only [φ]
    field_simp [hden_ne, ha_ne, hv_ne]
    ring
  have h1pφ : 1 - (1 / (1 - a)) * φ t = (1 - t / a)⁻¹ := by
    dsimp only [φ]
    field_simp [h1ma_ne, hden_ne, ha_ne, hv_ne]
    ring
  have hφ'_eq : φ' t = (1 - 1 / a) * (1 - t / a) ^ (-2 : ℝ) := by
    dsimp only [φ']
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hv_pos),
      Real.rpow_natCast]
    field_simp [hden_ne, ha_ne, hv_ne]
  dsimp only [Function.comp_apply, g]
  rw [h1mφ, h1pφ, hφ'_eq]
  rw [Real.div_rpow h1mt_nn (le_of_lt hv_pos),
    Real.inv_rpow (le_of_lt hv_pos)]
  have hinv_x : (1 - t) ^ x / (1 - t / a) ^ x = (1 - t) ^ x * (1 - t / a) ^ (-x) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hv_pos)]
  have hinv_b : ((1 - t / a) ^ (-((1 - a) * x)))⁻¹ = (1 - t / a) ^ ((1 - a) * x) := by
    rw [← Real.rpow_neg (le_of_lt hv_pos), neg_neg]
  rw [hinv_x, hinv_b]
  have hexp : (1 - t / a) ^ (-x) * (1 - t / a) ^ ((1 - a) * x) * (1 - t / a) ^ (-2 : ℝ) =
      (1 - t / a) ^ (-a * x - 2) := by
    rw [← Real.rpow_add hv_pos, ← Real.rpow_add hv_pos]
    congr 1
    ring
  calc
    (1 - t) ^ x * (1 - t / a) ^ (-x) * (1 - t / a) ^ ((1 - a) * x) *
        ((1 - 1 / a) * (1 - t / a) ^ (-2 : ℝ))
        = (1 - 1 / a) * ((1 - t) ^ x *
          ((1 - t / a) ^ (-x) * (1 - t / a) ^ ((1 - a) * x) * (1 - t / a) ^ (-2 : ℝ))) := by ring
    _ = (1 - 1 / a) * ((1 - t) ^ x * (1 - t / a) ^ (-a * x - 2)) := by rw [hexp]

theorem OMA.solution : OMA.R_mse_2306090_R1.H1 := by
  intro a x ha hx
  unfold OMA.S_mse_2306090.K
  have ha_pos : 0 < a := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hx1_pos : 0 < x + 1 := by linarith
  have hx1_ne : x + 1 ≠ 0 := ne_of_gt hx1_pos
  have hz1 : |1 / a| < 1 := by
    rw [abs_of_pos (div_pos one_pos ha_pos), div_lt_one ha_pos]
    linarith
  have hz2 : |1 / (1 - a)| < 1 := by
    have h1ma_neg : 1 - a < 0 := by linarith
    rw [abs_div, abs_one, abs_of_neg h1ma_neg, div_lt_one (by linarith)]
    linarith
  rw [hyp2F1_1_eq_integral (a * x) x (1 / a) hx hz1,
    hyp2F1_1_eq_integral ((1 - a) * x) x (1 / (1 - a)) hx hz2]
  have hK1 : ((a - 1) * x - 1) / (x + 1) *
      ((x + 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ x * (1 - (1 / a) * t) ^ (-(a * x))) =
      ((a - 1) * x - 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ x * (1 - t / a) ^ (-a * x) := by
    have hdiv : ((a - 1) * x - 1) / (x + 1) * (x + 1) = (a - 1) * x - 1 := div_mul_cancel₀ _ hx1_ne
    rw [← mul_assoc, hdiv]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have ht1 : (1 / a) * t = t / a := by ring
    have ht2 : -(a * x) = -a * x := by ring
    rw [ht1, ht2]
  have hK2 : (((1 - a) - 1) * x - 1) / (x + 1) *
      ((x + 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ x * (1 - (1 / (1 - a)) * t) ^ (-((1 - a) * x))) =
      (-a * x - 1) * (1 - 1 / a) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ x * (1 - t / a) ^ (-a * x - 2) := by
    have hdiv : (((1 - a) - 1) * x - 1) / (x + 1) * (x + 1) = -a * x - 1 := by
      rw [div_mul_cancel₀ _ hx1_ne]
      ring
    rw [← mul_assoc, hdiv, second_integral_subst a x ha hx, ← mul_assoc]
  rw [hK1, hK2]
  let c1 : ℝ := (a - 1) * x - 1
  let c2 : ℝ := (-a * x - 1) * (1 - 1 / a)
  let I1 : ℝ → ℝ := fun t => (1 - t) ^ x * (1 - t / a) ^ (-a * x)
  let I2 : ℝ → ℝ := fun t => (1 - t) ^ x * (1 - t / a) ^ (-a * x - 2)
  have hv_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - t / a := by
    intro t ht
    have : t / a ≤ 1 / a := div_le_div_of_nonneg_right ht.2 (le_of_lt ha_pos)
    have : 1 / a < 1 := (div_lt_one ha_pos).mpr (by linarith)
    linarith
  have hcont_I1 : ContinuousOn I1 (Set.Icc 0 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun t _ => Or.inr (le_of_lt hx)
    · exact (continuous_const.sub (continuous_id.div_const a)).continuousOn.rpow_const
        fun t ht => Or.inl (ne_of_gt (hv_pos t ht))
  have hcont_I2 : ContinuousOn I2 (Set.Icc 0 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun t _ => Or.inr (le_of_lt hx)
    · exact (continuous_const.sub (continuous_id.div_const a)).continuousOn.rpow_const
        fun t ht => Or.inl (ne_of_gt (hv_pos t ht))
  have hint1 : IntervalIntegrable I1 volume 0 1 := hcont_I1.intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable I2 volume 0 1 := hcont_I2.intervalIntegrable_of_Icc zero_le_one
  let H : ℝ → ℝ := fun t =>
    (1 - t) ^ (x + 1) * ((1 - t / a) ^ (-a * x) + (1 - t / a) ^ (-a * x - 1))
  have hcontH : ContinuousOn H (Set.Icc 0 1) := by
    refine ContinuousOn.mul ?_ (ContinuousOn.add ?_ ?_)
    · exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun t _ => Or.inr (le_of_lt hx1_pos)
    · exact (continuous_const.sub (continuous_id.div_const a)).continuousOn.rpow_const
        fun t ht => Or.inl (ne_of_gt (hv_pos t ht))
    · exact (continuous_const.sub (continuous_id.div_const a)).continuousOn.rpow_const
        fun t ht => Or.inl (ne_of_gt (hv_pos t ht))
  have hderivH : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H (c1 * I1 t + c2 * I2 t) t := by
    intro t ht
    have hu_pos : 0 < 1 - t := by linarith [ht.2]
    have hv : 0 < 1 - t / a := hv_pos t (Set.Ioo_subset_Icc_self ht)
    have hdu_lin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have hdu := hdu_lin.rpow_const (p := x + 1) (Or.inl (ne_of_gt hu_pos))
    have hdv_lin : HasDerivAt (fun s : ℝ => 1 - s / a) (-(1 / a)) t :=
      ((hasDerivAt_id t).div_const a).const_sub (1 : ℝ)
    have hdv1 := hdv_lin.rpow_const (p := -a * x) (Or.inl (ne_of_gt hv))
    have hdv2 := hdv_lin.rpow_const (p := -a * x - 1) (Or.inl (ne_of_gt hv))
    have hH : HasDerivAt H
        ((-1 * (x + 1) * (1 - t) ^ (x + 1 - 1)) *
            ((1 - t / a) ^ (-a * x) + (1 - t / a) ^ (-a * x - 1)) +
          (1 - t) ^ (x + 1) *
            ((-(1 / a) * (-a * x) * (1 - t / a) ^ (-a * x - 1)) +
              (-(1 / a) * (-a * x - 1) * (1 - t / a) ^ (-a * x - 1 - 1)))) t := by
      refine (hdu.mul (hdv1.add hdv2)).congr_deriv ?_
      simp only [Pi.add_apply]
    refine hH.congr_deriv ?_
    have hu1 : (1 - t) ^ (x + 1) = (1 - t) ^ x * (1 - t) := by
      rw [Real.rpow_add hu_pos, Real.rpow_one]
    have hux : x + 1 - 1 = x := by ring
    have hv0 : (1 - t / a) ^ (-a * x) = (1 - t / a) ^ (-a * x - 2) * (1 - t / a) ^ 2 := by
      rw [show (1 - t / a) ^ 2 = (1 - t / a) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hv]
      congr 1
      ring
    have hv1 : (1 - t / a) ^ (-a * x - 1) = (1 - t / a) ^ (-a * x - 2) * (1 - t / a) := by
      rw [show -a * x - 1 = (-a * x - 2) + 1 by ring, Real.rpow_add hv, Real.rpow_one]
    have hv2_exp : -a * x - 1 - 1 = -a * x - 2 := by ring
    dsimp only [c1, c2, I1, I2]
    rw [hu1, hux, hv2_exp, hv0, hv1]
    field_simp [ha_ne]
    ring
  have hint_sum : IntervalIntegrable (fun t => c1 * I1 t + c2 * I2 t) volume 0 1 :=
    (hint1.const_mul c1).add (hint2.const_mul c2)
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcontH hderivH hint_sum
  rw [intervalIntegral.integral_add (hint1.const_mul c1) (hint2.const_mul c2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at heval
  have hH0 : H 0 = 2 := by
    dsimp only [H]
    norm_num
  have hH1 : H 1 = 0 := by
    dsimp only [H]
    simp [Real.zero_rpow hx1_ne]
  rw [hH1, hH0] at heval
  dsimp only [c1, c2, I1, I2] at heval
  linarith
