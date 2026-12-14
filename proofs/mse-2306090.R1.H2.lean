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

private lemma real_beta_integral_eq_betaFn (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    ∫ s in (0 : ℝ)..1, s ^ (u - 1) * (1 - s) ^ (v - 1) = OMA.S_mse_2306090.betaFn u v := by
  have hre_u : 0 < (u : ℂ).re := by simpa using hu
  have hre_v : 0 < (v : ℂ).re := by simpa using hv
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) hre_u hre_v
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hint_eq : (∫ s in (0 : ℝ)..1, ((s ^ (u - 1) * (1 - s) ^ (v - 1) : ℝ) : ℂ)) =
      Complex.betaIntegral (u : ℂ) (v : ℂ) := by
    unfold Complex.betaIntegral
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hs0 : 0 ≤ s := hs.1
    have h1ms0 : 0 ≤ 1 - s := by linarith [hs.2]
    push_cast
    rw [Complex.ofReal_cpow hs0, Complex.ofReal_cpow h1ms0]
    push_cast
    rfl
  rw [hint_eq, hbeta]
  unfold OMA.S_mse_2306090.betaFn
  push_cast
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add, Complex.Gamma_ofReal]

private lemma first_integral_subst (a x : ℝ) (ha : 1 < a) (hx : 0 < x) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ x * (1 - t / a) ^ (-a * x) =
      a * (a ^ (a * x - 1) * (a - 1) ^ (1 - (a - 1) * x)) *
        ∫ s in (0 : ℝ)..(1 / a), s ^ x * (1 - s) ^ ((a - 1) * x - 2) := by
  have ha_pos : 0 < a := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have ha1_pos : 0 < a - 1 := by linarith
  have ha1_ne : a - 1 ≠ 0 := ne_of_gt ha1_pos
  have hinv_le : (0 : ℝ) ≤ 1 / a := le_of_lt (div_pos one_pos ha_pos)
  have hinv_lt : 1 / a < 1 := (div_lt_one ha_pos).mpr ha
  let M : ℝ := a ^ (a * x - 1) * (a - 1) ^ (1 - (a - 1) * x)
  let φ : ℝ → ℝ := fun s => (1 - a * s) / (1 - s)
  let φ' : ℝ → ℝ := fun s => -(a - 1) / (1 - s) ^ 2
  let g : ℝ → ℝ := fun t => (1 - t) ^ x * (1 - t / a) ^ (-a * x)
  have h1ms_pos : ∀ s ∈ Set.Icc (0 : ℝ) (1 / a), 0 < 1 - s := by
    intro s hs
    linarith [hs.2, hinv_lt]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (1 / a), HasDerivAt φ (φ' s) s := by
    intro s hs
    rw [Set.uIcc_of_le hinv_le] at hs
    have hden_ne : 1 - s ≠ 0 := ne_of_gt (h1ms_pos s hs)
    have hnum : HasDerivAt (fun r : ℝ => 1 - a * r) (-a) s := by
      simpa using ((hasDerivAt_id s).const_mul a).const_sub (1 : ℝ)
    have hden : HasDerivAt (fun r : ℝ => 1 - r) (-1) s :=
      (hasDerivAt_id s).const_sub (1 : ℝ)
    have hq : HasDerivAt φ ((-a * (1 - s) - (1 - a * s) * -1) / (1 - s) ^ 2) s :=
      hnum.div hden hden_ne
    refine hq.congr_deriv ?_
    dsimp only [φ']
    field_simp [hden_ne]
    ring
  have hcont_deriv : ContinuousOn φ' (Set.uIcc (0 : ℝ) (1 / a)) := by
    rw [Set.uIcc_of_le hinv_le]
    refine continuousOn_const.div ?_ fun s hs => pow_ne_zero 2 (ne_of_gt (h1ms_pos s hs))
    exact ((continuous_const.sub continuous_id).pow 2).continuousOn
  have hmap : φ '' Set.uIcc (0 : ℝ) (1 / a) ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro t ⟨s, hs, rfl⟩
    rw [Set.uIcc_of_le hinv_le] at hs
    have hden : 0 < 1 - s := h1ms_pos s hs
    have has_le : a * s ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hs.2 (le_of_lt ha_pos)
      rwa [mul_one_div_cancel ha_ne] at this
    constructor
    · exact div_nonneg (by linarith) (le_of_lt hden)
    · rw [div_le_one hden]
      nlinarith [hs.1]
  have hcont_g : ContinuousOn g (φ '' Set.uIcc (0 : ℝ) (1 / a)) := by
    refine ContinuousOn.mono ?_ hmap
    refine ContinuousOn.mul ?_ ?_
    · exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun t _ => Or.inr (le_of_lt hx)
    · refine (continuous_const.sub (continuous_id.div_const a)).continuousOn.rpow_const
        fun t ht => Or.inl ?_
      have ht_div : t / a ≤ 1 / a := div_le_div_of_nonneg_right ht.2 (le_of_lt ha_pos)
      exact ne_of_gt (by linarith : 0 < 1 - t / a)
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_deriv hcont_g
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφ1 : φ (1 / a) = 0 := by
    dsimp only [φ]
    rw [mul_one_div_cancel ha_ne, sub_self, zero_div]
  rw [hφ0, hφ1, intervalIntegral.integral_symm 0 1] at hsub
  have hneg : ∫ t in (0 : ℝ)..1, g t = ∫ s in (0 : ℝ)..(1 / a), -(g (φ s) * φ' s) := by
    rw [intervalIntegral.integral_neg]
    dsimp only [Function.comp_apply] at hsub
    linarith
  rw [show (∫ t in (0 : ℝ)..1, (1 - t) ^ x * (1 - t / a) ^ (-a * x)) = ∫ t in (0 : ℝ)..1, g t from rfl,
    hneg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hinv_le] at hs
  have h1ms : 0 < 1 - s := h1ms_pos s hs
  have h1ms_ne : 1 - s ≠ 0 := ne_of_gt h1ms
  have hs_nn : 0 ≤ s := hs.1
  have h1mφ : 1 - φ s = (a - 1) * s / (1 - s) := by
    dsimp only [φ]
    field_simp [h1ms_ne]
    ring
  have h1mφa : 1 - φ s / a = (a - 1) / (a * (1 - s)) := by
    dsimp only [φ]
    field_simp [h1ms_ne, ha_ne]
    ring
  dsimp only [g, φ', M]
  rw [h1mφ, h1mφa]
  rw [Real.div_rpow (mul_nonneg (le_of_lt ha1_pos) hs_nn) (le_of_lt h1ms),
    Real.mul_rpow (le_of_lt ha1_pos) hs_nn,
    Real.div_rpow (le_of_lt ha1_pos) (le_of_lt (mul_pos ha_pos h1ms)),
    Real.mul_rpow (le_of_lt ha_pos) (le_of_lt h1ms)]
  have hden1 : (1 - s) ^ x ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1ms x)
  have hden2 : a ^ (-a * x) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha_pos _)
  have hden3 : (1 - s) ^ (-a * x) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1ms _)
  have hpow_a : a * a ^ (a * x - 1) = (a ^ (-a * x))⁻¹ := by
    rw [← Real.rpow_neg (le_of_lt ha_pos)]
    calc
      a * a ^ (a * x - 1) = a ^ (1 : ℝ) * a ^ (a * x - 1) := by rw [Real.rpow_one]
      _ = a ^ (1 + (a * x - 1)) := (Real.rpow_add ha_pos _ _).symm
      _ = a ^ (-(-a * x)) := by congr 1; ring
  have hpow_a1 : (a - 1) ^ (1 - (a - 1) * x) = (a - 1) ^ x * (a - 1) ^ (-a * x) * (a - 1) := by
    calc
      (a - 1) ^ (1 - (a - 1) * x) = (a - 1) ^ (x + (-a * x) + 1) := by congr 1; ring
      _ = (a - 1) ^ (x + (-a * x)) * (a - 1) ^ (1 : ℝ) := Real.rpow_add ha1_pos _ _
      _ = (a - 1) ^ x * (a - 1) ^ (-a * x) * (a - 1) := by rw [Real.rpow_add ha1_pos, Real.rpow_one]
  have hpow_1ms : (1 - s) ^ ((a - 1) * x - 2) =
      ((1 - s) ^ x)⁻¹ * ((1 - s) ^ (-a * x))⁻¹ * ((1 - s) ^ 2)⁻¹ := by
    rw [← Real.rpow_neg (le_of_lt h1ms), ← Real.rpow_neg (le_of_lt h1ms),
      show ((1 - s) ^ 2)⁻¹ = (1 - s) ^ (-2 : ℝ) by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt h1ms),
          Real.rpow_natCast],
      ← Real.rpow_add h1ms, ← Real.rpow_add h1ms]
    congr 1
    ring
  have hLHS :
      -(((a - 1) ^ x * s ^ x / (1 - s) ^ x) *
          ((a - 1) ^ (-a * x) / (a ^ (-a * x) * (1 - s) ^ (-a * x))) *
          (-(a - 1) / (1 - s) ^ 2)) =
        (a ^ (-a * x))⁻¹ * ((a - 1) ^ x * (a - 1) ^ (-a * x) * (a - 1)) *
          (s ^ x * (((1 - s) ^ x)⁻¹ * ((1 - s) ^ (-a * x))⁻¹ * ((1 - s) ^ 2)⁻¹)) := by
    field_simp [hden1, hden2, hden3, h1ms_ne]
  rw [hLHS, ← hpow_a, ← hpow_a1, ← hpow_1ms]
  ring

private lemma second_integral_subst (a x : ℝ) (ha : 1 < a) (hx : 0 < x) :
    ((a - 1) / a) * ∫ u in (0 : ℝ)..1, (1 - u) ^ ((a - 1) * x) * (1 - ((a - 1) / a) * u) ^ (-a * x) =
      ((a ^ (a * x - 1) * (a - 1) ^ (1 - (a - 1) * x)) / (a - 1)) *
        ∫ s in (1 / a)..1, s ^ (x - 2) * (1 - s) ^ ((a - 1) * x) := by
  have ha_pos : 0 < a := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have ha1_pos : 0 < a - 1 := by linarith
  have ha1_ne : a - 1 ≠ 0 := ne_of_gt ha1_pos
  have hinv_pos : 0 < 1 / a := div_pos one_pos ha_pos
  have hinv_le : 1 / a ≤ 1 := le_of_lt ((div_lt_one ha_pos).mpr ha)
  have hax_pos : 0 < (a - 1) * x := mul_pos ha1_pos hx
  let M : ℝ := a ^ (a * x - 1) * (a - 1) ^ (1 - (a - 1) * x)
  let φ : ℝ → ℝ := fun s => (a * s - 1) / ((a - 1) * s)
  let φ' : ℝ → ℝ := fun s => 1 / ((a - 1) * s ^ 2)
  let g : ℝ → ℝ := fun u => (1 - u) ^ ((a - 1) * x) * (1 - ((a - 1) / a) * u) ^ (-a * x)
  have hs_pos : ∀ s ∈ Set.Icc (1 / a) 1, 0 < s := by
    intro s hs
    linarith [hs.1, hinv_pos]
  have hderiv : ∀ s ∈ Set.uIcc (1 / a) 1, HasDerivAt φ (φ' s) s := by
    intro s hs
    rw [Set.uIcc_of_le hinv_le] at hs
    have hs_ne : s ≠ 0 := ne_of_gt (hs_pos s hs)
    have hden_ne : (a - 1) * s ≠ 0 := mul_ne_zero ha1_ne hs_ne
    have hnum : HasDerivAt (fun r : ℝ => a * r - 1) a s := by
      simpa using ((hasDerivAt_id s).const_mul a).sub_const (1 : ℝ)
    have hden : HasDerivAt (fun r : ℝ => (a - 1) * r) (a - 1) s := by
      simpa using (hasDerivAt_id s).const_mul (a - 1)
    have hq : HasDerivAt φ ((a * ((a - 1) * s) - (a * s - 1) * (a - 1)) / ((a - 1) * s) ^ 2) s :=
      hnum.div hden hden_ne
    refine hq.congr_deriv ?_
    dsimp only [φ']
    field_simp [ha1_ne, hs_ne]
    ring
  have hcont_deriv : ContinuousOn φ' (Set.uIcc (1 / a) 1) := by
    rw [Set.uIcc_of_le hinv_le]
    refine continuousOn_const.div ?_ fun s hs =>
      mul_ne_zero ha1_ne (pow_ne_zero 2 (ne_of_gt (hs_pos s hs)))
    exact (continuous_const.mul (continuous_pow 2)).continuousOn
  have hmap : φ '' Set.uIcc (1 / a) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro u ⟨s, hs, rfl⟩
    rw [Set.uIcc_of_le hinv_le] at hs
    have hden : 0 < (a - 1) * s := mul_pos ha1_pos (hs_pos s hs)
    have h1_le_as : 1 ≤ a * s := by
      have := mul_le_mul_of_nonneg_left hs.1 (le_of_lt ha_pos)
      rwa [mul_one_div_cancel ha_ne] at this
    constructor
    · exact div_nonneg (by linarith) (le_of_lt hden)
    · rw [div_le_one hden]
      nlinarith [hs.2]
  have hcont_g : ContinuousOn g (φ '' Set.uIcc (1 / a) 1) := by
    refine ContinuousOn.mono ?_ hmap
    refine ContinuousOn.mul ?_ ?_
    · exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun u _ => Or.inr (le_of_lt hax_pos)
    · refine (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.rpow_const
        fun u hu => Or.inl ?_
      have hcoef : (a - 1) / a < 1 := (div_lt_one ha_pos).mpr (by linarith)
      have hprod : ((a - 1) / a) * u ≤ (a - 1) / a := by
        calc
          ((a - 1) / a) * u ≤ ((a - 1) / a) * 1 :=
            mul_le_mul_of_nonneg_left hu.2 (div_nonneg (le_of_lt ha1_pos) (le_of_lt ha_pos))
          _ = (a - 1) / a := mul_one _
      exact ne_of_gt (by linarith : 0 < 1 - ((a - 1) / a) * u)
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_deriv hcont_g
  have hφ0 : φ (1 / a) = 0 := by
    dsimp only [φ]
    rw [mul_one_div_cancel ha_ne, sub_self, zero_div]
  have hφ1 : φ 1 = 1 := by
    dsimp only [φ]
    rw [mul_one, mul_one, div_self ha1_ne]
  rw [hφ0, hφ1] at hsub
  rw [show (∫ u in (0 : ℝ)..1, (1 - u) ^ ((a - 1) * x) * (1 - ((a - 1) / a) * u) ^ (-a * x)) =
      ∫ u in (0 : ℝ)..1, g u from rfl,
    ← hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hinv_le] at hs
  have hs_p : 0 < s := hs_pos s hs
  have hs_ne : s ≠ 0 := ne_of_gt hs_p
  have h1ms_nn : 0 ≤ 1 - s := by linarith [hs.2]
  have h1mφ : 1 - φ s = (1 - s) / ((a - 1) * s) := by
    dsimp only [φ]
    field_simp [ha1_ne, hs_ne]
    ring
  have h1mφc : 1 - ((a - 1) / a) * φ s = (a * s)⁻¹ := by
    dsimp only [φ]
    field_simp [ha1_ne, ha_ne, hs_ne]
    ring
  dsimp only [Function.comp_apply, g, φ', M]
  rw [h1mφ, h1mφc]
  rw [Real.div_rpow h1ms_nn (le_of_lt (mul_pos ha1_pos hs_p)),
    Real.mul_rpow (le_of_lt ha1_pos) (le_of_lt hs_p),
    Real.inv_rpow (le_of_lt (mul_pos ha_pos hs_p)),
    Real.mul_rpow (le_of_lt ha_pos) (le_of_lt hs_p)]
  have hden1 : (a - 1) ^ ((a - 1) * x) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha1_pos _)
  have hden2 : s ^ ((a - 1) * x) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hs_p _)
  have hden3 : a ^ (-a * x) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha_pos _)
  have hden4 : s ^ (-a * x) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hs_p _)
  have hpow_a : a ^ (a * x - 1) = a⁻¹ * (a ^ (-a * x))⁻¹ := by
    rw [← Real.rpow_neg (le_of_lt ha_pos),
      show a⁻¹ = a ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add ha_pos]
    congr 1
    ring
  have hpow_a1 : (a - 1) ^ (1 - (a - 1) * x) / (a - 1) = ((a - 1) ^ ((a - 1) * x))⁻¹ := by
    rw [div_eq_mul_inv, show (a - 1)⁻¹ = (a - 1) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add ha1_pos, ← Real.rpow_neg (le_of_lt ha1_pos)]
    congr 1
    ring
  have hpow_s : s ^ (x - 2) = (s ^ ((a - 1) * x))⁻¹ * (s ^ (-a * x))⁻¹ * (s ^ 2)⁻¹ := by
    rw [← Real.rpow_neg (le_of_lt hs_p), ← Real.rpow_neg (le_of_lt hs_p),
      show (s ^ 2)⁻¹ = s ^ (-2 : ℝ) by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hs_p),
          Real.rpow_natCast],
      ← Real.rpow_add hs_p, ← Real.rpow_add hs_p]
    congr 1
    ring
  have hLHS :
      (a - 1) / a *
          ((1 - s) ^ ((a - 1) * x) / ((a - 1) ^ ((a - 1) * x) * s ^ ((a - 1) * x)) *
            (a ^ (-a * x) * s ^ (-a * x))⁻¹ * (1 / ((a - 1) * s ^ 2))) =
        (a⁻¹ * (a ^ (-a * x))⁻¹) * ((a - 1) ^ ((a - 1) * x))⁻¹ *
          (((s ^ ((a - 1) * x))⁻¹ * (s ^ (-a * x))⁻¹ * (s ^ 2)⁻¹) * (1 - s) ^ ((a - 1) * x)) := by
    field_simp [ha_ne, ha1_ne, hs_ne, hden1, hden2, hden3, hden4]
  rw [hLHS, ← hpow_a, ← hpow_a1, ← hpow_s]
  ring

theorem OMA.solution : OMA.R_mse_2306090_R1.H2 := by
  intro a x ha hx
  have ha_pos : 0 < a := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have ha1_pos : 0 < a - 1 := by linarith
  have ha1_ne : a - 1 ≠ 0 := ne_of_gt ha1_pos
  have hx1_pos : 0 < x + 1 := by linarith
  have hx1_ne : x + 1 ≠ 0 := ne_of_gt hx1_pos
  have hax_pos : 0 < (a - 1) * x := mul_pos ha1_pos hx
  have hax1_pos : 0 < (a - 1) * x + 1 := by linarith
  have hax1_ne : (a - 1) * x + 1 ≠ 0 := ne_of_gt hax1_pos
  have hinv_pos : 0 < 1 / a := div_pos one_pos ha_pos
  have hinv_le : (0 : ℝ) ≤ 1 / a := le_of_lt hinv_pos
  have hinv_lt : 1 / a < 1 := (div_lt_one ha_pos).mpr ha
  have hinv_le_one : 1 / a ≤ 1 := le_of_lt hinv_lt
  let M : ℝ := a ^ (a * x - 1) * (a - 1) ^ (1 - (a - 1) * x)
  have hpref : a * x * (a - 1) ^ (x - 1) * (a / (a - 1)) ^ (a * x - 2) = x * M := by
    dsimp only [M]
    rw [Real.div_rpow (le_of_lt ha_pos) (le_of_lt ha1_pos),
      div_eq_mul_inv, ← Real.rpow_neg (le_of_lt ha1_pos)]
    have h1 : a * a ^ (a * x - 2) = a ^ (a * x - 1) := by
      calc
        a * a ^ (a * x - 2) = a ^ (1 : ℝ) * a ^ (a * x - 2) := by rw [Real.rpow_one]
        _ = a ^ (1 + (a * x - 2)) := (Real.rpow_add ha_pos _ _).symm
        _ = a ^ (a * x - 1) := by congr 1; ring
    have h2 : (a - 1) ^ (x - 1) * (a - 1) ^ (-(a * x - 2)) = (a - 1) ^ (1 - (a - 1) * x) := by
      rw [← Real.rpow_add ha1_pos]
      congr 1
      ring
    calc
      a * x * (a - 1) ^ (x - 1) * (a ^ (a * x - 2) * (a - 1) ^ (-(a * x - 2)))
          = x * ((a * a ^ (a * x - 2)) * ((a - 1) ^ (x - 1) * (a - 1) ^ (-(a * x - 2)))) := by
            ring
      _ = x * (a ^ (a * x - 1) * (a - 1) ^ (1 - (a - 1) * x)) := by rw [h1, h2]
  have hz1 : |1 / a| < 1 := by
    rw [abs_of_pos hinv_pos]
    exact hinv_lt
  have hdiv_inv : 1 / (a / (a - 1)) = (a - 1) / a := by
    field_simp [ha_ne, ha1_ne]
  have hz2 : |1 / (a / (a - 1))| < 1 := by
    rw [hdiv_inv, abs_of_pos (div_pos ha1_pos ha_pos), div_lt_one ha_pos]
    linarith
  have hK1_eq : (1 / a) * OMA.S_mse_2306090.K a x =
      M * ((a - 1) * x - 1) * ∫ s in (0 : ℝ)..(1 / a), s ^ x * (1 - s) ^ ((a - 1) * x - 2) := by
    unfold OMA.S_mse_2306090.K
    rw [hyp2F1_1_eq_integral (a * x) x (1 / a) hx hz1]
    have hsimp : (1 / a) * (((a - 1) * x - 1) / (x + 1) *
        ((x + 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ x * (1 - (1 / a) * t) ^ (-(a * x)))) =
        (((a - 1) * x - 1) / a) * ∫ t in (0 : ℝ)..1, (1 - t) ^ x * (1 - t / a) ^ (-a * x) := by
      have h1 : (1 / a) * (((a - 1) * x - 1) / (x + 1)) * (x + 1) = ((a - 1) * x - 1) / a := by
        field_simp [ha_ne, hx1_ne]
      rw [← mul_assoc, ← mul_assoc, h1]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      have ht1 : (1 / a) * t = t / a := by ring
      have ht2 : -(a * x) = -a * x := by ring
      rw [ht1, ht2]
    rw [hsimp, first_integral_subst a x ha hx]
    dsimp only [M]
    field_simp [ha_ne]
  have hK2_eq : ((a - 1) / a) * OMA.S_mse_2306090.K (a / (a - 1)) ((a - 1) * x) =
      (M / (a - 1)) * (x - 1) * ∫ s in (1 / a)..1, s ^ (x - 2) * (1 - s) ^ ((a - 1) * x) := by
    unfold OMA.S_mse_2306090.K
    rw [hyp2F1_1_eq_integral ((a / (a - 1)) * ((a - 1) * x)) ((a - 1) * x) (1 / (a / (a - 1))) hax_pos hz2]
    have hcoeff : ((a / (a - 1) - 1) * ((a - 1) * x) - 1) / ((a - 1) * x + 1) * ((a - 1) * x + 1) =
        x - 1 := by
      rw [div_mul_cancel₀ _ hax1_ne]
      field_simp [ha1_ne]
      ring
    have hprod : (a / (a - 1)) * ((a - 1) * x) = a * x := by
      field_simp [ha1_ne]
    have hsimp : ((a - 1) / a) *
        (((a / (a - 1) - 1) * ((a - 1) * x) - 1) / ((a - 1) * x + 1) *
          (((a - 1) * x + 1) *
            ∫ u in (0 : ℝ)..1,
              (1 - u) ^ ((a - 1) * x) *
                (1 - (1 / (a / (a - 1))) * u) ^ (-((a / (a - 1)) * ((a - 1) * x))))) =
        (x - 1) * (((a - 1) / a) *
          ∫ u in (0 : ℝ)..1, (1 - u) ^ ((a - 1) * x) * (1 - ((a - 1) / a) * u) ^ (-a * x)) := by
      rw [← mul_assoc (((a / (a - 1) - 1) * ((a - 1) * x) - 1) / ((a - 1) * x + 1)), hcoeff]
      have hint_congr :
          (∫ u in (0 : ℝ)..1,
              (1 - u) ^ ((a - 1) * x) *
                (1 - (1 / (a / (a - 1))) * u) ^ (-((a / (a - 1)) * ((a - 1) * x)))) =
          ∫ u in (0 : ℝ)..1, (1 - u) ^ ((a - 1) * x) * (1 - ((a - 1) / a) * u) ^ (-a * x) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [hdiv_inv, hprod]
        have : -(a * x) = -a * x := by ring
        rw [this]
      rw [hint_congr]
      ring
    rw [hsimp, second_integral_subst a x ha hx]
    dsimp only [M]
    ring
  have hbeta_int1 : IntervalIntegrable (fun s : ℝ => s ^ (x - 1) * (1 - s) ^ ((a - 1) * x - 1))
      volume (0 : ℝ) (1 / a) := by
    refine (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < x - 1)).mul_continuousOn ?_
    rw [Set.uIcc_of_le hinv_le]
    exact (continuous_const.sub continuous_id).continuousOn.rpow_const
      fun s hs => Or.inl (ne_of_gt (by linarith [hs.2, hinv_lt] : 0 < 1 - s))
  have hbeta_int2 : IntervalIntegrable (fun s : ℝ => s ^ (x - 1) * (1 - s) ^ ((a - 1) * x - 1))
      volume (1 / a) 1 := by
    have h1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ ((a - 1) * x - 1)) volume (1 / a) 1 := by
      have hr := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - 1 / a)
        (by linarith : -1 < (a - 1) * x - 1)
      have hc := hr.comp_sub_left 1
      have hsub1 : (1 : ℝ) - (1 - 1 / a) = 1 / a := by ring
      have hsub0 : (1 : ℝ) - 0 = 1 := by ring
      rw [hsub1, hsub0] at hc
      exact hc.symm
    refine h1.continuousOn_mul ?_
    rw [Set.uIcc_of_le hinv_le_one]
    exact continuous_id.continuousOn.rpow_const
      fun s hs => Or.inl (ne_of_gt (by linarith [hs.1, hinv_pos] : 0 < s))
  have hIBP1 :
      M * ((a - 1) * x - 1) * ∫ s in (0 : ℝ)..(1 / a), s ^ x * (1 - s) ^ ((a - 1) * x - 2) =
        x * M * (∫ s in (0 : ℝ)..(1 / a), s ^ (x - 1) * (1 - s) ^ ((a - 1) * x - 1)) - 1 := by
    let B1 : ℝ → ℝ := fun s => -M * s ^ x * (1 - s) ^ ((a - 1) * x - 1)
    have h1ms_pos : ∀ s ∈ Set.Icc (0 : ℝ) (1 / a), 0 < 1 - s := fun s hs => by linarith [hs.2, hinv_lt]
    have hcontB1 : ContinuousOn B1 (Set.Icc 0 (1 / a)) := by
      refine (continuousOn_const.mul
        (continuous_id.continuousOn.rpow_const fun _ _ => Or.inr (le_of_lt hx))).mul ?_
      exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun s hs => Or.inl (ne_of_gt (h1ms_pos s hs))
    have hderivB1 : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / a),
        HasDerivAt B1
          (M * ((a - 1) * x - 1) * (s ^ x * (1 - s) ^ ((a - 1) * x - 2)) -
            x * M * (s ^ (x - 1) * (1 - s) ^ ((a - 1) * x - 1))) s := by
      intro s hs
      have hs_p : 0 < s := hs.1
      have h1ms_p : 0 < 1 - s := by linarith [hs.2, hinv_lt]
      have hd1 : HasDerivAt (fun r : ℝ => -M * r ^ x) (-M * (x * s ^ (x - 1))) s := by
        refine (((hasDerivAt_id s).rpow_const (p := x) (Or.inl (ne_of_gt hs_p))).const_mul (-M)).congr_deriv ?_
        simp only [id_eq]
        ring
      have hd2 : HasDerivAt (fun r : ℝ => (1 - r) ^ ((a - 1) * x - 1))
          (((a - 1) * x - 1) * (1 - s) ^ ((a - 1) * x - 1 - 1) * -1) s := by
        refine (((hasDerivAt_id s).const_sub (1 : ℝ)).rpow_const (p := (a - 1) * x - 1)
          (Or.inl (ne_of_gt h1ms_p))).congr_deriv ?_
        simp only [id_eq]
        ring
      refine (hd1.mul hd2).congr_deriv ?_
      have hexp : (a - 1) * x - 1 - 1 = (a - 1) * x - 2 := by ring
      rw [hexp]
      ring
    have hint_term1 : IntervalIntegrable
        (fun s : ℝ => s ^ x * (1 - s) ^ ((a - 1) * x - 2)) volume (0 : ℝ) (1 / a) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hinv_le ?_
      refine (continuous_id.continuousOn.rpow_const fun _ _ => Or.inr (le_of_lt hx)).mul ?_
      exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun s hs => Or.inl (ne_of_gt (h1ms_pos s hs))
    have hint_diff : IntervalIntegrable
        (fun s : ℝ =>
          M * ((a - 1) * x - 1) * (s ^ x * (1 - s) ^ ((a - 1) * x - 2)) -
            x * M * (s ^ (x - 1) * (1 - s) ^ ((a - 1) * x - 1))) volume (0 : ℝ) (1 / a) :=
      (hint_term1.const_mul _).sub (hbeta_int1.const_mul _)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hinv_le hcontB1 hderivB1 hint_diff
    have hB1_0 : B1 0 = 0 := by
      dsimp only [B1]
      rw [Real.zero_rpow (ne_of_gt hx)]
      ring
    have hB1_inv : B1 (1 / a) = -1 := by
      dsimp only [B1, M]
      have h1minv : 1 - 1 / a = (a - 1) / a := by field_simp [ha_ne]
      rw [h1minv, Real.div_rpow zero_le_one (le_of_lt ha_pos), Real.one_rpow,
        Real.div_rpow (le_of_lt ha1_pos) (le_of_lt ha_pos),
        one_div, ← Real.rpow_neg (le_of_lt ha_pos),
        div_eq_mul_inv, ← Real.rpow_neg (le_of_lt ha_pos)]
      have hpa : a ^ (a * x - 1) * a ^ (-x) * a ^ (-((a - 1) * x - 1)) = 1 := by
        rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]
        have : (a * x - 1) + -x + -((a - 1) * x - 1) = 0 := by ring
        rw [this, Real.rpow_zero]
      have hpa1 : (a - 1) ^ (1 - (a - 1) * x) * (a - 1) ^ ((a - 1) * x - 1) = 1 := by
        rw [← Real.rpow_add ha1_pos]
        have : (1 - (a - 1) * x) + ((a - 1) * x - 1) = 0 := by ring
        rw [this, Real.rpow_zero]
      calc
        -(a ^ (a * x - 1) * (a - 1) ^ (1 - (a - 1) * x)) * a ^ (-x) *
            ((a - 1) ^ ((a - 1) * x - 1) * a ^ (-((a - 1) * x - 1)))
            = -((a ^ (a * x - 1) * a ^ (-x) * a ^ (-((a - 1) * x - 1))) *
                ((a - 1) ^ (1 - (a - 1) * x) * (a - 1) ^ ((a - 1) * x - 1))) := by ring
        _ = -(1 * 1) := by rw [hpa, hpa1]
        _ = -1 := by ring
    rw [hB1_inv, hB1_0, sub_zero,
      intervalIntegral.integral_sub (hint_term1.const_mul _) (hbeta_int1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at heval
    linarith
  have hIBP2 :
      (M / (a - 1)) * (x - 1) * ∫ s in (1 / a)..1, s ^ (x - 2) * (1 - s) ^ ((a - 1) * x) =
        x * M * (∫ s in (1 / a)..1, s ^ (x - 1) * (1 - s) ^ ((a - 1) * x - 1)) - 1 := by
    let B2 : ℝ → ℝ := fun s => (M / (a - 1)) * s ^ (x - 1) * (1 - s) ^ ((a - 1) * x)
    have hs_pos : ∀ s ∈ Set.Icc (1 / a) 1, 0 < s := fun s hs => by linarith [hs.1, hinv_pos]
    have hcontB2 : ContinuousOn B2 (Set.Icc (1 / a) 1) := by
      refine (continuousOn_const.mul
        (continuous_id.continuousOn.rpow_const fun s hs => Or.inl (ne_of_gt (hs_pos s hs)))).mul ?_
      exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun _ _ => Or.inr (le_of_lt hax_pos)
    have hderivB2 : ∀ s ∈ Set.Ioo (1 / a) 1,
        HasDerivAt B2
          ((M / (a - 1)) * (x - 1) * (s ^ (x - 2) * (1 - s) ^ ((a - 1) * x)) -
            x * M * (s ^ (x - 1) * (1 - s) ^ ((a - 1) * x - 1))) s := by
      intro s hs
      have hs_p : 0 < s := by linarith [hs.1, hinv_pos]
      have h1ms_p : 0 < 1 - s := by linarith [hs.2]
      have hd1 : HasDerivAt (fun r : ℝ => (M / (a - 1)) * r ^ (x - 1))
          ((M / (a - 1)) * ((x - 1) * s ^ (x - 1 - 1))) s := by
        refine (((hasDerivAt_id s).rpow_const (p := x - 1) (Or.inl (ne_of_gt hs_p))).const_mul
          (M / (a - 1))).congr_deriv ?_
        simp only [id_eq]
        ring
      have hd2 : HasDerivAt (fun r : ℝ => (1 - r) ^ ((a - 1) * x))
          (((a - 1) * x) * (1 - s) ^ ((a - 1) * x - 1) * -1) s := by
        refine (((hasDerivAt_id s).const_sub (1 : ℝ)).rpow_const (p := (a - 1) * x)
          (Or.inl (ne_of_gt h1ms_p))).congr_deriv ?_
        simp only [id_eq]
        ring
      refine (hd1.mul hd2).congr_deriv ?_
      have hexp : x - 1 - 1 = x - 2 := by ring
      rw [hexp]
      field_simp [ha1_ne]
      ring
    have hint_term2 : IntervalIntegrable
        (fun s : ℝ => s ^ (x - 2) * (1 - s) ^ ((a - 1) * x)) volume (1 / a) 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc hinv_le_one ?_
      refine (continuous_id.continuousOn.rpow_const
        fun s hs => Or.inl (ne_of_gt (hs_pos s hs))).mul ?_
      exact (continuous_const.sub continuous_id).continuousOn.rpow_const
        fun _ _ => Or.inr (le_of_lt hax_pos)
    have hint_diff : IntervalIntegrable
        (fun s : ℝ =>
          (M / (a - 1)) * (x - 1) * (s ^ (x - 2) * (1 - s) ^ ((a - 1) * x)) -
            x * M * (s ^ (x - 1) * (1 - s) ^ ((a - 1) * x - 1))) volume (1 / a) 1 :=
      (hint_term2.const_mul _).sub (hbeta_int2.const_mul _)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hinv_le_one hcontB2 hderivB2 hint_diff
    have hB2_1 : B2 1 = 0 := by
      dsimp only [B2]
      rw [sub_self, Real.zero_rpow (ne_of_gt hax_pos)]
      ring
    have hB2_inv : B2 (1 / a) = 1 := by
      dsimp only [B2, M]
      have h1minv : 1 - 1 / a = (a - 1) / a := by field_simp [ha_ne]
      rw [h1minv, Real.div_rpow zero_le_one (le_of_lt ha_pos), Real.one_rpow,
        Real.div_rpow (le_of_lt ha1_pos) (le_of_lt ha_pos),
        one_div, ← Real.rpow_neg (le_of_lt ha_pos),
        div_eq_mul_inv ((a - 1) ^ ((a - 1) * x)), ← Real.rpow_neg (le_of_lt ha_pos),
        div_eq_mul_inv (a ^ (a * x - 1) * (a - 1) ^ (1 - (a - 1) * x))]
      have hpa : a ^ (a * x - 1) * a ^ (-(x - 1)) * a ^ (-((a - 1) * x)) = 1 := by
        rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]
        have : (a * x - 1) + -(x - 1) + -((a - 1) * x) = 0 := by ring
        rw [this, Real.rpow_zero]
      have hpa1 : (a - 1) ^ (1 - (a - 1) * x) * (a - 1)⁻¹ * (a - 1) ^ ((a - 1) * x) = 1 := by
        rw [show (a - 1)⁻¹ = (a - 1) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
          ← Real.rpow_add ha1_pos, ← Real.rpow_add ha1_pos]
        have : (1 - (a - 1) * x) + -1 + ((a - 1) * x) = 0 := by ring
        rw [this, Real.rpow_zero]
      calc
        a ^ (a * x - 1) * (a - 1) ^ (1 - (a - 1) * x) * (a - 1)⁻¹ * a ^ (-(x - 1)) *
            ((a - 1) ^ ((a - 1) * x) * a ^ (-((a - 1) * x)))
            = (a ^ (a * x - 1) * a ^ (-(x - 1)) * a ^ (-((a - 1) * x))) *
                ((a - 1) ^ (1 - (a - 1) * x) * (a - 1)⁻¹ * (a - 1) ^ ((a - 1) * x)) := by ring
        _ = 1 * 1 := by rw [hpa, hpa1]
        _ = 1 := by ring
    rw [hB2_1, hB2_inv, zero_sub,
      intervalIntegral.integral_sub (hint_term2.const_mul _) (hbeta_int2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at heval
    linarith
  have hpaste :
      (∫ s in (0 : ℝ)..(1 / a), s ^ (x - 1) * (1 - s) ^ ((a - 1) * x - 1)) +
        (∫ s in (1 / a)..1, s ^ (x - 1) * (1 - s) ^ ((a - 1) * x - 1)) =
      ∫ s in (0 : ℝ)..1, s ^ (x - 1) * (1 - s) ^ ((a - 1) * x - 1) :=
    intervalIntegral.integral_add_adjacent_intervals hbeta_int1 hbeta_int2
  rw [hK1_eq, hK2_eq, hIBP1, hIBP2, hpref, ← real_beta_integral_eq_betaFn x ((a - 1) * x) hx hax_pos,
    ← hpaste]
  ring
