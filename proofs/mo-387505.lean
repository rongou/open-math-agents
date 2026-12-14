import OMAStatements.S_mo_387505

/-!
# Disproof of mo-387505 (Radial limits of bounded outer functions)

We construct a bounded non-invertible outer function `f` on the open unit disk `Metric.ball 0 1`
that has no radial limit `0` at any boundary point `exp (I * θ)`.

Witness: for `n : ℕ`, let `a n = 2⁻¹ ^ (n + 1)`, `d n = 2⁻¹ ^ (3 * (n + 1))`, and
`J n = [a n - d n, a n + d n] ⊂ (0, 1)`. The intervals `J n` are pairwise disjoint, and
`v φ := -∑' n : ℕ, (n + 1 : ℝ) * (J n).indicator 1 φ` is integrable on `[-π, π]` with `v ≤ 0`.
Then `f z := exp ((1 / (2 * π)) * ∫ φ in (-π)..π, ((exp (I * φ) + z) / (exp (I * φ) - z)) * v φ)`
satisfies `‖f z‖ ≤ 1`, is outer with weight `w = exp ∘ v`, satisfies `‖f (z_m)‖ → 0` along
`z_m = (1 - 2⁻¹ ^ (5 * (m + 1))) * exp (I * a m)` (hence is non-invertible in `H^∞`), and stays
bounded away from `0` radially along every ray `r ↦ r * exp (I * θ)`.
-/

namespace OMA.P387505

open Complex MeasureTheory Metric Real Set Filter
open scoped Topology

noncomputable def a (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (n + 1)

noncomputable def d (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (3 * (n + 1))

def J (n : ℕ) : Set ℝ := Set.Icc (a n - d n) (a n + d n)

noncomputable def term (n : ℕ) (φ : ℝ) : ℝ :=
  -((n + 1 : ℝ)) * (J n).indicator (fun _ => (1 : ℝ)) φ

noncomputable def v (φ : ℝ) : ℝ := ∑' n : ℕ, term n φ

noncomputable def w (φ : ℝ) : ℝ := Real.exp (v φ)

noncomputable def H (z : ℂ) : ℂ :=
  (1 / (2 * π : ℂ)) *
    ∫ φ in (-π)..π,
      ((Complex.exp (I * (φ : ℂ)) + z) /
        (Complex.exp (I * (φ : ℂ)) - z)) * (v φ : ℂ)

noncomputable def f (z : ℂ) : ℂ := Complex.exp (H z)

lemma a_pos (n : ℕ) : 0 < a n := by unfold a; positivity

lemma d_pos (n : ℕ) : 0 < d n := by unfold d; positivity

lemma d_eq_a_pow (n : ℕ) : d n = (a n) ^ 3 := by
  unfold a d
  rw [← pow_mul, mul_comm (n + 1) 3]

lemma a_le_half (n : ℕ) : a n ≤ 1 / 2 := by
  unfold a
  calc (2⁻¹ : ℝ) ^ (n + 1) ≤ (2⁻¹ : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := by norm_num

lemma d_le_quarter_a (n : ℕ) : d n ≤ (1 / 4) * a n := by
  rw [d_eq_a_pow]
  have h1 : a n ≤ 1 / 2 := a_le_half n
  have h0 : 0 ≤ a n := (a_pos n).le
  calc a n ^ 3 = a n * a n * a n := by ring
    _ ≤ (1 / 2) * (1 / 2) * a n := by gcongr
    _ = 1 / 4 * a n := by ring

lemma a_succ (n : ℕ) : a (n + 1) = (1 / 2) * a n := by
  unfold a
  rw [pow_succ']
  ring

lemma d_succ (n : ℕ) : d (n + 1) = (1 / 8) * d n := by
  rw [d_eq_a_pow, d_eq_a_pow, a_succ]
  ring

lemma J_subset_Ioo (n : ℕ) : J n ⊆ Set.Ioo 0 1 := by
  intro φ hφ
  have ha := a_pos n
  have hda := d_le_quarter_a n
  have ha2 := a_le_half n
  constructor <;> linarith [hφ.1, hφ.2]

lemma J_subset_Ioc (n : ℕ) : J n ⊆ Set.Ioc (-π) π := by
  intro φ hφ
  have h01 := J_subset_Ioo n hφ
  have hpi : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
  constructor <;> linarith [h01.1, h01.2]

lemma J_lt_of_lt {m n : ℕ} (hmn : m < n) {x y : ℝ} (hx : x ∈ J m) (hy : y ∈ J n) : y < x := by
  have han : a n ≤ a (m + 1) := by
    unfold a
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hdn : d n ≤ d (m + 1) := by
    unfold d
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hda := d_le_quarter_a m
  have ha := a_pos m
  have h1 : y ≤ a (m + 1) + d (m + 1) := by linarith [hy.2]
  have h2 : a (m + 1) + d (m + 1) = (1 / 2) * a m + (1 / 8) * d m := by
    rw [a_succ, d_succ]
  have h3 : (1 / 2) * a m + (1 / 8) * d m < a m - d m := by linarith
  linarith [hx.1]

lemma J_disjoint {m n : ℕ} (hmn : m ≠ n) : Disjoint (J m) (J n) := by
  rw [Set.disjoint_left]
  intro φ hm hn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact (J_lt_of_lt hlt hm hn).false
  · exact hmn rfl
  · exact (J_lt_of_lt hgt hn hm).false

lemma term_eq_zero_of_not_mem {n : ℕ} {φ : ℝ} (hφ : φ ∉ J n) : term n φ = 0 := by
  simp [term, hφ]

lemma term_eq_of_mem {n : ℕ} {φ : ℝ} (hφ : φ ∈ J n) : term n φ = -((n + 1 : ℝ)) := by
  simp [term, hφ]

lemma hasSum_term_of_mem {n : ℕ} {φ : ℝ} (hφ : φ ∈ J n) :
    HasSum (fun m => term m φ) (term n φ) := by
  apply hasSum_single n
  intro m hm
  apply term_eq_zero_of_not_mem
  exact (Set.disjoint_left.mp (J_disjoint hm.symm)) hφ

lemma v_eq_of_mem {n : ℕ} {φ : ℝ} (hφ : φ ∈ J n) : v φ = -((n + 1 : ℝ)) := by
  rw [v, (hasSum_term_of_mem hφ).tsum_eq, term_eq_of_mem hφ]

lemma v_eq_zero_of_not_mem {φ : ℝ} (hφ : ∀ n, φ ∉ J n) : v φ = 0 := by
  have : (fun n => term n φ) = fun _ => 0 := funext fun n => term_eq_zero_of_not_mem (hφ n)
  simp [v, this]

lemma v_nonpos (φ : ℝ) : v φ ≤ 0 := by
  by_cases h : ∃ n, φ ∈ J n
  · obtain ⟨n, hn⟩ := h
    rw [v_eq_of_mem hn]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · push Not at h
    rw [v_eq_zero_of_not_mem h]

lemma w_pos (φ : ℝ) : 0 < w φ := Real.exp_pos (v φ)

lemma log_w (φ : ℝ) : Real.log (w φ) = v φ := Real.log_exp (v φ)

lemma measurable_term (n : ℕ) : Measurable (term n) := by
  unfold term
  exact measurable_const.mul (measurable_one.indicator measurableSet_Icc)

lemma summable_term (φ : ℝ) : Summable (fun n => term n φ) := by
  by_cases h : ∃ n, φ ∈ J n
  · obtain ⟨n, hn⟩ := h
    exact (hasSum_term_of_mem hn).summable
  · push Not at h
    have : (fun n => term n φ) = fun _ => 0 := funext fun n => term_eq_zero_of_not_mem (h n)
    rw [this]
    exact summable_zero

lemma measurable_v : Measurable v := by
  have hlim : ∀ φ : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, term n φ) atTop (𝓝 (v φ)) :=
    fun φ => (summable_term φ).hasSum.tendsto_sum_nat
  refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr hlim)
  exact Finset.measurable_sum _ fun n _ => measurable_term n

lemma enorm_v_le (φ : ℝ) : ‖v φ‖ₑ ≤ ∑' n : ℕ, ‖term n φ‖ₑ := by
  by_cases h : ∃ n, φ ∈ J n
  · obtain ⟨n, hn⟩ := h
    rw [v_eq_of_mem hn, ← term_eq_of_mem hn]
    exact ENNReal.le_tsum n
  · push Not at h
    rw [v_eq_zero_of_not_mem h]
    simp

lemma nat_add_one_le_two_pow (n : ℕ) : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ']
    have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    linarith

lemma nat_add_one_le_four_mul_three_halves_pow (n : ℕ) :
    (n + 1 : ℝ) ≤ 4 * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ']
    have hk : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    linarith

lemma lintegral_enorm_term (n : ℕ) :
    ∫⁻ φ : ℝ, ‖term n φ‖ₑ ∂volume ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ n) := by
  have heq : (fun φ : ℝ => ‖term n φ‖ₑ) = (J n).indicator (fun _ => ENNReal.ofReal (n + 1 : ℝ)) := by
    ext φ
    by_cases hφ : φ ∈ J n
    · rw [term, Set.indicator_of_mem hφ, Set.indicator_of_mem hφ, mul_one, enorm_neg]
      exact Real.enorm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)
    · simp [term, hφ]
  rw [heq, J, lintegral_indicator measurableSet_Icc, setLIntegral_const]
  have hvol : volume (Set.Icc (a n - d n) (a n + d n)) = ENNReal.ofReal (2 * d n) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := nat_add_one_le_two_pow n
  have hd : 0 ≤ d n := (d_pos n).le
  calc (n + 1 : ℝ) * (2 * d n) ≤ (2 : ℝ) ^ n * (2 * d n) := by gcongr
    _ = (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ n := by
      unfold d
      have : (2⁻¹ : ℝ) ^ (3 * (n + 1)) = (2⁻¹ : ℝ) ^ 3 * ((2⁻¹ : ℝ) ^ 3) ^ n := by
        rw [mul_add, mul_one, pow_add, pow_mul]; ring
      rw [this]
      have h4 : (2 : ℝ) ^ n * ((2⁻¹ : ℝ) ^ 3) ^ n = (4⁻¹ : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num
      calc (2 : ℝ) ^ n * (2 * ((2⁻¹ : ℝ) ^ 3 * ((2⁻¹ : ℝ) ^ 3) ^ n))
          = (2 * (2⁻¹ : ℝ) ^ 3) * ((2 : ℝ) ^ n * ((2⁻¹ : ℝ) ^ 3) ^ n) := by ring
        _ = (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ n := by rw [h4]; norm_num

lemma integrable_v : Integrable v volume := by
  refine ⟨measurable_v.aestronglyMeasurable, ?_⟩
  have h1 : ∫⁻ φ, ‖v φ‖ₑ ∂volume ≤ ∫⁻ φ, ∑' n : ℕ, ‖term n φ‖ₑ ∂volume :=
    lintegral_mono enorm_v_le
  rw [lintegral_tsum (fun n => (measurable_term n).enorm.aemeasurable)] at h1
  have h2 : ∑' n : ℕ, ∫⁻ φ, ‖term n φ‖ₑ ∂volume ≤
      ∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ n) :=
    ENNReal.tsum_le_tsum lintegral_enorm_term
  have hsum : Summable (fun n : ℕ => (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h3 : ∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ n) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (h1.trans h2) h3

lemma intervalIntegrable_v : IntervalIntegrable v volume (-π) π :=
  integrable_v.intervalIntegrable

lemma differentiableOn_H : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) := by
  intro z₀ hz₀
  set r : ℝ := (1 - ‖z₀‖) / 2
  have hr : 0 < r := by
    have : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀
    dsimp only [r]
    linarith
  have hdist : ∀ x ∈ Metric.ball z₀ r, ∀ φ : ℝ,
      r ≤ ‖Complex.exp (I * (φ : ℂ)) - x‖ := by
    intro x hx φ
    have hx_norm : ‖x‖ < ‖z₀‖ + r := by
      calc ‖x‖ ≤ ‖z₀‖ + ‖x - z₀‖ := by
            simpa [sub_add_cancel] using norm_add_le z₀ (x - z₀)
        _ < ‖z₀‖ + r := by linarith [mem_ball_iff_norm.1 hx]
    have hcexp : ‖Complex.exp (I * (φ : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I φ
    have htri : ‖Complex.exp (I * (φ : ℂ))‖ - ‖x‖ ≤
        ‖Complex.exp (I * (φ : ℂ)) - x‖ := by
      linarith [norm_sub_norm_le (Complex.exp (I * (φ : ℂ))) x]
    have hr1 : r = 1 - (‖z₀‖ + r) := by simp only [r]; ring
    linarith
  have hderiv : HasDerivAt
      (fun z : ℂ => ∫ φ in (-π)..π,
        ((Complex.exp (I * (φ : ℂ)) + z) /
          (Complex.exp (I * (φ : ℂ)) - z)) * (v φ : ℂ))
      (∫ φ in (-π)..π,
        (2 * Complex.exp (I * (φ : ℂ)) /
          (Complex.exp (I * (φ : ℂ)) - z₀) ^ 2) * (v φ : ℂ)) z₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x φ => ((Complex.exp (I * (φ : ℂ)) + x) /
        (Complex.exp (I * (φ : ℂ)) - x)) * (v φ : ℂ))
      (F' := fun x φ => (2 * Complex.exp (I * (φ : ℂ)) /
        (Complex.exp (I * (φ : ℂ)) - x) ^ 2) * (v φ : ℂ))
      (bound := fun φ => (2 / r ^ 2) * ‖v φ‖)
      (Metric.ball_mem_nhds z₀ hr) ?meas1 ?int ?meas2 ?bound ?int_bound ?diff).2
    · filter_upwards with x
      have hmeas : Measurable (fun φ : ℝ =>
          (Complex.exp (I * (φ : ℂ)) + x) / (Complex.exp (I * (φ : ℂ)) - x)) := by
        fun_prop
      exact hmeas.aestronglyMeasurable.mul
        (Complex.ofRealCLM.measurable.comp measurable_v).aestronglyMeasurable
    · have hne : ∀ φ : ℝ, Complex.exp (I * (φ : ℂ)) - z₀ ≠ 0 := fun φ h0 => by
        have := hdist z₀ (mem_ball_self hr) φ
        rw [h0, norm_zero] at this
        linarith
      have hc : ContinuousOn (fun φ : ℝ =>
          (Complex.exp (I * (φ : ℂ)) + z₀) / (Complex.exp (I * (φ : ℂ)) - z₀))
          (Set.uIcc (-π) π) :=
        (Continuous.div (by fun_prop) (by fun_prop) hne).continuousOn
      have hv_int : IntervalIntegrable (fun φ : ℝ => (v φ : ℂ)) volume (-π) π :=
        intervalIntegrable_iff.2 (Complex.ofRealCLM.integrable_comp (intervalIntegrable_iff.1 intervalIntegrable_v))
      exact hv_int.continuousOn_mul hc
    · have hne : ∀ φ : ℝ, Complex.exp (I * (φ : ℂ)) - z₀ ≠ 0 := fun φ h0 => by
        have := hdist z₀ (mem_ball_self hr) φ
        rw [h0, norm_zero] at this
        linarith
      have hc : Continuous (fun φ : ℝ =>
          2 * Complex.exp (I * (φ : ℂ)) / (Complex.exp (I * (φ : ℂ)) - z₀) ^ 2) :=
        Continuous.div (by fun_prop) (by fun_prop) (fun φ => pow_ne_zero 2 (hne φ))
      exact hc.aestronglyMeasurable.mul
        (Complex.ofRealCLM.measurable.comp measurable_v).aestronglyMeasurable
    · filter_upwards with φ _ x hx
      have hcexp : ‖Complex.exp (I * (φ : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
      have hd := hdist x hx φ
      rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, hcexp, mul_one, norm_pow,
        Complex.norm_real]
      have hpow : r ^ 2 ≤ ‖Complex.exp (I * (φ : ℂ)) - x‖ ^ 2 := by gcongr
      have hdiv : 2 / ‖Complex.exp (I * (φ : ℂ)) - x‖ ^ 2 ≤ 2 / r ^ 2 := by gcongr
      exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg (v φ))
    · exact intervalIntegrable_v.norm.const_mul (2 / r ^ 2)
    · filter_upwards with φ _ x hx
      have hne : Complex.exp (I * (φ : ℂ)) - x ≠ 0 := by
        intro h0
        have := hdist x hx φ
        rw [h0, norm_zero] at this
        linarith
      have h1 : HasDerivAt (fun x : ℂ =>
          (Complex.exp (I * (φ : ℂ)) + x) / (Complex.exp (I * (φ : ℂ)) - x))
          (2 * Complex.exp (I * (φ : ℂ)) / (Complex.exp (I * (φ : ℂ)) - x) ^ 2) x := by
        have hnum : HasDerivAt (fun x : ℂ => Complex.exp (I * (φ : ℂ)) + x) 1 x :=
          (hasDerivAt_id x).const_add _
        have hden : HasDerivAt (fun x : ℂ => Complex.exp (I * (φ : ℂ)) - x) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (Complex.exp (I * (φ : ℂ)))
        have hd := hnum.div hden hne
        rw [show 2 * Complex.exp (I * (φ : ℂ)) / (Complex.exp (I * (φ : ℂ)) - x) ^ 2 =
            (1 * (Complex.exp (I * (φ : ℂ)) - x) -
              (Complex.exp (I * (φ : ℂ)) + x) * (-1)) /
              (Complex.exp (I * (φ : ℂ)) - x) ^ 2 by ring]
        exact hd
      exact h1.mul_const (v φ : ℂ)
  have hH : HasDerivAt H _ z₀ := hderiv.const_mul (1 / (2 * π : ℂ))
  exact hH.differentiableAt.differentiableWithinAt

lemma re_kernel_eq (φ : ℝ) (z : ℂ) :
    ((Complex.exp (I * (φ : ℂ)) + z) / (Complex.exp (I * (φ : ℂ)) - z)).re =
      (1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2 := by
  set a : ℂ := Complex.exp (I * (φ : ℂ))
  have ha : ‖a‖ = 1 := by simp only [a, mul_comm I]; exact Complex.norm_exp_ofReal_mul_I φ
  rw [Complex.div_re, Complex.normSq_eq_norm_sq (a - z), ← add_div, Complex.add_re,
    Complex.sub_re, Complex.add_im, Complex.sub_im]
  have hnum : (a.re + z.re) * (a.re - z.re) + (a.im + z.im) * (a.im - z.im) =
      1 - ‖z‖ ^ 2 := by
    have ha2 : a.re * a.re + a.im * a.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
    have hz2 : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    linarith
  rw [hnum]

lemma intervalIntegrable_kernel_mul_v {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    IntervalIntegrable (fun φ : ℝ =>
      ((Complex.exp (I * (φ : ℂ)) + z) /
        (Complex.exp (I * (φ : ℂ)) - z)) * (v φ : ℂ))
      volume (-π) π := by
  have hne : ∀ φ : ℝ, Complex.exp (I * (φ : ℂ)) - z ≠ 0 := by
    intro φ h0
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have ha : ‖Complex.exp (I * (φ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
    have : Complex.exp (I * (φ : ℂ)) = z := sub_eq_zero.1 h0
    linarith [congrArg norm this]
  have hc : ContinuousOn (fun φ : ℝ =>
      (Complex.exp (I * (φ : ℂ)) + z) / (Complex.exp (I * (φ : ℂ)) - z))
      (Set.uIcc (-π) π) :=
    (Continuous.div (by fun_prop) (by fun_prop) hne).continuousOn
  exact (intervalIntegrable_iff.2 (Complex.ofRealCLM.integrable_comp
    (intervalIntegrable_iff.1 intervalIntegrable_v))).continuousOn_mul hc

lemma re_H_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (H z).re = (1 / (2 * π)) *
      ∫ φ in (-π)..π,
        ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ := by
  unfold H
  have hc : (1 / (2 * π : ℂ)) = (((1 / (2 * π)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul]
  congr 1
  rw [← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_kernel_mul_v hz)]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, re_kernel_eq]

lemma poisson_nonneg (φ : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 ≤ (1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact div_nonneg h1 (sq_nonneg _)

lemma intervalIntegrable_poisson_mul_v {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    IntervalIntegrable (fun φ : ℝ =>
      ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ)
      volume (-π) π := by
  have h1 : (fun φ : ℝ =>
      ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ) =
      fun φ : ℝ => Complex.reCLM
        (((Complex.exp (I * (φ : ℂ)) + z) /
          (Complex.exp (I * (φ : ℂ)) - z)) * (v φ : ℂ)) := by
    ext φ
    simp [Complex.reCLM_apply, Complex.mul_re, re_kernel_eq]
  rw [h1]
  exact intervalIntegrable_iff.2 (Complex.reCLM.integrable_comp
    (intervalIntegrable_iff.1 (intervalIntegrable_kernel_mul_v hz)))

lemma intervalIntegral_nonpos {a b : ℝ} {φ : ℝ → ℝ} (hab : a ≤ b)
    (hφ : ∀ x ∈ Set.Icc a b, φ x ≤ 0) :
    ∫ x in a..b, φ x ≤ 0 := by
  have h : 0 ≤ ∫ x in a..b, -φ x :=
    intervalIntegral.integral_nonneg hab fun x hx => neg_nonneg.mpr (hφ x hx)
  rw [intervalIntegral.integral_neg] at h
  linarith

lemma re_H_nonpos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : (H z).re ≤ 0 := by
  rw [re_H_eq hz]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  refine intervalIntegral_nonpos (by linarith [Real.pi_pos]) fun φ _ => ?_
  exact mul_nonpos_of_nonneg_of_nonpos (poisson_nonneg φ hz) (v_nonpos φ)

lemma f_isBoundedHolomorphic : OMA.S_mo_387505.IsBoundedHolomorphic f := by
  refine ⟨differentiableOn_H.cexp, 1, fun z hz => ?_⟩
  rw [f, Complex.norm_exp]
  exact Real.exp_le_one_iff.mpr (re_H_nonpos hz)

lemma f_isOuter : OMA.S_mo_387505.IsOuter f := by
  refine ⟨1, w, norm_one, w_pos, ?_, fun z _ => ?_⟩
  · simpa only [log_w] using intervalIntegrable_v
  · simp [f, H, log_w]

lemma norm_cexp_I_mul_sub_le (φ θ : ℝ) :
    ‖Complex.exp (I * (φ : ℂ)) - Complex.exp (I * (θ : ℂ))‖ ≤ |φ - θ| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (I * (x : ℂ)))
      (I * Complex.exp (I * (t : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => I * (x : ℂ)) I t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul I
    simpa [mul_comm] using h1.cexp
  have hnorm : ∀ t : ℝ, ‖I * Complex.exp (I * (t : ℂ))‖ ≤ 1 := by
    intro t
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm]
    exact (Complex.norm_exp_ofReal_mul_I t).le
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt)
    (fun t _ => by rw [(hd t).deriv]; exact hnorm t)
    (Set.mem_univ θ) (Set.mem_univ φ)
  rw [one_mul, Real.norm_eq_abs] at h
  exact h

lemma tendsto_exp_mul_const_zero (C : ℝ) :
    Tendsto (fun m : ℕ => Real.exp (-((m + 1 : ℝ)) / (4 * π)) * C) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => -((m + 1 : ℝ)) / (4 * π)) atTop atBot := by
    have : (fun m : ℕ => -((m + 1 : ℝ)) / (4 * π)) =
        fun m : ℕ => -((4 * π)⁻¹ * ((m : ℝ) + 1)) := by
      ext m; ring
    rw [this]
    exact tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (inv_pos.mpr (by linarith [Real.pi_pos])))
  simpa using (Real.tendsto_exp_atBot.comp h1).mul_const C

lemma not_isInvertible : ¬ OMA.S_mo_387505.IsInvertibleInHInfty f := by
  rintro ⟨g, ⟨_, C, hC⟩, hfg⟩
  have hbound : ∀ m : ℕ, (1 : ℝ) ≤ Real.exp (-((m + 1 : ℝ)) / (4 * π)) * C := by
    intro m
    set δ : ℝ := (2⁻¹ : ℝ) ^ (5 * (m + 1))
    set r : ℝ := 1 - δ
    set z : ℂ := (r : ℂ) * Complex.exp (I * (a m : ℂ))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_d : δ ≤ d m := by
      unfold d
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hr_pos : 0 < r := by
      have : δ ≤ (2⁻¹ : ℝ) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hr_lt : r < 1 := by linarith
    have hz_norm : ‖z‖ = r := by
      simp [z, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        mul_comm I, Complex.norm_exp_ofReal_mul_I]
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hz_norm]
      exact hr_lt
    have hsub_mem : ∀ φ ∈ Set.Icc (a m - δ) (a m + δ), φ ∈ J m := by
      intro φ hφ
      exact ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hsub_Icc : Set.Icc (a m - δ) (a m + δ) ⊆ Set.Icc (-π) π := by
      intro φ hφ
      have h01 := J_subset_Ioo m (hsub_mem φ hφ)
      have hpi : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
      exact ⟨by linarith [h01.1], by linarith [h01.2]⟩
    have hint_le : ∫ φ in (-π)..π,
        ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ ≤
        ∫ φ in (a m - δ)..(a m + δ),
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ := by
      have hint_full := intervalIntegrable_poisson_mul_v hz_ball
      have ha_le : -π ≤ a m - δ := (hsub_Icc ⟨by linarith, by linarith⟩).1
      have hmid_le : a m - δ ≤ a m + δ := by linarith
      have hb_le : a m + δ ≤ π := (hsub_Icc ⟨by linarith, by linarith⟩).2
      have hi2 : IntervalIntegrable (fun φ =>
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ)
          volume (-π) (a m - δ) :=
        hint_full.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc_of_le ha_le (hmid_le.trans hb_le)))
      have hi3 : IntervalIntegrable (fun φ =>
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ)
          volume (a m - δ) (a m + δ) :=
        hint_full.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc_of_le ha_le (hmid_le.trans hb_le))
          (Set.mem_uIcc_of_le (ha_le.trans hmid_le) hb_le))
      have hi4 : IntervalIntegrable (fun φ =>
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ)
          volume (a m + δ) π :=
        hint_full.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc_of_le (ha_le.trans hmid_le) hb_le) Set.right_mem_uIcc)
      have h1 : ∫ φ in (-π)..π,
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ =
          (∫ φ in (-π)..(a m - δ),
            ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ) +
          (∫ φ in (a m - δ)..(a m + δ),
            ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ) +
          (∫ φ in (a m + δ)..π,
            ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi2.trans hi3) hi4,
          ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3]
      rw [h1]
      have hn1 : ∫ φ in (-π)..(a m - δ),
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ ≤ 0 :=
        intervalIntegral_nonpos ha_le fun φ _ =>
          mul_nonpos_of_nonneg_of_nonpos (poisson_nonneg φ hz_ball) (v_nonpos φ)
      have hn2 : ∫ φ in (a m + δ)..π,
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ ≤ 0 :=
        intervalIntegral_nonpos hb_le fun φ _ =>
          mul_nonpos_of_nonneg_of_nonpos (poisson_nonneg φ hz_ball) (v_nonpos φ)
      linarith
    have hint_sub : ∫ φ in (a m - δ)..(a m + δ),
        ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ ≤
        -((m + 1 : ℝ)) / 2 := by
      have hpw : ∀ φ ∈ Set.Icc (a m - δ) (a m + δ),
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ ≤
          -((m + 1 : ℝ)) / (4 * δ) := by
        intro φ hφ
        rw [v_eq_of_mem (hsub_mem φ hφ), hz_norm]
        have hden_le : ‖Complex.exp (I * (φ : ℂ)) - z‖ ≤ 2 * δ := by
          have htri : Complex.exp (I * (φ : ℂ)) - z =
              (Complex.exp (I * (φ : ℂ)) - Complex.exp (I * (a m : ℂ))) +
                ((1 - r : ℝ) : ℂ) * Complex.exp (I * (a m : ℂ)) := by
            simp only [z]; push_cast; ring
          rw [htri]
          have hA : ‖Complex.exp (I * (φ : ℂ)) - Complex.exp (I * (a m : ℂ))‖ ≤ δ := by
            refine (norm_cexp_I_mul_sub_le φ (a m)).trans ?_
            exact abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
          have hB : ‖((1 - r : ℝ) : ℂ) * Complex.exp (I * (a m : ℂ))‖ = δ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
              mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
            ring
          linarith [norm_add_le
            (Complex.exp (I * (φ : ℂ)) - Complex.exp (I * (a m : ℂ)))
            (((1 - r : ℝ) : ℂ) * Complex.exp (I * (a m : ℂ)))]
        have hden_pos : 0 < ‖Complex.exp (I * (φ : ℂ)) - z‖ := by
          have : 0 < 1 - r := by linarith
          have h1 : ‖Complex.exp (I * (φ : ℂ))‖ = 1 := by
            rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
          linarith [norm_sub_norm_le (Complex.exp (I * (φ : ℂ))) z, hz_norm]
        have hsq : ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2 ≤ (2 * δ) ^ 2 := by gcongr
        have hnum : δ ≤ 1 - r ^ 2 := by
          have : 1 - r ^ 2 = δ * (1 + r) := by simp only [r]; ring
          nlinarith
        have hker : 1 / (4 * δ) ≤ (1 - r ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2 := by
          calc 1 / (4 * δ) = δ / (2 * δ) ^ 2 := by field_simp; norm_num
            _ ≤ (1 - r ^ 2) / (2 * δ) ^ 2 := by gcongr
            _ ≤ (1 - r ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2 :=
              div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hden_pos) hsq
        have hm0 : -((m + 1 : ℝ)) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        calc ((1 - r ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * -((m + 1 : ℝ))
            ≤ (1 / (4 * δ)) * -((m + 1 : ℝ)) := mul_le_mul_of_nonpos_right hker hm0
          _ = -((m + 1 : ℝ)) / (4 * δ) := by ring
      have hi_sub : IntervalIntegrable (fun φ =>
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ)
          volume (a m - δ) (a m + δ) :=
        (intervalIntegrable_poisson_mul_v hz_ball).mono_set (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith [Real.pi_pos])]
          exact hsub_Icc)
      have hmono := intervalIntegral.integral_mono_on (by linarith) hi_sub
        intervalIntegrable_const hpw
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hval : (a m + δ - (a m - δ)) * (-((m + 1 : ℝ)) / (4 * δ)) = -((m + 1 : ℝ)) / 2 := by
        field_simp
        ring
      linarith
    have hre : (H z).re ≤ -((m + 1 : ℝ)) / (4 * π) := by
      rw [re_H_eq hz_ball]
      have hcomb := hint_le.trans hint_sub
      calc (1 / (2 * π)) *
            ∫ φ in (-π)..π,
              ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ
          ≤ (1 / (2 * π)) * (-((m + 1 : ℝ)) / 2) := by gcongr
        _ = -((m + 1 : ℝ)) / (4 * π) := by ring
    have hfz : ‖f z‖ ≤ Real.exp (-((m + 1 : ℝ)) / (4 * π)) := by
      rw [f, Complex.norm_exp]
      exact Real.exp_le_exp.mpr hre
    calc (1 : ℝ) = ‖f z * g z‖ := by rw [hfg z hz_ball, norm_one]
      _ = ‖f z‖ * ‖g z‖ := norm_mul _ _
      _ ≤ Real.exp (-((m + 1 : ℝ)) / (4 * π)) * C :=
          mul_le_mul hfz (hC z hz_ball) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨m, hm⟩ := ((tendsto_exp_mul_const_zero C).eventually (gt_mem_nhds one_pos)).exists
  linarith [hbound m]

lemma dist_circle_lower_bound {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioc (-π) π) (hne0 : θ₀ ≠ 0)
    (S : Set ℕ) (hS : ∀ n ∈ S, θ₀ ∉ J n) :
    ∃ δ > 0, ∀ n ∈ S, ∀ φ ∈ J n,
      δ ≤ ‖Complex.exp (I * (φ : ℂ)) - Complex.exp (I * (θ₀ : ℂ))‖ := by
  classical
  set d₀ : ℝ := ‖Complex.exp (I * (θ₀ : ℂ)) - 1‖
  have hd₀ : 0 < d₀ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    rw [Complex.exp_eq_one_iff] at heq
    obtain ⟨k, hk⟩ := heq
    have hk_eq : (θ₀ : ℂ) = (k : ℂ) * (2 * π : ℂ) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      calc I * (θ₀ : ℂ) = k * (2 * π * I) := hk
        _ = I * ((k : ℂ) * (2 * π : ℂ)) := by ring
    have hreal : θ₀ = (k : ℝ) * (2 * π) := by exact_mod_cast hk_eq
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      nlinarith [hθ₀.1, Real.pi_pos]
    · simp at hreal; exact hne0 hreal
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      nlinarith [hθ₀.2, Real.pi_pos]
  have ha_tend : Tendsto (fun n : ℕ => a n + d n) atTop (𝓝 0) := by
    have ha0 : Tendsto a atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hd0 : Tendsto d atTop (𝓝 0) := by
      have : d = fun n => (a n) ^ 3 := funext d_eq_a_pow
      rw [this]
      simpa using ha0.pow 3
    simpa using ha0.add hd0
  obtain ⟨N₀, hN₀⟩ := (ha_tend.eventually (ge_mem_nhds (half_pos hd₀))).exists_forall_of_atTop
  set N : ℕ := N₀ + 1
  have hex_finite : ∀ n : Fin N, (n : ℕ) ∈ S → ∃ δn > 0, ∀ φ ∈ J n,
      δn ≤ ‖Complex.exp (I * (φ : ℂ)) - Complex.exp (I * (θ₀ : ℂ))‖ := by
    intro n hnS
    have hcomp : IsCompact (J n) := isCompact_Icc
    have hne : (J n).Nonempty := ⟨a n, by linarith [d_pos n], by linarith [d_pos n]⟩
    have hcont : ContinuousOn (fun φ : ℝ =>
        ‖Complex.exp (I * (φ : ℂ)) - Complex.exp (I * (θ₀ : ℂ))‖) (J n) := by
      fun_prop
    obtain ⟨φ₀, hφ₀J, hmin⟩ := hcomp.exists_isMinOn hne hcont
    refine ⟨‖Complex.exp (I * (φ₀ : ℂ)) - Complex.exp (I * (θ₀ : ℂ))‖, ?_,
      fun φ hφ => hmin hφ⟩
    rw [gt_iff_lt, norm_pos_iff, sub_ne_zero]
    intro heq
    have h1 : Complex.exp (I * ((φ₀ - θ₀ : ℝ) : ℂ)) = 1 := by
      have : I * ((φ₀ - θ₀ : ℝ) : ℂ) = I * (φ₀ : ℂ) - I * (θ₀ : ℂ) := by
        push_cast; ring
      rw [this, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hreal : φ₀ - θ₀ = (k : ℝ) * (2 * π) := by
      have hk_eq : ((φ₀ - θ₀ : ℝ) : ℂ) = (k : ℂ) * (2 * π : ℂ) := by
        apply mul_left_cancel₀ Complex.I_ne_zero
        calc I * ((φ₀ - θ₀ : ℝ) : ℂ) = k * (2 * π * I) := hk
          _ = I * ((k : ℂ) * (2 * π : ℂ)) := by ring
      exact_mod_cast hk_eq
    have hφ₀_Ioc := J_subset_Ioc n hφ₀J
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hkl | hkg
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkl
        nlinarith [hφ₀_Ioc.1, hθ₀.2, Real.pi_pos]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkg
        nlinarith [hφ₀_Ioc.2, hθ₀.1, Real.pi_pos]
    rw [hk0] at hreal
    simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hreal
    rw [hreal] at hφ₀J
    exact hS n hnS hφ₀J
  let g : Fin N → ℝ := fun n =>
    if hn : (n : ℕ) ∈ S then Classical.choose (hex_finite n hn) else d₀ / 2
  have hg_pos : ∀ n : Fin N, 0 < g n := by
    intro n
    by_cases hn : (n : ℕ) ∈ S
    · dsimp only [g]
      rw [dif_pos hn]
      exact (Classical.choose_spec (hex_finite n hn)).1
    · dsimp only [g]
      rw [dif_neg hn]
      exact half_pos hd₀
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  set δ_fin : ℝ := Finset.univ.inf' huniv_ne g
  have hδ_fin_pos : 0 < δ_fin := by
    rw [Finset.lt_inf'_iff]
    intro n _
    exact hg_pos n
  refine ⟨min (d₀ / 2) δ_fin, lt_min (half_pos hd₀) hδ_fin_pos, fun n hnS φ hφ => ?_⟩
  by_cases hlt : n < N
  · have h1 : δ_fin ≤ g ⟨n, hlt⟩ := Finset.inf'_le g (Finset.mem_univ _)
    have h2 : g ⟨n, hlt⟩ ≤ ‖Complex.exp (I * (φ : ℂ)) - Complex.exp (I * (θ₀ : ℂ))‖ := by
      dsimp only [g]
      rw [dif_pos hnS]
      exact (Classical.choose_spec (hex_finite ⟨n, hlt⟩ hnS)).2 φ hφ
    exact (min_le_right _ _).trans (h1.trans h2)
  · have hge : N₀ ≤ n := by omega
    have hφ_norm : ‖Complex.exp (I * (φ : ℂ)) - 1‖ ≤ d₀ / 2 := by
      have h01 := J_subset_Ioo n hφ
      have h1 : ‖Complex.exp (I * (φ : ℂ)) - 1‖ ≤ |φ - 0| := by
        simpa using norm_cexp_I_mul_sub_le φ 0
      have h2 : |φ - 0| ≤ a n + d n := by
        rw [sub_zero, abs_of_pos h01.1]
        exact hφ.2
      exact h1.trans (h2.trans (hN₀ n hge))
    have htri : d₀ ≤ ‖Complex.exp (I * (φ : ℂ)) - Complex.exp (I * (θ₀ : ℂ))‖ +
        ‖Complex.exp (I * (φ : ℂ)) - 1‖ := by
      have heq : Complex.exp (I * (θ₀ : ℂ)) - 1 =
          (Complex.exp (I * (θ₀ : ℂ)) - Complex.exp (I * (φ : ℂ))) +
            (Complex.exp (I * (φ : ℂ)) - 1) := by ring
      have hnorm : ‖Complex.exp (I * (θ₀ : ℂ)) - Complex.exp (I * (φ : ℂ))‖ =
          ‖Complex.exp (I * (φ : ℂ)) - Complex.exp (I * (θ₀ : ℂ))‖ :=
        norm_sub_rev _ _
      calc d₀ = ‖Complex.exp (I * (θ₀ : ℂ)) - 1‖ := rfl
        _ ≤ ‖Complex.exp (I * (θ₀ : ℂ)) - Complex.exp (I * (φ : ℂ))‖ +
              ‖Complex.exp (I * (φ : ℂ)) - 1‖ := by rw [heq]; exact norm_add_le _ _
        _ = ‖Complex.exp (I * (φ : ℂ)) - Complex.exp (I * (θ₀ : ℂ))‖ +
              ‖Complex.exp (I * (φ : ℂ)) - 1‖ := by rw [hnorm]
    exact (min_le_left _ _).trans (by linarith)

lemma re_H_zero_lower_bound :
    ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, -M ≤ (H (r : ℂ)).re := by
  let C : ℝ := (8 * π ^ 2 / 9) * ∑' n : ℕ, 2 * (3 / 4 : ℝ) ^ n
  refine ⟨C / (2 * π), fun r hr => ?_⟩
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  rw [re_H_eq hr_ball]
  have hneg : ∫ φ in (-π)..π,
      ((1 - ‖(r : ℂ)‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ ^ 2) * v φ =
      -(∫ φ in (-π)..π,
        ((1 - ‖(r : ℂ)‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ ^ 2) * (-v φ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    ring
  rw [hneg]
  suffices hup : ∫ φ in (-π)..π,
      ((1 - ‖(r : ℂ)‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ ^ 2) * (-v φ) ≤ C by
    have h1 : -C ≤ -(∫ φ in (-π)..π,
        ((1 - ‖(r : ℂ)‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ ^ 2) * (-v φ)) := by
      linarith
    calc -(C / (2 * π)) = (1 / (2 * π)) * (-C) := by ring
      _ ≤ (1 / (2 * π)) * -(∫ φ in (-π)..π,
          ((1 - ‖(r : ℂ)‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ ^ 2) * (-v φ)) := by
        gcongr
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-π) π)
  let F : ℕ → ℝ → ℝ := fun n φ =>
    ((1 - ‖(r : ℂ)‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ ^ 2) * (-term n φ)
  have hF_sum : ∀ φ : ℝ,
      ((1 - ‖(r : ℂ)‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ ^ 2) * (-v φ) =
      ∑' n : ℕ, F n φ := by
    intro φ
    simp only [F, v, ← tsum_neg, ← tsum_mul_left]
  have hF_nonneg : ∀ n φ, 0 ≤ F n φ := by
    intro n φ
    refine mul_nonneg (poisson_nonneg φ hr_ball) ?_
    by_cases hφ : φ ∈ J n
    · rw [term_eq_of_mem hφ]; linarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [term_eq_zero_of_not_mem hφ]; simp
  have hF_bound_pw : ∀ n φ,
      F n φ ≤ (4 * π ^ 2 / 9) / (a n) ^ 2 * (n + 1 : ℝ) * (J n).indicator (fun _ => 1) φ := by
    intro n φ
    by_cases hφ : φ ∈ J n
    · have h01 := J_subset_Ioo n hφ
      have hphi_ge : (3 / 4 : ℝ) * a n ≤ φ := by
        have := d_le_quarter_a n
        linarith [hφ.1]
      have hphi_le : φ ≤ π / 2 := by
        have : (1 : ℝ) ≤ π / 2 := by linarith [Real.two_le_pi]
        linarith [h01.2]
      have hsin : (3 / (2 * π)) * a n ≤ Real.sin φ := by
        have h1 : (2 / π) * φ ≤ Real.sin φ := Real.mul_le_sin h01.1.le hphi_le
        calc (3 / (2 * π)) * a n = (2 / π) * ((3 / 4 : ℝ) * a n) := by ring
          _ ≤ (2 / π) * φ := by gcongr
          _ ≤ Real.sin φ := h1
      have him : |(Complex.exp (I * (φ : ℂ)) - (r : ℂ)).im| ≤
          ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ :=
        Complex.abs_im_le_norm _
      have him_eq : (Complex.exp (I * (φ : ℂ)) - (r : ℂ)).im = Real.sin φ := by
        simp [mul_comm I, Complex.exp_ofReal_mul_I_im]
      have hnorm_ge : (3 / (2 * π)) * a n ≤
          ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ := by
        rw [him_eq] at him
        exact hsin.trans (le_trans (le_abs_self _) him)
      have hsq_ge : ((3 / (2 * π)) * a n) ^ 2 ≤
          ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ ^ 2 := by
        have ha_pos' := a_pos n
        have hpi_pos := Real.pi_pos
        have : 0 ≤ (3 / (2 * π)) * a n := by positivity
        gcongr
      have hnum_le : 1 - ‖(r : ℂ)‖ ^ 2 ≤ 1 := by
        have : 0 ≤ ‖(r : ℂ)‖ ^ 2 := sq_nonneg _
        linarith
      have hP_le : (1 - ‖(r : ℂ)‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ ^ 2 ≤
          (4 * π ^ 2 / 9) / (a n) ^ 2 := by
        have hpos_den : 0 < ((3 / (2 * π)) * a n) ^ 2 := by
          have := a_pos n; positivity
        calc (1 - ‖(r : ℂ)‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ ^ 2
            ≤ 1 / ((3 / (2 * π)) * a n) ^ 2 := div_le_div₀ zero_le_one hnum_le hpos_den hsq_ge
          _ = (4 * π ^ 2 / 9) / (a n) ^ 2 := by field_simp; ring
      simp only [F, term_eq_of_mem hφ, neg_neg, Set.indicator_of_mem hφ, mul_one]
      have : 0 ≤ (n + 1 : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right hP_le this
    · simp [F, term_eq_zero_of_not_mem hφ, hφ]
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := by
    intro n
    have hmeas : AEStronglyMeasurable (F n) μ := by
      have hm1 : Measurable (fun φ : ℝ =>
          (1 - ‖(r : ℂ)‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ)‖ ^ 2) := by fun_prop
      exact (hm1.mul (measurable_term n).neg).aestronglyMeasurable
    have hdom : Integrable (fun φ : ℝ =>
        (4 * π ^ 2 / 9) / (a n) ^ 2 * (n + 1 : ℝ) * (J n).indicator (fun _ => (1 : ℝ)) φ) μ := by
      have h1 : Integrable (fun φ : ℝ => (J n).indicator (fun _ => (1 : ℝ)) φ) volume := by
        dsimp only [J]
        rw [integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
      exact (h1.restrict).const_mul _
    refine hdom.mono' hmeas (Eventually.of_forall fun φ => ?_)
    rw [Real.norm_of_nonneg (hF_nonneg n φ)]
    exact hF_bound_pw n φ
  have hF_int_norm_le : ∀ n : ℕ,
      ∫ φ, ‖F n φ‖ ∂μ ≤ (8 * π ^ 2 / 9) * (2 * (3 / 4 : ℝ) ^ n) := by
    intro n
    have hdom : Integrable (fun φ : ℝ =>
        (4 * π ^ 2 / 9) / (a n) ^ 2 * (n + 1 : ℝ) * (J n).indicator (fun _ => (1 : ℝ)) φ) μ := by
      have h1 : Integrable (fun φ : ℝ => (J n).indicator (fun _ => (1 : ℝ)) φ) volume := by
        dsimp only [J]
        rw [integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
      exact (h1.restrict).const_mul _
    have hmono : ∫ φ, ‖F n φ‖ ∂μ ≤
        ∫ φ, (4 * π ^ 2 / 9) / (a n) ^ 2 * (n + 1 : ℝ) *
          (J n).indicator (fun _ => (1 : ℝ)) φ ∂μ := by
      refine integral_mono (hF_int n).norm hdom fun φ => ?_
      rw [Real.norm_of_nonneg (hF_nonneg n φ)]
      exact hF_bound_pw n φ
    have hind : ∫ φ, (J n).indicator (fun _ => (1 : ℝ)) φ ∂μ = 2 * d n := by
      have hsub' : Set.Icc (a n - d n) (a n + d n) ⊆ Set.Ioc (-π) π := J_subset_Ioc n
      dsimp only [J]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr hsub', Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [d_pos n] : 0 ≤ a n + d n - (a n - d n))]
      ring
    have hcalc : ∫ φ, (4 * π ^ 2 / 9) / (a n) ^ 2 * (n + 1 : ℝ) *
        (J n).indicator (fun _ => (1 : ℝ)) φ ∂μ =
        (8 * π ^ 2 / 9) * ((n + 1 : ℝ) * a n) := by
      rw [integral_const_mul, hind, d_eq_a_pow]
      have ha_ne : a n ≠ 0 := (a_pos n).ne'
      field_simp
      ring
    have hnat : (n + 1 : ℝ) * a n ≤ 2 * (3 / 4 : ℝ) ^ n := by
      have h1 := nat_add_one_le_four_mul_three_halves_pow n
      have ha_pos' := a_pos n
      have h2 : 4 * (3 / 2 : ℝ) ^ n * a n = 2 * (3 / 4 : ℝ) ^ n := by
        unfold a
        rw [pow_succ]
        have hpow : (3 / 2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n = (3 / 4 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
        calc 4 * (3 / 2 : ℝ) ^ n * ((2⁻¹ : ℝ) ^ n * 2⁻¹)
            = (4 * 2⁻¹) * ((3 / 2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n) := by ring
          _ = 2 * (3 / 4 : ℝ) ^ n := by rw [hpow]; norm_num
      nlinarith
    have hcoeff : 0 ≤ 8 * π ^ 2 / 9 := by positivity
    calc ∫ φ, ‖F n φ‖ ∂μ ≤ (8 * π ^ 2 / 9) * ((n + 1 : ℝ) * a n) := by linarith
      _ ≤ (8 * π ^ 2 / 9) * (2 * (3 / 4 : ℝ) ^ n) := by gcongr
  have hsum_maj : Summable (fun n : ℕ => (8 * π ^ 2 / 9) * (2 * (3 / 4 : ℝ) ^ n)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_left _
  have hsum_norm : Summable (fun n : ℕ => ∫ φ, ‖F n φ‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) hF_int_norm_le hsum_maj
  have htsum_eq : ∑' n : ℕ, ∫ φ, F n φ ∂μ = ∫ φ, (∑' n : ℕ, F n φ) ∂μ :=
    integral_tsum_of_summable_integral_norm hF_int hsum_norm
  simp_rw [hF_sum]
  rw [← htsum_eq]
  have hF_eq_norm : (fun n : ℕ => ∫ φ, F n φ ∂μ) = fun n : ℕ => ∫ φ, ‖F n φ‖ ∂μ := by
    ext n
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    exact (Real.norm_of_nonneg (hF_nonneg n φ)).symm
  have hsum_F : Summable (fun n : ℕ => ∫ φ, F n φ ∂μ) := by
    rw [hF_eq_norm]; exact hsum_norm
  have hle_sum : ∀ n : ℕ, ∫ φ, F n φ ∂μ ≤ (8 * π ^ 2 / 9) * (2 * (3 / 4 : ℝ) ^ n) := by
    intro n
    have hfn : ∫ φ, F n φ ∂μ = ∫ φ, ‖F n φ‖ ∂μ := congrFun hF_eq_norm n
    rw [hfn]
    exact hF_int_norm_le n
  calc ∑' n : ℕ, ∫ φ, F n φ ∂μ
      ≤ ∑' n : ℕ, (8 * π ^ 2 / 9) * (2 * (3 / 4 : ℝ) ^ n) :=
        hsum_F.tsum_le_tsum hle_sum hsum_maj
    _ = C := by simp only [C, tsum_mul_left]

lemma integral_poisson_eq_two_pi {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∫ φ in (-π)..π,
      (1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2 = 2 * π := by
  have hdiff : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (Metric.ball 0 1) :=
    differentiableOn_const (1 : ℂ) |>.diffContOnCl
  have hca := hdiff.circleAverage_poissonKernel_smul hz
  have hre : (Real.circleAverage (poissonKernel 0 z • fun _ : ℂ => (1 : ℂ)) 0 1).re = 1 := by
    rw [hca, Complex.one_re]
  have hint_ci : CircleIntegrable (fun ζ : ℂ => (poissonKernel 0 z ζ : ℂ)) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_ofReal.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn
        (by simpa using continuousOn_herglotzRieszKernel_sphere (R := (1 : ℝ)) hz))
  have hca_re : (Real.circleAverage (poissonKernel 0 z • fun _ : ℂ => (1 : ℂ)) 0 1).re =
      (2 * π)⁻¹ * ∫ θ in 0..(2 * π),
        (1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (θ : ℂ)) - z‖ ^ 2 := by
    have hsmul : (poissonKernel 0 z • fun _ : ℂ => (1 : ℂ)) =
        fun ζ : ℂ => (poissonKernel 0 z ζ : ℂ) := by
      ext ζ; simp
    rw [hsmul, ← Complex.reCLM_apply, Real.circleAverage_def]
    rw [Complex.reCLM.map_smul, smul_eq_mul]
    congr 1
    have hi : IntervalIntegrable (fun θ : ℝ => (poissonKernel 0 z (circleMap 0 1 θ) : ℂ))
        volume 0 (2 * π) := hint_ci
    rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Complex.reCLM_apply, Complex.ofReal_re, poissonKernel_def,
      sub_zero, circleMap, zero_add, ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I,
      one_pow, mul_comm I]
  have h02 : ∫ θ in 0..(2 * π),
      (1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (θ : ℂ)) - z‖ ^ 2 = 2 * π := by
    rw [hca_re] at hre
    have h2pi : 2 * π ≠ 0 := Real.two_pi_pos.ne'
    calc ∫ θ in 0..(2 * π),
          (1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (θ : ℂ)) - z‖ ^ 2
        = (2 * π) * ((2 * π)⁻¹ * ∫ θ in 0..(2 * π),
            (1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (θ : ℂ)) - z‖ ^ 2) := by
          field_simp
      _ = 2 * π := by rw [hre, mul_one]
  have hper : Function.Periodic
      (fun θ : ℝ => (1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (θ : ℂ)) - z‖ ^ 2)
      (2 * π) := by
    intro θ
    have hexp : Complex.exp (I * ((θ + 2 * π : ℝ) : ℂ)) =
        Complex.exp (I * (θ : ℂ)) := by
      have : I * ((θ + 2 * π : ℝ) : ℂ) =
          I * (θ : ℂ) + 2 * π * I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    dsimp only
    rw [hexp]
  have heq := hper.intervalIntegral_add_eq (-π) 0
  have hpi : -π + 2 * π = π := by ring
  have h0pi : 0 + 2 * π = 2 * π := zero_add _
  rw [hpi, h0pi] at heq
  rw [heq, h02]

lemma re_H_radial_lower_bound (θ : ℝ) :
    ∃ (r₀ : ℝ) (M : ℝ), r₀ < 1 ∧ ∀ r ∈ Set.Ioo r₀ 1,
      -M ≤ (H ((r : ℂ) * Complex.exp (I * (θ : ℂ)))).re := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos θ (-π)
  set θ₀ : ℝ := θ + k • (2 * π)
  have hθ₀_Ioc : θ₀ ∈ Set.Ioc (-π) π := by
    simpa [θ₀, add_comm, neg_add_eq_sub, sub_eq_add_neg, two_mul] using hk
  have hexp_eq : Complex.exp (I * (θ : ℂ)) = Complex.exp (I * (θ₀ : ℂ)) := by
    have hdiff : I * (θ₀ : ℂ) = I * (θ : ℂ) + (k : ℂ) * (2 * π * I) := by
      simp only [θ₀, zsmul_eq_mul]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hexp_eq]
  by_cases h0 : θ₀ = 0
  · rw [h0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    obtain ⟨M, hM⟩ := re_H_zero_lower_bound
    exact ⟨0, M, zero_lt_one, hM⟩
  · have h_off_set : ∀ (S : Set ℕ) (hS : ∀ n ∈ S, θ₀ ∉ J n),
        ∃ (r₀ : ℝ) (C : ℝ), r₀ < 1 ∧ 0 ≤ r₀ ∧ ∀ r ∈ Set.Ioo r₀ 1, ∀ n ∈ S, ∀ φ ∈ J n,
          (1 - ‖(r : ℂ) * Complex.exp (I * (θ₀ : ℂ))‖ ^ 2) /
            ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ) * Complex.exp (I * (θ₀ : ℂ))‖ ^ 2 ≤
            C := by
      intro S hS
      obtain ⟨δ, hδ_pos, hδ⟩ := dist_circle_lower_bound hθ₀_Ioc h0 S hS
      refine ⟨max 0 (1 - δ / 2), 8 / δ ^ 2, max_lt zero_lt_one (by linarith), le_max_left _ _,
        fun r hr n hnS φ hφ => ?_⟩
      have hr0 : 0 ≤ r := (le_max_left _ _).trans hr.1.le
      have hr_ge : 1 - δ / 2 < r := (le_max_right _ _).trans_lt hr.1
      have hr_lt : r < 1 := hr.2
      have hznorm : ‖(r : ℂ) * Complex.exp (I * (θ₀ : ℂ))‖ = r := by
        simp [Complex.norm_real, Real.norm_of_nonneg hr0, mul_comm I,
          Complex.norm_exp_ofReal_mul_I]
      have hden_ge : δ / 2 ≤
          ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ) * Complex.exp (I * (θ₀ : ℂ))‖ := by
        have htri : Complex.exp (I * (φ : ℂ)) - Complex.exp (I * (θ₀ : ℂ)) =
            (Complex.exp (I * (φ : ℂ)) - (r : ℂ) * Complex.exp (I * (θ₀ : ℂ))) -
              ((1 - r : ℝ) : ℂ) * Complex.exp (I * (θ₀ : ℂ)) := by
          push_cast; ring
        have hB : ‖((1 - r : ℝ) : ℂ) * Complex.exp (I * (θ₀ : ℂ))‖ = 1 - r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
        have h1 := hδ n hnS φ hφ
        have h2 := norm_sub_le
          (Complex.exp (I * (φ : ℂ)) - (r : ℂ) * Complex.exp (I * (θ₀ : ℂ)))
          (((1 - r : ℝ) : ℂ) * Complex.exp (I * (θ₀ : ℂ)))
        rw [← htri, hB] at h2
        linarith
      have hsq : (δ / 2) ^ 2 ≤
          ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ) * Complex.exp (I * (θ₀ : ℂ))‖ ^ 2 := by
        have : 0 ≤ δ / 2 := by positivity
        gcongr
      have hnum : 1 - ‖(r : ℂ) * Complex.exp (I * (θ₀ : ℂ))‖ ^ 2 ≤ 2 := by
        rw [hznorm]; nlinarith
      have hpos : 0 < (δ / 2) ^ 2 := by positivity
      calc (1 - ‖(r : ℂ) * Complex.exp (I * (θ₀ : ℂ))‖ ^ 2) /
            ‖Complex.exp (I * (φ : ℂ)) - (r : ℂ) * Complex.exp (I * (θ₀ : ℂ))‖ ^ 2
          ≤ 2 / (δ / 2) ^ 2 := div_le_div₀ (by positivity) hnum hpos hsq
        _ = 8 / δ ^ 2 := by field_simp; ring
    by_cases hmem : ∃ m : ℕ, θ₀ ∈ J m
    · obtain ⟨m, hm⟩ := hmem
      obtain ⟨r₀, C, hr₀, hr₀_nn, hP_le⟩ := h_off_set {n : ℕ | n ≠ m} (fun n hn => by
        intro hnm
        exact (Set.disjoint_left.mp (J_disjoint hn)) hnm hm)
      set Iv : ℝ := ∫ φ in (-π)..π, v φ
      set M : ℝ := (m + 1 : ℝ) + (C * (-Iv)) / (2 * π)
      refine ⟨r₀, M, hr₀, fun r hr => ?_⟩
      have hr0 : 0 ≤ r := hr₀_nn.trans hr.1.le
      set z : ℂ := (r : ℂ) * Complex.exp (I * (θ₀ : ℂ))
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2
      rw [re_H_eq hz_ball]
      have hpw : ∀ φ : ℝ,
          (-((m + 1 : ℝ)) *
            ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) + C * v φ) ≤
          ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ := by
        intro φ
        have hPnn := poisson_nonneg φ hz_ball
        have hvnn := v_nonpos φ
        have hC_nn : 0 ≤ C := by
          have := hP_le r hr (m + 1) (show m + 1 ≠ m by omega) (a (m + 1))
            ⟨by linarith [d_pos (m + 1)], by linarith [d_pos (m + 1)]⟩
          exact le_trans (poisson_nonneg _ hz_ball) this
        by_cases hφm : φ ∈ J m
        · rw [v_eq_of_mem hφm]
          have h1 : C * (-((m + 1 : ℝ))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC_nn (by linarith [Nat.cast_nonneg (α := ℝ) m])
          linarith
        · by_cases hφ_any : ∃ n : ℕ, φ ∈ J n
          · obtain ⟨n, hn⟩ := hφ_any
            have hne : n ≠ m := fun h => by subst h; exact hφm hn
            have hPn := hP_le r hr n hne φ hn
            have h1 : C * v φ ≤
                ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ :=
              mul_le_mul_of_nonpos_right hPn hvnn
            have h2 : -((m + 1 : ℝ)) *
                ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) hPnn
            linarith
          · push Not at hφ_any
            rw [v_eq_zero_of_not_mem hφ_any]
            have h2 : -((m + 1 : ℝ)) *
                ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) hPnn
            linarith
      have hi_P : IntervalIntegrable (fun φ : ℝ =>
          (1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2)
          volume (-π) π := by
        have hne : ∀ φ : ℝ, Complex.exp (I * (φ : ℂ)) - z ≠ 0 := by
          intro φ h0
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz_ball
          have ha : ‖Complex.exp (I * (φ : ℂ))‖ = 1 := by
            rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
          have : Complex.exp (I * (φ : ℂ)) = z := sub_eq_zero.1 h0
          linarith [congrArg norm this]
        exact Continuous.intervalIntegrable (by
          refine Continuous.div continuous_const ?_ (fun φ => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne φ)))
          fun_prop) _ _
      have hi_lhs : IntervalIntegrable (fun φ : ℝ =>
          -((m + 1 : ℝ)) *
            ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) + C * v φ)
          volume (-π) π :=
        (hi_P.const_mul _).add (intervalIntegrable_v.const_mul C)
      have hmono := intervalIntegral.integral_mono (by linarith [Real.pi_pos]) hi_lhs
        (intervalIntegrable_poisson_mul_v hz_ball) hpw
      rw [intervalIntegral.integral_add (hi_P.const_mul _) (intervalIntegrable_v.const_mul C),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_poisson_eq_two_pi hz_ball] at hmono
      have hval : (1 / (2 * π)) * (-((m + 1 : ℝ)) * (2 * π) + C * Iv) = -M := by
        simp only [M]; field_simp; ring
      have hmul : (1 / (2 * π)) * (-((m + 1 : ℝ)) * (2 * π) + C * Iv) ≤
          (1 / (2 * π)) * ∫ φ in (-π)..π,
            ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ := by
        gcongr
      linarith
    · push Not at hmem
      obtain ⟨r₀, C, hr₀, hr₀_nn, hP_le⟩ := h_off_set Set.univ (fun n _ => hmem n)
      set Iv : ℝ := ∫ φ in (-π)..π, v φ
      set M : ℝ := (C * (-Iv)) / (2 * π)
      refine ⟨r₀, M, hr₀, fun r hr => ?_⟩
      have hr0 : 0 ≤ r := hr₀_nn.trans hr.1.le
      set z : ℂ := (r : ℂ) * Complex.exp (I * (θ₀ : ℂ))
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2
      rw [re_H_eq hz_ball]
      have hpw : ∀ φ : ℝ,
          C * v φ ≤ ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ := by
        intro φ
        by_cases hφ_any : ∃ n : ℕ, φ ∈ J n
        · obtain ⟨n, hn⟩ := hφ_any
          exact mul_le_mul_of_nonpos_right (hP_le r hr n trivial φ hn) (v_nonpos φ)
        · push Not at hφ_any
          rw [v_eq_zero_of_not_mem hφ_any, mul_zero, mul_zero]
      have hmono := intervalIntegral.integral_mono (by linarith [Real.pi_pos])
        (intervalIntegrable_v.const_mul C) (intervalIntegrable_poisson_mul_v hz_ball) hpw
      rw [intervalIntegral.integral_const_mul] at hmono
      have hval : (1 / (2 * π)) * (C * Iv) = -M := by
        simp only [M]; ring
      have hmul : (1 / (2 * π)) * (C * Iv) ≤
          (1 / (2 * π)) * ∫ φ in (-π)..π,
            ((1 - ‖z‖ ^ 2) / ‖Complex.exp (I * (φ : ℂ)) - z‖ ^ 2) * v φ := by
        gcongr
      linarith

lemma no_radial_limit_zero (θ : ℝ) :
    ¬ Filter.Tendsto (fun r : ℝ => f ((r : ℂ) * Complex.exp (I * (θ : ℂ))))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (0 : ℂ)) := by
  intro htend
  obtain ⟨r₀, M, hr₀, hM⟩ := re_H_radial_lower_bound θ
  have hnorm_tend : Filter.Tendsto
      (fun r : ℝ => ‖f ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (0 : ℝ)) := by
    simpa only [norm_zero] using htend.norm
  have hev1 : ∀ᶠ r : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1),
      ‖f ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ < Real.exp (-M) :=
    hnorm_tend.eventually (gt_mem_nhds (Real.exp_pos (-M)))
  have hev2 : ∀ᶠ r : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), r ∈ Set.Ioo r₀ 1 :=
    Ioo_mem_nhdsLT hr₀
  obtain ⟨r, hr1, hr2⟩ := (hev1.and hev2).exists
  have hle : Real.exp (-M) ≤ ‖f ((r : ℂ) * Complex.exp (I * (θ : ℂ)))‖ := by
    rw [f, Complex.norm_exp]
    exact Real.exp_le_exp.mpr (hM r hr2)
  linarith

end OMA.P387505

open OMA.P387505 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387505.main) := by
  intro h
  obtain ⟨θ, hθ⟩ := h f f_isBoundedHolomorphic f_isOuter not_isInvertible
  exact no_radial_limit_zero θ hθ
