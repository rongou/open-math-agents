import FormalConjectures.Paper.RiemannHypothesisEquivalents
import Mathlib

/-!
Ultra-compact proof of the Beurling-Nyman criterion for the Riemann Hypothesis:
- Backward direction via the Mellin transform of `Int.fract (θ / x)` and analytic continuation.
- Forward direction via Borel-Caratheodory + 1-line Hadamard three-circles on `log ζ`,
  Phragmen-Lindelof + Beta integration-by-parts for the uniform ratio bound
  `‖ζ(1/2 + it) / ζ(1/2 + 2δ + it)‖ ≤ C (|t| + 2)^(1/8)`, Riesz-2 Fourier inversion +
  rectangle contour shift for `∑ μ(n) n^(-s-2δ) (1 - n/X)^2`, and Plancherel on `L²(0, 1)`.
-/

namespace OMA_BN

open Real MeasureTheory Complex Filter Topology Set
open scoped FourierTransform BigOperators InnerProductSpace SchwartzMap

noncomputable abbrev μIoc : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

def BNSet : Set (Lp ℝ 2 μIoc) :=
  { f | ∃ (n : ℕ) (c θ : Fin n → ℝ), (∀ ν, θ ν ∈ Ioc (0 : ℝ) 1) ∧
    ∑ ν, c ν * θ ν = 0 ∧ RiemannHypothesis.fractScalarInvSumL2 n c θ = f }

section MellinAndBack

lemma aestronglyMeasurable_cpow_Ioc (w : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ w) μIoc :=
  (ContinuousOn.cpow_const (continuous_ofReal.continuousOn) fun x hx =>
    Or.inl (by simp [hx.1])).aestronglyMeasurable measurableSet_Ioc

lemma integrableOn_cpow_Ioc {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Ioc 0 a) := by
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_cpow' (by simpa using hs)
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le] at hint

lemma integrableOn_rpow_Ioc {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    IntegrableOn (fun x : ℝ => x ^ (σ - 1)) (Ioc 0 a) := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (σ - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le] at hint

lemma integral_cpow_Ioc {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    ∫ x in Ioc (0 : ℝ) a, (x : ℂ) ^ (s - 1) = (a : ℂ) ^ s / s := by
  rw [← intervalIntegral.integral_of_le ha.le]
  have h := integral_cpow (a := (0 : ℝ)) (b := a) (r := s - 1)
    (Or.inl (by simp; linarith))
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, zero_re] at hs; exact lt_irrefl 0 hs
  simpa [sub_add_cancel, zero_cpow hs0] using h

lemma floor_div_eq_tsum {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    (⌊θ / x⌋ : ℂ) = ∑' n : ℕ, (Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun _ => (1 : ℂ)) x := by
  have hpos : 0 ≤ θ / x := div_nonneg hθ.le hx.le
  set N := ⌊θ / x⌋₊
  have hfl : (⌊θ / x⌋ : ℂ) = (N : ℂ) := by
    exact_mod_cast (Int.natCast_floor_eq_floor hpos).symm
  rw [hfl]
  have hmem : ∀ n : ℕ, x ∈ Ioc (0 : ℝ) (θ / (n + 1 : ℝ)) ↔ n < N := fun n => by
    simp only [mem_Ioc, hx, true_and]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < n + 1), ← le_div_iff₀' hx]
    have : (n + 1 : ℝ) ≤ θ / x ↔ n + 1 ≤ N := by
      rw [← Nat.cast_add_one, Nat.le_floor_iff hpos]
    rw [this]; omega
  have htsum : (∑' n : ℕ, (Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun _ => (1 : ℂ)) x) =
      ∑ n ∈ Finset.range N, (Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun _ => (1 : ℂ)) x := by
    refine tsum_eq_sum fun n hn => ?_
    simp only [Finset.mem_range, not_lt] at hn
    exact indicator_of_notMem (fun hm => not_lt.mpr hn ((hmem n).mp hm)) _
  rw [htsum]
  calc (N : ℂ) = ∑ _n ∈ Finset.range N, (1 : ℂ) := by simp
    _ = _ := Finset.sum_congr rfl fun n hn => by
        rw [indicator_of_mem ((hmem n).mpr (Finset.mem_range.mp hn))]

lemma mellin_fract_of_one_lt_re {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      (θ : ℂ) / (s - 1) - (θ : ℂ) ^ s * riemannZeta s / s := by
  have hs0 : 0 < s.re := by linarith
  have hterm : ∀ x ∈ Ioc (0 : ℝ) 1,
      ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
        (θ : ℂ) * (x : ℂ) ^ ((s - 1) - 1) - (⌊θ / x⌋ : ℂ) * (x : ℂ) ^ (s - 1) := fun x hx => by
    rw [Int.fract, ofReal_sub, ofReal_div, ofReal_intCast, sub_mul]
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
    have hpow : (x : ℂ) ^ ((s - 1) - 1) = (x : ℂ) ^ (s - 1) / (x : ℂ) := by
      rw [cpow_sub _ _ hx0, cpow_one]
    rw [hpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hterm]
  have hint1 : IntegrableOn (fun x : ℝ => (θ : ℂ) * (x : ℂ) ^ ((s - 1) - 1)) (Ioc 0 1) :=
    (integrableOn_cpow_Ioc zero_lt_one (by simpa using hs)).const_mul _
  have hint_fl : IntegrableOn (fun x : ℝ => (⌊θ / x⌋ : ℂ) * (x : ℂ) ^ (s - 1)) (Ioc 0 1) := by
    refine hint1.norm.mono' ?_ ?_
    · exact ((measurable_from_top.comp (Int.measurable_floor.comp (measurable_const.div measurable_id))).aestronglyMeasurable.mul
        (aestronglyMeasurable_cpow_Ioc (s - 1)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hnn : (0 : ℝ) ≤ (⌊θ / x⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hθ0.le hx.1.le)
      have hle : (⌊θ / x⌋ : ℝ) ≤ θ / x := Int.floor_le (θ / x)
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
      rw [norm_mul, Complex.norm_intCast, abs_of_nonneg hnn]
      rw [norm_mul, Complex.norm_of_nonneg hθ0.le]
      have hpow : ‖(x : ℂ) ^ ((s - 1) - 1)‖ = ‖(x : ℂ) ^ (s - 1)‖ / x := by
        rw [cpow_sub _ _ hx0, cpow_one, norm_div, Complex.norm_of_nonneg hx.1.le]
      rw [hpow, ← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  rw [integral_sub hint1 hint_fl]
  have hI1 : ∫ x in Ioc (0 : ℝ) 1, (θ : ℂ) * (x : ℂ) ^ ((s - 1) - 1) = (θ : ℂ) / (s - 1) := by
    rw [integral_const_mul, integral_cpow_Ioc zero_lt_one (by simpa using hs)]
    simp [ofReal_one, one_cpow, div_eq_mul_inv]
  have hI2 : ∫ x in Ioc (0 : ℝ) 1, (⌊θ / x⌋ : ℂ) * (x : ℂ) ^ (s - 1) =
      (θ : ℂ) ^ s * riemannZeta s / s := by
    have heq : ∀ x ∈ Ioc (0 : ℝ) 1,
        (⌊θ / x⌋ : ℂ) * (x : ℂ) ^ (s - 1) =
          ∑' n : ℕ, (Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun y => (y : ℂ) ^ (s - 1)) x := fun x hx => by
      rw [floor_div_eq_tsum hθ0 hx.1, ← tsum_mul_right]
      congr 1 with n; by_cases h : x ∈ Ioc (0 : ℝ) (θ / (n + 1 : ℝ)) <;> simp [h]
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    have hsub : ∀ n : ℕ, Ioc (0 : ℝ) (θ / (n + 1 : ℝ)) ⊆ Ioc (0 : ℝ) 1 := fun n =>
      Ioc_subset_Ioc_right (div_le_one_of_le₀ (hθ1.trans (by linarith)) (by positivity))
    have hint_n : ∀ n : ℕ, IntegrableOn
        (fun x : ℝ => (Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun y => (y : ℂ) ^ (s - 1)) x)
        (Ioc 0 1) := fun n => by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (hsub n)]
      exact integrableOn_cpow_Ioc (div_pos hθ0 (by positivity)) hs0
    have hnorm_n : ∀ n : ℕ, ∫ x in Ioc (0 : ℝ) 1,
        ‖(Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun y => (y : ℂ) ^ (s - 1)) x‖ =
        (θ / (n + 1 : ℝ)) ^ s.re / s.re := fun n => by
      have h1 : ∀ x, ‖(Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun y => (y : ℂ) ^ (s - 1)) x‖ =
          (Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun y : ℝ => y ^ (s.re - 1)) x := fun x => by
        by_cases hx : x ∈ Ioc (0 : ℝ) (θ / (n + 1 : ℝ))
        · simp only [hx, indicator_of_mem, norm_cpow_eq_rpow_re_of_pos hx.1, sub_re, one_re]
        · simp [hx]
      simp_rw [h1]
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (hsub n), ← intervalIntegral.integral_of_le (div_pos hθ0 (by positivity)).le,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hs0.ne', sub_zero]
    have hsum_norm : Summable (fun n : ℕ => ∫ x in Ioc (0 : ℝ) 1,
        ‖(Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun y => (y : ℂ) ^ (s - 1)) x‖) := by
      simp_rw [hnorm_n]
      have hrew : (fun n : ℕ => (θ / (n + 1 : ℝ)) ^ s.re / s.re) =
          fun n : ℕ => (θ ^ s.re / s.re) * (((n + 1 : ℕ) : ℝ) ^ s.re)⁻¹ := by
        ext n; rw [div_rpow hθ0.le (by positivity), div_eq_mul_inv, Nat.cast_add_one]; ring
      rw [hrew]
      exact ((Real.summable_nat_rpow_inv.mpr hs).comp_injective Nat.succ_injective).mul_left (θ ^ s.re / s.re)
    have htsum_ne : (∑' n : ℕ, ∫⁻ x in Ioc (0 : ℝ) 1,
        ‖(Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun y => (y : ℂ) ^ (s - 1)) x‖ₑ) ≠ ⊤ := by
      have hof : ∀ n : ℕ, ∫⁻ x in Ioc (0 : ℝ) 1,
          ‖(Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun y => (y : ℂ) ^ (s - 1)) x‖ₑ =
          ENNReal.ofReal (∫ x in Ioc (0 : ℝ) 1,
            ‖(Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun y => (y : ℂ) ^ (s - 1)) x‖) := fun n => by
        rw [ofReal_integral_norm_eq_lintegral_enorm (hint_n n)]
      simp_rw [hof, ← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hsum_norm]
      exact ENNReal.ofReal_ne_top
    rw [integral_tsum (fun n => (hint_n n).aestronglyMeasurable) htsum_ne]
    have heval_n : ∀ n : ℕ, ∫ x in Ioc (0 : ℝ) 1,
        (Ioc (0 : ℝ) (θ / (n + 1 : ℝ))).indicator (fun y => (y : ℂ) ^ (s - 1)) x =
        ((θ : ℂ) ^ s / s) * (1 / (n + 1 : ℂ) ^ s) := fun n => by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (hsub n), integral_cpow_Ioc (div_pos hθ0 (by positivity)) hs0]
      have hdiv : ((θ / (n + 1 : ℝ) : ℝ) : ℂ) ^ s = (θ : ℂ) ^ s / (n + 1 : ℂ) ^ s := by
        have hn0 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hθ0 hn0).ne'),
          cpow_def_of_ne_zero (ofReal_ne_zero.mpr hθ0.ne'),
          cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'),
          ← Complex.exp_sub, ← Complex.ofReal_log (div_pos hθ0 hn0).le,
          Real.log_div hθ0.ne' hn0.ne', ofReal_sub,
          Complex.ofReal_log hθ0.le, show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_log hn0.le, sub_mul]
      rw [hdiv]; ring
    simp_rw [heval_n]
    rw [tsum_mul_left, ← zeta_eq_tsum_one_div_nat_add_one_cpow hs]; ring
  rw [hI1, hI2]

lemma differentiableOn_mellin_fract (θ : ℝ) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  set ε : ℝ := s₀.re / 2
  have hε : 0 < ε := by positivity
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun x : ℝ => ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) μIoc :=
    Eventually.of_forall fun s =>
      ((Complex.continuous_ofReal.measurable.comp
        (measurable_fract.comp (measurable_const.div measurable_id))).aestronglyMeasurable.mul
        (aestronglyMeasurable_cpow_Ioc (s - 1)))
  have hF_int : Integrable (fun x : ℝ => ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s₀ - 1)) μIoc := by
    refine (integrableOn_rpow_Ioc zero_lt_one hs₀').mono' (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul, Complex.norm_of_nonneg (Int.fract_nonneg _), norm_cpow_eq_rpow_re_of_pos hx.1, sub_re, one_re]
    exact mul_le_of_le_one_left (rpow_nonneg hx.1.le _) (Int.fract_lt_one _).le
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ => ((Int.fract (θ / x) : ℝ) : ℂ) * ((x : ℂ) ^ (s₀ - 1) * Complex.log x)) μIoc :=
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_fract.comp (measurable_const.div measurable_id))).aestronglyMeasurable.mul
      ((aestronglyMeasurable_cpow_Ioc (s₀ - 1)).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable).aestronglyMeasurable))
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  have hbound_int : Integrable (fun x : ℝ => δ⁻¹ * x ^ (δ - 1)) μIoc :=
    (integrableOn_rpow_Ioc zero_lt_one hδ).const_mul _
  have hderiv : ∀ᵐ x ∂μIoc, ∀ s ∈ Metric.ball s₀ ε,
      HasDerivAt (fun s : ℂ => ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1))
        (((Int.fract (θ / x) : ℝ) : ℂ) * ((x : ℂ) ^ (s - 1) * Complex.log x)) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx s _
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
    simpa using ((hasDerivAt_id s).sub_const 1).const_cpow (Or.inl hx0) |>.const_mul ((Int.fract (θ / x) : ℝ) : ℂ)
  have hbound : ∀ᵐ x ∂μIoc, ∀ s ∈ Metric.ball s₀ ε,
      ‖((Int.fract (θ / x) : ℝ) : ℂ) * ((x : ℂ) ^ (s - 1) * Complex.log x)‖ ≤ δ⁻¹ * x ^ (δ - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx s hs
    have hre : ε ≤ s.re := by
      have h1 : |s.re - s₀.re| < ε := (abs_re_le_norm (s - s₀)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
      have h2 := (abs_lt.mp h1).1
      dsimp [ε] at h2 ⊢; linarith
    have hlog : |Real.log x| ≤ δ⁻¹ * x ^ (-δ) := by
      have h1 : -Real.log x = Real.log (x⁻¹) := by rw [Real.log_inv]
      have h2 : Real.log (x⁻¹) ≥ 0 := Real.log_nonneg ((one_le_inv₀ hx.1).mpr hx.2)
      rw [abs_of_nonpos (by linarith), h1]
      have h3 : δ * Real.log (x⁻¹) = Real.log ((x⁻¹) ^ δ) := by rw [Real.log_rpow (inv_pos.mpr hx.1)]
      have h4 : Real.log ((x⁻¹) ^ δ) ≤ (x⁻¹) ^ δ :=
        (Real.log_le_sub_one_of_pos (rpow_pos_of_pos (inv_pos.mpr hx.1) _)).trans (by linarith)
      rw [inv_rpow hx.1.le, ← rpow_neg hx.1.le] at h3 h4
      rw [← mul_le_mul_iff_right₀ hδ, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      linarith
    have hpow : x ^ (s.re - 1) ≤ x ^ (ε - 1) :=
      rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Int.fract_nonneg _), norm_cpow_eq_rpow_re_of_pos hx.1,
      sub_re, one_re, ← Complex.ofReal_log hx.1.le, Complex.norm_real, Real.norm_eq_abs]
    calc Int.fract (θ / x) * (x ^ (s.re - 1) * |Real.log x|)
        ≤ 1 * (x ^ (ε - 1) * (δ⁻¹ * x ^ (-δ))) :=
          mul_le_mul (Int.fract_lt_one _).le
            (mul_le_mul hpow hlog (abs_nonneg _) (rpow_nonneg hx.1.le _))
            (mul_nonneg (rpow_nonneg hx.1.le _) (abs_nonneg _)) zero_le_one
      _ = δ⁻¹ * (x ^ (ε - 1) * x ^ (-δ)) := by ring
      _ = δ⁻¹ * x ^ (δ - 1) := by rw [← rpow_add hx.1]; congr 2; dsimp [δ]; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε)
    hF_meas hF_int hF'_meas hbound hbound_int hderiv).2
  exact hd.differentiableAt.differentiableWithinAt

lemma isPreconnected_re_pos_diff_one : IsPreconnected ({z : ℂ | 0 < z.re} \ {1}) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hre_seg : ∀ (a b : ℂ) (t : ℝ), ((1 - (t : ℂ)) * a + (t : ℂ) * b).re = (1 - t) * a.re + t * b.re := fun a b t => by
    simp [Complex.add_re, Complex.mul_re]
  have him_seg : ∀ (a b : ℂ) (t : ℝ), ((1 - (t : ℂ)) * a + (t : ℂ) * b).im = (1 - t) * a.im + t * b.im := fun a b t => by
    simp [Complex.add_im, Complex.mul_im]
  have hseg : ∀ a b : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) → JoinedIn U a b := fun a b hab =>
    ⟨{ toFun := fun t => (1 - (t : ℂ)) * a + (t : ℂ) * b
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp }, fun t => hab t t.2⟩
  have hpath : ∀ z ∈ U, JoinedIn U 2 z := fun z hz => by
    have hzre : 0 < z.re := hz.1
    by_cases him : z.im = 0
    · by_cases hre : 1 < z.re
      · exact hseg 2 z fun t ht => ⟨by rw [Set.mem_ofPred_eq, hre_seg]; simp; nlinarith [ht.1, ht.2],
          fun h1 => by have := congrArg re h1; rw [hre_seg] at this; simp at this; nlinarith [ht.1, ht.2, hre, mul_nonneg ht.1 (sub_nonneg.mpr hre.le)]⟩
      · have hzlt : z.re < 1 := lt_of_le_of_ne (not_lt.mp hre) (fun h => hz.2 (Complex.ext h him))
        have h1 : JoinedIn U 2 (2 + I) := hseg 2 (2 + I) fun t ht =>
          ⟨by rw [Set.mem_ofPred_eq, hre_seg]; simp; linarith [ht.1, ht.2],
           fun h1 => by have := congrArg re h1; rw [hre_seg] at this; simp at this; linarith⟩
        have h2 : JoinedIn U (2 + I) (z + I) := hseg (2 + I) (z + I) fun t ht =>
          ⟨by rw [Set.mem_ofPred_eq, hre_seg]; simp; nlinarith [ht.1, ht.2],
           fun h1 => by have := congrArg im h1; rw [him_seg] at this; simp [him] at this⟩
        have h3 : JoinedIn U (z + I) z := hseg (z + I) z fun t ht =>
          ⟨by rw [Set.mem_ofPred_eq, hre_seg]; simp; nlinarith [ht.1, ht.2],
           fun h1 => by have := congrArg re h1; rw [hre_seg] at this; simp at this; linarith⟩
        exact (h1.trans h2).trans h3
    · have h1 : JoinedIn U 2 (2 + z.im * I) := hseg 2 (2 + z.im * I) fun t ht =>
        ⟨by rw [Set.mem_ofPred_eq, hre_seg]; simp; linarith [ht.1, ht.2],
         fun h1 => by have := congrArg re h1; rw [hre_seg] at this; simp at this; linarith⟩
      have h2 : JoinedIn U (2 + z.im * I) z := hseg (2 + z.im * I) z fun t ht =>
        ⟨by rw [Set.mem_ofPred_eq, hre_seg]; simp; nlinarith [ht.1, ht.2, mul_nonneg ht.1 hzre.le],
         fun h1 => by have := congrArg im h1; rw [him_seg] at this; simp at this; exact him (by linarith)⟩
      exact h1.trans h2
  have hpc : IsPathConnected U := ⟨2, ⟨by norm_num, by norm_num⟩, hpath⟩
  exact hpc.isConnected.isPreconnected

lemma mellin_fract {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      (θ : ℂ) / (s - 1) - (θ : ℂ) ^ s * riemannZeta s / s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hUopen : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  let f : ℂ → ℂ := fun z => ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (z - 1)
  let g : ℂ → ℂ := fun z => (θ : ℂ) / (z - 1) - (θ : ℂ) ^ z * riemannZeta z / z
  have hf : AnalyticOnNhd ℂ f U :=
    ((differentiableOn_mellin_fract θ).mono sdiff_subset).analyticOnNhd hUopen
  have hg : AnalyticOnNhd ℂ g U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUopen
    have hz0 : z ≠ 0 := fun h => by have hre : 0 < z.re := hz.1; rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hz1 : z ≠ 1 := hz.2
    have hθc : (θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hθ0.ne'
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => (θ : ℂ) / (w - 1)) z :=
      (differentiableAt_const _).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz1)
    have hd2 : DifferentiableAt ℂ (fun w : ℂ => (θ : ℂ) ^ w * riemannZeta w / w) z :=
      ((differentiableAt_id.const_cpow (Or.inl hθc)).mul (differentiableAt_riemannZeta hz1)).div
        differentiableAt_id hz0
    exact (hd1.sub hd2).differentiableWithinAt
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hev : f =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact mellin_fract_of_one_lt_re hθ0 hθ1 hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_re_pos_diff_one h2U hev ⟨hs, hs1⟩

lemma norm_zeta_le {s : ℂ} (hre : 1 / 4 ≤ s.re) (h1 : 1 / 2 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 6 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  have hsne0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs0; linarith
  have hsne1 : s ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at h1; linarith
  have hm := mellin_fract zero_lt_one le_rfl hs0 hsne1
  rw [ofReal_one, one_cpow, one_mul] at hm
  have hzeta : riemannZeta s = s * (1 / (s - 1) - ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (1 / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) := by
    have hmul := congrArg (fun z => s * z) hm
    simp only [mul_sub] at hmul
    rw [mul_div_cancel₀ _ hsne0] at hmul
    linear_combination hmul
  rw [hzeta, norm_mul]
  have hint_le : ‖∫ x in Ioc (0 : ℝ) 1, ((Int.fract (1 / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)‖ ≤ 4 := by
    calc ‖∫ x in Ioc (0 : ℝ) 1, ((Int.fract (1 / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)‖
        ≤ ∫ x in Ioc (0 : ℝ) 1, ‖((Int.fract (1 / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioc (0 : ℝ) 1, x ^ (s.re - 1) := by
          refine setIntegral_mono_on ?_ (integrableOn_rpow_Ioc zero_lt_one hs0) measurableSet_Ioc fun x hx => ?_
          · exact ((integrableOn_rpow_Ioc zero_lt_one hs0).mono'
              (((Complex.continuous_ofReal.measurable.comp
                (measurable_fract.comp (measurable_const.div measurable_id))).aestronglyMeasurable.mul
                (aestronglyMeasurable_cpow_Ioc (s - 1))))
              (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
                  change ‖((Int.fract (1 / y) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)‖ ≤ _
                  rw [norm_mul, Complex.norm_of_nonneg (Int.fract_nonneg _), norm_cpow_eq_rpow_re_of_pos hy.1, sub_re, one_re]
                  exact mul_le_of_le_one_left (rpow_nonneg hy.1.le _) (Int.fract_lt_one _).le)).norm
          · rw [norm_mul, Complex.norm_of_nonneg (Int.fract_nonneg _), norm_cpow_eq_rpow_re_of_pos hx.1, sub_re, one_re]
            exact mul_le_of_le_one_left (rpow_nonneg hx.1.le _) (Int.fract_lt_one _).le
      _ = 1 / s.re := by
          rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
          simp [Real.zero_rpow hs0.ne']
      _ ≤ 4 := by rw [div_le_iff₀ hs0]; linarith
  have h1le : ‖(1 : ℂ) / (s - 1)‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (by linarith : 0 < ‖s - 1‖)]; linarith
  calc ‖s‖ * ‖1 / (s - 1) - ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (1 / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)‖
      ≤ ‖s‖ * (‖(1 : ℂ) / (s - 1)‖ + ‖∫ x in Ioc (0 : ℝ) 1, ((Int.fract (1 / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖s‖ * (2 + 4) := mul_le_mul_of_nonneg_left (add_le_add h1le hint_le) (norm_nonneg _)
    _ = 6 * ‖s‖ := by ring

lemma norm_zeta_sub_one_le {s : ℂ} (hre : 3 ≤ s.re) : ‖riemannZeta s - 1‖ ≤ 1 / 2 := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsum : Summable (fun n : ℕ => 1 / (n + 1 : ℂ) ^ s) := by
    have h0 := (Complex.summable_one_div_nat_cpow.mpr hs1).comp_injective Nat.succ_injective
    exact h0.congr fun n => by simp [one_div]
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
  have hsum2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) + 1 : ℂ) ^ s) :=
    (hsum.comp_injective Nat.succ_injective).congr fun n => by simp
  have hnorm_le : ∀ n : ℕ, ‖1 / ((n + 1 : ℕ) + 1 : ℂ) ^ s‖ ≤ (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := fun n => by
    have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have heq : (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) = 1 / (2 * (n + 2 : ℝ) * (n + 1 : ℝ)) := by
      field_simp; ring
    rw [heq, norm_div, norm_one, show ((n + 1 : ℕ) + 1 : ℂ) = ((n + 2 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos hpos]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : (n + 2 : ℝ) ^ (3 : ℝ) ≤ (n + 2 : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hre
    have h2 : 2 * (n + 2 : ℝ) * (n + 1 : ℝ) ≤ (n + 2 : ℝ) ^ (3 : ℕ) := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hcube : (n + 2 : ℝ) ^ (3 : ℕ) = (n + 2 : ℝ) * (n + 2 : ℝ) * (n + 2 : ℝ) := by ring
      nlinarith
    calc 2 * (n + 2 : ℝ) * (n + 1 : ℝ) ≤ (n + 2 : ℝ) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; exact h2
      _ ≤ (n + 2 : ℝ) ^ s.re := h1
  have htele : HasSum (fun n : ℕ => (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))) (1 / 2) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) _).mpr ?_
    · have : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / (n + 1 : ℝ) := one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    · have hsum_eq : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) =
          1 / 2 - 1 / (2 * (N + 1 : ℝ)) := fun N => by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
      simp_rw [hsum_eq]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N + 1 : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)))
      simpa using tendsto_const_nhds.sub h0
  calc ‖∑' n : ℕ, 1 / ((n + 1 : ℕ) + 1 : ℂ) ^ s‖
      ≤ ∑' n : ℕ, ‖1 / ((n + 1 : ℕ) + 1 : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hsum2.norm
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) :=
        hsum2.norm.tsum_le_tsum hnorm_le htele.summable
    _ = 1 / 2 := htele.tsum_eq

lemma rh_of_no_zero_half_one
    (h : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hzs htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hpos : 0 < s.re
    · have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n heq => by
        have := congrArg re heq; simp at this; linarith
      have h1s := riemannZeta_one_sub hs_nat hs1
      rw [hzs, mul_zero] at h1s
      exact h (1 - s) (by simp; linarith) (by simp; linarith) h1s
    · push Not at hpos
      have hs0 : s ≠ 0 := fun h0 => by rw [h0, riemannZeta_zero] at hzs; norm_num at hzs
      have h1s_nat : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := fun n heq => by
        have := congrArg re heq; simp at this; linarith
      have h1s_ne1 : 1 - s ≠ 1 := fun heq => hs0 (by linear_combination -heq)
      have hfe := riemannZeta_one_sub h1s_nat h1s_ne1
      rw [sub_sub_cancel] at hfe
      rw [hfe] at hzs
      have hz1s : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
      have hG : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
      have h2pi : (2 * (π : ℂ)) ^ (-(1 - s)) ≠ 0 :=
        cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)))
      have hcos0 : Complex.cos (π * (1 - s) / 2) = 0 := by
        rcases mul_eq_zero.mp hzs with h1 | h2
        · rcases mul_eq_zero.mp h1 with h11 | h12
          · rcases mul_eq_zero.mp h11 with h111 | h112
            · rcases mul_eq_zero.mp h111 with h20 | hpow0
              · exact absurd h20 two_ne_zero
              · exact absurd hpow0 h2pi
            · exact absurd h112 hG
          · exact h12
        · exact absurd h2 hz1s
      rw [Complex.cos_eq_zero_iff] at hcos0
      obtain ⟨k, hk⟩ := hcos0
      have hsk : s = -2 * (k : ℂ) := by
        have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
        have : (1 - s) = (2 * (k : ℂ) + 1) := by
          apply mul_left_cancel₀ hpi
          linear_combination 2 * hk
        linear_combination -this
      have hk_pos : 0 < k := by
        have hre := congrArg re hsk; simp at hre
        have hk0 : k ≠ 0 := fun h0 => hs0 (by rw [hsk, h0]; simp)
        have hkn : (0 : ℝ) ≤ (k : ℝ) := by linarith
        have hkz : (0 : ℤ) ≤ k := by exact_mod_cast hkn
        omega
      refine htriv ⟨(k - 1).toNat, ?_⟩
      have hkn : ((k - 1).toNat : ℤ) + 1 = k := by omega
      rw [hsk, show ((k - 1).toNat : ℂ) + 1 = (k : ℂ) by exact_mod_cast hkn]
  · by_cases hlt1 : s.re < 1
    · exact h s hgt hlt1 hzs
    · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hlt1) hzs

lemma rh_of_dense (hd : Dense BNSet) : RiemannHypothesis := by
  refine rh_of_no_zero_half_one fun s hs_half hs_one hzs => ?_
  have hs0 : 0 < s.re := by linarith
  have hs_ne0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs0; linarith
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, one_re] at hs_one; linarith
  let g : ℝ → ℂ := fun x => (x : ℂ) ^ (starRingEnd ℂ s - 1)
  have hg2 : MemLp g 2 μIoc := by
    have hmeas : AEStronglyMeasurable g μIoc := aestronglyMeasurable_cpow_Ioc _
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hrew : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 = x ^ ((2 * s.re - 1) - 1) := fun x hx => by
      simp only [g, norm_cpow_eq_rpow_re_of_pos hx.1, sub_re, conj_re, one_re]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; congr 1; push_cast; ring
    exact (integrableOn_rpow_Ioc zero_lt_one (by linarith : 0 < 2 * s.re - 1)).congr_fun
      (fun x hx => (hrew x hx).symm) measurableSet_Ioc
  let gL2 : Lp ℂ 2 μIoc := hg2.toLp g
  let emb : Lp ℝ 2 μIoc →L[ℝ] Lp ℂ 2 μIoc := Complex.ofRealCLM.compLpL 2 μIoc
  let L : Lp ℝ 2 μIoc →L[ℝ] ℂ := ((innerSL ℂ gL2).restrictScalars ℝ).comp emb
  have hL_eval : ∀ (f : ℝ → ℝ) (hf : MemLp f 2 μIoc),
      L (hf.toLp f) = ∫ x in Ioc (0 : ℝ) 1, (f x : ℂ) * (x : ℂ) ^ (s - 1) := fun f hf => by
    change ∫ x in Ioc (0 : ℝ) 1, inner ℂ (gL2 x) (emb (hf.toLp f) x) = _
    refine integral_congr_ae ?_
    filter_upwards [hg2.coeFn_toLp, Complex.ofRealCLM.coeFn_compLpL (hf.toLp f), hf.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioc] with x hxg hxemb hxf hx
    rw [hxg, hxemb, hxf]
    change ((f x : ℂ) * starRingEnd ℂ ((x : ℂ) ^ (starRingEnd ℂ s - 1))) = _
    congr 1
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
    rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hx0, ← Complex.exp_conj, map_mul, map_sub, map_one,
      RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.ofReal_log hx.1.le, Complex.conj_ofReal]
  have hL_zero_BN : ∀ f ∈ BNSet, L f = 0 := by
    rintro _ ⟨n, c, θ, hθ, hsum, rfl⟩
    simp only [RiemannHypothesis.fractScalarInvSumL2, map_sum, map_smul, Complex.real_smul]
    have hterm : ∀ ν : Fin n, L ((RiemannHypothesis.fractScalarInv_memLp2 (θ ν)).toLp _) =
        (θ ν : ℂ) / (s - 1) := fun ν => by
      rw [hL_eval _ (RiemannHypothesis.fractScalarInv_memLp2 (θ ν))]
      change ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ ν / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) = _
      rw [mellin_fract (hθ ν).1 (hθ ν).2 hs0 hs_ne1, hzs, mul_zero, zero_div, sub_zero]
    simp_rw [hterm, ← mul_div_assoc, ← Finset.sum_div]
    have hsumC : (∑ ν : Fin n, (c ν : ℂ) * (θ ν : ℂ)) = 0 := by exact_mod_cast hsum
    rw [hsumC, zero_div]
  have hL_all : ∀ f : Lp ℝ 2 μIoc, L f = 0 := fun f => by
    have hcl : IsClosed {x : Lp ℝ 2 μIoc | L x = 0} := isClosed_eq L.continuous continuous_const
    have hsub : closure BNSet ⊆ {x : Lp ℝ 2 μIoc | L x = 0} := hcl.closure_subset_iff.mpr hL_zero_BN
    exact hsub (hd f)
  have h1mem : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μIoc :=
    MemLp.of_bound aestronglyMeasurable_const 1 (Eventually.of_forall fun _ => by simp)
  have h1zero := hL_all (h1mem.toLp _)
  rw [hL_eval _ h1mem] at h1zero
  simp only [ofReal_one, one_mul, integral_cpow_Ioc zero_lt_one hs0, one_cpow] at h1zero
  exact div_ne_zero one_ne_zero hs_ne0 h1zero

end MellinAndBack

section InvZetaBounds

lemma zeta_ne_zero_of_half_lt_re (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  by_cases hlt : s.re < 1
  · intro h0
    have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      simp at hs; linarith
    have hhalf := hRH s h0 htriv hs1
    linarith
  · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hlt)

noncomputable def invZeta (s : ℂ) : ℂ := if s = 1 then 0 else (riemannZeta s)⁻¹

lemma invZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) : invZeta s = (riemannZeta s)⁻¹ := if_neg hs

lemma differentiableOn_invZeta (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ invZeta {s : ℂ | 1 / 2 < s.re} := by
  have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have hdiff_ne : DifferentiableOn ℂ invZeta ({s : ℂ | 1 / 2 < s.re} \ {1}) := by
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hne : riemannZeta z ≠ 0 := zeta_ne_zero_of_half_lt_re hRH hz.1 hz1
    have hd : DifferentiableAt ℂ (fun w => (riemannZeta w)⁻¹) z :=
      (differentiableAt_riemannZeta hz1).inv hne
    have heq : invZeta =ᶠ[𝓝 z] fun w => (riemannZeta w)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
      exact if_neg hw
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt
  have htend : Tendsto invZeta (𝓝[≠] 1) (𝓝 0) := by
    have hnum : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
      have h : Tendsto (fun s : ℂ => s - 1) (𝓝 (1 : ℂ)) (𝓝 ((1 : ℂ) - 1)) :=
        tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun s : ℂ => (s - 1) / ((s - 1) * riemannZeta s)) (𝓝[≠] 1) (𝓝 (0 / 1)) :=
      hnum.div riemannZeta_residue_one one_ne_zero
    rw [zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [invZeta_of_ne_one hs, div_mul_eq_div_div, div_self hs0, one_div]
  have hupd : Function.update invZeta 1 (limUnder (𝓝[≠] 1) invZeta) = invZeta := by
    rw [htend.limUnder_eq]
    ext z; by_cases h : z = 1 <;> simp [h, invZeta]
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[≠] 1) fun z => ‖invZeta z - invZeta 1‖ := by
    have h0 : Tendsto (fun z => ‖invZeta z - invZeta 1‖) (𝓝[≠] 1) (𝓝 0) := by
      simpa [invZeta] using htend.norm
    exact ⟨1, eventually_map.mpr (h0.eventually (gt_mem_nhds zero_lt_one) |>.mono fun _ h => h.le)⟩
  have h1 := Complex.differentiableOn_update_limUnder_of_isLittleO
    (hopen.mem_nhds (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re)) hdiff_ne hbd.isLittleO_sub_self_inv
  rwa [hupd] at h1

lemma exists_holomorphic_log_ball {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball c R)) (h0 : ∀ w ∈ Metric.ball c R, g w ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball c R) ∧
      (∀ w ∈ Metric.ball c R, Complex.exp (L w) = g w) ∧ L c = Complex.log (g c) := by
  have hconv : Convex ℝ (Metric.ball c R) := convex_ball c R
  have hne : (Metric.ball c R).Nonempty := ⟨c, Metric.mem_ball_self hR⟩
  have hsc : IsSimplyConnected (Metric.ball c R) := by
    have : ContractibleSpace (Metric.ball c R) := hconv.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace (Metric.ball c R))
  have hnot0 : (0 : ℂ) ∉ g '' Metric.ball c R := by
    rintro ⟨w, hw, hgw⟩; exact h0 w hw hgw
  obtain ⟨L₀, hL₀c, hL₀e⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc Metric.isOpen_ball hg.continuousOn hnot0
  set shift : ℂ := Complex.log (g c) - L₀ c
  have hexp_shift : Complex.exp shift = 1 := by
    have hc0 : Complex.exp (L₀ c) = g c := hL₀e (Metric.mem_ball_self hR)
    rw [Complex.exp_sub, Complex.exp_log (h0 c (Metric.mem_ball_self hR)), hc0,
      div_self (h0 c (Metric.mem_ball_self hR))]
  let L : ℂ → ℂ := fun w => L₀ w + shift
  have hLc : ContinuousOn L (Metric.ball c R) := hL₀c.add continuousOn_const
  have hLe : ∀ w ∈ Metric.ball c R, Complex.exp (L w) = g w := fun w hw => by
    simp only [L, Complex.exp_add, hexp_shift, mul_one]; exact hL₀e hw
  refine ⟨L, fun z hz => ?_, hLe, by simp [L, shift]⟩
  have hgz : g z ≠ 0 := h0 z hz
  have hopen_ball : Metric.ball c R ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
  have hL_cont : ContinuousAt L z := hLc.continuousAt hopen_ball
  have hg_cont : ContinuousAt g z := hg.continuousOn.continuousAt hopen_ball
  have hdiv_cont : ContinuousAt (fun w => g w / g z) z := hg_cont.div_const _
  have hlog_eq : ∀ᶠ w in 𝓝 z, L w = L z + Complex.log (g w / g z) := by
    have h1 : ∀ᶠ w in 𝓝 z, ‖L w - L z‖ < π :=
      ((hL_cont.sub (continuousAt_const (y := L z))).norm.tendsto).eventually (by simpa using gt_mem_nhds pi_pos)
    have h2 : ∀ᶠ w in 𝓝 z, 0 < (g w / g z).re :=
      (Complex.continuous_re.continuousAt.comp hdiv_cont).eventually
        (by simpa [div_self hgz] using lt_mem_nhds zero_lt_one)
    filter_upwards [hopen_ball, h1, h2] with w hw hnorm hre
    have hexp_eq : Complex.exp (L w - L z) = Complex.exp (Complex.log (g w / g z)) := by
      rw [Complex.exp_sub, hLe w hw, hLe z hz, Complex.exp_log (by intro h; rw [h, zero_re] at hre; linarith)]
    have him1 : |(L w - L z).im| < π := (abs_im_le_norm _).trans_lt hnorm
    have him2 : |(Complex.log (g w / g z)).im| < π := by
      rw [Complex.log_im]; exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, by
        have hne : g w / g z ∉ Complex.slitPlaneᶜ := fun hc => by
          rw [Set.mem_compl_iff, Complex.mem_slitPlane_iff] at hc; exact hc (Or.inl hre)
        exact lt_of_le_of_ne (Complex.arg_le_pi _) fun heq => by
          have := Complex.arg_eq_pi_iff.mp heq; linarith⟩
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨k, hk⟩ := hexp_eq
    have him := congrArg im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero,
      zero_mul, mul_one, mul_re, sub_zero, Complex.re_ofNat] at him
    have hk0 : k = 0 := by
      have habs : |(k : ℝ) * (2 * π)| < 2 * π := by
        have hsub : (k : ℝ) * (2 * π) = (L w - L z).im - (Complex.log (g w / g z)).im := by linarith
        rw [hsub]
        calc |(L w - L z).im - (Complex.log (g w / g z)).im|
            ≤ |(L w - L z).im| + |(Complex.log (g w / g z)).im| := abs_sub _ _
          _ < π + π := add_lt_add him1 him2
          _ = 2 * π := by ring
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at habs
      have hk1 : |(k : ℝ)| < 1 := by nlinarith [pi_pos]
      have hkz : |k| < 1 := by exact_mod_cast hk1
      exact Int.abs_lt_one_iff.mp hkz
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    linear_combination hk
  have hd_rhs : DifferentiableAt ℂ (fun w => L z + Complex.log (g w / g z)) z := by
    refine (differentiableAt_const _).add ?_
    refine DifferentiableAt.clog ?_ (Or.inl (by simp [div_self hgz]))
    exact (hg.differentiableAt hopen_ball).div_const _
  exact (hd_rhs.congr_of_eventuallyEq hlog_eq).differentiableWithinAt

lemma hadamard_three_circles {f : ℂ → ℂ} {c : ℂ} {r₁ r₂ r₃ R M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr₃R : r₃ < R)
    (hM₁ : 0 < M₁) (hM₃ : M₁ ≤ M₃)
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (h1 : ∀ w, ‖w - c‖ = r₁ → ‖f w‖ ≤ M₁)
    (h3 : ∀ w, ‖w - c‖ = r₃ → ‖f w‖ ≤ M₃)
    {w : ℂ} (hw1 : r₁ ≤ ‖w - c‖) (hw2 : ‖w - c‖ ≤ r₂) :
    ‖f w‖ ≤ M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
      M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hr₃ : 0 < r₃ := hr₂.trans hr₂₃
  have hM₃_pos : 0 < M₃ := hM₁.trans_le hM₃
  set a : ℝ := Real.log r₁
  set b : ℝ := Real.log r₃
  have hab : a < b := Real.log_lt_log hr₁ (hr₁₂.trans hr₂₃)
  set γ : ℝ := Real.log (M₃ / M₁) / (b - a)
  have hγ_nn : 0 ≤ γ := div_nonneg (Real.log_nonneg ((one_le_div hM₁).mpr hM₃)) (sub_pos.mpr hab).le
  let g : ℂ → ℂ := fun z => f (c + Complex.exp z) * Complex.exp (-(γ : ℂ) * z)
  have hmaps : MapsTo (fun z : ℂ => c + Complex.exp z) (re ⁻¹' Icc a b) (Metric.ball c R) := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hz.2).trans_lt (by rwa [Real.exp_log hr₃])
  have hdiff_cl : DiffContOnCl ℂ g (re ⁻¹' Ioo a b) := by
    have hcl : closure (re ⁻¹' Ioo a b) ⊆ re ⁻¹' Icc a b := by
      have : IsClosed (re ⁻¹' Icc a b) := isClosed_Icc.preimage Complex.continuous_re
      exact this.closure_subset_iff.mpr (preimage_mono Ioo_subset_Icc_self)
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have hzm : c + Complex.exp z ∈ Metric.ball c R := hmaps (Ioo_subset_Icc_self hz)
      have hd1 : DifferentiableAt ℂ (fun u => f (c + Complex.exp u)) z :=
        (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hzm)).comp z
          ((differentiableAt_const c).add Complex.differentiableAt_exp)
      exact (hd1.mul (Complex.differentiableAt_exp.comp z
        ((differentiableAt_const _).mul differentiableAt_id))).differentiableWithinAt
    · have hzm : c + Complex.exp z ∈ Metric.ball c R := hmaps (hcl hz)
      have hc1 : ContinuousAt (fun u => f (c + Complex.exp u)) z :=
        ContinuousAt.comp (f := fun u => c + Complex.exp u)
          (hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hzm)) (by fun_prop)
      exact (hc1.mul (by fun_prop : ContinuousAt (fun u : ℂ => Complex.exp (-(γ : ℂ) * u)) z)).continuousWithinAt
  have hK_bdd : ∃ K : ℝ, ∀ z ∈ re ⁻¹' Ioo a b, ‖g z‖ ≤ K := by
    have hcomp : IsCompact (Metric.closedBall c r₃) := isCompact_closedBall c r₃
    have hfc : ContinuousOn (fun u => ‖f u‖) (Metric.closedBall c r₃) :=
      (hf.continuousOn.mono (Metric.closedBall_subset_ball hr₃R)).norm
    obtain ⟨K₀, hK₀⟩ := hcomp.bddAbove_image hfc
    refine ⟨max K₀ 0 * Real.exp (-γ * a), fun z hz => ?_⟩
    have hzm : c + Complex.exp z ∈ Metric.closedBall c r₃ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
      exact (Real.exp_le_exp.mpr hz.2.le).trans_eq (Real.exp_log hr₃)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(γ : ℂ) * z).re = -γ * z.re := by simp [Complex.mul_re]
    rw [hre]
    exact mul_le_mul ((hK₀ ⟨_, hzm, rfl⟩).trans (le_max_left _ _))
      (Real.exp_le_exp.mpr (by nlinarith [hz.1.le, hγ_nn])) (Real.exp_nonneg _) (le_max_right _ _)
  have hO : ∃ c₀ < π / (b - a), ∃ B, g =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
      fun z => Real.exp (B * Real.exp (c₀ * |z.im|)) := by
    obtain ⟨K, hK⟩ := hK_bdd
    refine ⟨0, div_pos pi_pos (sub_pos.mpr hab), 0, Asymptotics.IsBigO.of_bound (max K 0) ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with z hz
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    exact (hK z hz).trans (le_max_left _ _)
  set C : ℝ := M₁ * Real.exp (-γ * a)
  have hle_a : ∀ z : ℂ, z.re = a → ‖g z‖ ≤ C := fun z hz => by
    rw [norm_mul, Complex.norm_exp, show (-(γ : ℂ) * z).re = -γ * a by simp [Complex.mul_re, hz]]
    have hnorm : ‖(c + Complex.exp z) - c‖ = r₁ := by
      rw [add_sub_cancel_left, Complex.norm_exp, hz, Real.exp_log hr₁]
    exact mul_le_mul_of_nonneg_right (h1 _ hnorm) (Real.exp_nonneg _)
  have hle_b : ∀ z : ℂ, z.re = b → ‖g z‖ ≤ C := fun z hz => by
    rw [norm_mul, Complex.norm_exp, show (-(γ : ℂ) * z).re = -γ * b by simp [Complex.mul_re, hz]]
    have hnorm : ‖(c + Complex.exp z) - c‖ = r₃ := by
      rw [add_sub_cancel_left, Complex.norm_exp, hz, Real.exp_log hr₃]
    have hCeq : M₃ * Real.exp (-γ * b) = C := by
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      have h1' : Real.exp (-γ * b) = Real.exp (-γ * a) * Real.exp (-Real.log (M₃ / M₁)) := by
        rw [← Real.exp_add]; congr 1
        dsimp [γ]; field_simp; ring
      rw [h1', Real.exp_neg, Real.exp_log (div_pos hM₃_pos hM₁), inv_div]
      dsimp [C]; field_simp
    rw [← hCeq]
    exact mul_le_mul_of_nonneg_right (h3 _ hnorm) (Real.exp_nonneg _)
  have hwc : w - c ≠ 0 := by intro h; rw [h, norm_zero] at hw1; linarith
  set z₀ : ℂ := Complex.log (w - c)
  have hz₀_exp : c + Complex.exp z₀ = w := by rw [Complex.exp_log hwc]; ring
  have hz₀_re : z₀.re = Real.log ‖w - c‖ := Complex.log_re (w - c)
  have hza : a ≤ z₀.re := by rw [hz₀_re]; exact Real.log_le_log hr₁ hw1
  have hzb : z₀.re ≤ b := by rw [hz₀_re]; exact Real.log_le_log (hr₁.trans_le hw1) (hw2.trans hr₂₃.le)
  have hPL := PhragmenLindelof.vertical_strip hdiff_cl hO hle_a hle_b hza hzb
  simp only [g, hz₀_exp, norm_mul, Complex.norm_exp, show (-(γ : ℂ) * z₀).re = -γ * z₀.re by simp [Complex.mul_re]] at hPL
  have hfw : ‖f w‖ ≤ M₁ * Real.exp (γ * (z₀.re - a)) := by
    have h1' : ‖f w‖ = (‖f w‖ * Real.exp (-γ * z₀.re)) * Real.exp (γ * z₀.re) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    rw [h1']
    calc (‖f w‖ * Real.exp (-γ * z₀.re)) * Real.exp (γ * z₀.re)
        ≤ C * Real.exp (γ * z₀.re) := mul_le_mul_of_nonneg_right hPL (Real.exp_nonneg _)
      _ = M₁ * Real.exp (γ * (z₀.re - a)) := by dsimp [C]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlog_le : z₀.re - a ≤ Real.log (r₂ / r₁) := by
    rw [hz₀_re, Real.log_div hr₂.ne' hr₁.ne']
    exact sub_le_sub_right (Real.log_le_log (hr₁.trans_le hw1) hw2) a
  have hpow_eq : M₁ * Real.exp (γ * Real.log (r₂ / r₁)) =
      M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
      M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
    have hba : b - a = Real.log (r₃ / r₁) := (Real.log_div hr₃.ne' hr₁.ne').symm
    set α : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
    rw [Real.rpow_def_of_pos hM₁, Real.rpow_def_of_pos hM₃_pos, ← Real.exp_add,
      show M₁ = Real.exp (Real.log M₁) from (Real.exp_log hM₁).symm, ← Real.exp_add]
    congr 1
    rw [show γ * Real.log (r₂ / r₁) = Real.log (M₃ / M₁) * α by dsimp [γ, α]; rw [hba]; ring,
      Real.log_div hM₃_pos.ne' hM₁.ne', Real.log_exp]
    ring
  calc ‖f w‖ ≤ M₁ * Real.exp (γ * (z₀.re - a)) := hfw
    _ ≤ M₁ * Real.exp (γ * Real.log (r₂ / r₁)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_le hγ_nn)) hM₁.le
    _ = _ := hpow_eq

lemma log_zeta_bound_of_re_ge (hRH : RiemannHypothesis) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    ∃ C : ℝ, ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 4 → 4 ≤ |s.im| →
      ‖invZeta s‖ ≤ Real.exp C * (|s.im| + 2) ^ (1 / 8 : ℝ) ∧
      ‖riemannZeta s‖ ≤ Real.exp C * (|s.im| + 2) ^ (1 / 8 : ℝ) := by
  set r₁ : ℝ := 1
  set r₂ : ℝ := 7 / 2 - δ
  set r₃ : ℝ := 7 / 2 - δ / 4
  set R : ℝ := 7 / 2 - δ / 8
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂₃ : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
  have hr₃R : r₃ < R := by dsimp [r₃, R]; linarith
  have hR_pos : 0 < R := by dsimp [R]; linarith
  set α : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
  have hα0 : 0 < α := div_pos (Real.log_pos (by dsimp [r₁, r₂]; linarith))
    (Real.log_pos (by dsimp [r₁, r₃]; linarith))
  have hα1 : α < 1 := (div_lt_one (Real.log_pos (by dsimp [r₁, r₃]; linarith))).mpr
    (Real.log_lt_log (by dsimp [r₁, r₂]; linarith) (by dsimp [r₁, r₂, r₃]; linarith))
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  set A : ℝ := 2 * r₃ / (R - r₃)
  set B : ℝ := 2 * r₃ / (R - r₃) * Real.log 60 + 5 * (R + r₃) / (R - r₃)
  have hA_pos : 0 < A := by dsimp [A]; exact div_pos (by dsimp [r₃]; linarith) (by linarith)
  have hB_pos : 0 < B := by
    have hlog60 : 0 < Real.log 60 := Real.log_pos (by norm_num)
    have hr3_pos : 0 < r₃ := by dsimp [r₃]; linarith
    have hRsub : 0 < R - r₃ := by linarith
    dsimp [B]; positivity
  set C₀ : ℝ := (B + 5) / (8 * A) + 5 * (8 * A) ^ (α / (1 - α)) + 5
  refine ⟨C₀, fun s hs_lo hs_hi htim => ?_⟩
  have hs1 : s ≠ 1 := fun h => by rw [h, one_im, abs_zero] at htim; linarith
  by_cases hre3 : 3 ≤ s.re
  · have hsub := norm_zeta_sub_one_le hre3
    have hlo : 1 / 2 ≤ ‖riemannZeta s‖ := by
      have := norm_sub_norm_le 1 (riemannZeta s)
      rw [norm_one, norm_sub_rev] at this; linarith
    have hhi : ‖riemannZeta s‖ ≤ 3 / 2 := by
      have := norm_sub_norm_le (riemannZeta s) 1
      rw [norm_one] at this; linarith
    have hpow1 : 1 ≤ (|s.im| + 2) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
    have h2le : (2 : ℝ) ≤ Real.exp C₀ := by
      have h5 : (5 : ℝ) ≤ C₀ := by
        have ht1 : 0 < (B + 5) / (8 * A) := div_pos (by linarith) (by linarith)
        have ht2 : 0 < 5 * (8 * A) ^ (α / (1 - α)) := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
        dsimp [C₀]; linarith
      linarith [Real.add_one_le_exp C₀]
    refine ⟨?_, ?_⟩
    · rw [invZeta_of_ne_one hs1, norm_inv]
      calc ‖riemannZeta s‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        _ ≤ Real.exp C₀ * 1 := by linarith
        _ ≤ Real.exp C₀ * (|s.im| + 2) ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left hpow1 (Real.exp_nonneg _)
    · calc ‖riemannZeta s‖ ≤ 2 := by linarith
        _ ≤ Real.exp C₀ * 1 := by linarith
        _ ≤ Real.exp C₀ * (|s.im| + 2) ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left hpow1 (Real.exp_nonneg _)
  · push Not at hre3
    set c : ℂ := (4 : ℂ) + (s.im : ℂ) * I
    have hc_re : c.re = 4 := by simp [c]
    have hc_im : c.im = s.im := by simp [c]
    have hball_re : ∀ w ∈ Metric.ball c R, 1 / 2 < w.re := fun w hw => by
      have h1 : |w.re - 4| < R := by
        have := (abs_re_le_norm (w - c)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
        simpa [hc_re] using this
      have := (abs_lt.mp h1).1
      dsimp [R] at this; linarith
    have hball_im : ∀ w ∈ Metric.ball c R, 1 / 2 ≤ |w.im| := fun w hw => by
      have h1 : |w.im - s.im| < R := by
        have := (abs_im_le_norm (w - c)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
        simpa [hc_im] using this
      have h2 := abs_sub_abs_le_abs_sub s.im w.im
      rw [abs_sub_comm] at h2
      dsimp [R] at h1; linarith
    have hball_ne1 : ∀ w ∈ Metric.ball c R, w ≠ 1 := fun w hw h1 => by
      have := hball_im w hw; rw [h1, one_im, abs_zero] at this; linarith
    have hg_diff : DifferentiableOn ℂ riemannZeta (Metric.ball c R) := fun w hw =>
      (differentiableAt_riemannZeta (hball_ne1 w hw)).differentiableWithinAt
    have hg_ne0 : ∀ w ∈ Metric.ball c R, riemannZeta w ≠ 0 := fun w hw =>
      zeta_ne_zero_of_half_lt_re hRH (hball_re w hw) (hball_ne1 w hw)
    obtain ⟨L, hL_diff, hL_exp, hL_c⟩ := exists_holomorphic_log_ball hR_pos hg_diff hg_ne0
    have hL_r1 : ∀ w, ‖w - c‖ ≤ r₁ → ‖L w‖ ≤ 5 := by
      have hlog_eq_r1 : ∀ w ∈ Metric.closedBall c r₁, L w = Complex.log (riemannZeta w) := by
        have hre_pos : ∀ w ∈ Metric.closedBall c r₁, 0 < (riemannZeta w).re := fun w hw => by
          have hw3 : 3 ≤ w.re := by
            have h1 := (abs_re_le_norm (w - c)).trans (by simpa [Metric.mem_closedBall, dist_eq_norm, r₁] using hw)
            rw [sub_re, hc_re] at h1; linarith [(abs_le.mp h1).1]
          have hsub := norm_zeta_sub_one_le hw3
          have h2 := (abs_re_le_norm (riemannZeta w - 1)).trans hsub
          rw [sub_re, one_re] at h2; linarith [(abs_le.mp h2).1]
        let D : ℂ → ℂ := fun w => L w - Complex.log (riemannZeta w)
        have hD_cont : ContinuousOn D (Metric.closedBall c r₁) := by
          refine (hL_diff.continuousOn.mono (Metric.closedBall_subset_ball (by dsimp [r₁, R]; linarith))).sub ?_
          intro w hw
          have hwc : ContinuousAt riemannZeta w :=
            (differentiableAt_riemannZeta (hball_ne1 w (Metric.closedBall_subset_ball (by dsimp [r₁, R]; linarith) hw))).continuousAt
          exact ((differentiableAt_id.clog (Or.inl (hre_pos w hw))).continuousAt.comp hwc).continuousWithinAt
        have hD_disc : ∀ w ∈ Metric.closedBall c r₁, ∃ k : ℤ, D w = k * (2 * π * I) := fun w hw => by
          have hwR : w ∈ Metric.ball c R := Metric.closedBall_subset_ball (by dsimp [r₁, R]; linarith) hw
          have hexp : Complex.exp (L w) = Complex.exp (Complex.log (riemannZeta w)) := by
            rw [hL_exp w hwR, Complex.exp_log (hg_ne0 w hwR)]
          rw [Complex.exp_eq_exp_iff_exists_int] at hexp
          obtain ⟨k, hk⟩ := hexp; exact ⟨k, by dsimp [D]; linear_combination hk⟩
        have hD_lt : ∀ w ∈ Metric.closedBall c r₁, ‖D w‖ < π := by
          have hconn : IsPreconnected ((fun w => ‖D w‖) '' Metric.closedBall c r₁) :=
            (convex_closedBall c r₁).isPreconnected.image _ hD_cont.norm
          have hsub : (fun w => ‖D w‖) '' Metric.closedBall c r₁ ⊆ Iio π ∪ Ioi π := by
            rintro _ ⟨w, hw, rfl⟩
            obtain ⟨k, hk⟩ := hD_disc w hw
            dsimp only
            rw [hk, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_ofNat,
              Complex.norm_of_nonneg pi_pos.le, norm_I, mul_one]
            by_cases hk0 : k = 0
            · left; simp [hk0, pi_pos]
            · right
              have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
              change π < _; nlinarith [pi_pos]
          have h0in : (((fun w => ‖D w‖) '' Metric.closedBall c r₁) ∩ Iio π).Nonempty :=
            ⟨0, ⟨c, Metric.mem_closedBall_self (by norm_num), by simp [D, hL_c]⟩, pi_pos⟩
          have hleft := hconn.subset_left_of_subset_union isOpen_Iio isOpen_Ioi
            (Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1 h2) hsub h0in
          exact fun w hw => hleft ⟨w, hw, rfl⟩
        intro w hw
        obtain ⟨k, hk⟩ := hD_disc w hw
        have hlt := hD_lt w hw
        rw [hk, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg pi_pos.le, norm_I, mul_one] at hlt
        have hk0 : k = 0 := by
          by_contra hne
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          nlinarith [pi_pos]
        rw [hk0, Int.cast_zero, zero_mul] at hk
        dsimp [D] at hk; linear_combination hk
      intro w hw
      have hwmem : w ∈ Metric.closedBall c r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      rw [hlog_eq_r1 w hwmem]
      have hw3 : 3 ≤ w.re := by
        have h1 := (abs_re_le_norm (w - c)).trans hw
        rw [sub_re, hc_re] at h1; linarith [(abs_le.mp h1).1]
      have hsub := norm_zeta_sub_one_le hw3
      have hlo : 1 / 2 ≤ ‖riemannZeta w‖ := by
        have := norm_sub_norm_le 1 (riemannZeta w); rw [norm_one, norm_sub_rev] at this; linarith
      have hhi : ‖riemannZeta w‖ ≤ 3 / 2 := by
        have := norm_sub_norm_le (riemannZeta w) 1; rw [norm_one] at this; linarith
      have hre_le : |Real.log ‖riemannZeta w‖| ≤ 1 := by
        rw [abs_le]
        constructor
        · have : -Real.log 2 ≤ Real.log ‖riemannZeta w‖ := by
            rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
          linarith [Real.log_two_lt_d9]
        · exact (Real.log_le_log (by linarith) hhi).trans ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
      have him_le : |(Complex.log (riemannZeta w)).im| ≤ π := by
        rw [Complex.log_im]; exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
      calc ‖Complex.log (riemannZeta w)‖
          ≤ |(Complex.log (riemannZeta w)).re| + |(Complex.log (riemannZeta w)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 1 + π := by rw [Complex.log_re]; exact add_le_add hre_le him_le
        _ ≤ 5 := by linarith [Real.pi_lt_four]
    set M : ℝ := Real.log (60 * (|s.im| + 2))
    have hM_pos : 0 < M := Real.log_pos (by linarith [abs_nonneg s.im])
    have hL_re_le : ∀ w ∈ Metric.ball c R, (L w).re ≤ M := fun w hw => by
      have hw_re : 1 / 4 ≤ w.re := by linarith [hball_re w hw]
      have hw_1 : 1 / 2 ≤ ‖w - 1‖ := by
        have := abs_im_le_norm (w - 1); rw [sub_im, one_im, sub_zero] at this
        exact (hball_im w hw).trans this
      have hzw := norm_zeta_le hw_re hw_1
      have hw_norm : ‖w‖ ≤ 10 * (|s.im| + 2) := by
        have h1 : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hc_norm : ‖c‖ ≤ 4 + |s.im| := by
          calc ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c
            _ = 4 + |s.im| := by rw [hc_re, hc_im]; norm_num
        calc ‖w‖ ≤ ‖w - c‖ + ‖c‖ := norm_le_norm_sub_add w c
          _ ≤ R + (4 + |s.im|) := by linarith
          _ ≤ 10 * (|s.im| + 2) := by dsimp [R]; linarith [abs_nonneg s.im]
      have hnorm_exp : Real.exp (L w).re = ‖riemannZeta w‖ := by
        rw [← Complex.norm_exp, hL_exp w hw]
      rw [← Real.log_exp (L w).re, hnorm_exp]
      exact Real.log_le_log (norm_pos_iff.mpr (hg_ne0 w hw)) (hzw.trans (by linarith))
    have hL_r3 : ∀ w, ‖w - c‖ = r₃ → ‖L w‖ ≤ A * Real.log (|s.im| + 2) + B + 5 := fun w hw => by
      have hBC := Complex.borelCaratheodory hM_pos
        (f := fun z => L (c + z))
        (hL_diff.comp (differentiableOn_const c |>.add differentiableOn_id) fun z hz => by
          simpa [Metric.mem_ball, dist_eq_norm] using hz)
        (fun z hz => by
          change (L (c + z)).re ≤ M
          exact hL_re_le (c + z) (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
        hR_pos (by simpa [Metric.mem_ball, dist_eq_norm, hw] using hr₃R : w - c ∈ Metric.ball 0 R)
      simp only [add_sub_cancel, add_zero, hw] at hBC
      have hLc5 : ‖L c‖ ≤ 5 := hL_r1 c (by simp [r₁])
      have hM_eq : M = Real.log 60 + Real.log (|s.im| + 2) :=
        Real.log_mul (by norm_num) (by linarith [abs_nonneg s.im])
      have hden : 0 < R - r₃ := sub_pos.mpr hr₃R
      have hR3_nn : 0 ≤ R + r₃ := by dsimp [R, r₃]; linarith
      calc ‖L w‖ ≤ 2 * M * r₃ / (R - r₃) + ‖L c‖ * (R + r₃) / (R - r₃) := hBC
        _ ≤ 2 * M * r₃ / (R - r₃) + 5 * (R + r₃) / (R - r₃) := by gcongr
        _ = A * Real.log (|s.im| + 2) + B := by rw [hM_eq]; dsimp [A, B]; ring
        _ ≤ A * Real.log (|s.im| + 2) + B + 5 := by linarith
    have hs_dist : ‖s - c‖ = 4 - s.re := by
      have hsc : s - c = ((s.re - 4 : ℝ) : ℂ) := Complex.ext (by simp [hc_re]) (by simp [hc_im])
      rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
    have hs_lo_d : r₁ ≤ ‖s - c‖ := by rw [hs_dist]; dsimp [r₁]; linarith
    have hs_hi_d : ‖s - c‖ ≤ r₂ := by rw [hs_dist]; dsimp [r₂]; linarith
    have hM3_ge : (5 : ℝ) ≤ A * Real.log (|s.im| + 2) + B + 5 := by
      have : 0 ≤ Real.log (|s.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg s.im])
      linarith [mul_nonneg hA_pos.le this]
    have hH3 := hadamard_three_circles (by norm_num : (0 : ℝ) < r₁) hr₁₂ hr₂₃ hr₃R
      (by norm_num : (0 : ℝ) < 5) hM3_ge hL_diff
      (fun w hw => hL_r1 w hw.le) hL_r3 hs_lo_d hs_hi_d
    set u : ℝ := Real.log (|s.im| + 2)
    have hu : 0 ≤ u := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have hLs : ‖L s‖ ≤ (1 / 8 : ℝ) * u + C₀ := by
      set x : ℝ := A * u + B + 5
      have hx : 0 < x := by linarith [mul_nonneg hA_pos.le hu, hB_pos]
      set P : ℝ := (1 / (8 * A)) * x
      set Q : ℝ := 5 * (8 * A) ^ (α / (1 - α))
      have hP : 0 < P := mul_pos (div_pos one_pos (by linarith)) hx
      have hQ : 0 < Q := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
      have hprod : 5 ^ (1 - α) * x ^ α = P ^ α * Q ^ (1 - α) := by
        dsimp [P, Q]
        rw [Real.mul_rpow (by positivity) hx.le, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by linarith) _),
          ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ h1a.ne',
          Real.div_rpow zero_le_one (by linarith), Real.one_rpow]
        have hne : (8 * A) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
        field_simp
      have ham : P ^ α * Q ^ (1 - α) ≤ α * P + (1 - α) * Q :=
        Real.geom_mean_le_arith_mean2_weighted hα0.le h1a.le hP.le hQ.le (by ring)
      have hP_eq : P = (1 / 8) * u + (B + 5) / (8 * A) := by dsimp [P, x]; field_simp; ring
      have hle_sum : α * P + (1 - α) * Q ≤ P + Q := by nlinarith [hP, hQ, hα0, hα1]
      dsimp [α, u, x] at hH3 hprod ham hle_sum hP_eq ⊢
      dsimp [C₀, Q] at hP_eq hle_sum ham hprod ⊢; linarith
    have hs_ball : s ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm, hs_dist]; dsimp [R]; linarith
    have hexp_bound : Real.exp ‖L s‖ ≤ Real.exp C₀ * (|s.im| + 2) ^ (1 / 8 : ℝ) := by
      calc Real.exp ‖L s‖ ≤ Real.exp ((1 / 8 : ℝ) * u + C₀) := Real.exp_le_exp.mpr hLs
        _ = Real.exp C₀ * Real.exp (u * (1 / 8 : ℝ)) := by rw [Real.exp_add]; ring_nf
        _ = Real.exp C₀ * (|s.im| + 2) ^ (1 / 8 : ℝ) := by
            rw [Real.rpow_def_of_pos (by linarith [abs_nonneg s.im])]
    refine ⟨?_, ?_⟩
    · rw [invZeta_of_ne_one hs1, ← hL_exp s hs_ball, ← Complex.exp_neg, Complex.norm_exp, neg_re]
      exact (Real.exp_le_exp.mpr ((neg_le_abs _).trans (abs_re_le_norm _))).trans hexp_bound
    · rw [← hL_exp s hs_ball, Complex.norm_exp]
      exact (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_re_le_norm _))).trans hexp_bound

lemma norm_invZeta_le_of_re_ge (hRH : RiemannHypothesis) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    ∃ C > 0, ∀ s : ℂ, 1 / 2 + δ ≤ s.re → ‖invZeta s‖ ≤ C * (|s.im| + 2) ^ (1 / 8 : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := log_zeta_bound_of_re_ge hRH hδ0 hδ
  let K : Set ℂ := Icc (1 / 2 + δ) 4 ×ℂ Icc (-4) 4
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ {s : ℂ | 1 / 2 < s.re} := fun z hz => by change 1 / 2 < z.re; linarith [hz.1.1]
  obtain ⟨M, hM⟩ := hK_comp.bddAbove_image ((differentiableOn_invZeta hRH).continuousOn.mono hK_sub).norm
  refine ⟨max (max (Real.exp C₀) (max M 0)) 2, by positivity, fun s hs => ?_⟩
  have hpow1 : 1 ≤ (|s.im| + 2) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
  by_cases hre4 : 4 ≤ s.re
  · have hsub := norm_zeta_sub_one_le (by linarith : 3 ≤ s.re)
    have hlo : 1 / 2 ≤ ‖riemannZeta s‖ := by
      have := norm_sub_norm_le 1 (riemannZeta s); rw [norm_one, norm_sub_rev] at this; linarith
    have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hre4; linarith
    rw [invZeta_of_ne_one hs1, norm_inv]
    calc ‖riemannZeta s‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      _ ≤ max (max (Real.exp C₀) (max M 0)) 2 * 1 := by linarith [le_max_right (max (Real.exp C₀) (max M 0)) 2]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow1 (by positivity)
  · push Not at hre4
    by_cases him4 : 4 ≤ |s.im|
    · exact (hC₀ s hs hre4.le him4).1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
    · push Not at him4
      have hsK : s ∈ K := ⟨⟨hs, hre4.le⟩, abs_le.mp him4.le⟩
      have hleM : ‖invZeta s‖ ≤ M := hM ⟨s, hsK, rfl⟩
      calc ‖invZeta s‖ ≤ max M 0 := hleM.trans (le_max_left _ _)
        _ ≤ max (max (Real.exp C₀) (max M 0)) 2 * 1 := by
            rw [mul_one]; exact (le_max_right _ _).trans (le_max_left _ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow1 (by positivity)

lemma norm_zeta_le_of_re_ge (hRH : RiemannHypothesis) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    ∃ C > 0, ∀ t : ℝ, ‖riemannZeta ((1 / 2 + δ : ℂ) + (t : ℂ) * I)‖ ≤ C * (|t| + 2) ^ (1 / 8 : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := log_zeta_bound_of_re_ge hRH hδ0 hδ
  have hcont : ContinuousOn (fun t : ℝ => ‖riemannZeta ((1 / 2 + δ : ℂ) + (t : ℂ) * I)‖) (Icc (-4) 4) := by
    refine ContinuousOn.norm (fun t _ => ?_)
    have hne1 : (1 / 2 + δ : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by
      have := congrArg re h; simp at this; linarith
    exact (ContinuousAt.comp (f := fun t : ℝ => (1 / 2 + δ : ℂ) + (t : ℂ) * I)
      (differentiableAt_riemannZeta hne1).continuousAt (by fun_prop)).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max (Real.exp C₀) (max M 1), by positivity, fun t => ?_⟩
  set s : ℂ := (1 / 2 + δ : ℂ) + (t : ℂ) * I
  have hsre : s.re = 1 / 2 + δ := by simp [s]
  have hsim : s.im = t := by simp [s]
  by_cases ht4 : 4 ≤ |t|
  · have h := (hC₀ s (by linarith) (by linarith) (by rwa [hsim])).2
    rw [hsim] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at ht4
    have hleM : ‖riemannZeta s‖ ≤ M := hM ⟨t, abs_le.mp ht4.le, rfl⟩
    have hpow1 : 1 ≤ (|t| + 2) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    calc ‖riemannZeta s‖ ≤ max M 1 := hleM.trans (le_max_left _ _)
      _ ≤ max (Real.exp C₀) (max M 1) * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow1 (by positivity)

end InvZetaBounds

section UniformRatioBound

noncomputable def xiFn (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_xiFn : Differentiable ℂ xiFn := by
  unfold xiFn
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add
    (differentiable_const 1))

lemma xiFn_one_sub (s : ℂ) : xiFn (1 - s) = xiFn s := by
  unfold xiFn
  rw [completedRiemannZeta₀_one_sub]; ring

lemma xiFn_eq_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xiFn s = s * (s - 1) * (π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hpi : (π : ℂ) ^ (-s / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
  have hG : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [riemannZeta_eq_completedRiemannZeta₀ hs0]
  unfold xiFn
  field_simp [hs0, h1s, hpi, hG]
  ring

lemma xiFn_conj_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    xiFn (starRingEnd ℂ s) = starRingEnd ℂ (xiFn s) := by
  by_cases hs1 : s = 1
  · rw [hs1]; simp [xiFn]
  · have hcs0 : 0 < (starRingEnd ℂ s).re := by simp [hs]
    have hcs1 : starRingEnd ℂ s ≠ 1 := fun h => hs1 (by
      have := congrArg (starRingEnd ℂ) h; simpa using this)
    rw [xiFn_eq_of_re_pos hs hs1, xiFn_eq_of_re_pos hcs0 hcs1]
    simp only [map_mul, map_sub, map_one]
    have hpi : (π : ℂ) ^ (-starRingEnd ℂ s / 2) = starRingEnd ℂ ((π : ℂ) ^ (-s / 2)) := by
      have harg : (π : ℂ).arg ≠ π := by
        rw [Complex.arg_ofReal_of_nonneg pi_pos.le]; exact pi_ne_zero.symm
      rw [show -(starRingEnd ℂ s) / 2 = starRingEnd ℂ (-s / 2) by simp [map_div₀, map_neg, map_ofNat],
        Complex.cpow_conj (π : ℂ) (-s / 2) harg, Complex.conj_ofReal]
    have hG : Complex.Gamma (starRingEnd ℂ s / 2) = starRingEnd ℂ (Complex.Gamma (s / 2)) := by
      rw [show starRingEnd ℂ s / 2 = starRingEnd ℂ (s / 2) by simp [map_div₀, map_ofNat], Complex.Gamma_conj]
    rw [hpi, hG, riemannZeta_conj]

lemma xiFn_ne_zero_of_half_lt_re (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    xiFn s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1, xiFn]; simp
  · rw [xiFn_eq_of_re_pos (by linarith) hs1]
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
    have hpi : (π : ℂ) ^ (-s / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
    have hG : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hZ : riemannZeta s ≠ 0 := zeta_ne_zero_of_half_lt_re hRH hs hs1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hpi) hG) hZ

lemma norm_Gamma_div_Gamma_add_le {w : ℂ} {a : ℝ} (hw : 0 < w.re) (ha : 0 < a) :
    ‖Complex.Gamma w / Complex.Gamma (w + (a : ℂ))‖ ≤
      Real.Gamma w.re / Real.Gamma (w.re + a) := by
  have hGa : Complex.Gamma (a : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [ha])
  have hGwa : Complex.Gamma (w + (a : ℂ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hrel := Complex.Gamma_mul_Gamma_eq_betaIntegral hw (by simp [ha] : 0 < (a : ℂ).re)
  have hdiv : Complex.Gamma w / Complex.Gamma (w + (a : ℂ)) =
      Complex.betaIntegral w (a : ℂ) / Complex.Gamma (a : ℂ) := by
    field_simp [hGa, hGwa]; linear_combination hrel
  rw [hdiv, norm_div, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.Gamma_pos_of_pos ha)]
  have hbeta_le : ‖Complex.betaIntegral w (a : ℂ)‖ ≤
      Real.Gamma w.re * Real.Gamma a / Real.Gamma (w.re + a) := by
    have hbeta_real : (Complex.betaIntegral (w.re : ℂ) (a : ℂ)).re =
        Real.Gamma w.re * Real.Gamma a / Real.Gamma (w.re + a) := by
      have hr := Complex.Gamma_mul_Gamma_eq_betaIntegral (by simp [hw] : 0 < (w.re : ℂ).re)
        (by simp [ha] : 0 < (a : ℂ).re)
      have hGreal : Complex.Gamma ((w.re : ℂ) + (a : ℂ)) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
      have h1 : Complex.betaIntegral (w.re : ℂ) (a : ℂ) =
          ((Real.Gamma w.re * Real.Gamma a / Real.Gamma (w.re + a) : ℝ) : ℂ) := by
        rw [ofReal_div, ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
          ofReal_add]
        field_simp [hGreal]; linear_combination -hr
      rw [h1, ofReal_re]
    rw [← hbeta_real, Complex.betaIntegral, Complex.betaIntegral]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    have hconv_real : IntegrableOn (fun x : ℝ => (x : ℂ) ^ ((w.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((a : ℂ) - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (Complex.betaIntegral_convergent (by simp only [ofReal_re]; exact hw) (by simp only [ofReal_re]; exact ha))
    have hre_eq : (∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ ((w.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((a : ℂ) - 1)).re =
        ∫ x in Ioc (0 : ℝ) 1, x ^ (w.re - 1) * (1 - x) ^ (a - 1) := by
      have h1 : (∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ ((w.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((a : ℂ) - 1)).re =
          ∫ x in Ioc (0 : ℝ) 1, ((x : ℂ) ^ ((w.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((a : ℂ) - 1)).re :=
        (integral_re hconv_real).symm
      rw [h1]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      change ((x : ℂ) ^ ((w.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((a : ℂ) - 1)).re = _
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
        show (w.re : ℂ) - 1 = ((w.re - 1 : ℝ) : ℂ) by push_cast; rfl,
        show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow h1x, ← ofReal_mul, ofReal_re]
    rw [hre_eq]
    calc ‖∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((a : ℂ) - 1)‖
        ≤ ∫ x in Ioc (0 : ℝ) 1, ‖(x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((a : ℂ) - 1)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x in Ioc (0 : ℝ) 1, x ^ (w.re - 1) * (1 - x) ^ (a - 1) := by
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have h1ae : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
            rw [ae_iff]; simp
          filter_upwards [h1ae] with x hx1 hx
          have h1x : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
          rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, sub_re, one_re,
            show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
            norm_cpow_eq_rpow_re_of_pos h1x, sub_re, ofReal_re, one_re]
  rw [div_le_iff₀ (Real.Gamma_pos_of_pos ha)]
  calc ‖Complex.betaIntegral w (a : ℂ)‖
      ≤ Real.Gamma w.re * Real.Gamma a / Real.Gamma (w.re + a) := hbeta_le
    _ = Real.Gamma w.re / Real.Gamma (w.re + a) * Real.Gamma a := by ring

lemma norm_Gamma_shift_div_le :
    ∃ C > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 8 → ∀ t : ℝ,
      ‖Complex.Gamma ((1 / 4 + δ : ℂ) + (t / 2 : ℂ) * I) /
        Complex.Gamma ((1 / 4 : ℂ) + (t / 2 : ℂ) * I)‖ ≤ C * (|t| + 2) ^ (1 / 8 : ℝ) := by
  -- Bounds on Real.Gamma on compact intervals [1/4, 3/2] and [7/8, 1]
  have hG_cont : ContinuousOn Real.Gamma (Icc (1 / 4 : ℝ) 2) := fun x hx =>
    (Real.differentiableAt_Gamma fun m hm => by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hG_cont
  have hG_min : ∃ c₀ > 0, ∀ x ∈ Icc (1 / 4 : ℝ) 2, c₀ ≤ Real.Gamma x := by
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, by norm_num⟩ hG_cont
    exact ⟨Real.Gamma x₀, Real.Gamma_pos_of_pos (by linarith [hx₀.1]), fun x hx => hmin hx⟩
  obtain ⟨c₀, hc₀, hG_lo⟩ := hG_min
  set C := max (10 * max M₁ 1 / c₀) (20 / c₀)
  refine ⟨C, by positivity, fun δ hδ0 hδ t => ?_⟩
  set w : ℂ := (1 / 4 : ℂ) + (t / 2 : ℂ) * I
  set z : ℂ := w + (δ : ℂ)
  have hw_eq : (1 / 4 + δ : ℂ) + (t / 2 : ℂ) * I = z := by dsimp [z, w]; ring
  rw [hw_eq]
  have hw_ne0 : w ≠ 0 := fun h => by have := congrArg re h; simp [w] at this
  have hz_re : z.re = 1 / 4 + δ := by simp [z, w]
  have hz_im : z.im = t / 2 := by simp [z, w]
  have h1d_pos : 0 < 1 - δ := by linarith
  have hG1d_pos : 0 < Real.Gamma (1 - δ) := Real.Gamma_pos_of_pos h1d_pos
  have hG1d_lo : c₀ ≤ Real.Gamma (1 - δ) := hG_lo (1 - δ) ⟨by linarith, by linarith⟩
  have hG_w1 : Complex.Gamma (w + 1) = w * Complex.Gamma w := Complex.Gamma_add_one w hw_ne0
  have hGw_ne0 : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [w])
  have hGw1_ne0 : Complex.Gamma (w + 1) ≠ 0 := by rw [hG_w1]; exact mul_ne_zero hw_ne0 hGw_ne0
  have hbeta_rel : Complex.Gamma z / Complex.Gamma w =
      w * Complex.betaIntegral z ((1 - δ : ℝ) : ℂ) / Complex.Gamma ((1 - δ : ℝ) : ℂ) := by
    have hrel := Complex.Gamma_mul_Gamma_eq_betaIntegral (by rw [hz_re]; linarith : 0 < z.re)
      (by simp [h1d_pos] : 0 < ((1 - δ : ℝ) : ℂ).re)
    have hsum : z + ((1 - δ : ℝ) : ℂ) = w + 1 := by dsimp [z]; push_cast; ring
    rw [hsum, hG_w1] at hrel
    have hG1dc : Complex.Gamma ((1 - δ : ℝ) : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [h1d_pos])
    field_simp [hGw_ne0, hG1dc]
    linear_combination hrel
  rw [hbeta_rel, norm_div, norm_mul, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hG1d_pos]
  by_cases ht : |t| ≤ 4
  · have hbeta_tri : ‖Complex.betaIntegral z ((1 - δ : ℝ) : ℂ)‖ ≤
        Real.Gamma (1 / 4 + δ) * Real.Gamma (1 - δ) / Real.Gamma (5 / 4) := by
      have h := norm_Gamma_div_Gamma_add_le (w := z) (a := 1 - δ) (by rw [hz_re]; linarith) h1d_pos
      have hrel := Complex.Gamma_mul_Gamma_eq_betaIntegral (by rw [hz_re]; linarith : 0 < z.re)
        (by simp [h1d_pos] : 0 < ((1 - δ : ℝ) : ℂ).re)
      have hsum : z + ((1 - δ : ℝ) : ℂ) = w + 1 := by dsimp [z]; push_cast; ring
      have hG1dc : Complex.Gamma ((1 - δ : ℝ) : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [h1d_pos])
      rw [hz_re, show 1 / 4 + δ + (1 - δ) = (5 / 4 : ℝ) by ring] at h
      have hdiv_eq : Complex.betaIntegral z ((1 - δ : ℝ) : ℂ) =
          Complex.Gamma z / Complex.Gamma (z + ((1 - δ : ℝ) : ℂ)) * Complex.Gamma ((1 - δ : ℝ) : ℂ) := by
        rw [hsum] at hrel ⊢; field_simp [hGw1_ne0]; linear_combination -hrel
      rw [hdiv_eq, norm_mul, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG1d_pos]
      calc ‖Complex.Gamma z / Complex.Gamma (z + ((1 - δ : ℝ) : ℂ))‖ * Real.Gamma (1 - δ)
          ≤ Real.Gamma (1 / 4 + δ) / Real.Gamma (5 / 4) * Real.Gamma (1 - δ) :=
            mul_le_mul_of_nonneg_right h hG1d_pos.le
        _ = Real.Gamma (1 / 4 + δ) * Real.Gamma (1 - δ) / Real.Gamma (5 / 4) := by ring
    have hw_le : ‖w‖ ≤ 3 := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ = 1 / 4 + |t| / 2 := by simp [w, abs_div]
        _ ≤ 3 := by linarith
    have hM1_le : Real.Gamma (1 / 4 + δ) ≤ max M₁ 1 :=
      (hM₁ ⟨1 / 4 + δ, ⟨by linarith, by linarith⟩, rfl⟩).trans (le_max_left _ _)
    have h54_lo : c₀ ≤ Real.Gamma (5 / 4) := hG_lo (5 / 4) (by norm_num)
    have hpow1 : 1 ≤ (|t| + 2) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    calc ‖w‖ * ‖Complex.betaIntegral z ((1 - δ : ℝ) : ℂ)‖ / Real.Gamma (1 - δ)
        ≤ 3 * (Real.Gamma (1 / 4 + δ) * Real.Gamma (1 - δ) / Real.Gamma (5 / 4)) / Real.Gamma (1 - δ) := by
          gcongr
      _ = 3 * Real.Gamma (1 / 4 + δ) / Real.Gamma (5 / 4) := by field_simp [hG1d_pos.ne']
      _ ≤ 3 * max M₁ 1 / c₀ := by gcongr
      _ ≤ C * 1 := by
          rw [mul_one]
          have : 3 * max M₁ 1 / c₀ ≤ 10 * max M₁ 1 / c₀ := by
            have : (0 : ℝ) ≤ max M₁ 1 := by positivity
            gcongr; norm_num
          exact this.trans (le_max_left _ _)
      _ ≤ C * (|t| + 2) ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
  · push Not at ht
    set τ : ℝ := |t| / 2
    have hτ2 : 2 < τ := by dsimp [τ]; linarith
    have hτ_pos : 0 < τ := by linarith
    set η : ℝ := τ⁻¹
    have hη0 : 0 < η := inv_pos.mpr hτ_pos
    have hη_half : η < 1 / 2 := by dsimp [η]; rw [inv_lt_comm₀ hτ_pos (by norm_num)]; linarith
    set a : ℝ := 1 - η
    have ha_lo : 1 / 2 < a := by dsimp [a]; linarith
    have ha_lt1 : a < 1 := by dsimp [a]; linarith
    have hz_norm_lo : τ ≤ ‖z‖ := by
      calc τ = |z.im| := by rw [hz_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ ‖z‖ := abs_im_le_norm z
    have hz_ne0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz_norm_lo; linarith
    have hw_norm_hi : ‖w‖ ≤ 2 * τ := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ = 1 / 4 + τ := by simp [w, τ, abs_div]
        _ ≤ 2 * τ := by linarith
    have hconv : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (((1 - δ : ℝ) : ℂ) - 1)) volume 0 1 :=
      Complex.betaIntegral_convergent (by rw [hz_re]; linarith) (by simp [h1d_pos])
    have hsplit : Complex.betaIntegral z ((1 - δ : ℝ) : ℂ) =
        (∫ x in (0 : ℝ)..a, (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (((1 - δ : ℝ) : ℂ) - 1)) +
        (∫ x in a..1, (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (((1 - δ : ℝ) : ℂ) - 1)) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_add_adjacent_intervals]
      · exact hconv.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (by rw [uIcc_of_le zero_le_one]; exact ⟨by linarith, ha_lt1.le⟩))
      · exact hconv.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact ⟨by linarith, ha_lt1.le⟩) (right_mem_uIcc))
    have htail : ‖∫ x in a..1, (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (((1 - δ : ℝ) : ℂ) - 1)‖ ≤
        4 * τ ^ (δ - 1) := by
      rw [intervalIntegral.integral_of_le ha_lt1.le]
      have hdom : IntegrableOn (fun x : ℝ => 2 * (1 - x) ^ (-δ)) (Ioc a 1) := by
        have hint : IntervalIntegrable (fun u : ℝ => u ^ (-δ)) volume 0 η :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hcomp : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-δ)) volume a 1 := by
          have h := hint.comp_sub_left 1
          simpa [a] using h.symm
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt1.le] at hcomp
        exact hcomp.const_mul 2
      have hbound_ae : ∀ x ∈ Ioc a 1, x ≠ 1 →
          ‖(x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (((1 - δ : ℝ) : ℂ) - 1)‖ ≤ 2 * (1 - x) ^ (-δ) := fun x hx hx1 => by
        have hx_pos : 0 < x := by linarith [hx.1]
        have h1x_pos : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx_pos, sub_re, hz_re, one_re,
          show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
          norm_cpow_eq_rpow_re_of_pos h1x_pos, sub_re, ofReal_re, one_re,
          show 1 - δ - 1 = -δ by ring]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1x_pos.le _)
        calc x ^ (1 / 4 + δ - 1) ≤ (1 / 2 : ℝ) ^ (1 / 4 + δ - 1) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hx.1]) (by linarith)
          _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ = 2 := by norm_num
      have hI_eval : ∫ x in Ioc a 1, 2 * (1 - x) ^ (-δ) = 2 * (η ^ (1 - δ) / (1 - δ)) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le ha_lt1.le]
        have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-δ)) (1 : ℝ) (a := a) (b := 1)
        rw [sub_self, show 1 - a = η by dsimp [a]; ring] at hsub
        rw [hsub, integral_rpow (Or.inl (by linarith)), show -δ + 1 = 1 - δ by ring,
          Real.zero_rpow h1d_pos.ne', sub_zero]
      calc ‖∫ x in Ioc a 1, (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (((1 - δ : ℝ) : ℂ) - 1)‖
          ≤ ∫ x in Ioc a 1, ‖(x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (((1 - δ : ℝ) : ℂ) - 1)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ioc a 1, 2 * (1 - x) ^ (-δ) := by
            refine setIntegral_mono_ae_restrict ?_ hdom ?_
            · have hm := (hconv.mono_set (uIcc_subset_uIcc
                (by rw [uIcc_of_le zero_le_one]; exact ⟨by linarith, ha_lt1.le⟩) right_mem_uIcc))
              exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt1.le).mp hm).norm
            · filter_upwards [ae_restrict_mem measurableSet_Ioc,
                ae_restrict_of_ae (show ∀ᵐ x ∂volume, x ≠ (1 : ℝ) by rw [ae_iff]; simp)] with x hx hx1
              exact hbound_ae x hx hx1
        _ = 2 * (η ^ (1 - δ) / (1 - δ)) := hI_eval
        _ ≤ 4 * τ ^ (δ - 1) := by
            have hη_pow : η ^ (1 - δ) = τ ^ (δ - 1) := by
              dsimp [η]; rw [Real.inv_rpow hτ_pos.le, ← Real.rpow_neg hτ_pos.le]; congr 1; ring
            rw [hη_pow]
            have hdiv : τ ^ (δ - 1) / (1 - δ) ≤ 2 * τ ^ (δ - 1) := by
              rw [div_le_iff₀ h1d_pos]; nlinarith [Real.rpow_pos_of_pos hτ_pos (δ - 1)]
            linarith
    have hmain : ‖∫ x in (0 : ℝ)..a, (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (((1 - δ : ℝ) : ℂ) - 1)‖ ≤
        2 * τ ^ (δ - 1) := by
      let F : ℝ → ℂ := fun x => (x : ℂ) ^ z / z * (1 - (x : ℂ)) ^ (-(δ : ℂ))
      let g₁ : ℝ → ℂ := fun x => (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (((1 - δ : ℝ) : ℂ) - 1)
      let g₂ : ℝ → ℂ := fun x => ((δ : ℂ) / z) * (x : ℂ) ^ z * (1 - (x : ℂ)) ^ (-(δ : ℂ) - 1)
      have hexp_eq : (((1 - δ : ℝ) : ℂ) - 1) = -(δ : ℂ) := by push_cast; ring
      have hderiv : ∀ x ∈ Ioo (0 : ℝ) a, HasDerivAt F (g₁ x + g₂ x) x := fun x hx => by
        have h1x_pos : 0 < 1 - x := by linarith [hx.2]
        have hd1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ z / z) ((x : ℂ) ^ (z - 1)) x := by
          have hc : HasDerivAt (fun u : ℂ => u ^ z / z) ((x : ℂ) ^ (z - 1)) (x : ℂ) := by
            have h := ((hasDerivAt_id (x : ℂ)).cpow_const (c := z) (Or.inl (show 0 < (x : ℂ).re by simpa using hx.1))).div_const z
            exact h.congr_deriv (by simp [mul_div_cancel_left₀ _ hz_ne0])
          exact hc.comp_ofReal
        have hd2 : HasDerivAt (fun y : ℝ => (1 - (y : ℂ)) ^ (-(δ : ℂ)))
            ((δ : ℂ) * (1 - (x : ℂ)) ^ (-(δ : ℂ) - 1)) x := by
          have hc : HasDerivAt (fun u : ℂ => (1 - u) ^ (-(δ : ℂ)))
              ((δ : ℂ) * (1 - (x : ℂ)) ^ (-(δ : ℂ) - 1)) (x : ℂ) := by
            have hsub : HasDerivAt (fun u : ℂ => (1 : ℂ) - u) (-1) (x : ℂ) := by
              simpa using (hasDerivAt_id (x : ℂ)).const_sub (1 : ℂ)
            have h := hsub.cpow_const (c := -(δ : ℂ)) (Or.inl (by simp only [sub_re, one_re, ofReal_re]; exact h1x_pos))
            convert h using 1; ring
          exact hc.comp_ofReal
        exact (hd1.mul hd2).congr_deriv (by dsimp [g₁, g₂]; rw [hexp_eq]; ring)
      have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => (x : ℂ) ^ z / z) (𝓝[>] 0) (𝓝 (0 / z)) := by
          refine Tendsto.div_const ?_ z
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hpow : Tendsto (fun x : ℝ => x ^ (1 / 4 + δ)) (𝓝[>] 0) (𝓝 0) := by
            have ht := (Real.continuousAt_rpow_const (0 : ℝ) (1 / 4 + δ) (Or.inr (by linarith))).tendsto
            rw [Real.zero_rpow (by linarith : (1 / 4 + δ : ℝ) ≠ 0)] at ht
            exact ht.mono_left nhdsWithin_le_nhds
          refine hpow.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          rw [norm_cpow_eq_rpow_re_of_pos hx, hz_re]
        have h2 : Tendsto (fun x : ℝ => (1 - (x : ℂ)) ^ (-(δ : ℂ))) (𝓝[>] 0) (𝓝 1) := by
          have hc : ContinuousAt (fun x : ℝ => (1 - (x : ℂ)) ^ (-(δ : ℂ))) 0 :=
            ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by simp))
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h1.mul h2
      have hFa : Tendsto F (𝓝[<] a) (𝓝 (F a)) := by
        have hc : ContinuousAt F a := by
          refine ContinuousAt.mul ?_ ?_
          · exact (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
              (Or.inl (by simp only [ofReal_re]; linarith))).div_const z
          · exact ContinuousAt.cpow (by fun_prop) continuousAt_const
              (Or.inl (by simp only [sub_re, one_re, ofReal_re]; linarith))
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have hg1_int : IntervalIntegrable g₁ volume 0 a :=
        hconv.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact ⟨by linarith, ha_lt1.le⟩))
      have hg2_norm_le : ∀ x ∈ Ioc (0 : ℝ) a, ‖g₂ x‖ ≤ (δ / τ) * (1 - x) ^ (-δ - 1) := fun x hx => by
        dsimp [g₂]
        have h1x : 0 < 1 - x := by linarith [hx.2]
        rw [norm_mul, norm_mul, norm_div, Complex.norm_of_nonneg hδ0.le,
          norm_cpow_eq_rpow_re_of_pos hx.1, hz_re,
          show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
          norm_cpow_eq_rpow_re_of_pos h1x, sub_re, neg_re, ofReal_re, one_re]
        have hxpow : x ^ (1 / 4 + δ) ≤ 1 := Real.rpow_le_one hx.1.le (hx.2.trans ha_lt1.le) (by linarith)
        have hdiv_le : δ / ‖z‖ ≤ δ / τ := div_le_div_of_nonneg_left hδ0.le hτ_pos hz_norm_lo
        have hmul1 : δ / ‖z‖ * x ^ (1 / 4 + δ) ≤ δ / τ * 1 :=
          mul_le_mul hdiv_le hxpow (Real.rpow_nonneg hx.1.le _) (by positivity)
        rw [mul_one] at hmul1
        exact mul_le_mul_of_nonneg_right hmul1 (Real.rpow_nonneg h1x.le _)
      have hdom2 : IntegrableOn (fun x : ℝ => (δ / τ) * (1 - x) ^ (-δ - 1)) (Ioc 0 a) := by
        have hc : ContinuousOn (fun x : ℝ => (δ / τ) * (1 - x) ^ (-δ - 1)) (Icc 0 a) := by
          refine continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) ?_)
          intro x hx; left; linarith [hx.2]
        exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hg2_int_Ioc : IntegrableOn g₂ (Ioc 0 a) := by
        refine hdom2.mono' ?_ ?_
        · have hmeas1 : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ z) (volume.restrict (Ioc 0 a)) :=
            (ContinuousOn.cpow_const continuous_ofReal.continuousOn fun x hx =>
              Or.inl (by simp [hx.1])).aestronglyMeasurable measurableSet_Ioc
          have hmeas2 : AEStronglyMeasurable (fun x : ℝ => (1 - (x : ℂ)) ^ (-(δ : ℂ) - 1)) (volume.restrict (Ioc 0 a)) :=
            (ContinuousOn.cpow_const (continuousOn_const.sub continuous_ofReal.continuousOn) fun x hx =>
              Or.inl (by simp; linarith [hx.2])).aestronglyMeasurable measurableSet_Ioc
          exact (aestronglyMeasurable_const.mul hmeas1).mul hmeas2
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hg2_norm_le x hx
      have hg2_int : IntervalIntegrable g₂ volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hg2_int_Ioc
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by linarith : (0 : ℝ) < a)
        hderiv (hg1_int.add hg2_int) hF0 hFa
      rw [sub_zero, intervalIntegral.integral_add hg1_int hg2_int] at hftc
      have hg1_eq : ∫ x in (0 : ℝ)..a, g₁ x = F a - ∫ x in (0 : ℝ)..a, g₂ x := by
        linear_combination hftc
      rw [hg1_eq]
      have hFa_le : ‖F a‖ ≤ τ ^ (δ - 1) := by
        dsimp [F]
        have ha_pos : 0 < a := by linarith
        have h1a : (1 : ℂ) - (a : ℂ) = (η : ℂ) := by dsimp [a]; push_cast; ring
        rw [norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos ha_pos, hz_re, h1a,
          norm_cpow_eq_rpow_re_of_pos hη0, neg_re, ofReal_re]
        have ha_pow : a ^ (1 / 4 + δ) ≤ 1 := Real.rpow_le_one ha_pos.le ha_lt1.le (by linarith)
        have hη_pow : η ^ (-δ) = τ ^ δ := by
          dsimp [η]; rw [Real.inv_rpow hτ_pos.le, ← Real.rpow_neg hτ_pos.le, neg_neg]
        rw [hη_pow]
        calc a ^ (1 / 4 + δ) / ‖z‖ * τ ^ δ ≤ 1 / τ * τ ^ δ := by gcongr
          _ = τ ^ (δ - 1) := by
              rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hτ_pos]; congr 1; ring
      have hg2_le : ‖∫ x in (0 : ℝ)..a, g₂ x‖ ≤ τ ^ (δ - 1) := by
        rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ a)]
        have hI2 : ∫ x in Ioc (0 : ℝ) a, (δ / τ) * (1 - x) ^ (-δ - 1) ≤ τ ^ (δ - 1) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ a)]
          have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-δ - 1)) (1 : ℝ) (a := 0) (b := a)
          rw [sub_zero, show 1 - a = η by dsimp [a]; ring] at hsub
          rw [hsub, integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le (by linarith : η ≤ 1)]; intro h; linarith [h.1]⟩),
            show -δ - 1 + 1 = -δ by ring, Real.one_rpow]
          have hη_pow : η ^ (-δ) = τ ^ δ := by
            dsimp [η]; rw [Real.inv_rpow hτ_pos.le, ← Real.rpow_neg hτ_pos.le, neg_neg]
          rw [hη_pow]
          have h1 : (1 - τ ^ δ) / (-δ) = (τ ^ δ - 1) / δ := by field_simp [hδ0.ne']; ring
          rw [h1]
          have h2 : (δ / τ) * ((τ ^ δ - 1) / δ) = (τ ^ δ - 1) / τ := by field_simp [hδ0.ne']
          rw [h2, div_le_iff₀ hτ_pos]
          have h3 : τ ^ (δ - 1) * τ = τ ^ δ := by
            calc τ ^ (δ - 1) * τ = τ ^ (δ - 1) * τ ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = τ ^ (δ - 1 + 1) := (Real.rpow_add hτ_pos _ _).symm
              _ = τ ^ δ := by ring_nf
          linarith
        calc ‖∫ x in Ioc (0 : ℝ) a, g₂ x‖
            ≤ ∫ x in Ioc (0 : ℝ) a, ‖g₂ x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x in Ioc (0 : ℝ) a, (δ / τ) * (1 - x) ^ (-δ - 1) :=
              setIntegral_mono_on hg2_int_Ioc.norm hdom2 measurableSet_Ioc hg2_norm_le
          _ ≤ τ ^ (δ - 1) := hI2
      calc ‖F a - ∫ x in (0 : ℝ)..a, g₂ x‖
          ≤ ‖F a‖ + ‖∫ x in (0 : ℝ)..a, g₂ x‖ := norm_sub_le _ _
        _ ≤ τ ^ (δ - 1) + τ ^ (δ - 1) := add_le_add hFa_le hg2_le
        _ = 2 * τ ^ (δ - 1) := by ring
    have hbeta_le : ‖Complex.betaIntegral z ((1 - δ : ℝ) : ℂ)‖ ≤ 6 * τ ^ (δ - 1) := by
      rw [hsplit]
      calc ‖(∫ x in (0 : ℝ)..a, _) + (∫ x in a..1, _)‖
          ≤ ‖∫ x in (0 : ℝ)..a, _‖ + ‖∫ x in a..1, _‖ := norm_add_le _ _
        _ ≤ 2 * τ ^ (δ - 1) + 4 * τ ^ (δ - 1) := add_le_add hmain htail
        _ = 6 * τ ^ (δ - 1) := by ring
    have hτ_pow : τ * τ ^ (δ - 1) = τ ^ δ := by
      calc τ * τ ^ (δ - 1) = τ ^ (1 : ℝ) * τ ^ (δ - 1) := by rw [Real.rpow_one]
        _ = τ ^ (1 + (δ - 1)) := (Real.rpow_add hτ_pos _ _).symm
        _ = τ ^ δ := by ring_nf
    have hτ_le_t : τ ^ δ ≤ (|t| + 2) ^ (1 / 8 : ℝ) := by
      calc τ ^ δ ≤ (|t| + 2) ^ δ := Real.rpow_le_rpow hτ_pos.le (by dsimp [τ]; linarith) hδ0.le
        _ ≤ (|t| + 2) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hδ
    calc ‖w‖ * ‖Complex.betaIntegral z ((1 - δ : ℝ) : ℂ)‖ / Real.Gamma (1 - δ)
        ≤ (2 * τ) * (6 * τ ^ (δ - 1)) / c₀ := by gcongr
      _ = (12 / c₀) * (τ * τ ^ (δ - 1)) := by ring
      _ = (12 / c₀) * τ ^ δ := by rw [hτ_pow]
      _ ≤ C * (|t| + 2) ^ (1 / 8 : ℝ) := by
          have h12 : 12 / c₀ ≤ C := (by dsimp [C]; exact (div_le_div_of_nonneg_right (by norm_num) hc₀.le).trans (le_max_right _ _))
          exact mul_le_mul h12 hτ_le_t (Real.rpow_nonneg hτ_pos.le _) (by positivity)

lemma uniform_zeta_ratio_bound (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 16 → ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) /
        riemannZeta ((1 / 2 + 2 * δ : ℂ) + (t : ℂ) * I)‖ ≤ C * (|t| + 2) ^ (1 / 8 : ℝ) := by
  have hG_cont : ContinuousOn Real.Gamma (Icc (1 / 8 : ℝ) 3) := fun x hx =>
    (Real.differentiableAt_Gamma fun m hm => by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  obtain ⟨MG, hMG⟩ := isCompact_Icc.bddAbove_image hG_cont
  obtain ⟨xG, hxG, hxG_min⟩ := isCompact_Icc.exists_isMinOn ⟨1, by norm_num⟩ hG_cont
  set mG : ℝ := Real.Gamma xG
  have hmG : 0 < mG := Real.Gamma_pos_of_pos (by linarith [hxG.1])
  set K_G : ℝ := max MG 1 / mG
  have hK_G_pos : 0 < K_G := by positivity
  have hG_strip : ∀ (w : ℂ) (a : ℝ), 1 / 8 ≤ w.re → w.re ≤ 5 / 2 → 0 < a → a ≤ 1 / 4 →
      ‖Complex.Gamma w / Complex.Gamma (w + (a : ℂ))‖ ≤ K_G := fun w a hw1 hw2 ha0 ha1 => by
    have h1 := norm_Gamma_div_Gamma_add_le (by linarith : 0 < w.re) ha0
    have hnum : Real.Gamma w.re ≤ max MG 1 := (hMG ⟨w.re, ⟨hw1, by linarith⟩, rfl⟩).trans (le_max_left _ _)
    have hden : mG ≤ Real.Gamma (w.re + a) := hxG_min ⟨by linarith, by linarith⟩
    exact h1.trans (div_le_div₀ (by positivity) hnum hmG hden)
  set M_xi : ℝ := max 1 (3 * π * K_G)
  have hM_xi_pos : 0 < M_xi := by positivity
  have hxi_ratio : ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 16 → ∀ t : ℝ,
      ‖xiFn ((1 / 2 : ℂ) + (t : ℂ) * I) / xiFn ((1 / 2 + 2 * δ : ℂ) + (t : ℂ) * I)‖ ≤ M_xi := by
    intro δ hδ0 hδ t
    let g : ℂ → ℂ := fun s => xiFn (s - (δ : ℂ)) / xiFn (s + (δ : ℂ))
    have hdiff_cl : DiffContOnCl ℂ g (re ⁻¹' Ioo (1 / 2 : ℝ) 4) := by
      have hd_all : DifferentiableOn ℂ g {s : ℂ | 1 / 2 - δ < s.re} := fun z hz => by
        have hre : 1 / 2 < (z + (δ : ℂ)).re := by simp; linarith [hz.out]
        have hd1 : DifferentiableAt ℂ (fun w => xiFn (w - (δ : ℂ))) z :=
          (differentiable_xiFn (z - (δ : ℂ))).comp z (differentiableAt_id.sub_const _)
        have hd2 : DifferentiableAt ℂ (fun w => xiFn (w + (δ : ℂ))) z :=
          (differentiable_xiFn (z + (δ : ℂ))).comp z (differentiableAt_id.add_const _)
        exact (hd1.div hd2 (xiFn_ne_zero_of_half_lt_re hRH hre)).differentiableWithinAt
      have hcl : closure (re ⁻¹' Ioo (1 / 2 : ℝ) 4) ⊆ {s : ℂ | 1 / 2 - δ < s.re} := by
        have h1 : closure (re ⁻¹' Ioo (1 / 2 : ℝ) 4) ⊆ re ⁻¹' Icc (1 / 2 : ℝ) 4 :=
          (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr (preimage_mono Ioo_subset_Icc_self)
        exact h1.trans fun z hz => by change 1 / 2 - δ < z.re; linarith [hz.1]
      exact ⟨hd_all.mono (subset_closure.trans hcl), hd_all.continuousOn.mono hcl⟩
    obtain ⟨C_inv, hC_inv_pos, hC_inv⟩ := norm_invZeta_le_of_re_ge hRH hδ0 (by linarith)
    have hO : ∃ c₀ < π / (4 - (1 / 2 : ℝ)), ∃ B,
        g =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (1 / 2 : ℝ) 4)]
          fun z => Real.exp (B * Real.exp (c₀ * |z.im|)) := by
      refine ⟨1 / 10, by rw [lt_div_iff₀ (by norm_num)]; linarith [Real.pi_gt_three], 1,
        Asymptotics.IsBigO.of_bound (10000 * π * K_G * C_inv) ?_⟩
      have hev1 : ∀ᶠ z : ℂ in comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (1 / 2 : ℝ) 4), 10 ≤ |z.im| :=
        Filter.mem_inf_of_left (Filter.preimage_mem_comap (Filter.Ici_mem_atTop 10))
      have hev2 : ∀ᶠ z : ℂ in comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (1 / 2 : ℝ) 4), z ∈ re ⁻¹' Ioo (1 / 2 : ℝ) 4 :=
        Filter.mem_inf_of_right (Filter.mem_principal_self _)
      filter_upwards [hev1, hev2] with z hz_im hz_re
      have hzm_re : 1 / 4 ≤ (z - (δ : ℂ)).re := by simp; linarith [hz_re.1]
      have hzp_re : 1 / 2 + δ ≤ (z + (δ : ℂ)).re := by simp; linarith [hz_re.1]
      have hzm_ne1 : z - (δ : ℂ) ≠ 1 := fun h => by have := congrArg im h; simp at this; rw [this, abs_zero] at hz_im; linarith
      have hzp_ne1 : z + (δ : ℂ) ≠ 1 := fun h => by have := congrArg im h; simp at this; rw [this, abs_zero] at hz_im; linarith
      have hzm_1 : 1 / 2 ≤ ‖(z - (δ : ℂ)) - 1‖ := by
        have := abs_im_le_norm ((z - (δ : ℂ)) - 1); simp at this; linarith
      have hzg : g z = ((z - (δ : ℂ)) * (z - (δ : ℂ) - 1) / ((z + (δ : ℂ)) * (z + (δ : ℂ) - 1))) *
          (π : ℂ) ^ (δ : ℂ) *
          (Complex.Gamma ((z - (δ : ℂ)) / 2) / Complex.Gamma ((z + (δ : ℂ)) / 2)) *
          (riemannZeta (z - (δ : ℂ)) * invZeta (z + (δ : ℂ))) := by
        dsimp [g]
        rw [xiFn_eq_of_re_pos (by linarith) hzm_ne1, xiFn_eq_of_re_pos (by linarith) hzp_ne1,
          invZeta_of_ne_one hzp_ne1]
        have hpi_eq : (π : ℂ) ^ (-(z - (δ : ℂ)) / 2) / (π : ℂ) ^ (-(z + (δ : ℂ)) / 2) = (π : ℂ) ^ (δ : ℂ) := by
          rw [← Complex.cpow_sub _ _ (ofReal_ne_zero.mpr pi_ne_zero)]; congr 1; ring
        have hzp0 : z + (δ : ℂ) ≠ 0 := fun h => by rw [h, zero_re] at hzp_re; linarith
        have hGne : Complex.Gamma ((z + (δ : ℂ)) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [hz_re.1])
        have hZne : riemannZeta (z + (δ : ℂ)) ≠ 0 := zeta_ne_zero_of_half_lt_re hRH (by linarith) hzp_ne1
        have hpi_ne : (π : ℂ) ^ (-(z + (δ : ℂ)) / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
        calc (z - ↑δ) * (z - ↑δ - 1) * ↑π ^ (-(z - ↑δ) / 2) * Complex.Gamma ((z - ↑δ) / 2) * riemannZeta (z - ↑δ) /
              ((z + ↑δ) * (z + ↑δ - 1) * ↑π ^ (-(z + ↑δ) / 2) * Complex.Gamma ((z + ↑δ) / 2) * riemannZeta (z + ↑δ))
            = ((z - ↑δ) * (z - ↑δ - 1) / ((z + ↑δ) * (z + ↑δ - 1))) *
              (↑π ^ (-(z - ↑δ) / 2) / ↑π ^ (-(z + ↑δ) / 2)) *
              (Complex.Gamma ((z - ↑δ) / 2) / Complex.Gamma ((z + ↑δ) / 2)) *
              (riemannZeta (z - ↑δ) * (riemannZeta (z + ↑δ))⁻¹) := by
                field_simp [hzp0, sub_ne_zero.mpr hzp_ne1, hpi_ne, hGne, hZne]
          _ = _ := by rw [hpi_eq]
      rw [hzg, norm_mul, norm_mul, norm_mul, norm_mul]
      have hrat : ‖(z - (δ : ℂ)) * (z - (δ : ℂ) - 1) / ((z + (δ : ℂ)) * (z + (δ : ℂ) - 1))‖ ≤ 4 := by
        rw [norm_div, norm_mul, norm_mul]
        have h1 : ‖z - (δ : ℂ)‖ ≤ 2 * ‖z + (δ : ℂ)‖ := by
          have hlo : |z.im| ≤ ‖z + (δ : ℂ)‖ := by simpa using abs_im_le_norm (z + (δ : ℂ))
          have hhi : ‖z - (δ : ℂ)‖ ≤ 4 + |z.im| := by
            calc ‖z - (δ : ℂ)‖ ≤ |(z - (δ : ℂ)).re| + |(z - (δ : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
              _ ≤ 4 + |z.im| := by simp; rw [abs_of_nonneg (by linarith [hz_re.1])]; linarith [hz_re.2]
          linarith
        have h2 : ‖z - (δ : ℂ) - 1‖ ≤ 2 * ‖z + (δ : ℂ) - 1‖ := by
          have hlo : |z.im| ≤ ‖z + (δ : ℂ) - 1‖ := by simpa using abs_im_le_norm (z + (δ : ℂ) - 1)
          have hhi : ‖z - (δ : ℂ) - 1‖ ≤ 4 + |z.im| := by
            calc ‖z - (δ : ℂ) - 1‖ ≤ |(z - (δ : ℂ) - 1).re| + |(z - (δ : ℂ) - 1).im| := Complex.norm_le_abs_re_add_abs_im _
              _ ≤ 4 + |z.im| := by
                  simp only [sub_re, ofReal_re, one_re, sub_im, ofReal_im, sub_zero, one_im]
                  have : |z.re - δ - 1| ≤ 4 := abs_le.mpr ⟨by linarith [hz_re.1], by linarith [hz_re.2]⟩
                  linarith
          linarith
        have hden_pos : 0 < ‖z + (δ : ℂ)‖ * ‖z + (δ : ℂ) - 1‖ := by
          have hlo1 : 0 < ‖z + (δ : ℂ)‖ := lt_of_lt_of_le (by linarith : 0 < |z.im|) (by simpa using abs_im_le_norm (z + (δ : ℂ)))
          have hlo2 : 0 < ‖z + (δ : ℂ) - 1‖ := lt_of_lt_of_le (by linarith : 0 < |z.im|) (by simpa using abs_im_le_norm (z + (δ : ℂ) - 1))
          positivity
        rw [div_le_iff₀ hden_pos]
        calc ‖z - ↑δ‖ * ‖z - ↑δ - 1‖ ≤ (2 * ‖z + ↑δ‖) * (2 * ‖z + ↑δ - 1‖) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 4 * (‖z + ↑δ‖ * ‖z + ↑δ - 1‖) := by ring
      have hpi_le : ‖(π : ℂ) ^ (δ : ℂ)‖ ≤ π := by
        rw [norm_cpow_eq_rpow_re_of_pos pi_pos, ofReal_re]
        calc π ^ δ ≤ π ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
          _ = π := Real.rpow_one π
      have hG_le : ‖Complex.Gamma ((z - (δ : ℂ)) / 2) / Complex.Gamma ((z + (δ : ℂ)) / 2)‖ ≤ K_G := by
        have harg : (z + (δ : ℂ)) / 2 = (z - (δ : ℂ)) / 2 + (δ : ℂ) := by ring
        rw [harg]
        exact hG_strip ((z - (δ : ℂ)) / 2) δ (by simp; linarith [hz_re.1]) (by simp; linarith [hz_re.2]) hδ0 (by linarith)
      have hZ_le : ‖riemannZeta (z - (δ : ℂ))‖ ≤ 12 * (|z.im| + 2) := by
        have h1 := norm_zeta_le hzm_re hzm_1
        have h2 : ‖z - (δ : ℂ)‖ ≤ 2 * (|z.im| + 2) := by
          calc ‖z - (δ : ℂ)‖ ≤ |(z - (δ : ℂ)).re| + |(z - (δ : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
            _ ≤ 4 + |z.im| := by simp; rw [abs_of_nonneg (by linarith [hz_re.1])]; linarith [hz_re.2]
            _ ≤ 2 * (|z.im| + 2) := by linarith
        linarith
      have hinv_le : ‖invZeta (z + (δ : ℂ))‖ ≤ C_inv * (|z.im| + 2) ^ (1 / 8 : ℝ) := by
        simpa using hC_inv (z + (δ : ℂ)) hzp_re
      have hexp_dom : (|z.im| + 2) * (|z.im| + 2) ^ (1 / 8 : ℝ) ≤ 200 * Real.exp (1 * Real.exp (1 / 10 * |z.im|)) := by
        set u : ℝ := |z.im|
        have hu10 : 10 ≤ u := hz_im
        have h1 : (u + 2) ^ (1 / 8 : ℝ) ≤ u + 2 := by
          calc (u + 2) ^ (1 / 8 : ℝ) ≤ (u + 2) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = u + 2 := Real.rpow_one _
        have h2 : u + 2 ≤ 10 * Real.exp (1 / 10 * u) := by
          have := Real.add_one_le_exp (1 / 10 * u)
          linarith
        have h3 : (u + 2) * (u + 2) ≤ 100 * (Real.exp (1 / 10 * u)) ^ 2 := by nlinarith
        have h4 : (Real.exp (1 / 10 * u)) ^ 2 ≤ 2 * Real.exp (Real.exp (1 / 10 * u)) := by
          have := Real.sum_le_exp_of_nonneg (Real.exp_nonneg (1 / 10 * u)) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          nlinarith [Real.exp_pos (1 / 10 * u)]
        rw [one_mul]
        calc (u + 2) * (u + 2) ^ (1 / 8 : ℝ) ≤ (u + 2) * (u + 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ ≤ 100 * (Real.exp (1 / 10 * u)) ^ 2 := h3
          _ ≤ 200 * Real.exp (Real.exp (1 / 10 * u)) := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc ‖(z - ↑δ) * (z - ↑δ - 1) / ((z + ↑δ) * (z + ↑δ - 1))‖ * ‖(π : ℂ) ^ (δ : ℂ)‖ *
            ‖Complex.Gamma ((z - ↑δ) / 2) / Complex.Gamma ((z + ↑δ) / 2)‖ *
            (‖riemannZeta (z - ↑δ)‖ * ‖invZeta (z + ↑δ)‖)
          ≤ 4 * π * K_G * (12 * (|z.im| + 2) * (C_inv * (|z.im| + 2) ^ (1 / 8 : ℝ))) := by
            gcongr
        _ = 48 * π * K_G * C_inv * ((|z.im| + 2) * (|z.im| + 2) ^ (1 / 8 : ℝ)) := by ring
        _ ≤ 48 * π * K_G * C_inv * (200 * Real.exp (1 * Real.exp (1 / 10 * |z.im|))) := by gcongr
        _ ≤ 10000 * π * K_G * C_inv * Real.exp (1 * Real.exp (1 / 10 * |z.im|)) := by
            have : (0 : ℝ) ≤ π * K_G * C_inv * Real.exp (1 * Real.exp (1 / 10 * |z.im|)) := by positivity
            linarith
    have hle_left : ∀ z : ℂ, z.re = 1 / 2 → ‖g z‖ ≤ M_xi := fun z hz => by
      have hsymm : z - (δ : ℂ) = 1 - starRingEnd ℂ (z + (δ : ℂ)) :=
        Complex.ext (by simp [hz]; ring) (by simp)
      have hnorm_eq : ‖xiFn (z - (δ : ℂ))‖ = ‖xiFn (z + (δ : ℂ))‖ := by
        rw [hsymm, xiFn_one_sub, xiFn_conj_of_re_pos (by simp [hz]; linarith), Complex.norm_conj]
      have hne : ‖xiFn (z + (δ : ℂ))‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (xiFn_ne_zero_of_half_lt_re hRH (by simp [hz]; linarith))
      dsimp [g]; rw [norm_div, hnorm_eq, div_self hne]
      exact le_max_left _ _
    have hle_right : ∀ z : ℂ, z.re = 4 → ‖g z‖ ≤ M_xi := fun z hz => by
      have hzm_re : 3 ≤ (z - (δ : ℂ)).re := by simp [hz]; linarith
      have hzp_re : 3 ≤ (z + (δ : ℂ)).re := by simp [hz]; linarith
      have hzm_ne1 : z - (δ : ℂ) ≠ 1 := fun h => by rw [h, one_re] at hzm_re; linarith
      have hzp_ne1 : z + (δ : ℂ) ≠ 1 := fun h => by rw [h, one_re] at hzp_re; linarith
      have hzp0 : z + (δ : ℂ) ≠ 0 := fun h => by rw [h, zero_re] at hzp_re; linarith
      have hGne : Complex.Gamma ((z + (δ : ℂ)) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hz]; linarith)
      have hZne : riemannZeta (z + (δ : ℂ)) ≠ 0 := zeta_ne_zero_of_half_lt_re hRH (by linarith) hzp_ne1
      have hpi_ne : (π : ℂ) ^ (-(z + (δ : ℂ)) / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
      have hpi_eq : (π : ℂ) ^ (-(z - (δ : ℂ)) / 2) / (π : ℂ) ^ (-(z + (δ : ℂ)) / 2) = (π : ℂ) ^ (δ : ℂ) := by
        rw [← Complex.cpow_sub _ _ (ofReal_ne_zero.mpr pi_ne_zero)]; congr 1; ring
      have hzg : g z = ((z - (δ : ℂ)) / (z + (δ : ℂ))) * ((z - (δ : ℂ) - 1) / (z + (δ : ℂ) - 1)) *
          (π : ℂ) ^ (δ : ℂ) *
          (Complex.Gamma ((z - (δ : ℂ)) / 2) / Complex.Gamma ((z + (δ : ℂ)) / 2)) *
          (riemannZeta (z - (δ : ℂ)) / riemannZeta (z + (δ : ℂ))) := by
        dsimp [g]
        rw [xiFn_eq_of_re_pos (by linarith) hzm_ne1, xiFn_eq_of_re_pos (by linarith) hzp_ne1]
        calc (z - ↑δ) * (z - ↑δ - 1) * ↑π ^ (-(z - ↑δ) / 2) * Complex.Gamma ((z - ↑δ) / 2) * riemannZeta (z - ↑δ) /
              ((z + ↑δ) * (z + ↑δ - 1) * ↑π ^ (-(z + ↑δ) / 2) * Complex.Gamma ((z + ↑δ) / 2) * riemannZeta (z + ↑δ))
            = ((z - ↑δ) / (z + ↑δ)) * ((z - ↑δ - 1) / (z + ↑δ - 1)) *
              (↑π ^ (-(z - ↑δ) / 2) / ↑π ^ (-(z + ↑δ) / 2)) *
              (Complex.Gamma ((z - ↑δ) / 2) / Complex.Gamma ((z + ↑δ) / 2)) *
              (riemannZeta (z - ↑δ) / riemannZeta (z + ↑δ)) := by
                field_simp [hzp0, sub_ne_zero.mpr hzp_ne1, hpi_ne, hGne, hZne]
          _ = _ := by rw [hpi_eq]
      rw [hzg, norm_mul, norm_mul, norm_mul, norm_mul]
      have hrat1 : ‖(z - (δ : ℂ)) / (z + (δ : ℂ))‖ ≤ 1 := by
        rw [norm_div, div_le_one (norm_pos_iff.mpr hzp0)]
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, add_re, add_im, add_zero, hz]
        nlinarith
      have hrat2 : ‖(z - (δ : ℂ) - 1) / (z + (δ : ℂ) - 1)‖ ≤ 1 := by
        rw [norm_div, div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hzp_ne1))]
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, ofReal_re, one_re, sub_im, ofReal_im, sub_zero, one_im, add_re, add_im, add_zero, hz]
        nlinarith
      have hpi_le : ‖(π : ℂ) ^ (δ : ℂ)‖ ≤ π := by
        rw [norm_cpow_eq_rpow_re_of_pos pi_pos, ofReal_re]
        calc π ^ δ ≤ π ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
          _ = π := Real.rpow_one π
      have hG_le : ‖Complex.Gamma ((z - (δ : ℂ)) / 2) / Complex.Gamma ((z + (δ : ℂ)) / 2)‖ ≤ K_G := by
        have harg : (z + (δ : ℂ)) / 2 = (z - (δ : ℂ)) / 2 + (δ : ℂ) := by ring
        rw [harg]
        exact hG_strip ((z - (δ : ℂ)) / 2) δ (by simp [hz]; linarith) (by simp [hz]; linarith) hδ0 (by linarith)
      have hZ_le : ‖riemannZeta (z - (δ : ℂ)) / riemannZeta (z + (δ : ℂ))‖ ≤ 3 := by
        rw [norm_div]
        have hhi : ‖riemannZeta (z - (δ : ℂ))‖ ≤ 3 / 2 := by
          have := norm_sub_norm_le (riemannZeta (z - (δ : ℂ))) 1
          rw [norm_one] at this; linarith [norm_zeta_sub_one_le hzm_re]
        have hlo : 1 / 2 ≤ ‖riemannZeta (z + (δ : ℂ))‖ := by
          have := norm_sub_norm_le 1 (riemannZeta (z + (δ : ℂ)))
          rw [norm_one, norm_sub_rev] at this; linarith [norm_zeta_sub_one_le hzp_re]
        rw [div_le_iff₀ (by linarith)]; linarith
      calc ‖(z - ↑δ) / (z + ↑δ)‖ * ‖(z - ↑δ - 1) / (z + ↑δ - 1)‖ * ‖(π : ℂ) ^ (δ : ℂ)‖ *
            ‖Complex.Gamma ((z - ↑δ) / 2) / Complex.Gamma ((z + ↑δ) / 2)‖ *
            ‖riemannZeta (z - ↑δ) / riemannZeta (z + ↑δ)‖
          ≤ 1 * 1 * π * K_G * 3 := by gcongr
        _ = 3 * π * K_G := by ring
        _ ≤ M_xi := le_max_right _ _
    have hPL := PhragmenLindelof.vertical_strip hdiff_cl hO hle_left hle_right
      (z := (1 / 2 + δ : ℂ) + (t : ℂ) * I) (by simp; linarith) (by simp; linarith)
    dsimp [g] at hPL
    have h1 : (1 / 2 + (δ : ℂ) + (t : ℂ) * I) - (δ : ℂ) = (1 / 2 : ℂ) + (t : ℂ) * I := by ring
    have h2 : (1 / 2 + (δ : ℂ) + (t : ℂ) * I) + (δ : ℂ) = (1 / 2 + 2 * (δ : ℂ)) + (t : ℂ) * I := by ring
    rwa [h1, h2] at hPL
  obtain ⟨C_G, hC_G_pos, hC_G⟩ := norm_Gamma_shift_div_le
  refine ⟨4 * M_xi * C_G, by positivity, fun δ hδ0 hδ t => ?_⟩
  set s₀ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  set s₁ : ℂ := (1 / 2 + 2 * δ : ℂ) + (t : ℂ) * I
  have hs0_ne0 : s₀ ≠ 0 := fun h => by have := congrArg re h; simp [s₀] at this
  have hs0_ne1 : s₀ ≠ 1 := fun h => by have := congrArg re h; simp [s₀] at this
  have hs1_ne0 : s₁ ≠ 0 := fun h => by have := congrArg re h; simp [s₁] at this; linarith
  have hs1_ne1 : s₁ ≠ 1 := fun h => by have := congrArg re h; simp [s₁] at this; linarith
  have hpi0 : (π : ℂ) ^ (-s₀ / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
  have hpi1 : (π : ℂ) ^ (-s₁ / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
  have hG0 : Complex.Gamma (s₀ / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [s₀])
  have hG1 : Complex.Gamma (s₁ / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [s₁]; linarith)
  have hZ1 : riemannZeta s₁ ≠ 0 := zeta_ne_zero_of_half_lt_re hRH (by simp [s₁]; linarith) hs1_ne1
  have hrel : riemannZeta s₀ / riemannZeta s₁ =
      (xiFn s₀ / xiFn s₁) *
      ((s₁ * (s₁ - 1)) / (s₀ * (s₀ - 1))) *
      ((π : ℂ) ^ (-(δ : ℂ))) *
      (Complex.Gamma (s₁ / 2) / Complex.Gamma (s₀ / 2)) := by
    have h0 := xiFn_eq_of_re_pos (s := s₀) (by simp [s₀]) hs0_ne1
    have h1 := xiFn_eq_of_re_pos (s := s₁) (by simp [s₁]; linarith) hs1_ne1
    have hpi_r : (π : ℂ) ^ (-s₁ / 2) / (π : ℂ) ^ (-s₀ / 2) = (π : ℂ) ^ (-(δ : ℂ)) := by
      rw [← Complex.cpow_sub _ _ (ofReal_ne_zero.mpr pi_ne_zero)]; congr 1; dsimp [s₀, s₁]; ring
    rw [h0, h1]
    calc riemannZeta s₀ / riemannZeta s₁
        = (s₀ * (s₀ - 1) * ↑π ^ (-s₀ / 2) * Complex.Gamma (s₀ / 2) * riemannZeta s₀ /
            (s₁ * (s₁ - 1) * ↑π ^ (-s₁ / 2) * Complex.Gamma (s₁ / 2) * riemannZeta s₁)) *
          (s₁ * (s₁ - 1) / (s₀ * (s₀ - 1))) *
          (↑π ^ (-s₁ / 2) / ↑π ^ (-s₀ / 2)) *
          (Complex.Gamma (s₁ / 2) / Complex.Gamma (s₀ / 2)) := by
            field_simp [hs0_ne0, sub_ne_zero.mpr hs0_ne1, hs1_ne0, sub_ne_zero.mpr hs1_ne1,
              hpi0, hpi1, hG0, hG1, hZ1]
      _ = _ := by rw [hpi_r]
  rw [hrel, norm_mul, norm_mul, norm_mul]
  have hrat : ‖(s₁ * (s₁ - 1)) / (s₀ * (s₀ - 1))‖ ≤ 4 := by
    rw [norm_div, norm_mul, norm_mul]
    have h1 : ‖s₁‖ ≤ 2 * ‖s₀‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [s₀, s₁, add_re, div_ofNat_re, one_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, div_ofNat_im, one_im, mul_im, zero_add,
        Complex.re_ofNat, Complex.im_ofNat]
      ring_nf; nlinarith [sq_nonneg t]
    have h2 : ‖s₁ - 1‖ ≤ 2 * ‖s₀ - 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [s₀, s₁, sub_re, add_re, div_ofNat_re, one_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_zero, add_zero, sub_im, add_im, div_ofNat_im, one_im, mul_im, zero_add,
        Complex.re_ofNat, Complex.im_ofNat]
      ring_nf; nlinarith [sq_nonneg t]
    have hden_pos : 0 < ‖s₀‖ * ‖s₀ - 1‖ :=
      mul_pos (norm_pos_iff.mpr hs0_ne0) (norm_pos_iff.mpr (sub_ne_zero.mpr hs0_ne1))
    rw [div_le_iff₀ hden_pos]
    calc ‖s₁‖ * ‖s₁ - 1‖ ≤ (2 * ‖s₀‖) * (2 * ‖s₀ - 1‖) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 4 * (‖s₀‖ * ‖s₀ - 1‖) := by ring
  have hpi_le : ‖(π : ℂ) ^ (-(δ : ℂ))‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos pi_pos, neg_re, ofReal_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  have hG_le : ‖Complex.Gamma (s₁ / 2) / Complex.Gamma (s₀ / 2)‖ ≤ C_G * (|t| + 2) ^ (1 / 8 : ℝ) := by
    have hs1_eq : s₁ / 2 = (1 / 4 + δ : ℂ) + (t / 2 : ℂ) * I := by dsimp [s₁]; ring
    have hs0_eq : s₀ / 2 = (1 / 4 : ℂ) + (t / 2 : ℂ) * I := by dsimp [s₀]; ring
    rw [hs1_eq, hs0_eq]
    exact hC_G δ hδ0 (by linarith) t
  calc ‖xiFn s₀ / xiFn s₁‖ * ‖s₁ * (s₁ - 1) / (s₀ * (s₀ - 1))‖ * ‖(π : ℂ) ^ (-(δ : ℂ))‖ *
        ‖Complex.Gamma (s₁ / 2) / Complex.Gamma (s₀ / 2)‖
      ≤ M_xi * 4 * 1 * (C_G * (|t| + 2) ^ (1 / 8 : ℝ)) := by
        have hxi := hxi_ratio δ hδ0 hδ t
        gcongr
    _ = 4 * M_xi * C_G * (|t| + 2) ^ (1 / 8 : ℝ) := by ring

lemma norm_zeta_half_line_le (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ t : ℝ, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * (|t| + 2) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁, hrat⟩ := uniform_zeta_ratio_bound hRH
  obtain ⟨C₂, hC₂, hshift⟩ := norm_zeta_le_of_re_ge hRH (δ := 1 / 8) (by norm_num) le_rfl
  refine ⟨C₁ * C₂, by positivity, fun t => ?_⟩
  have h1 := hrat (1 / 16) (by norm_num) le_rfl t
  have h2 := hshift t
  have hne : riemannZeta ((1 / 2 + 1 / 8 : ℂ) + (t : ℂ) * I) ≠ 0 :=
    zeta_ne_zero_of_half_lt_re hRH (by simp) (fun h => by have := congrArg re h; simp at this; norm_num at this)
  have heq : (1 / 2 + 2 * ((1 / 16 : ℝ) : ℂ)) + (t : ℂ) * I = (1 / 2 + 1 / 8 : ℂ) + (t : ℂ) * I := by push_cast; ring
  have heq2 : (1 / 2 + ((1 / 8 : ℝ) : ℂ)) + (t : ℂ) * I = (1 / 2 + 1 / 8 : ℂ) + (t : ℂ) * I := by push_cast; ring
  rw [heq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)] at h1
  rw [heq2] at h2
  calc ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖
      ≤ C₁ * (|t| + 2) ^ (1 / 8 : ℝ) * ‖riemannZeta ((1 / 2 + 1 / 8 : ℂ) + (t : ℂ) * I)‖ := h1
    _ ≤ C₁ * (|t| + 2) ^ (1 / 8 : ℝ) * (C₂ * (|t| + 2) ^ (1 / 8 : ℝ)) := by gcongr
    _ = C₁ * C₂ * ((|t| + 2) ^ (1 / 8 : ℝ) * (|t| + 2) ^ (1 / 8 : ℝ)) := by ring
    _ = C₁ * C₂ * (|t| + 2) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add (by linarith [abs_nonneg t])]; norm_num

end UniformRatioBound

section RieszContourShift

lemma integral_Ioi_exp_neg_mul {w : ℂ} (hw : 0 < w.re) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-w * (u : ℂ)) = 1 / w := by
  have hw0 : w ≠ 0 := fun h => by rw [h, zero_re] at hw; linarith
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -Complex.exp (-w * (t : ℂ)) / w) (Complex.exp (-w * (u : ℂ))) u := fun u _ => by
    have h1 : HasDerivAt (fun t : ℝ => -w * (t : ℂ)) (-w) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp).const_mul (-w)
    have h2 := (h1.cexp.neg).div_const w
    exact h2.congr_deriv (by field_simp [hw0])
  have hint : IntegrableOn (fun u : ℝ => Complex.exp (-w * (u : ℂ))) (Ioi 0) := by
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (-w.re * u)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine hdom.mono' (by fun_prop : Continuous (fun u : ℝ => Complex.exp (-w * (u : ℂ)))).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Complex.norm_exp, show (-w * (u : ℂ)).re = -w.re * u by simp [Complex.mul_re]]
  have htinf : Tendsto (fun t : ℝ => -Complex.exp (-w * (t : ℂ)) / w) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : Tendsto (fun t : ℝ => Real.exp (-w.re * t) / ‖w‖) atTop (𝓝 (0 / ‖w‖)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -w.re < 0))).div_const ‖w‖
    rw [zero_div] at hre
    refine hre.congr fun t => ?_
    rw [norm_div, norm_neg, Complex.norm_exp, show (-w * (t : ℂ)).re = -w.re * t by simp [Complex.mul_re]]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htinf
  have h0 : -Complex.exp (-w * ((0 : ℝ) : ℂ)) / w = -1 / w := by simp
  rw [h, h0]; ring

lemma riesz2_perron_kernel {y : ℝ} (hy : 0 < y) :
    (1 / (π : ℂ)) * ∫ v : ℝ, ((y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I)) /
      (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I)) =
      if 1 ≤ y then (((1 - y⁻¹) ^ 2 : ℝ) : ℂ) else 0 := by
  let h : ℝ → ℂ := fun u =>
    if 0 ≤ u then Complex.exp (-2 * (u : ℂ)) * (1 - Complex.exp (-(u : ℂ))) ^ 2 else 0
  have hh_cont : Continuous h := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id fun u hu => ?_
    rw [← hu]; simp
  have hh_int : Integrable h := by
    have hdom : Integrable (fun u : ℝ => (Ioi (0 : ℝ)).indicator (fun t : ℝ => 4 * Real.exp (-2 * t)) u) := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      exact (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 4
    refine hdom.mono' hh_cont.aestronglyMeasurable ?_
    have h0ae : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [h0ae] with u hu0
    by_cases hu : 0 ≤ u
    · have hupos : 0 < u := lt_of_le_of_ne hu hu0.symm
      rw [Set.indicator_of_mem (mem_Ioi.mpr hupos)]
      dsimp [h]; rw [if_pos hu, norm_mul, norm_pow, Complex.norm_exp,
        show (-2 * (u : ℂ)).re = -2 * u by simp]
      have h1 : ‖1 - Complex.exp (-(u : ℂ))‖ ≤ 2 := by
        calc ‖1 - Complex.exp (-(u : ℂ))‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(u : ℂ))‖ := norm_sub_le _ _
          _ = 1 + Real.exp (-u) := by rw [norm_one, Complex.norm_exp]; simp
          _ ≤ 1 + 1 := by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
          _ = 2 := by norm_num
      have hsq : ‖1 - Complex.exp (-(u : ℂ))‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - Complex.exp (-(u : ℂ)))]
      nlinarith [Real.exp_pos (-2 * u)]
    · rw [Set.indicator_of_notMem (by simp [Set.mem_Ioi]; linarith)]
      dsimp [h]; rw [if_neg hu, norm_zero]
  have hF_eq : ∀ ξ : ℝ, (𝓕 h) ξ =
      2 / (((2 : ℂ) + (2 * π * ξ : ℝ) * I) * ((3 : ℂ) + (2 * π * ξ : ℝ) * I) *
        ((4 : ℂ) + (2 * π * ξ : ℝ) * I)) := fun ξ => by
    rw [Real.fourier_eq']
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    have hsplit : ∫ u : ℝ, Complex.exp (((-2 * π * (ξ * u) : ℝ) : ℂ) * I) * h u =
        ∫ u in Ioi (0 : ℝ), Complex.exp (-(2 * π * (u * ξ) * I : ℂ)) *
          (Complex.exp (-2 * (u : ℂ)) * (1 - Complex.exp (-(u : ℂ))) ^ 2) := by
      have hI : ∫ u : ℝ, Complex.exp (((-2 * π * (ξ * u) : ℝ) : ℂ) * I) * h u =
          ∫ u : ℝ, (Ioi (0 : ℝ)).indicator (fun u => Complex.exp (-(2 * π * (u * ξ) * I : ℂ)) *
            (Complex.exp (-2 * (u : ℂ)) * (1 - Complex.exp (-(u : ℂ))) ^ 2)) u := by
        refine integral_congr_ae ?_
        have h0ae : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [h0ae] with u hu0
        by_cases hu : 0 ≤ u
        · have hupos : 0 < u := lt_of_le_of_ne hu hu0.symm
          rw [Set.indicator_of_mem (mem_Ioi.mpr hupos)]; dsimp [h]; rw [if_pos hu]
          congr 2; push_cast; ring
        · rw [Set.indicator_of_notMem (by simp [Set.mem_Ioi]; linarith)]; dsimp [h]; rw [if_neg hu, mul_zero]
      rw [hI, integral_indicator measurableSet_Ioi]
    rw [hsplit]
    set w : ℂ := (2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I
    have hexpand : ∀ u : ℝ, Complex.exp (-(2 * π * (u * ξ) * I : ℂ)) *
        (Complex.exp (-2 * (u : ℂ)) * (1 - Complex.exp (-(u : ℂ))) ^ 2) =
        Complex.exp (-w * (u : ℂ)) - 2 * Complex.exp (-(w + 1) * (u : ℂ)) +
          Complex.exp (-(w + 2) * (u : ℂ)) := fun u => by
      have h1 : (1 - Complex.exp (-(u : ℂ))) ^ 2 =
          1 - 2 * Complex.exp (-(u : ℂ)) + Complex.exp (-2 * (u : ℂ)) := by
        rw [sub_sq, one_pow, mul_one, ← Complex.exp_nat_mul]; push_cast; ring_nf
      rw [h1]
      have ha : Complex.exp (-(2 * π * (u * ξ) * I : ℂ)) * Complex.exp (-2 * (u : ℂ)) =
          Complex.exp (-w * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp [w]; push_cast; ring
      have hb : Complex.exp (-w * (u : ℂ)) * Complex.exp (-(u : ℂ)) = Complex.exp (-(w + 1) * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hc : Complex.exp (-w * (u : ℂ)) * Complex.exp (-2 * (u : ℂ)) = Complex.exp (-(w + 2) * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc Complex.exp (-(2 * π * (u * ξ) * I : ℂ)) *
            (Complex.exp (-2 * (u : ℂ)) * (1 - 2 * Complex.exp (-(u : ℂ)) + Complex.exp (-2 * (u : ℂ))))
          = Complex.exp (-w * (u : ℂ)) * (1 - 2 * Complex.exp (-(u : ℂ)) + Complex.exp (-2 * (u : ℂ))) := by
              rw [← mul_assoc, ha]
        _ = Complex.exp (-w * (u : ℂ)) - 2 * (Complex.exp (-w * (u : ℂ)) * Complex.exp (-(u : ℂ))) +
              Complex.exp (-w * (u : ℂ)) * Complex.exp (-2 * (u : ℂ)) := by ring
        _ = _ := by rw [hb, hc]
    simp_rw [hexpand]
    have hi0 : IntegrableOn (fun u : ℝ => Complex.exp (-w * (u : ℂ))) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by simp [w] : -w.re < 0) 0).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun u => by rw [Complex.norm_exp, show (-w * (u : ℂ)).re = -w.re * u by simp [Complex.mul_re]])
    have hi1 : IntegrableOn (fun u : ℝ => 2 * Complex.exp (-(w + 1) * (u : ℂ))) (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (by simp [w]; norm_num : -(w + 1).re < 0) 0).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun u => by rw [Complex.norm_exp, show (-(w + 1) * (u : ℂ)).re = -(w + 1).re * u by simp [Complex.mul_re]])).const_mul 2
    have hi2 : IntegrableOn (fun u : ℝ => Complex.exp (-(w + 2) * (u : ℂ))) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by simp [w] : -(w + 2).re < 0) 0).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun u => by rw [Complex.norm_exp, show (-(w + 2) * (u : ℂ)).re = -(w + 2).re * u by simp [Complex.mul_re]])
    have hi01 : IntegrableOn (fun u : ℝ => Complex.exp (-w * (u : ℂ)) - 2 * Complex.exp (-(w + 1) * (u : ℂ))) (Ioi 0) :=
      hi0.sub hi1
    rw [integral_add hi01 hi2, integral_sub hi0 hi1, integral_const_mul,
      integral_Ioi_exp_neg_mul (by simp [w]),
      integral_Ioi_exp_neg_mul (by simp [w]; norm_num),
      integral_Ioi_exp_neg_mul (by simp [w])]
    have hw0 : w ≠ 0 := fun h0 => by have := congrArg re h0; simp [w] at this
    have hw1 : w + 1 ≠ 0 := fun h0 => by have := congrArg re h0; simp [w] at this; norm_num at this
    have hw2 : w + 2 ≠ 0 := fun h0 => by have := congrArg re h0; simp [w] at this
    have h3 : w + 1 = (3 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I := by dsimp [w]; ring
    have h4 : w + 2 = (4 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I := by dsimp [w]; ring
    rw [← h3, ← h4]
    field_simp [hw0, hw1, hw2]; ring
  have hF_int : Integrable (𝓕 h) := by
    have hdom : Integrable (fun ξ : ℝ => (1 + ξ ^ 2)⁻¹) := integrable_inv_one_add_sq
    refine (hdom.const_mul 2).mono' (by
      have heq : 𝓕 h = fun ξ : ℝ => 2 / (((2 : ℂ) + (2 * π * ξ : ℝ) * I) *
          ((3 : ℂ) + (2 * π * ξ : ℝ) * I) * ((4 : ℂ) + (2 * π * ξ : ℝ) * I)) := funext hF_eq
      rw [heq]; refine Continuous.aestronglyMeasurable ?_
      refine continuous_const.div (by fun_prop) fun ξ => ?_
      intro h0
      rcases mul_eq_zero.mp h0 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · have := congrArg re h1; simp at this
        · have := congrArg re h2; simp at this
      · have := congrArg re h3; simp at this) ?_
    filter_upwards with ξ
    rw [hF_eq ξ, norm_div, Complex.norm_ofNat, norm_mul, norm_mul]
    have hn1 : 1 ≤ ‖(2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖ := by
      have hre := abs_re_le_norm ((2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)
      simp only [add_re, Complex.re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero] at hre
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hre; linarith
    have hpi_sq : ξ ^ 2 ≤ (2 * π * ξ) * (2 * π * ξ) := by
      have : (2 * π) ^ 2 ≥ 1 := by nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg ξ]
    have hn2 : Real.sqrt (1 + ξ ^ 2) ≤ ‖(3 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖ := by
      rw [Real.sqrt_le_left (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, Complex.re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero, add_im, Complex.im_ofNat, mul_im, zero_add]
      linarith
    have hn3 : Real.sqrt (1 + ξ ^ 2) ≤ ‖(4 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖ := by
      rw [Real.sqrt_le_left (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, Complex.re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero, add_im, Complex.im_ofNat, mul_im, zero_add]
      linarith
    have hprod : 1 + ξ ^ 2 ≤ ‖(2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖ *
        ‖(3 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖ * ‖(4 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖ := by
      have hsq : Real.sqrt (1 + ξ ^ 2) * Real.sqrt (1 + ξ ^ 2) = 1 + ξ ^ 2 :=
        Real.mul_self_sqrt (by positivity)
      calc 1 + ξ ^ 2 = 1 * (Real.sqrt (1 + ξ ^ 2) * Real.sqrt (1 + ξ ^ 2)) := by rw [hsq, one_mul]
        _ ≤ ‖(2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖ *
            (‖(3 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖ * ‖(4 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖) := by
              gcongr
        _ = _ := by ring
    have hprod_pos : 0 < ‖(2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖ *
        ‖(3 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖ * ‖(4 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖ :=
      lt_of_lt_of_le (by positivity) hprod
    rw [div_le_iff₀ hprod_pos]
    have h1 : 2 * (1 + ξ ^ 2)⁻¹ * (1 + ξ ^ 2) = 2 := by field_simp [show (1 : ℝ) + ξ ^ 2 ≠ 0 by positivity]
    calc (2 : ℝ) = 2 * (1 + ξ ^ 2)⁻¹ * (1 + ξ ^ 2) := h1.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
  have hinv := congrFun (hh_cont.fourierInv_fourier_eq hh_int hF_int) (Real.log y)
  rw [Real.fourierInv_eq'] at hinv
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, hF_eq] at hinv
  have hcov : ∫ ξ : ℝ, Complex.exp (((2 * π * (Real.log y * ξ) : ℝ) : ℂ) * I) *
        (2 / (((2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) * ((3 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) *
          ((4 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I))) =
      ((1 / (π : ℂ)) * ∫ v : ℝ, Complex.exp ((Real.log y : ℂ) * ((v : ℂ) * I)) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I))) := by
    have hsub := Measure.integral_comp_mul_left (g := fun v : ℝ =>
      Complex.exp ((Real.log y : ℂ) * ((v : ℂ) * I)) *
        (2 / (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I)))) (2 * π)
    rw [abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * π))] at hsub
    have heq_fn : (fun ξ : ℝ => Complex.exp (((2 * π * (Real.log y * ξ) : ℝ) : ℂ) * I) *
        (2 / (((2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) * ((3 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) *
          ((4 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)))) =
        fun ξ : ℝ => Complex.exp ((Real.log y : ℂ) * (((2 * π * ξ : ℝ) : ℂ) * I)) *
          (2 / (((2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) * ((3 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) *
            ((4 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I))) := by
      ext ξ; congr 2; push_cast; ring
    rw [heq_fn, hsub, Complex.real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat]
    have hpull : ∫ v : ℝ, Complex.exp ((Real.log y : ℂ) * ((v : ℂ) * I)) *
        (2 / (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I))) =
        (2 : ℂ) * ∫ v : ℝ, Complex.exp ((Real.log y : ℂ) * ((v : ℂ) * I)) /
          (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I)) := by
      rw [← integral_const_mul]; congr 1 with v; ring
    rw [hpull, ← mul_assoc]
    congr 1
    have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
    field_simp [hpi0]
  rw [hcov] at hinv
  have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hmul_y : ∀ v : ℝ, (y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) =
      (y : ℂ) ^ (2 : ℂ) * Complex.exp ((Real.log y : ℂ) * ((v : ℂ) * I)) := fun v => by
    rw [cpow_add _ _ hyc]
    congr 1
    rw [cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hy.le]
  have hlhs : (1 / (π : ℂ)) * ∫ v : ℝ, ((y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I)) /
      (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I)) =
      (y : ℂ) ^ (2 : ℂ) * h (Real.log y) := by
    rw [← hinv, ← mul_assoc, mul_comm ((y : ℂ) ^ (2 : ℂ)) (1 / (π : ℂ)), mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only; rw [hmul_y v]; ring
  rw [hlhs]
  by_cases hy1 : 1 ≤ y
  · rw [if_pos hy1]
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    dsimp [h]; rw [if_pos hlog_nn]
    have h1 : Complex.exp (-(Real.log y : ℂ)) = ((y⁻¹ : ℝ) : ℂ) := by
      rw [← ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hy]
    have h2 : (y : ℂ) ^ (2 : ℂ) * Complex.exp (-2 * (Real.log y : ℂ)) = 1 := by
      rw [cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hy.le, ← Complex.exp_add]
      have : (Real.log y : ℂ) * 2 + -2 * (Real.log y : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [← mul_assoc, h2, one_mul, h1]; push_cast; ring
  · rw [if_neg hy1]
    have hlog_neg : ¬ (0 ≤ Real.log y) := by
      rw [not_le]; exact Real.log_neg hy (not_le.mp hy1)
    dsimp [h]; rw [if_neg hlog_neg, mul_zero]

lemma integral_inv_add_I_mul_symm {a T : ℝ} (ha : a ≠ 0) :
    ∫ v in (-T)..T, ((a : ℂ) + (v : ℂ) * I)⁻¹ = ((2 * Real.arctan (T / a) : ℝ) : ℂ) := by
  have hsplit : ∀ v : ℝ, ((a : ℂ) + (v : ℂ) * I)⁻¹ =
      ((a / (a ^ 2 + v ^ 2) : ℝ) : ℂ) - ((v / (a ^ 2 + v ^ 2) : ℝ) : ℂ) * I := fun v => by
    have hden : (a : ℂ) ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by
      have : (a : ℝ) ^ 2 + v ^ 2 > 0 := by positivity
      exact_mod_cast this.ne'
    push_cast
    have hmul : ((a : ℂ) + (v : ℂ) * I) *
        ((a : ℂ) / ((a : ℂ) ^ 2 + (v : ℂ) ^ 2) - (v : ℂ) / ((a : ℂ) ^ 2 + (v : ℂ) ^ 2) * I) = 1 := by
      have hI2 : (I : ℂ) * I = -1 := I_mul_I
      field_simp [hden]; linear_combination -(v : ℂ) ^ 2 * hI2
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  simp_rw [hsplit]
  have hc1 : Continuous (fun v : ℝ => ((a / (a ^ 2 + v ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun v => by positivity)
  have hc2 : Continuous (fun v : ℝ => ((v / (a ^ 2 + v ^ 2) : ℝ) : ℂ) * I) :=
    (Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) fun v => by positivity)).mul continuous_const
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hodd : ∫ v in (-T)..T, ((v / (a ^ 2 + v ^ 2) : ℝ) : ℂ) * I = 0 := by
    have h1 := intervalIntegral.integral_comp_neg (f := fun v : ℝ => ((v / (a ^ 2 + v ^ 2) : ℝ) : ℂ) * I) (a := -T) (b := T)
    rw [neg_neg] at h1
    have h2 : ∫ v in (-T)..T, ((-v / (a ^ 2 + (-v) ^ 2) : ℝ) : ℂ) * I =
        -(∫ v in (-T)..T, ((v / (a ^ 2 + v ^ 2) : ℝ) : ℂ) * I) := by
      rw [← intervalIntegral.integral_neg]; congr 1 with v; push_cast; ring
    rw [h2] at h1
    have h4 : (2 : ℂ) * (∫ v in (-T)..T, ((v / (a ^ 2 + v ^ 2) : ℝ) : ℂ) * I) = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h4).resolve_left two_ne_zero
  rw [hodd, sub_zero, intervalIntegral.integral_ofReal]
  congr 1
  have hderiv : ∀ v ∈ uIcc (-T) T, HasDerivAt (fun x : ℝ => Real.arctan (x / a)) (a / (a ^ 2 + v ^ 2)) v := fun v _ => by
    have h := (Real.hasDerivAt_arctan (v / a)).comp v ((hasDerivAt_id v).div_const a)
    exact h.congr_deriv (by field_simp [ha])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.div (by fun_prop) fun v => by positivity).intervalIntegrable _ _)
  rw [hftc, neg_div, Real.arctan_neg]; ring

lemma integrable_inv_triple {c : ℝ} (hc0 : c ≠ 0) (hc1 : c + 1 ≠ 0) (hc2 : c + 2 ≠ 0) :
    Integrable (fun v : ℝ => (1 : ℂ) /
      (((c : ℂ) + (v : ℂ) * I) * (((c + 1 : ℝ) : ℂ) + (v : ℂ) * I) * (((c + 2 : ℝ) : ℂ) + (v : ℂ) * I))) := by
  set m : ℝ := min (|c|) (min (|c + 1|) (|c + 2|))
  have hm : 0 < m := lt_min (abs_pos.mpr hc0) (lt_min (abs_pos.mpr hc1) (abs_pos.mpr hc2))
  have hdom : Integrable (fun v : ℝ => (m⁻¹ * (m ^ 2)⁻¹) * (1 + (v / m) ^ 2)⁻¹) := by
    have h1 : Integrable (fun v : ℝ => (1 + (v / m) ^ 2)⁻¹) := by
      simpa [div_eq_mul_inv] using (integrable_inv_one_add_sq.comp_mul_right' (inv_ne_zero hm.ne'))
    exact h1.const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable ?_) ?_
  · refine continuous_const.div (by fun_prop) fun v h0 => ?_
    rcases mul_eq_zero.mp h0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hc0 (by have := congrArg re h1; simpa using this)
      · exact hc1 (by have := congrArg re h2; simpa using this)
    · exact hc2 (by have := congrArg re h3; simpa using this)
  · filter_upwards with v
    rw [norm_div, norm_one, norm_mul, norm_mul]
    have hlo : ∀ r : ℝ, m ≤ |r| → Real.sqrt (m ^ 2 + v ^ 2) ≤ ‖(r : ℂ) + (v : ℂ) * I‖ := fun r hr => by
      rw [Real.sqrt_le_left (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, add_im, mul_im, zero_add]
      have hsq : m ^ 2 ≤ r ^ 2 := by nlinarith [sq_abs r, hr]
      nlinarith
    have h1 : m ≤ ‖(c : ℂ) + (v : ℂ) * I‖ :=
      (min_le_left _ _).trans (by simpa using abs_re_le_norm ((c : ℂ) + (v : ℂ) * I))
    have h2 : Real.sqrt (m ^ 2 + v ^ 2) ≤ ‖((c + 1 : ℝ) : ℂ) + (v : ℂ) * I‖ :=
      hlo (c + 1) ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : Real.sqrt (m ^ 2 + v ^ 2) ≤ ‖((c + 2 : ℝ) : ℂ) + (v : ℂ) * I‖ :=
      hlo (c + 2) ((min_le_right _ _).trans (min_le_right _ _))
    have hprod : m * (m ^ 2 + v ^ 2) ≤ ‖(c : ℂ) + (v : ℂ) * I‖ *
        ‖((c + 1 : ℝ) : ℂ) + (v : ℂ) * I‖ * ‖((c + 2 : ℝ) : ℂ) + (v : ℂ) * I‖ := by
      have hsq : Real.sqrt (m ^ 2 + v ^ 2) * Real.sqrt (m ^ 2 + v ^ 2) = m ^ 2 + v ^ 2 :=
        Real.mul_self_sqrt (by positivity)
      calc m * (m ^ 2 + v ^ 2) = m * (Real.sqrt (m ^ 2 + v ^ 2) * Real.sqrt (m ^ 2 + v ^ 2)) := by rw [hsq]
        _ ≤ ‖(c : ℂ) + (v : ℂ) * I‖ * (‖((c + 1 : ℝ) : ℂ) + (v : ℂ) * I‖ * ‖((c + 2 : ℝ) : ℂ) + (v : ℂ) * I‖) := by gcongr
        _ = _ := by ring
    have heq : (m⁻¹ * (m ^ 2)⁻¹) * (1 + (v / m) ^ 2)⁻¹ = (m * (m ^ 2 + v ^ 2))⁻¹ := by
      field_simp [hm.ne', show (m ^ 2 + v ^ 2 : ℝ) ≠ 0 by positivity]
    rw [heq, one_div]
    exact inv_anti₀ (by positivity) hprod

lemma integral_inv_triple_line {c : ℝ} (hc0 : c ≠ 0) (hc1 : c + 1 ≠ 0) (hc2 : c + 2 ≠ 0) :
    ∫ v : ℝ, (1 : ℂ) / (((c : ℂ) + (v : ℂ) * I) * (((c + 1 : ℝ) : ℂ) + (v : ℂ) * I) * (((c + 2 : ℝ) : ℂ) + (v : ℂ) * I)) =
      (if 0 < c then (π / 2 : ℂ) else -(π / 2 : ℂ)) -
      (if 0 < c + 1 then (π : ℂ) else -(π : ℂ)) +
      (if 0 < c + 2 then (π / 2 : ℂ) else -(π / 2 : ℂ)) := by
  let f : ℝ → ℂ := fun v => (1 : ℂ) /
    (((c : ℂ) + (v : ℂ) * I) * (((c + 1 : ℝ) : ℂ) + (v : ℂ) * I) * (((c + 2 : ℝ) : ℂ) + (v : ℂ) * I))
  have hf_int : Integrable f := integrable_inv_triple hc0 hc1 hc2
  have hlim1 : Tendsto (fun T : ℝ => ∫ v in (-T)..T, f v) atTop (𝓝 (∫ v : ℝ, f v)) :=
    intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
  have hpf : ∀ v : ℝ, f v = (1 / 2 : ℂ) * ((c : ℂ) + (v : ℂ) * I)⁻¹ -
      (((c + 1 : ℝ) : ℂ) + (v : ℂ) * I)⁻¹ + (1 / 2 : ℂ) * (((c + 2 : ℝ) : ℂ) + (v : ℂ) * I)⁻¹ := fun v => by
    dsimp [f]
    have h0 : (c : ℂ) + (v : ℂ) * I ≠ 0 := fun h => hc0 (by have := congrArg re h; simpa using this)
    have h1 : (c : ℂ) + 1 + (v : ℂ) * I ≠ 0 := fun h => hc1 (by have := congrArg re h; simpa using this)
    have h2 : (c : ℂ) + 2 + (v : ℂ) * I ≠ 0 := fun h => hc2 (by have := congrArg re h; simpa using this)
    push_cast; field_simp [h0, h1, h2]; ring
  have heval : ∀ T : ℝ, ∫ v in (-T)..T, f v =
      ((Real.arctan (T / c) - 2 * Real.arctan (T / (c + 1)) + Real.arctan (T / (c + 2)) : ℝ) : ℂ) := fun T => by
    simp_rw [hpf]
    have hci : ∀ a : ℝ, a ≠ 0 → IntervalIntegrable (fun v : ℝ => ((a : ℂ) + (v : ℂ) * I)⁻¹) volume (-T) T := fun a ha =>
      (Continuous.inv₀ (by fun_prop) fun v h => ha (by have := congrArg re h; simpa using this)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((hci c hc0).const_mul _ |>.sub (hci (c + 1) hc1)) ((hci (c + 2) hc2).const_mul _),
      intervalIntegral.integral_sub ((hci c hc0).const_mul _) (hci (c + 1) hc1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_inv_add_I_mul_symm hc0, integral_inv_add_I_mul_symm hc1, integral_inv_add_I_mul_symm hc2]
    push_cast; ring
  have harctan_lim : ∀ a : ℝ, a ≠ 0 → Tendsto (fun T : ℝ => ((Real.arctan (T / a) : ℝ) : ℂ)) atTop
      (𝓝 (if 0 < a then (π / 2 : ℂ) else -(π / 2 : ℂ))) := fun a ha => by
    by_cases hap : 0 < a
    · rw [if_pos hap]
      have h1 : Tendsto (fun T : ℝ => Real.arctan (T / a)) atTop (𝓝 (π / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hap)
      have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
      rw [ofReal_div, ofReal_ofNat] at h2
      exact h2
    · rw [if_neg hap]
      have han : a < 0 := lt_of_le_of_ne (not_lt.mp hap) ha
      have h1 : Tendsto (fun T : ℝ => Real.arctan (T / a)) atTop (𝓝 (-(π / 2))) :=
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
          (by simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const_of_neg (inv_lt_zero.mpr han))
      have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
      rw [ofReal_neg, ofReal_div, ofReal_ofNat] at h2
      exact h2
  have hlim2 : Tendsto (fun T : ℝ => ∫ v in (-T)..T, f v) atTop
      (𝓝 ((if 0 < c then (π / 2 : ℂ) else -(π / 2 : ℂ)) -
        (if 0 < c + 1 then (π : ℂ) else -(π : ℂ)) +
        (if 0 < c + 2 then (π / 2 : ℂ) else -(π / 2 : ℂ)))) := by
    simp_rw [heval]
    have h1 := harctan_lim c hc0
    have h2 := (harctan_lim (c + 1) hc1).const_mul (2 : ℂ)
    have h3 := harctan_lim (c + 2) hc2
    have hcomb := (h1.sub h2).add h3
    have hsimp : (2 : ℂ) * (if 0 < c + 1 then (π / 2 : ℂ) else -(π / 2 : ℂ)) =
        if 0 < c + 1 then (π : ℂ) else -(π : ℂ) := by split_ifs <;> ring
    rw [hsimp] at hcomb
    exact hcomb.congr fun T => by push_cast; ring
  exact tendsto_nhds_unique hlim1 hlim2

noncomputable def rieszMoebiusSum (δ : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
    (n : ℂ) ^ (-(s + (2 * δ : ℂ))) * ((1 - (n : ℝ) / (N : ℝ)) ^ 2 : ℝ)

lemma invZeta_eq_tsum_moebius {s : ℂ} (hs : 1 < s.re) :
    invZeta s = ∑' n : ℕ, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-s) := by
  have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hs; linarith
  rw [invZeta_of_ne_one hs1]
  have hprod := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hprod
  have hinv : (riemannZeta s)⁻¹ = LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s :=
    inv_eq_of_mul_eq_one_right hprod
  rw [hinv, LSeries]
  congr 1 with n
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · simp [LSeries.term, hn, cpow_neg, div_eq_mul_inv]

set_option maxHeartbeats 400000 in
lemma rieszMoebiusSum_error_bound (hRH : RiemannHypothesis) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16) :
    ∃ C > 0, ∀ (N : ℕ), 2 ≤ N → ∀ (s : ℂ), 1 / 2 ≤ s.re →
      ‖rieszMoebiusSum δ N s - invZeta (s + (2 * δ : ℂ))‖ ≤
        C * (N : ℝ) ^ (-δ) * (|s.im| + 2) ^ (1 / 8 : ℝ) := by
  obtain ⟨C_inv, hC_inv_pos, hC_inv⟩ := norm_invZeta_le_of_re_ge hRH hδ0 (by linarith)
  have hK_int : Integrable (fun v : ℝ => (|v| + 2) ^ (1 / 8 : ℝ) /
      ‖(((-δ : ℝ) : ℂ) + (v : ℂ) * I) * (((1 - δ : ℝ) : ℂ) + (v : ℂ) * I) *
        (((2 - δ : ℝ) : ℂ) + (v : ℂ) * I)‖) := by
    have hdom : Integrable (fun v : ℝ => (4 * δ⁻¹) * (1 + v ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    refine hdom.mono' (Continuous.aestronglyMeasurable ?_) ?_
    · refine (Continuous.rpow_const (continuous_abs.add continuous_const) (fun v => Or.inl (by dsimp; linarith [abs_nonneg v]))).div
        (by fun_prop) fun v h0 => ?_
      rw [norm_eq_zero] at h0
      rcases mul_eq_zero.mp h0 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · have := congrArg re h1; simp at this; linarith
        · have := congrArg re h2; simp at this; linarith
      · have := congrArg re h3; simp at this; linarith
    · filter_upwards with v
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_mul]
      have h1 : δ * Real.sqrt (1 + v ^ 2) ≤ ‖(((-δ : ℝ) : ℂ) + (v : ℂ) * I)‖ := by
        have heq : δ * Real.sqrt (1 + v ^ 2) = Real.sqrt (δ ^ 2 * (1 + v ^ 2)) := by
          rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ0.le]
        rw [heq, Real.sqrt_le_left (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
          add_zero, add_im, mul_im, zero_add]
        have hd1 : δ ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg v]
      have h2 : (1 / 2 : ℝ) * Real.sqrt (1 + v ^ 2) ≤ ‖(((1 - δ : ℝ) : ℂ) + (v : ℂ) * I)‖ := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num, ← Real.sqrt_mul (by norm_num),
          Real.sqrt_le_left (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
          add_zero, add_im, mul_im, zero_add]
        nlinarith [sq_nonneg v]
      have h3 : Real.sqrt (1 + v ^ 2) ≤ ‖(((2 - δ : ℝ) : ℂ) + (v : ℂ) * I)‖ := by
        rw [Real.sqrt_le_left (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
          add_zero, add_im, mul_im, zero_add]
        nlinarith [sq_nonneg v]
      have hnum : (|v| + 2) ^ (1 / 8 : ℝ) ≤ 2 * Real.sqrt (1 + v ^ 2) := by
        have hbase : |v| + 2 ≤ 4 * Real.sqrt (1 + v ^ 2) := by
          have hsq : (|v| + 2) ^ 2 ≤ 16 * (1 + v ^ 2) := by nlinarith [sq_abs v, abs_nonneg v]
          calc |v| + 2 = Real.sqrt ((|v| + 2) ^ 2) := (Real.sqrt_sq (by linarith [abs_nonneg v])).symm
            _ ≤ Real.sqrt (16 * (1 + v ^ 2)) := Real.sqrt_le_sqrt hsq
            _ = 4 * Real.sqrt (1 + v ^ 2) := by rw [Real.sqrt_mul (by norm_num)]; norm_num
        have hsq1 : 1 ≤ Real.sqrt (1 + v ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg v]
        calc (|v| + 2) ^ (1 / 8 : ℝ) ≤ (4 * Real.sqrt (1 + v ^ 2)) ^ (1 / 8 : ℝ) :=
              Real.rpow_le_rpow (by linarith [abs_nonneg v]) hbase (by norm_num)
          _ = 4 ^ (1 / 8 : ℝ) * (Real.sqrt (1 + v ^ 2)) ^ (1 / 8 : ℝ) :=
              Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)
          _ ≤ 2 * Real.sqrt (1 + v ^ 2) := by
              have h4 : (4 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
                calc (4 : ℝ) ^ (1 / 8 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
              have hp : (Real.sqrt (1 + v ^ 2)) ^ (1 / 8 : ℝ) ≤ Real.sqrt (1 + v ^ 2) := by
                calc (Real.sqrt (1 + v ^ 2)) ^ (1 / 8 : ℝ) ≤ (Real.sqrt (1 + v ^ 2)) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hsq1 (by norm_num)
                  _ = Real.sqrt (1 + v ^ 2) := Real.rpow_one _
              exact mul_le_mul h4 hp (by positivity) (by norm_num)
      have hden : (δ / 2) * (1 + v ^ 2) * Real.sqrt (1 + v ^ 2) ≤
          ‖(((-δ : ℝ) : ℂ) + (v : ℂ) * I)‖ * ‖(((1 - δ : ℝ) : ℂ) + (v : ℂ) * I)‖ *
            ‖(((2 - δ : ℝ) : ℂ) + (v : ℂ) * I)‖ := by
        have hsq : Real.sqrt (1 + v ^ 2) * Real.sqrt (1 + v ^ 2) = 1 + v ^ 2 :=
          Real.mul_self_sqrt (by positivity)
        calc (δ / 2) * (1 + v ^ 2) * Real.sqrt (1 + v ^ 2)
            = (δ * Real.sqrt (1 + v ^ 2)) * ((1 / 2 : ℝ) * Real.sqrt (1 + v ^ 2)) * Real.sqrt (1 + v ^ 2) := by
                calc (δ / 2) * (1 + v ^ 2) * Real.sqrt (1 + v ^ 2)
                    = (δ / 2) * (Real.sqrt (1 + v ^ 2) * Real.sqrt (1 + v ^ 2)) * Real.sqrt (1 + v ^ 2) := by rw [hsq]
                  _ = _ := by ring
          _ ≤ _ := by gcongr
      have hden_pos : 0 < (δ / 2) * (1 + v ^ 2) * Real.sqrt (1 + v ^ 2) := by positivity
      calc (|v| + 2) ^ (1 / 8 : ℝ) /
            (‖(((-δ : ℝ) : ℂ) + (v : ℂ) * I)‖ * ‖(((1 - δ : ℝ) : ℂ) + (v : ℂ) * I)‖ *
              ‖(((2 - δ : ℝ) : ℂ) + (v : ℂ) * I)‖)
          ≤ (2 * Real.sqrt (1 + v ^ 2)) / ((δ / 2) * (1 + v ^ 2) * Real.sqrt (1 + v ^ 2)) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
        _ = 4 * δ⁻¹ * (1 + v ^ 2)⁻¹ := by
            have hsr : Real.sqrt (1 + v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have h1v : (1 : ℝ) + v ^ 2 ≠ 0 := by positivity
            field_simp [hδ0.ne', hsr, h1v]; ring
  set I_K : ℝ := ∫ v : ℝ, (|v| + 2) ^ (1 / 8 : ℝ) /
    ‖(((-δ : ℝ) : ℂ) + (v : ℂ) * I) * (((1 - δ : ℝ) : ℂ) + (v : ℂ) * I) *
      (((2 - δ : ℝ) : ℂ) + (v : ℂ) * I)‖
  have hI_K_nn : 0 ≤ I_K := integral_nonneg fun _ => by positivity
  refine ⟨C_inv * (I_K + 1) / π, by positivity, fun N hN s hs => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hline2 : rieszMoebiusSum δ N s =
      (1 / (π : ℂ)) * ∫ v : ℝ, invZeta (s + (2 * δ : ℂ) + ((2 : ℂ) + (v : ℂ) * I)) *
        ((N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I)) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I)) := by
    let term : ℕ → ℝ → ℂ := fun n v =>
      (((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(s + (2 * δ : ℂ) + ((2 : ℂ) + (v : ℂ) * I)))) *
        ((N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I)) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I))
    have hsum_v : ∀ v : ℝ, invZeta (s + (2 * δ : ℂ) + ((2 : ℂ) + (v : ℂ) * I)) *
        ((N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I)) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I)) =
        ∑' n : ℕ, term n v := fun v => by
      rw [invZeta_eq_tsum_moebius (by simp; linarith), ← tsum_mul_right, ← tsum_div_const]
    simp_rw [hsum_v]
    have htri_int : Integrable (fun v : ℝ => (1 : ℝ) /
        ‖((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I)‖) := by
      have h := (integrable_inv_triple (c := (2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).norm
      refine h.congr (Eventually.of_forall fun v => ?_)
      simp only [norm_div, norm_one]; push_cast; ring_nf
    have hterm_meas : ∀ n : ℕ, AEStronglyMeasurable (term n) volume := fun n => by
      by_cases hn : n = 0
      · have : term n = 0 := by ext v; simp [term, hn]
        rw [this]; exact aestronglyMeasurable_const
      · refine Continuous.aestronglyMeasurable ?_
        have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        refine (((continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hnc))).mul
          (Continuous.const_cpow (by fun_prop) (Or.inl hNc))).div (by fun_prop) fun v h0 => ?_)
        rcases mul_eq_zero.mp h0 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · have := congrArg re h1; simp at this
          · have := congrArg re h2; simp at this
        · have := congrArg re h3; simp at this
    have hterm_norm : ∀ n : ℕ, ∀ v : ℝ, ‖term n v‖ ≤
        ((n : ℝ) ^ (-(2 : ℝ))) * ((N : ℝ) ^ (2 : ℝ)) *
          ((1 : ℝ) / ‖((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I)‖) := fun n v => by
      by_cases hn : n = 0
      · simp [term, hn]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        dsimp [term]
        rw [norm_div, norm_mul, norm_mul, Complex.norm_intCast,
          show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
          norm_cpow_eq_rpow_re_of_pos hn_pos,
          show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl,
          norm_cpow_eq_rpow_re_of_pos hN_pos]
        have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        have hre_n : (-(s + (2 * δ : ℂ) + ((2 : ℂ) + (v : ℂ) * I))).re ≤ -2 := by
          simp; linarith
        have hpow_n : (n : ℝ) ^ (-(s + (2 * δ : ℂ) + ((2 : ℂ) + (v : ℂ) * I))).re ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hre_n
        have hre_N : ((2 : ℂ) + (v : ℂ) * I).re = 2 := by simp
        rw [hre_N, div_eq_mul_inv, one_div]
        have h1 : |(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ) ^ (-(s + (2 * δ : ℂ) + ((2 : ℂ) + (v : ℂ) * I))).re ≤
            1 * (n : ℝ) ^ (-(2 : ℝ)) := mul_le_mul hmu hpow_n (Real.rpow_nonneg hn_pos.le _) zero_le_one
        rw [one_mul] at h1
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
    have hterm_int : ∀ n : ℕ, Integrable (term n) := fun n =>
      (htri_int.const_mul _).mono' (hterm_meas n) (Eventually.of_forall (hterm_norm n))
    have htsum_ne : (∑' n : ℕ, ∫⁻ v : ℝ, ‖term n v‖ₑ) ≠ ⊤ := by
      have hsumm : Summable (fun n : ℕ => ∫ v : ℝ, ‖term n v‖) := by
        refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
          (fun n => (integral_mono (hterm_int n).norm (htri_int.const_mul _) (hterm_norm n)).trans_eq
            (by rw [integral_const_mul])) ?_
        have h2 : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := by simp
        simpa [mul_assoc] using (h2.mul_right ((N : ℝ) ^ (2 : ℝ) * ∫ v : ℝ, _))
      have hof : ∀ n : ℕ, ∫⁻ v : ℝ, ‖term n v‖ₑ = ENNReal.ofReal (∫ v : ℝ, ‖term n v‖) := fun n =>
        (ofReal_integral_norm_eq_lintegral_enorm (hterm_int n)).symm
      simp_rw [hof, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsumm]
      exact ENNReal.ofReal_ne_top
    rw [integral_tsum hterm_meas htsum_ne, ← tsum_mul_left]
    have heval_n : ∀ n : ℕ, (1 / (π : ℂ)) * ∫ v : ℝ, term n v =
        if 1 ≤ n ∧ n ≤ N then
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(s + (2 * δ : ℂ))) *
            ((1 - (n : ℝ) / (N : ℝ)) ^ 2 : ℝ)
        else 0 := fun n => by
      by_cases hn0 : n = 0
      · simp [term, hn0]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrew_n : ∀ v : ℝ, term n v =
            (((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(s + (2 * δ : ℂ)))) *
              ((((N : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) /
                (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I))) := fun v => by
          dsimp [term]
          have hdiv_pow : (((N : ℝ) / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) =
              (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) * (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) := by
            rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hN_pos hn_pos).ne'),
              cpow_def_of_ne_zero hNc, cpow_def_of_ne_zero hnc, ← Complex.exp_add,
              ← Complex.ofReal_log (div_pos hN_pos hn_pos).le, Real.log_div hN_pos.ne' hn_pos.ne',
              ofReal_sub, Complex.ofReal_log hN_pos.le,
              show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl,
              show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
              ← Complex.ofReal_log hn_pos.le]
            congr 1; ring
          have hadd_pow : (n : ℂ) ^ (-(s + (2 * δ : ℂ) + ((2 : ℂ) + (v : ℂ) * I))) =
              (n : ℂ) ^ (-(s + (2 * δ : ℂ))) * (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) := by
            rw [← cpow_add _ _ hnc]; congr 1; ring
          rw [hdiv_pow, hadd_pow]; ring
        simp_rw [hrew_n, integral_const_mul]
        rw [← mul_assoc, mul_comm (1 / (π : ℂ)), mul_assoc, riesz2_perron_kernel (div_pos hN_pos hn_pos)]
        have hiff : (1 : ℝ) ≤ (N : ℝ) / (n : ℝ) ↔ 1 ≤ n ∧ n ≤ N := by
          rw [one_le_div hn_pos]
          exact ⟨fun h => ⟨Nat.one_le_iff_ne_zero.mpr hn0, by exact_mod_cast h⟩, fun h => by exact_mod_cast h.2⟩
        by_cases hcond : 1 ≤ n ∧ n ≤ N
        · rw [if_pos (hiff.mpr hcond), if_pos hcond, inv_div]
        · rw [if_neg (mt hiff.mp hcond), if_neg hcond, mul_zero]
    simp_rw [heval_n]
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => by
      rw [Finset.mem_Icc] at hn; exact if_neg hn)]
    exact (Finset.sum_congr rfl fun n hn => by rw [if_pos (Finset.mem_Icc.mp hn)]).symm
  let h : ℂ → ℂ := fun z => invZeta (s + (2 * δ : ℂ) + z) * (N : ℂ) ^ z
  let G : ℂ → ℂ := fun z => dslope h 0 z / ((z + 1) * (z + 2))
  have hh_diff : DifferentiableOn ℂ h {z : ℂ | -δ - δ / 2 < z.re} := fun z hz => by
    have hre : 1 / 2 < (s + (2 * δ : ℂ) + z).re := by simp; linarith [hz.out]
    have hd1 : DifferentiableAt ℂ (fun w => invZeta (s + (2 * δ : ℂ) + w)) z :=
      ((differentiableOn_invZeta hRH).differentiableAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds hre)).comp z (differentiableAt_id.const_add _)
    have hd2 : DifferentiableAt ℂ (fun w => (N : ℂ) ^ w) z :=
      differentiableAt_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    exact (hd1.mul hd2).differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | -δ - δ / 2 < z.re} := by
    have hopen : IsOpen {z : ℂ | -δ - δ / 2 < z.re} := isOpen_lt continuous_const continuous_re
    have hd_sl : DifferentiableOn ℂ (dslope h 0) {z : ℂ | -δ - δ / 2 < z.re} :=
      (Complex.differentiableOn_dslope (hopen.mem_nhds (by change -δ - δ / 2 < (0 : ℂ).re; simp; linarith))).mpr hh_diff
    intro z hz
    have h1 : z + 1 ≠ 0 := fun h0 => by have := congrArg re h0; simp at this; linarith [hz.out]
    have h2 : z + 2 ≠ 0 := fun h0 => by have := congrArg re h0; simp at this; linarith [hz.out]
    exact ((hd_sl z hz).div ((differentiableWithinAt_id.add_const 1).mul (differentiableWithinAt_id.add_const 2))
      (mul_ne_zero h1 h2))
  have hG_eq : ∀ z : ℂ, z ≠ 0 → G z = (h z - h 0) / (z * (z + 1) * (z + 2)) := fun z hz => by
    dsimp [G]; rw [dslope_of_ne h hz, slope_def_field, sub_zero, div_div, mul_assoc]
  have hG_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ (x y : ℝ), -δ ≤ x → x ≤ 2 → 2 ≤ |y| →
      ‖G ((x : ℂ) + (y : ℂ) * I)‖ ≤ M * (|y| + 2) ^ (-(2 : ℝ)) := by
    set M₀ : ℝ := (C_inv * ((|s.im| + 2) ^ (1 / 8 : ℝ)) * (N : ℝ) ^ (2 : ℝ) + ‖h 0‖) * 8
    refine ⟨M₀, by positivity, fun x y hx1 hx2 hy => ?_⟩
    have hne0 : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 => by
      have := congrArg im h0; simp at this; rw [this, abs_zero] at hy; linarith
    rw [hG_eq _ hne0, norm_div, norm_mul, norm_mul]
    have hre_s : 1 / 2 + δ ≤ (s + (2 * δ : ℂ) + ((x : ℂ) + (y : ℂ) * I)).re := by simp; linarith
    have hinv := hC_inv (s + (2 * δ : ℂ) + ((x : ℂ) + (y : ℂ) * I)) hre_s
    have him_eq : (s + (2 * δ : ℂ) + ((x : ℂ) + (y : ℂ) * I)).im = s.im + y := by simp
    rw [him_eq] at hinv
    have hsub_add : (|s.im + y| + 2) ^ (1 / 8 : ℝ) ≤ (|s.im| + 2) ^ (1 / 8 : ℝ) * (|y| + 2) ^ (1 / 8 : ℝ) := by
      rw [← Real.mul_rpow (by linarith [abs_nonneg s.im]) (by linarith [abs_nonneg y])]
      refine Real.rpow_le_rpow (by linarith [abs_nonneg (s.im + y)]) ?_ (by norm_num)
      have := abs_add_le s.im y
      nlinarith [abs_nonneg s.im, abs_nonneg y]
    have hNpow : ‖(N : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)‖ ≤ (N : ℝ) ^ (2 : ℝ) := by
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl, norm_cpow_eq_rpow_re_of_pos hN_pos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hx2
    have hnum : ‖h ((x : ℂ) + (y : ℂ) * I) - h 0‖ ≤
        (C_inv * (|s.im| + 2) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (2 : ℝ) + ‖h 0‖) * (|y| + 2) ^ (1 / 8 : ℝ) := by
      have h1 : ‖h ((x : ℂ) + (y : ℂ) * I)‖ ≤
          C_inv * (|s.im| + 2) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (2 : ℝ) * (|y| + 2) ^ (1 / 8 : ℝ) := by
        dsimp [h]; rw [norm_mul]
        calc ‖invZeta (s + 2 * ↑δ + (↑x + ↑y * I))‖ * ‖(N : ℂ) ^ (↑x + ↑y * I)‖
            ≤ (C_inv * ((|s.im| + 2) ^ (1 / 8 : ℝ) * (|y| + 2) ^ (1 / 8 : ℝ))) * (N : ℝ) ^ (2 : ℝ) := by
              have hinv' : ‖invZeta (s + 2 * ↑δ + (↑x + ↑y * I))‖ ≤
                  C_inv * ((|s.im| + 2) ^ (1 / 8 : ℝ) * (|y| + 2) ^ (1 / 8 : ℝ)) :=
                hinv.trans (mul_le_mul_of_nonneg_left hsub_add hC_inv_pos.le)
              exact mul_le_mul hinv' hNpow (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hpow1 : 1 ≤ (|y| + 2) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      calc ‖h ((x : ℂ) + (y : ℂ) * I) - h 0‖
          ≤ ‖h ((x : ℂ) + (y : ℂ) * I)‖ + ‖h 0‖ := norm_sub_le _ _
        _ ≤ C_inv * (|s.im| + 2) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (2 : ℝ) * (|y| + 2) ^ (1 / 8 : ℝ) +
            ‖h 0‖ * (|y| + 2) ^ (1 / 8 : ℝ) := add_le_add h1 (le_mul_of_one_le_right (norm_nonneg _) hpow1)
        _ = _ := by ring
    have hden : (1 / 8 : ℝ) * (|y| + 2) ^ (3 : ℝ) ≤
        ‖(x : ℂ) + (y : ℂ) * I‖ * ‖(x : ℂ) + (y : ℂ) * I + 1‖ * ‖(x : ℂ) + (y : ℂ) * I + 2‖ := by
      have hlo : (|y| + 2) / 2 ≤ |y| := by linarith
      have ha : (|y| + 2) / 2 ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := hlo.trans (by simpa using abs_im_le_norm ((x : ℂ) + (y : ℂ) * I))
      have hb : (|y| + 2) / 2 ≤ ‖(x : ℂ) + (y : ℂ) * I + 1‖ := hlo.trans (by simpa using abs_im_le_norm ((x : ℂ) + (y : ℂ) * I + 1))
      have hc : (|y| + 2) / 2 ≤ ‖(x : ℂ) + (y : ℂ) * I + 2‖ := hlo.trans (by simpa using abs_im_le_norm ((x : ℂ) + (y : ℂ) * I + 2))
      have hpow3 : (|y| + 2) ^ (3 : ℝ) = (|y| + 2) * (|y| + 2) * (|y| + 2) := by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
      calc (1 / 8 : ℝ) * (|y| + 2) ^ (3 : ℝ) = ((|y| + 2) / 2) * ((|y| + 2) / 2) * ((|y| + 2) / 2) := by rw [hpow3]; ring
        _ ≤ _ := by gcongr
    have hpow_le : (|y| + 2) ^ (1 / 8 : ℝ) / (|y| + 2) ^ (3 : ℝ) ≤ (|y| + 2) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_sub (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc ‖h ((x : ℂ) + (y : ℂ) * I) - h 0‖ /
          (‖(x : ℂ) + (y : ℂ) * I‖ * ‖(x : ℂ) + (y : ℂ) * I + 1‖ * ‖(x : ℂ) + (y : ℂ) * I + 2‖)
        ≤ ((C_inv * (|s.im| + 2) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (2 : ℝ) + ‖h 0‖) * (|y| + 2) ^ (1 / 8 : ℝ)) /
          ((1 / 8 : ℝ) * (|y| + 2) ^ (3 : ℝ)) := by gcongr
      _ = M₀ * ((|y| + 2) ^ (1 / 8 : ℝ) / (|y| + 2) ^ (3 : ℝ)) := by dsimp [M₀]; ring
      _ ≤ M₀ * (|y| + 2) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  obtain ⟨M, hM_nn, hM⟩ := hG_bound
  have hG_int_line : ∀ x : ℝ, -δ ≤ x → x ≤ 2 → Integrable (fun v : ℝ => G ((x : ℂ) + (v : ℂ) * I)) := fun x hx1 hx2 => by
    have hcont : Continuous (fun v : ℝ => G ((x : ℂ) + (v : ℂ) * I)) := by
      refine ContinuousOn.comp_continuous hG_diff.continuousOn (by fun_prop) fun v => ?_
      change -δ - δ / 2 < ((x : ℂ) + (v : ℂ) * I).re; simp; linarith
    obtain ⟨M_c, hM_c⟩ := isCompact_Icc.bddAbove_image (hcont.norm.continuousOn (s := Icc (-2) 2))
    have hdom : Integrable (fun v : ℝ => (max M (max M_c 0 * 16)) * (1 + v ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with v
    by_cases hv : 2 ≤ |v|
    · calc ‖G ((x : ℂ) + (v : ℂ) * I)‖ ≤ M * (|v| + 2) ^ (-(2 : ℝ)) := hM x v hx1 hx2 hv
        _ ≤ max M (max M_c 0 * 16) * (1 + v ^ 2)⁻¹ := by
            have hinv_le : (|v| + 2) ^ (-(2 : ℝ)) ≤ (1 + v ^ 2)⁻¹ := by
              rw [Real.rpow_neg (by linarith [abs_nonneg v]), Real.rpow_two]
              exact inv_anti₀ (by positivity) (by nlinarith [sq_abs v, abs_nonneg v])
            exact mul_le_mul (le_max_left _ _) hinv_le (by positivity) (by positivity)
    · push Not at hv
      have hleM : ‖G ((x : ℂ) + (v : ℂ) * I)‖ ≤ max M_c 0 :=
        (hM_c ⟨v, abs_le.mp hv.le, rfl⟩).trans (le_max_left _ _)
      have h1v : 1 + v ^ 2 ≤ 16 := by nlinarith [sq_abs v, abs_nonneg v]
      calc ‖G ((x : ℂ) + (v : ℂ) * I)‖ ≤ max M_c 0 := hleM
        _ = (max M_c 0 * 16) * (16 : ℝ)⁻¹ := by ring
        _ ≤ max M (max M_c 0 * 16) * (1 + v ^ 2)⁻¹ :=
            mul_le_mul (le_max_right _ _) (inv_anti₀ (by positivity) h1v) (by norm_num) (by positivity)
  have hshift : ∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I) = ∫ v : ℝ, G (((-δ : ℝ) : ℂ) + (v : ℂ) * I) := by
    have hrect : ∀ T : ℝ, 0 < T →
        (∫ x in (-δ)..(2 : ℝ), G ((x : ℂ) + (-T : ℝ) * I)) -
        (∫ x in (-δ)..(2 : ℝ), G ((x : ℂ) + (T : ℝ) * I)) +
        I * (∫ v in (-T)..T, G ((2 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-T)..T, G (((-δ : ℝ) : ℂ) + (v : ℂ) * I)) = 0 := fun T hT => by
      have hsub : uIcc (-δ) (2 : ℝ) ×ℂ uIcc (-T) T ⊆ {z : ℂ | -δ - δ / 2 < z.re} := fun z hz => by
        change -δ - δ / 2 < z.re
        have h1 := hz.1
        rw [uIcc_of_le (by linarith)] at h1
        linarith [h1.1]
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
        (((-δ : ℝ) : ℂ) + (-T : ℝ) * I) ((2 : ℂ) + (T : ℝ) * I) (hG_diff.mono (by simpa using hsub))
      simpa [smul_eq_mul] using h0
    have hhoriz_tend : ∀ sign : ℝ, |sign| = 1 →
        Tendsto (fun T : ℝ => ∫ x in (-δ)..(2 : ℝ), G ((x : ℂ) + ((sign * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := fun sign hsign => by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun T : ℝ => (2 + δ) * (M * (T + 2) ^ (-(2 : ℝ)))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun T : ℝ => (T + 2) ^ (-(2 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
            (tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        simpa using (h1.const_mul M).const_mul (2 + δ)
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [Filter.Ici_mem_atTop (2 : ℝ)] with T hT
      have hT2 : 2 ≤ T := hT
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := 2)
        (C := M * (T + 2) ^ (-(2 : ℝ))) (fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx
          have hst : |sign * T| = T := by rw [abs_mul, hsign, one_mul, abs_of_pos (by linarith)]
          simpa [hst] using hM x (sign * T) hx.1.le hx.2 (by linarith))
      rw [abs_of_nonneg (by linarith : 0 ≤ (2 : ℝ) - (-δ))] at hle
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hle' : ‖∫ x in (-δ)..(2 : ℝ), G ((x : ℂ) + ((sign * T : ℝ) : ℂ) * I)‖ ≤
          M * (T + 2) ^ (-(2 : ℝ)) * (2 - -δ) := by simpa [ofReal_mul] using hle
      linarith
    have hlim_vert : Tendsto (fun T : ℝ =>
        I * (∫ v in (-T)..T, G ((2 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-T)..T, G (((-δ : ℝ) : ℂ) + (v : ℂ) * I))) atTop
        (𝓝 (I * (∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I)) -
          I * (∫ v : ℝ, G (((-δ : ℝ) : ℂ) + (v : ℂ) * I)))) := by
      have h1 := (intervalIntegral_tendsto_integral (hG_int_line 2 (by linarith) le_rfl)
        tendsto_neg_atTop_atBot tendsto_id).const_mul I
      have h2 := (intervalIntegral_tendsto_integral (hG_int_line (-δ) le_rfl (by linarith))
        tendsto_neg_atTop_atBot tendsto_id).const_mul I
      exact h1.sub h2
    have hlim_zero : Tendsto (fun T : ℝ =>
        I * (∫ v in (-T)..T, G ((2 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-T)..T, G (((-δ : ℝ) : ℂ) + (v : ℂ) * I))) atTop (𝓝 0) := by
      have hsub := (hhoriz_tend 1 (by norm_num)).sub (hhoriz_tend (-1) (by norm_num))
      simp only [one_mul, neg_mul, sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with T hT
      have hr := hrect T hT
      linear_combination -hr
    have hdiff0 := tendsto_nhds_unique hlim_vert hlim_zero
    have hmul0 : I * ((∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I)) - (∫ v : ℝ, G (((-δ : ℝ) : ℂ) + (v : ℂ) * I))) = 0 := by
      linear_combination hdiff0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left I_ne_zero)
  have hh0 : h 0 = invZeta (s + (2 * δ : ℂ)) := by simp [h]
  have hF_int_line : ∀ x : ℝ, -δ ≤ x → x ≤ 2 → x ≠ 0 →
      Integrable (fun v : ℝ => h ((x : ℂ) + (v : ℂ) * I) /
        (((x : ℂ) + (v : ℂ) * I) * (((x : ℂ) + (v : ℂ) * I) + 1) * (((x : ℂ) + (v : ℂ) * I) + 2))) := fun x hx1 hx2 hx0 => by
    have htri := (integrable_inv_triple (c := x) hx0 (by linarith) (by linarith)).const_mul (h 0)
    have hadd := (hG_int_line x hx1 hx2).add htri
    refine hadd.congr (Eventually.of_forall fun v => ?_)
    have hne : (x : ℂ) + (v : ℂ) * I ≠ 0 := fun h0 => hx0 (by have := congrArg re h0; simpa using this)
    dsimp only [Pi.add_apply]
    rw [hG_eq _ hne]
    push_cast; ring
  have hline2_G : (1 / (π : ℂ)) * ∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I) = rieszMoebiusSum δ N s := by
    have htri2 := integral_inv_triple_line (c := (2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simp only [show (0 : ℝ) < 2 by norm_num, show (0 : ℝ) < 2 + 1 by norm_num,
      show (0 : ℝ) < 2 + 2 by norm_num, ↓reduceIte] at htri2
    have htri2_0 : ∫ v : ℝ, (1 : ℂ) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I)) = 0 := by
      have heq : (fun v : ℝ => (1 : ℂ) /
          (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I))) =
          fun v : ℝ => (1 : ℂ) /
            ((((2 : ℝ) : ℂ) + (v : ℂ) * I) * (((2 + 1 : ℝ) : ℂ) + (v : ℂ) * I) * (((2 + 2 : ℝ) : ℂ) + (v : ℂ) * I)) := by
        ext v; push_cast; ring_nf
      rw [heq, htri2]; ring
    have hG2_eq : (fun v : ℝ => G ((2 : ℂ) + (v : ℂ) * I)) =
        fun v : ℝ => h ((2 : ℂ) + (v : ℂ) * I) /
          (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I)) -
          h 0 * ((1 : ℂ) / (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I))) := by
      ext v
      have hne : (2 : ℂ) + (v : ℂ) * I ≠ 0 := fun h0 => by have := congrArg re h0; simp at this
      rw [hG_eq _ hne]; ring
    have hF2_int : Integrable (fun v : ℝ => h ((2 : ℂ) + (v : ℂ) * I) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I))) := by
      have h1 := hF_int_line 2 (by linarith) le_rfl (by norm_num)
      refine h1.congr (Eventually.of_forall fun v => ?_); push_cast; ring_nf
    have htri2_int : Integrable (fun v : ℝ => h 0 * ((1 : ℂ) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I) * ((4 : ℂ) + (v : ℂ) * I)))) := by
      have h1 := (integrable_inv_triple (c := (2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).const_mul (h 0)
      refine h1.congr (Eventually.of_forall fun v => ?_); push_cast; ring_nf
    rw [hG2_eq, integral_sub hF2_int htri2_int, integral_const_mul, htri2_0, mul_zero, sub_zero, hline2]
  have hline_neg_G : (1 / (π : ℂ)) * ∫ v : ℝ, G (((-δ : ℝ) : ℂ) + (v : ℂ) * I) =
      ((1 / (π : ℂ)) * ∫ v : ℝ, h (((-δ : ℝ) : ℂ) + (v : ℂ) * I) /
        (((((-δ : ℝ) : ℂ) + (v : ℂ) * I)) * ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 1) *
          ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 2))) + invZeta (s + (2 * δ : ℂ)) := by
    have htri_neg := integral_inv_triple_line (c := -δ) (by linarith) (by linarith) (by linarith)
    rw [if_neg (by linarith), if_pos (by linarith), if_pos (by linarith)] at htri_neg
    have htri_neg_val : ∫ v : ℝ, (1 : ℂ) /
        (((((-δ : ℝ) : ℂ) + (v : ℂ) * I)) * ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 1) *
          ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 2)) = -(π : ℂ) := by
      have heq : (fun v : ℝ => (1 : ℂ) /
          (((((-δ : ℝ) : ℂ) + (v : ℂ) * I)) * ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 1) *
            ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 2))) =
          fun v : ℝ => (1 : ℂ) /
            ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) * (((-δ + 1 : ℝ) : ℂ) + (v : ℂ) * I) * (((-δ + 2 : ℝ) : ℂ) + (v : ℂ) * I)) := by
        ext v; push_cast; ring_nf
      rw [heq, htri_neg]; ring
    have hGn_eq : (fun v : ℝ => G (((-δ : ℝ) : ℂ) + (v : ℂ) * I)) =
        fun v : ℝ => h (((-δ : ℝ) : ℂ) + (v : ℂ) * I) /
          (((((-δ : ℝ) : ℂ) + (v : ℂ) * I)) * ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 1) *
            ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 2)) -
          h 0 * ((1 : ℂ) /
            (((((-δ : ℝ) : ℂ) + (v : ℂ) * I)) * ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 1) *
              ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 2))) := by
      ext v
      have hne : ((-δ : ℝ) : ℂ) + (v : ℂ) * I ≠ 0 := fun h0 => by have := congrArg re h0; simp at this; linarith
      rw [hG_eq _ hne]; ring
    have hFn_int := hF_int_line (-δ) le_rfl (by linarith) (by linarith)
    have htrin_int : Integrable (fun v : ℝ => h 0 * ((1 : ℂ) /
        (((((-δ : ℝ) : ℂ) + (v : ℂ) * I)) * ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 1) *
          ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 2)))) := by
      have h1 := (integrable_inv_triple (c := -δ) (by linarith) (by linarith) (by linarith)).const_mul (h 0)
      refine h1.congr (Eventually.of_forall fun v => ?_); push_cast; ring_nf
    rw [hGn_eq, integral_sub hFn_int htrin_int, integral_const_mul, htri_neg_val, hh0, mul_sub]
    have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
    have hcancel : (1 / (π : ℂ)) * (invZeta (s + (2 * δ : ℂ)) * -(π : ℂ)) = -invZeta (s + (2 * δ : ℂ)) := by
      field_simp [hpi0]
    rw [hcancel, sub_neg_eq_add]
  have hdiff_eq : rieszMoebiusSum δ N s - invZeta (s + (2 * δ : ℂ)) =
      (1 / (π : ℂ)) * ∫ v : ℝ, h (((-δ : ℝ) : ℂ) + (v : ℂ) * I) /
        (((((-δ : ℝ) : ℂ) + (v : ℂ) * I)) * ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 1) *
          ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 2)) := by
    have h1 := congrArg (fun z => (1 / (π : ℂ)) * z) hshift
    rw [hline2_G, hline_neg_G] at h1
    rw [h1, add_sub_cancel_right]
  rw [hdiff_eq, norm_mul, norm_div, norm_one, Complex.norm_of_nonneg pi_pos.le]
  have hbound_v : ∀ v : ℝ,
      ‖h (((-δ : ℝ) : ℂ) + (v : ℂ) * I) /
        (((((-δ : ℝ) : ℂ) + (v : ℂ) * I)) * ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 1) *
          ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 2))‖ ≤
      (C_inv * (N : ℝ) ^ (-δ) * (|s.im| + 2) ^ (1 / 8 : ℝ)) *
        ((|v| + 2) ^ (1 / 8 : ℝ) /
          ‖(((-δ : ℝ) : ℂ) + (v : ℂ) * I) * (((1 - δ : ℝ) : ℂ) + (v : ℂ) * I) *
            (((2 - δ : ℝ) : ℂ) + (v : ℂ) * I)‖) := fun v => by
    rw [norm_div]
    have hden_eq : (((((-δ : ℝ) : ℂ) + (v : ℂ) * I)) * ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 1) *
        ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) + 2)) =
        ((((-δ : ℝ) : ℂ) + (v : ℂ) * I) * (((1 - δ : ℝ) : ℂ) + (v : ℂ) * I) *
          (((2 - δ : ℝ) : ℂ) + (v : ℂ) * I)) := by push_cast; ring
    rw [hden_eq]
    dsimp [h]; rw [norm_mul]
    have hre : 1 / 2 + δ ≤ (s + (2 * δ : ℂ) + (((-δ : ℝ) : ℂ) + (v : ℂ) * I)).re := by simp; linarith
    have hinv := hC_inv (s + (2 * δ : ℂ) + (((-δ : ℝ) : ℂ) + (v : ℂ) * I)) hre
    have him : (s + (2 * δ : ℂ) + (((-δ : ℝ) : ℂ) + (v : ℂ) * I)).im = s.im + v := by simp
    rw [him] at hinv
    have hsub_add : (|s.im + v| + 2) ^ (1 / 8 : ℝ) ≤ (|s.im| + 2) ^ (1 / 8 : ℝ) * (|v| + 2) ^ (1 / 8 : ℝ) := by
      rw [← Real.mul_rpow (by linarith [abs_nonneg s.im]) (by linarith [abs_nonneg v])]
      refine Real.rpow_le_rpow (by linarith [abs_nonneg (s.im + v)]) ?_ (by norm_num)
      have := abs_add_le s.im v
      nlinarith [abs_nonneg s.im, abs_nonneg v]
    have hNpow : ‖(N : ℂ) ^ (((-δ : ℝ) : ℂ) + (v : ℂ) * I)‖ = (N : ℝ) ^ (-δ) := by
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl, norm_cpow_eq_rpow_re_of_pos hN_pos]
      simp
    rw [hNpow]
    have hnum : ‖invZeta (s + 2 * ↑δ + (↑(-δ) + ↑v * I))‖ * (N : ℝ) ^ (-δ) ≤
        (C_inv * (N : ℝ) ^ (-δ) * (|s.im| + 2) ^ (1 / 8 : ℝ)) * (|v| + 2) ^ (1 / 8 : ℝ) := by
      have h1 : ‖invZeta (s + 2 * ↑δ + (↑(-δ) + ↑v * I))‖ ≤
          C_inv * ((|s.im| + 2) ^ (1 / 8 : ℝ) * (|v| + 2) ^ (1 / 8 : ℝ)) :=
        hinv.trans (mul_le_mul_of_nonneg_left hsub_add hC_inv_pos.le)
      calc ‖invZeta (s + 2 * ↑δ + (↑(-δ) + ↑v * I))‖ * (N : ℝ) ^ (-δ)
          ≤ (C_inv * ((|s.im| + 2) ^ (1 / 8 : ℝ) * (|v| + 2) ^ (1 / 8 : ℝ))) * (N : ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
  have hint_neg := hF_int_line (-δ) le_rfl (by linarith) (by linarith)
  calc 1 / π * ‖∫ v : ℝ, _‖
      ≤ 1 / π * ∫ v : ℝ, ‖_‖ := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ 1 / π * ∫ v : ℝ, (C_inv * (N : ℝ) ^ (-δ) * (|s.im| + 2) ^ (1 / 8 : ℝ)) *
          ((|v| + 2) ^ (1 / 8 : ℝ) /
            ‖(((-δ : ℝ) : ℂ) + (v : ℂ) * I) * (((1 - δ : ℝ) : ℂ) + (v : ℂ) * I) *
              (((2 - δ : ℝ) : ℂ) + (v : ℂ) * I)‖) :=
          mul_le_mul_of_nonneg_left (integral_mono hint_neg.norm (hK_int.const_mul _) hbound_v) (by positivity)
    _ = (C_inv * I_K / π) * (N : ℝ) ^ (-δ) * (|s.im| + 2) ^ (1 / 8 : ℝ) := by
          rw [integral_const_mul]; dsimp [I_K]; ring
    _ ≤ (C_inv * (I_K + 1) / π) * (N : ℝ) ^ (-δ) * (|s.im| + 2) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) hC_inv_pos.le) pi_pos.le)
              (Real.rpow_nonneg hN_pos.le _))
            (Real.rpow_nonneg (by linarith [abs_nonneg s.im]) _)

end RieszContourShift

section PlancherelAndApprox

lemma integral_sq_norm_fourier_eq {f : ℝ → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2 volume) (hF2 : MemLp (𝓕 f) 2 volume) :
    ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ∫ u : ℝ, ‖f u‖ ^ 2 := by
  have heq : 𝓕 (hf2.toLp f) = hF2.toLp (𝓕 f) := by
    have hperp : ∀ φ : 𝓢(ℝ, ℂ), ⟪𝓕 (hf2.toLp f) - hF2.toLp (𝓕 f), φ.toLp 2 volume⟫_ℂ = 0 := fun φ => by
      rw [inner_sub_left, sub_eq_zero]
      have h1 : ⟪𝓕 (hf2.toLp f), φ.toLp 2 volume⟫_ℂ = ⟪hf2.toLp f, (𝓕⁻ φ).toLp 2 volume⟫_ℂ := by
        rw [← SchwartzMap.toLp_fourierInv_eq φ,
          ← MeasureTheory.Lp.inner_fourier_eq (hf2.toLp f) (𝓕⁻ (φ.toLp 2 volume)),
          FourierInvPair.fourier_fourierInv_eq]
      rw [h1, L2.inner_def, L2.inner_def]
      have hL : ∫ x : ℝ, ⟪(hf2.toLp f) x, ((𝓕⁻ φ).toLp 2 volume) x⟫_ℂ = ∫ x : ℝ, ⟪f x, (𝓕⁻ φ) x⟫_ℂ := by
        refine integral_congr_ae ?_
        filter_upwards [hf2.coeFn_toLp, (𝓕⁻ φ).coeFn_toLp 2 volume] with x hx1 hx2
        rw [hx1, hx2]
      have hR : ∫ ξ : ℝ, ⟪(hF2.toLp (𝓕 f)) ξ, (φ.toLp 2 volume) ξ⟫_ℂ = ∫ ξ : ℝ, ⟪𝓕 f ξ, φ ξ⟫_ℂ := by
        refine integral_congr_ae ?_
        filter_upwards [hF2.coeFn_toLp, φ.coeFn_toLp 2 volume] with ξ hξ1 hξ2
        rw [hξ1, hξ2]
      rw [hL, hR]
      symm
      simpa [SchwartzMap.fourierInv_coe] using! VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
        (innerSL ℂ) (L := innerₗ ℝ) continuous_fourierChar continuous_inner hf1 φ.integrable
    have hzero : ∀ g : Lp ℂ 2 volume, ⟪𝓕 (hf2.toLp f) - hF2.toLp (𝓕 f), g⟫_ℂ = 0 := fun g =>
      DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top) g
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hperp
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hzero _))
  have hnorm : ‖hF2.toLp (𝓕 f)‖ ^ 2 = ‖hf2.toLp f‖ ^ 2 := by
    rw [← heq, MeasureTheory.Lp.norm_fourier_eq]
  have hsq : ∀ (g : ℝ → ℂ) (hg : MemLp g 2 volume), ‖hg.toLp g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := fun g hg => by
    have h1 : (‖hg.toLp g‖ ^ 2 : ℝ) = RCLike.re ⟪hg.toLp g, hg.toLp g⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h1, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← hsq _ hF2, ← hsq _ hf2, hnorm]

lemma setIntegral_Ioc_eq_Ioi_exp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ x in Ioc (0 : ℝ) 1, g x = ∫ u in Ioi (0 : ℝ), Real.exp (-u) • g (Real.exp (-u)) := by
  have himg : (fun t : ℝ => Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx0 hx1), ?_⟩
      dsimp only; rw [neg_neg, Real.exp_log hx0]
  have hdiff : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) (Ioi 0) u := fun u _ => by
    simpa using ((hasDerivAt_id u).neg.exp).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => Real.exp (-t)) (Ioi (0 : ℝ)) := fun a _ b _ h =>
    neg_inj.mp (Real.exp_injective h)
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hdiff hinj g]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos _)]

lemma mellin_plancherel_Ioc {h : ℝ → ℝ} (hh_meas : Measurable h)
    {C : ℝ} (hh_bdd : ∀ x ∈ Ioc (0 : ℝ) 1, |h x| ≤ C)
    (hM2 : MemLp (fun ξ : ℝ => ∫ x in Ioc (0 : ℝ) 1,
      (h x : ℂ) * (x : ℂ) ^ (((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - 1)) 2 volume) :
    ∫ x in Ioc (0 : ℝ) 1, (h x) ^ 2 =
      ∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1,
        (h x : ℂ) * (x : ℂ) ^ (((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - 1)‖ ^ 2 := by
  let F : ℝ → ℂ := fun u => if 0 < u then (Real.exp (-u / 2) : ℂ) * (h (Real.exp (-u)) : ℂ) else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp (measurable_id.neg.div_const 2))).mul
      (Complex.continuous_ofReal.measurable.comp (hh_meas.comp (Real.continuous_exp.measurable.comp measurable_id.neg)))
  have hF_bound : ∀ u : ℝ, ‖F u‖ ≤ (Ioi (0 : ℝ)).indicator (fun t => C * Real.exp (-t / 2)) u := fun u => by
    by_cases hu : 0 < u
    · simp only [F, hu, if_pos, mem_Ioi, indicator_of_mem, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_real, Real.norm_eq_abs]
      have hxmem : Real.exp (-u) ∈ Ioc (0 : ℝ) 1 := ⟨Real.exp_pos _, (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)).le⟩
      calc Real.exp (-u / 2) * |h (Real.exp (-u))| ≤ Real.exp (-u / 2) * C :=
            mul_le_mul_of_nonneg_left (hh_bdd _ hxmem) (Real.exp_pos _).le
        _ = C * Real.exp (-u / 2) := mul_comm _ _
    · simp [F, hu]
  have hF_int : Integrable F := by
    have hdom : Integrable ((Ioi (0 : ℝ)).indicator (fun t => C * Real.exp (-t / 2))) := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      have h1 : IntegrableOn (fun t : ℝ => C * Real.exp (-(1 / 2 : ℝ) * t)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul C
      refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
      ring_nf
    exact hdom.mono' hF_meas.aestronglyMeasurable (Eventually.of_forall hF_bound)
  have hF_L2 : MemLp F 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hF_meas.aestronglyMeasurable]
    have hdom : Integrable ((Ioi (0 : ℝ)).indicator (fun t => C ^ 2 * Real.exp (-t))) := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      have h1 : IntegrableOn (fun t : ℝ => C ^ 2 * Real.exp (-(1 : ℝ) * t)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul (C ^ 2)
      refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
      ring_nf
    refine hdom.mono' (hF_meas.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hu : 0 < u
    · have h1 := hF_bound u
      simp only [mem_Ioi, hu, indicator_of_mem] at h1 ⊢
      calc ‖F u‖ ^ 2 ≤ (C * Real.exp (-u / 2)) ^ 2 := by nlinarith [norm_nonneg (F u)]
        _ = C ^ 2 * (Real.exp (-u / 2) * Real.exp (-u / 2)) := by ring
        _ = C ^ 2 * Real.exp (-u) := by rw [← Real.exp_add]; ring_nf
    · simp [F, hu]
  have hFT : ∀ ξ : ℝ, 𝓕 F ξ = ∫ x in Ioc (0 : ℝ) 1,
      (h x : ℂ) * (x : ℂ) ^ (((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - 1) := fun ξ => by
    rw [Real.fourier_eq', setIntegral_Ioc_eq_Ioi_exp_neg]
    have hrew : (fun u : ℝ => Complex.exp (((-2 * π * (inner ℝ u ξ) : ℝ) : ℂ) * I) • F u) =
        (Ioi (0 : ℝ)).indicator (fun u : ℝ =>
          Real.exp (-u) • ((h (Real.exp (-u)) : ℂ) *
            ((Real.exp (-u) : ℝ) : ℂ) ^ (((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - 1))) := by
      ext u
      by_cases hu : 0 < u
      · simp only [F, hu, if_pos, mem_Ioi, indicator_of_mem, smul_eq_mul, Complex.real_smul,
          RCLike.inner_apply, conj_trivial]
        have hexp_ne : ((Real.exp (-u) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
        rw [cpow_def_of_ne_zero hexp_ne, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
        rw [Complex.ofReal_exp, Complex.ofReal_exp]
        have hcomb : Complex.exp (((-2 * π * (ξ * u) : ℝ) : ℂ) * I) * Complex.exp ((-u / 2 : ℝ) : ℂ) =
            Complex.exp ((-u : ℝ) : ℂ) * Complex.exp (((-u : ℝ) : ℂ) * (((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - 1)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        calc Complex.exp (((-2 * π * (ξ * u) : ℝ) : ℂ) * I) * (Complex.exp ((-u / 2 : ℝ) : ℂ) * (h (Real.exp (-u)) : ℂ))
            = (Complex.exp (((-2 * π * (ξ * u) : ℝ) : ℂ) * I) * Complex.exp ((-u / 2 : ℝ) : ℂ)) * (h (Real.exp (-u)) : ℂ) := by ring
          _ = (Complex.exp ((-u : ℝ) : ℂ) * Complex.exp (((-u : ℝ) : ℂ) * (((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - 1))) *
                (h (Real.exp (-u)) : ℂ) := by rw [hcomb]
          _ = _ := by ring
      · simp [F, hu]
    rw [hrew, integral_indicator measurableSet_Ioi]
  have hL2_eq : ∫ u : ℝ, ‖F u‖ ^ 2 = ∫ x in Ioc (0 : ℝ) 1, (h x) ^ 2 := by
    rw [setIntegral_Ioc_eq_Ioi_exp_neg]
    have hrew : (fun u : ℝ => ‖F u‖ ^ 2) =
        (Ioi (0 : ℝ)).indicator (fun u : ℝ => Real.exp (-u) • (h (Real.exp (-u))) ^ 2) := by
      ext u
      by_cases hu : 0 < u
      · simp only [F, hu, if_pos, mem_Ioi, indicator_of_mem, smul_eq_mul, norm_mul,
          Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real, Real.norm_eq_abs]
        calc (Real.exp (-u / 2) * |h (Real.exp (-u))|) ^ 2
            = (Real.exp (-u / 2) * Real.exp (-u / 2)) * (h (Real.exp (-u))) ^ 2 := by
              rw [mul_pow, sq_abs]; ring
          _ = Real.exp (-u) * (h (Real.exp (-u))) ^ 2 := by rw [← Real.exp_add]; ring_nf
      · simp [F, hu]
    rw [hrew, integral_indicator measurableSet_Ioi]
  have hF2' : MemLp (𝓕 F) 2 volume := by
    have : 𝓕 F = fun ξ : ℝ => ∫ x in Ioc (0 : ℝ) 1,
        (h x : ℂ) * (x : ℂ) ^ (((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - 1) := funext hFT
    rw [this]; exact hM2
  rw [← hL2_eq, ← integral_sq_norm_fourier_eq hF_int hF_L2 hF2']
  simp_rw [hFT]

lemma norm_invZeta_one_add_le {δ : ℝ} (hδ : 0 < δ) :
    ‖invZeta (1 + (2 * δ : ℂ))‖ ≤ 2 * δ := by
  set σ : ℝ := 1 + 2 * δ
  have hσ1 : 1 < σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hσc : (1 : ℂ) + (2 * δ : ℂ) = (σ : ℂ) := by dsimp [σ]; push_cast; ring
  have hne1 : (σ : ℂ) ≠ 1 := fun h => by have := congrArg re h; simp [σ] at this; linarith
  rw [hσc, invZeta, if_neg hne1, norm_inv]
  have hzeta_eq : riemannZeta (σ : ℂ) = (((∑' n : ℕ, ((n + 1 : ℝ) ^ (-σ))) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ1), Complex.ofReal_tsum]
    congr 1 with n
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [one_div, ← cpow_neg, show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_neg, ← Complex.ofReal_cpow hn.le]
  have hsum : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-σ)) := by
    have h1 := (Real.summable_nat_rpow_inv.mpr hσ1).comp_injective Nat.succ_injective
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add_one, Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1)]
  have hpartial : ∀ M : ℕ, (1 - ((M + 1 : ℝ) ^ (-(2 * δ)))) / (2 * δ) ≤
      ∑ n ∈ Finset.range M, (n + 1 : ℝ) ^ (-σ) := fun M => by
    have hstep : ∀ n : ℕ, ∫ x in (n + 1 : ℝ)..(n + 2 : ℝ), x ^ (-σ) ≤ (n + 1 : ℝ) ^ (-σ) := fun n => by
      have hcont : ContinuousOn (fun x : ℝ => x ^ (-σ)) (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) :=
        ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by
          rw [uIcc_of_le (by linarith)] at hx; exact ne_of_gt (by linarith [hx.1]))
      calc ∫ x in (n + 1 : ℝ)..(n + 2 : ℝ), x ^ (-σ)
          ≤ ∫ _x in (n + 1 : ℝ)..(n + 2 : ℝ), (n + 1 : ℝ) ^ (-σ) := by
            refine intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable)
              intervalIntegrable_const fun x hx => ?_
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by linarith)
        _ = (n + 1 : ℝ) ^ (-σ) := by simp; ring
    have hsum_int : ∑ n ∈ Finset.range M, ∫ x in (n + 1 : ℝ)..(n + 2 : ℝ), x ^ (-σ) =
        ∫ x in (1 : ℝ)..(M + 1 : ℝ), x ^ (-σ) := by
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hcont1 : IntervalIntegrable (fun x : ℝ => x ^ (-σ)) volume 1 (k + 1 : ℝ) :=
          (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by
            rw [uIcc_of_le (by linarith)] at hx; exact show x ≠ 0 from ne_of_gt (by linarith [hx.1]))).intervalIntegrable
        have hcont2 : IntervalIntegrable (fun x : ℝ => x ^ (-σ)) volume (k + 1 : ℝ) (k + 2 : ℝ) :=
          (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by
            rw [uIcc_of_le (by linarith)] at hx; exact show x ≠ 0 from ne_of_gt (by linarith [hx.1]))).intervalIntegrable
        have h := intervalIntegral.integral_add_adjacent_intervals hcont1 hcont2
        convert h using 2; push_cast; ring
    have heval : ∫ x in (1 : ℝ)..(M + 1 : ℝ), x ^ (-σ) = (1 - (M + 1 : ℝ) ^ (-(2 * δ))) / (2 * δ) := by
      have h := integral_rpow (a := (1 : ℝ)) (b := (M + 1 : ℝ)) (r := -σ)
        (Or.inr ⟨by linarith, fun h0 => by rw [uIcc_of_le (by linarith)] at h0; linarith [h0.1]⟩)
      rw [h, Real.one_rpow]
      have hexp : -σ + 1 = -(2 * δ) := by dsimp [σ]; ring
      rw [hexp]; field_simp [hδ.ne']; ring
    calc (1 - (M + 1 : ℝ) ^ (-(2 * δ))) / (2 * δ)
        = ∫ x in (1 : ℝ)..(M + 1 : ℝ), x ^ (-σ) := heval.symm
      _ = ∑ n ∈ Finset.range M, ∫ x in (n + 1 : ℝ)..(n + 2 : ℝ), x ^ (-σ) := hsum_int.symm
      _ ≤ ∑ n ∈ Finset.range M, (n + 1 : ℝ) ^ (-σ) := Finset.sum_le_sum fun n _ => hstep n
  have hlow : (2 * δ)⁻¹ ≤ ∑' n : ℕ, (n + 1 : ℝ) ^ (-σ) := by
    have ht1 : Tendsto (fun M : ℕ => (1 - (M + 1 : ℝ) ^ (-(2 * δ))) / (2 * δ)) atTop (𝓝 ((2 * δ)⁻¹)) := by
      have hpow : Tendsto (fun M : ℕ => ((M : ℝ) + 1) ^ (-(2 * δ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 2 * δ)).comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (2 * δ)
    exact le_of_tendsto_of_tendsto ht1 hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial)
  rw [hzeta_eq, Complex.norm_of_nonneg (tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _)]
  calc (∑' n : ℕ, (n + 1 : ℝ) ^ (-σ))⁻¹ ≤ ((2 * δ)⁻¹)⁻¹ :=
        inv_anti₀ (inv_pos.mpr (by positivity)) hlow
    _ = 2 * δ := inv_inv _

lemma measure_zeta_half_line_zero :
    volume {ξ : ℝ | riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) = 0} = 0 := by
  let S : Set ℝ := {ξ : ℝ | riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) = 0}
  refine Set.Countable.measure_zero ?_ volume
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hUopen : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hf_an : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz.2).differentiableWithinAt) hUopen
  have hnot0 : ¬ EqOn riemannZeta 0 U := fun h => by
    have h2 : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re) (h h2)
  have hisol : ∀ ξ ∈ S, ∃ r > 0, ∀ ξ' : ℝ, ξ' ≠ ξ → |ξ' - ξ| < r → ξ' ∉ S := fun ξ hξ => by
    let z₀ : ℂ := (1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I
    have hz₀U : z₀ ∈ U := ⟨by simp [z₀], fun h => by have := congrArg re h; simp [z₀] at this⟩
    have hne : ∀ᶠ z in 𝓝[≠] z₀, riemannZeta z ≠ 0 := by
      rcases (hf_an z₀ hz₀U).eventually_eq_zero_or_eventually_ne_zero with h0 | h1
      · exact False.elim (hnot0 (hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_re_pos_diff_one hz₀U h0))
      · exact h1
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
    obtain ⟨ε, hε0, hε⟩ := hne
    refine ⟨ε / (2 * π), by positivity, fun ξ' hne' hdist hmem => ?_⟩
    let z' : ℂ := (1 / 2 : ℂ) + ((2 * π * ξ' : ℝ) : ℂ) * I
    have hz'ne : z' ≠ z₀ := fun h => hne' (by
      have := congrArg im h; simp [z', z₀] at this
      exact this)
    have hz'dist : dist z' z₀ < ε := by
      rw [Complex.dist_eq]
      have hsub : z' - z₀ = (((2 * π * (ξ' - ξ) : ℝ) : ℂ) * I) := by dsimp [z', z₀]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      exact (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * π)).mp hdist
    exact hε hz'dist hz'ne hmem
  have hex : ∀ ξ : S, ∃ q : ℚ × ℚ, (q.1 : ℝ) < ξ.1 ∧ (ξ.1 : ℝ) < q.2 ∧
      ∀ ξ' ∈ S, (q.1 : ℝ) < ξ' → ξ' < q.2 → ξ' = ξ.1 := fun ⟨ξ, hξ⟩ => by
    obtain ⟨r, hr0, hr⟩ := hisol ξ hξ
    obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show ξ - r < ξ by linarith)
    obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show ξ < ξ + r by linarith)
    refine ⟨(q1, q2), hq1b, hq2a, fun ξ' hξ' h1 h2 => ?_⟩
    by_contra hne
    exact hr ξ' hne (abs_lt.mpr ⟨by linarith, by linarith⟩) hξ'
  choose φ hφ using hex
  have hinj : Function.Injective φ := fun x y hxy => by
    apply Subtype.ext
    have hx := hφ x
    have hy := hφ y
    rw [hxy] at hx
    exact hy.2.2 x.1 x.2 hx.1 hx.2.1
  exact Set.countable_coe_iff.mp (hinj.countable)

lemma memLp_one_Ioc : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μIoc :=
  memLp_const 1

set_option maxHeartbeats 400000 in
lemma one_mem_closure_BNSet (hRH : RiemannHypothesis) :
    memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ)) ∈ closure BNSet := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨C_z, hC_z_pos, hC_z⟩ := norm_zeta_half_line_le hRH
  obtain ⟨C_rat, hC_rat_pos, hC_rat⟩ := uniform_zeta_ratio_bound hRH
  have hbase_int : ∀ α : ℝ, α < 1 →
      Integrable (fun ξ : ℝ => (|2 * π * ξ| + 2) ^ α / (1 / 4 + (2 * π * ξ) ^ 2)) := fun α hα => by
    have h2 : Integrable (fun ξ : ℝ => (|2 * π * ξ| + 2) ^ (α - 2)) := by
      have hsub : Integrable (fun t : ℝ => (|t| + 2) ^ (α - 2)) := by
        have hpos : IntegrableOn (fun t : ℝ => (t + 2) ^ (α - 2)) (Ioi 0) := by
          have h1 : Integrable ((Ioi (2 : ℝ)).indicator (fun t : ℝ => t ^ (α - 2))) :=
            (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num))
          have h2' := h1.comp_add_right (2 : ℝ)
          rw [← integrable_indicator_iff measurableSet_Ioi]
          refine h2'.congr (Eventually.of_forall fun t => ?_)
          by_cases ht : 0 < t <;> simp [ht, show 2 < t + 2 ↔ 0 < t by constructor <;> intro h <;> linarith]
        have hneg : IntegrableOn (fun t : ℝ => (-t + 2) ^ (α - 2)) (Iic 0) := by
          have h1 := hpos.comp_neg
          have heq : -(Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext t; simp
          rw [heq] at h1
          exact h1.congr_set_ae Iio_ae_eq_Iic.symm
        have hI1 : IntegrableOn (fun t : ℝ => (|t| + 2) ^ (α - 2)) (Ioi 0) :=
          hpos.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
        have hI2 : IntegrableOn (fun t : ℝ => (|t| + 2) ^ (α - 2)) (Iic 0) :=
          hneg.congr_fun (fun t ht => by rw [abs_of_nonpos ht]) measurableSet_Iic
        have hu := hI2.union hI1
        rwa [Iic_union_Ioi, integrableOn_univ] at hu
      exact hsub.comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)
    have hcont : Continuous (fun ξ : ℝ => (|2 * π * ξ| + 2) ^ α / (1 / 4 + (2 * π * ξ) ^ 2)) :=
      ((continuous_const.mul continuous_id).abs.add continuous_const).rpow_const
        (fun ξ => Or.inl (by dsimp; linarith [abs_nonneg (2 * π * ξ)])) |>.div (by fun_prop) fun ξ => by positivity
    refine (h2.const_mul 36).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg (2 * π * ξ)]) _) (by positivity))]
    set t := 2 * π * ξ
    have ht0 : 0 ≤ |t| := abs_nonneg t
    have hden_lo : ((|t| + 2) ^ 2) / 36 ≤ 1 / 4 + t ^ 2 := by
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [sq_nonneg (|t| - 1 / 2)]
    have hp : 0 < |t| + 2 := by linarith
    calc (|t| + 2) ^ α / (1 / 4 + t ^ 2)
        ≤ (|t| + 2) ^ α / (((|t| + 2) ^ 2) / 36) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hp.le _) (by positivity) hden_lo
      _ = 36 * ((|t| + 2) ^ α / (|t| + 2) ^ (2 : ℝ)) := by rw [Real.rpow_two]; field_simp
      _ = 36 * (|t| + 2) ^ (α - 2) := by rw [← Real.rpow_sub hp]
  have hs_norm_sq : ∀ ξ : ℝ, ‖(1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I‖ ^ 2 = 1 / 4 + (2 * π * ξ) ^ 2 := fun ξ => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hzeta_cont : Continuous (fun ξ : ℝ => riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)) :=
    continuous_iff_continuousAt.mpr fun ξ => by
      have hne1 : (1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I ≠ 1 := fun h => by
        have := congrArg re h; simp at this
      exact (differentiableAt_riemannZeta hne1).continuousAt.comp (f := fun ξ : ℝ => (1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)
        (by fun_prop)
  have hIz_int : Integrable (fun ξ : ℝ =>
      ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)) := by
    refine ((hbase_int (1 / 2) (by norm_num)).const_mul (C_z ^ 2)).mono'
      ((hzeta_cont.norm.pow 2).div (by fun_prop) fun ξ => by positivity).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hz := hC_z (2 * π * ξ)
    have hsq : ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C_z ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 2 : ℝ) := by
      calc ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2
          ≤ (C_z * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith [norm_nonneg (riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I))]
        _ = C_z ^ 2 * ((|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ)) := by ring
        _ = C_z ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add (by linarith [abs_nonneg (2 * π * ξ)])]; norm_num
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  have hIz_err_int : Integrable (fun ξ : ℝ =>
      ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 *
        (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) / (1 / 4 + (2 * π * ξ) ^ 2)) := by
    refine ((hbase_int (3 / 4) (by norm_num)).const_mul (C_z ^ 2)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (((hzeta_cont.norm.pow 2).mul
        (((continuous_const.mul continuous_id).abs.add continuous_const).rpow_const
          (fun ξ => Or.inl (by dsimp; linarith [abs_nonneg (2 * π * ξ)])))).div
        (by fun_prop) fun ξ => by positivity).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (by linarith [abs_nonneg (2 * π * ξ)]) _)) (by positivity))]
      have hz := hC_z (2 * π * ξ)
      have hsq : ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) ≤
          C_z ^ 2 * (|2 * π * ξ| + 2) ^ (3 / 4 : ℝ) := by
        have h1 : ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 ≤
            C_z ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 2 : ℝ) := by
          calc ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2
              ≤ (C_z * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith [norm_nonneg (riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I))]
            _ = C_z ^ 2 * ((|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ)) := by ring
            _ = C_z ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add (by linarith [abs_nonneg (2 * π * ξ)])]; norm_num
        calc ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ)
            ≤ (C_z ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 2 : ℝ)) * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith [abs_nonneg (2 * π * ξ)]) _)
          _ = C_z ^ 2 * ((|2 * π * ξ| + 2) ^ (1 / 2 : ℝ) * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ)) := by ring
          _ = C_z ^ 2 * (|2 * π * ξ| + 2) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add (by linarith [abs_nonneg (2 * π * ξ)])]; norm_num
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsq (by positivity)
  -- Step 1: Term 1 + Term 3 tends to 0 as δ → 0⁺
  have hterm1_tend : Tendsto (fun δ : ℝ => ∫ ξ : ℝ,
      ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
        riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 /
        (1 / 4 + (2 * π * ξ) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    let B : ℝ → ℝ := fun ξ => (2 + 2 * C_rat ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ)) / (1 / 4 + (2 * π * ξ) ^ 2)
    have hB_int : Integrable B := by
      have h1 : Integrable (fun ξ : ℝ => 2 * ((|2 * π * ξ| + 2) ^ (0 : ℝ) / (1 / 4 + (2 * π * ξ) ^ 2))) :=
        (hbase_int 0 (by norm_num)).const_mul 2
      have h2 : Integrable (fun ξ : ℝ => (2 * C_rat ^ 2) * ((|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) / (1 / 4 + (2 * π * ξ) ^ 2))) :=
        (hbase_int (1 / 4) (by norm_num)).const_mul (2 * C_rat ^ 2)
      refine (h1.add h2).congr (Eventually.of_forall fun ξ => ?_)
      dsimp [B]; rw [Real.rpow_zero]; ring
    have h_tend := tendsto_integral_filter_of_dominated_convergence B
      (F := fun δ ξ => ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
        riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 /
        (1 / 4 + (2 * π * ξ) ^ 2))
      (f := fun _ => (0 : ℝ)) (l := 𝓝[>] (0 : ℝ)) (μ := volume)
      ?_ ?_ hB_int ?_
    · simpa using h_tend
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with δ hδ
      have hcont_den : Continuous (fun ξ : ℝ => riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)) :=
        continuous_iff_continuousAt.mpr fun ξ => by
          have hne1 : (1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I ≠ 1 := fun h => by
            have := congrArg re h; simp at this; linarith [hδ.2]
          exact (differentiableAt_riemannZeta hne1).continuousAt.comp
            (f := fun ξ : ℝ => (1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) (by fun_prop)
      have hne0 : ∀ ξ : ℝ, riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) ≠ 0 := fun ξ =>
        zeta_ne_zero_of_half_lt_re hRH (by simp; linarith [hδ.1]) (fun h => by have := congrArg re h; simp at this; linarith [hδ.2])
      exact ((((continuous_const.sub (hzeta_cont.div hcont_den hne0)).norm).pow 2).div
        (by fun_prop) fun ξ => by positivity).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with δ hδ
      refine Eventually.of_forall fun ξ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hr := hC_rat δ hδ.1 hδ.2.le (2 * π * ξ)
      have hsq : ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
          riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 ≤
          2 + 2 * C_rat ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) := by
        have htri : ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
            riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ≤
            1 + C_rat * (|2 * π * ξ| + 2) ^ (1 / 8 : ℝ) := by
          calc ‖1 - _‖ ≤ ‖(1 : ℂ)‖ + ‖_‖ := norm_sub_le _ _
            _ ≤ 1 + C_rat * (|2 * π * ξ| + 2) ^ (1 / 8 : ℝ) := by rw [norm_one]; linarith
        have hpow : ((|2 * π * ξ| + 2) ^ (1 / 8 : ℝ)) ^ 2 = (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) := by
          rw [sq, ← Real.rpow_add (by linarith [abs_nonneg (2 * π * ξ)])]; norm_num
        nlinarith [norm_nonneg (1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
          riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)),
          sq_nonneg (1 - C_rat * (|2 * π * ξ| + 2) ^ (1 / 8 : ℝ)),
          Real.rpow_nonneg (by linarith [abs_nonneg (2 * π * ξ)] : (0 : ℝ) ≤ |2 * π * ξ| + 2) (1 / 8 : ℝ)]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    · have hae : ∀ᵐ ξ ∂volume, riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) ≠ 0 := by
        rw [ae_iff]
        simpa using measure_zeta_half_line_zero
      filter_upwards [hae] with ξ hξ
      let s : ℂ := (1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I
      have hs1 : s ≠ 1 := fun h => by have := congrArg re h; simp [s] at this
      have harg : Tendsto (fun δ : ℝ => (1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝 s) := by
        have h1 : Tendsto (fun δ : ℝ => (1 / 2 : ℂ) + (2 * (δ : ℂ)) + ((2 * π * ξ : ℝ) : ℂ) * I) (𝓝 (0 : ℝ))
            (𝓝 ((1 / 2 : ℂ) + (2 * (0 : ℂ)) + ((2 * π * ξ : ℝ) : ℂ) * I)) :=
          ((tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto).const_mul 2)).add tendsto_const_nhds)
        have h2 : (1 / 2 : ℂ) + (2 * (0 : ℂ)) + ((2 * π * ξ : ℝ) : ℂ) * I = s := by dsimp [s]; ring
        rw [h2] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hzt : Tendsto (fun δ : ℝ => riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)) (𝓝[>] 0) (𝓝 (riemannZeta s)) :=
        ((differentiableAt_riemannZeta hs1).continuousAt.tendsto).comp harg
      have hdiv : Tendsto (fun δ : ℝ => 1 - riemannZeta s / riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I))
          (𝓝[>] 0) (𝓝 (1 - riemannZeta s / riemannZeta s)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div hzt hξ)
      rw [div_self hξ, sub_self] at hdiv
      simpa [s] using ((hdiv.norm.pow 2).div_const (1 / 4 + (2 * π * ξ) ^ 2))
  -- Choose δ ∈ (0, 1/16] small enough for Terms 1 and 3
  set I_z : ℝ := ∫ ξ : ℝ, ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)
  have hIz_nn : 0 ≤ I_z := integral_nonneg fun _ => by positivity
  have h13_tend : Tendsto (fun δ : ℝ =>
      4 * (∫ ξ : ℝ, ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
          riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 /
          (1 / 4 + (2 * π * ξ) ^ 2)) + 4 * ((2 * δ) ^ 2 * I_z)) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun δ : ℝ => 4 * ((2 * δ) ^ 2 * I_z)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun δ : ℝ => 4 * ((2 * δ) ^ 2 * I_z)) (𝓝 (0 : ℝ)) (𝓝 (4 * ((2 * (0 : ℝ)) ^ 2 * I_z))) :=
        (by fun_prop : Continuous (fun δ : ℝ => 4 * ((2 * δ) ^ 2 * I_z))).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    simpa using (hterm1_tend.const_mul 4).add h3
  have hev_δ : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      4 * (∫ ξ : ℝ, ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
          riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 /
          (1 / 4 + (2 * π * ξ) ^ 2)) + 4 * ((2 * δ) ^ 2 * I_z) < ε ^ 2 / 2 :=
    h13_tend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 2))
  have hcomb_δ := hev_δ.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16))
  obtain ⟨δ, hδ_small, hδ0, hδ_lt⟩ := hcomb_δ.exists
  have hδ_le : δ ≤ 1 / 16 := hδ_lt.le
  -- Step 2: Fix δ, pick N ≥ 2 large enough for Terms 2 and 4
  obtain ⟨C_R, hC_R_pos, hC_R⟩ := rieszMoebiusSum_error_bound hRH hδ0 hδ_le
  set I_err : ℝ := ∫ ξ : ℝ, ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 *
    (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) / (1 / 4 + (2 * π * ξ) ^ 2)
  have hIerr_nn : 0 ≤ I_err := integral_nonneg fun ξ =>
    div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [abs_nonneg (2 * π * ξ)]) _)) (by positivity)
  set K_N : ℝ := 4 * C_R ^ 2 * (I_err + 2 * I_z)
  have hKN_nn : 0 ≤ K_N := by positivity
  have hN_tend : Tendsto (fun N : ℕ => K_N * (N : ℝ) ^ (-(2 * δ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 * δ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 2 * δ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using hpow.const_mul K_N
  have hev_N : ∀ᶠ N : ℕ in atTop, K_N * (N : ℝ) ^ (-(2 * δ)) < ε ^ 2 / 2 ∧ 2 ≤ N :=
    (hN_tend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 2))).and (Filter.eventually_ge_atTop 2)
  obtain ⟨N, hN_small, hN2⟩ := hev_N.exists
  have hN_pos : (0 : ℝ) < N := by positivity
  -- Step 3: Build the BNSet approximant for (δ, N)
  let θ : Fin N → ℝ := fun k => 1 / (k.val + 1 : ℝ)
  let b : Fin N → ℝ := fun k =>
    ((ArithmeticFunction.moebius (k.val + 1) : ℤ) : ℝ) * ((k.val + 1 : ℝ) ^ (-(2 * δ))) *
      (1 - (k.val + 1 : ℝ) / (N : ℝ)) ^ 2
  let A1 : ℝ := ∑ k : Fin N, b k * θ k
  let c : Fin N → ℝ := fun k => if k.val = 0 then b k - A1 else b k
  have hθ_mem : ∀ k : Fin N, θ k ∈ Ioc (0 : ℝ) 1 := fun k => by
    dsimp [θ]
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ k.val + 1) (by positivity)⟩
  have hsum_cθ : ∑ k : Fin N, c k * θ k = 0 := by
    have h0 : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    have hsplit : ∑ k : Fin N, c k * θ k =
        (∑ k : Fin N, b k * θ k) + (c ⟨0, by omega⟩ * θ ⟨0, by omega⟩ - b ⟨0, by omega⟩ * θ ⟨0, by omega⟩) := by
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ (fun k => b k * θ k) h0]
      have hrest : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, c k * θ k =
          ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, b k * θ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k.val ≠ 0 := fun hv => (Finset.mem_erase.mp hk).1 (Fin.ext hv)
        simp [c, hk0]
      rw [hrest]; ring
    rw [hsplit]
    have hθ0 : θ ⟨0, by omega⟩ = 1 := by simp [θ]
    simp [c, hθ0, A1]
  let f : Lp ℝ 2 μIoc := RiemannHypothesis.fractScalarInvSumL2 N (fun k => -c k) θ
  have hf_mem : f ∈ BNSet := by
    refine ⟨N, fun k => -c k, θ, hθ_mem, ?_, rfl⟩
    simp only [neg_mul, Finset.sum_neg_distrib, hsum_cθ, neg_zero]
  refine ⟨f, hf_mem, ?_⟩
  -- Step 4: Compute dist (one) f via Mellin-Plancherel
  let h : ℝ → ℝ := fun x => 1 + ∑ k : Fin N, c k * Int.fract (θ k / x)
  have hh_meas : Measurable h :=
    measurable_const.add (Finset.measurable_sum Finset.univ fun k _ =>
      measurable_const.mul (measurable_fract.comp (measurable_const.div measurable_id)))
  have hh_bdd : ∀ x ∈ Ioc (0 : ℝ) 1, |h x| ≤ 1 + ∑ k : Fin N, |c k| := fun x _ => by
    dsimp [h]
    calc |1 + ∑ k : Fin N, c k * Int.fract (θ k / x)|
        ≤ |1| + |∑ k : Fin N, c k * Int.fract (θ k / x)| := abs_add_le _ _
      _ ≤ 1 + ∑ k : Fin N, |c k * Int.fract (θ k / x)| := by
          rw [abs_one]; exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 1 + ∑ k : Fin N, |c k| := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (θ k / x))]
          exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le
  have hdiff_ae : (memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ)) - f : Lp ℝ 2 μIoc) =ᵐ[μIoc] h := by
    have hf_ae : (f : ℝ → ℝ) =ᵐ[μIoc] fun x => ∑ k : Fin N, (-c k) * Int.fract (θ k / x) := by
      dsimp [f, RiemannHypothesis.fractScalarInvSumL2]
      have hsum_ae : ∀ (S : Finset (Fin N)),
          ((∑ k ∈ S, (-c k) • (RiemannHypothesis.fractScalarInv_memLp2 (θ k)).toLp _ : Lp ℝ 2 μIoc) : ℝ → ℝ) =ᵐ[μIoc]
            fun x => ∑ k ∈ S, (-c k) * Int.fract (θ k / x) := fun S => by
        induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 2 μIoc] with x hx
          exact hx
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add ((-c a) • (RiemannHypothesis.fractScalarInv_memLp2 (θ a)).toLp _)
              (∑ k ∈ s, (-c k) • (RiemannHypothesis.fractScalarInv_memLp2 (θ k)).toLp _),
            Lp.coeFn_smul (-c a) ((RiemannHypothesis.fractScalarInv_memLp2 (θ a)).toLp _),
            (RiemannHypothesis.fractScalarInv_memLp2 (θ a)).coeFn_toLp, ih] with x h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert ha]
          rfl
      exact hsum_ae Finset.univ
    filter_upwards [Lp.coeFn_sub (memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ))) f,
      memLp_one_Ioc.coeFn_toLp, hf_ae] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    dsimp [h]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hdist_sq : dist (memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ))) f ^ 2 = ∫ x in Ioc (0 : ℝ) 1, (h x) ^ 2 := by
    rw [dist_eq_norm]
    have h1 : ‖memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ)) - f‖ ^ 2 =
        ⟪memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ)) - f, memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ)) - f⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    rw [h1, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hdiff_ae] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  -- Evaluate the Mellin transform of h on Re(s) = 1/2
  have hsum_riesz : ∀ s : ℂ, ∑ k : Fin N, (b k : ℂ) * (θ k : ℂ) ^ s = rieszMoebiusSum δ N s := fun s => by
    dsimp [rieszMoebiusSum]
    refine Finset.sum_nbij (fun k : Fin N => k.val + 1) ?_ ?_ ?_ ?_
    · intro k _; simp
    · intro a _ b _ hab; dsimp only at hab; exact Fin.ext (by omega)
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_Icc] at hn
      exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro k _
      dsimp [b, θ]
      have hkpos : (0 : ℝ) < (k.val + 1 : ℝ) := by positivity
      have hkc0 : ((k.val + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hkpos.ne'
      have hpow1 : (((k.val + 1 : ℝ) ^ (-(2 * δ)) : ℝ) : ℂ) = ((k.val + 1 : ℝ) : ℂ) ^ (-(2 * δ : ℂ)) := by
        rw [Complex.ofReal_cpow hkpos.le]; push_cast; rfl
      have hpow2 : ((1 / (k.val + 1 : ℝ) : ℝ) : ℂ) ^ s = ((k.val + 1 : ℝ) : ℂ) ^ (-s) := by
        rw [one_div, cpow_neg, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_pos.mpr hkpos).ne'),
          cpow_def_of_ne_zero hkc0, ← Complex.exp_neg, ← Complex.ofReal_log (inv_pos.mpr hkpos).le,
          Real.log_inv, ofReal_neg, Complex.ofReal_log hkpos.le]; ring_nf
      rw [ofReal_mul, ofReal_mul, hpow1, hpow2]
      have hmul_pow : ((k.val + 1 : ℝ) : ℂ) ^ (-(2 * δ : ℂ)) * ((k.val + 1 : ℝ) : ℂ) ^ (-s) =
          ((k.val + 1 : ℕ) : ℂ) ^ (-(s + (2 * δ : ℂ))) := by
        rw [← cpow_add _ _ hkc0]
        have hcast : ((k.val + 1 : ℝ) : ℂ) = ((k.val + 1 : ℕ) : ℂ) := by push_cast; rfl
        rw [hcast]; congr 1; ring
      calc (((ArithmeticFunction.moebius (k.val + 1) : ℤ) : ℝ) : ℂ) *
            ((k.val + 1 : ℝ) : ℂ) ^ (-(2 * δ : ℂ)) *
            (((1 - (k.val + 1 : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) * ((k.val + 1 : ℝ) : ℂ) ^ (-s)
          = ((ArithmeticFunction.moebius (k.val + 1) : ℤ) : ℂ) *
              (((k.val + 1 : ℝ) : ℂ) ^ (-(2 * δ : ℂ)) * ((k.val + 1 : ℝ) : ℂ) ^ (-s)) *
              (((1 - (k.val + 1 : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = _ := by rw [hmul_pow]; push_cast; ring
  have hA1_eq : (A1 : ℂ) = rieszMoebiusSum δ N 1 := by
    have h1 := hsum_riesz 1
    simp only [cpow_one] at h1
    simpa [A1] using h1
  have hmellin_h : ∀ ξ : ℝ,
      ∫ x in Ioc (0 : ℝ) 1, (h x : ℂ) * (x : ℂ) ^ (((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - 1) =
        (1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) *
          (rieszMoebiusSum δ N ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - rieszMoebiusSum δ N 1)) /
          ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) := fun ξ => by
    let s : ℂ := (1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I
    have hsre : 0 < s.re := by simp [s]
    have hs1 : s ≠ 1 := fun h0 => by have := congrArg re h0; simp [s] at this
    have hs0 : s ≠ 0 := fun h0 => by have := congrArg re h0; simp [s] at this
    have hexp : ∀ x : ℝ, (h x : ℂ) * (x : ℂ) ^ (s - 1) =
        (x : ℂ) ^ (s - 1) + ∑ k : Fin N, (c k : ℂ) * (((Int.fract (θ k / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) := fun x => by
      dsimp [h]; push_cast; rw [add_mul, one_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    change ∫ x in Ioc (0 : ℝ) 1, (h x : ℂ) * (x : ℂ) ^ (s - 1) = _
    simp_rw [hexp]
    have hint0 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Ioc 0 1) :=
      integrableOn_cpow_Ioc zero_lt_one hsre
    have hint_k : ∀ k : Fin N, IntegrableOn
        (fun x : ℝ => (c k : ℂ) * (((Int.fract (θ k / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1))) (Ioc 0 1) := fun k => by
      refine ((integrableOn_rpow_Ioc zero_lt_one hsre).const_mul |c k|).mono' ?_ ?_
      · exact (aestronglyMeasurable_const.mul
          ((Complex.continuous_ofReal.measurable.comp
            (measurable_fract.comp (measurable_const.div measurable_id))).aestronglyMeasurable.mul
            (aestronglyMeasurable_cpow_Ioc (s - 1))))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_of_nonneg (Int.fract_nonneg _), norm_cpow_eq_rpow_re_of_pos hx.1, sub_re, one_re]
        have hfr : Int.fract (θ k / x) * x ^ (s.re - 1) ≤ x ^ (s.re - 1) :=
          mul_le_of_le_one_left (Real.rpow_nonneg hx.1.le _) (Int.fract_lt_one _).le
        exact mul_le_mul_of_nonneg_left hfr (abs_nonneg _)
    rw [integral_add hint0 (integrable_finsetSum _ fun k _ => hint_k k),
      integral_finsetSum _ fun k _ => hint_k k,
      integral_cpow_Ioc zero_lt_one hsre, ofReal_one, one_cpow]
    have hsum_eval : ∑ k : Fin N, ∫ x in Ioc (0 : ℝ) 1,
        (c k : ℂ) * (((Int.fract (θ k / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) =
        -(riemannZeta s * (∑ k : Fin N, (c k : ℂ) * (θ k : ℂ) ^ s) / s) := by
      have hterm : ∀ k : Fin N, ∫ x in Ioc (0 : ℝ) 1,
          (c k : ℂ) * (((Int.fract (θ k / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) =
          (c k : ℂ) * (θ k : ℂ) / (s - 1) - (c k : ℂ) * (θ k : ℂ) ^ s * riemannZeta s / s := fun k => by
        rw [integral_const_mul, mellin_fract (hθ_mem k).1 (hθ_mem k).2 hsre hs1]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      have hzero : (∑ k : Fin N, (c k : ℂ) * (θ k : ℂ)) = 0 := by
        exact_mod_cast hsum_cθ
      rw [hzero, zero_div, zero_sub]; ring
    rw [hsum_eval]
    have hc_pow : ∑ k : Fin N, (c k : ℂ) * (θ k : ℂ) ^ s =
        rieszMoebiusSum δ N s - rieszMoebiusSum δ N 1 := by
      have h0 : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0, ← hsum_riesz s, ← Finset.add_sum_erase _ (fun k => (b k : ℂ) * (θ k : ℂ) ^ s) h0,
        ← hA1_eq]
      have hrest : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (c k : ℂ) * (θ k : ℂ) ^ s =
          ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (b k : ℂ) * (θ k : ℂ) ^ s := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k.val ≠ 0 := fun hv => (Finset.mem_erase.mp hk).1 (Fin.ext hv)
        simp [c, hk0]
      rw [hrest]
      have hθ0 : (θ ⟨0, by omega⟩ : ℂ) = 1 := by simp [θ]
      simp [c, hθ0, one_cpow]
    rw [hc_pow]; ring
  -- Check MemLp M 2 volume
  let M : ℝ → ℂ := fun ξ => ∫ x in Ioc (0 : ℝ) 1,
    (h x : ℂ) * (x : ℂ) ^ (((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - 1)
  have hM_L2 : MemLp M 2 volume := by
    have hM_eq : M = fun ξ : ℝ =>
        (1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) *
          (rieszMoebiusSum δ N ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - rieszMoebiusSum δ N 1)) /
          ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) := funext hmellin_h
    rw [hM_eq]
    have hriesz_cont : Continuous (fun ξ : ℝ => rieszMoebiusSum δ N ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)) := by
      dsimp [rieszMoebiusSum]
      refine continuous_finsetSum _ fun n hn => ?_
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      refine (continuous_const.mul ?_).mul continuous_const
      refine Continuous.const_cpow ?_ (Or.inl hn0)
      fun_prop
    have hM_cont : Continuous (fun ξ : ℝ =>
        (1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) *
          (rieszMoebiusSum δ N ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - rieszMoebiusSum δ N 1)) /
          ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)) := by
      refine (continuous_const.sub (hzeta_cont.mul (hriesz_cont.sub continuous_const))).div (by fun_prop) fun ξ h0 => ?_
      have := congrArg re h0; simp at this
    rw [memLp_two_iff_integrable_sq_norm hM_cont.aestronglyMeasurable]
    let B_A : ℝ := ∑ n ∈ Finset.Icc 1 N, |(1 - (n : ℝ) / (N : ℝ)) ^ 2| + ‖rieszMoebiusSum δ N 1‖
    have hBA_nn : 0 ≤ B_A := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _)
    have hBA_bound : ∀ ξ : ℝ, ‖rieszMoebiusSum δ N ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - rieszMoebiusSum δ N 1‖ ≤ B_A := fun ξ => by
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      dsimp [rieszMoebiusSum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hn0 : (0 : ℝ) < n := by linarith
      rw [norm_mul, norm_mul, Complex.norm_intCast,
        show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos hn0]
      have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      have hre_neg : (-(((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) + (2 * δ : ℂ))).re ≤ 0 := by simp; linarith
      have hrp : (n : ℝ) ^ (-(((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) + (2 * δ : ℂ))).re ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 hre_neg
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hprod : |(ArithmeticFunction.moebius n : ℝ)| *
          (n : ℝ) ^ (-(((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) + (2 * δ : ℂ))).re ≤ 1 := by
        calc |(ArithmeticFunction.moebius n : ℝ)| * _
            ≤ 1 * 1 := mul_le_mul hmu hrp (Real.rpow_nonneg hn0.le _) zero_le_one
          _ = 1 := one_mul 1
      exact mul_le_of_le_one_left (abs_nonneg _) hprod
    refine (((hbase_int 0 (by norm_num)).const_mul 2).add (hIz_int.const_mul (2 * B_A ^ 2))).mono'
      (hM_cont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_div, div_pow, hs_norm_sq]
    have htri : ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) *
        (rieszMoebiusSum δ N ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - rieszMoebiusSum δ N 1)‖ ≤
        1 + ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ * B_A := by
      calc ‖1 - _‖ ≤ ‖(1 : ℂ)‖ + ‖_‖ := norm_sub_le _ _
        _ = 1 + ‖riemannZeta _‖ * ‖_‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + ‖riemannZeta _‖ * B_A := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hBA_bound ξ) (norm_nonneg _))
    have hnum : ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) *
        (rieszMoebiusSum δ N ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - rieszMoebiusSum δ N 1)‖ ^ 2 ≤
        2 + 2 * B_A ^ 2 * ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 := by
      nlinarith only [htri, norm_nonneg (1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) *
        (rieszMoebiusSum δ N ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) - rieszMoebiusSum δ N 1)),
        sq_nonneg (1 - ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ * B_A)]
    calc ‖1 - _‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)
        ≤ (2 + 2 * B_A ^ 2 * ‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2) / (1 / 4 + (2 * π * ξ) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * ((|2 * π * ξ| + 2) ^ (0 : ℝ) / (1 / 4 + (2 * π * ξ) ^ 2)) +
            2 * B_A ^ 2 * (‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)) := by
          rw [Real.rpow_zero]; ring
  -- Step 5: Apply Mellin-Plancherel and 4-term bound!
  have hplanch : dist (memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ))) f ^ 2 = ∫ ξ : ℝ, ‖M ξ‖ ^ 2 := by
    rw [hdist_sq]
    exact mellin_plancherel_Ioc hh_meas hh_bdd hM_L2
  have h4sq : ∀ a b c d : ℂ, ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := fun a b c d => by
    have h1 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
      linarith only [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
    nlinarith only [h1, norm_nonneg (a + b + c + d), sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖),
      sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]
  have hinv1 : ‖invZeta (1 + (2 * δ : ℂ))‖ ≤ 2 * δ := norm_invZeta_one_add_le hδ0
  have herr1 : ‖rieszMoebiusSum δ N 1 - invZeta (1 + (2 * δ : ℂ))‖ ≤ C_R * (N : ℝ) ^ (-δ) * (2 : ℝ) ^ (1 / 8 : ℝ) := by
    simpa using hC_R N hN2 1 (by norm_num)
  have hM_bound : ∀ ξ : ℝ, ‖M ξ‖ ^ 2 ≤
      4 * (‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
            riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)) +
      4 * (C_R ^ 2 * (N : ℝ) ^ (-(2 * δ))) *
        (‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) / (1 / 4 + (2 * π * ξ) ^ 2)) +
      4 * ((2 * δ) ^ 2 + C_R ^ 2 * (N : ℝ) ^ (-(2 * δ)) * 2) *
        (‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)) := fun ξ => by
    let s : ℂ := (1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I
    rw [show M ξ = (1 - riemannZeta s * (rieszMoebiusSum δ N s - rieszMoebiusSum δ N 1)) / s from hmellin_h ξ]
    rw [norm_div, div_pow, hs_norm_sq]
    have hs2δ_ne1 : s + (2 * δ : ℂ) ≠ 1 := fun h0 => by have := congrArg re h0; simp [s] at this; linarith
    have hs2δ_eq : s + (2 * δ : ℂ) = (1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I := by dsimp [s]; ring
    have hsplit : 1 - riemannZeta s * (rieszMoebiusSum δ N s - rieszMoebiusSum δ N 1) =
        (1 - riemannZeta s / riemannZeta (s + (2 * δ : ℂ))) +
        (-(riemannZeta s * (rieszMoebiusSum δ N s - invZeta (s + (2 * δ : ℂ))))) +
        (riemannZeta s * invZeta (1 + (2 * δ : ℂ))) +
        (riemannZeta s * (rieszMoebiusSum δ N 1 - invZeta (1 + (2 * δ : ℂ)))) := by
      rw [invZeta, if_neg hs2δ_ne1, div_eq_mul_inv]; ring
    have h4 := h4sq (1 - riemannZeta s / riemannZeta (s + (2 * δ : ℂ)))
      (-(riemannZeta s * (rieszMoebiusSum δ N s - invZeta (s + (2 * δ : ℂ)))))
      (riemannZeta s * invZeta (1 + (2 * δ : ℂ)))
      (riemannZeta s * (rieszMoebiusSum δ N 1 - invZeta (1 + (2 * δ : ℂ))))
    rw [← hsplit, norm_neg, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow] at h4
    have herr_s := hC_R N hN2 s (by simp [s])
    have hs_im : s.im = 2 * π * ξ := by simp [s]
    rw [hs_im] at herr_s
    have hpowN : ((N : ℝ) ^ (-δ)) ^ 2 = (N : ℝ) ^ (-(2 * δ)) := by
      rw [sq, ← Real.rpow_add hN_pos]; ring_nf
    have hpow2 : ((|2 * π * ξ| + 2) ^ (1 / 8 : ℝ)) ^ 2 = (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) := by
      rw [sq, ← Real.rpow_add (by linarith [abs_nonneg (2 * π * ξ)])]; norm_num
    have hb2 : ‖rieszMoebiusSum δ N s - invZeta (s + (2 * δ : ℂ))‖ ^ 2 ≤
        C_R ^ 2 * (N : ℝ) ^ (-(2 * δ)) * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) := by
      calc ‖rieszMoebiusSum δ N s - invZeta (s + (2 * δ : ℂ))‖ ^ 2
          ≤ (C_R * (N : ℝ) ^ (-δ) * (|2 * π * ξ| + 2) ^ (1 / 8 : ℝ)) ^ 2 := by
            nlinarith only [herr_s, norm_nonneg (rieszMoebiusSum δ N s - invZeta (s + (2 * δ : ℂ)))]
        _ = C_R ^ 2 * ((N : ℝ) ^ (-δ)) ^ 2 * ((|2 * π * ξ| + 2) ^ (1 / 8 : ℝ)) ^ 2 := by ring
        _ = C_R ^ 2 * (N : ℝ) ^ (-(2 * δ)) * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) := by rw [hpowN, hpow2]
    have hb3 : ‖invZeta (1 + (2 * δ : ℂ))‖ ^ 2 ≤ (2 * δ) ^ 2 := by
      nlinarith only [hinv1, norm_nonneg (invZeta (1 + (2 * δ : ℂ)))]
    have hb4 : ‖rieszMoebiusSum δ N 1 - invZeta (1 + (2 * δ : ℂ))‖ ^ 2 ≤ C_R ^ 2 * (N : ℝ) ^ (-(2 * δ)) * 2 := by
      have h2le : ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 2 ≤ 2 := by
        rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 8 : ℝ) + 1 / 8 ≤ 1)).trans (by simp)
      calc ‖rieszMoebiusSum δ N 1 - invZeta (1 + (2 * δ : ℂ))‖ ^ 2
          ≤ (C_R * (N : ℝ) ^ (-δ) * (2 : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by
            nlinarith only [herr1, norm_nonneg (rieszMoebiusSum δ N 1 - invZeta (1 + (2 * δ : ℂ)))]
        _ = C_R ^ 2 * ((N : ℝ) ^ (-δ)) ^ 2 * ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
        _ = C_R ^ 2 * (N : ℝ) ^ (-(2 * δ)) * ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by rw [hpowN]
        _ ≤ C_R ^ 2 * (N : ℝ) ^ (-(2 * δ)) * 2 :=
            mul_le_mul_of_nonneg_left h2le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hN_pos.le _))
    have hnum : ‖1 - riemannZeta s * (rieszMoebiusSum δ N s - rieszMoebiusSum δ N 1)‖ ^ 2 ≤
        4 * ‖1 - riemannZeta s / riemannZeta (s + (2 * δ : ℂ))‖ ^ 2 +
        4 * (C_R ^ 2 * (N : ℝ) ^ (-(2 * δ))) * (‖riemannZeta s‖ ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ)) +
        4 * ((2 * δ) ^ 2 + C_R ^ 2 * (N : ℝ) ^ (-(2 * δ)) * 2) * ‖riemannZeta s‖ ^ 2 := by
      have hm2 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg ‖riemannZeta s‖)
      have hm3 := mul_le_mul_of_nonneg_left hb3 (sq_nonneg ‖riemannZeta s‖)
      have hm4 := mul_le_mul_of_nonneg_left hb4 (sq_nonneg ‖riemannZeta s‖)
      linarith only [h4, hm2, hm3, hm4]
    rw [hs2δ_eq] at hnum
    calc ‖1 - riemannZeta s * (rieszMoebiusSum δ N s - rieszMoebiusSum δ N 1)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)
        ≤ (4 * ‖1 - riemannZeta s / riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 +
            4 * (C_R ^ 2 * (N : ℝ) ^ (-(2 * δ))) * (‖riemannZeta s‖ ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ)) +
            4 * ((2 * δ) ^ 2 + C_R ^ 2 * (N : ℝ) ^ (-(2 * δ)) * 2) * ‖riemannZeta s‖ ^ 2) / (1 / 4 + (2 * π * ξ) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = _ := by ring
  have ht1_int : Integrable (fun ξ : ℝ =>
      ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
        riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)) := by
    have hcont_den : Continuous (fun ξ : ℝ => riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun ξ => by
        have hne1 : (1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I ≠ 1 := fun h => by
          have := congrArg re h; simp at this; linarith
        exact (differentiableAt_riemannZeta hne1).continuousAt.comp
          (f := fun ξ : ℝ => (1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) (by fun_prop)
    have hne0 : ∀ ξ : ℝ, riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) ≠ 0 := fun ξ =>
      zeta_ne_zero_of_half_lt_re hRH (by simp; linarith) (fun h => by have := congrArg re h; simp at this; linarith)
    refine (((hbase_int 0 (by norm_num)).const_mul 2).add ((hbase_int (1 / 4) (by norm_num)).const_mul (2 * C_rat ^ 2))).mono'
      ((((continuous_const.sub (hzeta_cont.div hcont_den hne0)).norm).pow 2).div (by fun_prop) fun ξ => by positivity).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hr := hC_rat δ hδ0 hδ_le (2 * π * ξ)
    have htri : ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
        riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ≤
        1 + C_rat * (|2 * π * ξ| + 2) ^ (1 / 8 : ℝ) := by
      calc ‖1 - _‖ ≤ ‖(1 : ℂ)‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ 1 + C_rat * (|2 * π * ξ| + 2) ^ (1 / 8 : ℝ) := by rw [norm_one]; linarith only [hr]
    have hpow : ((|2 * π * ξ| + 2) ^ (1 / 8 : ℝ)) ^ 2 = (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) := by
      rw [sq, ← Real.rpow_add (by linarith [abs_nonneg (2 * π * ξ)])]; norm_num
    have hnum : ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
        riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 ≤
        2 + 2 * C_rat ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) := by
      have hsq : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 + v → u ^ 2 ≤ 2 + 2 * v ^ 2 := fun u v hu huv =>
        (by nlinarith only [hu, huv] : u ^ 2 ≤ (1 + v) ^ 2).trans (by linarith only [sq_nonneg (1 - v)])
      have h1 := hsq _ (C_rat * (|2 * π * ξ| + 2) ^ (1 / 8 : ℝ)) (norm_nonneg _) htri
      rw [mul_pow, hpow] at h1
      linarith only [h1]
    calc ‖1 - _‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)
        ≤ (2 + 2 * C_rat ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ)) / (1 / 4 + (2 * π * ξ) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * ((|2 * π * ξ| + 2) ^ (0 : ℝ) / (1 / 4 + (2 * π * ξ) ^ 2)) +
            2 * C_rat ^ 2 * ((|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) / (1 / 4 + (2 * π * ξ) ^ 2)) := by
          rw [Real.rpow_zero]; ring
  have hM_sq_int : Integrable (fun ξ : ℝ => ‖M ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hM_L2.aestronglyMeasurable).mp hM_L2
  have hrhs_int : Integrable (fun ξ : ℝ =>
      4 * (‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
            riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)) +
      4 * (C_R ^ 2 * (N : ℝ) ^ (-(2 * δ))) *
        (‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) / (1 / 4 + (2 * π * ξ) ^ 2)) +
      4 * ((2 * δ) ^ 2 + C_R ^ 2 * (N : ℝ) ^ (-(2 * δ)) * 2) *
        (‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2))) :=
    ((ht1_int.const_mul 4).add (hIz_err_int.const_mul _)).add (hIz_int.const_mul _)
  have hdist_sq_lt : dist (memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ))) f ^ 2 < ε ^ 2 := by
    rw [hplanch]
    have hmono := integral_mono hM_sq_int hrhs_int hM_bound
    have h12_int : Integrable (fun ξ : ℝ =>
        4 * (‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
              riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)) +
        4 * (C_R ^ 2 * (N : ℝ) ^ (-(2 * δ))) *
          (‖riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 * (|2 * π * ξ| + 2) ^ (1 / 4 : ℝ) / (1 / 4 + (2 * π * ξ) ^ 2))) :=
      (ht1_int.const_mul 4).add (hIz_err_int.const_mul _)
    rw [integral_add h12_int (hIz_int.const_mul _),
      integral_add (ht1_int.const_mul 4) (hIz_err_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have hsum_eq : 4 * (∫ ξ : ℝ, ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
            riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)) +
          4 * (C_R ^ 2 * (N : ℝ) ^ (-(2 * δ))) * I_err +
          4 * ((2 * δ) ^ 2 + C_R ^ 2 * (N : ℝ) ^ (-(2 * δ)) * 2) * I_z =
        (4 * (∫ ξ : ℝ, ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
            riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)) +
          4 * ((2 * δ) ^ 2 * I_z)) + K_N * (N : ℝ) ^ (-(2 * δ)) := by
      dsimp [K_N]; ring
    have hmono' : ∫ ξ : ℝ, ‖M ξ‖ ^ 2 ≤
        (4 * (∫ ξ : ℝ, ‖1 - riemannZeta ((1 / 2 : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I) /
            riemannZeta ((1 / 2 : ℂ) + (2 * δ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 / (1 / 4 + (2 * π * ξ) ^ 2)) +
          4 * ((2 * δ) ^ 2 * I_z)) + K_N * (N : ℝ) ^ (-(2 * δ)) := by
      rw [← hsum_eq]; exact hmono
    linarith
  nlinarith [dist_nonneg (x := memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ))) (y := f)]

end PlancherelAndApprox

section DenseOfOneInClosure

def BNSubmodule : Submodule ℝ (Lp ℝ 2 μIoc) where
  carrier := BNSet
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun ν => Fin.elim0 ν, by simp, by simp [RiemannHypothesis.fractScalarInvSumL2]⟩
  add_mem' := by
    rintro f₁ f₂ ⟨n₁, c₁, θ₁, hθ₁, hs₁, rfl⟩ ⟨n₂, c₂, θ₂, hθ₂, hs₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append θ₁ θ₂, ?_, ?_, ?_⟩
    · intro ν
      refine Fin.addCases (fun i => ?_) (fun j => ?_) ν
      · simpa [Fin.append_left] using hθ₁ i
      · simpa [Fin.append_right] using hθ₂ j
    · rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, hs₁, hs₂]
    · simp only [RiemannHypothesis.fractScalarInvSumL2, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  smul_mem' := by
    rintro a f ⟨n, c, θ, hθ, hs, rfl⟩
    refine ⟨n, fun ν => a * c ν, θ, hθ, ?_, ?_⟩
    · calc ∑ ν : Fin n, (a * c ν) * θ ν = a * ∑ ν : Fin n, c ν * θ ν := by rw [Finset.mul_sum]; congr 1 with ν; ring
        _ = 0 := by rw [hs, mul_zero]
    · simp only [RiemannHypothesis.fractScalarInvSumL2, Finset.smul_sum, mul_smul]

lemma indicator_Ioc_mem_closure_BNSet (hone : memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ)) ∈ closure BNSet)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := α)) (by finiteness) (1 : ℝ) ∈ closure BNSet := by
  rw [Metric.mem_closure_iff] at hone ⊢
  intro ε hε
  obtain ⟨f, ⟨n, c, θ, hθ, hsum, rfl⟩, hdist⟩ := hone ε hε
  let θ' : Fin n → ℝ := fun ν => α * θ ν
  have hθ' : ∀ ν, θ' ν ∈ Ioc (0 : ℝ) 1 := fun ν =>
    ⟨mul_pos hα0 (hθ ν).1, mul_le_one₀ hα1 (hθ ν).1.le (hθ ν).2⟩
  have hsum' : ∑ ν, c ν * θ' ν = 0 := by
    dsimp [θ']
    calc ∑ ν, c ν * (α * θ ν) = α * ∑ ν, c ν * θ ν := by rw [Finset.mul_sum]; congr 1 with ν; ring
      _ = 0 := by rw [hsum, mul_zero]
  let f' : Lp ℝ 2 μIoc := RiemannHypothesis.fractScalarInvSumL2 n c θ'
  refine ⟨f', ⟨n, c, θ', hθ', hsum', rfl⟩, ?_⟩
  have hsum_ae : ∀ (ψ : Fin n → ℝ),
      ((RiemannHypothesis.fractScalarInvSumL2 n c ψ : Lp ℝ 2 μIoc) : ℝ → ℝ) =ᵐ[μIoc]
        fun x => ∑ ν : Fin n, c ν * Int.fract (ψ ν / x) := fun ψ => by
    dsimp [RiemannHypothesis.fractScalarInvSumL2]
    have aux : ∀ (S : Finset (Fin n)),
        ((∑ ν ∈ S, c ν • (RiemannHypothesis.fractScalarInv_memLp2 (ψ ν)).toLp _ : Lp ℝ 2 μIoc) : ℝ → ℝ) =ᵐ[μIoc]
          fun x => ∑ ν ∈ S, c ν * Int.fract (ψ ν / x) := fun S => by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℝ 2 μIoc] with x hx
        exact hx
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • (RiemannHypothesis.fractScalarInv_memLp2 (ψ a)).toLp _)
            (∑ ν ∈ s, c ν • (RiemannHypothesis.fractScalarInv_memLp2 (ψ ν)).toLp _),
          Lp.coeFn_smul (c a) ((RiemannHypothesis.fractScalarInv_memLp2 (ψ a)).toLp _),
          (RiemannHypothesis.fractScalarInv_memLp2 (ψ a)).coeFn_toLp, ih] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert ha]
        rfl
    exact aux Finset.univ
  have hnorm_sq_1 : dist (memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ)))
      (RiemannHypothesis.fractScalarInvSumL2 n c θ) ^ 2 =
      ∫ x in Ioc (0 : ℝ) 1, (1 - ∑ ν : Fin n, c ν * Int.fract (θ ν / x)) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ)))
        (RiemannHypothesis.fractScalarInvSumL2 n c θ), memLp_one_Ioc.coeFn_toLp, hsum_ae θ] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hnorm_sq_2 : dist (indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := α)) (by finiteness) (1 : ℝ)) f' ^ 2 =
      ∫ x in Ioc (0 : ℝ) 1, ((Ioc (0 : ℝ) α).indicator (fun _ => (1 : ℝ)) x - ∑ ν : Fin n, c ν * Int.fract (θ' ν / x)) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := α)) (by finiteness) (1 : ℝ)) f',
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc (a := (0 : ℝ)) (b := α)) (hμs := by finiteness) (c := (1 : ℝ)),
      hsum_ae θ'] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hvanish : ∀ x ∈ Ioc (0 : ℝ) 1,
      ((Ioc (0 : ℝ) α).indicator (fun _ => (1 : ℝ)) x - ∑ ν : Fin n, c ν * Int.fract (θ' ν / x)) ^ 2 =
      (Ioc (0 : ℝ) α).indicator (fun y => (1 - ∑ ν : Fin n, c ν * Int.fract (θ ν / (y / α))) ^ 2) x := fun x hx => by
    by_cases hxa : x ∈ Ioc (0 : ℝ) α
    · simp only [hxa, indicator_of_mem]
      congr 2; refine Finset.sum_congr rfl fun ν _ => ?_
      dsimp [θ']; rw [div_div_eq_mul_div, mul_comm α]
    · simp only [hxa, indicator_of_notMem, not_false_eq_true]
      have hxgt : α < x := by
        simp only [mem_Ioc, hx.1, true_and, not_le] at hxa; exact hxa
      have hfr : ∀ ν : Fin n, Int.fract (θ' ν / x) = α * θ ν / x := fun ν => by
        dsimp [θ']
        have hlt1 : α * θ ν / x < 1 := by
          rw [div_lt_one hx.1]
          calc α * θ ν ≤ α * 1 := mul_le_mul_of_nonneg_left (hθ ν).2 hα0.le
            _ = α := mul_one α
            _ < x := hxgt
        exact Int.fract_eq_self.mpr ⟨div_nonneg (mul_nonneg hα0.le (hθ ν).1.le) hx.1.le, hlt1⟩
      simp_rw [hfr]
      have hzero : ∑ ν : Fin n, c ν * (α * θ ν / x) = 0 := by
        calc ∑ ν : Fin n, c ν * (α * θ ν / x)
            = (α / x) * ∑ ν : Fin n, c ν * θ ν := by rw [Finset.mul_sum]; congr 1 with ν; ring
          _ = 0 := by rw [hsum, mul_zero]
      rw [hzero]; ring
  have hint_eq : ∫ x in Ioc (0 : ℝ) 1,
      ((Ioc (0 : ℝ) α).indicator (fun _ => (1 : ℝ)) x - ∑ ν : Fin n, c ν * Int.fract (θ' ν / x)) ^ 2 =
      α * ∫ u in Ioc (0 : ℝ) 1, (1 - ∑ ν : Fin n, c ν * Int.fract (θ ν / u)) ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioc hvanish,
      integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right hα1)]
    have himg : (fun u : ℝ => α * u) '' Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) α := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨mul_pos hα0 hu.1, by nlinarith [hu.2]⟩
      · rintro ⟨hx0, hxa⟩; refine ⟨x / α, ⟨div_pos hx0 hα0, (div_le_one hα0).mpr hxa⟩, mul_div_cancel₀ x hα0.ne'⟩
    have hdiff : ∀ u ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => α * t) α (Ioc 0 1) u := fun u _ => by
      simpa using ((hasDerivAt_id u).const_mul α).hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ => α * t) (Ioc (0 : ℝ) 1) := fun a _ b _ h => mul_left_cancel₀ hα0.ne' h
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hdiff hinj]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    rw [abs_of_pos hα0, smul_eq_mul, mul_div_cancel_left₀ u hα0.ne']
  have hsq_le : dist (indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := α)) (by finiteness) (1 : ℝ)) f' ^ 2 < ε ^ 2 := by
    rw [hnorm_sq_2, hint_eq, ← hnorm_sq_1]
    have hlt : dist (memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ))) (RiemannHypothesis.fractScalarInvSumL2 n c θ) ^ 2 < ε ^ 2 := by
      nlinarith [dist_nonneg (x := memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ))) (y := RiemannHypothesis.fractScalarInvSumL2 n c θ)]
    calc α * dist (memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ))) (RiemannHypothesis.fractScalarInvSumL2 n c θ) ^ 2
        ≤ 1 * dist (memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ))) (RiemannHypothesis.fractScalarInvSumL2 n c θ) ^ 2 :=
          mul_le_mul_of_nonneg_right hα1 (sq_nonneg _)
      _ < ε ^ 2 := by linarith
  nlinarith [dist_nonneg (x := indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := α)) (by finiteness) (1 : ℝ)) (y := f')]

lemma dense_BNSet_of_one_mem_closure (hone : memLp_one_Ioc.toLp (fun _ : ℝ => (1 : ℝ)) ∈ closure BNSet) :
    Dense BNSet := by
  let K : Submodule ℝ (Lp ℝ 2 μIoc) := BNSubmodule.topologicalClosure
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 μIoc)) := BNSubmodule.isClosed_topologicalClosure
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_eq_top : K = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro g hg
    rw [Submodule.mem_bot]
    have hIoc_zero : ∀ α ∈ Ioc (0 : ℝ) 1, ∫ x in Ioc (0 : ℝ) α, g x ∂μIoc = 0 := fun α hα => by
      have hmem : indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := α)) (by finiteness) (1 : ℝ) ∈ K :=
        indicator_Ioc_mem_closure_BNSet hone hα.1 hα.2
      have hperp := hg _ hmem
      rwa [L2.inner_indicatorConstLp_one (measurableSet_Ioc (a := (0 : ℝ)) (b := α)) (by finiteness) g] at hperp
    have hIic_zero : ∀ a : ℝ, ∫ x in Iic a, g x ∂μIoc = 0 := fun a => by
      by_cases ha0 : a ≤ 0
      · have hempty : Iic a ∩ Ioc (0 : ℝ) 1 = ∅ := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2 _; linarith
        rw [Measure.restrict_restrict measurableSet_Iic, hempty, Measure.restrict_empty, integral_zero_measure]
      · have ha0' : 0 < a := lt_of_not_ge ha0
        by_cases ha1 : a ≤ 1
        · have heq : Iic a ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) a := by
            ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
            exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ha1⟩⟩
          rw [Measure.restrict_restrict measurableSet_Iic, heq]
          have h := hIoc_zero a ⟨ha0', ha1⟩
          rwa [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc_right ha1)] at h
        · have ha1' : 1 < a := lt_of_not_ge ha1
          have heq : Iic a ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) 1 := by
            ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]; exact ⟨fun h => h.2, fun h => ⟨h.2.trans ha1'.le, h⟩⟩
          rw [Measure.restrict_restrict measurableSet_Iic, heq]
          simpa [μIoc, Measure.restrict_restrict measurableSet_Ioc] using hIoc_zero 1 ⟨zero_lt_one, le_rfl⟩
    have hg_int : Integrable g μIoc := (Lp.memLp g).integrable one_le_two
    have huniv_zero : ∫ x, g x ∂μIoc = 0 := by
      have h1 := hIic_zero 1
      rw [Measure.restrict_restrict measurableSet_Iic,
        show Iic (1 : ℝ) ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) 1 by ext x; simp] at h1
      exact h1
    have hall : ∀ s : Set ℝ, MeasurableSet s → ∫ x in s, g x ∂μIoc = 0 := fun s hs => by
      induction s, hs using MeasurableSpace.induction_on_inter (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic with
      | empty => simp
      | basic t ht =>
        rcases ht with ⟨a, rfl⟩
        exact hIic_zero a
      | compl t ht iht =>
        have hadd := integral_add_compl ht hg_int
        linarith
      | iUnion f hdisj hf ihf =>
        rw [integral_iUnion hf hdisj hg_int.integrableOn]
        simp [ihf]
    have hae0 : (g : ℝ → ℝ) =ᵐ[μIoc] 0 :=
      hg_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => hall s hs
    exact Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 μIoc).symm)
  intro f
  have hmem : f ∈ (K : Set (Lp ℝ 2 μIoc)) := by rw [hK_eq_top]; trivial
  exact hmem

end DenseOfOneInClosure

theorem beurling_nyman_criterion :
    type_of% @RiemannHypothesis.beurling_nyman_criterion := by
  have hset : { RiemannHypothesis.fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Ioc (0 : ℝ) 1) (h : ∑ ν, c ν * θ ν = 0) } = BNSet := by
    ext f; simp only [BNSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨n, c, θ, h1, h2, h3⟩ => ⟨n, c, θ, h1, h2, h3⟩,
      fun ⟨n, c, θ, h1, h2, h3⟩ => ⟨n, c, θ, h1, h2, h3⟩⟩
  rw [hset]
  exact ⟨fun hRH => dense_BNSet_of_one_mem_closure (one_mem_closure_BNSet hRH), rh_of_dense⟩

end OMA_BN

theorem OMA.solution : type_of% @RiemannHypothesis.beurling_nyman_criterion :=
  OMA_BN.beurling_nyman_criterion
