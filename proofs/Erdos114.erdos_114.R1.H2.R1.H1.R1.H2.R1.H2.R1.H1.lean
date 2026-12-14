import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1`
(affine shift identity for the exterior coefficient contour integral).
-/

namespace Erdos114R1H1H1H1H2H1

open Polynomial MeasureTheory Real

private lemma circle_mean_eq_of_differentiableOn_annulus {F : ℂ → ℂ} {a b : ℝ}
    (ha : 0 < a)
    (hF : DifferentiableOn ℂ F {ω : ℂ | a < ‖ω‖ ∧ ‖ω‖ < b})
    {R₁ R₂ : ℝ} (hR₁ : R₁ ∈ Set.Ioo a b) (hR₂ : R₂ ∈ Set.Ioo a b) :
    ∫ θ in (0 : ℝ)..(2 * π), F ((R₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * π), F ((R₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let U : Set ℂ := {ω : ℂ | a < ‖ω‖ ∧ ‖ω‖ < b}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hderivF_cont : ContinuousOn (deriv F) U :=
    (hF.deriv hU_open).continuousOn
  let g : ℝ → ℂ := fun R =>
    ∫ θ in Set.Ioc (0 : ℝ) (2 * π), F ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hg_deriv : ∀ R₀ ∈ Set.Ioo a b, HasDerivAt g 0 R₀ := by
    intro R₀ hR₀
    let δ : ℝ := min (R₀ - a) (b - R₀) / 2
    have hδ : 0 < δ := by
      have : 0 < min (R₀ - a) (b - R₀) := lt_min (by linarith [hR₀.1]) (by linarith [hR₀.2])
      dsimp [δ]; linarith
    let K : Set ℂ := {ω : ℂ | R₀ - δ ≤ ‖ω‖ ∧ ‖ω‖ ≤ R₀ + δ}
    have hKU : K ⊆ U := by
      intro ω hω
      have h1 : δ ≤ (R₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (R₀ - a) (b - R₀)]
      have h2 : δ ≤ (b - R₀) / 2 := by dsimp [δ]; linarith [min_le_right (R₀ - a) (b - R₀)]
      exact ⟨by linarith [hω.1, hR₀.1], by linarith [hω.2, hR₀.2]⟩
    have hK_compact : IsCompact K := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (R₀ + δ)) ?_ ?_
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      · intro ω hω; rw [Metric.mem_closedBall, dist_zero_right]; exact hω.2
    obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hderivF_cont.mono hKU)
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
    have hmemK : ∀ x ∈ Metric.ball R₀ δ, ∀ θ : ℝ,
        (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ K := by
      intro x hx θ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hxpos : 0 < x := by
        have h1 : δ ≤ (R₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (R₀ - a) (b - R₀)]
        linarith [hR₀.1]
      have hnorm : ‖(x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = x := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hxpos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by rw [hnorm]; linarith, by rw [hnorm]; linarith⟩
    have hhasDeriv : ∀ x ∈ Metric.ball R₀ δ, ∀ θ : ℝ,
        HasDerivAt (fun r : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Complex.exp ((θ : ℂ) * Complex.I) *
            deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) x := by
      intro x hx θ
      have hUmem : (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U := hKU (hmemK x hx θ)
      have hFd : HasDerivAt F (deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        (hF.differentiableAt (hU_open.mem_nhds hUmem)).hasDerivAt
      have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (Complex.exp ((θ : ℂ) * Complex.I))
      have hcomp2 := (hFd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin
      exact hcomp2.congr_deriv (by
        change (ContinuousLinearMap.toSpanSingleton ℂ
          (deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) (Complex.exp ((θ : ℂ) * Complex.I)) = _
        simp [ContinuousLinearMap.toSpanSingleton_apply])
    have hball_nhds : Metric.ball R₀ δ ∈ nhds R₀ := Metric.ball_mem_nhds R₀ hδ
    have hF_meas : ∀ᶠ (x : ℝ) in nhds R₀,
        AEStronglyMeasurable (fun θ : ℝ => F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) μ := by
      filter_upwards [hball_nhds] with x hx
      have hcont : Continuous (fun θ : ℝ => F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hF.continuousOn.comp_continuous (by fun_prop) (fun θ => hKU (hmemK x hx θ))
      exact hcont.aestronglyMeasurable
    have hF_int : Integrable (fun θ : ℝ => F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) μ := by
      have hcont : Continuous (fun θ : ℝ => F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hF.continuousOn.comp_continuous (by fun_prop)
          (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ))
      exact hcont.integrableOn_Ioc
    have hF'_meas : AEStronglyMeasurable
        (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) μ := by
      have hcont : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        (by fun_prop : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))).mul
          (hderivF_cont.comp_continuous (by fun_prop)
            (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)))
      exact hcont.aestronglyMeasurable
    have h_bound : ∀ᵐ (θ : ℝ) ∂μ, ∀ x ∈ Metric.ball R₀ δ,
        ‖Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M := by
      refine ae_of_all _ fun θ x hx => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hM _ (hmemK x hx θ)
    have hbound_int : Integrable (fun _ : ℝ => M) μ :=
      continuous_const.integrableOn_Ioc
    have hdiff_ae : ∀ᵐ (θ : ℝ) ∂μ, ∀ x ∈ Metric.ball R₀ δ,
        HasDerivAt (fun r : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Complex.exp ((θ : ℂ) * Complex.I) *
            deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) x :=
      ae_of_all _ fun θ x hx => hhasDeriv x hx θ
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hF_meas hF_int
      hF'_meas h_bound hbound_int hdiff_ae).2
    have hzero : ∫ θ in Set.Ioc (0 : ℝ) (2 * π),
        Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      have hR0_pos : 0 < R₀ := lt_trans ha hR₀.1
      have hR0_ne : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0_pos.ne'
      let G : ℝ → ℂ := fun θ =>
        (Complex.I * (R₀ : ℂ))⁻¹ * F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hGd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π),
          HasDerivAt G (Complex.exp ((θ : ℂ) * Complex.I) *
            deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
        intro θ _
        have hUmem : (R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U :=
          hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)
        have hFd : HasDerivAt F (deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          (hF.differentiableAt (hU_open.mem_nhds hUmem)).hasDerivAt
        have hexp : HasDerivAt (fun t : ℝ => (R₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
            ((R₀ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
          have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
            have hc := ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ h1
            exact hc.congr_deriv (by
              change (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ((θ : ℂ) * Complex.I))) Complex.I = _
              simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm])
          exact h2.const_mul (R₀ : ℂ)
        have hcomp := ((hFd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hexp).const_mul (Complex.I * (R₀ : ℂ))⁻¹
        exact hcomp.congr_deriv (by
          change (Complex.I * (R₀ : ℂ))⁻¹ *
            ((ContinuousLinearMap.toSpanSingleton ℂ
              (deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
              ((R₀ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))) = _
          simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          field_simp [hI, hR0_ne])
      have hcont_int : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        (by fun_prop : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))).mul
          (hderivF_cont.comp_continuous (by fun_prop)
            (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
        (hcont_int.intervalIntegrable _ _)]
      simp only [G, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero]
      have hexp2pi : Complex.exp (2 * (π : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
      rw [show (2 : ℂ) * (π : ℂ) * Complex.I = 2 * (π : ℂ) * Complex.I from rfl, hexp2pi, sub_self]
    rw [hzero] at hmain
    exact hmain
  have hconst : g R₁ = g R₂ := by
    have hftc : ∫ _x in R₁..R₂, (0 : ℂ) = g R₂ - g R₁ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) intervalIntegrable_const
      have hx_in : x ∈ Set.Ioo a b := by
        rw [Set.uIcc] at hx
        exact ⟨lt_of_lt_of_le (lt_min hR₁.1 hR₂.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hR₁.2 hR₂.2)⟩
      exact hg_deriv x hx_in
    simp only [intervalIntegral.integral_zero] at hftc
    exact (sub_eq_zero.mp hftc.symm).symm
  simpa only [g, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] using hconst

private lemma circleIntegral_eq_I_mul {f : ℂ → ℂ} {R : ℝ} :
    circleIntegral f 0 R =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * π),
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  unfold circleIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [circleMap, zero_add, deriv_circleMap, smul_eq_mul]
  ring

private lemma circleIntegral_eq_of_differentiableOn_exterior {f : ℂ → ℂ} {a : ℝ}
    (ha : 0 < a) (hf : DifferentiableOn ℂ f {z : ℂ | a < ‖z‖})
    {R₁ R₂ : ℝ} (hR₁ : a < R₁) (hR₂ : a < R₂) :
    circleIntegral f 0 R₁ = circleIntegral f 0 R₂ := by
  let B : ℝ := max R₁ R₂ + 1
  have hF : DifferentiableOn ℂ (fun z : ℂ => z * f z) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < B} :=
    differentiableOn_id.mul (hf.mono fun _ h => h.1)
  have h1 : R₁ ∈ Set.Ioo a B := ⟨hR₁, lt_of_le_of_lt (le_max_left R₁ R₂) (by linarith)⟩
  have h2 : R₂ ∈ Set.Ioo a B := ⟨hR₂, lt_of_le_of_lt (le_max_right R₁ R₂) (by linarith)⟩
  rw [circleIntegral_eq_I_mul, circleIntegral_eq_I_mul,
    circle_mean_eq_of_differentiableOn_annulus ha hF h1 h2]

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

private lemma monic_deriv_div_pow_sub_one_le {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdp : p.natDegree = n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖p.derivative.eval z / ((n : ℂ) * z ^ (n - 1)) - 1‖ ≤
      (∑ k ∈ Finset.range n, ‖p.coeff k‖) / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_ne : (n : ℂ) * z ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz_ne)
  have hdeg_lt : p.derivative.natDegree < n := by
    calc p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
      _ < n := by omega
  have heval : p.derivative.eval z =
      (∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℂ) * p.coeff (k + 1) * z ^ k) +
        (n : ℂ) * z ^ (n - 1) := by
    rw [Polynomial.eval_eq_sum_range' hdeg_lt]
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_derivative]
      push_cast
      ring
    · rw [Polynomial.coeff_derivative]
      have h1 : n - 1 + 1 = n := by omega
      have h1c : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast h1
      have hlc : p.coeff n = 1 := by
        simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
      rw [h1, hlc, h1c]
      ring
  have hsub : p.derivative.eval z / ((n : ℂ) * z ^ (n - 1)) - 1 =
      (∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℂ) * p.coeff (k + 1) * z ^ k) /
        ((n : ℂ) * z ^ (n - 1)) := by
    rw [heval, add_div, div_self hden_ne, add_sub_cancel_right]
  rw [hsub, norm_div, norm_mul, Complex.norm_natCast, norm_pow]
  have hsum_coeff : ∑ k ∈ Finset.range (n - 1), ‖p.coeff (k + 1)‖ ≤
      ∑ k ∈ Finset.range n, ‖p.coeff k‖ := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
    linarith [norm_nonneg (p.coeff 0)]
  have hsum : ‖∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℂ) * p.coeff (k + 1) * z ^ k‖ ≤
      (n : ℝ) * (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 2) := by
    calc ‖∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℂ) * p.coeff (k + 1) * z ^ k‖
        ≤ ∑ k ∈ Finset.range (n - 1), ‖((k + 1 : ℕ) : ℂ) * p.coeff (k + 1) * z ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n - 1), (n : ℝ) * ‖p.coeff (k + 1)‖ * ‖z‖ ^ (n - 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
          have hk_lt : k < n - 1 := Finset.mem_range.mp hk
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
          have hzk : ‖z‖ ^ k ≤ ‖z‖ ^ (n - 2) := pow_le_pow_right₀ hz (by omega)
          have h1 : ((k + 1 : ℕ) : ℝ) * ‖p.coeff (k + 1)‖ ≤ (n : ℝ) * ‖p.coeff (k + 1)‖ :=
            mul_le_mul_of_nonneg_right hk1 (norm_nonneg _)
          exact mul_le_mul h1 hzk (pow_nonneg hz_pos.le k) (by positivity)
      _ = (n : ℝ) * (∑ k ∈ Finset.range (n - 1), ‖p.coeff (k + 1)‖) * ‖z‖ ^ (n - 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (n : ℝ) * (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 2) := by
          gcongr
  have hpow : ‖z‖ ^ (n - 1) = ‖z‖ ^ (n - 2) * ‖z‖ := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  calc ‖∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℂ) * p.coeff (k + 1) * z ^ k‖ /
        ((n : ℝ) * ‖z‖ ^ (n - 1))
      ≤ ((n : ℝ) * (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 2)) /
        ((n : ℝ) * (‖z‖ ^ (n - 2) * ‖z‖)) := by
        rw [← hpow]
        exact div_le_div_of_nonneg_right hsum (by positivity)
    _ = (∑ k ∈ Finset.range n, ‖p.coeff k‖) / ‖z‖ := by
        have hne : ‖z‖ ^ (n - 2) ≠ 0 := pow_ne_zero _ hz_pos.ne'
        field_simp [hn_pos.ne', hne, hz_pos.ne']

private lemma differentiableOn_integrand {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdp : p.natDegree = n) (b : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => z ^ (n - 1) *
      (p.eval z / z ^ n) ^ b *
      (p.derivative.eval z / ((n : ℂ) * z ^ (n - 1))) ^ (1 / 2 : ℂ))
      {z : ℂ | (∑ k ∈ Finset.range n, ‖p.coeff k‖) + 1 < ‖z‖} := by
  set S : ℝ := ∑ k ∈ Finset.range n, ‖p.coeff k‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  intro z hz
  have hz1 : 1 ≤ ‖z‖ := by dsimp at hz; linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hS_div : S / ‖z‖ < 1 := (div_lt_one hz_pos).mpr (by dsimp at hz; linarith)
  have h1_slit : p.eval z / z ^ n ∈ Complex.slitPlane :=
    mem_slitPlane_of_norm_sub_one_lt
      (lt_of_le_of_lt (monic_eval_div_pow_sub_one_le (by omega) hp hdp hz1) hS_div)
  have h2_slit : p.derivative.eval z / ((n : ℂ) * z ^ (n - 1)) ∈ Complex.slitPlane :=
    mem_slitPlane_of_norm_sub_one_lt
      (lt_of_le_of_lt (monic_deriv_div_pow_sub_one_le hn hp hdp hz1) hS_div)
  have hd_pow : DifferentiableAt ℂ (fun w : ℂ => w ^ (n - 1)) z :=
    differentiableAt_id.pow (n - 1)
  have hd_q : DifferentiableAt ℂ (fun w : ℂ => p.eval w / w ^ n) z :=
    p.differentiableAt.div (differentiableAt_id.pow n) (pow_ne_zero n hz_ne)
  have hd_qd : DifferentiableAt ℂ (fun w : ℂ => p.derivative.eval w / ((n : ℂ) * w ^ (n - 1))) z :=
    p.derivative.differentiableAt.div
      ((differentiableAt_const _).mul (differentiableAt_id.pow (n - 1)))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz_ne))
  have hd_c1 : DifferentiableAt ℂ (fun w : ℂ => (p.eval w / w ^ n) ^ b) z :=
    hd_q.cpow_const h1_slit
  have hd_c2 : DifferentiableAt ℂ
      (fun w : ℂ => (p.derivative.eval w / ((n : ℂ) * w ^ (n - 1))) ^ (1 / 2 : ℂ)) z :=
    hd_qd.cpow_const h2_slit
  exact ((hd_pow.mul hd_c1).mul hd_c2).differentiableWithinAt

private lemma cpow_sub_eq_integral {A h b : ℂ}
    (hA : ‖A - 1‖ < 1 / 2) (hh : ‖h‖ < 1 / 2) :
    (A + h) ^ b - A ^ b =
      b * h * ∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1) := by
  have hslit : ∀ t ∈ Set.uIcc (0 : ℝ) 1, A + (t : ℂ) * h ∈ Complex.slitPlane := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    apply mem_slitPlane_of_norm_sub_one_lt
    have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact ht.2
    calc ‖A + (t : ℂ) * h - 1‖ = ‖(A - 1) + (t : ℂ) * h‖ := by ring_nf
      _ ≤ ‖A - 1‖ + ‖(t : ℂ) * h‖ := norm_add_le _ _
      _ = ‖A - 1‖ + ‖(t : ℂ)‖ * ‖h‖ := by rw [norm_mul]
      _ ≤ ‖A - 1‖ + 1 * ‖h‖ := by gcongr
      _ < 1 := by linarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (A + (s : ℂ) * h) ^ b)
        (b * h * (A + (t : ℂ) * h) ^ (b - 1)) t := by
    intro t ht
    have hcp := (Complex.hasStrictDerivAt_cpow_const (c := b) (hslit t ht)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ => A + (s : ℂ) * h) h t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const h).const_add A
    have hcomp := (hcp.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    exact hcomp.congr_deriv (by
      change (ContinuousLinearMap.toSpanSingleton ℂ (b * (A + (t : ℂ) * h) ^ (b - 1))) h = _
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring)
  have hcont : ContinuousOn (fun t : ℝ => b * h * (A + (t : ℂ) * h) ^ (b - 1)) (Set.uIcc 0 1) := by
    refine ContinuousOn.mul continuousOn_const ?_
    intro t ht
    have h1 : ContinuousAt (fun w : ℂ => w ^ (b - 1)) (A + (t : ℂ) * h) :=
      continuousAt_cpow_const (hslit t ht)
    have h2 : ContinuousAt (fun s : ℝ => A + (s : ℂ) * h) t := by fun_prop
    exact (ContinuousAt.comp (f := fun s : ℝ => A + (s : ℂ) * h)
      (g := fun w : ℂ => w ^ (b - 1)) h1 h2).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa using hftc.symm

end Erdos114R1H1H1H1H2H1

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn q Q hq hdq hQ hdQ m δ hδ hq_eq
  open Polynomial MeasureTheory Real Erdos114R1H1H1H1H2H1 in
  set b : ℂ := (1 - 1 / (n : ℂ)) / 2
  set s : ℝ := δ ^ (1 / (n : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hδ _
  have hs_pow : s ^ n = δ := by
    rw [show s = δ ^ (1 / (n : ℝ)) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hn0, Real.rpow_one]
  have hs_pow_c : (s : ℂ) ^ n = (δ : ℂ) := by exact_mod_cast hs_pow
  have hs_inv : δ ^ (-(1 / (n : ℝ))) = s⁻¹ := Real.rpow_neg hδ.le (1 / (n : ℝ))
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  set Sq : ℝ := ∑ k ∈ Finset.range n, ‖q.coeff k‖
  set SQ : ℝ := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hSq_nonneg : 0 ≤ Sq := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSQ_nonneg : 0 ≤ SQ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set Rq : ℝ := ∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1
  set RQ : ℝ := ∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1
  have hRq_eq : Rq = Sq + 2 := by
    have hlc : q.coeff n = 1 := by simpa [Polynomial.leadingCoeff, hdq] using hq.leadingCoeff
    simp only [Rq, Sq, Finset.sum_range_succ, hlc, norm_one]
    ring
  have hRQ_eq : RQ = SQ + 2 := by
    have hlc : Q.coeff n = 1 := by simpa [Polynomial.leadingCoeff, hdQ] using hQ.leadingCoeff
    simp only [RQ, SQ, Finset.sum_range_succ, hlc, norm_one]
    ring
  set fq : ℂ → ℂ := fun z => z ^ (n - 1) *
    (q.eval z / z ^ n) ^ b * (q.derivative.eval z / ((n : ℂ) * z ^ (n - 1))) ^ (1 / 2 : ℂ)
  set fQ : ℂ → ℂ := fun z => z ^ (n - 1) *
    (Q.eval z / z ^ n) ^ b * (Q.derivative.eval z / ((n : ℂ) * z ^ (n - 1))) ^ (1 / 2 : ℂ)
  have hfq_diff : DifferentiableOn ℂ fq {z : ℂ | Sq + 1 < ‖z‖} :=
    differentiableOn_integrand (by omega) hq hdq b
  have hfQ_diff : DifferentiableOn ℂ fQ {z : ℂ | SQ + 1 < ‖z‖} :=
    differentiableOn_integrand (by omega) hQ hdQ b
  have hq_eval : ∀ z : ℂ, q.eval z = m + (δ : ℂ) * Q.eval ((s : ℂ)⁻¹ * z) := by
    intro z
    rw [hq_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X, hs_inv, Complex.ofReal_inv]
  have hq_deriv_eval : ∀ z : ℂ,
      q.derivative.eval z = (s : ℂ) ^ (n - 1) * Q.derivative.eval ((s : ℂ)⁻¹ * z) := by
    intro z
    have hqd : q.derivative =
        C ((δ : ℂ) * (s : ℂ)⁻¹) * Q.derivative.comp (C (s : ℂ)⁻¹ * X) := by
      rw [hq_eq]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_C_mul, Polynomial.derivative_comp, Polynomial.derivative_X,
        mul_one, hs_inv, Complex.ofReal_inv]
      rw [Polynomial.C_mul]
      ring
    rw [hqd]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
    congr 1
    rw [← hs_pow_c]
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    field_simp [hs_ne]
  have hdiff_zero : circleIntegral fq 0 Rq -
      (2 * Real.pi * Complex.I * (b * m) + (δ : ℂ) * circleIntegral fQ 0 RQ) = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    set C0 : ℝ := 2 * Real.pi * (‖b * m‖ + 1)
    have hC0_pos : 0 < C0 := by positivity
    set ε0 : ℝ := min 1 (ε / (3 * C0))
    have hε0_pos : 0 < ε0 := lt_min one_pos (by positivity)
    have hε0_le1 : ε0 ≤ 1 := min_le_left _ _
    have hε0_le : ε0 ≤ ε / (3 * C0) := min_le_right _ _
    have hcont1 : ContinuousAt (fun u : ℂ => u ^ (b - 1)) 1 :=
      continuousAt_cpow_const (by simp [Complex.mem_slitPlane_iff])
    have hcont2 : ContinuousAt (fun u : ℂ => u ^ (1 / 2 : ℂ)) 1 :=
      continuousAt_cpow_const (by simp [Complex.mem_slitPlane_iff])
    rw [Metric.continuousAt_iff] at hcont1 hcont2
    obtain ⟨η1, hη1_pos, hη1⟩ := hcont1 ε0 hε0_pos
    obtain ⟨η2, hη2_pos, hη2⟩ := hcont2 ε0 hε0_pos
    set η : ℝ := min (min η1 η2) (1 / 2)
    have hη_pos : 0 < η := lt_min (lt_min hη1_pos hη2_pos) (by norm_num)
    have hη_le1 : η ≤ η1 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hη_le2 : η ≤ η2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
    set R : ℝ := max Rq (s * RQ) + 2 * s * SQ / η + 2 * (‖m‖ + 1) / η + 2
    have hR_gt_Rq : Sq + 1 < R := by
      have h1 : Rq ≤ max Rq (s * RQ) := le_max_left _ _
      have h2 : 0 ≤ 2 * s * SQ / η := by positivity
      have h3 : 0 ≤ 2 * (‖m‖ + 1) / η := by positivity
      linarith [hRq_eq]
    have hRs_gt_RQ : SQ + 1 < R / s := by
      rw [lt_div_iff₀ hs_pos]
      have h1 : s * RQ ≤ max Rq (s * RQ) := le_max_right _ _
      have h2 : 0 ≤ 2 * s * SQ / η := by positivity
      have h3 : 0 ≤ 2 * (‖m‖ + 1) / η := by positivity
      nlinarith [hRQ_eq]
    have hR_pos : 0 < R := by linarith
    have hR_ge1 : 1 ≤ R := by linarith
    have hRs_ge1 : 1 ≤ R / s := by linarith
    have hEq_q : circleIntegral fq 0 Rq = circleIntegral fq 0 R :=
      circleIntegral_eq_of_differentiableOn_exterior (by linarith) hfq_diff
        (by linarith [hRq_eq]) hR_gt_Rq
    have hEq_Q : circleIntegral fQ 0 RQ = circleIntegral fQ 0 (R / s) :=
      circleIntegral_eq_of_differentiableOn_exterior (by linarith) hfQ_diff
        (by linarith [hRQ_eq]) hRs_gt_RQ
    rw [hEq_q, hEq_Q, circleIntegral_eq_I_mul, circleIntegral_eq_I_mul]
    have hconst_int : 2 * (Real.pi : ℂ) * Complex.I * (b * m) =
        ∫ _θ in (0 : ℝ)..(2 * π), (Complex.I * (b * m)) := by
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      push_cast
      ring
    have hfq_cont : Continuous (fun θ : ℝ =>
        ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          fq ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      refine (by fun_prop : Continuous (fun θ : ℝ => (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).mul ?_
      refine hfq_diff.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
      change Sq + 1 < ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hR_gt_Rq
    have hfQ_cont : Continuous (fun θ : ℝ =>
        (((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          fQ (((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      refine (by fun_prop : Continuous (fun θ : ℝ => ((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).mul ?_
      refine hfQ_diff.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
      change SQ + 1 < ‖((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR_pos.le hs_pos.le),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hRs_gt_RQ
    have hcomb : Complex.I * (∫ θ in (0 : ℝ)..(2 * π),
          ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            fq ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
        (2 * Real.pi * Complex.I * (b * m) +
          (δ : ℂ) * (Complex.I * ∫ θ in (0 : ℝ)..(2 * π),
            (((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              fQ (((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        ∫ θ in (0 : ℝ)..(2 * π),
          (Complex.I * (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              fq ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
            ((δ : ℂ) * Complex.I * ((((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              fQ (((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
              Complex.I * (b * m))) := by
      have hint_rhs : IntervalIntegrable (fun θ : ℝ =>
          Complex.I * (b * m) +
            (δ : ℂ) * (Complex.I * ((((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              fQ (((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))) volume 0 (2 * π) :=
        (continuous_const.add ((hfQ_cont.const_mul _).const_mul _)).intervalIntegrable _ _
      rw [hconst_int, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_add intervalIntegrable_const
        (((hfQ_cont.const_mul _).const_mul _).intervalIntegrable _ _)]
      rw [← intervalIntegral.integral_sub ((hfq_cont.const_mul _).intervalIntegrable _ _) hint_rhs]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      ring
    rw [hcomb]
    have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * π),
        ‖Complex.I * (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            fq ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
          ((δ : ℂ) * Complex.I * ((((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            fQ (((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
            Complex.I * (b * m))‖ ≤ 3 * ε0 * (‖b * m‖ + 1) := by
      intro θ _
      set z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      set w : ℂ := ((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = R := by
        simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hw_norm : ‖w‖ = R / s := by
        simp only [w, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hR_pos.le hs_pos.le),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hw_eq : w = (s : ℂ)⁻¹ * z := by
        simp only [w, z, Complex.ofReal_div]
        field_simp [hs_ne]
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact hR_pos.ne')
      have hzn_ne : z ^ n ≠ 0 := pow_ne_zero n hz_ne
      have hwn_eq : (δ : ℂ) * w ^ n = z ^ n := by
        rw [hw_eq, mul_pow, inv_pow, ← hs_pow_c]
        field_simp [hs_ne]
      set A : ℂ := Q.eval w / w ^ n
      set B : ℂ := Q.derivative.eval w / ((n : ℂ) * w ^ (n - 1))
      set h : ℂ := m / z ^ n
      have hq_ratio : q.eval z / z ^ n = A + h := by
        rw [hq_eval z, ← hw_eq, add_div, ← hwn_eq]
        have h1 : (δ : ℂ) * Q.eval w / ((δ : ℂ) * w ^ n) = Q.eval w / w ^ n := by
          have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
          field_simp [hδ_ne]
        rw [h1, hwn_eq]
        ring
      have hqd_ratio : q.derivative.eval z / ((n : ℂ) * z ^ (n - 1)) = B := by
        rw [hq_deriv_eval z, ← hw_eq]
        have hz_sw : z = (s : ℂ) * w := by rw [hw_eq]; field_simp [hs_ne]
        rw [hz_sw, mul_pow]
        have hsn_ne : (s : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hs_ne
        dsimp only [B]
        field_simp [hsn_ne]
      have hA_bd : ‖A - 1‖ < η / 2 := by
        have h1 := monic_eval_div_pow_sub_one_le (by omega) hQ hdQ (by rw [hw_norm]; exact hRs_ge1)
        rw [hw_norm] at h1
        have h2 : SQ / (R / s) = s * SQ / R := by field_simp [hs_pos.ne', hR_pos.ne']
        have h3 : s * SQ / R < η / 2 := by
          rw [div_lt_iff₀ hR_pos]
          have hR_big : 2 * s * SQ / η < R := by
            have : 0 ≤ max Rq (s * RQ) := le_trans (by linarith [hRq_eq]) (le_max_left _ _)
            have : 0 ≤ 2 * (‖m‖ + 1) / η := by positivity
            linarith
          have hmul := mul_lt_mul_of_pos_left hR_big (by positivity : (0 : ℝ) < η / 2)
          have hsimp : η / 2 * (2 * s * SQ / η) = s * SQ := by field_simp [hη_pos.ne']
          linarith
        exact lt_of_le_of_lt (by simpa [A, SQ, h2] using h1) h3
      have hB_bd : ‖B - 1‖ < η / 2 := by
        have h1 := monic_deriv_div_pow_sub_one_le (by omega) hQ hdQ (by rw [hw_norm]; exact hRs_ge1)
        rw [hw_norm] at h1
        have h2 : SQ / (R / s) = s * SQ / R := by field_simp [hs_pos.ne', hR_pos.ne']
        have h3 : s * SQ / R < η / 2 := by
          rw [div_lt_iff₀ hR_pos]
          have hR_big : 2 * s * SQ / η < R := by
            have : 0 ≤ max Rq (s * RQ) := le_trans (by linarith [hRq_eq]) (le_max_left _ _)
            have : 0 ≤ 2 * (‖m‖ + 1) / η := by positivity
            linarith
          have hmul := mul_lt_mul_of_pos_left hR_big (by positivity : (0 : ℝ) < η / 2)
          have hsimp : η / 2 * (2 * s * SQ / η) = s * SQ := by field_simp [hη_pos.ne']
          linarith
        exact lt_of_le_of_lt (by simpa [B, SQ, h2] using h1) h3
      have hh_bd : ‖h‖ < η / 2 := by
        simp only [h, norm_div, norm_pow, hz_norm]
        have hRn : R ≤ R ^ n := by
          simpa using pow_le_pow_right₀ hR_ge1 (by omega : 1 ≤ n)
        have h1 : ‖m‖ / R ^ n ≤ ‖m‖ / R := div_le_div_of_nonneg_left (norm_nonneg m) hR_pos hRn
        have h2 : ‖m‖ / R < η / 2 := by
          rw [div_lt_iff₀ hR_pos]
          have hR_big : 2 * (‖m‖ + 1) / η < R := by
            have : 0 ≤ max Rq (s * RQ) := le_trans (by linarith [hRq_eq]) (le_max_left _ _)
            have : 0 ≤ 2 * s * SQ / η := by positivity
            linarith
          have hmul := mul_lt_mul_of_pos_left hR_big (by positivity : (0 : ℝ) < η / 2)
          have hsimp : η / 2 * (2 * (‖m‖ + 1) / η) = ‖m‖ + 1 := by field_simp [hη_pos.ne']
          linarith
        exact lt_of_le_of_lt h1 h2
      have hcpow := cpow_sub_eq_integral (b := b) (by linarith : ‖A - 1‖ < 1 / 2)
        (by linarith : ‖h‖ < 1 / 2)
      have hident : Complex.I * (z * fq z) - ((δ : ℂ) * Complex.I * (w * fQ w) + Complex.I * (b * m)) =
          Complex.I * (b * m) *
            (B ^ (1 / 2 : ℂ) * (∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1)) - 1) := by
        have hzz : z * z ^ (n - 1) = z ^ n := by
          rw [← pow_succ', show (n - 1) + 1 = n by omega]
        have hww : w * w ^ (n - 1) = w ^ n := by
          rw [← pow_succ', show (n - 1) + 1 = n by omega]
        have hfq_rw : z * fq z = z ^ n * (A + h) ^ b * B ^ (1 / 2 : ℂ) := by
          simp only [fq, hq_ratio, hqd_ratio]
          calc z * (z ^ (n - 1) * (A + h) ^ b * B ^ (1 / 2 : ℂ))
              = (z * z ^ (n - 1)) * (A + h) ^ b * B ^ (1 / 2 : ℂ) := by ring
            _ = z ^ n * (A + h) ^ b * B ^ (1 / 2 : ℂ) := by rw [hzz]
        have hfQ_rw : (δ : ℂ) * (w * fQ w) = z ^ n * A ^ b * B ^ (1 / 2 : ℂ) := by
          simp only [fQ]
          change (δ : ℂ) * (w * (w ^ (n - 1) * A ^ b * B ^ (1 / 2 : ℂ))) = _
          calc (δ : ℂ) * (w * (w ^ (n - 1) * A ^ b * B ^ (1 / 2 : ℂ)))
              = ((δ : ℂ) * (w * w ^ (n - 1))) * A ^ b * B ^ (1 / 2 : ℂ) := by ring
            _ = ((δ : ℂ) * w ^ n) * A ^ b * B ^ (1 / 2 : ℂ) := by rw [hww]
            _ = z ^ n * A ^ b * B ^ (1 / 2 : ℂ) := by rw [hwn_eq]
        have hdiff_eq : Complex.I * (z * fq z) - (δ : ℂ) * Complex.I * (w * fQ w) =
            Complex.I * (z ^ n * ((A + h) ^ b - A ^ b) * B ^ (1 / 2 : ℂ)) := by
          have h1 : (δ : ℂ) * Complex.I * (w * fQ w) = Complex.I * ((δ : ℂ) * (w * fQ w)) := by ring
          rw [h1, hfq_rw, hfQ_rw]
          ring
        have hzm : z ^ n * h = m := by
          simp only [h]
          field_simp [hzn_ne]
        calc Complex.I * (z * fq z) - ((δ : ℂ) * Complex.I * (w * fQ w) + Complex.I * (b * m))
            = (Complex.I * (z * fq z) - (δ : ℂ) * Complex.I * (w * fQ w)) - Complex.I * (b * m) := by ring
          _ = Complex.I * (z ^ n * ((A + h) ^ b - A ^ b) * B ^ (1 / 2 : ℂ)) - Complex.I * (b * m) := by
              rw [hdiff_eq]
          _ = Complex.I * (z ^ n * (b * h * ∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1)) *
                B ^ (1 / 2 : ℂ)) - Complex.I * (b * m) := by rw [hcpow]
          _ = Complex.I * (b * (z ^ n * h) * (B ^ (1 / 2 : ℂ) *
                ∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1))) - Complex.I * (b * m) := by ring
          _ = Complex.I * (b * m) *
                (B ^ (1 / 2 : ℂ) * (∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1)) - 1) := by
              rw [hzm]; ring
      rw [hident, norm_mul, norm_mul, Complex.norm_I, one_mul]
      have hB_cpow : ‖B ^ (1 / 2 : ℂ) - 1‖ ≤ ε0 := by
        have hdist : dist B 1 < η2 := by
          rw [Complex.dist_eq]
          linarith [hB_bd, hη_le2, hη_pos]
        have hres := hη2 hdist
        rw [Complex.dist_eq, Complex.one_cpow] at hres
        exact hres.le
      have hB_norm : ‖B ^ (1 / 2 : ℂ)‖ ≤ 2 := by
        have h1 : ‖B ^ (1 / 2 : ℂ)‖ ≤ ‖B ^ (1 / 2 : ℂ) - 1‖ + ‖(1 : ℂ)‖ := by
          simpa using norm_add_le (B ^ (1 / 2 : ℂ) - 1) 1
        simp only [norm_one] at h1
        linarith
      have hint_sub : ‖(∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1)) - 1‖ ≤ ε0 := by
        have h1 : (∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1)) - 1 =
            ∫ t in (0 : ℝ)..(1 : ℝ), ((A + (t : ℂ) * h) ^ (b - 1) - 1) := by
          have hcont_t : ContinuousOn (fun t : ℝ => (A + (t : ℂ) * h) ^ (b - 1)) (Set.uIcc 0 1) := by
            intro t ht
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
            have hslit_t : A + (t : ℂ) * h ∈ Complex.slitPlane := by
              apply mem_slitPlane_of_norm_sub_one_lt
              have ht_n : ‖(t : ℂ)‖ ≤ 1 := by
                rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
              calc ‖A + (t : ℂ) * h - 1‖ = ‖(A - 1) + (t : ℂ) * h‖ := by ring_nf
                _ ≤ ‖A - 1‖ + ‖(t : ℂ) * h‖ := norm_add_le _ _
                _ = ‖A - 1‖ + ‖(t : ℂ)‖ * ‖h‖ := by rw [norm_mul]
                _ ≤ ‖A - 1‖ + 1 * ‖h‖ := by gcongr
                _ < 1 := by linarith
            have hc1 : ContinuousAt (fun u : ℂ => u ^ (b - 1)) (A + (t : ℂ) * h) :=
              continuousAt_cpow_const hslit_t
            have hc2 : ContinuousAt (fun s : ℝ => A + (s : ℂ) * h) t := by fun_prop
            exact (ContinuousAt.comp (f := fun s : ℝ => A + (s : ℂ) * h)
              (g := fun u : ℂ => u ^ (b - 1)) hc1 hc2).continuousWithinAt
          rw [intervalIntegral.integral_sub hcont_t.intervalIntegrable intervalIntegrable_const,
            intervalIntegral.integral_const]
          simp
        rw [h1]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε0)
          (f := fun t : ℝ => (A + (t : ℂ) * h) ^ (b - 1) - 1) (a := 0) (b := 1) fun t ht => by
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
            have ht_n : ‖(t : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
            have hdist : dist (A + (t : ℂ) * h) 1 < η1 := by
              rw [Complex.dist_eq]
              calc ‖A + (t : ℂ) * h - 1‖ = ‖(A - 1) + (t : ℂ) * h‖ := by ring_nf
                _ ≤ ‖A - 1‖ + ‖(t : ℂ) * h‖ := norm_add_le _ _
                _ = ‖A - 1‖ + ‖(t : ℂ)‖ * ‖h‖ := by rw [norm_mul]
                _ ≤ ‖A - 1‖ + 1 * ‖h‖ := by gcongr
                _ < η := by linarith
                _ ≤ η1 := hη_le1
            have hres := hη1 hdist
            rw [Complex.dist_eq, Complex.one_cpow] at hres
            exact hres.le
        simpa using hbd
      have hfactor : ‖B ^ (1 / 2 : ℂ) * (∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1)) - 1‖ ≤
          3 * ε0 := by
        have hsplit : B ^ (1 / 2 : ℂ) * (∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1)) - 1 =
            B ^ (1 / 2 : ℂ) * ((∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1)) - 1) +
              (B ^ (1 / 2 : ℂ) - 1) := by ring
        rw [hsplit]
        calc ‖B ^ (1 / 2 : ℂ) * ((∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1)) - 1) +
              (B ^ (1 / 2 : ℂ) - 1)‖
            ≤ ‖B ^ (1 / 2 : ℂ) * ((∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1)) - 1)‖ +
              ‖B ^ (1 / 2 : ℂ) - 1‖ := norm_add_le _ _
          _ = ‖B ^ (1 / 2 : ℂ)‖ * ‖(∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1)) - 1‖ +
              ‖B ^ (1 / 2 : ℂ) - 1‖ := by rw [norm_mul]
          _ ≤ 2 * ε0 + ε0 := by gcongr
          _ = 3 * ε0 := by ring
      calc ‖b * m‖ * ‖B ^ (1 / 2 : ℂ) *
            (∫ t in (0 : ℝ)..(1 : ℝ), (A + (t : ℂ) * h) ^ (b - 1)) - 1‖
          ≤ (‖b * m‖ + 1) * (3 * ε0) := by gcongr; linarith
        _ = 3 * ε0 * (‖b * m‖ + 1) := by ring
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs : |2 * Real.pi - 0| = 2 * Real.pi := by
      rw [sub_zero, abs_of_pos (by positivity)]
    rw [habs] at hbd
    calc ‖∫ θ in (0 : ℝ)..(2 * π),
          (Complex.I * (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              fq ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
            ((δ : ℂ) * Complex.I * ((((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              fQ (((R / s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
              Complex.I * (b * m)))‖
        ≤ 3 * ε0 * (‖b * m‖ + 1) * (2 * Real.pi) := hbd
      _ = 3 * C0 * ε0 := by simp only [C0]; ring
      _ ≤ 3 * C0 * (ε / (3 * C0)) := by gcongr
      _ = ε := by field_simp [hC0_pos.ne']
  exact sub_eq_zero.mp hdiff_zero
