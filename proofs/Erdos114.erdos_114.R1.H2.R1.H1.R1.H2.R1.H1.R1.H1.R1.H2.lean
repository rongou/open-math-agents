import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2`
(`lem:exterior-coefficients` at `k = 1`, `3 ≤ n`)

For centered monic degree-`n` `q : ℂ[X]` (`3 ≤ n`) with critical values on the unit circle:
1. Construct the normalized exterior conformal map `φ : {|w| > 1} → {|q| > 1}` (`q (φ w) = w^n`)
   with `φ w = w * G w⁻¹` (`G 0 = 1`) and `g w = √(deriv φ w) = 1 + ∑_{k ≥ 1} c_k w^{-k}`
   where `‖hInt‖ = 2π * ‖c n‖`.
2. Let `D := C (n⁻¹) * q'`, `Q_q := C (n⁻¹) * (q^2 /ₘ D)`, `R_q := q^2 %ₘ D`, and
   `A₁ := C (1/2) * Q_q'`. Pull back `A₁` via `φ`: `H(w) := A₁.eval (φ w) * g w` is analytic
   on `{r₀ < ‖w‖}` with `w^{-n} H(w) → a = (1 + 1/n)/2` at `∞`, and integration by parts via
   `Q_q (φ w) = (1/n) w^{n+1} g(w)^2 - R_q(φ w)/q'(φ w)` identifies the `w^0` coefficient of
   `H` as `-b * c n` (`b = (1 - 1/n)/2`).
3. Apply Parseval on `Metric.sphere 0 r` (`r > 1`) and `curve_setIntegral_eq` to get
   `2π (a^2 + b^2 ‖c n‖^2) ≤ ∫_{|q| = r^n} ‖A₁.eval z‖^2 dμH[1]`.
4. Prove `lemniscateLength q < ⊤` and pass `r → 1⁺` via `regularFiberChart` and
   `arcSet_Q_r_measure_Ioo_le` to conclude
   `2π b^2 (‖hInt‖ / 2π)^2 ≤ ∫_{|q| = 1} ‖A₁.eval z‖^2 dμH[1] - 2π a^2`.
-/

namespace Erdos114ExtCoeffH2

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise

/- ## Section 1: Annular contour integral invariance and exterior integrand regularity -/

private lemma circle_mean_eq_of_differentiableOn_annulus {F : ℂ → ℂ} {a b : ℝ}
    (ha : 0 < a)
    (hF : DifferentiableOn ℂ F {ω : ℂ | a < ‖ω‖ ∧ ‖ω‖ < b})
    {R₁ R₂ : ℝ} (hR₁ : R₁ ∈ Set.Ioo a b) (hR₂ : R₂ ∈ Set.Ioo a b) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((R₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((R₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let U : Set ℂ := {ω : ℂ | a < ‖ω‖ ∧ ‖ω‖ < b}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hderivF_cont : ContinuousOn (deriv F) U :=
    (hF.deriv hU_open).continuousOn
  let g : ℝ → ℂ := fun R =>
    ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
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
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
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
    have hzero : ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hR0_pos : 0 < R₀ := lt_trans ha hR₀.1
      have hR0_ne : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0_pos.ne'
      let G : ℝ → ℂ := fun θ =>
        (Complex.I * (R₀ : ℂ))⁻¹ * F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hGd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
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
      have hexp2pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
      rw [show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I from rfl, hexp2pi, sub_self]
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
  simpa only [g, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hconst

private lemma circleIntegral_eq_I_mul {f : ℂ → ℂ} {R : ℝ} :
    circleIntegral f 0 R =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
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

private lemma circleIntegral_deriv_eq_zero {F : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hF : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt F (deriv F (circleMap c R θ)) (circleMap c R θ))
    (hint : IntervalIntegrable (fun θ : ℝ => deriv F (circleMap c R θ) * deriv (circleMap c R) θ) volume 0 (2 * Real.pi)) :
    (∮ z in C(c, R), deriv F z) = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun τ : ℝ => F (circleMap c R τ))
        (deriv F (circleMap c R θ) * deriv (circleMap c R) θ) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le Real.two_pi_pos.le] at hθ
    exact (hF θ hθ).comp θ ((hasDerivAt_circleMap c R θ).congr_deriv (deriv_circleMap c R θ).symm)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [circleIntegral, smul_eq_mul]
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap c R) θ * deriv F (circleMap c R θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv F (circleMap c R θ) * deriv (circleMap c R) θ from
    intervalIntegral.integral_congr fun θ _ => mul_comm _ _]
  rw [heq]
  simpa [sub_eq_zero] using ((periodic_circleMap c R).comp F).eq

private lemma circleIntegral_norm_le_const {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 ≤ R) (hf : ContinuousOn f (Metric.sphere c R))
    (hM : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) :
    ‖∮ z in C(c, R), f z‖ ≤ 2 * Real.pi * R * M := by
  have hle : ‖∮ z in C(c, R), f z‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (circleMap c R) θ * f (circleMap c R θ)‖ := by
    simpa [circleIntegral, smul_eq_mul] using
      (intervalIntegral.norm_integral_le_integral_norm
        (f := fun θ => deriv (circleMap c R) θ • f (circleMap c R θ)) Real.two_pi_pos.le)
  refine hle.trans ?_
  have hc_map : Continuous (fun θ : ℝ => f (circleMap c R θ)) :=
    hf.comp_continuous (continuous_circleMap c R) (fun θ => by simp [abs_of_nonneg hR])
  have hc_norm : Continuous (fun θ : ℝ => ‖deriv (circleMap c R) θ * f (circleMap c R θ)‖) := by
    have hc_deriv : Continuous (fun θ : ℝ => deriv (circleMap c R) θ) := by
      simp_rw [deriv_circleMap]
      exact (continuous_circleMap 0 R).mul continuous_const
    exact (hc_deriv.mul hc_map).norm
  have hint_bnd : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (circleMap c R) θ * f (circleMap c R θ)‖ ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), R * M := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hc_norm.intervalIntegrable _ _) (intervalIntegrable_const) ?_
    intro θ _
    rw [norm_mul, deriv_circleMap, norm_mul, norm_circleMap_zero, abs_of_nonneg hR, Complex.norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left (hM _ (by simp [abs_of_nonneg hR])) hR
  refine hint_bnd.trans_eq ?_
  simp [intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma circleIntegral_inv_eq_two_pi_I {R : ℝ} (hR : R ≠ 0) :
    (∮ w in C(0, R), w⁻¹) = 2 * Real.pi * Complex.I := by
  have heq : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 R) θ * (circleMap 0 R θ)⁻¹ =
      ∫ _ in (0 : ℝ)..(2 * Real.pi), Complex.I := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [deriv_circleMap, mul_right_comm, mul_inv_cancel₀ (circleMap_ne_center hR), one_mul]
  simpa [circleIntegral, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using heq

private lemma root_of_unity_gap {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hpow : ζ ^ n = 1)
    (hclose : ‖ζ - 1‖ < 1 / (n : ℝ)) : ζ = 1 := by
  by_contra hne
  have hsum : ∑ j ∈ Finset.range n, ζ ^ j = 0 := by
    have hmul : (ζ - 1) * ∑ j ∈ Finset.range n, ζ ^ j = ζ ^ n - 1 := mul_geom_sum ζ n
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hnorm_ζ : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h1
  have hpow_diff : ∀ j : ℕ, ‖ζ ^ j - 1‖ ≤ (j : ℝ) * ‖ζ - 1‖ := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      calc ‖ζ ^ (k + 1) - 1‖ = ‖ζ * (ζ ^ k - 1) + (ζ - 1)‖ := by ring_nf
        _ ≤ ‖ζ * (ζ ^ k - 1)‖ + ‖ζ - 1‖ := norm_add_le _ _
        _ = ‖ζ ^ k - 1‖ + ‖ζ - 1‖ := by rw [norm_mul, hnorm_ζ, one_mul]
        _ ≤ ((k : ℝ) * ‖ζ - 1‖) + ‖ζ - 1‖ := by gcongr
        _ = ((k + 1 : ℕ) : ℝ) * ‖ζ - 1‖ := by push_cast; ring
  have hlt : (n : ℝ) < (n : ℝ) := by
    calc (n : ℝ) = ‖(n : ℂ)‖ := by simp
      _ = ‖∑ j ∈ Finset.range n, (1 - ζ ^ j)‖ := by
          simp [Finset.sum_sub_distrib, hsum]
      _ ≤ ∑ j ∈ Finset.range n, ‖1 - ζ ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range n, ‖ζ ^ j - 1‖ := by simp only [norm_sub_rev]
      _ < ∑ _j ∈ Finset.range n, (1 : ℝ) := by
          refine Finset.sum_lt_sum (fun j hj => ?_) ⟨0, Finset.mem_range.mpr hn, by simp⟩
          have hj_lt : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hj)
          have h1 : ‖ζ ^ j - 1‖ ≤ (j : ℝ) * ‖ζ - 1‖ := hpow_diff j
          have h2 : (j : ℝ) * ‖ζ - 1‖ < (n : ℝ) * (1 / (n : ℝ)) :=
            (mul_le_mul_of_nonneg_right hj_lt.le (norm_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_left hclose (Nat.cast_pos.mpr hn))
          have h3 : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne')
          linarith
      _ = (n : ℝ) := by simp
  exact (lt_irrefl (n : ℝ)) hlt

private lemma exterior_sqrt_laurent_tail {n : ℕ} (hn : 1 ≤ n) {g : ℂ → ℂ}
    (hg_an : AnalyticOnNhd ℂ g {w | 1 < ‖w‖}) (hg_lim : Tendsto g (Bornology.cobounded ℂ) (𝓝 1)) :
    ∃ (c : ℕ → ℂ) (C R_tail : ℝ), 0 ≤ C ∧ 1 < R_tail ∧ c 0 = 1 ∧
      ∀ w : ℂ, R_tail ≤ ‖w‖ →
        ‖w ^ (n - 1) * g w - (∑ k ∈ Finset.range n, c k * w ^ (n - 1 - k) + c n * w⁻¹)‖ ≤
          C * (‖w‖⁻¹) ^ 2 := by
  let h : ℂ → ℂ := fun u => if u = 0 then 1 else g u⁻¹
  have hu_inv : Tendsto (fun u : ℂ => u⁻¹) (𝓝[≠] (0 : ℂ)) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm : Tendsto (fun u : ℂ => ‖u‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa [norm_zero] using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds,
        Eventually.mono self_mem_nhdsWithin fun u hu => norm_pos_iff.mpr hu⟩
    simpa only [Function.comp_def, norm_inv] using tendsto_inv_nhdsGT_zero.comp hnorm
  have hc0 : ContinuousAt h 0 := by
    have hh0 : h 0 = 1 := if_pos rfl
    rw [ContinuousAt, hh0]
    have hlim' : Tendsto h (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have hg0 := hg_lim.comp hu_inv
      refine hg0.congr' (Eventually.mono self_mem_nhdsWithin fun u (hu : u ≠ 0) => ?_)
      simp [h, hu]
    rw [← nhdsNE_sup_pure 0, tendsto_sup]
    rw [← hh0] at hlim' ⊢
    exact ⟨hlim', tendsto_pure_nhds h 0⟩
  have hd_compl : DifferentiableOn ℂ h (Metric.ball 0 1 \ {0}) := by
    intro u hu
    have hu0 : u ≠ 0 := hu.2
    have hinv_in : u⁻¹ ∈ {w : ℂ | 1 < ‖w‖} := by
      have h1 : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu.1
      have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      change 1 < ‖u⁻¹‖; rw [norm_inv]; exact (one_lt_inv₀ hpos).mpr h1
    have hg_diff : DifferentiableAt ℂ (fun z : ℂ => g z⁻¹) u :=
      (hg_an _ hinv_in).differentiableAt.comp u (differentiableAt_inv hu0)
    refine (hg_diff.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [eventually_ne_nhds hu0] with z (hz : z ≠ 0)
    simp [h, hz]
  have hh_diff_ball : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds 0 one_pos)).mp ⟨hd_compl, hc0⟩
  let R_u : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hRu_pos : (0 : ℝ) < (R_u : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hh_ps : HasFPowerSeriesOnBall h (cauchyPowerSeries h 0 R_u) 0 R_u :=
    (hh_diff_ball.mono (Metric.closedBall_subset_ball (by change (1 / 2 : ℝ) < 1; norm_num))).hasFPowerSeriesOnBall hRu_pos
  let c : ℕ → ℂ := (cauchyPowerSeries h 0 R_u).coeff
  have hc0_eq : c 0 = 1 := by
    have h0 := hh_ps.hasFPowerSeriesAt.coeff_zero (fun _ => 1)
    change c 0 = h 0 at h0
    exact h0.trans (if_pos rfl)
  let M₀ : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h (circleMap 0 (1 / 2 : ℝ) θ)‖
  have hM₀_nn : 0 ≤ M₀ :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => norm_nonneg _)
  have hc_bnd : ∀ k : ℕ, ‖c k‖ ≤ M₀ * (2 : ℝ) ^ k := by
    intro k
    have hnc := norm_cauchyPowerSeries_le h 0 (1 / 2 : ℝ) k
    have happly : ‖c k‖ ≤ ‖cauchyPowerSeries h 0 (1 / 2 : ℝ) k‖ := by
      change ‖(cauchyPowerSeries h 0 R_u k) (fun _ : Fin k => (1 : ℂ))‖ ≤
        ‖cauchyPowerSeries h 0 (1 / 2 : ℝ) k‖
      rw [show (R_u : ℝ) = (1 / 2 : ℝ) from rfl]
      exact ((cauchyPowerSeries h 0 (1 / 2 : ℝ) k).le_opNorm (fun _ : Fin k => (1 : ℂ))).trans_eq (by simp)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hnc
    have hnc' : ‖cauchyPowerSeries h 0 (1 / 2 : ℝ) k‖ ≤ M₀ * (2 : ℝ) ^ k := by
      simpa only [M₀, one_div, inv_inv] using hnc
    exact happly.trans hnc'
  refine ⟨c, 3 * M₀ * (2 : ℝ) ^ (n + 1), 3, by positivity, by norm_num, hc0_eq, fun w hw => ?_⟩
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  have hwinv_eb : w⁻¹ ∈ Metric.eball (0 : ℂ) R_u := by
    simp only [Metric.mem_eball, edist_zero_right, enorm_lt_coe]
    rw [← NNReal.coe_lt_coe, coe_nnnorm]
    have hwinv_le : ‖w⁻¹‖ ≤ 1 / 3 := by
      rw [norm_inv]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 3) hw).trans_eq (by norm_num)
    have hRu_val : (R_u : ℝ) = 1 / 2 := rfl
    linarith [hwinv_le, hRu_val]
  have hhas_g : HasSum (fun k : ℕ => c k * w⁻¹ ^ k) (g w) := by
    have hs := hh_ps.hasSum hwinv_eb
    rw [zero_add] at hs
    have h_val : h w⁻¹ = g w := by simp [h, inv_ne_zero hw_ne]
    rw [h_val] at hs
    refine hs.congr_fun fun k => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  have hhas_prod : HasSum (fun k : ℕ => w ^ (n - 1) * (c k * w⁻¹ ^ k)) (w ^ (n - 1) * g w) :=
    hhas_g.mul_left (w ^ (n - 1))
  have hpart : ∑ k ∈ Finset.range (n + 1), w ^ (n - 1) * (c k * w⁻¹ ^ k) =
      ∑ k ∈ Finset.range n, c k * w ^ (n - 1 - k) + c n * w⁻¹ := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
      have hpow : w ^ (n - 1) = w ^ (n - 1 - k) * w ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      rw [hpow, inv_pow, mul_left_comm (w ^ (n - 1 - k) * w ^ k), mul_assoc (w ^ (n - 1 - k)),
        mul_inv_cancel₀ (pow_ne_zero k hw_ne), mul_one, mul_comm]
    · have hpow : w ^ n = w ^ (n - 1) * w := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [inv_pow, hpow, mul_inv_rev]
      field_simp [hw_ne]
  have htend : Tendsto (fun M : ℕ =>
      ‖∑ k ∈ Finset.range (M + (n + 1)), w ^ (n - 1) * (c k * w⁻¹ ^ k) -
        ∑ k ∈ Finset.range (n + 1), w ^ (n - 1) * (c k * w⁻¹ ^ k)‖)
      atTop (𝓝 ‖w ^ (n - 1) * g w - (∑ k ∈ Finset.range n, c k * w ^ (n - 1 - k) + c n * w⁻¹)‖) := by
    rw [← hpart]
    exact ((hhas_prod.tendsto_sum_nat.comp (tendsto_add_atTop_nat (n + 1))).sub
      tendsto_const_nhds).norm
  refine le_of_tendsto htend (Eventually.of_forall fun M => ?_)
  have hsub : Finset.range (n + 1) ⊆ Finset.range (M + (n + 1)) := Finset.range_mono (by omega)
  rw [← Finset.sum_sdiff_eq_sub hsub]
  calc ‖∑ k ∈ Finset.range (M + (n + 1)) \ Finset.range (n + 1), w ^ (n - 1) * (c k * w⁻¹ ^ k)‖
      ≤ ∑ k ∈ Finset.range (M + (n + 1)) \ Finset.range (n + 1), ‖w ^ (n - 1) * (c k * w⁻¹ ^ k)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (M + (n + 1)) \ Finset.range (n + 1),
          (M₀ * (2 : ℝ) ^ (n + 1) * (‖w‖⁻¹) ^ 2) * (2 / 3 : ℝ) ^ (k - (n + 1)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : n + 1 ≤ k := by
          have := Finset.mem_sdiff.mp hk
          exact Nat.le_of_not_lt (Finset.mem_range.not.mp this.2)
        have hnorm_t : ‖w ^ (n - 1) * (c k * w⁻¹ ^ k)‖ = ‖c k‖ * (‖w‖⁻¹) ^ (k - (n - 1)) := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv]
          have h1 : k = (n - 1) + (k - (n - 1)) := by omega
          have hpow_w : (‖w‖⁻¹) ^ k = (‖w‖⁻¹) ^ (n - 1) * (‖w‖⁻¹) ^ (k - (n - 1)) := by
            conv_lhs => rw [h1, pow_add]
          rw [hpow_w, mul_left_comm (‖w‖ ^ (n - 1)), ← mul_assoc (‖w‖ ^ (n - 1)),
            ← mul_pow, mul_inv_cancel₀ hw_pos.ne', one_pow, one_mul, mul_comm]
        rw [hnorm_t]
        have hkm : k - (n - 1) = 2 + (k - (n + 1)) := by omega
        have hpow2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (k - (n + 1)) := by
          rw [← pow_add, show (n + 1) + (k - (n + 1)) = k by omega]
        have h2w : (2 : ℝ) * ‖w‖⁻¹ ≤ 2 / 3 := by
          have : ‖w‖⁻¹ ≤ 1 / 3 := (inv_anti₀ (by norm_num : (0 : ℝ) < 3) hw).trans_eq (by norm_num)
          linarith
        calc ‖c k‖ * (‖w‖⁻¹) ^ (k - (n - 1))
            ≤ (M₀ * (2 : ℝ) ^ k) * (‖w‖⁻¹) ^ (k - (n - 1)) :=
              mul_le_mul_of_nonneg_right (hc_bnd k) (pow_nonneg (inv_nonneg.mpr hw_pos.le) _)
          _ = M₀ * (2 : ℝ) ^ (n + 1) * (‖w‖⁻¹) ^ 2 * (2 * ‖w‖⁻¹) ^ (k - (n + 1)) := by
              rw [hkm, hpow2, pow_add, mul_pow]; ring
          _ ≤ M₀ * (2 : ℝ) ^ (n + 1) * (‖w‖⁻¹) ^ 2 * (2 / 3 : ℝ) ^ (k - (n + 1)) := by
              gcongr
    _ = (M₀ * (2 : ℝ) ^ (n + 1) * (‖w‖⁻¹) ^ 2) * ∑ m ∈ Finset.range M, (2 / 3 : ℝ) ^ m := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun k _ => k - (n + 1)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk
          have := Finset.mem_sdiff.mp hk
          have h1 := Finset.mem_range.mp this.1
          have h2 := Finset.mem_range.not.mp this.2
          rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := Finset.mem_range.not.mp (Finset.mem_sdiff.mp hk₁).2
          have h2 := Finset.mem_range.not.mp (Finset.mem_sdiff.mp hk₂).2
          omega
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨m + (n + 1), Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.not.mpr (by omega)⟩, by omega⟩
    _ ≤ (M₀ * (2 : ℝ) ^ (n + 1) * (‖w‖⁻¹) ^ 2) * 3 := by
        have hgeom : ∑ m ∈ Finset.range M, (2 / 3 : ℝ) ^ m ≤ 3 := by
          rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
          have hpow_nn : 0 ≤ (2 / 3 : ℝ) ^ M := pow_nonneg (by norm_num) M
          rw [show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num]
          linarith
        exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (3 * M₀ * (2 : ℝ) ^ (n + 1)) * (‖w‖⁻¹) ^ 2 := by ring

set_option maxHeartbeats 800000 in
private lemma c_eq_hInt {p : ℂ[X]} {n : ℕ} (hn : 3 ≤ n) (hq_mon : p.Monic) (hq_deg : p.natDegree = n)
    {φ G g : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (hφ_bij : BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖})
    (hφ_eval : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n)
    (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = 1) (hG' : HasDerivAt G 0 0)
    (hinfty : ∀ᶠ w in Bornology.cobounded ℂ, φ w = w * G w⁻¹)
    (hg_an : AnalyticOnNhd ℂ g {w | 1 < ‖w‖})
    (hg_sq : ∀ w, 1 < ‖w‖ → g w ^ 2 = deriv φ w)
    (hg_lim : Tendsto g (Bornology.cobounded ℂ) (𝓝 1))
    {R₀ : ℝ} (hr2_gt1 : 1 < R₀) :
    (∮ w in C(0, R₀), w ^ (n - 1) * g w) =
      ∮ z in C(0, ∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ + 1),
        z ^ (n - 1) * (p.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
          (p.derivative.eval z / ((n : ℂ) * z ^ (n - 1))) ^ (1 / 2 : ℂ) := by
  have hn_pos : 0 < n := by omega
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  obtain ⟨c, C_t, R_tail, hC_t_nn, hR_tail_gt1, hc0, htail⟩ :=
    exterior_sqrt_laurent_tail hn_pos hg_an hg_lim
  let val_c : ℂ := 2 * Real.pi * Complex.I * c n
  have h_w_int : (∮ w in C(0, R₀), w ^ (n - 1) * g w) = val_c := by
    have hdiff_wg : DifferentiableOn ℂ (fun w => w ^ (n - 1) * g w) {w : ℂ | 1 < ‖w‖} :=
      (differentiableOn_id.pow (n - 1)).mul fun w hw => (hg_an w hw).differentiableWithinAt
    have h_diff_bnd : ∀ R' : ℝ, max (R₀ + 1) R_tail ≤ R' →
        ‖(∮ w in C(0, R₀), w ^ (n - 1) * g w) - val_c‖ ≤ 2 * Real.pi * R' * (C_t * (R'⁻¹) ^ 2) := by
      intro R' hR'
      have hR'_gt1 : 1 < R' := by linarith [le_max_left (R₀ + 1) R_tail]
      have hR'_pos : 0 < R' := zero_lt_one.trans hR'_gt1
      have hR'_tail : R_tail ≤ R' := (le_max_right (R₀ + 1) R_tail).trans hR'
      rw [circleIntegral_eq_of_differentiableOn_exterior one_pos hdiff_wg hr2_gt1 hR'_gt1]
      let P_w : ℂ → ℂ := fun w => ∑ k ∈ Finset.range n, c k * w ^ (n - 1 - k)
      let F_w : ℂ → ℂ := fun w => ∑ k ∈ Finset.range n, (c k / ((n - k : ℕ) : ℂ)) * w ^ (n - k)
      have hP_d : ∀ w : ℂ, HasDerivAt F_w (P_w w) w := by
        intro w
        have hd_term : ∀ k ∈ Finset.range n,
            HasDerivAt (fun ζ : ℂ => (c k / ((n - k : ℕ) : ℂ)) * ζ ^ (n - k))
              (c k * w ^ (n - 1 - k)) w := by
          intro k hk
          have hk_lt : k < n := Finset.mem_range.mp hk
          have hnk_ne : ((n - k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub : n - k - 1 = n - 1 - k := by omega
          exact ((hasDerivAt_pow (n - k) w).const_mul (c k / ((n - k : ℕ) : ℂ))).congr_deriv
            (by rw [hsub]; field_simp [hnk_ne] <;> ring)
        simpa [F_w, P_w] using HasDerivAt.fun_sum hd_term
      have hP_int_zero : (∮ w in C(0, R'), P_w w) = 0 := by
        have hF_diff : Differentiable ℂ F_w := fun w => (hP_d w).differentiableAt
        have heq_d : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
            HasDerivAt F_w (deriv F_w (circleMap 0 R' θ)) (circleMap 0 R' θ) := fun θ _ =>
          (hF_diff _).hasDerivAt
        have hint_d : IntervalIntegrable (fun θ => deriv F_w (circleMap 0 R' θ) * deriv (circleMap 0 R') θ)
            volume 0 (2 * Real.pi) := by
          have hd_cont : Continuous (deriv F_w) := by
            have heq : deriv F_w = P_w := funext fun w => (hP_d w).deriv
            rw [heq]; fun_prop
          have h_der_c : Continuous (fun θ : ℝ => deriv (circleMap 0 R') θ) := by
            simp_rw [deriv_circleMap]
            exact (continuous_circleMap 0 R').mul continuous_const
          exact ((hd_cont.comp (continuous_circleMap 0 R')).mul h_der_c).intervalIntegrable _ _
        have hz := circleIntegral_deriv_eq_zero heq_d hint_d
        refine (circleIntegral.integral_congr hR'_pos.le fun w _ => ?_).trans hz
        exact (hP_d w).deriv.symm
      have hcn_val : (∮ w in C(0, R'), c n * w⁻¹) = val_c := by
        have hsm : (∮ w in C(0, R'), c n * w⁻¹) = c n • ∮ w in C(0, R'), w⁻¹ := by
          simpa [smul_eq_mul] using circleIntegral.integral_smul (c n) (fun w : ℂ => w⁻¹) 0 R'
        rw [hsm, smul_eq_mul, circleIntegral_inv_eq_two_pi_I hR'_pos.ne']
        dsimp [val_c]; ring
      have hs_D : Metric.sphere (0 : ℂ) R' ⊆ {w : ℂ | 1 < ‖w‖} := fun w hw => by
        have : ‖w‖ = R' := by simpa using hw
        change 1 < ‖w‖; linarith
      have hci_tot : CircleIntegrable (fun w => w ^ (n - 1) * g w) 0 R' :=
        ((continuousOn_id.pow _).mul (hg_an.continuousOn.mono hs_D)).circleIntegrable hR'_pos.le
      have hci_P : CircleIntegrable P_w 0 R' :=
        (continuousOn_finsetSum _ fun k _ =>
          continuousOn_const.mul (continuousOn_id.pow _)).circleIntegrable hR'_pos.le
      have hci_cn : CircleIntegrable (fun w => c n * w⁻¹) 0 R' :=
        (continuousOn_const.mul (continuousOn_inv₀.mono fun w hw =>
          norm_ne_zero_iff.mp (zero_lt_one.trans (hs_D hw)).ne')).circleIntegrable hR'_pos.le
      have hci_app := hci_P.add hci_cn
      have hsub_eq : (∮ w in C(0, R'), w ^ (n - 1) * g w) - val_c =
          ∮ w in C(0, R'), (w ^ (n - 1) * g w - (P_w w + c n * w⁻¹)) := by
        have h1 : (∮ w in C(0, R'), w ^ (n - 1) * g w) - val_c =
            (∮ w in C(0, R'), w ^ (n - 1) * g w) -
              ((∮ w in C(0, R'), P_w w) + ∮ w in C(0, R'), c n * w⁻¹) := by
          rw [hP_int_zero, zero_add, hcn_val]
        have hci_app' : CircleIntegrable (fun w => P_w w + c n * w⁻¹) 0 R' := hci_app
        rw [h1, ← circleIntegral.integral_add hci_P hci_cn, ← circleIntegral.integral_sub hci_tot hci_app']
      rw [hsub_eq]
      refine circleIntegral.norm_integral_le_of_norm_le_const hR'_pos.le fun w hw => ?_
      have hnw : ‖w‖ = R' := by simpa using hw
      have hw_tail : R_tail ≤ ‖w‖ := hnw.symm ▸ hR'_tail
      simpa [P_w, hnw] using htail w hw_tail
    have hnorm_zero : ‖(∮ w in C(0, R₀), w ^ (n - 1) * g w) - val_c‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      let R' : ℝ := max (max (R₀ + 1) R_tail) ((2 * Real.pi * C_t + 1) / ε)
      have hR'_pos : 0 < R' := by linarith [le_max_left (R₀ + 1) R_tail, le_max_left (max (R₀ + 1) R_tail) ((2 * Real.pi * C_t + 1) / ε)]
      have h1 := h_diff_bnd R' (le_max_left _ _)
      have h2 : (2 * Real.pi * C_t + 1) / ε ≤ R' := le_max_right _ _
      have h3 : 2 * Real.pi * R' * (C_t * (R'⁻¹) ^ 2) = 2 * Real.pi * C_t / R' := by
        field_simp [hR'_pos.ne'] <;> ring
      have h4 : 2 * Real.pi * C_t / R' ≤ ε := by
        rw [div_le_iff₀ hR'_pos]
        have := (div_le_iff₀ hε).mp h2
        linarith
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  let S : ℝ := ∑ k ∈ Finset.range n, ‖p.coeff k‖
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let R_big : ℝ := ∑ k ∈ Finset.range (n + 1), ‖p.coeff k‖ + 1
  have hR_big_eq : R_big = S + 2 := by
    have hlc : p.coeff n = 1 := by simpa [Polynomial.leadingCoeff, hq_deg] using hq_mon.leadingCoeff
    simp only [R_big, S, Finset.sum_range_succ, hlc, norm_one]; ring
  have hR_big_pos : 0 < R_big := by linarith
  let hIntFn : ℂ → ℂ := fun z => z ^ (n - 1) *
    (p.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
    (p.derivative.eval z / ((n : ℂ) * z ^ (n - 1))) ^ (1 / 2 : ℂ)
  have hdiff_hInt : DifferentiableOn ℂ hIntFn {z : ℂ | S + 1 < ‖z‖} :=
    differentiableOn_integrand (by omega) hq_mon hq_deg ((1 - 1 / (n : ℂ)) / 2)
  let U : ℂ → ℂ := fun z => (p.eval z / z ^ n) ^ (1 / (n : ℂ))
  let Φ : ℂ → ℂ := fun z => z * U z
  have hU_diff : DifferentiableOn ℂ U {z : ℂ | S + 1 < ‖z‖} := by
    intro z hz
    have hz_pos : 0 < ‖z‖ := by dsimp at hz; linarith
    have hz1 : 1 ≤ ‖z‖ := by dsimp at hz; linarith
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
    have hS_div : S / ‖z‖ < 1 := (div_lt_one hz_pos).mpr (by dsimp at hz; linarith)
    have hq_slit : p.eval z / z ^ n ∈ Complex.slitPlane :=
      mem_slitPlane_of_norm_sub_one_lt
        ((monic_eval_div_pow_sub_one_le (by omega) hq_mon hq_deg hz1).trans_lt hS_div)
    have hq_diff : DifferentiableAt ℂ (fun w : ℂ => p.eval w / w ^ n) z :=
      p.differentiableAt.div (differentiableAt_id.pow n) (pow_ne_zero n hz_ne)
    exact (hq_diff.cpow_const hq_slit).differentiableWithinAt
  have hPhi_diff : DifferentiableOn ℂ Φ {z : ℂ | S + 1 < ‖z‖} :=
    differentiableOn_id.mul hU_diff
  have hp_lim : Tendsto (fun z : ℂ => p.eval z / z ^ n) (Bornology.cobounded ℂ) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) (max 1 ((S + 1) / ε))] with z hz
    have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hzS : (S + 1) / ε ≤ ‖z‖ := (le_max_right _ _).trans hz
    have hz_pos : 0 < ‖z‖ := by linarith
    rw [dist_eq_norm]
    refine (monic_eval_div_pow_sub_one_le (by omega) hq_mon hq_deg hz1).trans_lt ?_
    rw [div_lt_iff₀ hz_pos]
    have h2 := (div_le_iff₀ hε).mp hzS
    linarith
  have hpd_lim : Tendsto (fun z : ℂ => p.derivative.eval z / ((n : ℂ) * z ^ (n - 1)))
      (Bornology.cobounded ℂ) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) (max 1 ((S + 1) / ε))] with z hz
    have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hzS : (S + 1) / ε ≤ ‖z‖ := (le_max_right _ _).trans hz
    have hz_pos : 0 < ‖z‖ := by linarith
    rw [dist_eq_norm]
    refine (monic_deriv_div_pow_sub_one_le (by omega) hq_mon hq_deg hz1).trans_lt ?_
    rw [div_lt_iff₀ hz_pos]
    have h2 := (div_le_iff₀ hε).mp hzS
    linarith
  have hU_lim : Tendsto U (Bornology.cobounded ℂ) (𝓝 1) := by
    have hc : ContinuousAt (fun u : ℂ => u ^ (1 / (n : ℂ))) 1 :=
      continuousAt_id.cpow continuousAt_const (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))
    simpa [Complex.one_cpow, Function.comp_def, U] using hc.tendsto.comp hp_lim
  have hs2_lim : Tendsto (fun z : ℂ => (p.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (p.derivative.eval z / ((n : ℂ) * z ^ (n - 1))) ^ (-1 / 2 : ℂ))
      (Bornology.cobounded ℂ) (𝓝 1) := by
    have hc1 : ContinuousAt (fun u : ℂ => u ^ ((1 - 1 / (n : ℂ)) / 2)) 1 :=
      continuousAt_id.cpow continuousAt_const (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))
    have hc2 : ContinuousAt (fun u : ℂ => u ^ (-1 / 2 : ℂ)) 1 :=
      continuousAt_id.cpow continuousAt_const (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))
    simpa [Complex.one_cpow, Function.comp_def] using (hc1.tendsto.comp hp_lim).mul (hc2.tendsto.comp hpd_lim)
  have hPhi_cob : Tendsto Φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [hU_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_cobounded_le_norm (E := ℂ) (2 * max M 1)] with z hz hnrm
    have hU_lo : 1 / 2 ≤ ‖U z‖ := by
      have := norm_sub_norm_le 1 (U z); rw [norm_one, norm_sub_rev] at this
      have hb' : ‖U z - 1‖ < 1 / 2 := by simpa [dist_eq_norm] using hz
      linarith
    dsimp [Φ]; rw [norm_mul]
    nlinarith [le_max_left M 1, le_max_right M 1]
  have h_phi_Phi : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 1 < ‖Φ z‖ ∧ φ (Φ z) = z := by
    obtain ⟨Rinf, _, hRinf⟩ := hasBasis_cobounded_norm.eventually_iff.mp hinfty
    obtain ⟨ηG, hηG_pos, hηG⟩ := Metric.continuousAt_iff.mp hG.continuousAt
      (1 / (4 * (n : ℝ))) (by positivity)
    have h_R_big : ∀ᶠ z : ℂ in Bornology.cobounded ℂ,
        1 < ‖Φ z‖ ∧ ‖U z - 1‖ < 1 / (4 * (n : ℝ)) ∧ ‖p.eval z / z ^ n - 1‖ < 1 / 2 ∧
        (1 / 2 : ℝ) * ‖z‖ ≤ ‖Φ z‖ ∧ 2 * max Rinf (ηG⁻¹ + 1) ≤ ‖z‖ := by
      have h1 := hPhi_cob.eventually (eventually_cobounded_le_norm (E := ℂ) 2)
      have h2 := hU_lim.eventually (Metric.ball_mem_nhds 1 (by positivity : (0 : ℝ) < 1 / (4 * (n : ℝ))))
      have h3 := hp_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))
      have h4 := eventually_cobounded_le_norm (E := ℂ) (max 2 (2 * max Rinf (ηG⁻¹ + 1)))
      filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
      have hU_eps : ‖U z - 1‖ < 1 / (4 * (n : ℝ)) := by simpa [dist_eq_norm] using hz2
      have hU_lo : 1 / 2 ≤ ‖U z‖ := by
        have := norm_sub_norm_le 1 (U z); rw [norm_one, norm_sub_rev] at this
        have h4n : 1 / (4 * (n : ℝ)) ≤ 1 / 2 := by
          have : (3 : ℝ) ≤ n := by exact_mod_cast hn
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      refine ⟨by linarith, hU_eps, by simpa [dist_eq_norm] using hz3, ?_, (le_max_right _ _).trans hz4⟩
      dsimp [Φ]; rw [norm_mul, mul_comm (1 / 2 : ℝ) ‖z‖]
      exact mul_le_mul_of_nonneg_left hU_lo (norm_nonneg z)
    filter_upwards [h_R_big] with z hz
    rcases hz with ⟨hPhi_gt1, hU_eps, hp_half, hPhi_lo, hz_big⟩
    have hz_pos : 0 < ‖z‖ := by
      have : 0 < ηG⁻¹ + 1 := by positivity
      linarith [le_max_right Rinf (ηG⁻¹ + 1)]
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
    have hU_ge : 3 / 4 ≤ ‖U z‖ := by
      have := norm_sub_norm_le 1 (U z); rw [norm_one, norm_sub_rev] at this
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have h4n : 1 / (4 * (n : ℝ)) ≤ 1 / 12 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hU_ne : U z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hPhi_ne : Φ z ≠ 0 := mul_ne_zero hz_ne hU_ne
    have hPhi_pow : Φ z ^ n = p.eval z := by
      have hp_ne : p.eval z / z ^ n ≠ 0 := by
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hp_half; linarith
      dsimp [Φ, U]
      rw [mul_pow, one_div, Complex.cpow_nat_inv_pow _ hn_pos.ne',
        mul_div_cancel₀ _ (pow_ne_zero n hz_ne)]
    have hp_gt1 : 1 < ‖p.eval z‖ := by
      rw [← hPhi_pow, norm_pow]; exact one_lt_pow₀ hPhi_gt1 hn_pos.ne'
    obtain ⟨w, hw1, hwφ⟩ := hφ_bij.surjOn hp_gt1
    have hw_pow : w ^ n = Φ z ^ n := by rw [← hφ_eval w hw1, hwφ, hPhi_pow]
    have hw_norm : ‖w‖ = ‖Φ z‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn_pos.ne').mp (by rw [← norm_pow, ← norm_pow, hw_pow])
    have hw_Rinf : Rinf ≤ ‖w‖ := by
      rw [hw_norm]; linarith [le_max_left Rinf (ηG⁻¹ + 1)]
    have hw_ηG : dist w⁻¹ 0 < ηG := by
      rw [dist_zero_right, norm_inv, hw_norm]
      have h1 : ηG⁻¹ < ‖Φ z‖ := by linarith [le_max_right Rinf (ηG⁻¹ + 1)]
      exact inv_lt_of_inv_lt₀ hηG_pos (by simpa [one_div] using h1)
    have hG_w : ‖G w⁻¹ - 1‖ < 1 / (4 * (n : ℝ)) := by
      simpa [Complex.dist_eq, hG0] using hηG hw_ηG
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hw1).ne'
    have hzw : z / w = G w⁻¹ := by rw [← hwφ, hRinf hw_Rinf, mul_div_cancel_left₀ _ hw_ne]
    have hzw_lo : 3 / 4 ≤ ‖z / w‖ := by
      have := norm_sub_norm_le 1 (z / w); rw [norm_one, norm_sub_rev] at this
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have h4n : 1 / (4 * (n : ℝ)) ≤ 1 / 12 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith [hzw ▸ hG_w]
    have hwz_bd : ‖w / z - 1‖ < 1 / (3 * (n : ℝ)) := by
      have heq : w / z - 1 = -(z / w - 1) / (z / w) := by field_simp [hw_ne, hz_ne]; ring
      rw [heq, norm_div, norm_neg]
      calc ‖z / w - 1‖ / ‖z / w‖
          ≤ ‖z / w - 1‖ / (3 / 4) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hzw_lo
        _ < (1 / (4 * (n : ℝ))) / (3 / 4) := by gcongr; rw [hzw]; exact hG_w
        _ = 1 / (3 * (n : ℝ)) := by field_simp [hn_c]
    have hzPhi_bd : ‖z / Φ z - 1‖ < 1 / (3 * (n : ℝ)) := by
      have heq : z / Φ z - 1 = -(U z - 1) / U z := by dsimp [Φ]; field_simp [hz_ne, hU_ne]; ring
      rw [heq, norm_div, norm_neg]
      calc ‖U z - 1‖ / ‖U z‖
          ≤ ‖U z - 1‖ / (3 / 4) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hU_ge
        _ < (1 / (4 * (n : ℝ))) / (3 / 4) := by gcongr
        _ = 1 / (3 * (n : ℝ)) := by field_simp [hn_c]
    have hratio_pow : (w / Φ z) ^ n = 1 := by
      rw [div_pow, hw_pow, div_self (pow_ne_zero n hPhi_ne)]
    have hratio_bd : ‖w / Φ z - 1‖ < 1 / (n : ℝ) := by
      have heq : w / Φ z - 1 = (w / z - 1) * (z / Φ z - 1) + (w / z - 1) + (z / Φ z - 1) := by
        field_simp [hz_ne, hPhi_ne]; ring
      rw [heq]
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hprod : ‖(w / z - 1) * (z / Φ z - 1)‖ < 1 / (3 * (n : ℝ)) := by
        rw [norm_mul]
        calc ‖w / z - 1‖ * ‖z / Φ z - 1‖
            ≤ (1 / (3 * (n : ℝ))) * (1 / (3 * (n : ℝ))) :=
              mul_le_mul hwz_bd.le hzPhi_bd.le (norm_nonneg _) (by positivity)
          _ < 1 / (3 * (n : ℝ)) := by
              have hlt1 : 1 / (3 * (n : ℝ)) < 1 := by
                rw [div_lt_one (by positivity)]; nlinarith
              exact mul_lt_of_lt_one_right (by positivity) hlt1
      have hsum3 : 1 / (3 * (n : ℝ)) + 1 / (3 * (n : ℝ)) + 1 / (3 * (n : ℝ)) = 1 / (n : ℝ) := by
        field_simp [hn_pos.ne'] <;> ring
      calc ‖(w / z - 1) * (z / Φ z - 1) + (w / z - 1) + (z / Φ z - 1)‖
          ≤ ‖(w / z - 1) * (z / Φ z - 1)‖ + ‖w / z - 1‖ + ‖z / Φ z - 1‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ < 1 / (3 * (n : ℝ)) + 1 / (3 * (n : ℝ)) + 1 / (3 * (n : ℝ)) := by linarith
        _ = 1 / (n : ℝ) := hsum3
    have hratio_eq := root_of_unity_gap hn_pos hratio_pow hratio_bd
    have hPhi_eq_w : Φ z = w := ((div_eq_one_iff_eq hPhi_ne).mp hratio_eq).symm
    exact ⟨hPhi_gt1, hPhi_eq_w ▸ hwφ⟩
  obtain ⟨R_Z_raw, _, hR_Z_raw⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (h_phi_Phi.and
    ((hp_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4))).and
    ((hpd_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4))).and
    ((hU_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4))).and
    ((hs2_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4))).and
    (((hg_lim.comp hPhi_cob).eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4))).and
    (hPhi_cob.eventually (eventually_cobounded_le_norm (E := ℂ) R_tail))))))))
  let R_Z : ℝ := max (max R_Z_raw R_big) (2 : ℝ)
  have hR_Z_ge2 : 2 ≤ R_Z := le_max_right _ _
  have hPhi_norm_low : ∀ z : ℂ, R_Z ≤ ‖z‖ → (1 / 2 : ℝ) * ‖z‖ ≤ ‖Φ z‖ := by
    intro z hz
    have hz_raw : R_Z_raw ≤ ‖z‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hz)
    have hU_b : ‖U z - 1‖ < 1 / 4 := by simpa [dist_eq_norm] using (hR_Z_raw hz_raw).2.2.2.1
    have hU_lo : 1 / 2 ≤ ‖U z‖ := by
      have := norm_sub_norm_le 1 (U z); rw [norm_one, norm_sub_rev] at this; linarith
    dsimp [Φ]; rw [norm_mul, mul_comm (1 / 2 : ℝ) ‖z‖]
    exact mul_le_mul_of_nonneg_left hU_lo (norm_nonneg z)
  have hdiff_bnd_Z : ∀ R' : ℝ, R_Z + 1 ≤ R' →
      ‖(∮ z in C(0, R_big), hIntFn z) - val_c‖ ≤ 2 * Real.pi * R' * (2 * C_t * (2 / R') ^ 2) := by
    intro R' hR'
    have hR'_pos : 0 < R' := by linarith
    have hZ_ball : ∀ z ∈ Metric.sphere (0 : ℂ) R', R_Z ≤ ‖z‖ ∧ R_Z_raw + 1 ≤ ‖z‖ := by
      intro z hz
      have hnz : ‖z‖ = R' := by simpa using hz
      have h1 : R_Z_raw ≤ R_Z := (le_max_left R_Z_raw R_big).trans (le_max_left _ _)
      exact ⟨by linarith, by linarith⟩
    have hR_big_S1 : S + 1 < R_big := by linarith [hR_big_eq]
    have hR'_S1 : S + 1 < R' := by
      have h1 : R_big ≤ R_Z := (le_max_right R_Z_raw R_big).trans (le_max_left _ _)
      linarith
    have heq_ext := circleIntegral_eq_of_differentiableOn_exterior (by linarith : 0 < S + 1)
      hdiff_hInt hR_big_S1 hR'_S1
    rw [heq_ext]
    have h_integrand_eq : EqOn hIntFn (fun z => Φ z ^ (n - 1) * g (Φ z) * deriv Φ z) (Metric.sphere 0 R') := by
      intro z hz
      have hz_raw : R_Z_raw ≤ ‖z‖ := by linarith [(hZ_ball z hz).2]
      have hz_S1 : S + 1 < ‖z‖ := by
        have hnz : ‖z‖ = R' := by simpa using hz
        linarith
      have hspec := hR_Z_raw hz_raw
      have hPhi_gt1 : 1 < ‖Φ z‖ := hspec.1.1
      have hPhi_ne : Φ z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hPhi_gt1).ne'
      have hz_pos : 0 < ‖z‖ := by linarith
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
      have hA_b : ‖p.eval z / z ^ n - 1‖ < 1 / 4 := by simpa [dist_eq_norm] using hspec.2.1
      have hB_b : ‖p.derivative.eval z / ((n : ℂ) * z ^ (n - 1)) - 1‖ < 1 / 4 := by
        simpa [dist_eq_norm] using hspec.2.2.1
      have hA_ne : p.eval z / z ^ n ≠ 0 := by
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hA_b; linarith
      have hB_ne : p.derivative.eval z / ((n : ℂ) * z ^ (n - 1)) ≠ 0 := by
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hB_b; linarith
      have hg_b : ‖g (Φ z) - 1‖ < 1 / 4 := by simpa [dist_eq_norm] using hspec.2.2.2.2.2.1
      have hs2_b : ‖(p.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
          (p.derivative.eval z / ((n : ℂ) * z ^ (n - 1))) ^ (-1 / 2 : ℂ) - 1‖ < 1 / 4 := by
        simpa [dist_eq_norm] using hspec.2.2.2.2.1
      have hΦ_d : HasDerivAt Φ (deriv Φ z) z :=
        (hPhi_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz_S1)).hasDerivAt
      have hpeval_eq : (fun ζ => Φ ζ ^ n) =ᶠ[𝓝 z] p.eval := by
        filter_upwards [Metric.ball_mem_nhds z one_pos] with ζ hζ
        have hζ_norm : R_Z_raw ≤ ‖ζ‖ := by
          have htri : ‖z‖ ≤ ‖z - ζ‖ + ‖ζ‖ := by simpa using norm_add_le (z - ζ) ζ
          have hdz : ‖z - ζ‖ < 1 := by rw [Metric.mem_ball, Complex.dist_eq, norm_sub_rev] at hζ; exact hζ
          linarith [(hZ_ball z hz).2]
        have hζ_spec := hR_Z_raw hζ_norm
        conv_rhs => rw [← hζ_spec.1.2]
        exact (hφ_eval _ hζ_spec.1.1).symm
      have hφ_d : HasDerivAt φ (deriv φ (Φ z)) (Φ z) := (hφ (Φ z) hPhi_gt1).differentiableAt.hasDerivAt
      have hcomp_eq : (fun ζ => φ (Φ ζ)) =ᶠ[𝓝 z] id := by
        filter_upwards [Metric.ball_mem_nhds z one_pos] with ζ hζ
        have hζ_norm : R_Z_raw ≤ ‖ζ‖ := by
          have htri : ‖z‖ ≤ ‖z - ζ‖ + ‖ζ‖ := by simpa using norm_add_le (z - ζ) ζ
          have hdz : ‖z - ζ‖ < 1 := by rw [Metric.mem_ball, Complex.dist_eq, norm_sub_rev] at hζ; exact hζ
          linarith [(hZ_ball z hz).2]
        exact (hR_Z_raw hζ_norm).1.2
      have hchain_one : deriv φ (Φ z) * deriv Φ z = 1 :=
        (hφ_d.comp z hΦ_d).unique ((hasDerivAt_id z).congr_of_eventuallyEq hcomp_eq)
      have hderiv_phi' : (n : ℂ) * Φ z ^ (n - 1) * deriv Φ z = p.derivative.eval z := by
        have hp_lhs : HasDerivAt (fun ζ => Φ ζ ^ n) ((n : ℂ) * Φ z ^ (n - 1) * deriv Φ z) z :=
          ((hasDerivAt_pow n (Φ z)).comp z hΦ_d).congr_deriv (by ring)
        exact hp_lhs.unique ((p.hasDerivAt z).congr_of_eventuallyEq hpeval_eq)
      have hg_sq' : g (Φ z) ^ 2 = deriv φ (Φ z) := hg_sq (Φ z) hPhi_gt1
      have hderPhi_ne : deriv Φ z ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hchain_one; exact one_ne_zero hchain_one.symm
      have hg_sq_inv : g (Φ z) ^ 2 = (deriv Φ z)⁻¹ := by
        rw [hg_sq']
        exact eq_inv_of_mul_eq_one_left hchain_one
      let A := p.eval z / z ^ n
      let B := p.derivative.eval z / ((n : ℂ) * z ^ (n - 1))
      have hs_sq : (g (Φ z)) ^ 2 =
          (A ^ ((1 - 1 / (n : ℂ)) / 2) * B ^ (-1 / 2 : ℂ)) ^ 2 := by
        have hder_eq : (deriv Φ z)⁻¹ = (U z) ^ (n - 1) * B⁻¹ := by
          have hnz : (n : ℂ) * Φ z ^ (n - 1) ≠ 0 := mul_ne_zero hn_c (pow_ne_zero _ hPhi_ne)
          have hder_val : deriv Φ z = p.derivative.eval z / ((n : ℂ) * Φ z ^ (n - 1)) := by
            have hmul' : (n : ℂ) * Φ z ^ (n - 1) * deriv Φ z = p.derivative.eval z := hderiv_phi'
            exact (eq_div_iff hnz).mpr (by rw [mul_comm]; exact hmul')
          rw [hder_val, inv_div]
          have hPhi_pow1 : Φ z ^ (n - 1) = z ^ (n - 1) * U z ^ (n - 1) := by
            dsimp [Φ, U]; rw [mul_pow]
          have hB_val : p.derivative.eval z = (n : ℂ) * z ^ (n - 1) * B := by
            dsimp [B]
            have hz1n : (n : ℂ) * z ^ (n - 1) ≠ 0 := mul_ne_zero hn_c (pow_ne_zero _ hz_ne)
            field_simp [hz1n]
          rw [hPhi_pow1, hB_val]
          have hz1_ne : z ^ (n - 1) ≠ 0 := pow_ne_zero _ hz_ne
          field_simp [hn_c, hz1_ne, hB_ne]
        rw [hg_sq_inv, hder_eq, mul_pow]
        have hA_pow : (A ^ ((1 - 1 / (n : ℂ)) / 2)) ^ 2 = (U z) ^ (n - 1) := by
          dsimp [A, U]
          rw [Complex.cpow_def_of_ne_zero hA_ne, Complex.cpow_def_of_ne_zero hA_ne,
            ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
          congr 1
          have hcast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
            have : 1 ≤ n := by omega
            simp [Nat.cast_sub this]
          rw [hcast, show (2 : ℕ) = (2 : ℂ) from rfl]
          field_simp [hn_c] <;> ring
        have hB_pow : (B ^ (-1 / 2 : ℂ)) ^ 2 = B⁻¹ := by
          dsimp [B]
          rw [Complex.cpow_def_of_ne_zero hB_ne, ← Complex.exp_nat_mul,
            show ((2 : ℕ) : ℂ) * (Complex.log B * (-1 / 2 : ℂ)) = -Complex.log B by ring,
            Complex.exp_neg, Complex.exp_log hB_ne]
        rw [hA_pow, hB_pow]
      have hg_re : 0 < (g (Φ z)).re := by
        have h1 := abs_lt.mp ((Complex.abs_re_le_norm (g (Φ z) - 1)).trans_lt hg_b)
        simp only [Complex.sub_re, Complex.one_re] at h1
        linarith
      have hs2_re : 0 < (A ^ ((1 - 1 / (n : ℂ)) / 2) * B ^ (-1 / 2 : ℂ)).re := by
        have h1 := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hs2_b)
        simp only [Complex.sub_re, Complex.one_re] at h1
        linarith
      have hs_eq : g (Φ z) = A ^ ((1 - 1 / (n : ℂ)) / 2) * B ^ (-1 / 2 : ℂ) := by
        have hdiff_mul : (g (Φ z) - A ^ ((1 - 1 / (n : ℂ)) / 2) * B ^ (-1 / 2 : ℂ)) *
            (g (Φ z) + A ^ ((1 - 1 / (n : ℂ)) / 2) * B ^ (-1 / 2 : ℂ)) = 0 := by
          linear_combination hs_sq
        have hsum_ne : g (Φ z) + A ^ ((1 - 1 / (n : ℂ)) / 2) * B ^ (-1 / 2 : ℂ) ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0
          simp only [Complex.add_re, Complex.zero_re] at hre
          linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff_mul).resolve_right hsum_ne)
      have hB_half : B * B ^ (-1 / 2 : ℂ) = B ^ (1 / 2 : ℂ) := by
        dsimp [B]
        rw [Complex.cpow_def_of_ne_zero hB_ne, Complex.cpow_def_of_ne_zero hB_ne]
        conv_lhs => arg 1; rw [← Complex.exp_log hB_ne]
        rw [← Complex.exp_add]
        congr 1; ring
      have hprod_eq : Φ z ^ (n - 1) * deriv Φ z = z ^ (n - 1) * B := by
        have hnz : (n : ℂ) ≠ 0 := hn_c
        have h1 : (n : ℂ) * (Φ z ^ (n - 1) * deriv Φ z) = (n : ℂ) * (z ^ (n - 1) * B) := by
          dsimp [B]
          have hz1n : (n : ℂ) * z ^ (n - 1) ≠ 0 := mul_ne_zero hn_c (pow_ne_zero _ hz_ne)
          rw [← mul_assoc, hderiv_phi']
          field_simp [hz1n] <;> ring
        exact mul_left_cancel₀ hnz h1
      dsimp [hIntFn]
      calc z ^ (n - 1) * A ^ ((1 - 1 / (n : ℂ)) / 2) * B ^ (1 / 2 : ℂ)
          = (z ^ (n - 1) * B) * (A ^ ((1 - 1 / (n : ℂ)) / 2) * B ^ (-1 / 2 : ℂ)) := by
              rw [← hB_half]; ring
        _ = (Φ z ^ (n - 1) * deriv Φ z) * g (Φ z) := by rw [hprod_eq, hs_eq]
        _ = Φ z ^ (n - 1) * g (Φ z) * deriv Φ z := by ring
    rw [circleIntegral.integral_congr hR'_pos.le h_integrand_eq]
    -- Split (Φ z)^(n-1) g(Φ z) Φ'(z) using Laurent expansion of g
    let P_phi : ℂ → ℂ := fun z => ∑ k ∈ Finset.range n, c k * (Φ z) ^ (n - 1 - k) * deriv Φ z
    let F_phi : ℂ → ℂ := fun z => ∑ k ∈ Finset.range n, (c k / ((n - k : ℕ) : ℂ)) * (Φ z) ^ (n - k)
    have hP_phi_d : ∀ z, S + 1 < ‖z‖ → HasDerivAt F_phi (P_phi z) z := by
      intro z hz
      have hΦ_d := (hPhi_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)).hasDerivAt
      have hd_term : ∀ k ∈ Finset.range n,
          HasDerivAt (fun ζ : ℂ => (c k / ((n - k : ℕ) : ℂ)) * (Φ ζ) ^ (n - k))
            (c k * (Φ z) ^ (n - 1 - k) * deriv Φ z) z := by
        intro k hk
        have hk_lt : k < n := Finset.mem_range.mp hk
        have hnk_ne : ((n - k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub : n - k - 1 = n - 1 - k := by omega
        exact (((hasDerivAt_pow (n - k) (Φ z)).comp z hΦ_d).const_mul (c k / ((n - k : ℕ) : ℂ))).congr_deriv
          (by rw [hsub]; field_simp [hnk_ne] <;> ring)
      simpa [F_phi, P_phi] using HasDerivAt.fun_sum hd_term
    have hP_phi_int_zero : (∮ z in C(0, R'), P_phi z) = 0 := by
      have hs_S1 : Metric.sphere (0 : ℂ) R' ⊆ {z : ℂ | S + 1 < ‖z‖} := fun z hz => by
        have hnz : ‖z‖ = R' := by simpa using hz
        have h1 : R_big ≤ R_Z := (le_max_right R_Z_raw R_big).trans (le_max_left _ _)
        change S + 1 < ‖z‖; linarith [h1, hR_big_eq]
      have hdiff_F : DifferentiableOn ℂ F_phi {z : ℂ | S + 1 < ‖z‖} := fun z hz =>
        (hP_phi_d z hz).differentiableAt.differentiableWithinAt
      have hopen_S1 : IsOpen {z : ℂ | S + 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have heq_d : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
          HasDerivAt F_phi (deriv F_phi (circleMap 0 R' θ)) (circleMap 0 R' θ) := fun θ _ => by
        have hm := hs_S1 (circleMap_mem_sphere 0 hR'_pos.le θ)
        exact (hdiff_F.differentiableAt (hopen_S1.mem_nhds hm)).hasDerivAt
      have hint_d : IntervalIntegrable (fun θ => deriv F_phi (circleMap 0 R' θ) * deriv (circleMap 0 R') θ)
          volume 0 (2 * Real.pi) := by
        have hd_cont : ContinuousOn (deriv F_phi) (Metric.sphere 0 R') :=
          (hdiff_F.deriv hopen_S1).continuousOn.mono hs_S1
        have h_der_c : Continuous (fun θ : ℝ => deriv (circleMap 0 R') θ) := by
          simp_rw [deriv_circleMap]
          exact (continuous_circleMap 0 R').mul continuous_const
        exact ((hd_cont.comp_continuous (continuous_circleMap 0 R')
          (fun θ => circleMap_mem_sphere 0 hR'_pos.le θ)).mul h_der_c).intervalIntegrable _ _
      have hz := circleIntegral_deriv_eq_zero heq_d hint_d
      refine (circleIntegral.integral_congr hR'_pos.le fun z hz' => ?_).trans hz
      exact (hP_phi_d z (hs_S1 hz')).deriv.symm
    -- Log term: c n * (Φ z)⁻¹ * deriv Φ z = c n * z⁻¹ + c n * deriv (log ∘ U) z
    let L_U : ℂ → ℂ := fun z => Complex.log (U z)
    have hL_U_diff : ∀ z, R_Z ≤ ‖z‖ → HasDerivAt (fun ζ => c n * L_U ζ)
        (c n * ((Φ z)⁻¹ * deriv Φ z - z⁻¹)) z := by
      intro z hz
      have hz_raw : R_Z_raw ≤ ‖z‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hz)
      have hz_S1 : S + 1 < ‖z‖ := by
        have h1 : R_big ≤ R_Z := (le_max_right R_Z_raw R_big).trans (le_max_left _ _)
        linarith
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hU_b : ‖U z - 1‖ < 1 / 4 := by simpa [dist_eq_norm] using (hR_Z_raw hz_raw).2.2.2.1
      have hU_slit : U z ∈ Complex.slitPlane := mem_slitPlane_of_norm_sub_one_lt (hU_b.trans (by norm_num))
      have hU_ne : U z ≠ 0 := Complex.slitPlane_ne_zero hU_slit
      have hA_b : ‖p.eval z / z ^ n - 1‖ < 1 / 4 := by simpa [dist_eq_norm] using (hR_Z_raw hz_raw).2.1
      have hA_slit : p.eval z / z ^ n ∈ Complex.slitPlane := mem_slitPlane_of_norm_sub_one_lt (hA_b.trans (by norm_num))
      have hd_q : DifferentiableAt ℂ (fun w : ℂ => p.eval w / w ^ n) z :=
        p.differentiableAt.div (differentiableAt_id.pow n) (pow_ne_zero n hz_ne)
      have hU_d : HasDerivAt U (deriv U z) z := (hd_q.cpow_const hA_slit).hasDerivAt
      have hL_d : HasDerivAt L_U (deriv U z / U z) z :=
        ((Complex.hasDerivAt_log hU_slit).comp z hU_d).congr_deriv (by rw [div_eq_mul_inv, mul_comm])
      have hΦ_d : HasDerivAt Φ (deriv Φ z) z :=
        (hPhi_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz_S1)).hasDerivAt
      have hΦ_prod_d : HasDerivAt (fun ζ => ζ * U ζ) (1 * U z + z * deriv U z) z :=
        (hasDerivAt_id z).mul hU_d
      have hΦ_eq_prod : deriv Φ z = U z + z * deriv U z := by
        simpa using hΦ_d.unique hΦ_prod_d
      have halg : deriv U z / U z = (Φ z)⁻¹ * deriv Φ z - z⁻¹ := by
        have hΦ_val : Φ z = z * U z := rfl
        rw [hΦ_val, hΦ_eq_prod]
        field_simp [hz_ne, hU_ne]
        ring
      rw [← halg]
      exact hL_d.const_mul (c n)
    have hc_log_int_zero : (∮ z in C(0, R'), c n * ((Φ z)⁻¹ * deriv Φ z - z⁻¹)) = 0 := by
      have hs_RZ : Metric.sphere (0 : ℂ) R' ⊆ {z : ℂ | R_Z < ‖z‖} := fun z hz => by
        have hnz : ‖z‖ = R' := by simpa using hz
        change R_Z < ‖z‖; linarith
      have hopen_RZ : IsOpen {z : ℂ | R_Z < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hdiff_L : DifferentiableOn ℂ (fun ζ => c n * L_U ζ) {z : ℂ | R_Z < ‖z‖} := fun z hz =>
        (hL_U_diff z (le_of_lt hz)).differentiableAt.differentiableWithinAt
      have heq_d : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun ζ => c n * L_U ζ) (deriv (fun ζ => c n * L_U ζ) (circleMap 0 R' θ))
            (circleMap 0 R' θ) := fun θ _ =>
        (hdiff_L.differentiableAt (hopen_RZ.mem_nhds (hs_RZ (circleMap_mem_sphere 0 hR'_pos.le θ)))).hasDerivAt
      have hint_d : IntervalIntegrable (fun θ => deriv (fun ζ => c n * L_U ζ) (circleMap 0 R' θ) *
          deriv (circleMap 0 R') θ) volume 0 (2 * Real.pi) := by
        have hd_cont : ContinuousOn (deriv (fun ζ => c n * L_U ζ)) (Metric.sphere 0 R') :=
          (hdiff_L.deriv hopen_RZ).continuousOn.mono hs_RZ
        have h_der_c : Continuous (fun θ : ℝ => deriv (circleMap 0 R') θ) := by
          simp_rw [deriv_circleMap]
          exact (continuous_circleMap 0 R').mul continuous_const
        exact ((hd_cont.comp_continuous (continuous_circleMap 0 R')
          (fun θ => circleMap_mem_sphere 0 hR'_pos.le θ)).mul h_der_c).intervalIntegrable _ _
      have hz := circleIntegral_deriv_eq_zero heq_d hint_d
      refine (circleIntegral.integral_congr hR'_pos.le fun z hz' => ?_).trans hz
      exact (hL_U_diff z (le_of_lt (hs_RZ hz'))).deriv.symm
    have hcn_phi_val : (∮ z in C(0, R'), c n * (Φ z)⁻¹ * deriv Φ z) = val_c := by
      have hci_diff : CircleIntegrable (fun z => c n * ((Φ z)⁻¹ * deriv Φ z - z⁻¹)) 0 R' := by
        have hs_RZ : Metric.sphere (0 : ℂ) R' ⊆ {z : ℂ | R_Z < ‖z‖} := fun z hz => by
          have hnz : ‖z‖ = R' := by simpa using hz
          change R_Z < ‖z‖; linarith
        have hopen_RZ : IsOpen {z : ℂ | R_Z < ‖z‖} := isOpen_lt continuous_const continuous_norm
        have hdiff_L : DifferentiableOn ℂ (fun ζ => c n * L_U ζ) {z : ℂ | R_Z < ‖z‖} := fun z hz =>
          (hL_U_diff z (le_of_lt hz)).differentiableAt.differentiableWithinAt
        exact (((hdiff_L.deriv hopen_RZ).continuousOn.mono hs_RZ).congr fun z hz' =>
          (hL_U_diff z (le_of_lt (hs_RZ hz'))).deriv.symm).circleIntegrable hR'_pos.le
      have hci_inv : CircleIntegrable (fun z => c n * z⁻¹) 0 R' := by
        refine (continuousOn_const.mul (continuousOn_inv₀.mono fun z hz => ?_)).circleIntegrable hR'_pos.le
        have hnz : ‖z‖ = R' := by simpa using hz
        exact norm_ne_zero_iff.mp (by linarith)
      have hci_sum := hci_diff.add hci_inv
      have heq_f : EqOn (fun z => c n * (Φ z)⁻¹ * deriv Φ z)
          (fun z => c n * ((Φ z)⁻¹ * deriv Φ z - z⁻¹) + c n * z⁻¹) (Metric.sphere 0 R') := fun z _ => by ring
      rw [circleIntegral.integral_congr hR'_pos.le heq_f, circleIntegral.integral_add hci_diff hci_inv,
        hc_log_int_zero, zero_add]
      have hsm : (∮ z in C(0, R'), c n * z⁻¹) = c n • ∮ z in C(0, R'), z⁻¹ := by
        simpa [smul_eq_mul] using circleIntegral.integral_smul (c n) (fun z : ℂ => z⁻¹) 0 R'
      rw [hsm, smul_eq_mul, circleIntegral_inv_eq_two_pi_I hR'_pos.ne']
      dsimp [val_c]; ring
    have hs_S1 : Metric.sphere (0 : ℂ) R' ⊆ {z : ℂ | S + 1 < ‖z‖} := fun z hz => by
      have hnz : ‖z‖ = R' := by simpa using hz
      have h1 : R_big ≤ R_Z := (le_max_right R_Z_raw R_big).trans (le_max_left _ _)
      change S + 1 < ‖z‖; linarith [h1, hR_big_eq]
    have hs_RZ : Metric.sphere (0 : ℂ) R' ⊆ {z : ℂ | R_Z < ‖z‖} := fun z hz => by
      have hnz : ‖z‖ = R' := by simpa using hz
      change R_Z < ‖z‖; linarith
    have hci_tot : CircleIntegrable (fun z => Φ z ^ (n - 1) * g (Φ z) * deriv Φ z) 0 R' := by
      refine ((hdiff_hInt.continuousOn.mono hs_S1).congr fun z hz => (h_integrand_eq hz).symm).circleIntegrable hR'_pos.le
    have hci_P : CircleIntegrable P_phi 0 R' := by
      have hopen_S1 : IsOpen {z : ℂ | S + 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hΦc : ContinuousOn Φ (Metric.sphere 0 R') := hPhi_diff.continuousOn.mono hs_S1
      have hdΦc : ContinuousOn (deriv Φ) (Metric.sphere 0 R') := (hPhi_diff.deriv hopen_S1).continuousOn.mono hs_S1
      exact (continuousOn_finsetSum _ fun k _ =>
        ((continuousOn_const.mul (hΦc.pow _)).mul hdΦc)).circleIntegrable hR'_pos.le
    have hci_cn : CircleIntegrable (fun z => c n * (Φ z)⁻¹ * deriv Φ z) 0 R' := by
      have hopen_S1 : IsOpen {z : ℂ | S + 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hΦc : ContinuousOn Φ (Metric.sphere 0 R') := hPhi_diff.continuousOn.mono hs_S1
      have hdΦc : ContinuousOn (deriv Φ) (Metric.sphere 0 R') := (hPhi_diff.deriv hopen_S1).continuousOn.mono hs_S1
      exact ((continuousOn_const.mul (hΦc.inv₀ fun z hz => by
        have hnz : ‖z‖ = R' := by simpa using hz
        exact norm_ne_zero_iff.mp (by linarith [hPhi_norm_low z (le_of_lt (hs_RZ hz)), hnz, hR'_pos]))).mul hdΦc).circleIntegrable hR'_pos.le
    have hci_app := hci_P.add hci_cn
    have hsub_eq : (∮ z in C(0, R'), Φ z ^ (n - 1) * g (Φ z) * deriv Φ z) - val_c =
        ∮ z in C(0, R'), (Φ z ^ (n - 1) * g (Φ z) * deriv Φ z - (P_phi z + c n * (Φ z)⁻¹ * deriv Φ z)) := by
      have h1 : (∮ z in C(0, R'), Φ z ^ (n - 1) * g (Φ z) * deriv Φ z) - val_c =
          (∮ z in C(0, R'), Φ z ^ (n - 1) * g (Φ z) * deriv Φ z) -
            ((∮ z in C(0, R'), P_phi z) + ∮ z in C(0, R'), c n * (Φ z)⁻¹ * deriv Φ z) := by
        rw [hP_phi_int_zero, zero_add, hcn_phi_val]
      have hci_app' : CircleIntegrable (fun z => P_phi z + c n * (Φ z)⁻¹ * deriv Φ z) 0 R' := hci_app
      rw [h1, ← circleIntegral.integral_add hci_P hci_cn, ← circleIntegral.integral_sub hci_tot hci_app']
    rw [hsub_eq]
    refine circleIntegral.norm_integral_le_of_norm_le_const hR'_pos.le fun z hz => ?_
    have hz_raw : R_Z_raw ≤ ‖z‖ := by linarith [(hZ_ball z hz).2]
    have hz_Z : R_Z ≤ ‖z‖ := (hZ_ball z hz).1
    have hz_S1 : S + 1 < ‖z‖ := hs_S1 hz
    have hnz : ‖z‖ = R' := by simpa using hz
    have hspec := hR_Z_raw hz_raw
    have hPhi_tail : R_tail ≤ ‖Φ z‖ := hspec.2.2.2.2.2.2
    have hPhi_gt1 : 1 < ‖Φ z‖ := hspec.1.1
    have hg_b : ‖g (Φ z) - 1‖ < 1 / 4 := by simpa [dist_eq_norm] using hspec.2.2.2.2.2.1
    have hg_low : 3 / 4 ≤ ‖g (Φ z)‖ := by
      have := norm_sub_norm_le 1 (g (Φ z)); rw [norm_one, norm_sub_rev] at this; linarith
    have hΦ_d : HasDerivAt Φ (deriv Φ z) z :=
      (hPhi_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz_S1)).hasDerivAt
    have hφ_d : HasDerivAt φ (deriv φ (Φ z)) (Φ z) := (hφ (Φ z) hPhi_gt1).differentiableAt.hasDerivAt
    have hcomp_eq : (fun ζ => φ (Φ ζ)) =ᶠ[𝓝 z] id := by
      filter_upwards [Metric.ball_mem_nhds z one_pos] with ζ hζ
      have hζ_norm : R_Z_raw ≤ ‖ζ‖ := by
        have htri : ‖z‖ ≤ ‖z - ζ‖ + ‖ζ‖ := by simpa using norm_add_le (z - ζ) ζ
        have hdz : ‖z - ζ‖ < 1 := by rw [Metric.mem_ball, Complex.dist_eq, norm_sub_rev] at hζ; exact hζ
        linarith [(hZ_ball z hz).2]
      exact (hR_Z_raw hζ_norm).1.2
    have hchain_one : deriv φ (Φ z) * deriv Φ z = 1 :=
      (hφ_d.comp z hΦ_d).unique ((hasDerivAt_id z).congr_of_eventuallyEq hcomp_eq)
    have hdPhi_bnd : ‖deriv Φ z‖ ≤ 2 := by
      have h1 : ‖deriv φ (Φ z)‖ * ‖deriv Φ z‖ = 1 := by rw [← norm_mul, hchain_one, norm_one]
      have h2 : (9 / 16 : ℝ) ≤ ‖deriv φ (Φ z)‖ := by
        rw [← hg_sq (Φ z) hPhi_gt1, norm_pow]
        exact (by norm_num : (9 / 16 : ℝ) = (3 / 4) ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) hg_low 2)
      have hle2 : (9 / 16 : ℝ) * ‖deriv Φ z‖ ≤ 1 := (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq h1
      linarith
    have hPhi_lo : (1 / 2 : ℝ) * R' ≤ ‖Φ z‖ := hnz ▸ hPhi_norm_low z hz_Z
    have hinv_le : (‖Φ z‖⁻¹) ^ 2 ≤ (2 / R') ^ 2 := by
      have h1 : ‖Φ z‖⁻¹ ≤ 2 / R' :=
        (inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * R') hPhi_lo).trans_eq (by field_simp [hR'_pos.ne'])
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) h1 2
    have htail_Phi := htail (Φ z) hPhi_tail
    have halg_diff : Φ z ^ (n - 1) * g (Φ z) * deriv Φ z - (P_phi z + c n * (Φ z)⁻¹ * deriv Φ z) =
        (Φ z ^ (n - 1) * g (Φ z) - (∑ k ∈ Finset.range n, c k * Φ z ^ (n - 1 - k) + c n * (Φ z)⁻¹)) * deriv Φ z := by
      dsimp [P_phi]; simp only [← Finset.sum_mul]; ring
    rw [halg_diff, norm_mul]
    calc ‖Φ z ^ (n - 1) * g (Φ z) - (∑ k ∈ Finset.range n, c k * Φ z ^ (n - 1 - k) + c n * (Φ z)⁻¹)‖ * ‖deriv Φ z‖
        ≤ (C_t * (‖Φ z‖⁻¹) ^ 2) * 2 := mul_le_mul htail_Phi hdPhi_bnd (norm_nonneg _) (by positivity)
      _ ≤ (C_t * (2 / R') ^ 2) * 2 := by gcongr
      _ = 2 * C_t * (2 / R') ^ 2 := by ring
  have hhInt_val : (∮ z in C(0, R_big), hIntFn z) = val_c := by
    have hnorm_zero : ‖(∮ z in C(0, R_big), hIntFn z) - val_c‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      let R' : ℝ := max (R_Z + 1) ((16 * Real.pi * C_t + 1) / ε)
      have hR'_pos : 0 < R' := by linarith [le_max_left (R_Z + 1) ((16 * Real.pi * C_t + 1) / ε), hR_Z_ge2]
      have h1 := hdiff_bnd_Z R' (le_max_left _ _)
      have h2 : (16 * Real.pi * C_t + 1) / ε ≤ R' := le_max_right _ _
      have h3 : 2 * Real.pi * R' * (2 * C_t * (2 / R') ^ 2) = 16 * Real.pi * C_t / R' := by
        field_simp [hR'_pos.ne']; ring
      have h4 : 16 * Real.pi * C_t / R' ≤ ε := by
        rw [div_le_iff₀ hR'_pos]
        have := (div_le_iff₀ hε).mp h2
        linarith
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  rw [h_w_int, hhInt_val]

set_option maxHeartbeats 800000 in
private lemma A1_laurent_parseval {p : ℂ[X]} {n : ℕ} (hn : 3 ≤ n) (hp : p.Monic) (hdp : p.natDegree = n)
    {φ G g : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (hb : BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖})
    (he : ∀ w, 1 < ‖w‖ → p.eval (φ w) = w ^ n)
    (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = 1) (hG' : HasDerivAt G 0 0)
    (hinfty : ∀ᶠ w in Bornology.cobounded ℂ, φ w = w * G w⁻¹)
    (hg_an : AnalyticOnNhd ℂ g {w | 1 < ‖w‖})
    (hg_sq : ∀ w, 1 < ‖w‖ → g w ^ 2 = deriv φ w)
    (hg_lim : Tendsto g (Bornology.cobounded ℂ) (𝓝 1))
    {r : ℝ} (hr : 1 < r) :
    let D : ℂ[X] := C ((n : ℂ)⁻¹) * p.derivative
    let Qq : ℂ[X] := C ((n : ℂ)⁻¹) * (p ^ 2 /ₘ D)
    let A₁ : ℂ[X] := C (1 / 2 : ℂ) * Qq.derivative
    let a : ℝ := (1 + 1 / (n : ℝ)) / 2
    let b : ℝ := (1 - 1 / (n : ℝ)) / 2
    2 * Real.pi * (a ^ 2 + b ^ 2 * (‖∮ w in C(0, (1 + r) / 2), w ^ (n - 1) * g w‖ / (2 * Real.pi)) ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖A₁.eval (φ (circleMap 0 r θ))‖ ^ 2 * (r * ‖deriv φ (circleMap 0 r θ)‖) := by
  intro D Qq A₁ a b
  have hn_pos : 0 < n := by omega
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hp_lc : p.coeff n = 1 := by simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
  -- Algebraic properties of D, Qq, Rq, A1
  have hD_coeff : D.coeff (n - 1) = 1 := by
    dsimp [D]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative, show n - 1 + 1 = n by omega,
      hp_lc, one_mul, show ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) from by exact_mod_cast (by omega : n - 1 + 1 = n),
      inv_mul_cancel₀ hn_c]
  have hD_deg_le : D.natDegree ≤ n - 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_derivative_le p).trans (by rw [hdp]))
  have hD_deg : D.natDegree = n - 1 :=
    le_antisymm hD_deg_le (Polynomial.le_natDegree_of_ne_zero (hD_coeff.trans_ne one_ne_zero))
  have hD_mon : D.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hD_deg]; exact hD_coeff
  have hp2_mon : (p ^ 2).Monic := hp.pow 2
  have hp2_deg : (p ^ 2).natDegree = 2 * n := by
    rw [pow_two, Polynomial.natDegree_mul hp.ne_zero hp.ne_zero, hdp]; ring
  let Q₀ : ℂ[X] := p ^ 2 /ₘ D
  let Rq : ℂ[X] := p ^ 2 %ₘ D
  have hD_deg_le_p2 : D.degree ≤ (p ^ 2).degree := by
    rw [Polynomial.degree_eq_natDegree hD_mon.ne_zero, Polynomial.degree_eq_natDegree hp2_mon.ne_zero,
      hD_deg, hp2_deg]
    exact_mod_cast (by omega : n - 1 ≤ 2 * n)
  have hQ₀_deg : Q₀.natDegree = n + 1 := by
    dsimp [Q₀]
    rw [Polynomial.natDegree_divByMonic (p ^ 2) hD_mon, hp2_deg, hD_deg]
    omega
  have hQ₀_lc : Q₀.coeff (n + 1) = 1 := by
    have hlc := Polynomial.leadingCoeff_divByMonic_of_monic hD_mon hD_deg_le_p2
    rw [hp2_mon.leadingCoeff, Polynomial.leadingCoeff, hQ₀_deg] at hlc
    exact hlc
  have hQq_coeff : Qq.coeff (n + 1) = (n : ℂ)⁻¹ := by
    change (C ((n : ℂ)⁻¹) * Q₀).coeff (n + 1) = (n : ℂ)⁻¹
    rw [Polynomial.coeff_C_mul, hQ₀_lc, mul_one]
  have hQq_deg_le : Qq.natDegree ≤ n + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans hQ₀_deg.le
  have hA1_deg_le : A₁.natDegree ≤ n :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_derivative_le Qq).trans (by omega))
  have hA1_coeff : A₁.coeff n = (a : ℂ) := by
    dsimp [A₁, a]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative, hQq_coeff]
    push_cast; field_simp [hn_c] <;> ring
  have hpoly_id : p.derivative * Qq + Rq = p ^ 2 := by
    have hdiv := Polynomial.modByMonic_add_div (p ^ 2) D
    have hmul : p.derivative * Qq = D * Q₀ := by
      dsimp [D, Qq, Q₀]
      calc p.derivative * (C ((n : ℂ)⁻¹) * (p ^ 2 /ₘ D))
          = (C (n : ℂ) * (C ((n : ℂ)⁻¹) * p.derivative)) * (C ((n : ℂ)⁻¹) * (p ^ 2 /ₘ D)) := by
              rw [← mul_assoc (C (n : ℂ)), ← C_mul, mul_inv_cancel₀ hn_c, C_1, one_mul]
        _ = (C ((n : ℂ)⁻¹) * p.derivative) * (C (n : ℂ) * C ((n : ℂ)⁻¹) * (p ^ 2 /ₘ D)) := by ring
        _ = (C ((n : ℂ)⁻¹) * p.derivative) * (p ^ 2 /ₘ D) := by
              rw [← C_mul, mul_inv_cancel₀ hn_c, C_1, one_mul]
    rw [hmul, add_comm]; exact hdiv
  have hRq_deg : Rq = 0 ∨ Rq.natDegree ≤ n - 2 := by
    by_cases h0 : Rq = 0
    · exact Or.inl h0
    · right
      have hlt := Polynomial.degree_modByMonic_lt (p ^ 2) hD_mon
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hD_mon.ne_zero, hD_deg] at hlt
      have : Rq.natDegree < n - 1 := by exact_mod_cast hlt
      omega
  -- Define H and J
  let H : ℂ → ℂ := fun w => A₁.eval (φ w) * g w
  have hH_an : AnalyticOnNhd ℂ H {w : ℂ | 1 < ‖w‖} := fun w hw =>
    ((A₁.differentiable.analyticAt _).comp (hφ w hw)).mul (hg_an w hw)
  have hu_inv : Tendsto (fun u : ℂ => u⁻¹) (𝓝[≠] (0 : ℂ)) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm : Tendsto (fun u : ℂ => ‖u‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa [norm_zero] using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds,
        Eventually.mono self_mem_nhdsWithin fun u hu => norm_pos_iff.mpr hu⟩
    simpa only [Function.comp_def, norm_inv] using tendsto_inv_nhdsGT_zero.comp hnorm
  have hJ_lim : Tendsto (fun u : ℂ => u ^ n * H u⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 (a : ℂ)) := by
    have hG_w : Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 1) :=
      hG0 ▸ hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hsum_lim : Tendsto (fun u : ℂ => ∑ k ∈ Finset.range (n + 1),
        A₁.coeff k * u ^ (n - k) * G u ^ k) (𝓝[≠] (0 : ℂ)) (𝓝 (a : ℂ)) := by
      have hterm : ∀ k ∈ Finset.range n,
          Tendsto (fun u : ℂ => A₁.coeff k * u ^ (n - k) * G u ^ k) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        intro k hk
        have hk_lt : k < n := Finset.mem_range.mp hk
        have h1 : Tendsto (fun u : ℂ => u ^ (n - k)) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
          ((continuous_id.pow (n - k)).continuousAt.mono_left nhdsWithin_le_nhds).trans_eq
            (by simp [zero_pow (by omega : n - k ≠ 0)])
        have h2 : Tendsto (fun u : ℂ => G u ^ k) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
          simpa using hG_w.pow k
        simpa using (tendsto_const_nhds.mul h1).mul h2
      have htop : Tendsto (fun u : ℂ => A₁.coeff n * u ^ (n - n) * G u ^ n) (𝓝[≠] (0 : ℂ)) (𝓝 (a : ℂ)) := by
        have h2 : Tendsto (fun u : ℂ => G u ^ n) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
          simpa using hG_w.pow n
        simpa [hA1_coeff] using (tendsto_const_nhds.mul h2)
      have hsum_n : Tendsto (fun u : ℂ => ∑ k ∈ Finset.range n, A₁.coeff k * u ^ (n - k) * G u ^ k)
          (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        simpa using tendsto_finsetSum _ hterm
      have htot := hsum_n.add htop
      simpa only [zero_add, Finset.sum_range_succ] using htot
    have hpoly_lim : Tendsto (fun u : ℂ => u ^ n * A₁.eval (φ u⁻¹)) (𝓝[≠] (0 : ℂ)) (𝓝 (a : ℂ)) := by
      refine hsum_lim.congr' ?_
      filter_upwards [hu_inv.eventually hinfty, self_mem_nhdsWithin] with u hu hu0
      rw [hu, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hA1_deg_le), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : u ^ n = u ^ (n - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hk_le]
      rw [mul_pow, inv_pow, inv_inv, hpow]
      calc A₁.coeff k * u ^ (n - k) * G u ^ k
          = A₁.coeff k * u ^ (n - k) * (u ^ k * (u ^ k)⁻¹) * G u ^ k := by
            rw [mul_inv_cancel₀ (pow_ne_zero k hu0), mul_one]
        _ = u ^ (n - k) * u ^ k * (A₁.coeff k * ((u ^ k)⁻¹ * G u ^ k)) := by ring
    have hg_u : Tendsto (fun u : ℂ => g u⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 1) := hg_lim.comp hu_inv
    simpa only [H, ← mul_assoc, mul_one] using hpoly_lim.mul hg_u
  let J : ℂ → ℂ := fun u => if u = 0 then (a : ℂ) else u ^ n * H u⁻¹
  have hJ_diff_ball : DifferentiableOn ℂ J (Metric.ball 0 1) := by
    have hd_punct : ∀ᶠ u in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ J u := by
      filter_upwards [hu_inv.eventually (eventually_cobounded_le_norm (E := ℂ) 2),
        self_mem_nhdsWithin] with u hu hu0
      have hinv_in : u⁻¹ ∈ {w : ℂ | 1 < ‖w‖} := by change 1 < ‖u⁻¹‖; linarith
      have hdiff : DifferentiableAt ℂ (fun z : ℂ => z ^ n * H z⁻¹) u :=
        (differentiableAt_id.pow n).mul ((hH_an _ hinv_in).differentiableAt.comp u (differentiableAt_inv hu0))
      refine hdiff.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hu0] with z hz
      simp [J, hz]
    have hc0 : ContinuousAt J 0 := by
      have hJ0 : J 0 = (a : ℂ) := if_pos rfl
      rw [ContinuousAt, hJ0]
      have hlim' : Tendsto J (𝓝[≠] (0 : ℂ)) (𝓝 (a : ℂ)) := by
        refine hJ_lim.congr' (Eventually.mono self_mem_nhdsWithin fun u (hu : u ≠ 0) => ?_)
        simp [J, hu]
      rw [← nhdsNE_sup_pure 0, tendsto_sup]
      rw [← hJ0] at hlim' ⊢
      exact ⟨hlim', tendsto_pure_nhds J 0⟩
    have ha0 : AnalyticAt ℂ J 0 :=
      Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd_punct hc0
    have hd_compl : DifferentiableOn ℂ J (Metric.ball 0 1 \ {0}) := by
      intro u hu
      have hu0 : u ≠ 0 := hu.2
      have hinv_in : u⁻¹ ∈ {w : ℂ | 1 < ‖w‖} := by
        have h1 : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu.1
        have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        change 1 < ‖u⁻¹‖; rw [norm_inv]; exact one_lt_inv₀ hpos |>.mpr h1
      have hdiff : DifferentiableAt ℂ (fun z : ℂ => z ^ n * H z⁻¹) u :=
        (differentiableAt_id.pow n).mul ((hH_an _ hinv_in).differentiableAt.comp u (differentiableAt_inv hu0))
      refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [eventually_ne_nhds hu0] with z hz
      simp [J, hz]
    exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds 0 one_pos)).mp ⟨hd_compl, hc0⟩
  -- Power series of J on closedBall 0 R_u with r⁻¹ < R_u < 1
  let R_u_val : ℝ := (1 + r⁻¹) / 2
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hrinv_lt1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hRu_pos : 0 < R_u_val := by dsimp [R_u_val]; positivity
  have hrinv_lt_Ru : r⁻¹ < R_u_val := by dsimp [R_u_val]; linarith
  have hRu_lt1 : R_u_val < 1 := by dsimp [R_u_val]; linarith
  let R_u : ℝ≥0 := ⟨R_u_val, hRu_pos.le⟩
  have hJ_ps : HasFPowerSeriesOnBall J (cauchyPowerSeries J 0 R_u) 0 R_u :=
    (hJ_diff_ball.mono (Metric.closedBall_subset_ball hRu_lt1)).hasFPowerSeriesOnBall hRu_pos
  let d : ℕ → ℂ := (cauchyPowerSeries J 0 R_u).coeff
  have hd0 : d 0 = (a : ℂ) := by
    have h0 := hJ_ps.hasFPowerSeriesAt.coeff_zero (fun _ => 1)
    change d 0 = J 0 at h0
    exact h0.trans (if_pos rfl)
  -- Express d n as contour integral of w⁻¹ H(w) on R_w := R_u⁻¹
  let R_w : ℝ := R_u_val⁻¹
  have hRw_gt1 : 1 < R_w := one_lt_inv₀ hRu_pos |>.mpr hRu_lt1
  have hdn_w : d n = (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0, R_w), w⁻¹ * H w := by
    have hdn_def : d n = (2 * Real.pi * Complex.I)⁻¹ * ∮ u in C(0, R_u_val), u⁻¹ ^ n * u⁻¹ * J u := by
      change ((cauchyPowerSeries J 0 R_u n) fun _ => (1 : ℂ)) = _
      rw [show (R_u : ℝ) = R_u_val from rfl] at *
      simp only [cauchyPowerSeries_apply, smul_eq_mul, inv_pow, mul_assoc, sub_zero, Fin.prod_const,
        one_pow, one_mul]
      congr 1
      refine circleIntegral.integral_congr hRu_pos.le fun u _ => ?_
      ring
    rw [hdn_def]
    congr 1
    -- Change variables u = R_u_val * exp(θ*I) -> w = R_w * exp(-θ*I)
    have hint_eq : (∮ u in C(0, R_u_val), u⁻¹ ^ n * u⁻¹ * J u) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.I * H (circleMap 0 R_w (-θ)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      let u := circleMap 0 R_u_val θ
      have hu_ne : u ≠ 0 := circleMap_ne_center hRu_pos.ne'
      have hu_inv_eq : u⁻¹ = circleMap 0 R_w (-θ) := by
        dsimp [u, R_w, circleMap]
        rw [zero_add, zero_add, mul_inv, Complex.ofReal_inv, ← Complex.exp_neg,
          show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      have hJ_u : J u = u ^ n * H u⁻¹ := if_neg hu_ne
      dsimp only
      change deriv (circleMap 0 R_u_val) θ * (u⁻¹ ^ n * u⁻¹ * J u) = _
      rw [hJ_u, deriv_circleMap]
      calc (u * Complex.I) * (u⁻¹ ^ n * u⁻¹ * (u ^ n * H u⁻¹))
          = Complex.I * ((u * u⁻¹) * (u⁻¹ ^ n * u ^ n) * H u⁻¹) := by ring
        _ = Complex.I * H (circleMap 0 R_w (-θ)) := by
            rw [mul_inv_cancel₀ hu_ne, inv_pow, inv_mul_cancel₀ (pow_ne_zero n hu_ne), one_mul, one_mul, hu_inv_eq]
    have hint_w : (∮ w in C(0, R_w), w⁻¹ * H w) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.I * H (circleMap 0 R_w θ) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [smul_eq_mul, deriv_circleMap]
      have hne : circleMap 0 R_w θ ≠ 0 := circleMap_ne_center (zero_lt_one.trans hRw_gt1).ne'
      calc (circleMap 0 R_w θ * Complex.I) * ((circleMap 0 R_w θ)⁻¹ * H (circleMap 0 R_w θ))
          = Complex.I * ((circleMap 0 R_w θ * (circleMap 0 R_w θ)⁻¹) * H (circleMap 0 R_w θ)) := by ring
        _ = Complex.I * H (circleMap 0 R_w θ) := by rw [mul_inv_cancel₀ hne, one_mul]
    rw [hint_eq, hint_w]
    have hcomp := intervalIntegral.integral_comp_neg (fun θ : ℝ => Complex.I * H (circleMap 0 R_w θ)) (a := 0) (b := 2 * Real.pi)
    rw [neg_zero] at hcomp
    have hper : Function.Periodic (fun θ : ℝ => Complex.I * H (circleMap 0 R_w θ)) (2 * Real.pi) := by
      intro θ; simp [periodic_circleMap 0 R_w θ]
    have hshift := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
    simp only [neg_add_cancel, zero_add] at hshift
    exact hcomp.trans hshift
  -- Pointwise identity on {1 < ‖w‖}
  let S₂ : ℂ → ℂ := fun w => Rq.eval (φ w) / p.derivative.eval (φ w)
  have hpd_phi_ne : ∀ w : ℂ, 1 < ‖w‖ → p.derivative.eval (φ w) ≠ 0 := by
    intro w hw
    have hmul := exterior_poly_deriv_mul hn_pos hφ he hw
    have hrhs : (n : ℂ) * w ^ (n - 1) ≠ 0 :=
      mul_ne_zero hn_c (pow_ne_zero _ (norm_ne_zero_iff.mp (zero_lt_one.trans hw).ne'))
    intro h0; rw [h0, zero_mul] at hmul; exact hrhs hmul.symm
  have hS₂_an : AnalyticOnNhd ℂ S₂ {w : ℂ | 1 < ‖w‖} := fun w hw =>
    ((Rq.differentiable.analyticAt _).comp (hφ w hw)).div
      ((p.derivative.differentiable.analyticAt _).comp (hφ w hw)) (hpd_phi_ne w hw)
  have h_ptwise : ∀ w : ℂ, 1 < ‖w‖ →
      w⁻¹ * H w = -((b : ℂ) * (w ^ (n - 1) * g w)) +
        (n : ℂ)⁻¹ * deriv (fun u => u ^ n * g u) w -
        (1 / 2 : ℂ) * (w⁻¹ * deriv S₂ w / g w) := by
    intro w hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hw).ne'
    have hg_ne : g w ≠ 0 := by
      intro h0
      have := hg_sq w hw
      rw [h0, sq, zero_mul] at this
      exact exterior_deriv_ne_zero hn_pos hφ he hw this.symm
    have hpd_ne := hpd_phi_ne w hw
    have hQ_eq : ∀ u : ℂ, 1 < ‖u‖ → Qq.eval (φ u) = (n : ℂ)⁻¹ * u ^ (n + 1) * g u ^ 2 - S₂ u := by
      intro u hu
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hu).ne'
      have h1 := congrArg (Polynomial.eval (φ u)) hpoly_id
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, he u hu] at h1
      have hmul := exterior_poly_deriv_mul hn_pos hφ he hu
      rw [← hg_sq u hu] at hmul
      have hpd_u := hpd_phi_ne u hu
      have hdiv : Qq.eval (φ u) = (u ^ n) ^ 2 / p.derivative.eval (φ u) - S₂ u := by
        dsimp [S₂]
        rw [← h1]
        field_simp [hpd_u]; ring
      rw [hdiv]
      congr 1
      have hpow : (u ^ n) ^ 2 = u ^ (n + 1) * u ^ (n - 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hinv_pd : (p.derivative.eval (φ u))⁻¹ = (n : ℂ)⁻¹ * (u ^ (n - 1))⁻¹ * g u ^ 2 := by
        have : p.derivative.eval (φ u) * g u ^ 2 = (n : ℂ) * u ^ (n - 1) := hmul
        have hnz : (n : ℂ) * u ^ (n - 1) ≠ 0 := mul_ne_zero hn_c (pow_ne_zero _ hu_ne)
        field_simp [hpd_u, hn_c, pow_ne_zero _ hu_ne]
        exact this.symm
      rw [div_eq_mul_inv, hinv_pd, hpow]
      have h1_ne : u ^ (n - 1) ≠ 0 := pow_ne_zero _ hu_ne
      field_simp [hn_c, h1_ne] <;> ring
    have hD_open : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hφ_d : HasDerivAt φ (g w ^ 2) w := by
      rw [hg_sq w hw]; exact (hφ w hw).differentiableAt.hasDerivAt
    have hQq_d : HasDerivAt (fun u => Qq.eval (φ u)) (2 * H w * g w) w :=
      ((Qq.hasDerivAt (φ w)).comp w hφ_d).congr_deriv
        (by dsimp [H, A₁]; simp [Polynomial.eval_mul, Polynomial.eval_C]; ring)
    have hg_d : HasDerivAt g (deriv g w) w := (hg_an w hw).differentiableAt.hasDerivAt
    have hS₂_d : HasDerivAt S₂ (deriv S₂ w) w := (hS₂_an w hw).differentiableAt.hasDerivAt
    have hrhs_d : HasDerivAt (fun u => (n : ℂ)⁻¹ * u ^ (n + 1) * g u ^ 2 - S₂ u)
        ((n : ℂ)⁻¹ * (((n + 1 : ℕ) : ℂ) * w ^ n * g w ^ 2 +
          w ^ (n + 1) * (2 * g w * deriv g w)) - deriv S₂ w) w := by
      have hpow_d := (hasDerivAt_pow (n + 1) w).const_mul ((n : ℂ)⁻¹)
      have hg2_d : HasDerivAt (fun u => g u ^ 2) (2 * g w * deriv g w) w :=
        ((hasDerivAt_pow 2 (g w)).comp w hg_d).congr_deriv (by simp)
      exact ((hpow_d.mul hg2_d).sub hS₂_d).congr_deriv (by simp only [Nat.add_sub_cancel]; ring)
    have hderiv_eq : 2 * H w * g w =
        (n : ℂ)⁻¹ * (((n + 1 : ℕ) : ℂ) * w ^ n * g w ^ 2 +
          w ^ (n + 1) * (2 * g w * deriv g w)) - deriv S₂ w :=
      hQq_d.unique (hrhs_d.congr_of_eventuallyEq (Eventually.mono (hD_open.mem_nhds hw) hQ_eq))
    have hpow_d_ug : deriv (fun u => u ^ n * g u) w =
        (n : ℂ) * w ^ (n - 1) * g w + w ^ n * deriv g w := by
      have hd := (hasDerivAt_pow n w).mul hg_d
      exact hd.deriv
    rw [hpow_d_ug]
    have h2gw : 2 * w * g w ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hw_ne) hg_ne
    have hb_c : (b : ℂ) = ((n : ℂ) - 1) / (2 * (n : ℂ)) := by
      dsimp [b]; push_cast; field_simp [hn_c] <;> ring
    rw [hb_c]
    have hwn : w ^ n = w ^ (n - 1) * w := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hwn1 : w ^ (n + 1) = w ^ (n - 1) * w * w := by
      rw [pow_succ, hwn]
    have h_alg := congrArg (fun z => z / (2 * w * g w)) hderiv_eq
    have h_lhs : (2 * H w * g w) / (2 * w * g w) = w⁻¹ * H w := by
      field_simp [hw_ne, hg_ne]
    rw [h_lhs] at h_alg
    rw [h_alg, hwn, hwn1]
    push_cast
    field_simp [hw_ne, hg_ne, hn_c]
    ring
  -- Show ∮ w in C(0, R_w), w⁻¹ * deriv S₂ w / g w = 0
  have hS₂_int_zero : (∮ w in C(0, R_w), w⁻¹ * deriv S₂ w / g w) = 0 := by
    let fS : ℂ → ℂ := fun w => w⁻¹ * deriv S₂ w / g w
    have hg_ne_D : ∀ w, 1 < ‖w‖ → g w ≠ 0 := fun w hw h0 => by
      have := hg_sq w hw; rw [h0, sq, zero_mul] at this
      exact exterior_deriv_ne_zero hn_pos hφ he hw this.symm
    have hD_open : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hfS_diff : DifferentiableOn ℂ fS {w : ℂ | 1 < ‖w‖} := by
      intro w hw
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hw).ne'
      have hS₂d_an : AnalyticAt ℂ (deriv S₂) w := (hS₂_an w hw).deriv
      exact (((differentiableAt_inv hw_ne).mul hS₂d_an.differentiableAt).div
        (hg_an w hw).differentiableAt (hg_ne_D w hw)).differentiableWithinAt
    -- Bound ‖S₂ w‖ ≤ C_S * ‖w‖⁻¹ for large w
    let S_p : ℝ := ∑ k ∈ Finset.range n, ‖p.coeff k‖
    let C_R : ℝ := ∑ k ∈ Finset.range (n - 1), ‖Rq.coeff k‖
    have hPhi_norm_lim : Tendsto (fun w => ‖φ w‖ / ‖w‖) (Bornology.cobounded ℂ) (𝓝 1) := by
      have h1 : Tendsto (fun w => φ w / w) (Bornology.cobounded ℂ) (𝓝 1) := by
        have hG_lim : Tendsto (fun w : ℂ => G w⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
          rw [← hG0]
          exact hG.continuousAt.tendsto.comp tendsto_inv₀_cobounded
        refine hG_lim.congr' ?_
        filter_upwards [hinfty, eventually_cobounded_le_norm (E := ℂ) 1] with w hw hw1
        have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        rw [hw, mul_div_cancel_left₀ _ hw0]
      simpa [norm_div, norm_one] using h1.norm
    have hpd_lim : Tendsto (fun z : ℂ => p.derivative.eval z / ((n : ℂ) * z ^ (n - 1)))
        (Bornology.cobounded ℂ) (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [eventually_cobounded_le_norm (E := ℂ) (max 1 ((S_p + 1) / ε))] with z hz
      have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
      have hzS : (S_p + 1) / ε ≤ ‖z‖ := (le_max_right _ _).trans hz
      have hz_pos : 0 < ‖z‖ := by linarith
      rw [dist_eq_norm]
      refine (monic_deriv_div_pow_sub_one_le (by omega) hp hdp hz1).trans_lt ?_
      rw [div_lt_iff₀ hz_pos]
      have h2 := (div_le_iff₀ hε).mp hzS
      linarith [Finset.sum_nonneg (s := Finset.range n) (fun k _ => norm_nonneg (p.coeff k))]
    have hPhi_cob : Tendsto φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop.mpr fun M => ?_
      filter_upwards [hPhi_norm_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)),
        eventually_cobounded_le_norm (E := ℂ) (2 * max M 1)] with w hw hnrm
      have hw_lo : 1 / 2 ≤ ‖φ w‖ / ‖w‖ := by
        have := abs_lt.mp (by simpa [Real.dist_eq] using hw); linarith
      have hw_pos : 0 < ‖w‖ := by linarith [le_max_right M 1]
      rw [le_div_iff₀ hw_pos] at hw_lo
      linarith [le_max_left M 1, le_max_right M 1]
    obtain ⟨R_S_raw, _, hR_S_raw⟩ := hasBasis_cobounded_norm.eventually_iff.mp
      ((hPhi_norm_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))).and
      ((hPhi_cob.eventually (hpd_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)))).and
      ((hPhi_cob.eventually (eventually_cobounded_le_norm (E := ℂ) 2)).and
      (hg_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))))))
    let R_S : ℝ := max R_S_raw 2
    let C_S : ℝ := (4 : ℝ) * C_R
    have hC_R_nn : 0 ≤ C_R := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hS₂_bnd : ∀ w : ℂ, R_S ≤ ‖w‖ → ‖S₂ w‖ ≤ C_S * ‖w‖⁻¹ := by
      intro w hw
      have hw_raw : R_S_raw ≤ ‖w‖ := (le_max_left _ _).trans hw
      have hw_pos : 0 < ‖w‖ := by linarith [le_max_right R_S_raw 2]
      have hspec := hR_S_raw hw_raw
      have hPhi_ratio : 1 / 2 ≤ ‖φ w‖ / ‖w‖ ∧ ‖φ w‖ / ‖w‖ ≤ 3 / 2 := by
        have := abs_lt.mp (by simpa [Real.dist_eq] using hspec.1); exact ⟨by linarith, by linarith⟩
      have hPhi_ge1 : 1 ≤ ‖φ w‖ := by linarith [hspec.2.2.1]
      have hPhi_le : ‖φ w‖ ≤ (3 / 2) * ‖w‖ := by linarith [(div_le_iff₀ hw_pos).mp hPhi_ratio.2]
      have hPhi_ge : (1 / 2) * ‖w‖ ≤ ‖φ w‖ := by linarith [(le_div_iff₀ hw_pos).mp hPhi_ratio.1]
      have hpd_lo : 1 / 2 ≤ ‖p.derivative.eval (φ w) / ((n : ℂ) * φ w ^ (n - 1))‖ := by
        have := norm_sub_norm_le 1 (p.derivative.eval (φ w) / ((n : ℂ) * φ w ^ (n - 1)))
        rw [norm_one, norm_sub_rev] at this
        have hb' : ‖p.derivative.eval (φ w) / ((n : ℂ) * φ w ^ (n - 1)) - 1‖ < 1 / 2 := by
          simpa [dist_eq_norm] using hspec.2.1
        linarith
      have hpd_lb : ((n : ℝ) / 2) * ‖φ w‖ ^ (n - 1) ≤ ‖p.derivative.eval (φ w)‖ := by
        rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow,
          le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn_pos) (pow_pos (by linarith) _))] at hpd_lo
        linarith
      have hRq_ub : ‖Rq.eval (φ w)‖ ≤ C_R * ‖φ w‖ ^ (n - 2) := by
        rcases hRq_deg with h0 | hdeg
        · simp [h0]; positivity
        · rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), show (n - 2).succ = n - 1 by omega]
          calc ‖∑ k ∈ Finset.range (n - 1), Rq.coeff k * φ w ^ k‖
              ≤ ∑ k ∈ Finset.range (n - 1), ‖Rq.coeff k * φ w ^ k‖ := norm_sum_le _ _
            _ ≤ ∑ k ∈ Finset.range (n - 1), ‖Rq.coeff k‖ * ‖φ w‖ ^ (n - 2) := by
                refine Finset.sum_le_sum fun k hk => ?_
                rw [norm_mul, norm_pow]
                have hk_le : k ≤ n - 2 := by have := Finset.mem_range.mp hk; omega
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hPhi_ge1 hk_le) (norm_nonneg _)
            _ = C_R * ‖φ w‖ ^ (n - 2) := by rw [← Finset.sum_mul]
      have hpd_pos : 0 < ‖p.derivative.eval (φ w)‖ := by
        have : 0 < ((n : ℝ) / 2) * ‖φ w‖ ^ (n - 1) := mul_pos (by positivity) (pow_pos (by linarith) _)
        linarith
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow_eq : ‖φ w‖ ^ (n - 1) = ‖φ w‖ ^ (n - 2) * ‖φ w‖ := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
      calc ‖S₂ w‖ = ‖Rq.eval (φ w)‖ / ‖p.derivative.eval (φ w)‖ := norm_div _ _
        _ ≤ (C_R * ‖φ w‖ ^ (n - 2)) / (((n : ℝ) / 2) * (‖φ w‖ ^ (n - 2) * ‖φ w‖)) := by
            rw [← hpow_eq]
            exact div_le_div₀ (by positivity) hRq_ub (mul_pos (by positivity) (pow_pos (by linarith) _)) hpd_lb
        _ = (2 * C_R / (n : ℝ)) * ‖φ w‖⁻¹ := by
            have hne : ‖φ w‖ ^ (n - 2) ≠ 0 := pow_ne_zero _ (by linarith)
            have hne2 : ‖φ w‖ ≠ 0 := by linarith
            field_simp [hn_pos.ne', hne, hne2]
        _ ≤ (2 * C_R / 3) * (2 * ‖w‖⁻¹) := by
            have hinv_le : ‖φ w‖⁻¹ ≤ 2 * ‖w‖⁻¹ :=
              (inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * ‖w‖) hPhi_ge).trans_eq (by rw [mul_inv]; norm_num)
            refine mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by norm_num) hn3)
              hinv_le (inv_nonneg.mpr (by linarith)) (by positivity)
        _ ≤ C_S * ‖w‖⁻¹ := by
            dsimp [C_S]
            have : (2 * C_R / 3) * (2 * ‖w‖⁻¹) = (4 / 3 : ℝ) * C_R * ‖w‖⁻¹ := by ring
            rw [this]
            gcongr; norm_num
    -- Cauchy derivative bound: ‖deriv S₂ w‖ ≤ 4 * C_S * ‖w‖⁻² for 2 * R_S ≤ ‖w‖
    have hfS_bnd : ∀ R' : ℝ, max R_w (2 * R_S) ≤ R' →
        ‖∮ w in C(0, R_w), fS w‖ ≤ 2 * Real.pi * (8 * C_S) * (R'⁻¹) ^ 2 := by
      intro R' hR'
      have hR'_gt1 : 1 < R' := by linarith [le_max_left R_w (2 * R_S)]
      have hR'_pos : 0 < R' := zero_lt_one.trans hR'_gt1
      have hR'_RS : 2 * R_S ≤ R' := (le_max_right R_w (2 * R_S)).trans hR'
      have hinv_eq := circleIntegral_eq_of_differentiableOn_exterior one_pos hfS_diff hRw_gt1 hR'_gt1
      rw [hinv_eq]
      refine (circleIntegral.norm_integral_le_of_norm_le_const hR'_pos.le
        (C := 8 * C_S * (R'⁻¹) ^ 3) fun w hw => ?_).trans_eq ?_
      · have hnw : ‖w‖ = R' := by simpa using hw
        have hw_gt1 : 1 < ‖w‖ := hnw.symm ▸ hR'_gt1
        have hw_RS : 2 * R_S ≤ ‖w‖ := hnw.symm ▸ hR'_RS
        have hw_raw : R_S_raw ≤ ‖w‖ := by
          have : R_S ≤ ‖w‖ := by linarith [le_max_right R_S_raw 2]
          exact (le_max_left _ _).trans this
        have hg_lo : 1 / 2 ≤ ‖g w‖ := by
          have := norm_sub_norm_le 1 (g w); rw [norm_one, norm_sub_rev] at this
          have hb' : ‖g w - 1‖ < 1 / 2 := by simpa [dist_eq_norm] using (hR_S_raw hw_raw).2.2.2
          linarith
        -- Cauchy bound on closedBall w (R' / 2)
        have hsub_ext : Metric.closedBall w (R' / 2) ⊆ {z : ℂ | 1 < ‖z‖} := by
          intro ζ hζ
          have hd : ‖w - ζ‖ ≤ R' / 2 := by
            simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_closedBall.mp hζ
          have := norm_sub_norm_le w ζ
          change 1 < ‖ζ‖
          have hRS2 : (2 : ℝ) ≤ R_S := le_max_right R_S_raw 2
          have : R_S ≤ R' / 2 := by linarith
          linarith [hw_RS, hRS2]
        have hS₂_diff_cb : DifferentiableOn ℂ S₂ (Metric.closedBall w (R' / 2)) :=
          (show DifferentiableOn ℂ S₂ {z : ℂ | 1 < ‖z‖} from
            fun z hz => (hS₂_an z hz).differentiableWithinAt).mono hsub_ext
        have hcauchy := DifferentiableOn.deriv_eq_smul_circleIntegral (half_pos hR'_pos) hS₂_diff_cb
        have hderiv_bnd : ‖deriv S₂ w‖ ≤ 4 * C_S * (R'⁻¹) ^ 2 := by
          have heq_norm : ‖(2 * Real.pi * Complex.I) • deriv S₂ w‖ = 2 * Real.pi * ‖deriv S₂ w‖ := by
            rw [norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
          have hcint_bnd : ‖(2 * Real.pi * Complex.I) • deriv S₂ w‖ ≤
              2 * Real.pi * (R' / 2) * ((R' / 2)⁻¹ ^ 2 * (2 * C_S * R'⁻¹)) := by
            rw [← hcauchy]
            refine circleIntegral.norm_integral_le_of_norm_le_const (half_pos hR'_pos).le fun ζ hζ => ?_
            have hdist : ‖ζ - w‖ = R' / 2 := by simpa [dist_eq_norm] using hζ
            have hζ_RS : R_S ≤ ‖ζ‖ := by
              have := norm_sub_norm_le w ζ
              have hdw : ‖w - ζ‖ = R' / 2 := by rw [norm_sub_rev, hdist]
              have : R_S ≤ R' / 2 := by linarith
              linarith [hnw]
            have hζ_ge : R' / 2 ≤ ‖ζ‖ := by
              have := norm_sub_norm_le w ζ
              have hdw : ‖w - ζ‖ = R' / 2 := by rw [norm_sub_rev, hdist]
              linarith [hnw]
            have hS₂_ζ : ‖S₂ ζ‖ ≤ 2 * C_S * R'⁻¹ := by
              refine (hS₂_bnd ζ hζ_RS).trans ?_
              have hinv' : ‖ζ‖⁻¹ ≤ 2 * R'⁻¹ :=
                (inv_anti₀ (half_pos hR'_pos) hζ_ge).trans_eq (by field_simp [hR'_pos.ne'] <;> ring)
              calc C_S * ‖ζ‖⁻¹ ≤ C_S * (2 * R'⁻¹) := mul_le_mul_of_nonneg_left hinv' (by positivity)
                _ = 2 * C_S * R'⁻¹ := by ring
            simp only [one_div, smul_eq_mul, norm_mul, norm_inv, norm_pow, inv_pow, hdist]
            exact mul_le_mul_of_nonneg_left hS₂_ζ (by positivity)
          rw [heq_norm] at hcint_bnd
          have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
          have hcalc : (2 * Real.pi * (R' / 2) * ((R' / 2)⁻¹ ^ 2 * (2 * C_S * R'⁻¹))) / (2 * Real.pi) =
              4 * C_S * (R'⁻¹) ^ 2 := by
            field_simp [h2pi_pos.ne', hR'_pos.ne'] <;> ring
          calc ‖deriv S₂ w‖ = (2 * Real.pi * ‖deriv S₂ w‖) / (2 * Real.pi) := by field_simp [h2pi_pos.ne']
            _ ≤ (2 * Real.pi * (R' / 2) * ((R' / 2)⁻¹ ^ 2 * (2 * C_S * R'⁻¹))) / (2 * Real.pi) :=
              div_le_div_of_nonneg_right hcint_bnd h2pi_pos.le
            _ = 4 * C_S * (R'⁻¹) ^ 2 := hcalc
        rw [norm_div, norm_mul, norm_inv, hnw]
        calc R'⁻¹ * ‖deriv S₂ w‖ / ‖g w‖
            ≤ R'⁻¹ * (4 * C_S * (R'⁻¹) ^ 2) / (1 / 2) := by
                refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hderiv_bnd (inv_nonneg.mpr hR'_pos.le))
                  (by norm_num) hg_lo
          _ = 8 * C_S * (R'⁻¹) ^ 3 := by ring
      · field_simp [hR'_pos.ne'] <;> ring
    have hnorm_zero : ‖∮ w in C(0, R_w), fS w‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      let R' : ℝ := max (max R_w (2 * R_S)) (Real.sqrt ((2 * Real.pi * (8 * C_S) + 1) / ε))
      have hR'_pos : 0 < R' := lt_of_lt_of_le (by linarith [hRw_gt1, le_max_left R_w (2 * R_S)]) (le_max_left _ _)
      have h1 := hfS_bnd R' (le_max_left _ _)
      have hsq_ge : (2 * Real.pi * (8 * C_S) + 1) / ε ≤ R' ^ 2 :=
        (Real.sqrt_le_iff.mp (le_max_right (max R_w (2 * R_S)) (Real.sqrt ((2 * Real.pi * (8 * C_S) + 1) / ε)))).2
      have h2 : 2 * Real.pi * (8 * C_S) * R'⁻¹ ^ 2 = 2 * Real.pi * (8 * C_S) / R' ^ 2 := by ring
      have h3 : 2 * Real.pi * (8 * C_S) / R' ^ 2 ≤ ε := by
        rw [div_le_iff₀ (pow_pos hR'_pos 2)]
        have := (div_le_iff₀ hε).mp hsq_ge
        linarith
      linarith
    exact norm_eq_zero.mp hnorm_zero
  -- Combine contour integrals for d n
  have hdn_eq : d n = -(b : ℂ) * ((2 * Real.pi * Complex.I)⁻¹ *
      ∮ w in C(0, (1 + r) / 2), w ^ (n - 1) * g w) := by
    have hRw_pos : 0 < R_w := zero_lt_one.trans hRw_gt1
    have hD_open : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hg_ne_D : ∀ w, 1 < ‖w‖ → g w ≠ 0 := fun w hw h0 => by
      have := hg_sq w hw; rw [h0, sq, zero_mul] at this
      exact exterior_deriv_ne_zero hn_pos hφ he hw this.symm
    have hdiff_ug : DifferentiableOn ℂ (fun u => u ^ n * g u) {w : ℂ | 1 < ‖w‖} :=
      (differentiableOn_id.pow n).mul fun w hw => (hg_an w hw).differentiableWithinAt
    have h_deriv_int_zero : (∮ w in C(0, R_w), deriv (fun u => u ^ n * g u) w) = 0 := by
      have hs_D : Metric.sphere (0 : ℂ) R_w ⊆ {w : ℂ | 1 < ‖w‖} := fun w hw => by
        have : ‖w‖ = R_w := by simpa using hw
        change 1 < ‖w‖; linarith
      have heq_d : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun u => u ^ n * g u) (deriv (fun u => u ^ n * g u) (circleMap 0 R_w θ))
            (circleMap 0 R_w θ) := fun θ _ =>
        (hdiff_ug.differentiableAt (hD_open.mem_nhds (hs_D (circleMap_mem_sphere 0 hRw_pos.le θ)))).hasDerivAt
      have hint_d : IntervalIntegrable (fun θ => deriv (fun u => u ^ n * g u) (circleMap 0 R_w θ) *
          deriv (circleMap 0 R_w) θ) volume 0 (2 * Real.pi) := by
        have h_der_c : Continuous (fun θ : ℝ => deriv (circleMap 0 R_w) θ) := by
          simp_rw [deriv_circleMap]
          exact (continuous_circleMap 0 R_w).mul continuous_const
        exact (((hdiff_ug.deriv hD_open).continuousOn.mono hs_D).comp_continuous (continuous_circleMap 0 R_w)
          (fun θ => circleMap_mem_sphere 0 hRw_pos.le θ) |>.mul h_der_c).intervalIntegrable _ _
      exact circleIntegral_deriv_eq_zero heq_d hint_d
    have hs_D : Metric.sphere (0 : ℂ) R_w ⊆ {w : ℂ | 1 < ‖w‖} := fun w hw => by
      have : ‖w‖ = R_w := by simpa using hw
      change 1 < ‖w‖; linarith
    have hci_1 : CircleIntegrable (fun w => -(b : ℂ) * (w ^ (n - 1) * g w)) 0 R_w :=
      (continuousOn_const.mul ((continuousOn_id.pow _).mul (hg_an.continuousOn.mono hs_D))).circleIntegrable hRw_pos.le
    have hci_2 : CircleIntegrable (fun w => (n : ℂ)⁻¹ * deriv (fun u => u ^ n * g u) w) 0 R_w :=
      (continuousOn_const.mul ((hdiff_ug.deriv hD_open).continuousOn.mono hs_D)).circleIntegrable hRw_pos.le
    have hci_3 : CircleIntegrable (fun w => (1 / 2 : ℂ) * (w⁻¹ * deriv S₂ w / g w)) 0 R_w := by
      have hS₂d_c : ContinuousOn (deriv S₂) (Metric.sphere 0 R_w) :=
        (show DifferentiableOn ℂ (deriv S₂) {w : ℂ | 1 < ‖w‖} from
          fun w hw => (hS₂_an w hw).deriv.differentiableAt.differentiableWithinAt).continuousOn.mono hs_D
      exact (continuousOn_const.mul (((continuousOn_inv₀.mono fun w hw =>
        (norm_pos_iff.mp (zero_lt_one.trans (hs_D hw)))).mul hS₂d_c).div
        (hg_an.continuousOn.mono hs_D) fun w hw => hg_ne_D w (hs_D hw))).circleIntegrable hRw_pos.le
    have hci_12' : CircleIntegrable
        (fun w => -(b : ℂ) * (w ^ (n - 1) * g w) + (n : ℂ)⁻¹ * deriv (fun u => u ^ n * g u) w) 0 R_w :=
      hci_1.add hci_2
    have heq_f : EqOn (fun w => w⁻¹ * H w)
        (fun w => (-(b : ℂ) * (w ^ (n - 1) * g w) + (n : ℂ)⁻¹ * deriv (fun u => u ^ n * g u) w) -
          (1 / 2 : ℂ) * (w⁻¹ * deriv S₂ w / g w)) (Metric.sphere 0 R_w) := fun w hw => by
      have := h_ptwise w (hs_D hw); rw [← neg_mul] at this; exact this
    have h_int_w : (∮ w in C(0, R_w), w⁻¹ * H w) = -(b : ℂ) * ∮ w in C(0, R_w), w ^ (n - 1) * g w := by
      rw [circleIntegral.integral_congr hRw_pos.le heq_f]
      rw [circleIntegral.integral_sub hci_12' hci_3, circleIntegral.integral_add hci_1 hci_2]
      have hsm1 := circleIntegral.integral_smul (-(b : ℂ)) (fun w => w ^ (n - 1) * g w) 0 R_w
      have hsm2 := circleIntegral.integral_smul ((n : ℂ)⁻¹) (fun w => deriv (fun u => u ^ n * g u) w) 0 R_w
      have hsm3 := circleIntegral.integral_smul (1 / 2 : ℂ) (fun w => w⁻¹ * deriv S₂ w / g w) 0 R_w
      simp only [smul_eq_mul] at hsm1 hsm2 hsm3
      rw [hsm1, hsm2, hsm3, h_deriv_int_zero, hS₂_int_zero, mul_zero, mul_zero, add_zero, sub_zero]
    have h_ann : (∮ w in C(0, R_w), w ^ (n - 1) * g w) =
        ∮ w in C(0, (1 + r) / 2), w ^ (n - 1) * g w := by
      have hdiff_wg : DifferentiableOn ℂ (fun w => w ^ (n - 1) * g w) {w : ℂ | 1 < ‖w‖} :=
        (differentiableOn_id.pow (n - 1)).mul fun w hw => (hg_an w hw).differentiableWithinAt
      have hr2_gt1 : 1 < (1 + r) / 2 := by linarith
      exact circleIntegral_eq_of_differentiableOn_exterior one_pos hdiff_wg hRw_gt1 hr2_gt1
    rw [hdn_w, h_int_w, h_ann]
    ring
  -- Apply circle_power_series_energy to b_ps k := d k * (r : ℂ)⁻¹ ^ k
  let b_ps : ℕ → ℂ := fun k => d k * (r : ℂ)⁻¹ ^ k
  have hb_summable : Summable (fun k => ‖b_ps k‖) := by
    have hr_inv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
    have h_ratio : r⁻¹ / R_u_val < 1 := (div_lt_one hRu_pos).mpr hrinv_lt_Ru
    have hgeom : Summable (fun k : ℕ => ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖J (circleMap 0 R_u_val θ)‖) * (r⁻¹ / R_u_val) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) h_ratio).mul_left _
    refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    have hnorm_dk : ‖d k‖ ≤ ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖J (circleMap 0 R_u_val θ)‖) * R_u_val⁻¹ ^ k := by
      have hnc := norm_cauchyPowerSeries_le J 0 R_u_val k
      have happly : ‖d k‖ ≤ ‖cauchyPowerSeries J 0 R_u_val k‖ := by
        change ‖(cauchyPowerSeries J 0 R_u k) (fun _ : Fin k => (1 : ℂ))‖ ≤
          ‖cauchyPowerSeries J 0 R_u_val k‖
        rw [show (R_u : ℝ) = R_u_val from rfl]
        exact ((cauchyPowerSeries J 0 R_u_val k).le_opNorm (fun _ : Fin k => (1 : ℂ))).trans_eq (by simp)
      rw [abs_of_pos hRu_pos] at hnc
      exact happly.trans hnc
    dsimp [b_ps]
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    calc ‖d k‖ * r⁻¹ ^ k
        ≤ (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J (circleMap 0 R_u_val θ)‖) * R_u_val⁻¹ ^ k) * r⁻¹ ^ k :=
            mul_le_mul_of_nonneg_right hnorm_dk (pow_nonneg hr_inv_pos.le k)
      _ = ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J (circleMap 0 R_u_val θ)‖) * (r⁻¹ / R_u_val) ^ k := by
            rw [div_pow, div_eq_mul_inv, ← inv_pow]; ring
  have hsum_J : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℕ => b_ps k * z ^ k) (J ((r : ℂ)⁻¹ * z)) := by
    intro z hz
    have heball : (r : ℂ)⁻¹ * z ∈ Metric.eball (0 : ℂ) R_u := by
      rw [Metric.mem_eball, edist_zero_right, enorm_lt_coe]
      exact NNReal.coe_lt_coe.mp (by simpa [norm_mul, norm_inv, hz, abs_of_pos hr_pos, show (R_u : ℝ) = R_u_val from rfl] using hrinv_lt_Ru)
    have hhas := hJ_ps.hasSum heball
    rw [zero_add] at hhas
    refine hhas.congr_fun fun k => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_pow]
    dsimp [b_ps, d]; ring
  have henergy := circle_power_series_energy hb_summable hsum_J
  have htwo_terms : ‖b_ps 0‖ ^ 2 + ‖b_ps n‖ ^ 2 ≤
      Real.circleAverage (fun z => ‖J ((r : ℂ)⁻¹ * z)‖ ^ 2) 0 1 := by
    have hsum_pair : (∑ k ∈ ({0, n} : Finset ℕ), ‖b_ps k‖ ^ 2) ≤
        Real.circleAverage (fun z => ‖J ((r : ℂ)⁻¹ * z)‖ ^ 2) 0 1 :=
      henergy.tsum_eq ▸ henergy.summable.sum_le_tsum {0, n} (fun k _ => sq_nonneg _)
    rwa [Finset.sum_pair (by omega : (0 : ℕ) ≠ n)] at hsum_pair
  have havg_eq : Real.circleAverage (fun z => ‖J ((r : ℂ)⁻¹ * z)‖ ^ 2) 0 1 =
      r⁻¹ ^ (2 * n) * ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖H (circleMap 0 r θ)‖ ^ 2) := by
    have hca : Real.circleAverage (fun z => ‖J ((r : ℂ)⁻¹ * z)‖ ^ 2) 0 1 =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J ((r : ℂ)⁻¹ * circleMap 0 1 θ)‖ ^ 2 := by
      simp [Real.circleAverage]
    rw [hca]
    have hint_neg : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖J ((r : ℂ)⁻¹ * circleMap 0 1 θ)‖ ^ 2) =
        r⁻¹ ^ (2 * n) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖H (circleMap 0 r (-θ))‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hz_ne : (r : ℂ)⁻¹ * circleMap 0 1 θ ≠ 0 :=
        mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')) (circleMap_ne_center one_ne_zero)
      have hJ_val : J ((r : ℂ)⁻¹ * circleMap 0 1 θ) =
          ((r : ℂ)⁻¹ * circleMap 0 1 θ) ^ n * H (circleMap 0 r (-θ)) := by
        dsimp only [J]
        rw [if_neg hz_ne]
        congr 2
        rw [circleMap, circleMap, zero_add, zero_add, Complex.ofReal_one, one_mul,
          mul_inv, inv_inv, ← Complex.exp_neg, Complex.ofReal_neg, neg_mul]
      rw [hJ_val, norm_mul, mul_pow, norm_pow, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, norm_circleMap_zero, abs_one, mul_one, ← pow_mul, mul_comm n 2]
    have hper : Function.Periodic (fun θ : ℝ => ‖H (circleMap 0 r θ)‖ ^ 2) (2 * Real.pi) := by
      intro θ; simp [periodic_circleMap 0 r θ]
    have hcomp := intervalIntegral.integral_comp_neg (fun θ : ℝ => ‖H (circleMap 0 r θ)‖ ^ 2) (a := 0) (b := 2 * Real.pi)
    rw [neg_zero] at hcomp
    have hshift := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
    simp only [neg_add_cancel, zero_add] at hshift
    rw [hint_neg, hcomp, hshift]
    ring
  rw [havg_eq] at htwo_terms
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hb_nn : 0 ≤ b := by
    dsimp [b]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn3
    linarith
  have hb0_sq : ‖b_ps 0‖ ^ 2 = a ^ 2 := by
    dsimp [b_ps]; rw [hd0]; simp [abs_of_nonneg ha_nn]
  have hbn_sq : ‖b_ps n‖ ^ 2 =
      (b ^ 2 * (‖∮ w in C(0, (1 + r) / 2), w ^ (n - 1) * g w‖ / (2 * Real.pi)) ^ 2) * r⁻¹ ^ (2 * n) := by
    dsimp [b_ps]
    rw [hdn_eq, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hb_nn,
      norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, ← div_eq_inv_mul, mul_pow, mul_pow, ← pow_mul, mul_comm n 2]
  have hr2n_pos : 0 < r ^ (2 * n) := pow_pos hr_pos _
  have hmul_eq : (2 * Real.pi * r ^ (2 * n)) *
      (r⁻¹ ^ (2 * n) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖H (circleMap 0 r θ)‖ ^ 2)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖H (circleMap 0 r θ)‖ ^ 2 := by
    have hinv2n : r ^ (2 * n) * r⁻¹ ^ (2 * n) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow]
    calc (2 * Real.pi * r ^ (2 * n)) *
          (r⁻¹ ^ (2 * n) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖H (circleMap 0 r θ)‖ ^ 2))
        = (2 * Real.pi * (2 * Real.pi)⁻¹) * (r ^ (2 * n) * r⁻¹ ^ (2 * n)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖H (circleMap 0 r θ)‖ ^ 2 := by ring
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖H (circleMap 0 r θ)‖ ^ 2 := by
            rw [mul_inv_cancel₀ Real.two_pi_pos.ne', hinv2n, one_mul, one_mul]
  have h1_le_r2n : 1 ≤ r ^ (2 * n) := one_le_pow₀ hr.le
  have hlhs_le : 2 * Real.pi * (a ^ 2 + b ^ 2 * (‖∮ w in C(0, (1 + r) / 2), w ^ (n - 1) * g w‖ / (2 * Real.pi)) ^ 2) ≤
      (2 * Real.pi * r ^ (2 * n)) * (‖b_ps 0‖ ^ 2 + ‖b_ps n‖ ^ 2) := by
    rw [hb0_sq, hbn_sq]
    have hinv2n : r ^ (2 * n) * r⁻¹ ^ (2 * n) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow]
    have hrhs_simp : (2 * Real.pi * r ^ (2 * n)) *
        (a ^ 2 + b ^ 2 * (‖∮ w in C(0, (1 + r) / 2), w ^ (n - 1) * g w‖ / (2 * Real.pi)) ^ 2 * r⁻¹ ^ (2 * n)) =
        2 * Real.pi * (a ^ 2 * r ^ (2 * n) + b ^ 2 * (‖∮ w in C(0, (1 + r) / 2), w ^ (n - 1) * g w‖ / (2 * Real.pi)) ^ 2) := by
      calc (2 * Real.pi * r ^ (2 * n)) *
            (a ^ 2 + b ^ 2 * (‖∮ w in C(0, (1 + r) / 2), w ^ (n - 1) * g w‖ / (2 * Real.pi)) ^ 2 * r⁻¹ ^ (2 * n))
          = 2 * Real.pi * (a ^ 2 * r ^ (2 * n) +
              b ^ 2 * (‖∮ w in C(0, (1 + r) / 2), w ^ (n - 1) * g w‖ / (2 * Real.pi)) ^ 2 * (r ^ (2 * n) * r⁻¹ ^ (2 * n))) := by ring
        _ = 2 * Real.pi * (a ^ 2 * r ^ (2 * n) +
              b ^ 2 * (‖∮ w in C(0, (1 + r) / 2), w ^ (n - 1) * g w‖ / (2 * Real.pi)) ^ 2) := by rw [hinv2n, mul_one]
    rw [hrhs_simp]
    gcongr
    exact le_mul_of_one_le_right (sq_nonneg a) h1_le_r2n
  have hscaled := mul_le_mul_of_nonneg_left htwo_terms (by positivity : 0 ≤ 2 * Real.pi * r ^ (2 * n))
  rw [hmul_eq] at hscaled
  have hH_le_r : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖H (circleMap 0 r θ)‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖A₁.eval (φ (circleMap 0 r θ))‖ ^ 2 * (r * ‖deriv φ (circleMap 0 r θ)‖) := by
    have hc1 : Continuous (fun θ : ℝ => ‖H (circleMap 0 r θ)‖ ^ 2) := by
      have hcH : ContinuousOn H (Metric.sphere 0 r) :=
        hH_an.continuousOn.mono fun w hw => by rw [mem_sphere_zero_iff_norm] at hw; change 1 < ‖w‖; linarith
      exact (hcH.comp_continuous (continuous_circleMap 0 r) (fun θ => circleMap_mem_sphere 0 hr_pos.le θ)).norm.pow 2
    have hc2 : Continuous (fun θ : ℝ => ‖A₁.eval (φ (circleMap 0 r θ))‖ ^ 2 * (r * ‖deriv φ (circleMap 0 r θ)‖)) := by
      have hD_sph : Metric.sphere (0 : ℂ) r ⊆ {w : ℂ | 1 < ‖w‖} := fun w hw => by
        rw [mem_sphere_zero_iff_norm] at hw; change 1 < ‖w‖; linarith
      have hA_c : Continuous (fun θ => ‖A₁.eval (φ (circleMap 0 r θ))‖ ^ 2) :=
        (((A₁.continuous.continuousOn.comp hφ.continuousOn (fun _ hw => Set.mem_univ _)).mono hD_sph).comp_continuous
          (continuous_circleMap 0 r) (fun θ => circleMap_mem_sphere 0 hr_pos.le θ)).norm.pow 2
      have hd_on : ContinuousOn (deriv φ) {w : ℂ | 1 < ‖w‖} :=
        fun w hw => (hφ w hw).deriv.continuousAt.continuousWithinAt
      have hd_c : Continuous (fun θ => r * ‖deriv φ (circleMap 0 r θ)‖) :=
        continuous_const.mul
          ((hd_on.mono hD_sph).comp_continuous (continuous_circleMap 0 r) (fun θ => circleMap_mem_sphere 0 hr_pos.le θ)).norm
      exact hA_c.mul hd_c
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _) ?_
    intro θ _
    have hwin : 1 < ‖circleMap 0 r θ‖ := by simp [circleMap_zero, abs_of_pos hr_pos, hr]
    dsimp [H]
    rw [norm_mul, mul_pow, ← norm_pow (g _), hg_sq _ hwin]
    calc ‖A₁.eval (φ (circleMap 0 r θ))‖ ^ 2 * ‖deriv φ (circleMap 0 r θ)‖
        = (‖A₁.eval (φ (circleMap 0 r θ))‖ ^ 2 * ‖deriv φ (circleMap 0 r θ)‖) * 1 := (mul_one _).symm
      _ ≤ (‖A₁.eval (φ (circleMap 0 r θ))‖ ^ 2 * ‖deriv φ (circleMap 0 r θ)‖) * r :=
          mul_le_mul_of_nonneg_left hr.le (by positivity)
      _ = ‖A₁.eval (φ (circleMap 0 r θ))‖ ^ 2 * (r * ‖deriv φ (circleMap 0 r θ)‖) := by ring
  exact hlhs_le.trans (hscaled.trans hH_le_r)

/- ## Section 4: Finite perimeter of the unit lemniscate and weighted r -> 1+ limit -/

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

private lemma partition_Ioo_diff_finset (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Ioo 0 (2 * Real.pi)) :
    ∃ (N : ℕ) (c : ℕ → ℝ), 0 < N ∧ c 0 = 0 ∧ c N = 2 * Real.pi ∧
      StrictMonoOn c (Icc 0 N) ∧
      (∀ s < N, (Ioo (c s) (c (s + 1))) ∩ (S : Set ℝ) = ∅) ∧
      (Ioo (0 : ℝ) (2 * Real.pi) \ (S : Set ℝ)) = ⋃ s ∈ Finset.range N, Ioo (c s) (c (s + 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, fun k => if k = 0 then 0 else 2 * Real.pi, one_pos, rfl, rfl, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      rcases hi with ⟨_, hi2⟩
      rcases hj with ⟨_, hj2⟩
      have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      simp [hi0, hj1, Real.two_pi_pos]
      positivity
    · intro s _; simp
    · simp
  | @insert x S hx ih =>
    have hS' : ∀ y ∈ S, y ∈ Ioo 0 (2 * Real.pi) := fun y hy => hS y (Finset.mem_insert_of_mem hy)
    obtain ⟨N, c, hN, hc0, hcN, hmono, hdisj, hcov⟩ := ih hS'
    have hx_in : x ∈ Ioo (0 : ℝ) (2 * Real.pi) \ (S : Set ℝ) :=
      ⟨hS x (Finset.mem_insert_self x S), fun h => hx (Finset.mem_coe.mp h)⟩
    rw [hcov] at hx_in
    simp only [mem_iUnion, Finset.mem_range, exists_prop] at hx_in
    obtain ⟨s₀, hs₀, hx_s₀⟩ := hx_in
    let c' : ℕ → ℝ := fun k => if k ≤ s₀ then c k else if k = s₀ + 1 then x else c (k - 1)
    have hc'_lt : ∀ k < N + 1, c' k < c' (k + 1) := by
      intro k hk
      dsimp [c']
      by_cases hk0 : k < s₀
      · have h1 : k ≤ s₀ := hk0.le
        have h2 : k + 1 ≤ s₀ := hk0
        simp only [if_pos h1, if_pos h2]
        exact hmono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.lt_succ_self k)
      · by_cases hk_eq : k = s₀
        · subst hk_eq
          rw [if_pos le_rfl, if_neg (show ¬ k + 1 ≤ k by omega), if_pos rfl]
          exact hx_s₀.1
        · have hk_gt : s₀ < k := by omega
          by_cases hk1 : k = s₀ + 1
          · subst hk1
            have hnot1 : ¬ s₀ + 1 ≤ s₀ := by omega
            have hnot2 : ¬ s₀ + 1 + 1 ≤ s₀ := by omega
            have hne2 : s₀ + 1 + 1 ≠ s₀ + 1 := by omega
            simp only [if_neg hnot1, if_pos rfl, if_neg hnot2, if_neg hne2, ↓reduceIte, Nat.add_sub_cancel]
            exact hx_s₀.2
          · have hk_gt2 : s₀ + 1 < k := by omega
            have hnot1 : ¬ k ≤ s₀ := by omega
            have hnot2 : ¬ k + 1 ≤ s₀ := by omega
            have hne1 : k ≠ s₀ + 1 := hk1
            have hne2 : k + 1 ≠ s₀ + 1 := by omega
            have hk_rw : k = (k - 1) + 1 := by omega
            simp only [if_neg hnot1, if_neg hne1, if_neg hnot2, if_neg hne2, ↓reduceIte, Nat.add_sub_cancel]
            rw [hk_rw]
            exact hmono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)
    have hc'_mono : StrictMonoOn c' (Icc 0 (N + 1)) := by
      intro i hi j hj hij
      rcases hi with ⟨_, hi2⟩
      rcases hj with ⟨_, hj2⟩
      have hstep : ∀ d : ℕ, ∀ a : ℕ, a + d ≤ N + 1 → 0 < d → c' a < c' (a + d) := by
        intro d
        induction d with
        | zero => intro _ _ hd; omega
        | succ d' ihd =>
          intro a had _
          rcases eq_or_lt_of_le (Nat.zero_le d') with rfl | hd'
          · exact hc'_lt a (by omega)
          · exact (ihd a (by omega) hd').trans (hc'_lt (a + d') (by omega))
      simpa [Nat.add_sub_cancel' hij.le] using hstep (j - i) i (by omega) (by omega)
    refine ⟨N + 1, c', Nat.succ_pos N, ?_, ?_, hc'_mono, ?_, ?_⟩
    · dsimp [c']; simp [hc0]
    · dsimp [c']
      have hnot1 : ¬ N + 1 ≤ s₀ := by omega
      have hne1 : N + 1 ≠ s₀ + 1 := by omega
      simp only [if_neg hnot1, if_neg hne1, ↓reduceIte, Nat.add_sub_cancel, hcN]
    · intro s hs
      ext t
      simp only [mem_inter_iff, mem_Ioo, Finset.mem_coe, Finset.mem_insert, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hts1, hts2⟩ ht_mem
      have hneq_x : t ≠ x := by
        intro htx
        rw [htx] at hts1 hts2
        have hxs : c' s < x ∧ x < c' (s + 1) := ⟨hts1, hts2⟩
        have hxc : x = c' (s₀ + 1) := by
          dsimp [c']
          rw [if_neg (show ¬ s₀ + 1 ≤ s₀ by omega), if_pos rfl]
        rw [hxc] at hxs
        by_cases h1 : s < s₀ + 1
        · exact (hc'_mono.le_iff_le ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ |>.mpr
            (by omega : s + 1 ≤ s₀ + 1)).not_gt hxs.2
        · exact (hc'_mono.le_iff_le ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ |>.mpr
            (by omega : s₀ + 1 ≤ s)).not_gt hxs.1
      have ht_S : t ∈ (S : Set ℝ) := by
        rcases ht_mem with rfl | htS
        · exact absurd rfl hneq_x
        · exact htS
      have hsub_old : ∃ s' < N, Ioo (c' s) (c' (s + 1)) ⊆ Ioo (c s') (c (s' + 1)) := by
        by_cases h1 : s < s₀
        · refine ⟨s, by omega, fun u hu => ?_⟩
          dsimp [c'] at hu
          rw [if_pos (show s ≤ s₀ by omega), if_pos (show s + 1 ≤ s₀ by omega)] at hu
          exact hu
        · by_cases h2 : s = s₀
          · refine ⟨s₀, hs₀, fun u hu => ?_⟩
            dsimp [c'] at hu
            rw [h2, if_pos le_rfl, if_neg (show ¬ s₀ + 1 ≤ s₀ by omega), if_pos rfl] at hu
            exact ⟨hu.1, hu.2.trans hx_s₀.2⟩
          · by_cases h3 : s = s₀ + 1
            · refine ⟨s₀, hs₀, fun u hu => ?_⟩
              dsimp [c'] at hu
              rw [h3, if_neg (show ¬ s₀ + 1 ≤ s₀ by omega), if_pos rfl,
                if_neg (show ¬ s₀ + 1 + 1 ≤ s₀ by omega), if_neg (show s₀ + 1 + 1 ≠ s₀ + 1 by omega)] at hu
              try rw [Nat.add_sub_cancel] at hu
              exact ⟨hx_s₀.1.trans hu.1, hu.2⟩
            · refine ⟨s - 1, by omega, fun u hu => ?_⟩
              dsimp [c'] at hu
              have hn1 : ¬ s ≤ s₀ := by omega
              have hn2 : s ≠ s₀ + 1 := h3
              have hn3 : ¬ s + 1 ≤ s₀ := by omega
              have hn4 : s + 1 ≠ s₀ + 1 := by omega
              rw [if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4] at hu
              try rw [Nat.add_sub_cancel] at hu
              rw [show s = (s - 1) + 1 by omega] at hu
              exact hu
      obtain ⟨s', hs', hsub⟩ := hsub_old
      have hmem_e : t ∈ Ioo (c s') (c (s' + 1)) ∩ (S : Set ℝ) := ⟨hsub ⟨hts1, hts2⟩, ht_S⟩
      rw [hdisj s' hs'] at hmem_e
      exact hmem_e
    · ext t
      simp only [mem_diff, Finset.mem_coe, Finset.mem_insert, not_or, mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨⟨ht0, ht2pi⟩, htx, htS⟩
        have ht_old : t ∈ Ioo (0 : ℝ) (2 * Real.pi) \ (S : Set ℝ) := ⟨⟨ht0, ht2pi⟩, htS⟩
        rw [hcov] at ht_old
        simp only [mem_iUnion, Finset.mem_range, exists_prop] at ht_old
        obtain ⟨s, hs, hts1, hts2⟩ := ht_old
        by_cases h1 : s < s₀
        · refine ⟨s, by omega, ?_⟩
          dsimp [c']
          rw [if_pos (show s ≤ s₀ by omega), if_pos (show s + 1 ≤ s₀ by omega)]
          exact ⟨hts1, hts2⟩
        · by_cases h2 : s = s₀
          · rcases lt_trichotomy t x with hlt | rfl | hgt
            · refine ⟨s₀, by omega, ?_⟩
              dsimp [c']; rw [h2] at hts1
              rw [if_pos le_rfl, if_neg (show ¬ s₀ + 1 ≤ s₀ by omega), if_pos rfl]
              exact ⟨hts1, hlt⟩
            · exact absurd rfl htx
            · refine ⟨s₀ + 1, by omega, ?_⟩
              dsimp [c']; rw [h2] at hts2
              rw [if_neg (show ¬ s₀ + 1 ≤ s₀ by omega), if_pos rfl,
                if_neg (show ¬ s₀ + 1 + 1 ≤ s₀ by omega), if_neg (show s₀ + 1 + 1 ≠ s₀ + 1 by omega)]
              try rw [Nat.add_sub_cancel]
              exact ⟨hgt, hts2⟩
          · refine ⟨s + 1, by omega, ?_⟩
            dsimp [c']
            have hn1 : ¬ s + 1 ≤ s₀ := by omega
            have hn2 : s + 1 ≠ s₀ + 1 := by omega
            have hn3 : ¬ s + 1 + 1 ≤ s₀ := by omega
            have hn4 : s + 1 + 1 ≠ s₀ + 1 := by omega
            rw [if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4]
            try rw [Nat.add_sub_cancel]
            try rw [Nat.add_sub_cancel]
            exact ⟨hts1, hts2⟩
      · rintro ⟨s, hs, hts1, hts2⟩
        have hsub_Ioo : Ioo (c' s) (c' (s + 1)) ⊆ Ioo 0 (2 * Real.pi) := fun u hu => by
          have h0 : c' 0 ≤ c' s := by
            rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hsp
            · exact le_rfl
            · exact (hc'_mono ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, by omega⟩ hsp).le
          have hN1 : c' (s + 1) ≤ c' (N + 1) := by
            rcases eq_or_lt_of_le (show s + 1 ≤ N + 1 by omega) with heq | hlt
            · rw [heq]
            · exact (hc'_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, le_rfl⟩ hlt).le
          have hc0' : c' 0 = 0 := by dsimp [c']; simp [hc0]
          have hcN' : c' (N + 1) = 2 * Real.pi := by
            dsimp [c']
            rw [if_neg (show ¬ N + 1 ≤ s₀ by omega), if_neg (show N + 1 ≠ s₀ + 1 by omega)]
            try rw [Nat.add_sub_cancel]
            rw [hcN]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        refine ⟨hsub_Ioo ⟨hts1, hts2⟩, ?_⟩
        refine ⟨fun htx => ?_, fun htS => ?_⟩
        · have hxc : t = c' (s₀ + 1) := by
            rw [htx]; dsimp [c']; rw [if_neg (show ¬ s₀ + 1 ≤ s₀ by omega), if_pos rfl]
          rw [hxc] at hts1 hts2
          by_cases h1 : s < s₀ + 1
          · exact (hc'_mono.le_iff_le ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ |>.mpr
              (by omega : s + 1 ≤ s₀ + 1)).not_gt hts2
          · exact (hc'_mono.le_iff_le ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ |>.mpr
              (by omega : s₀ + 1 ≤ s)).not_gt hts1
        · have hsub_old : ∃ s' < N, Ioo (c' s) (c' (s + 1)) ⊆ Ioo (c s') (c (s' + 1)) := by
            by_cases h1 : s < s₀
            · refine ⟨s, by omega, fun u hu => ?_⟩
              dsimp [c'] at hu
              rw [if_pos (show s ≤ s₀ by omega), if_pos (show s + 1 ≤ s₀ by omega)] at hu
              exact hu
            · by_cases h2 : s = s₀
              · refine ⟨s₀, hs₀, fun u hu => ?_⟩
                dsimp [c'] at hu
                rw [h2, if_pos le_rfl, if_neg (show ¬ s₀ + 1 ≤ s₀ by omega), if_pos rfl] at hu
                exact ⟨hu.1, hu.2.trans hx_s₀.2⟩
              · by_cases h3 : s = s₀ + 1
                · refine ⟨s₀, hs₀, fun u hu => ?_⟩
                  dsimp [c'] at hu
                  rw [h3, if_neg (show ¬ s₀ + 1 ≤ s₀ by omega), if_pos rfl,
                    if_neg (show ¬ s₀ + 1 + 1 ≤ s₀ by omega), if_neg (show s₀ + 1 + 1 ≠ s₀ + 1 by omega)] at hu
                  try rw [Nat.add_sub_cancel] at hu
                  exact ⟨hx_s₀.1.trans hu.1, hu.2⟩
                · refine ⟨s - 1, by omega, fun u hu => ?_⟩
                  dsimp [c'] at hu
                  have hn1 : ¬ s ≤ s₀ := by omega
                  have hn3 : ¬ s + 1 ≤ s₀ := by omega
                  have hn4 : s + 1 ≠ s₀ + 1 := by omega
                  rw [if_neg hn1, if_neg h3, if_neg hn3, if_neg hn4] at hu
                  try rw [Nat.add_sub_cancel] at hu
                  rw [show s = (s - 1) + 1 by omega] at hu
                  exact hu
          obtain ⟨s', hs', hsub⟩ := hsub_old
          have hm : t ∈ Ioo (c s') (c (s' + 1)) ∩ (S : Set ℝ) := ⟨hsub ⟨hts1, hts2⟩, htS⟩
          rw [hdisj s' hs'] at hm
          exact hm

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
    have hρ_min_pos : 0 < ρ_min_src := (Finset.lt_min'_iff _ _).mpr fun x hx => by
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
    have hδ_min_pos : 0 < δ_min := (Finset.lt_min'_iff _ _).mpr fun x hx => by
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
  -- Cover Icc u v using Lebesgue number lemma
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
  -- Bound the total arc length by 8 * n^2 * (v - u)^(1/n)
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
    -- Support set for projections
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
    -- Common Banach indicatrix lemma for a real projection coord : ℂ -> ℝ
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
  have hδ_min_pos : 0 < δ_min := (Finset.lt_min'_iff _ _).mpr fun x hx => by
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
  -- Express integral over G r (Ioc u v) for r ∈ [1, r₀] as ∑ k, ∑ j, ∫ t in Ioc x_k x_{k+1}, ...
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
  -- Now prove Tendsto on each (k, j) via dominated convergence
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

private lemma weighted_liminf_le_boundary {q A₁ : ℂ[X]} {n : ℕ} (hn : 3 ≤ n)
    (hq_mon : q.Monic) (hq_deg : q.natDegree = n)
    (hq_crit : ∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) {L_lb : ℝ}
    (h_lb : ∀ r : ℝ, 1 < r → L_lb ≤ ∫ z in {z : ℂ | ‖q.eval z‖ = r ^ n}, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) :
    L_lb ≤ ∫ z in {z : ℂ | ‖q.eval z‖ = 1}, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) := by
  have hn_pos : 0 < n := by omega
  let S_bad := insert Real.pi (badAngles_finset q)
  have hS_bad_sub : ∀ t ∈ S_bad, t ∈ Ioo 0 (2 * Real.pi) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    · exact badAngles_finset_subset_Ioo q t ht'
  obtain ⟨N, c, hN_pos, hc0, hcN, hc_mono, hc_disj, hc_cov⟩ :=
    partition_Ioo_diff_finset S_bad hS_bad_sub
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
  -- Finite measure and integrability on {z | ‖q.eval z‖ = 1}
  have h_bd_fin : (μH[1] : Measure ℂ) {z : ℂ | ‖q.eval z‖ = 1} < ⊤ := by
    let F_angles : Finset ℝ := insert 0 S_bad
    let E_fin : Set ℂ := ⋃ θ ∈ F_angles, {z : ℂ | q.eval z = Complex.exp ((θ : ℂ) * Complex.I)}
    have hE_fin : E_fin.Finite :=
      F_angles.finite_toSet.biUnion fun θ _ => finite_preimage_eval q (by omega) _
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
      ((arcSet_Ioo_measure_le (by omega) hq_mon hq_deg (hc_lt_step s (Finset.mem_range.mp hs)).le
        (hba_lt_2pi s (Finset.mem_range.mp hs)) (hreg_s s (Finset.mem_range.mp hs))).trans_lt
        ENNReal.ofReal_lt_top)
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
    have : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict {z : ℂ | ‖q.eval z‖ = 1}) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact h_bd_fin⟩
    refine (integrable_const M_bd).mono'
      ((A₁.continuous.norm.pow 2).aestronglyMeasurable.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)) ?_
    rw [ae_restrict_iff' h_bd_cpt.isClosed.measurableSet]
    exact Eventually.of_forall fun z hz => hM_bd z hz
  -- Uniform bound M_A on ‖A₁.eval ((r : ℂ) * w)‖^2 for r ∈ [1, 2], ‖Q_r.eval w‖ = 1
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
      have hrn : r ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) hr2 n
      have h2r : 2 * r < ‖z‖ := by
        have : 4 ≤ R_max := by dsimp [R_max, S_q]; linarith [Finset.sum_nonneg (s := Finset.range n) fun k _ => norm_nonneg (q.coeff k)]
        linarith
      have hpow_zr : (2 * r) ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ h2r (by linarith) hn_pos.ne'
      rw [mul_pow] at hpow_zr
      have h23 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      have : (2 : ℝ) * r ^ n < (1 / 2) * ‖z‖ ^ n := by nlinarith [pow_pos (by linarith : 0 < r) n]
      linarith [pow_pos (by linarith : 0 < r) n]
    have h1 : ‖A₁.eval z‖ ^ 2 ≤ M_A_raw := by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using hM_A_raw z hz_cb
    exact h1.trans (le_max_left _ _)
  -- Main epsilon argument
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let d_min_s : ℝ := (Finset.range N).attach.image (fun s => c (s.1 + 1) - c s.1) |>.min'
    ⟨c 1 - c 0, Finset.mem_image.mpr ⟨⟨0, Finset.mem_range.mpr hN_pos⟩, Finset.mem_attach _ _, by simp⟩⟩
  have hd_min_pos : 0 < d_min_s := (Finset.lt_min'_iff _ _).mpr fun x hx => by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    exact sub_pos.mpr (hc_lt_step s.1 (Finset.mem_range.mp s.2))
  let C_tail : ℝ := M_A * 2 * (2 * (N : ℝ)) * (8 * (n : ℝ) ^ 2)
  have hC_tail_pos : 0 < C_tail := by positivity
  let δ₀ : ℝ := min (d_min_s / 3) ((ε / (2 * C_tail)) ^ n)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (pow_pos (by positivity) n)
  have hδ₀_rpow : δ₀ ^ (1 / (n : ℝ)) ≤ ε / (2 * C_tail) := by
    have h1 : δ₀ ≤ (ε / (2 * C_tail)) ^ n := min_le_right _ _
    have h2 := Real.rpow_le_rpow hδ₀_pos.le h1 (by positivity : 0 ≤ 1 / (n : ℝ))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)),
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
  let G : ℝ → Set ℝ → Set ℂ := fun r S =>
    {z : ℂ | ∃ t ∈ S, q.eval z = (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I)}
  have hbound_r : ∀ r : ℝ, 1 < r → r ≤ 2 →
      L_lb ≤ (∑ s ∈ Finset.range N, ∫ z in G r (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) + ε := by
    intro r hr1 hr2
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    let Q_r := rescaledPoly q r
    obtain ⟨hQr_mon, hQr_deg, hQr_ev, _⟩ := rescaledPoly_props (by omega) hq_mon hq_deg hr1.le
    have hQr_deriv_ne : Q_r.derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : ℂ[X] => f.coeff (n - 1)) h0
      rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega,
        show Q_r.coeff n = 1 from by simpa [Polynomial.leadingCoeff, hQr_deg] using hQr_mon.leadingCoeff] at hc
      simp only [Polynomial.coeff_zero, mul_one, one_mul] at hc
      have : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
      rw [this] at hc
      exact (Nat.cast_ne_zero (R := ℂ)).mpr (by omega : n ≠ 0) hc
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
      · rintro ⟨w, ⟨t, ht, hqw⟩, rfl⟩
        exact ⟨t, ht, by rw [hQr_ev w, hqw]⟩
    have hscale_meas_le : ∀ S : Set ℝ, (μH[1] : Measure ℂ) (G r S) ≤ ENNReal.ofReal r * (μH[1] : Measure ℂ) (arcSet Q_r S) := by
      intro S; rw [hscale_G S]
      have hlip : LipschitzOnWith (Real.toNNReal r) (fun w : ℂ => (r : ℂ) * w) (arcSet Q_r S) :=
        LipschitzOnWith.of_dist_le_mul fun x _ y _ => by
          rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            Real.coe_toNNReal r hr_pos.le]
      have h := hlip.hausdorffMeasure_image_le zero_le_one
      simpa only [ENNReal.rpow_one, ENNReal.ofReal] using h
    -- Finite measure of {z | ‖q.eval z‖ = r^n}
    have hlev_eq : {z : ℂ | ‖q.eval z‖ = r ^ n} = (fun w : ℂ => (r : ℂ) * w) '' {w : ℂ | ‖Q_r.eval w‖ = 1} := by
      ext z; constructor
      · intro hz
        refine ⟨(r : ℂ)⁻¹ * z, ?_, by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul]⟩
        change ‖Q_r.eval ((r : ℂ)⁻¹ * z)‖ = 1
        have h1 := hQr_ev ((r : ℂ)⁻¹ * z)
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul] at h1
        have hnr : ‖q.eval z‖ = r ^ n * ‖Q_r.eval ((r : ℂ)⁻¹ * z)‖ := by
          rw [h1, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        change ‖q.eval z‖ = r ^ n at hz
        rw [hz] at hnr
        exact (mul_left_cancel₀ (pow_pos hr_pos n).ne' (by linarith)).symm
      · rintro ⟨w, hw, rfl⟩
        change ‖q.eval ((r : ℂ) * w)‖ = r ^ n
        change ‖Q_r.eval w‖ = 1 at hw
        rw [hQr_ev w, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hw, mul_one]
    have hQr_bd_fin : (μH[1] : Measure ℂ) {w : ℂ | ‖Q_r.eval w‖ = 1} < ⊤ := by
      let E_fin_r : Set ℂ := {w | Q_r.eval w = 1} ∪ {w | Q_r.eval w = -1}
      have hE_fin : E_fin_r.Finite :=
        (finite_preimage_eval Q_r (by rw [hQr_deg]; omega) 1).union
          (finite_preimage_eval Q_r (by rw [hQr_deg]; omega) (-1))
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
      exact h.trans_lt (ENNReal.mul_lt_top (by simp) hQr_bd_fin)
    have hlev_int : IntegrableOn (fun z => ‖A₁.eval z‖ ^ 2) {z : ℂ | ‖q.eval z‖ = r ^ n} (μH[1] : Measure ℂ) := by
      have : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict {z : ℂ | ‖q.eval z‖ = r ^ n}) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hlev_fin⟩
      refine (integrable_const M_A).mono'
        ((A₁.continuous.norm.pow 2).aestronglyMeasurable.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)) ?_
      rw [ae_restrict_iff' ((isClosed_eq q.continuous.norm continuous_const).measurableSet)]
      exact Eventually.of_forall fun z hz => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hM_A_bnd hr1.le hr2 z hz
    -- Partition {‖q.eval z‖ = r^n} into E_good ∪ E_tail ∪ E_fin
    let S_pts : Finset ℝ := insert 0 (S_bad ∪ (Finset.range N).image u_s)
    let E_fin : Set ℂ := ⋃ θ ∈ S_pts, {z : ℂ | q.eval z = (r : ℂ) ^ n * Complex.exp ((θ : ℂ) * Complex.I)}
    have hE_fin : E_fin.Finite := S_pts.finite_toSet.biUnion fun θ _ => finite_preimage_eval q (by rw [hq_deg]; omega) _
    let E_good : Set ℂ := ⋃ s ∈ Finset.range N, G r (Ioc (u_s s) (v_s s))
    let E_tail : Set ℂ := ⋃ s ∈ Finset.range N, (G r (Ioo (c s) (u_s s)) ∪ G r (Ioo (v_s s) (c (s + 1))))
    have hcov_r : {z : ℂ | ‖q.eval z‖ = r ^ n} ⊆ E_good ∪ E_tail ∪ E_fin := by
      intro z hz
      have hdiv_norm : ‖q.eval z / (r : ℂ) ^ n‖ = 1 := by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        change ‖q.eval z‖ = r ^ n at hz; rw [hz, div_self (pow_pos hr_pos n).ne']
      obtain ⟨t, ht_ico, ht_eq⟩ := exp_mul_I_surj_circle hdiv_norm
      have hpz_eq : q.eval z = (r : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I) := by
        rw [ht_eq, mul_div_cancel₀ _ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr_pos.ne'))]
      by_cases ht_pts : t ∈ S_pts
      · exact Or.inr (mem_biUnion ht_pts hpz_eq)
      · have ht0 : t ≠ 0 := fun h0 => ht_pts (h0 ▸ Finset.mem_insert_self 0 _)
        have ht_bad : t ∉ S_bad := fun hb => ht_pts (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb))
        have ht_diff : t ∈ Ioo 0 (2 * Real.pi) \ (S_bad : Set ℝ) :=
          ⟨⟨lt_of_le_of_ne ht_ico.1 ht0.symm, ht_ico.2⟩, ht_bad⟩
        rw [hc_cov] at ht_diff
        simp only [mem_iUnion, Finset.mem_range, exists_prop] at ht_diff
        obtain ⟨s, hs, hts⟩ := ht_diff
        have htu' : t ≠ u_s s := by
          intro rfl; exact ht_pts (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩)))
        rcases lt_trichotomy t (u_s s) with hlt_u | rfl | hgt_u
        · exact Or.inl (Or.inr (mem_biUnion (Finset.mem_range.mpr hs) (Or.inl ⟨t, ⟨hts.1, hlt_u⟩, hpz_eq⟩)))
        · exact absurd rfl htu'
        · rcases le_or_gt t (v_s s) with hle_v | hgt_v
          · exact Or.inl (Or.inl (mem_biUnion (Finset.mem_range.mpr hs) ⟨t, ⟨hgt_u, hle_v⟩, hpz_eq⟩))
          · exact Or.inl (Or.inr (mem_biUnion (Finset.mem_range.mpr hs) (Or.inr ⟨t, ⟨hgt_v, hts.2⟩, hpz_eq⟩)))
    have hE_good_sub : E_good ⊆ {z : ℂ | ‖q.eval z‖ = r ^ n} := by
      rintro z hz; simp only [E_good, mem_iUnion, Finset.mem_range, exists_prop] at hz
      obtain ⟨s, _, t, _, hpz⟩ := hz
      change ‖q.eval z‖ = r ^ n
      rw [hpz, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hE_tail_sub : E_tail ⊆ {z : ℂ | ‖q.eval z‖ = r ^ n} := by
      rintro z hz; simp only [E_tail, mem_iUnion, Finset.mem_range, exists_prop] at hz
      obtain ⟨s, _, h1 | h2⟩ := hz
      · obtain ⟨t, _, hpz⟩ := h1; change ‖q.eval z‖ = r ^ n
        rw [hpz, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      · obtain ⟨t, _, hpz⟩ := h2; change ‖q.eval z‖ = r ^ n
        rw [hpz, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hE_fin_sub : E_fin ⊆ {z : ℂ | ‖q.eval z‖ = r ^ n} := by
      rintro z hz; simp only [E_fin, mem_iUnion, exists_prop] at hz
      obtain ⟨θ, _, hpz⟩ := hz
      change ‖q.eval z‖ = r ^ n
      rw [hpz, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hlev_split : {z : ℂ | ‖q.eval z‖ = r ^ n} = (E_good ∪ E_tail) ∪ E_fin :=
      Subset.antisymm hcov_r (union_subset (union_subset hE_good_sub hE_tail_sub) hE_fin_sub)
    have hres_eq : (μH[1] : Measure ℂ).restrict {z : ℂ | ‖q.eval z‖ = r ^ n} =
        (μH[1] : Measure ℂ).restrict (E_good ∪ E_tail) := by
      rw [hlev_split]
      refine Measure.ext fun A hA => ?_
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA, inter_union_distrib_left]
      have hnull : (μH[1] : Measure ℂ) (A ∩ E_fin) = 0 :=
        measure_mono_null inter_subset_right (hausdorffMeasure_one_finite_eq_zero hE_fin)
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero])) (measure_mono subset_union_left)
    let e_r := Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hmeas_G_ioc : ∀ s : ℕ, MeasurableSet (G r (Ioc (u_s s) (v_s s))) := fun s => by
      rw [hscale_G]
      exact e_r.measurableEmbedding.measurableSet_image.mpr arcSet_measurableSet_Ioc
    have hmeas_E_good : MeasurableSet E_good :=
      Finset.measurableSet_biUnion _ fun s _ => hmeas_G_ioc s
    have hmeas_E_tail : MeasurableSet E_tail := by
      have hG_ioo : ∀ a b : ℝ, MeasurableSet (G r (Ioo a b)) := fun a b => by
        rcases le_or_gt b a with hba | hab
        · rw [Ioo_eq_empty_of_le hba]; simp [G]
        rw [hscale_G]
        have hIoo_eq : Ioo a b = ⋃ m : ℕ, Icc (a + (b - a) / ((m + 3 : ℕ) : ℝ)) (b - (b - a) / ((m + 3 : ℕ) : ℝ)) := by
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
        have harc : arcSet Q_r (Ioo a b) = ⋃ m : ℕ, arcSet Q_r (Icc (a + (b - a) / ((m + 3 : ℕ) : ℝ)) (b - (b - a) / ((m + 3 : ℕ) : ℝ))) := by
          ext z
          simp only [arcSet, mem_setOf_eq, mem_iUnion]
          constructor
          · rintro ⟨t, ht, hpz⟩
            rw [hIoo_eq, mem_iUnion] at ht
            obtain ⟨m, hm⟩ := ht
            exact ⟨m, t, hm, hpz⟩
          · rintro ⟨m, t, hm, hpz⟩
            exact ⟨t, hIoo_eq.symm ▸ mem_iUnion.mpr ⟨m, hm⟩, hpz⟩
        rw [harc]
        exact e_r.measurableEmbedding.measurableSet_image.mpr
          (MeasurableSet.iUnion fun m => (arcSet_isClosed isClosed_Icc isCompact_Icc.isBounded).measurableSet)
      exact Finset.measurableSet_biUnion _ fun s _ => (hG_ioo _ _).union (hG_ioo _ _)
    have hdisj_G : (Finset.range N : Set ℕ).PairwiseDisjoint (fun s => G r (Ioc (u_s s) (v_s s))) := by
      intro s₁ hs₁ s₂ hs₂ hne
      apply disjoint_left.mpr
      rintro z ⟨t₁, ht₁, hp1⟩ ⟨t₂, ht₂, hp2⟩
      have hexp_eq : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
        mul_left_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr_pos.ne')) (hp1.symm.trans hp2)
      have ht1_in : t₁ ∈ Ioo 0 (2 * Real.pi) := hc_sub_Ioo s₁ (Finset.mem_range.mp hs₁) (hIoc_sub s₁ (Finset.mem_range.mp hs₁) ht₁)
      have ht2_in : t₂ ∈ Ioo 0 (2 * Real.pi) := hc_sub_Ioo s₂ (Finset.mem_range.mp hs₂) (hIoc_sub s₂ (Finset.mem_range.mp hs₂) ht₂)
      have hs₁' := Finset.mem_range.mp hs₁
      have hs₂' := Finset.mem_range.mp hs₂
      have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo (by linarith [Real.pi_pos] : 2 * Real.pi - 0 ≤ 2 * Real.pi)
        ht1_in ht2_in hexp_eq
      rcases lt_trichotomy s₁ s₂ with h12 | rfl | h21
      · have hs12 : c (s₁ + 1) ≤ c s₂ := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt h12) with heq | hlt
          · rw [Nat.succ_eq_add_one] at heq; rw [heq]
          · exact (hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hlt).le
        have hlt1 := (hIoc_sub s₁ (Finset.mem_range.mp hs₁) ht₁).2
        have hlt2 := (hIoc_sub s₂ (Finset.mem_range.mp hs₂) ht₂).1
        linarith
      · exact absurd rfl hne
      · have hs21 : c (s₂ + 1) ≤ c s₁ := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt h21) with heq | hlt
          · rw [Nat.succ_eq_add_one] at heq; rw [heq]
          · exact (hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hlt).le
        have hlt1 := (hIoc_sub s₁ (Finset.mem_range.mp hs₁) ht₁).1
        have hlt2 := (hIoc_sub s₂ (Finset.mem_range.mp hs₂) ht₂).2
        linarith
    have hint_good : IntegrableOn (fun z => ‖A₁.eval z‖ ^ 2) E_good (μH[1] : Measure ℂ) :=
      hlev_int.mono_set hE_good_sub
    have hint_tail : IntegrableOn (fun z => ‖A₁.eval z‖ ^ 2) E_tail (μH[1] : Measure ℂ) :=
      hlev_int.mono_set hE_tail_sub
    have hsplit_int : ∫ z in {z : ℂ | ‖q.eval z‖ = r ^ n}, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) ≤
        (∫ z in E_good, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) +
          ∫ z in E_tail, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) := by
      have h1 : ∫ z in {z : ℂ | ‖q.eval z‖ = r ^ n}, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) =
          ∫ z in E_good ∪ (E_tail \ E_good), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) := by
        rw [hres_eq, union_diff_self]
      rw [h1, setIntegral_union disjoint_sdiff_self_right (hmeas_E_tail.diff hmeas_E_good)
        hint_good (hint_tail.mono_set diff_subset)]
      exact add_le_add le_rfl (setIntegral_mono_set hint_tail (Eventually.of_forall fun _ => sq_nonneg _)
        (LE.le.eventuallyLE sdiff_subset))
    have hgood_sum : ∫ z in E_good, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) =
        ∑ s ∈ Finset.range N, ∫ z in G r (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) :=
      MeasureTheory.integral_biUnion_finset (Finset.range N) (fun s _ => hmeas_G_ioc s)
        hdisj_G (fun s hs => hlev_int.mono_set fun z hz => hE_good_sub (mem_biUnion hs hz))
    have htail_meas : (μH[1] : Measure ℂ) E_tail ≤
        ENNReal.ofReal (2 * (2 * (N : ℝ)) * (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ)))) := by
      have hsub_tail : E_tail = ⋃ s ∈ Finset.range N, (G r (Ioo (c s) (u_s s)) ∪ G r (Ioo (v_s s) (c (s + 1)))) := rfl
      refine (measure_biUnion_finset_le _ _).trans ?_
      have hterm_le : ∀ s ∈ Finset.range N,
          (μH[1] : Measure ℂ) (G r (Ioo (c s) (u_s s)) ∪ G r (Ioo (v_s s) (c (s + 1)))) ≤
            ENNReal.ofReal (2 * (2 * (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ))))) := by
        intro s hs
        have hlen_u : u_s s - c s = δ₀ := by dsimp [u_s]; ring
        have hlen_v : c (s + 1) - v_s s = δ₀ := by dsimp [v_s]; ring
        have hdu_lt : u_s s - c s < 2 * Real.pi := by
          linarith [hba_lt_2pi s (Finset.mem_range.mp hs), huv_lt s (Finset.mem_range.mp hs), hδ₀_pos]
        have hdv_lt : c (s + 1) - v_s s < 2 * Real.pi := by
          linarith [hba_lt_2pi s (Finset.mem_range.mp hs), huv_lt s (Finset.mem_range.mp hs), hδ₀_pos]
        have h1 : (μH[1] : Measure ℂ) (G r (Ioo (c s) (u_s s))) ≤
            ENNReal.ofReal 2 * ENNReal.ofReal (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ))) := by
          refine (hscale_meas_le _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hr2) ?_)
          simpa [hlen_u] using arcSet_Ioo_measure_le (by omega) hQr_mon hQr_deg
            (by linarith [hδ₀_pos] : c s ≤ u_s s) hdu_lt (fun t _ => hQr_reg' t)
        have h2 : (μH[1] : Measure ℂ) (G r (Ioo (v_s s) (c (s + 1)))) ≤
            ENNReal.ofReal 2 * ENNReal.ofReal (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ))) := by
          refine (hscale_meas_le _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hr2) ?_)
          simpa [hlen_v] using arcSet_Ioo_measure_le (by omega) hQr_mon hQr_deg
            (by linarith [hδ₀_pos] : v_s s ≤ c (s + 1)) hdv_lt (fun t _ => hQr_reg' t)
        refine (measure_union_le _ _).trans ?_
        calc (μH[1] : Measure ℂ) (G r (Ioo (c s) (u_s s))) + (μH[1] : Measure ℂ) (G r (Ioo (v_s s) (c (s + 1))))
            ≤ ENNReal.ofReal 2 * ENNReal.ofReal (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ))) +
              ENNReal.ofReal 2 * ENNReal.ofReal (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ))) := add_le_add h1 h2
          _ = ENNReal.ofReal (2 * (2 * (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ))))) := by
              rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      refine (Finset.sum_le_sum hterm_le).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; ring
    have htail_int : ∫ z in E_tail, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) ≤ ε := by
      have htail_fin : (μH[1] : Measure ℂ) E_tail < ⊤ := htail_meas.trans_lt ENNReal.ofReal_lt_top
      have : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict E_tail) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact htail_fin⟩
      have hle_const : ∫ z in E_tail, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) ≤
          ∫ _ in E_tail, M_A ∂(μH[1] : Measure ℂ) := by
        refine setIntegral_mono_on hint_tail (integrableOn_const htail_fin.ne) hmeas_E_tail fun z hz => ?_
        exact hM_A_bnd hr1.le hr2 z (hE_tail_sub hz)
      rw [setIntegral_const, smul_eq_mul] at hle_const
      have hreal_le : (μH[1] : Measure ℂ).real E_tail ≤
          2 * (2 * (N : ℝ)) * (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ))) :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail_meas).trans_eq (ENNReal.toReal_ofReal (by positivity))
      have hprod_le : (μH[1] : Measure ℂ).real E_tail * M_A ≤
          (2 * (2 * (N : ℝ)) * (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ)))) * M_A :=
        mul_le_mul_of_nonneg_right hreal_le hM_A_pos.le
      have halg : (2 * (2 * (N : ℝ)) * (8 * (n : ℝ) ^ 2 * δ₀ ^ (1 / (n : ℝ)))) * M_A =
          C_tail * δ₀ ^ (1 / (n : ℝ)) := by dsimp [C_tail]; ring
      have h1 : C_tail * δ₀ ^ (1 / (n : ℝ)) ≤ C_tail * (ε / (2 * C_tail)) :=
        mul_le_mul_of_nonneg_left hδ₀_rpow hC_tail_pos.le
      have h2 : C_tail * (ε / (2 * C_tail)) = ε / 2 := by
        field_simp [hC_tail_pos.ne'] <;> ring
      linarith
    have hlb_r := h_lb r hr1
    linarith
  -- Pass r -> 1+ using weighted_good_Ioc_tendsto
  have hsum_tendsto : Tendsto (fun r : ℝ =>
        (∑ s ∈ Finset.range N, ∫ z in G r (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) + ε)
      (𝓝[>] (1 : ℝ))
      (𝓝 ((∑ s ∈ Finset.range N, ∫ z in arcSet q (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) + ε)) := by
    refine (tendsto_finsetSum _ fun s hs => ?_).add tendsto_const_nhds
    have hs_lt := Finset.mem_range.mp hs
    exact weighted_good_Ioc_tendsto hn_pos hq_mon hq_deg (huv_lt s hs_lt)
      (by linarith [hba_lt_2pi s hs_lt, hIcc_sub s hs_lt (⟨le_rfl, (huv_lt s hs_lt).le⟩),
        hIcc_sub s hs_lt (⟨(huv_lt s hs_lt).le, le_rfl⟩)] : v_s s - u_s s < 2 * Real.pi)
      (fun t ht => hreg_s s hs_lt t (hIcc_sub s hs_lt ht))
      (A₁.continuous.norm.pow 2) (fun _ => sq_nonneg _)
  have hlim_le : L_lb ≤
      (∑ s ∈ Finset.range N, ∫ z in arcSet q (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) + ε := by
    refine ge_of_tendsto hsum_tendsto ?_
    filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_lt_two))] with r hr
    exact hbound_r r hr.1 hr.2.le
  -- Bound ∑ s, ∫ in arcSet q (Ioc u_s v_s) ≤ ∫ in {‖q‖ = 1}
  have hdisj_1 : (Finset.range N : Set ℕ).PairwiseDisjoint (fun s => arcSet q (Ioc (u_s s) (v_s s))) := by
    intro s₁ hs₁ s₂ hs₂ hne
    apply disjoint_left.mpr
    rintro z ⟨t₁, ht₁, hp1⟩ ⟨t₂, ht₂, hp2⟩
    have ht1_in : t₁ ∈ Ioo 0 (2 * Real.pi) := hc_sub_Ioo s₁ (Finset.mem_range.mp hs₁) (hIoc_sub s₁ (Finset.mem_range.mp hs₁) ht₁)
    have ht2_in : t₂ ∈ Ioo 0 (2 * Real.pi) := hc_sub_Ioo s₂ (Finset.mem_range.mp hs₂) (hIoc_sub s₂ (Finset.mem_range.mp hs₂) ht₂)
    have hs₁' := Finset.mem_range.mp hs₁
    have hs₂' := Finset.mem_range.mp hs₂
    have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo (by linarith [Real.pi_pos] : 2 * Real.pi - 0 ≤ 2 * Real.pi)
      ht1_in ht2_in (hp1.symm.trans hp2)
    rcases lt_trichotomy s₁ s₂ with h12 | rfl | h21
    · have hs12 : c (s₁ + 1) ≤ c s₂ := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h12) with heq | hlt
        · rw [Nat.succ_eq_add_one] at heq; rw [heq]
        · exact (hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hlt).le
      have hlt1 := (hIoc_sub s₁ (Finset.mem_range.mp hs₁) ht₁).2
      have hlt2 := (hIoc_sub s₂ (Finset.mem_range.mp hs₂) ht₂).1
      linarith
    · exact absurd rfl hne
    · have hs21 : c (s₂ + 1) ≤ c s₁ := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h21) with heq | hlt
        · rw [Nat.succ_eq_add_one] at heq; rw [heq]
        · exact (hc_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hlt).le
      have hlt1 := (hIoc_sub s₁ (Finset.mem_range.mp hs₁) ht₁).1
      have hlt2 := (hIoc_sub s₂ (Finset.mem_range.mp hs₂) ht₂).2
      linarith
  have harc_sub_bd : (⋃ s ∈ Finset.range N, arcSet q (Ioc (u_s s) (v_s s))) ⊆ {z : ℂ | ‖q.eval z‖ = 1} := by
    rintro z hz; simp only [mem_iUnion, Finset.mem_range, exists_prop] at hz
    obtain ⟨s, _, t, _, hpz⟩ := hz
    change ‖q.eval z‖ = 1; rw [hpz, Complex.norm_exp_ofReal_mul_I]
  have hsum_1_eq : ∑ s ∈ Finset.range N, ∫ z in arcSet q (Ioc (u_s s) (v_s s)), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) =
      ∫ z in (⋃ s ∈ Finset.range N, arcSet q (Ioc (u_s s) (v_s s))), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) :=
    (MeasureTheory.integral_biUnion_finset (Finset.range N) (fun _ _ => arcSet_measurableSet_Ioc)
      hdisj_1 (fun s hs => h_bd_int.mono_set fun z hz => harc_sub_bd (mem_biUnion hs hz))).symm
  have hle_bd : ∫ z in (⋃ s ∈ Finset.range N, arcSet q (Ioc (u_s s) (v_s s))), ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) ≤
      ∫ z in {z : ℂ | ‖q.eval z‖ = 1}, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) :=
    setIntegral_mono_set h_bd_int (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall harc_sub_bd)
  linarith

/- ## Section 5: Main theorem -/

private lemma h2_main :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro n hn x a b q hq_mon hq_deg hq_c hq_crit _hq_two
  have hn_pos : 0 < n := by omega
  have hcrit_le : ∀ z : ℂ, q.derivative.eval z = 0 → ‖q.eval z‖ ≤ 1 := fun z hz =>
    (hq_crit z hz).le
  obtain ⟨φ, G, hφ, hφ_bij, hφ_eval, hG, hG0, hG', hinfty⟩ :=
    normalized_exterior_map hn_pos hq_mon hq_deg hq_c hcrit_le
  obtain ⟨g, hg_an, hg_sq, hg_lim⟩ :=
    exists_exterior_deriv_sqrt hn_pos hφ hφ_eval hG hG0 hG' hinfty
  let D : ℂ[X] := C ((n : ℂ)⁻¹) * q.derivative
  let Qq : ℂ[X] := C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ D)
  let A₁ : ℂ[X] := C (1 / 2 : ℂ) * Qq.derivative
  let hInt : ℂ := circleIntegral (fun z : ℂ => z ^ (n - 1) *
    (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
    (q.derivative.eval z / ((n : ℂ) * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
    (∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1)
  let L_lb : ℝ := 2 * Real.pi * (a ^ 2 + b ^ 2 * (‖hInt‖ / (2 * Real.pi)) ^ 2)
  have h_r_lb : ∀ r : ℝ, 1 < r →
      L_lb ≤ ∫ z in {z : ℂ | ‖q.eval z‖ = r ^ n}, ‖A₁.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) := by
    intro r hr
    have hr2_gt1 : 1 < (1 + r) / 2 := by linarith
    have hc_eq := c_eq_hInt hn hq_mon hq_deg hφ hφ_bij hφ_eval hG hG0 hG' hinfty
      hg_an hg_sq hg_lim hr2_gt1
    have hparseval := A1_laurent_parseval hn hq_mon hq_deg hφ hφ_bij hφ_eval
      hG hG0 hG' hinfty hg_an hg_sq hg_lim hr
    have hext := exterior_level_weighted_integral hn_pos hφ hφ_bij hφ_eval hr
      (w := fun z => ‖A₁.eval z‖ ^ 2) (A₁.continuous.norm.pow 2) (fun z => sq_nonneg _)
    have h_a_eq : a = (1 + 1 / (n : ℝ)) / 2 := by dsimp [a, x]; try ring
    have h_b_eq : b = (1 - 1 / (n : ℝ)) / 2 := by dsimp [b, x]; try ring
    rw [hext]
    simpa [L_lb, hInt, D, Qq, A₁, h_a_eq, h_b_eq, hc_eq] using hparseval
  have h_bd := weighted_liminf_le_boundary hn hq_mon hq_deg hq_crit h_r_lb
  have hA1_eq : ∀ z : ℂ,
      ‖(1 / 2 : ℂ) * (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative.eval z‖ ^ 2 =
      ‖A₁.eval z‖ ^ 2 := by
    intro z
    simp [A₁, Qq, D, Polynomial.eval_mul, Polynomial.eval_C]
  simp_rw [hA1_eq]
  dsimp [L_lb] at h_bd
  linarith

end Erdos114ExtCoeffH2

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  Erdos114ExtCoeffH2.h2_main
