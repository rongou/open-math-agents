import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib
-- Adapted from the merged proof proofs/Erdos114.erdos_114.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.lean; see that file for its original credits.

/-!
Pure analytic proof of the straight-tail bound H2 for Erdos 114
(eq:curvature-straight-excess and eq:curvature-straight-bound on |beta| <= 1/3).
-/

open MeasureTheory Set Filter Topology Real Complex

namespace H2Proof

/- Part 1: Scalar Cauchy difference bound on the circle |z| = 1/3 -/

private lemma integral_sq_ge_sq_integral {g : ℝ → ℝ} (hg : ContinuousOn g (Set.uIcc 0 (2 * Real.pi))) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) ^ 2 ≤
      (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ) ^ 2 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  set t : ℝ := (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) / (2 * Real.pi)
  have hint_g : IntervalIntegrable g volume 0 (2 * Real.pi) := hg.intervalIntegrable
  have hint_g2 : IntervalIntegrable (fun θ => (g θ) ^ 2) volume 0 (2 * Real.pi) :=
    (hg.pow 2).intervalIntegrable
  have hint_c : IntervalIntegrable (fun _ : ℝ => t ^ 2) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hint_lin : IntervalIntegrable (fun θ => 2 * t * g θ) volume 0 (2 * Real.pi) :=
    hint_g.const_mul (2 * t)
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ - t) ^ 2 := by
    apply intervalIntegral.integral_nonneg (by positivity)
    intro θ _
    positivity
  have hexp :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ - t) ^ 2) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ) ^ 2) -
          2 * t * (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) +
          (2 * Real.pi) * t ^ 2 := by
    have h1 : (fun θ => (g θ - t) ^ 2) = fun θ => ((g θ) ^ 2 - 2 * t * g θ) + t ^ 2 := by
      ext θ; ring
    rw [h1, intervalIntegral.integral_add (hint_g2.sub hint_lin) hint_c,
      intervalIntegral.integral_sub hint_g2 hint_lin,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  rw [hexp] at hnonneg
  have ht_mul : (2 * Real.pi) * t = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    dsimp [t]; field_simp
  nlinarith [sq_nonneg t]

private lemma cauchy_diff_sq_bound {f : ℂ → ℂ} {τ : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (2 / 5)))
    (hτ0 : 0 < τ) (hτ12 : τ ≤ 1 / 12) :
    ‖f (Complex.I * (τ : ℂ)) - f 0‖ ^ 2 ≤
      (4 * τ) ^ 2 * ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 (1 / 3) θ)‖ ^ 2) := by
  have hsub : Metric.closedBall (0 : ℂ) (1 / 3) ⊆ Metric.ball (0 : ℂ) (2 / 5) := by
    intro z hz
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hz ⊢
    linarith
  have hf_diff : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) (1 / 3)) := by
    have h1 : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) (1 / 3)) := hf.mono hsub
    refine ⟨h1.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball (0 : ℂ) (by norm_num : (1 / 3 : ℝ) ≠ 0)]
    exact h1.continuousOn
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 3) := by
    simp only [Metric.mem_ball, dist_self]; norm_num
  have hτ_mem : Complex.I * (τ : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 3) := by
    simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0]
    linarith
  have hc0 : ∮ z in C((0 : ℂ), (1 / 3 : ℝ)), (z - 0)⁻¹ • f z =
      (2 * Real.pi * Complex.I : ℂ) • f 0 :=
    hf_diff.circleIntegral_sub_inv_smul h0_mem
  have hcτ : ∮ z in C((0 : ℂ), (1 / 3 : ℝ)), (z - Complex.I * (τ : ℂ))⁻¹ • f z =
      (2 * Real.pi * Complex.I : ℂ) • f (Complex.I * (τ : ℂ)) :=
    hf_diff.circleIntegral_sub_inv_smul hτ_mem
  have hcont_f : ContinuousOn (fun θ => f (circleMap 0 (1 / 3) θ)) (Set.uIcc 0 (2 * Real.pi)) := by
    have hc : Continuous (circleMap (0 : ℂ) (1 / 3)) := continuous_circleMap 0 (1 / 3)
    refine (hf.mono hsub).continuousOn.comp hc.continuousOn ?_
    intro θ _
    simp [Metric.mem_closedBall, circleMap]
  have hdenom_lb : ∀ θ : ℝ, (1 / 4 : ℝ) ≤ ‖circleMap (0 : ℂ) (1 / 3) θ - Complex.I * (τ : ℂ)‖ := by
    intro θ
    have h1 : ‖circleMap (0 : ℂ) (1 / 3) θ‖ - ‖Complex.I * (τ : ℂ)‖ ≤
        ‖circleMap (0 : ℂ) (1 / 3) θ - Complex.I * (τ : ℂ)‖ := norm_sub_norm_le _ _
    have h2 : ‖circleMap (0 : ℂ) (1 / 3) θ‖ = 1 / 3 := by simp [circleMap]
    have h3 : ‖Complex.I * (τ : ℂ)‖ = τ := by simp [abs_of_pos hτ0]
    linarith
  have hdenom_ne : ∀ θ : ℝ, circleMap (0 : ℂ) (1 / 3) θ - Complex.I * (τ : ℂ) ≠ 0 := by
    intro θ hzero
    have hlb := hdenom_lb θ
    rw [hzero, norm_zero] at hlb
    linarith
  have hcm_ne : ∀ θ : ℝ, circleMap (0 : ℂ) (1 / 3) θ ≠ 0 := by
    intro θ hzero
    have h2 : ‖circleMap (0 : ℂ) (1 / 3) θ‖ = 1 / 3 := by simp [circleMap]
    rw [hzero, norm_zero] at h2
    norm_num at h2
  have hint_cτ : CircleIntegrable (fun z => (z - Complex.I * (τ : ℂ))⁻¹ • f z) 0 (1 / 3) := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    have hinv : ContinuousOn (fun z : ℂ => (z - Complex.I * (τ : ℂ))⁻¹) (Metric.sphere 0 (1 / 3)) := by
      refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
      intro z hz hzero
      simp only [Metric.mem_sphere, dist_zero_right] at hz
      simp only [Pi.sub_apply, id_eq] at hzero
      have h1 : ‖z‖ - ‖Complex.I * (τ : ℂ)‖ ≤ ‖z - Complex.I * (τ : ℂ)‖ := norm_sub_norm_le _ _
      rw [hz, hzero, norm_zero, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hτ0] at h1
      linarith
    exact hinv.smul ((hf.mono hsub).continuousOn.mono Metric.sphere_subset_closedBall)
  have hint_c0 : CircleIntegrable (fun z => (z - 0)⁻¹ • f z) 0 (1 / 3) := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    have hinv : ContinuousOn (fun z : ℂ => (z - 0)⁻¹) (Metric.sphere 0 (1 / 3)) := by
      refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
      intro z hz hzero
      simp only [Metric.mem_sphere, dist_zero_right] at hz
      simp only [Pi.sub_apply, id_eq, sub_zero] at hzero
      rw [hzero, norm_zero] at hz
      norm_num at hz
    exact hinv.smul ((hf.mono hsub).continuousOn.mono Metric.sphere_subset_closedBall)
  have hdiff_eq :
      f (Complex.I * (τ : ℂ)) - f 0 =
        ((Complex.I * (τ : ℂ)) / (2 * Real.pi : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            f (circleMap 0 (1 / 3) θ) / (circleMap 0 (1 / 3) θ - Complex.I * (τ : ℂ)) := by
    have hpiI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have hsub_int :
        (2 * Real.pi * Complex.I : ℂ) * (f (Complex.I * (τ : ℂ)) - f 0) =
          ∮ z in C((0 : ℂ), (1 / 3 : ℝ)),
            ((z - Complex.I * (τ : ℂ))⁻¹ • f z - (z - 0)⁻¹ • f z) := by
      rw [circleIntegral.integral_sub hint_cτ hint_c0, hcτ, hc0]
      simp [smul_eq_mul, mul_sub]
    have hstep :
        (2 * Real.pi * Complex.I : ℂ) * (f (Complex.I * (τ : ℂ)) - f 0) =
          (Complex.I * (Complex.I * (τ : ℂ))) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              f (circleMap 0 (1 / 3) θ) / (circleMap 0 (1 / 3) θ - Complex.I * (τ : ℂ)) := by
      rw [hsub_int]
      simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
      have hintegrand :
          (fun θ =>
            circleMap (0 : ℂ) (1 / 3) θ * Complex.I *
              ((circleMap 0 (1 / 3) θ - Complex.I * (τ : ℂ))⁻¹ * f (circleMap 0 (1 / 3) θ) -
               (circleMap 0 (1 / 3) θ - 0)⁻¹ * f (circleMap 0 (1 / 3) θ))) =
          fun θ =>
            (Complex.I * (Complex.I * (τ : ℂ))) *
              (f (circleMap 0 (1 / 3) θ) / (circleMap 0 (1 / 3) θ - Complex.I * (τ : ℂ))) := by
        ext θ
        have h1 := hdenom_ne θ
        have h2 := hcm_ne θ
        field_simp
        ring
      rw [hintegrand, intervalIntegral.integral_const_mul]
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    apply mul_left_cancel₀ hpiI_ne
    rw [hstep]
    field_simp
  have hnorm_le :
      ‖f (Complex.I * (τ : ℂ)) - f 0‖ ≤
        (4 * τ) * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 (1 / 3) θ)‖) := by
    rw [hdiff_eq, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0]
    have hpi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hpi_norm]
    have h1 :
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (circleMap 0 (1 / 3) θ) / (circleMap 0 (1 / 3) θ - Complex.I * (τ : ℂ))‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f (circleMap 0 (1 / 3) θ) / (circleMap 0 (1 / 3) θ - Complex.I * (τ : ℂ))‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by positivity)
    have h2 :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f (circleMap 0 (1 / 3) θ) / (circleMap 0 (1 / 3) θ - Complex.I * (τ : ℂ))‖) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), 4 * ‖f (circleMap 0 (1 / 3) θ)‖ := by
      apply intervalIntegral.integral_mono_on (by positivity)
      · refine (ContinuousOn.norm ?_).intervalIntegrable
        refine hcont_f.div ((continuous_circleMap (0 : ℂ) (1 / 3)).continuousOn.sub continuousOn_const) ?_
        intro θ _; exact hdenom_ne θ
      · exact (hcont_f.norm.const_mul 4).intervalIntegrable
      · intro θ _
        rw [norm_div]
        have hlb := hdenom_lb θ
        have hpos : 0 < ‖circleMap (0 : ℂ) (1 / 3) θ - Complex.I * (τ : ℂ)‖ := by linarith
        rw [div_le_iff₀ hpos]
        nlinarith [norm_nonneg (f (circleMap 0 (1 / 3) θ))]
    rw [intervalIntegral.integral_const_mul] at h2
    have h3 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (circleMap 0 (1 / 3) θ) / (circleMap 0 (1 / 3) θ - Complex.I * (τ : ℂ))‖ ≤
        4 * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 (1 / 3) θ)‖ := le_trans h1 h2
    have hfac : 0 ≤ τ / (2 * Real.pi) := by positivity
    calc τ / (2 * Real.pi) *
          ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            f (circleMap 0 (1 / 3) θ) / (circleMap 0 (1 / 3) θ - Complex.I * (τ : ℂ))‖
        ≤ τ / (2 * Real.pi) * (4 * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 (1 / 3) θ)‖) :=
          mul_le_mul_of_nonneg_left h3 hfac
      _ = (4 * τ) * ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 (1 / 3) θ)‖) := by ring
  have hsq :
      ‖f (Complex.I * (τ : ℂ)) - f 0‖ ^ 2 ≤
        ((4 * τ) * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 (1 / 3) θ)‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hcs := integral_sq_ge_sq_integral hcont_f.norm
  have hpi : 0 < 2 * Real.pi := by positivity
  calc ‖f (Complex.I * (τ : ℂ)) - f 0‖ ^ 2
      ≤ ((4 * τ) * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 (1 / 3) θ)‖)) ^ 2 := hsq
    _ = (4 * τ) ^ 2 * ((2 * Real.pi)⁻¹ ^ 2 *
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 (1 / 3) θ)‖) ^ 2) := by ring
    _ ≤ (4 * τ) ^ 2 * ((2 * Real.pi)⁻¹ ^ 2 *
          ((2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 (1 / 3) θ)‖ ^ 2)) := by
        gcongr
    _ = (4 * τ) ^ 2 * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 (1 / 3) θ)‖ ^ 2) := by
        field_simp

/- Part 2: Energy bound for differences d j = h (j + 2) (I * τ) - h (j + 2) 0 -/

private noncomputable def wt (n : ℕ) (j : ℕ) : ℝ :=
  (3 / 2 : ℝ) ^ (-((2 * ((j + 2 : ℕ) : ℝ)) / (n : ℝ)))

private lemma wt_pos (n j : ℕ) : 0 < wt n j := by
  unfold wt
  positivity

private lemma diff_energy_bound {n : ℕ} {τ : ℝ} {h : ℕ → ℂ → ℂ}
    (hτ0 : 0 < τ) (hτ12 : τ ≤ 1 / 12)
    (hdiff : ∀ j : ℕ, DifferentiableOn ℂ (h (j + 2)) (Metric.ball (0 : ℂ) (2 / 5)))
    (henergy : ∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3),
      Summable (fun j : ℕ => ‖h (j + 2) β‖ ^ 2 * wt n j) ∧
      (∑' j : ℕ, ‖h (j + 2) β‖ ^ 2 * wt n j) ≤ (n : ℝ) / Real.pi) :
    Summable (fun j : ℕ => ‖h (j + 2) (Complex.I * (τ : ℂ)) - h (j + 2) 0‖ ^ 2 * wt n j) ∧
    (∑' j : ℕ, ‖h (j + 2) (Complex.I * (τ : ℂ)) - h (j + 2) 0‖ ^ 2 * wt n j) ≤
      (4 * τ) ^ 2 * ((n : ℝ) / Real.pi) := by
  have hsub : Metric.closedBall (0 : ℂ) (1 / 3) ⊆ Metric.ball (0 : ℂ) (2 / 5) := by
    intro z hz
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hz ⊢
    linarith
  have hfin : ∀ s : Finset ℕ,
      ∑ j ∈ s, ‖h (j + 2) (Complex.I * (τ : ℂ)) - h (j + 2) 0‖ ^ 2 * wt n j ≤
        (4 * τ) ^ 2 * ((n : ℝ) / Real.pi) := by
    intro s
    have hcont : ∀ j ∈ s,
        IntervalIntegrable (fun θ => ‖h (j + 2) (circleMap 0 (1 / 3) θ)‖ ^ 2 * wt n j)
          volume 0 (2 * Real.pi) := by
      intro j _
      have hc : ContinuousOn (fun θ => h (j + 2) (circleMap 0 (1 / 3) θ))
          (Set.uIcc 0 (2 * Real.pi)) := by
        refine ((hdiff j).mono hsub).continuousOn.comp (continuous_circleMap 0 (1 / 3)).continuousOn ?_
        intro θ _
        simp [Metric.mem_closedBall, circleMap]
      exact ((hc.norm.pow 2).mul continuousOn_const).intervalIntegrable
    have h1 :
        ∑ j ∈ s, ‖h (j + 2) (Complex.I * (τ : ℂ)) - h (j + 2) 0‖ ^ 2 * wt n j ≤
        ∑ j ∈ s, (4 * τ) ^ 2 * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h (j + 2) (circleMap 0 (1 / 3) θ)‖ ^ 2 * wt n j) := by
      apply Finset.sum_le_sum
      intro j _
      have hb := cauchy_diff_sq_bound (hdiff j) hτ0 hτ12
      have hmul := mul_le_mul_of_nonneg_right hb (le_of_lt (wt_pos n j))
      rw [intervalIntegral.integral_mul_const]
      linarith
    have h2 :
        ∑ j ∈ s, (4 * τ) ^ 2 * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h (j + 2) (circleMap 0 (1 / 3) θ)‖ ^ 2 * wt n j) =
        (4 * τ) ^ 2 * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ j ∈ s, ‖h (j + 2) (circleMap 0 (1 / 3) θ)‖ ^ 2 * wt n j) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, intervalIntegral.integral_finsetSum hcont]
    have h3 :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ j ∈ s, ‖h (j + 2) (circleMap 0 (1 / 3) θ)‖ ^ 2 * wt n j) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ((n : ℝ) / Real.pi) := by
      apply intervalIntegral.integral_mono_on (by positivity)
      · have hfun : (fun θ => ∑ j ∈ s, ‖h (j + 2) (circleMap 0 (1 / 3) θ)‖ ^ 2 * wt n j) =
            ∑ j ∈ s, fun θ => ‖h (j + 2) (circleMap 0 (1 / 3) θ)‖ ^ 2 * wt n j := by
          ext θ; simp
        rw [hfun]
        exact IntervalIntegrable.sum s hcont
      · exact intervalIntegrable_const
      · intro θ _
        have hmem : circleMap (0 : ℂ) (1 / 3) θ ∈ Metric.closedBall (0 : ℂ) (1 / 3) := by
          simp [Metric.mem_closedBall, circleMap]
        obtain ⟨hsumm, hle⟩ := henergy (circleMap 0 (1 / 3) θ) hmem
        exact le_trans (hsumm.sum_le_tsum s (fun j _ => by positivity [wt_pos n j])) hle
    have h4 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ((n : ℝ) / Real.pi) =
        (n : ℝ) / Real.pi := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp
    calc ∑ j ∈ s, ‖h (j + 2) (Complex.I * (τ : ℂ)) - h (j + 2) 0‖ ^ 2 * wt n j
        ≤ (4 * τ) ^ 2 * ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∑ j ∈ s, ‖h (j + 2) (circleMap 0 (1 / 3) θ)‖ ^ 2 * wt n j) := by
          rw [← h2]; exact h1
      _ ≤ (4 * τ) ^ 2 * ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ((n : ℝ) / Real.pi)) := by
          gcongr
      _ = (4 * τ) ^ 2 * ((n : ℝ) / Real.pi) := by rw [h4]
  have hsumm : Summable (fun j : ℕ =>
      ‖h (j + 2) (Complex.I * (τ : ℂ)) - h (j + 2) 0‖ ^ 2 * wt n j) :=
    summable_of_sum_le (fun j => by positivity [wt_pos n j]) hfin
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin⟩

/- Part 3: Roots of unity orthogonality, Parseval, and Cauchy-Schwarz bounds -/

private noncomputable def term (n : ℕ) (a : ℕ → ℂ) (r : ℝ) (ν : Fin (2 * n)) (j : ℕ) : ℂ :=
  a j * ((r ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
    Complex.exp (-Complex.I *
      ((((j + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ))

private noncomputable def W (n : ℕ) (a : ℕ → ℂ) (r : ℝ) (ν : Fin (2 * n)) : ℂ :=
  ∑' j : ℕ, term n a r ν j

private noncomputable def ck (n : ℕ) (a : ℕ → ℂ) (r : ℝ) (k : Fin (2 * n)) : ℂ :=
  ∑' q : ℕ, a (2 * n * q + k.1) *
    ((r ^ (-(((2 * n * q + k.1 + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)

private lemma roots_sum_eq (n : ℕ) (hn : 0 < n) (m : ℤ)
    (hm1 : -(2 * (n : ℤ)) < m) (hm2 : m < 2 * (n : ℤ)) :
    (∑ ν : Fin (2 * n),
      Complex.exp (-Complex.I * ((((m : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ))) =
    if m = 0 then (2 * n : ℂ) else 0 := by
  split_ifs with hm0
  · subst hm0
    simp [Finset.sum_const, nsmul_eq_mul]
  · set ζ : ℂ := Complex.exp (-Complex.I * ((((m : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ))
    have hpow : ∀ ν : Fin (2 * n),
        Complex.exp (-Complex.I * ((((m : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ)) =
        ζ ^ (ν : ℕ) := by
      intro ν
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hζ_pow : ζ ^ (2 * n) = 1 := by
      rw [← Complex.exp_nat_mul]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : ((2 * n : ℕ) : ℂ) * (-Complex.I * ((((m : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ)) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have him := congr_arg Complex.im hk
      simp [Complex.mul_im, Complex.mul_re] at him
      have hreal : (m : ℝ) = -2 * (n : ℝ) * (k : ℝ) := by
        have h' : -((m : ℝ) * Real.pi / (n : ℝ)) = (k : ℝ) * (2 * Real.pi) := by linarith
        field_simp at h'
        linarith
      have hint : m = -2 * (n : ℤ) * k := by
        exact_mod_cast hreal
      rcases lt_trichotomy k 0 with hklt | rfl | hkgt
      · have : (2 : ℤ) * (n : ℤ) ≤ m := by nlinarith
        omega
      · simp at hint; exact hm0 hint
      · have : m ≤ -(2 * (n : ℤ)) := by nlinarith
        omega
    simp_rw [hpow]
    rw [Fin.sum_univ_eq_sum_range (fun i => ζ ^ i) (2 * n), geom_sum_eq hζ_ne, hζ_pow,
      sub_self, zero_div]

private lemma rpow_split (r : ℝ) (hr : 0 < r) (e : ℝ) :
    r ^ (-e) = (3 / 2 : ℝ) ^ (-e) * ((3 / 2 : ℝ) / r) ^ e := by
  have hc : (0 : ℝ) < 3 / 2 := by norm_num
  rw [Real.div_rpow (le_of_lt hc) (le_of_lt hr), ← mul_div_assoc,
    ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_div, Real.rpow_neg (le_of_lt hr)]

private lemma summable_norm_weighted {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ} {r : ℝ} (hr : 3 < r)
    (hs : Summable (fun j : ℕ => ‖a j‖ ^ 2 * wt n j)) :
    Summable (fun j : ℕ => ‖a j‖ * r ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ)))) := by
  have hr0 : 0 < r := by linarith
  have hcr_pos : 0 < (3 / 2 : ℝ) / r := by positivity
  have hcr_lt : (3 / 2 : ℝ) / r < 1 := by rw [div_lt_one hr0]; linarith
  have hbase_lt : ((3 / 2 : ℝ) / r) ^ (2 / (n : ℝ)) < 1 :=
    Real.rpow_lt_one (le_of_lt hcr_pos) hcr_lt (by positivity)
  have hgeom : Summable (fun j : ℕ => (((3 / 2 : ℝ) / r) ^ (2 / (n : ℝ))) ^ (j + 2)) :=
    (summable_geometric_of_lt_one (by positivity) hbase_lt).comp_injective
      (fun _ _ h => Nat.add_right_cancel h)
  have hdom : Summable (fun j : ℕ =>
      (1 / 2 : ℝ) * (‖a j‖ ^ 2 * wt n j) +
      (1 / 2 : ℝ) * (((3 / 2 : ℝ) / r) ^ (2 / (n : ℝ))) ^ (j + 2)) :=
    (hs.mul_left (1 / 2)).add (hgeom.mul_left (1 / 2))
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hdom
  set e : ℝ := ((j + 2 : ℕ) : ℝ) / (n : ℝ)
  have hsplit := rpow_split r hr0 e
  have hsq1 : ((3 / 2 : ℝ) ^ (-e)) ^ 2 = wt n j := by
    unfold wt
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    congr 1; dsimp [e]; ring
  have hsq2 : (((3 / 2 : ℝ) / r) ^ e) ^ 2 = (((3 / 2 : ℝ) / r) ^ (2 / (n : ℝ))) ^ (j + 2) := by
    rw [← Real.rpow_mul_natCast (le_of_lt hcr_pos), ← Real.rpow_mul_natCast (le_of_lt hcr_pos)]
    congr 1; dsimp [e]; ring
  set x : ℝ := ‖a j‖ * (3 / 2 : ℝ) ^ (-e)
  set y : ℝ := ((3 / 2 : ℝ) / r) ^ e
  have hxy : ‖a j‖ * r ^ (-e) = x * y := by
    dsimp [x, y]; rw [hsplit]; ring
  rw [hxy]
  have hx2 : x ^ 2 = ‖a j‖ ^ 2 * wt n j := by
    dsimp [x]; rw [mul_pow, hsq1]
  have hy2 : y ^ 2 = (((3 / 2 : ℝ) / r) ^ (2 / (n : ℝ))) ^ (j + 2) := hsq2
  nlinarith [sq_nonneg (x - y)]

private lemma summable_term {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ} {r : ℝ} (hr : 3 < r)
    (hs : Summable (fun j : ℕ => ‖a j‖ ^ 2 * wt n j)) (ν : Fin (2 * n)) :
    Summable (term n a r ν) := by
  apply Summable.of_norm
  have hnorm : (fun j => ‖term n a r ν j‖) =
      fun j => ‖a j‖ * r ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) := by
    ext j
    unfold term
    have hr0 : 0 < r := by linarith
    have hexp : ‖Complex.exp (-Complex.I *
        ((((j + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ))‖ = 1 := by
      have harg : -Complex.I *
          ((((j + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) =
          ((-(((j + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
  rw [hnorm]
  exact summable_norm_weighted hn hr hs

private def divModEquiv (n : ℕ) (hn : 0 < n) : Fin (2 * n) × ℕ ≃ ℕ where
  toFun p := 2 * n * p.2 + p.1.1
  invFun j := (⟨j % (2 * n), Nat.mod_lt j (by omega)⟩, j / (2 * n))
  left_inv p := by
    ext
    · simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.2]
    · simp only [Nat.mul_add_div (by omega : 0 < 2 * n), Nat.div_eq_of_lt p.1.2, add_zero]
  right_inv j := Nat.div_add_mod j (2 * n)

private lemma tsum_eq_sum_tsum_divMod {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (n : ℕ) (hn : 0 < n) {f : ℕ → E} (hf : Summable f) :
    (∑' j : ℕ, f j) = ∑ k : Fin (2 * n), ∑' q : ℕ, f (2 * n * q + k.1) := by
  rw [← (divModEquiv n hn).tsum_eq]
  have hf' : Summable (fun p : Fin (2 * n) × ℕ => f (divModEquiv n hn p)) :=
    (divModEquiv n hn).summable_iff.mpr hf
  rw [hf'.tsum_prod' (fun k => hf'.comp_injective (fun _ _ h => (Prod.mk.inj h).2)), tsum_fintype]
  rfl

private lemma W_eq_sum_ck {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ} {r : ℝ} (hr : 3 < r)
    (hs : Summable (fun j : ℕ => ‖a j‖ ^ 2 * wt n j)) (ν : Fin (2 * n)) :
    W n a r ν =
      ∑ k : Fin (2 * n),
        ck n a r k *
          Complex.exp (-Complex.I *
            ((((k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
  unfold W
  rw [tsum_eq_sum_tsum_divMod n hn (summable_term hn hr hs ν)]
  apply Finset.sum_congr rfl
  intro k _
  unfold ck
  rw [← tsum_mul_right]
  congr 1
  ext q
  simp only [term]
  congr 1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit :
      -Complex.I *
        ((((2 * n * q + k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) =
      -Complex.I *
        ((((k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) +
      ((-(q * ν.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_W_eq_linear {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℂ} {r : ℝ} (hr : 3 < r)
    (hs : Summable (fun j : ℕ => ‖a j‖ ^ 2 * wt n j)) :
    (∑ ν : Fin (2 * n), W n a r ν) =
      (2 * n : ℂ) * ck n a r ⟨2 * n - 2, by omega⟩ := by
  have hn0 : 0 < n := by omega
  simp_rw [W_eq_sum_ck hn0 hr hs]
  rw [Finset.sum_comm]
  have hterm : ∀ k : Fin (2 * n),
      (∑ ν : Fin (2 * n),
        ck n a r k *
          Complex.exp (-Complex.I *
            ((((k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ))) =
      if k = ⟨2 * n - 2, by omega⟩ then (2 * n : ℂ) * ck n a r k else 0 := by
    intro k
    rw [← Finset.mul_sum]
    by_cases hk : k = ⟨2 * n - 2, by omega⟩
    · rw [if_pos hk]
      have hk1 : k.1 + 2 = 2 * n := by
        have := congr_arg Fin.val hk; dsimp at this; omega
      have h1 : ∀ ν : Fin (2 * n),
          Complex.exp (-Complex.I *
            ((((k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) = 1 := by
        intro ν
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : -Complex.I *
            ((((k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) =
            ((-(ν.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hk1]; push_cast; field_simp
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    · rw [if_neg hk]
      have hk_ne : k.1 ≠ 2 * n - 2 := fun h => hk (Fin.ext h)
      by_cases hklt : k.1 + 2 < 2 * n
      · have h0 := roots_sum_eq n hn0 (k.1 + 2 : ℤ) (by omega) (by omega)
        rw [if_neg (by omega)] at h0
        have hcast : ∀ ν : Fin (2 * n),
            Complex.exp (-Complex.I *
              ((((k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
            Complex.exp (-Complex.I *
              (((((k.1 + 2 : ℤ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ)) := by
          intro ν; push_cast; rfl
        simp_rw [hcast, h0, mul_zero]
      · have hk1 : k.1 + 2 = 2 * n + 1 := by omega
        have h0 := roots_sum_eq n hn0 1 (by omega) (by omega)
        rw [if_neg (by omega)] at h0
        have hcast : ∀ ν : Fin (2 * n),
            Complex.exp (-Complex.I *
              ((((k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
            Complex.exp (-Complex.I *
              (((((1 : ℤ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ)) := by
          intro ν
          have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have harg : -Complex.I *
              ((((k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) =
              -Complex.I * (((((1 : ℤ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) +
              ((-(ν.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            rw [hk1]; push_cast; field_simp; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        simp_rw [hcast, h0, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ ⟨2 * n - 2, by omega⟩ (fun k => (2 * n : ℂ) * ck n a r k)]
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma sum_norm_sq_W_eq_parseval {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ} {r : ℝ} (hr : 3 < r)
    (hs : Summable (fun j : ℕ => ‖a j‖ ^ 2 * wt n j)) :
    (∑ ν : Fin (2 * n), ‖W n a r ν‖ ^ 2) =
      (2 * n : ℝ) * ∑ k : Fin (2 * n), ‖ck n a r k‖ ^ 2 := by
  have hC :
      ((∑ ν : Fin (2 * n), ‖W n a r ν‖ ^ 2 : ℝ) : ℂ) =
      (((2 * n : ℝ) * ∑ k : Fin (2 * n), ‖ck n a r k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnormSq : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = z * starRingEnd ℂ z := by
      intro z
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    simp_rw [hnormSq, W_eq_sum_ck hn hr hs, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    have hinner : ∀ k l : Fin (2 * n),
        (∑ ν : Fin (2 * n),
          ck n a r k *
            Complex.exp (-Complex.I *
              ((((k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) *
          (starRingEnd ℂ (ck n a r l) *
            starRingEnd ℂ (Complex.exp (-Complex.I *
              ((((l.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ))))) =
        if k = l then (2 * n : ℂ) * (ck n a r k * starRingEnd ℂ (ck n a r k)) else 0 := by
      intro k l
      have hfactor : ∀ ν : Fin (2 * n),
          ck n a r k *
            Complex.exp (-Complex.I *
              ((((k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) *
          (starRingEnd ℂ (ck n a r l) *
            starRingEnd ℂ (Complex.exp (-Complex.I *
              ((((l.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)))) =
          (ck n a r k * starRingEnd ℂ (ck n a r l)) *
            Complex.exp (-Complex.I *
              (((((k.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
        intro ν
        rw [← Complex.exp_conj]
        have hconj :
            starRingEnd ℂ (-Complex.I *
              ((((l.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
            Complex.I *
              ((((l.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
          rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
          ring
        rw [hconj]
        calc ck n a r k *
              Complex.exp (-Complex.I *
                ((((k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) *
              (starRingEnd ℂ (ck n a r l) *
                Complex.exp (Complex.I *
                  ((((l.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)))
            = (ck n a r k * starRingEnd ℂ (ck n a r l)) *
                (Complex.exp (-Complex.I *
                  ((((k.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) *
                 Complex.exp (Complex.I *
                  ((((l.1 + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ))) := by ring
          _ = (ck n a r k * starRingEnd ℂ (ck n a r l)) *
                Complex.exp (-Complex.I *
                  (((((k.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum, roots_sum_eq n hn ((k.1 : ℤ) - (l.1 : ℤ)) (by omega) (by omega)]
      by_cases hkl : k = l
      · subst hkl; simp; ring
      · have hne : (k.1 : ℤ) - (l.1 : ℤ) ≠ 0 := by
          intro h; apply hkl; exact Fin.ext (by omega)
        rw [if_neg hkl, if_neg hne, mul_zero]
    rw [Finset.sum_comm]
    have hstep :
        (∑ x : Fin (2 * n), ∑ z : Fin (2 * n), ∑ y : Fin (2 * n),
          ck n a r x *
            Complex.exp (-Complex.I *
              ((((x.1 + 2 : ℕ) : ℝ) * Real.pi * ((z : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) *
          (starRingEnd ℂ (ck n a r y) *
            starRingEnd ℂ (Complex.exp (-Complex.I *
              ((((y.1 + 2 : ℕ) : ℝ) * Real.pi * ((z : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ))))) =
        ∑ x : Fin (2 * n), ∑ y : Fin (2 * n), ∑ z : Fin (2 * n),
          ck n a r x *
            Complex.exp (-Complex.I *
              ((((x.1 + 2 : ℕ) : ℝ) * Real.pi * ((z : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) *
          (starRingEnd ℂ (ck n a r y) *
            starRingEnd ℂ (Complex.exp (-Complex.I *
              ((((y.1 + 2 : ℕ) : ℝ) * Real.pi * ((z : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)))) := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    rw [hstep]
    simp_rw [hinner]
    simp
  exact_mod_cast hC

private lemma tsum_mul_sq_le {u v : ℕ → ℝ}
    (hu2 : Summable (fun q => (u q) ^ 2)) (hv2 : Summable (fun q => (v q) ^ 2))
    (huv : Summable (fun q => u q * v q)) :
    (∑' q, u q * v q) ^ 2 ≤ (∑' q, (u q) ^ 2) * (∑' q, (v q) ^ 2) := by
  by_cases hV : ∑' q, (v q) ^ 2 = 0
  · have hv0 : ∀ q, v q = 0 := by
      intro q
      have hle : (v q) ^ 2 ≤ ∑' i, (v i) ^ 2 :=
        hv2.le_tsum q (fun i _ => sq_nonneg _)
      rw [hV] at hle
      have : (v q) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    simp [hv0]
  · have hVpos : 0 < ∑' q, (v q) ^ 2 :=
      lt_of_le_of_ne (tsum_nonneg (fun q => sq_nonneg _)) (Ne.symm hV)
    set t : ℝ := (∑' q, u q * v q) / (∑' q, (v q) ^ 2)
    have hnonneg : 0 ≤ ∑' q, (u q - t * v q) ^ 2 :=
      tsum_nonneg (fun q => sq_nonneg _)
    have hexp :
        (∑' q, (u q - t * v q) ^ 2) =
          (∑' q, (u q) ^ 2) - 2 * t * (∑' q, u q * v q) + t ^ 2 * (∑' q, (v q) ^ 2) := by
      have hfun : (fun q => (u q - t * v q) ^ 2) =
          fun q => ((u q) ^ 2 - (2 * t) * (u q * v q)) + t ^ 2 * (v q) ^ 2 := by
        ext q; ring
      rw [hfun, Summable.tsum_add (hu2.sub (huv.mul_left (2 * t))) (hv2.mul_left (t ^ 2)),
        Summable.tsum_sub hu2 (huv.mul_left (2 * t)), tsum_mul_left, tsum_mul_left]
    rw [hexp] at hnonneg
    have ht_mul : t * (∑' q, (v q) ^ 2) = ∑' q, u q * v q := by
      dsimp [t]; field_simp
    nlinarith [sq_nonneg t]

private lemma ck_norm_sq_le {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ} {r : ℝ} (hr : 3 < r)
    (hs : Summable (fun j : ℕ => ‖a j‖ ^ 2 * wt n j)) (k : Fin (2 * n)) :
    ‖ck n a r k‖ ^ 2 ≤
      (∑' q : ℕ, ‖a (2 * n * q + k.1)‖ ^ 2 * wt n (2 * n * q + k.1)) *
        ((16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((2 * ((k.1 + 2 : ℕ) : ℝ)) / (n : ℝ))) := by
  have hr0 : 0 < r := by linarith
  have hcr_pos : 0 < (3 / 2 : ℝ) / r := by positivity
  have hcr_le : (3 / 2 : ℝ) / r ≤ 1 / 2 := by rw [div_le_div_iff₀ hr0 (by norm_num)]; linarith
  have hcr4_lt : ((3 / 2 : ℝ) / r) ^ 4 < 1 := by
    have : ((3 / 2 : ℝ) / r) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (le_of_lt hcr_pos) hcr_le 4
    linarith
  have hinj : Function.Injective (fun q : ℕ => 2 * n * q + k.1) := by
    intro q1 q2 h
    have h' : 2 * n * q1 = 2 * n * q2 := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * n) h'
  have hnorm_summ : Summable (fun q : ℕ =>
      ‖a (2 * n * q + k.1) * ((r ^ (-(((2 * n * q + k.1 + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)‖) := by
    have hEq :
        (fun q : ℕ =>
          ‖a (2 * n * q + k.1) * ((r ^ (-(((2 * n * q + k.1 + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)‖) =
        (fun j : ℕ => ‖a j‖ * r ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ)))) ∘ (fun q => 2 * n * q + k.1) := by
      ext q
      simp only [Function.comp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
    rw [hEq]
    exact (summable_norm_weighted hn hr hs).comp_injective hinj
  have hck_le :
      ‖ck n a r k‖ ≤
        ∑' q : ℕ, ‖a (2 * n * q + k.1)‖ *
          r ^ (-(((2 * n * q + k.1 + 2 : ℕ) : ℝ) / (n : ℝ))) := by
    calc ‖ck n a r k‖
        ≤ ∑' q : ℕ, ‖a (2 * n * q + k.1) *
            ((r ^ (-(((2 * n * q + k.1 + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hnorm_summ
      _ = ∑' q : ℕ, ‖a (2 * n * q + k.1)‖ *
            r ^ (-(((2 * n * q + k.1 + 2 : ℕ) : ℝ) / (n : ℝ))) := by
          congr 1; ext q
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
  set u : ℕ → ℝ := fun q => ‖a (2 * n * q + k.1)‖ *
    (3 / 2 : ℝ) ^ (-(((2 * n * q + k.1 + 2 : ℕ) : ℝ) / (n : ℝ)))
  set v : ℕ → ℝ := fun q => ((3 / 2 : ℝ) / r) ^ (((2 * n * q + k.1 + 2 : ℕ) : ℝ) / (n : ℝ))
  have huv_eq : (fun q => u q * v q) =
      fun q => ‖a (2 * n * q + k.1)‖ * r ^ (-(((2 * n * q + k.1 + 2 : ℕ) : ℝ) / (n : ℝ))) := by
    ext q
    dsimp [u, v]
    rw [mul_assoc, ← rpow_split r hr0]
  have hu2_eq : (fun q => (u q) ^ 2) =
      fun q => ‖a (2 * n * q + k.1)‖ ^ 2 * wt n (2 * n * q + k.1) := by
    ext q
    dsimp [u]; unfold wt
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    congr 2; ring
  have hv2_eq : (fun q => (v q) ^ 2) =
      fun q => ((3 / 2 : ℝ) / r) ^ ((2 * ((k.1 + 2 : ℕ) : ℝ)) / (n : ℝ)) *
        (((3 / 2 : ℝ) / r) ^ 4) ^ q := by
    ext q
    dsimp [v]
    rw [← Real.rpow_mul_natCast (le_of_lt hcr_pos), ← Real.rpow_natCast (((3 / 2 : ℝ) / r) ^ 4) q,
      ← Real.rpow_natCast ((3 / 2 : ℝ) / r) 4, ← Real.rpow_mul (le_of_lt hcr_pos),
      ← Real.rpow_add hcr_pos]
    congr 1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring
  have hu2_summ : Summable (fun q => (u q) ^ 2) := by
    rw [hu2_eq]; exact hs.comp_injective hinj
  have hv2_summ : Summable (fun q => (v q) ^ 2) := by
    rw [hv2_eq]
    exact (summable_geometric_of_lt_one (by positivity) hcr4_lt).mul_left _
  have huv_summ : Summable (fun q => u q * v q) := by
    rw [huv_eq]; exact (summable_norm_weighted hn hr hs).comp_injective hinj
  have hcs := tsum_mul_sq_le hu2_summ hv2_summ huv_summ
  have hV_val : (∑' q, (v q) ^ 2) ≤
      (16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((2 * ((k.1 + 2 : ℕ) : ℝ)) / (n : ℝ)) := by
    rw [hv2_eq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hcr4_lt]
    have hinv : (1 - ((3 / 2 : ℝ) / r) ^ 4)⁻¹ ≤ 16 / 15 := by
      have h1 : ((3 / 2 : ℝ) / r) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (le_of_lt hcr_pos) hcr_le 4
      have h2 : (15 / 16 : ℝ) ≤ 1 - ((3 / 2 : ℝ) / r) ^ 4 := by norm_num at h1 ⊢; linarith
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    calc ((3 / 2 : ℝ) / r) ^ ((2 * ((k.1 + 2 : ℕ) : ℝ)) / (n : ℝ)) * (1 - ((3 / 2 : ℝ) / r) ^ 4)⁻¹
        ≤ ((3 / 2 : ℝ) / r) ^ ((2 * ((k.1 + 2 : ℕ) : ℝ)) / (n : ℝ)) * (16 / 15) := by gcongr
      _ = (16 / 15) * ((3 / 2 : ℝ) / r) ^ ((2 * ((k.1 + 2 : ℕ) : ℝ)) / (n : ℝ)) := by ring
  calc ‖ck n a r k‖ ^ 2
      ≤ (∑' q, u q * v q) ^ 2 := by
        rw [huv_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) hck_le 2
    _ ≤ (∑' q, (u q) ^ 2) * (∑' q, (v q) ^ 2) := hcs
    _ ≤ (∑' q, (u q) ^ 2) *
          ((16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((2 * ((k.1 + 2 : ℕ) : ℝ)) / (n : ℝ))) := by
        gcongr
    _ = (∑' q : ℕ, ‖a (2 * n * q + k.1)‖ ^ 2 * wt n (2 * n * q + k.1)) *
          ((16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((2 * ((k.1 + 2 : ℕ) : ℝ)) / (n : ℝ))) := by
        rw [hu2_eq]

private lemma sum_norm_sq_W_le {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ} {r M : ℝ} (hr : 3 < r)
    (hs : Summable (fun j : ℕ => ‖a j‖ ^ 2 * wt n j))
    (hE : ∑' j : ℕ, ‖a j‖ ^ 2 * wt n j ≤ M ^ 2) :
    (∑ ν : Fin (2 * n), ‖W n a r ν‖ ^ 2) ≤
      (2 * n : ℝ) * (16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((4 : ℝ) / (n : ℝ)) * M ^ 2 := by
  rw [sum_norm_sq_W_eq_parseval hn hr hs]
  have hr0 : 0 < r := by linarith
  have hcr_pos : 0 < (3 / 2 : ℝ) / r := by positivity
  have hcr_le1 : (3 / 2 : ℝ) / r ≤ 1 := by rw [div_le_one hr0]; linarith
  have hsum_ck :
      (∑ k : Fin (2 * n), ‖ck n a r k‖ ^ 2) ≤
        ((16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((4 : ℝ) / (n : ℝ))) *
          ∑ k : Fin (2 * n), ∑' q : ℕ, ‖a (2 * n * q + k.1)‖ ^ 2 * wt n (2 * n * q + k.1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hk := ck_norm_sq_le hn hr hs k
    have hexp_le :
        ((3 / 2 : ℝ) / r) ^ ((2 * ((k.1 + 2 : ℕ) : ℝ)) / (n : ℝ)) ≤
        ((3 / 2 : ℝ) / r) ^ ((4 : ℝ) / (n : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_ge hcr_pos hcr_le1
      have : (4 : ℝ) ≤ 2 * ((k.1 + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact div_le_div_of_nonneg_right this (Nat.cast_nonneg n)
    have hnn : 0 ≤ ∑' q : ℕ, ‖a (2 * n * q + k.1)‖ ^ 2 * wt n (2 * n * q + k.1) :=
      tsum_nonneg (fun q => mul_nonneg (sq_nonneg _) (le_of_lt (wt_pos n (2 * n * q + k.1))))
    calc ‖ck n a r k‖ ^ 2
        ≤ (∑' q : ℕ, ‖a (2 * n * q + k.1)‖ ^ 2 * wt n (2 * n * q + k.1)) *
            ((16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((2 * ((k.1 + 2 : ℕ) : ℝ)) / (n : ℝ))) := hk
      _ ≤ (∑' q : ℕ, ‖a (2 * n * q + k.1)‖ ^ 2 * wt n (2 * n * q + k.1)) *
            ((16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((4 : ℝ) / (n : ℝ))) := by gcongr
      _ = (16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((4 : ℝ) / (n : ℝ)) *
            (∑' q : ℕ, ‖a (2 * n * q + k.1)‖ ^ 2 * wt n (2 * n * q + k.1)) := by ring
  rw [← tsum_eq_sum_tsum_divMod n hn hs] at hsum_ck
  calc (2 * n : ℝ) * ∑ k : Fin (2 * n), ‖ck n a r k‖ ^ 2
      ≤ (2 * n : ℝ) * (((16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((4 : ℝ) / (n : ℝ))) *
          ∑' j : ℕ, ‖a j‖ ^ 2 * wt n j) := by gcongr
    _ ≤ (2 * n : ℝ) * (((16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((4 : ℝ) / (n : ℝ))) * M ^ 2) := by
        gcongr
    _ = (2 * n : ℝ) * (16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((4 : ℝ) / (n : ℝ)) * M ^ 2 := by ring

private lemma ck_last_norm_le {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℂ} {r M : ℝ} (hr : 3 < r)
    (hM : 0 ≤ M) (hs : Summable (fun j : ℕ => ‖a j‖ ^ 2 * wt n j))
    (hE : ∑' j : ℕ, ‖a j‖ ^ 2 * wt n j ≤ M ^ 2) :
    ‖ck n a r ⟨2 * n - 2, by omega⟩‖ ≤ 3 * M * r ^ (-2 : ℝ) := by
  have hn0 : 0 < n := by omega
  have hr0 : 0 < r := by linarith
  set k0 : Fin (2 * n) := ⟨2 * n - 2, by omega⟩
  have hk := ck_norm_sq_le hn0 hr hs k0
  have hpart :
      (∑' q : ℕ, ‖a (2 * n * q + k0.1)‖ ^ 2 * wt n (2 * n * q + k0.1)) ≤
      ∑' j : ℕ, ‖a j‖ ^ 2 * wt n j := by
    rw [tsum_eq_sum_tsum_divMod n hn0 hs]
    exact Finset.single_le_sum
      (f := fun k : Fin (2 * n) => ∑' q : ℕ, ‖a (2 * n * q + k.1)‖ ^ 2 * wt n (2 * n * q + k.1))
      (fun k _ => tsum_nonneg (fun q => mul_nonneg (sq_nonneg _) (le_of_lt (wt_pos n _))))
      (Finset.mem_univ k0)
  have hexp : (2 * ((k0.1 + 2 : ℕ) : ℝ)) / (n : ℝ) = 4 := by
    have h1 : k0.1 + 2 = 2 * n := by dsimp [k0]; omega
    rw [h1]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp; ring
  have hsq : ‖ck n a r k0‖ ^ 2 ≤ (3 * M * r ^ (-2 : ℝ)) ^ 2 := by
    have h1 : ‖ck n a r k0‖ ^ 2 ≤
        M ^ 2 * ((16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ (4 : ℝ)) := by
      rw [hexp] at hk
      calc ‖ck n a r k0‖ ^ 2
          ≤ (∑' q : ℕ, ‖a (2 * n * q + k0.1)‖ ^ 2 * wt n (2 * n * q + k0.1)) *
              ((16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ (4 : ℝ)) := hk
        _ ≤ M ^ 2 * ((16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ (4 : ℝ)) := by
            gcongr; exact le_trans hpart hE
    have hpow4 : ((3 / 2 : ℝ) / r) ^ (4 : ℝ) = (81 / 16 : ℝ) * (r ^ (-2 : ℝ)) ^ 2 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← Real.rpow_mul_natCast (le_of_lt hr0),
        show (-2 : ℝ) * (2 : ℕ) = -((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (le_of_lt hr0), Real.rpow_natCast, div_pow]
      ring
    rw [hpow4] at h1
    have h15 : (16 / 15 : ℝ) * (81 / 16 : ℝ) ≤ 9 := by norm_num
    have hnn : 0 ≤ M ^ 2 * (r ^ (-2 : ℝ)) ^ 2 := by positivity
    calc ‖ck n a r k0‖ ^ 2
        ≤ M ^ 2 * ((16 / 15 : ℝ) * ((81 / 16 : ℝ) * (r ^ (-2 : ℝ)) ^ 2)) := h1
      _ = ((16 / 15 : ℝ) * (81 / 16 : ℝ)) * (M ^ 2 * (r ^ (-2 : ℝ)) ^ 2) := by ring
      _ ≤ 9 * (M ^ 2 * (r ^ (-2 : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right h15 hnn
      _ = (3 * M * r ^ (-2 : ℝ)) ^ 2 := by ring
  nlinarith [sq_nonneg (3 * M * r ^ (-2 : ℝ) - ‖ck n a r k0‖),
    norm_nonneg (ck n a r k0),
    show (0 : ℝ) ≤ 3 * M * r ^ (-2 : ℝ) by positivity]

/- Part 4: Helper bounds for radial integrals and measurability -/

private lemma norm_one_add_sq (z : ℂ) : ‖(1 : ℂ) + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  ring

private lemma finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    ∑ i ∈ s, u i * v i ≤ Real.sqrt (∑ i ∈ s, (u i) ^ 2) * Real.sqrt (∑ i ∈ s, (v i) ^ 2) := by
  have hsq : (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, (u i) ^ 2) * (∑ i ∈ s, (v i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s u v
  have h1 : 0 ≤ ∑ i ∈ s, (u i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h3 : 0 ≤ ∑ i ∈ s, u i * v i := Finset.sum_nonneg (fun i hi => mul_nonneg (hu i hi) (hv i hi))
  rw [← Real.sqrt_mul h1]
  exact Real.le_sqrt_of_sq_le hsq

private lemma three_rpow_inv_le {n : ℕ} (hn : 28 ≤ n) :
    (3 : ℝ) ^ (1 / (n : ℝ)) ≤ 3 / 2 := by
  have h1 : (3 : ℝ) ^ (1 / (n : ℝ)) ≤ (3 : ℝ) ^ (1 / 3 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n))
  have h2 : (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hpow : ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [sq_nonneg ((3 : ℝ) ^ (1 / 3 : ℝ) - 3 / 2),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (1 / 3 : ℝ)]
  exact le_trans h1 h2

private lemma aemeasurable_W {n : ℕ} (hn : 0 < n) {a : ℕ → ℂ}
    (hs : Summable (fun j : ℕ => ‖a j‖ ^ 2 * wt n j)) (ν : Fin (2 * n)) :
    AEMeasurable (fun r : ℝ => W n a r ν) (volume.restrict (Set.Ioi (3 : ℝ))) := by
  refine aemeasurable_of_tendsto_metrizable_ae (u := Filter.atTop)
    (f := fun N r => ∑ j ∈ Finset.range N, term n a r ν j) ?_ ?_
  · intro N
    refine ContinuousOn.aemeasurable ?_ measurableSet_Ioi
    refine continuousOn_finsetSum _ (fun j _ => ?_)
    unfold term
    refine (continuousOn_const.mul ?_).mul continuousOn_const
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    exact ContinuousOn.rpow_const continuousOn_id (fun r hr => Or.inl (by
      simp only [Set.mem_Ioi] at hr ⊢; linarith))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (summable_term hn hr hs ν).hasSum.tendsto_sum_nat

private lemma radial_piece1_le {n : ℕ} (hn : 28 ≤ n) {τ : ℝ} (hτ0 : 0 < τ) :
    (12 * (4 * τ * Real.sqrt ((n : ℝ) / Real.pi))) *
      ((3 : ℝ) ^ (1 / (n : ℝ) - 2) / (2 - 1 / (n : ℝ))) ≤ (n : ℝ) ^ 2 * τ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn28 : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h3inv : (3 : ℝ) ^ (1 / (n : ℝ)) ≤ 3 / 2 := three_rpow_inv_le hn
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdenom : (1 : ℝ) ≤ 2 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
    linarith
  have hnum : (3 : ℝ) ^ (1 / (n : ℝ) - 2) ≤ 1 / 6 := by
    have h32 : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), h32]
    linarith
  have hdiv : (3 : ℝ) ^ (1 / (n : ℝ) - 2) / (2 - 1 / (n : ℝ)) ≤ 1 / 6 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hM0_le : Real.sqrt ((n : ℝ) / Real.pi) ≤ (n : ℝ) := by
    have h1 : (n : ℝ) / Real.pi ≤ (n : ℝ) ^ 2 := by
      have : (n : ℝ) / Real.pi ≤ (n : ℝ) := div_le_self (le_of_lt hn_pos) (by linarith)
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨le_of_lt hn_pos, h1⟩
  have hfac : 0 ≤ 12 * (4 * τ * Real.sqrt ((n : ℝ) / Real.pi)) := by positivity
  calc (12 * (4 * τ * Real.sqrt ((n : ℝ) / Real.pi))) *
        ((3 : ℝ) ^ (1 / (n : ℝ) - 2) / (2 - 1 / (n : ℝ)))
      ≤ (12 * (4 * τ * Real.sqrt ((n : ℝ) / Real.pi))) * (1 / 6) :=
        mul_le_mul_of_nonneg_left hdiv hfac
    _ = 8 * τ * Real.sqrt ((n : ℝ) / Real.pi) := by ring
    _ ≤ 8 * τ * (n : ℝ) := by gcongr
    _ ≤ (n : ℝ) ^ 2 * τ := by
        have h8 : 8 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith

private lemma radial_piece2_le {n : ℕ} (hn : 28 ≤ n) {τ : ℝ} (hτ0 : 0 < τ) :
    ((64 / 15 : ℝ) * (4 * τ * Real.sqrt ((n : ℝ) / Real.pi)) *
      Real.sqrt ((n : ℝ) / Real.pi) * (3 / 2 : ℝ) ^ ((4 : ℝ) / (n : ℝ))) *
      (((n : ℝ) / 3) * (3 : ℝ) ^ (-(3 / (n : ℝ)))) ≤ 3 * (n : ℝ) ^ 2 * τ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h3inv : (3 : ℝ) ^ (1 / (n : ℝ)) ≤ 3 / 2 := three_rpow_inv_le hn
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hrpow_prod :
      (3 / 2 : ℝ) ^ ((4 : ℝ) / (n : ℝ)) * (3 : ℝ) ^ (-(3 / (n : ℝ))) ≤ 3 / 2 := by
    rw [Real.div_rpow (by norm_num) (by norm_num), div_mul_eq_mul_div,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      show (4 : ℝ) / (n : ℝ) + -(3 / (n : ℝ)) = 1 / (n : ℝ) by ring]
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / (n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsq : Real.sqrt ((n : ℝ) / Real.pi) * Real.sqrt ((n : ℝ) / Real.pi) = (n : ℝ) / Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hrew :
      ((64 / 15 : ℝ) * (4 * τ * Real.sqrt ((n : ℝ) / Real.pi)) *
        Real.sqrt ((n : ℝ) / Real.pi) * (3 / 2 : ℝ) ^ ((4 : ℝ) / (n : ℝ))) *
        (((n : ℝ) / 3) * (3 : ℝ) ^ (-(3 / (n : ℝ)))) =
      ((256 / 45 : ℝ) * ((n : ℝ) ^ 2 * τ / Real.pi)) *
        ((3 / 2 : ℝ) ^ ((4 : ℝ) / (n : ℝ)) * (3 : ℝ) ^ (-(3 / (n : ℝ)))) := by
    have h1 :
        (64 / 15 : ℝ) * (4 * τ * Real.sqrt ((n : ℝ) / Real.pi)) *
          Real.sqrt ((n : ℝ) / Real.pi) =
        (256 / 15 : ℝ) * τ * (Real.sqrt ((n : ℝ) / Real.pi) * Real.sqrt ((n : ℝ) / Real.pi)) := by
      ring
    rw [h1, hsq]; ring
  rw [hrew]
  have hfac_nn : 0 ≤ (256 / 45 : ℝ) * ((n : ℝ) ^ 2 * τ / Real.pi) := by positivity
  have hdiv_pi : (n : ℝ) ^ 2 * τ / Real.pi ≤ (n : ℝ) ^ 2 * τ / 3 := by
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hpi3)
  calc ((256 / 45 : ℝ) * ((n : ℝ) ^ 2 * τ / Real.pi)) *
          ((3 / 2 : ℝ) ^ ((4 : ℝ) / (n : ℝ)) * (3 : ℝ) ^ (-(3 / (n : ℝ))))
      ≤ ((256 / 45 : ℝ) * ((n : ℝ) ^ 2 * τ / Real.pi)) * (3 / 2) :=
        mul_le_mul_of_nonneg_left hrpow_prod hfac_nn
    _ = (128 / 15 : ℝ) * ((n : ℝ) ^ 2 * τ / Real.pi) := by ring
    _ ≤ (128 / 15 : ℝ) * ((n : ℝ) ^ 2 * τ / 3) := by
        exact mul_le_mul_of_nonneg_left hdiv_pi (by norm_num)
    _ ≤ 3 * (n : ℝ) ^ 2 * τ := by
        have : 0 ≤ (n : ℝ) ^ 2 * τ := by positivity
        nlinarith

/- Part 5: Main theorem -/

theorem H2_proof :
    ∀ n : ℕ, 28 ≤ n → ∀ (τ : ℝ) (h : ℕ → ℂ → ℂ),
      0 < τ → τ ≤ 1 / (128 * (n : ℝ) ^ 2) →
      (∀ j : ℕ, DifferentiableOn ℂ (h (j + 2)) (Metric.ball (0 : ℂ) (2 / 5))) →
      (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3),
        Summable (fun j : ℕ =>
          ‖h (j + 2) β‖ ^ 2 * (3 / 2 : ℝ) ^ (-((2 * ((j + 2 : ℕ) : ℝ)) / (n : ℝ)))) ∧
        (∑' j : ℕ,
          ‖h (j + 2) β‖ ^ 2 * (3 / 2 : ℝ) ^ (-((2 * ((j + 2 : ℕ) : ℝ)) / (n : ℝ)))) ≤
          (n : ℝ) / Real.pi) →
      let T : ℂ → ℝ → ℝ := fun β r =>
        (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
          ∑ ν : Fin (2 * n),
            ‖(1 : ℂ) + ∑' j : ℕ,
              h (j + 2) β *
                ((r ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                Complex.exp (-Complex.I *
                  ((((j + 2 : ℕ) : ℝ) * Real.pi * ((ν : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ))‖ ^ 2
      ∫ r in Set.Ioi (3 : ℝ), (T (Complex.I * (τ : ℂ)) r - T 0 r) ≤
        4 * (n : ℝ) ^ 2 * τ := by
  intro n hn τ h hτ0 hτ_le hdiff henergy T
  have hn0 : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hn28 : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hτ12 : τ ≤ 1 / 12 := by
    have h128 : (12 : ℝ) ≤ 128 * (n : ℝ) ^ 2 := by nlinarith
    exact le_trans hτ_le (one_div_le_one_div_of_le (by norm_num) h128)
  set a1 : ℕ → ℂ := fun j => h (j + 2) (Complex.I * (τ : ℂ))
  set a0 : ℕ → ℂ := fun j => h (j + 2) 0
  set d : ℕ → ℂ := fun j => a1 j - a0 j
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 3) := by
    simp [Metric.mem_closedBall]
  have hτ_mem : Complex.I * (τ : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 3) := by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0]
    linarith
  obtain ⟨hs1, hE1⟩ := henergy (Complex.I * (τ : ℂ)) hτ_mem
  obtain ⟨hs0, hE0⟩ := henergy 0 h0_mem
  obtain ⟨hsd, hEd⟩ := diff_energy_bound hτ0 hτ12 hdiff henergy
  set M0 : ℝ := Real.sqrt ((n : ℝ) / Real.pi)
  set Md : ℝ := 4 * τ * M0
  have hM0_nn : 0 ≤ M0 := Real.sqrt_nonneg _
  have hMd_nn : 0 ≤ Md := by positivity
  have hM0_sq : M0 ^ 2 = (n : ℝ) / Real.pi := Real.sq_sqrt (by positivity)
  have hMd_sq : Md ^ 2 = (4 * τ) ^ 2 * ((n : ℝ) / Real.pi) := by
    dsimp [Md]; rw [mul_pow, hM0_sq]
  have hE1' : ∑' j : ℕ, ‖a1 j‖ ^ 2 * wt n j ≤ M0 ^ 2 := by rw [hM0_sq]; exact hE1
  have hE0' : ∑' j : ℕ, ‖a0 j‖ ^ 2 * wt n j ≤ M0 ^ 2 := by rw [hM0_sq]; exact hE0
  have hEd' : ∑' j : ℕ, ‖d j‖ ^ 2 * wt n j ≤ Md ^ 2 := by rw [hMd_sq]; exact hEd
  set C1 : ℝ := 12 * Md
  set C2 : ℝ := (64 / 15 : ℝ) * Md * M0 * (3 / 2 : ℝ) ^ ((4 : ℝ) / (n : ℝ))
  set dom : ℝ → ℝ := fun r =>
    C1 * r ^ (1 / (n : ℝ) - 3) + C2 * r ^ (-1 - 3 / (n : ℝ))
  have hpt : ∀ r ∈ Set.Ioi (3 : ℝ), |T (Complex.I * (τ : ℂ)) r - T 0 r| ≤ dom r := by
    intro r hr
    simp only [Set.mem_Ioi] at hr
    have hr0 : 0 < r := by linarith
    have hWsub : ∀ ν : Fin (2 * n), W n a1 r ν - W n a0 r ν = W n d r ν := by
      intro ν
      unfold W
      rw [← Summable.tsum_sub (summable_term hn0 hr hs1 ν) (summable_term hn0 hr hs0 ν)]
      congr 1; ext j; unfold term; dsimp [d]; ring
    have hTdiff :
        T (Complex.I * (τ : ℂ)) r - T 0 r =
          (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) * (∑ ν : Fin (2 * n), 2 * (W n d r ν).re) +
          (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            (∑ ν : Fin (2 * n), (‖W n a1 r ν‖ ^ 2 - ‖W n a0 r ν‖ ^ 2)) := by
      dsimp only [T]
      change (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) * (∑ ν : Fin (2 * n), ‖(1 : ℂ) + W n a1 r ν‖ ^ 2) -
          (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) * (∑ ν : Fin (2 * n), ‖(1 : ℂ) + W n a0 r ν‖ ^ 2) = _
      simp_rw [norm_one_add_sq]
      rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro ν _
      have hre : (W n d r ν).re = (W n a1 r ν).re - (W n a0 r ν).re := by
        rw [← hWsub ν, Complex.sub_re]
      linarith
    have hlin :
        |(r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) * (∑ ν : Fin (2 * n), 2 * (W n d r ν).re)| ≤
          C1 * r ^ (1 / (n : ℝ) - 3) := by
      have hsum_re :
          (∑ ν : Fin (2 * n), 2 * (W n d r ν).re) =
            2 * ((2 * n : ℂ) * ck n d r ⟨2 * n - 2, by omega⟩).re := by
        rw [← Finset.mul_sum, ← Complex.re_sum, sum_W_eq_linear hn2 hr hsd]
      rw [hsum_re, abs_mul, abs_of_pos (by positivity : 0 < r ^ (1 / (n : ℝ) - 1) / (n : ℝ))]
      have hre_le :
          |((2 * n : ℂ) * ck n d r ⟨2 * n - 2, by omega⟩).re| ≤
            (2 * n : ℝ) * (3 * Md * r ^ (-2 : ℝ)) := by
        calc |((2 * n : ℂ) * ck n d r ⟨2 * n - 2, by omega⟩).re|
            ≤ ‖(2 * n : ℂ) * ck n d r ⟨2 * n - 2, by omega⟩‖ := Complex.abs_re_le_norm _
          _ = (2 * n : ℝ) * ‖ck n d r ⟨2 * n - 2, by omega⟩‖ := by
              rw [norm_mul, show (2 * n : ℂ) = ((2 * n : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          _ ≤ (2 * n : ℝ) * (3 * Md * r ^ (-2 : ℝ)) := by
              gcongr; exact ck_last_norm_le hn2 hr hMd_nn hsd hEd'
      have hexp : r ^ (1 / (n : ℝ) - 1) * r ^ (-2 : ℝ) = r ^ (1 / (n : ℝ) - 3) := by
        rw [← Real.rpow_add hr0]; congr 1; ring
      have h2 : |2 * ((2 * n : ℂ) * ck n d r ⟨2 * n - 2, by omega⟩).re| ≤
          2 * ((2 * n : ℝ) * (3 * Md * r ^ (-2 : ℝ))) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left hre_le (by norm_num)
      calc (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
              |2 * ((2 * n : ℂ) * ck n d r ⟨2 * n - 2, by omega⟩).re|
          ≤ (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
              (2 * ((2 * n : ℝ) * (3 * Md * r ^ (-2 : ℝ)))) := by
            gcongr
        _ = 12 * Md * (r ^ (1 / (n : ℝ) - 1) * r ^ (-2 : ℝ)) := by
            field_simp; ring
        _ = C1 * r ^ (1 / (n : ℝ) - 3) := by rw [hexp]
    have hquad :
        |(r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            (∑ ν : Fin (2 * n), (‖W n a1 r ν‖ ^ 2 - ‖W n a0 r ν‖ ^ 2))| ≤
          C2 * r ^ (-1 - 3 / (n : ℝ)) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < r ^ (1 / (n : ℝ) - 1) / (n : ℝ))]
      have hsum_abs :
          |∑ ν : Fin (2 * n), (‖W n a1 r ν‖ ^ 2 - ‖W n a0 r ν‖ ^ 2)| ≤
            ∑ ν : Fin (2 * n), ‖W n d r ν‖ * ‖W n a1 r ν‖ +
            ∑ ν : Fin (2 * n), ‖W n d r ν‖ * ‖W n a0 r ν‖ := by
        rw [← Finset.sum_add_distrib]
        calc |∑ ν : Fin (2 * n), (‖W n a1 r ν‖ ^ 2 - ‖W n a0 r ν‖ ^ 2)|
            ≤ ∑ ν : Fin (2 * n), |‖W n a1 r ν‖ ^ 2 - ‖W n a0 r ν‖ ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ ν : Fin (2 * n), (‖W n d r ν‖ * ‖W n a1 r ν‖ + ‖W n d r ν‖ * ‖W n a0 r ν‖) := by
              apply Finset.sum_le_sum
              intro ν _
              have hfac : ‖W n a1 r ν‖ ^ 2 - ‖W n a0 r ν‖ ^ 2 =
                  (‖W n a1 r ν‖ - ‖W n a0 r ν‖) * (‖W n a1 r ν‖ + ‖W n a0 r ν‖) := by ring
              rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
              have htri : |‖W n a1 r ν‖ - ‖W n a0 r ν‖| ≤ ‖W n d r ν‖ := by
                rw [← hWsub ν]; exact abs_norm_sub_norm_le _ _
              nlinarith [norm_nonneg (W n a1 r ν), norm_nonneg (W n a0 r ν)]
      have hb1 := sum_norm_sq_W_le hn0 hr hs1 hE1'
      have hb0 := sum_norm_sq_W_le hn0 hr hs0 hE0'
      have hbd := sum_norm_sq_W_le hn0 hr hsd hEd'
      set K : ℝ := (2 * n : ℝ) * (16 / 15 : ℝ) * ((3 / 2 : ℝ) / r) ^ ((4 : ℝ) / (n : ℝ))
      have hK_nn : 0 ≤ K := by positivity
      have hcs1 :
          ∑ ν : Fin (2 * n), ‖W n d r ν‖ * ‖W n a1 r ν‖ ≤ K * Md * M0 := by
        calc ∑ ν : Fin (2 * n), ‖W n d r ν‖ * ‖W n a1 r ν‖
            ≤ Real.sqrt (∑ ν : Fin (2 * n), ‖W n d r ν‖ ^ 2) *
                Real.sqrt (∑ ν : Fin (2 * n), ‖W n a1 r ν‖ ^ 2) :=
              finset_cauchy_schwarz _ _ _ (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
          _ ≤ Real.sqrt (K * Md ^ 2) * Real.sqrt (K * M0 ^ 2) := by gcongr
          _ = (Real.sqrt K * Md) * (Real.sqrt K * M0) := by
              rw [Real.sqrt_mul hK_nn, Real.sqrt_mul hK_nn,
                Real.sqrt_sq hMd_nn, Real.sqrt_sq hM0_nn]
          _ = (Real.sqrt K) ^ 2 * Md * M0 := by ring
          _ = K * Md * M0 := by rw [Real.sq_sqrt hK_nn]
      have hcs0 :
          ∑ ν : Fin (2 * n), ‖W n d r ν‖ * ‖W n a0 r ν‖ ≤ K * Md * M0 := by
        calc ∑ ν : Fin (2 * n), ‖W n d r ν‖ * ‖W n a0 r ν‖
            ≤ Real.sqrt (∑ ν : Fin (2 * n), ‖W n d r ν‖ ^ 2) *
                Real.sqrt (∑ ν : Fin (2 * n), ‖W n a0 r ν‖ ^ 2) :=
              finset_cauchy_schwarz _ _ _ (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
          _ ≤ Real.sqrt (K * Md ^ 2) * Real.sqrt (K * M0 ^ 2) := by gcongr
          _ = (Real.sqrt K * Md) * (Real.sqrt K * M0) := by
              rw [Real.sqrt_mul hK_nn, Real.sqrt_mul hK_nn,
                Real.sqrt_sq hMd_nn, Real.sqrt_sq hM0_nn]
          _ = (Real.sqrt K) ^ 2 * Md * M0 := by ring
          _ = K * Md * M0 := by rw [Real.sq_sqrt hK_nn]
      have hrpow_q :
          r ^ (1 / (n : ℝ) - 1) * ((3 / 2 : ℝ) / r) ^ ((4 : ℝ) / (n : ℝ)) =
            (3 / 2 : ℝ) ^ ((4 : ℝ) / (n : ℝ)) * r ^ (-1 - 3 / (n : ℝ)) := by
        rw [Real.div_rpow (by norm_num) (le_of_lt hr0), mul_div_assoc',
          div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hr0)]
        calc r ^ (1 / (n : ℝ) - 1) * (3 / 2 : ℝ) ^ ((4 : ℝ) / (n : ℝ)) * r ^ (-((4 : ℝ) / (n : ℝ)))
            = (3 / 2 : ℝ) ^ ((4 : ℝ) / (n : ℝ)) *
                (r ^ (1 / (n : ℝ) - 1) * r ^ (-((4 : ℝ) / (n : ℝ)))) := by ring
          _ = (3 / 2 : ℝ) ^ ((4 : ℝ) / (n : ℝ)) * r ^ (-1 - 3 / (n : ℝ)) := by
              rw [← Real.rpow_add hr0]; congr 2; ring
      calc (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
              |∑ ν : Fin (2 * n), (‖W n a1 r ν‖ ^ 2 - ‖W n a0 r ν‖ ^ 2)|
          ≤ (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) * (K * Md * M0 + K * Md * M0) := by
            gcongr; exact le_trans hsum_abs (add_le_add hcs1 hcs0)
        _ = (64 / 15 : ℝ) * Md * M0 *
              (r ^ (1 / (n : ℝ) - 1) * ((3 / 2 : ℝ) / r) ^ ((4 : ℝ) / (n : ℝ))) := by
            dsimp [K]; field_simp; ring
        _ = C2 * r ^ (-1 - 3 / (n : ℝ)) := by rw [hrpow_q]; dsimp [C2]; ring
    rw [hTdiff]
    exact le_trans (abs_add_le _ _) (add_le_add hlin hquad)
  have hexp1_lt : 1 / (n : ℝ) - 3 < -1 := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
    linarith
  have hexp2_lt : -1 - 3 / (n : ℝ) < -1 := by
    have : (0 : ℝ) < 3 / (n : ℝ) := by positivity
    linarith
  have hint_r1 : IntegrableOn (fun r : ℝ => r ^ (1 / (n : ℝ) - 3)) (Set.Ioi (3 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hexp1_lt (by norm_num)
  have hint_r2 : IntegrableOn (fun r : ℝ => r ^ (-1 - 3 / (n : ℝ))) (Set.Ioi (3 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hexp2_lt (by norm_num)
  have hint_dom : IntegrableOn dom (Set.Ioi (3 : ℝ)) :=
    (hint_r1.const_mul C1).add (hint_r2.const_mul C2)
  have haesm_T : ∀ (a : ℕ → ℂ), Summable (fun j => ‖a j‖ ^ 2 * wt n j) →
      AEStronglyMeasurable
        (fun r : ℝ => (r ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
          ∑ ν : Fin (2 * n), ‖(1 : ℂ) + W n a r ν‖ ^ 2)
        (volume.restrict (Set.Ioi (3 : ℝ))) := by
    intro a hsa
    have hm1 : AEMeasurable (fun r : ℝ => r ^ (1 / (n : ℝ) - 1) / (n : ℝ))
        (volume.restrict (Set.Ioi (3 : ℝ))) := by
      refine ContinuousOn.aemeasurable ?_ measurableSet_Ioi
      exact (ContinuousOn.rpow_const continuousOn_id (fun r hr => Or.inl (by
        simp only [Set.mem_Ioi, id_eq] at hr ⊢; linarith))).div_const _
    have hm2 : AEMeasurable (fun r : ℝ => ∑ ν : Fin (2 * n), ‖(1 : ℂ) + W n a r ν‖ ^ 2)
        (volume.restrict (Set.Ioi (3 : ℝ))) := by
      refine Finset.aemeasurable_fun_sum _ (fun ν _ => ?_)
      exact (((aemeasurable_const.add (aemeasurable_W hn0 hsa ν)).norm).pow_const 2)
    exact (hm1.mul hm2).aestronglyMeasurable
  have hint_diff : IntegrableOn (fun r : ℝ => T (Complex.I * (τ : ℂ)) r - T 0 r) (Set.Ioi (3 : ℝ)) := by
    refine hint_dom.mono' ((haesm_T a1 hs1).sub (haesm_T a0 hs0)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs]
    exact hpt r hr
  have hint_le :
      (∫ r in Set.Ioi (3 : ℝ), (T (Complex.I * (τ : ℂ)) r - T 0 r)) ≤
        ∫ r in Set.Ioi (3 : ℝ), dom r := by
    refine setIntegral_mono_on hint_diff hint_dom measurableSet_Ioi ?_
    intro r hr
    exact le_trans (le_abs_self _) (hpt r hr)
  have hval_r1 :
      (∫ r in Set.Ioi (3 : ℝ), r ^ (1 / (n : ℝ) - 3)) =
        (3 : ℝ) ^ (1 / (n : ℝ) - 2) / (2 - 1 / (n : ℝ)) := by
    rw [integral_Ioi_rpow_of_lt hexp1_lt (by norm_num)]
    have h1 : 1 / (n : ℝ) - 3 + 1 = 1 / (n : ℝ) - 2 := by ring
    rw [h1, neg_div, ← div_neg, show -(1 / (n : ℝ) - 2) = 2 - 1 / (n : ℝ) by ring]
  have hval_r2 :
      (∫ r in Set.Ioi (3 : ℝ), r ^ (-1 - 3 / (n : ℝ))) =
        ((n : ℝ) / 3) * (3 : ℝ) ^ (-(3 / (n : ℝ))) := by
    rw [integral_Ioi_rpow_of_lt hexp2_lt (by norm_num)]
    have h1 : -1 - 3 / (n : ℝ) + 1 = -(3 / (n : ℝ)) := by ring
    rw [h1]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp
  have hdom_eval :
      (∫ r in Set.Ioi (3 : ℝ), dom r) =
        C1 * ((3 : ℝ) ^ (1 / (n : ℝ) - 2) / (2 - 1 / (n : ℝ))) +
        C2 * (((n : ℝ) / 3) * (3 : ℝ) ^ (-(3 / (n : ℝ)))) := by
    dsimp only [dom]
    rw [integral_add (hint_r1.const_mul C1) (hint_r2.const_mul C2),
      integral_const_mul, integral_const_mul, hval_r1, hval_r2]
  have hp1 := radial_piece1_le hn hτ0
  have hp2 := radial_piece2_le hn hτ0
  dsimp only [C1, C2, Md, M0] at hdom_eval
  linarith [hint_le, hdom_eval, hp1, hp2]

end H2Proof

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 :=
  H2Proof.H2_proof
