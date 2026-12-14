import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R3
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R3.H2 := by
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R3.H2
  intro L m hL hm
  -- local factorisation L z = (z - 1) ^ m • g z with g analytic and nonvanishing at 1
  obtain ⟨g, hg_an, hg1, hLg⟩ := (meromorphicOrderAt_eq_int_iff hL).1 hm
  -- the sample points tend to 1 inside the punctured neighbourhood
  have hr : Tendsto (fun n : ℕ => ((1/2 : ℝ)^n : ℝ)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz1 : Tendsto (fun n : ℕ => (1 : ℂ) + (((1/2 : ℝ)^n : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (((1/2 : ℝ)^n : ℝ) : ℂ)) atTop (𝓝 ((0:ℝ):ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp hr
    have h2 := (tendsto_const_nhds (x := (1:ℂ))).add h1
    simpa using h2
  have hz : Tendsto (fun n : ℕ => (1 : ℂ) + (((1/2 : ℝ)^n : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hz1, Eventually.of_forall fun n => ?_⟩
    simp
  have hLn := hz.eventually hLg
  -- the analytic factor: its log-norm converges, so divided by n it tends to 0
  have hnorm_ne : ‖g 1‖ ≠ 0 := norm_ne_zero_iff.2 hg1
  have hgn : Tendsto (fun n : ℕ => ‖g (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖) atTop (𝓝 ‖g 1‖) :=
    (hg_an.continuousAt.norm.tendsto).comp hz1
  have hlog : Tendsto (fun n : ℕ => Real.log ‖g (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖) atTop
      (𝓝 (Real.log ‖g 1‖)) :=
    (Real.continuousAt_log hnorm_ne).tendsto.comp hgn
  have hdiv : Tendsto (fun n : ℕ => Real.log ‖g (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖ / (n : ℝ)) atTop
      (𝓝 0) :=
    hlog.div_atTop tendsto_natCast_atTop_atTop
  have hgne : ∀ᶠ n : ℕ in atTop, ‖g (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖ ≠ 0 :=
    hgn.eventually_ne hnorm_ne
  have hsum := (tendsto_const_nhds (x := -(m:ℝ) * Real.log 2)).add hdiv
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hLn, hgne, eventually_gt_atTop 0] with n hn hgn0 hnpos
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hnpos.ne'
  have hpos : (0:ℝ) < (1/2 : ℝ)^n := by positivity
  have h2 : Real.log (1/2) = - Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hn]
  simp only [add_sub_cancel_left, smul_eq_mul, norm_mul, norm_zpow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hpos]
  rw [Real.log_mul (zpow_ne_zero _ hpos.ne') hgn0, Real.log_zpow, Real.log_pow, h2]
  field_simp
