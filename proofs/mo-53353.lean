import OMAStatements.S_mo_53353
import Mathlib

namespace OMA.P_mo_53353

open MeasureTheory Filter Topology Set

noncomputable def F (t : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), (Real.sin x / x) * Real.exp (-t * x)

lemma abs_sin_div_le_one (x : ℝ) : |Real.sin x / x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [abs_div, div_le_one (abs_pos.mpr hx)]
    exact Real.abs_sin_le_abs

lemma integrable_damped_sinc {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => (Real.sin x / x) * Real.exp (-t * x)) (Ioi 0) volume := by
  refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -t < 0) 0) ?_ ?_
  · exact ((Real.measurable_sin.div measurable_id).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |Real.sin x / x| * Real.exp (-t * x)
        ≤ 1 * Real.exp (-t * x) := by gcongr; exact abs_sin_div_le_one x
      _ = Real.exp (-t * x) := one_mul _

lemma integral_exp_sin {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), -(Real.sin x * Real.exp (-t * x)) = -(1 / (t ^ 2 + 1)) := by
  let g : ℝ → ℝ := fun x => (t * Real.sin x + Real.cos x) * Real.exp (-t * x) / (t ^ 2 + 1)
  have hden : t ^ 2 + 1 ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (-(Real.sin x * Real.exp (-t * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun x => t * Real.sin x + Real.cos x) (t * Real.cos x - Real.sin x) x := by
      have := ((Real.hasDerivAt_sin x).const_mul t).add (Real.hasDerivAt_cos x)
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => Real.exp (-t * x)) (-t * Real.exp (-t * x)) x := by
      have := ((hasDerivAt_id x).const_mul (-t)).exp
      exact this.congr_deriv (by dsimp; ring)
    refine ((h1.mul h2).div_const (t ^ 2 + 1)).congr_deriv ?_
    field_simp [hden]
    ring
  have hcont : ContinuousOn g (Ici 0) := by
    refine Continuous.continuousOn ?_
    exact (((continuous_const.mul Real.continuous_sin).add Real.continuous_cos).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div_const _
  have hint : IntegrableOn (fun x : ℝ => -(Real.sin x * Real.exp (-t * x))) (Ioi 0) volume := by
    refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -t < 0) 0) ?_ ?_
    · exact (Real.continuous_sin.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).neg.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |Real.sin x| * Real.exp (-t * x)
          ≤ 1 * Real.exp (-t * x) := by gcongr; exact Real.abs_sin_le_one x
        _ = Real.exp (-t * x) := one_mul _
  have htend : Tendsto g atTop (nhds 0) := by
    have hbound : ∀ x : ℝ, ‖g x‖ ≤ (t + 1) / (t ^ 2 + 1) * Real.exp (-t * x) := by
      intro x
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 2 + 1),
        abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsc : |t * Real.sin x + Real.cos x| ≤ t + 1 := by
        calc |t * Real.sin x + Real.cos x|
            ≤ |t * Real.sin x| + |Real.cos x| := abs_add_le _ _
          _ = t * |Real.sin x| + |Real.cos x| := by rw [abs_mul, abs_of_pos ht]
          _ ≤ t * 1 + 1 := by gcongr; exact Real.abs_sin_le_one x; exact Real.abs_cos_le_one x
          _ = t + 1 := by ring
      calc |t * Real.sin x + Real.cos x| * Real.exp (-t * x) / (t ^ 2 + 1)
          ≤ (t + 1) * Real.exp (-t * x) / (t ^ 2 + 1) := by gcongr
        _ = (t + 1) / (t ^ 2 + 1) * Real.exp (-t * x) := by ring
    have hexp : Tendsto (fun x : ℝ => (t + 1) / (t ^ 2 + 1) * Real.exp (-t * x)) atTop (nhds 0) := by
      have hneg : Tendsto (fun x : ℝ => -t * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith : -t < 0) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul ((t + 1) / (t ^ 2 + 1))
    exact squeeze_zero_norm hbound hexp
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hcont 0 (by simp)) hderiv hint htend
  rw [hftc]
  simp [g]

lemma hasDerivAt_F {t : ℝ} (ht : 0 < t) : HasDerivAt F (-(1 / (t ^ 2 + 1))) t := by
  have hball : Metric.ball t (t / 2) ∈ nhds t := Metric.ball_mem_nhds t (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun s x => (Real.sin x / x) * Real.exp (-s * x))
    (F' := fun s x => -(Real.sin x * Real.exp (-s * x)))
    (bound := fun x => Real.exp (-(t / 2) * x))
    (s := Metric.ball t (t / 2))
    (x₀ := t)
    hball
    (by
      filter_upwards [hball] with s hs
      have hs0 : 0 < s := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        linarith
      exact (integrable_damped_sinc hs0).aestronglyMeasurable)
    (integrable_damped_sinc ht)
    (by
      exact (Real.continuous_sin.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).neg.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      have hs_ge : t / 2 < s := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        linarith
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |Real.sin x| * Real.exp (-s * x)
          ≤ 1 * Real.exp (-s * x) := by gcongr; exact Real.abs_sin_le_one x
        _ = Real.exp (-s * x) := one_mul _
        _ ≤ Real.exp (-(t / 2) * x) := by
            apply Real.exp_le_exp.mpr
            have hx0 : 0 < x := hx
            nlinarith)
    (integrableOn_exp_mul_Ioi (by linarith : -(t / 2) < 0) 0)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      have hxne : x ≠ 0 := ne_of_gt hx
      have h1 : HasDerivAt (fun s => -s * x) (-x) s := by
        simpa using (hasDerivAt_id s).neg.mul_const x
      have h2 := (h1.exp).const_mul (Real.sin x / x)
      refine h2.congr_deriv ?_
      field_simp [hxne])
  rw [integral_exp_sin ht] at h
  exact h.2

lemma tendsto_F_atTop : Tendsto F atTop (nhds 0) := by
  have hbound : ∀ᶠ t : ℝ in atTop, ‖F t‖ ≤ 1 / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, F]
    calc |∫ x in Ioi (0 : ℝ), (Real.sin x / x) * Real.exp (-t * x)|
        ≤ ∫ x in Ioi (0 : ℝ), |(Real.sin x / x) * Real.exp (-t * x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-t * x) := by
          refine setIntegral_mono_on ?_ (integrableOn_exp_mul_Ioi (by linarith) 0) measurableSet_Ioi ?_
          · exact (integrable_damped_sinc ht).abs
          · intro x _
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            calc |Real.sin x / x| * Real.exp (-t * x)
                ≤ 1 * Real.exp (-t * x) := by gcongr; exact abs_sin_div_le_one x
              _ = Real.exp (-t * x) := one_mul _
      _ = 1 / t := by
          rw [integral_exp_mul_Ioi (by linarith : -t < 0) 0]
          simp [div_neg]
          ring
  exact squeeze_zero_norm' hbound (tendsto_const_nhds.div_atTop tendsto_id)

lemma F_eq (t : ℝ) (ht : 0 < t) : F t = Real.pi / 2 - Real.arctan t := by
  let H : ℝ → ℝ := fun s => F s - (Real.pi / 2 - Real.arctan s)
  have hH_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt H 0 s := by
    intro s hs
    have h1 := hasDerivAt_F hs
    have h2 : HasDerivAt (fun s => Real.pi / 2 - Real.arctan s) (-(1 / (s ^ 2 + 1))) s := by
      have := (hasDerivAt_const s (Real.pi / 2)).sub (Real.hasDerivAt_arctan s)
      exact this.congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hH_const : ∀ s ∈ Ioi (0 : ℝ), H s = H t := by
    intro s hs
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hH_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hH_deriv x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioi.uniqueDiffWithinAt hx)]
        ext; simp)
      hs ht
  have hH_tend : Tendsto H atTop (nhds 0) := by
    have hG : Tendsto (fun s => Real.pi / 2 - Real.arctan s) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := Real.pi / 2)).sub
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
    simpa using tendsto_F_atTop.sub hG
  have hH_const_tend : Tendsto H atTop (nhds (H t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (hH_const s hs).symm
  have hHt : H t = 0 := tendsto_nhds_unique hH_const_tend hH_tend
  linarith [show H t = F t - (Real.pi / 2 - Real.arctan t) from rfl]

end OMA.P_mo_53353

theorem OMA.solution : type_of% @OMA.S_mo_53353.main := by
  refine ⟨OMA.P_mo_53353.F_eq, ?_⟩
  have hcont : Filter.Tendsto (fun t : ℝ => Real.pi / 2 - Real.arctan t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
    have h : Filter.Tendsto (fun t : ℝ => Real.pi / 2 - Real.arctan t)
        (nhds 0) (nhds (Real.pi / 2 - Real.arctan 0)) :=
      (continuous_const.sub Real.continuous_arctan).continuousAt.tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (OMA.P_mo_53353.F_eq t ht).symm
