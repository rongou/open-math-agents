import OMAStatements.S_mo_384371
import Mathlib

-- Problem: mo-384371
-- Upstream: https://mathoverflow.net/questions/384371
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


namespace OMA.Aux_mo_384371

open Real Set MeasureTheory OMA.S_mo_384371

private theorem side_cosh (r : ℝ) (hr : 0 ≤ r) : side (cosh r - 1) = sinh r := by
  unfold side
  rw [show 1 + (cosh r - 1) = cosh r by ring, ← sinh_sq, sqrt_sq (sinh_nonneg_iff.mpr hr)]

private theorem radial_deriv (r : ℝ) :
    HasDerivAt (fun x => cosh x - 1) (sinh r) r :=
  (hasDerivAt_cosh r).sub_const 1

private theorem radial_bij :
    BijOn (fun r : ℝ => cosh r - 1) (Ioi 0) (Ioi 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    exact sub_pos.mpr (one_lt_cosh.mpr (ne_of_gt hr))
  · intro x hx y hy he
    exact cosh_injOn (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy)
      (by linarith [show cosh x - 1 = cosh y - 1 from he])
  · intro t ht
    have h : 1 < t + 1 := by linarith [show 0 < t from ht]
    exact ⟨arcosh (t + 1), arcosh_pos h, by change cosh (arcosh (t + 1)) - 1 = t; rw [cosh_arcosh h.le]; ring⟩

private theorem radial_substitution (g : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), g t) =
      ∫ r in Ioi (0 : ℝ), sinh r * g (cosh r - 1) := by
  calc
    (∫ t in Ioi (0 : ℝ), g t) =
        ∫ t in (fun r : ℝ => cosh r - 1) '' Ioi 0, g t := by rw [radial_bij.image_eq]
    _ = ∫ r in Ioi (0 : ℝ), |sinh r| • g (cosh r - 1) :=
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun r _ => (radial_deriv r).hasDerivWithinAt) radial_bij.injOn g
    _ = ∫ r in Ioi (0 : ℝ), sinh r * g (cosh r - 1) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change |sinh r| • g (cosh r - 1) = sinh r * g (cosh r - 1)
      rw [abs_of_nonneg (sinh_nonneg_iff.mpr (le_of_lt hr)), smul_eq_mul]

private noncomputable def radialMeasure : Measure ℝ := volume.restrict (Ioi 0)

private noncomputable def angularMeasure : Measure ℝ := volume.restrict (Ioc 0 (2 * π))

private instance : IsFiniteMeasure angularMeasure := by
  unfold angularMeasure
  infer_instance

private instance : SFinite radialMeasure := by
  unfold radialMeasure
  infer_instance

private noncomputable def profile (v t : ℝ) := (1 / (2 * π * v)) * exp (-(1 / v) * t)

private theorem profile_positive {v : ℝ} (hv : 0 < v) (t : ℝ) : 0 < profile v t := by
  unfold profile
  positivity

private theorem integral_fst_area (h : ℝ → ℝ) :
    (∫ z : Polar, h z.1 ∂area) = (2 * π) * ∫ t, h t ∂radialMeasure := by
  change (∫ z : Polar, h z.1 ∂radialMeasure.prod angularMeasure) = _
  rw [integral_fun_fst]
  simp [angularMeasure, Measure.real, Real.volume_Ioc, Real.pi_pos.le]

private theorem radial_integrals {v : ℝ} (hv : 0 < v) :
    (∫ t, profile v t ∂radialMeasure) = 1 / (2 * π) ∧
    (∫ t, t * profile v t ∂radialMeasure) = v / (2 * π) := by
  have hexp : (∫ t, exp (-(1 / v) * t) ∂radialMeasure) = v := by
    change (∫ t in Ioi (0 : ℝ), exp (-(1 / v) * t)) = v
    rw [integral_exp_mul_Ioi (neg_neg_of_pos (one_div_pos.mpr hv))]
    simp
  have hmoment : (∫ t, t * exp (-(1 / v) * t) ∂radialMeasure) = v ^ 2 := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) (one_div_pos.mpr hv)
    simpa [radialMeasure, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Gamma_two, neg_mul]
      using h
  constructor
  · unfold profile
    rw [integral_const_mul, hexp]
    field_simp [Real.pi_ne_zero, hv.ne']
  · calc
      (∫ t, t * profile v t ∂radialMeasure) =
          ∫ t, (1 / (2 * π * v)) * (t * exp (-(1 / v) * t)) ∂radialMeasure := by
        congr 1
        funext t
        unfold profile
        ring
      _ = v / (2 * π) := by
        rw [integral_const_mul, hmoment]
        field_simp [Real.pi_ne_zero, hv.ne']

private theorem gibbs_integrals {v : ℝ} (hv : 0 < v) :
    Integrable (gibbs v) area ∧ (∫ z, gibbs v z ∂area) = 1 ∧
    Integrable (fun z => z.1 * gibbs v z) area ∧
    (∫ z, z.1 * gibbs v z ∂area) = v := by
  obtain ⟨hmass, hmoment⟩ := radial_integrals hv
  have hmass' : (∫ z, gibbs v z ∂area) = 1 := by
    change (∫ z : Polar, profile v z.1 ∂area) = 1
    rw [integral_fst_area, hmass]
    field_simp [Real.pi_ne_zero]
  have hmoment' : (∫ z, z.1 * gibbs v z ∂area) = v := by
    change (∫ z : Polar, (fun t => t * profile v t) z.1 ∂area) = v
    rw [integral_fst_area (fun t => t * profile v t), hmoment]
    field_simp [Real.pi_ne_zero]
  exact ⟨.of_integral_ne_zero (hmass'.trans_ne one_ne_zero), hmass',
    .of_integral_ne_zero (hmoment'.trans_ne hv.ne'), hmoment'⟩

private theorem angular_integral (a : ℝ) :
    (∫ θ, cos (θ - a) ∂angularMeasure) = 0 := by
  have hb : (0 : ℝ) ≤ 2 * π := by positivity
  change (∫ θ in Ioc 0 (2 * π), cos (θ - a)) = 0
  rw [← intervalIntegral.integral_of_le hb]
  have hc : Continuous (fun θ : ℝ => cos (θ - a)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => by simpa using (hasDerivAt_sin (θ - a)).comp θ ((hasDerivAt_id θ).sub_const a))
    (hc.intervalIntegrable _ _)]
  change sin (2 * π - a) - sin (0 - a) = 0
  rw [show 2 * π - a = (0 - a) + 2 * π by ring, sin_add_two_pi, sub_self]

private theorem side_profile_integrable {v : ℝ} (hv : 0 < v) :
    Integrable (fun t => side t * profile v t) radialMeasure := by
  obtain ⟨hmass, hmoment⟩ := radial_integrals hv
  have h₀ : Integrable (profile v) radialMeasure :=
    .of_integral_ne_zero (hmass.trans_ne (by positivity))
  have h₁ : Integrable (fun t => t * profile v t) radialMeasure :=
    .of_integral_ne_zero (hmoment.trans_ne (by positivity))
  have hc : Continuous (fun t => side t * profile v t) := by
    unfold side profile
    fun_prop
  refine (h₀.add h₁).mono_nonneg hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => mul_nonneg (sqrt_nonneg _) (profile_positive hv t).le) ?_
  have ht : ∀ᵐ t ∂radialMeasure, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  filter_upwards [ht] with t ht
  have hside : side t ≤ 1 + t := by
    unfold side
    exact (sqrt_le_left (by linarith [show 0 < t from ht])).mpr (by linarith)
  change side t * profile v t ≤ profile v t + t * profile v t
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right hside (profile_positive hv t).le

private theorem gibbs_loss {v : ℝ} (hv : 0 < v) (s a : ℝ) :
    Integrable (fun z => loss s a z * gibbs v z) area ∧
    (∫ z, loss s a z * gibbs v z ∂area) = (1 + s) * v + s := by
  obtain ⟨hg, hmass, hzg, hmoment⟩ := gibbs_integrals hv
  have hc : Continuous (fun θ : ℝ => cos (θ - a)) := by fun_prop
  have hcos : Integrable (fun θ : ℝ => cos (θ - a)) angularMeasure := by
    exact hc.integrableOn_Ioc
  let cross : Polar → ℝ := fun z => (side z.1 * profile v z.1) * cos (z.2 - a)
  have hicross : Integrable cross area := (side_profile_integrable hv).mul_prod hcos
  have hcross : (∫ z, cross z ∂area) = 0 := by
    calc
      (∫ z, cross z ∂area) =
          (∫ t, side t * profile v t ∂radialMeasure) *
            (∫ θ, cos (θ - a) ∂angularMeasure) :=
        integral_prod_mul (fun t => side t * profile v t) (fun θ => cos (θ - a))
      _ = 0 := by rw [angular_integral, mul_zero]
  have hsplit : (fun z => loss s a z * gibbs v z) =
      fun z => ((1 + s) * (z.1 * gibbs v z) + s * gibbs v z) - side s * cross z := by
    funext z
    unfold loss cross gibbs profile
    ring
  rw [hsplit]
  refine ⟨((hzg.const_mul _).add (hg.const_mul _)).sub (hicross.const_mul _), ?_⟩
  calc
    _ = (∫ z, (1 + s) * (z.1 * gibbs v z) + s * gibbs v z ∂area) -
          (∫ z, side s * cross z ∂area) :=
      integral_sub ((hzg.const_mul (1 + s)).add (hg.const_mul s)) (hicross.const_mul (side s))
    _ = ((∫ z, (1 + s) * (z.1 * gibbs v z) ∂area) + (∫ z, s * gibbs v z ∂area)) -
          (∫ z, side s * cross z ∂area) := by
      congr 1
      exact integral_add (hzg.const_mul (1 + s)) (hg.const_mul s)
    _ = (1 + s) * v + s := by
      simp [integral_const_mul, hmoment, hmass, hcross]

private theorem log_gibbs {v : ℝ} (hv : 0 < v) (z : Polar) :
    log (gibbs v z) = -log (2 * π * v) - (1 / v) * z.1 := by
  unfold gibbs
  rw [log_mul (by positivity) (exp_ne_zero _), log_exp, one_div, log_inv, neg_mul]
  ring

private noncomputable def affineEntropy (v : ℝ) (f : Polar → ℝ) (z : Polar) : ℝ :=
  log (2 * π * v) * f z + (1 / v) * (z.1 * f z)

private theorem affine_eq {v : ℝ} (hv : 0 < v) (f : Polar → ℝ) (z : Polar) :
    affineEntropy v f z = -(f z * log (gibbs v z)) := by
  rw [log_gibbs hv]
  unfold affineEntropy
  ring

private theorem affine_integral {v : ℝ} (hv : 0 < v) {f : Polar → ℝ}
    (hf : Integrable f area) (h₀ : (∫ z, f z ∂area) = 1)
    (hzf : Integrable (fun z => z.1 * f z) area)
    (h₁ : (∫ z, z.1 * f z ∂area) = v) :
    Integrable (affineEntropy v f) area ∧
    (∫ z, affineEntropy v f z ∂area) = 1 + log (2 * π * v) := by
  refine ⟨(hf.const_mul _).add (hzf.const_mul _), ?_⟩
  calc
    (∫ z, affineEntropy v f z ∂area) =
        (∫ z, log (2 * π * v) * f z ∂area) + (∫ z, (1 / v) * (z.1 * f z) ∂area) :=
      integral_add (hf.const_mul _) (hzf.const_mul _)
    _ = 1 + log (2 * π * v) := by
      rw [integral_const_mul, integral_const_mul, h₀, h₁]
      field_simp [hv.ne']
      ring

private theorem entropy_pointwise {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    -(x * log x) ≤ -(x * log y) + (y - x) ∧
    (-(x * log x) = -(x * log y) + (y - x) ↔ x = y) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hstrict : -(x * log x) < -(x * log y) + (y - x) := by
    rcases hx.eq_or_lt with rfl | hx'
    · simpa using hy
    have hne : y / x ≠ 1 := by
      intro he
      apply hxy
      simpa only [one_mul] using ((div_eq_iff hx'.ne').mp he).symm
    have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hy hx') hne) hx'
    rw [log_div hy.ne' hx'.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hx'.ne', mul_one] at h
    linarith
  exact ⟨hstrict.le, iff_of_false hstrict.ne hxy⟩

private theorem gibbs_entropy {v : ℝ} (hv : 0 < v) :
    Integrable (info (gibbs v)) area ∧
    (∫ z, info (gibbs v) z ∂area) = 1 + log (2 * π * v) := by
  obtain ⟨hg, h₀, hzg, h₁⟩ := gibbs_integrals hv
  have heq : affineEntropy v (gibbs v) = info (gibbs v) :=
    funext (affine_eq hv (gibbs v))
  simpa only [heq] using affine_integral hv hg h₀ hzg h₁

private theorem entropy_bound {v : ℝ} (hv : 0 < v) (f : Polar → ℝ)
    (hf : admissible v f) :
    Integrable (fun z => max (info f z) 0) area ∧
    (Integrable (info f) area →
      (∫ z, info f z ∂area) ≤ 1 + log (2 * π * v) ∧
      ((∫ z, info f z ∂area) = 1 + log (2 * π * v) ↔ f =ᵐ[area] gibbs v)) := by
  obtain ⟨hnonneg, hfi, hm, hzfi, hmoment, _⟩ := hf
  obtain ⟨hg, hgm, _, _⟩ := gibbs_integrals hv
  obtain ⟨ha, hai⟩ := affine_integral hv hfi hm hzfi hmoment
  let bound : Polar → ℝ := affineEntropy v f + (gibbs v - f)
  have hbound : Integrable bound area := ha.add (hg.sub hfi)
  have hboundIntegral : (∫ z, bound z ∂area) = 1 + log (2 * π * v) := by
    calc
      _ = (∫ z, affineEntropy v f z ∂area) + (∫ z, (gibbs v - f) z ∂area) :=
        integral_add ha (hg.sub hfi)
      _ = _ := by
        change (∫ z, affineEntropy v f z ∂area) + (∫ z, gibbs v z - f z ∂area) = _
        rw [integral_sub hg hfi, hai, hgm, hm, sub_self, add_zero]
  have hpoint : ∀ᵐ z ∂area, info f z ≤ bound z ∧ (info f z = bound z ↔ f z = gibbs v z) := by
    filter_upwards [hnonneg] with z hz
    have hpos : 0 < gibbs v z := profile_positive hv z.1
    change -(f z * log (f z)) ≤ affineEntropy v f z + (gibbs v z - f z) ∧
      (-(f z * log (f z)) = affineEntropy v f z + (gibbs v z - f z) ↔ f z = gibbs v z)
    rw [affine_eq hv]
    exact entropy_pointwise hz hpos
  have hinfo : AEMeasurable (info f) area :=
    (hfi.aemeasurable.mul (Real.measurable_log.comp_aemeasurable hfi.aemeasurable)).neg
  constructor
  · refine hbound.mono (hinfo.max aemeasurable_const).aestronglyMeasurable ?_
    filter_upwards [hpoint] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (hz.1.trans (le_abs_self _)) (abs_nonneg _)
  · intro hi
    have hle : info f ≤ᵐ[area] bound := hpoint.mono fun _ hz => hz.1
    refine ⟨(integral_mono_ae hi hbound hle).trans_eq hboundIntegral, ?_⟩
    constructor
    · intro he
      have hgap : 0 ≤ᵐ[area] bound - info f := hle.mono fun _ hz => sub_nonneg.mpr hz
      have hzero : (∫ z, (bound - info f) z ∂area) = 0 := by
        change (∫ z, bound z - info f z ∂area) = 0
        rw [integral_sub hbound hi, hboundIntegral, he, sub_self]
      have heq := (integral_eq_zero_iff_of_nonneg_ae hgap (hbound.sub hi)).mp hzero
      filter_upwards [hpoint, heq] with z hz hze
      exact hz.2.mp (sub_eq_zero.mp hze).symm
    · intro he
      have he' : info f =ᵐ[area] info (gibbs v) :=
        he.mono fun z hz => by simp only [info, hz]
      exact (integral_congr_ae he').trans (gibbs_entropy hv).2

end OMA.Aux_mo_384371

theorem OMA.solution : type_of% @OMA.S_mo_384371.main := by
  open Real Set MeasureTheory OMA.S_mo_384371 OMA.Aux_mo_384371 in
  refine ⟨fun r hr => ⟨side_cosh r hr, radial_deriv r⟩, radial_bij, radial_substitution,
    ?_, ?_, ?_⟩
  · intro r u hr hu θ a
    unfold loss
    simp only [side_cosh r hr, side_cosh u hu]
    ring
  · intro a z
    have hs : side 0 = 0 := by norm_num [side]
    unfold loss
    simp [hs]
  · intro v hv
    obtain ⟨hi, hmass, hzi, hmoment⟩ := gibbs_integrals hv
    obtain ⟨he, hei⟩ := gibbs_entropy hv
    have hstrict : ∀ s : ℝ, 0 < s → ∀ a : ℝ,
        v < ∫ z, loss s a z * gibbs v z ∂area := by
      intro s hs a
      rw [(gibbs_loss hv s a).2]
      nlinarith [mul_pos hs hv]
    have ha : admissible v (gibbs v) := by
      exact ⟨Filter.Eventually.of_forall fun z => (profile_positive hv z.1).le,
        hi, hmass, hzi, hmoment, fun s hs a => ⟨(gibbs_loss hv s a).1, (hstrict s hs a).le⟩⟩
    exact ⟨ha, hstrict, he, hei, fun f => entropy_bound hv f⟩
