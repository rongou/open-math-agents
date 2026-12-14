import OMAStatements.S_mo_273178
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-
Crux (Forster, Lectures on Riemann Surfaces, Corollary 25.11).
For every universe u and every Hausdorff, second-countable, connected
charted space X : Type u over ℂ with IsManifold 𝓘(ℂ, ℂ) 1 X and with
noncompact Set.univ, let ι : Type u, U : ι → Set X, and a : ι → X → ℂ.
Assume each U i is open and every x : X lies in some U i. Assume that
a i is real C∞ on U i for every i and that, for every i j : ι and
x : X with x ∈ U i and x ∈ U j, dbar (a i) x = dbar (a j) x.
Then there exists g : X → ℂ which is real C∞ and such that for every
i : ι and x : X with x ∈ U i, dbar g x = dbar (a i) x.
Here dbar f x is A (Complex.I) - Complex.I * A 1, where A is the real
Fréchet derivative of f ∘ (chartAt ℂ x).symm at chartAt ℂ x x.
-/

section

open Set Filter Topology
open scoped Manifold BigOperators unitInterval

universe u

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]



section Analytic

open scoped ContDiff

noncomputable def planarDbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1

section PlanarCauchyTransform

open Complex MeasureTheory Metric
open scoped Real ENNReal Convolution Interval

theorem cauchyKernel_locallyIntegrable :
    LocallyIntegrable (fun z : ℂ => z⁻¹) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  have hball : IntegrableOn (fun z : ℂ => z⁻¹) (ball 0 R) := by
    rw [← integrable_indicator_iff measurableSet_ball]
    refine ⟨(measurable_id.inv.indicator measurableSet_ball).aestronglyMeasurable, ?_⟩
    change (∫⁻ z : ℂ, ‖(ball (0 : ℂ) R).indicator (fun w : ℂ => w⁻¹) z‖ₑ) < ⊤
    rw [← Complex.lintegral_comp_polarCoord_symm]
    have he : EqOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
        ‖(ball (0 : ℂ) R).indicator (fun w : ℂ => w⁻¹) (Complex.polarCoord.symm p)‖ₑ)
        (fun p => (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π).indicator (fun _ => (1 : ℝ≥0∞)) p)
        polarCoord.target := by
      intro p hp
      have hr : 0 < p.1 := hp.1
      have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R ↔ p.1 < R := by
        simp [Metric.mem_ball, dist_zero_right, abs_of_pos hr]
      dsimp only
      by_cases h : p.1 < R
      · rw [indicator_of_mem (hmem.mpr h),
          indicator_of_mem (show p ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-π) π from ⟨⟨hr, h⟩, hp.2⟩)]
        rw [smul_eq_mul, ← ofReal_norm]
        rw [norm_inv, norm_polarCoord_symm, abs_of_pos hr, ← ENNReal.ofReal_mul hr.le,
          mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
      · rw [indicator_of_notMem (hmem.not.mpr h), indicator_of_notMem
          (show p ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-π) π from fun hp' => h hp'.1.2)]
        simp
    have hE : (∫⁻ p : ℝ × ℝ in polarCoord.target,
        ENNReal.ofReal p.1 • ‖(ball (0 : ℂ) R).indicator (fun w : ℂ => w⁻¹)
          (Complex.polarCoord.symm p)‖ₑ) = ∫⁻ p : ℝ × ℝ in polarCoord.target,
          (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π).indicator (fun _ => (1 : ℝ≥0∞)) p :=
      setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) he
    rw [hE]
    calc
      _ ≤ ∫⁻ p : ℝ × ℝ, (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π).indicator (fun _ => (1 : ℝ≥0∞)) p :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ < ⊤ := by
        rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), lintegral_const,
          Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, one_mul]
        exact ENNReal.mul_lt_top (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo])
  exact hball.mono_set hKR

noncomputable def cauchyTransform (f : ℂ → ℂ) : ℂ → ℂ :=
  (fun z : ℂ => z⁻¹) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f

theorem cauchyTransform_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcf : HasCompactSupport f) : ContDiff ℝ ∞ (cauchyTransform f) :=
  hcf.contDiff_convolution_right _ cauchyKernel_locallyIntegrable hf

theorem planarDbar_cauchyTransform_eq_integral {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (hcf : HasCompactSupport f) (z : ℂ) :
    planarDbar (cauchyTransform f) z = ∫ w : ℂ, w⁻¹ * planarDbar f (z - w) := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  have h := hcf.hasFDerivAt_convolution_right L cauchyKernel_locallyIntegrable hf z
  have hi := (hcf.fderiv ℝ).convolutionExists_right (L.precompR ℂ)
    cauchyKernel_locallyIntegrable (hf.continuous_fderiv one_ne_zero) z
  have he (v : ℂ) : fderiv ℝ (cauchyTransform f) z v =
      ∫ w : ℂ, w⁻¹ * fderiv ℝ f (z - w) v := by
    rw [show fderiv ℝ (cauchyTransform f) z = _ from h.fderiv]
    exact ContinuousLinearMap.integral_apply hi v
  rw [planarDbar, he, he, ← integral_const_mul]
  rw [← integral_sub]
  · apply integral_congr_ae
    filter_upwards with w
    simp only [planarDbar]
    ring
  · exact (ContinuousLinearMap.apply ℝ ℂ Complex.I).integrable_comp hi
  · exact ((ContinuousLinearMap.apply ℝ ℂ 1).integrable_comp hi).const_mul Complex.I

noncomputable def unitAngle (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem unitAngle_continuous : Continuous unitAngle := by
  unfold unitAngle
  fun_prop

theorem unitAngle_deriv (t : ℝ) : HasDerivAt unitAngle (unitAngle t * Complex.I) t := by
  have he : circleMap 0 1 = unitAngle := by
    funext θ
    simp [circleMap, unitAngle]
  simpa only [he] using hasDerivAt_circleMap 0 1 t

theorem unitAngle_norm (t : ℝ) : ‖unitAngle t‖ = 1 := by
  simp [unitAngle, Complex.norm_exp]

theorem unitAngle_polar (r t : ℝ) : Complex.polarCoord.symm (r, t) = r • unitAngle t := by
  simp [unitAngle, Complex.exp_mul_I, Complex.real_smul, mul_add]

theorem rotate_planarDbar (A : ℂ →L[ℝ] ℂ) (t : ℝ) :
    (unitAngle t)⁻¹ * (A Complex.I - Complex.I * A 1) = A (unitAngle t * Complex.I) - Complex.I * A (unitAngle t) := by
  have h₁ : unitAngle t = Real.cos t • (1 : ℂ) + Real.sin t • Complex.I := by
    simp [unitAngle, Complex.exp_mul_I, Complex.real_smul]
  have h₂ : unitAngle t * Complex.I = (-Real.sin t) • (1 : ℂ) + Real.cos t • Complex.I := by
    rw [h₁]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have h₃ : (unitAngle t)⁻¹ = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    rw [unitAngle, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I]
    simp
    ring
  rw [h₃, h₂, h₁]
  simp only [map_add, map_smul]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  linear_combination (Real.sin t : ℂ) * A 1 * Complex.I_sq

theorem planarDbar_integral_cauchyKernel {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 f) (hcf : HasCompactSupport f) (z : ℂ) :
    (∫ w : ℂ, w⁻¹ * planarDbar f (z - w)) = (-(2 * π : ℝ) * Complex.I) * f z := by
  let A := fderiv ℝ f
  have hA : Continuous A := hf.continuous_fderiv one_ne_zero
  have hd (x : ℂ) : HasFDerivAt f (A x) x :=
    (hf.differentiable one_ne_zero x).hasFDerivAt
  obtain ⟨R, hR, hsupport⟩ := hcf.isCompact.isBounded.subset_ball_lt 0 z
  have hznot (r : ℝ) (hr : R ≤ r) (t : ℝ) : z - r • unitAngle t ∉ tsupport f := by
    intro h
    have hdist := Metric.mem_ball.mp (hsupport h)
    rw [dist_eq_norm, show z - r • unitAngle t - z = -(r • unitAngle t) by abel,
      norm_neg, norm_smul, unitAngle_norm, Real.norm_of_nonneg (hR.le.trans hr), mul_one] at hdist
    exact (not_lt_of_ge hr) hdist
  let q (r t : ℝ) := z - r • unitAngle t
  let H (p : ℝ × ℝ) := (unitAngle p.2)⁻¹ * planarDbar f (q p.1 p.2)
  have hq : Continuous (fun p : ℝ × ℝ => q p.1 p.2) :=
    continuous_const.sub (continuous_fst.smul (unitAngle_continuous.comp continuous_snd))
  have hH : Continuous H :=
    (unitAngle_continuous.comp continuous_snd).inv₀ (by simpa [unitAngle] using fun _ => Complex.exp_ne_zero _) |>.mul
      (((hA.comp hq).clm_apply continuous_const).sub
        (continuous_const.mul ((hA.comp hq).clm_apply continuous_const)))
  have hpolar :
      (∫ w : ℂ, w⁻¹ * planarDbar f (z - w)) = ∫ p in Ioo (0 : ℝ) R ×ˢ Ioo (-π) π, H p := by
    rw [← Complex.integral_comp_polarCoord_symm]
    calc
      _ = ∫ p in polarCoord.target, H p := by
        apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        intro p hp
        have hr : 0 < p.1 := hp.1
        change p.1 • ((Complex.polarCoord.symm (p.1, p.2))⁻¹ *
          planarDbar f (z - Complex.polarCoord.symm (p.1, p.2))) = H p
        rw [unitAngle_polar]
        change (p.1 : ℂ) * (((p.1 : ℂ) * unitAngle p.2)⁻¹ *
          planarDbar f (q p.1 p.2)) = H p
        dsimp only [H]
        rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hr.ne'), one_mul]
      _ = _ := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (measurableSet_Ioi.prod measurableSet_Ioo) ?_ ?_
        · intro p hp
          exact ⟨hp.1.1, hp.2⟩
        · intro p hp
          have hr : R ≤ p.1 := le_of_not_gt fun h => hp.2 ⟨⟨hp.1.1, h⟩, hp.1.2⟩
          have hzero : fderiv ℝ f (q p.1 p.2) = 0 :=
            fderiv_of_notMem_tsupport ℝ (hznot p.1 hr p.2)
          simp [H, planarDbar, hzero]
  have hangular (r : ℝ) (hr : 0 < r) :
      (∫ t in Ioo (-π) π, H (r, t)) =
        ∫ t in Ioo (-π) π, Complex.I * A (q r t) (-unitAngle t) := by
    let T (t : ℝ) := A (q r t) (unitAngle t * Complex.I)
    let Q (t : ℝ) := Complex.I * A (q r t) (-unitAngle t)
    have hqr : Continuous (q r) :=
      continuous_const.sub (continuous_const_smul r |>.comp unitAngle_continuous)
    have hct : Continuous T := (hA.comp hqr).clm_apply
      (unitAngle_continuous.mul (continuous_const (y := Complex.I)))
    have hcq : Continuous Q := (continuous_const (y := Complex.I)).mul
      ((hA.comp hqr).clm_apply unitAngle_continuous.neg)
    have hderiv (t : ℝ) : HasDerivAt (fun t => f (q r t)) ((-r) • T t) t := by
      have hq' : HasDerivAt (q r) (-(r • (unitAngle t * Complex.I))) t :=
        ((unitAngle_deriv t).const_smul r).const_sub z
      have he : A (q r t) (-(r • (unitAngle t * Complex.I))) = (-r) • T t := by
        simp only [T, neg_smul, map_neg, map_smul]
      exact ((hd (q r t)).comp_hasDerivAt t hq').congr_deriv he
    have hends : q r π = q r (-π) := by
      simp [q, unitAngle, Complex.exp_pi_mul_I, Complex.exp_neg_pi_mul_I, neg_mul]
    have horder : -π ≤ π := by linarith [Real.pi_pos]
    have hzero : (∫ t in Ioo (-π) π, T t) = 0 := by
      have hFTC : (∫ t in (-π)..π, (-r) • T t) = f (q r π) - f (q r (-π)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) ((hct.const_smul (-r)).intervalIntegrable _ _)
      rw [intervalIntegral.integral_smul, hends, sub_self] at hFTC
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le horder]
      exact (smul_eq_zero.mp hFTC).resolve_left (neg_ne_zero.mpr hr.ne')
    calc
      _ = ∫ t in Ioo (-π) π, T t + Q t := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        change (unitAngle t)⁻¹ * (A (q r t) Complex.I - Complex.I * A (q r t) 1) = T t + Q t
        rw [rotate_planarDbar]
        simp [T, Q, sub_eq_add_neg]
      _ = _ := by
        rw [integral_add (hct.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (hcq.integrableOn_Icc.mono_set Ioo_subset_Icc_self), hzero, zero_add]
  let J (p : ℝ × ℝ) := Complex.I * A (q p.1 p.2) (-unitAngle p.2)
  have hJ : Continuous J := continuous_const.mul ((hA.comp hq).clm_apply
    (unitAngle_continuous.comp continuous_snd).neg)
  have hbox (G : ℝ × ℝ → ℂ) (hG : Continuous G) :
      Integrable G ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  calc
    _ = ∫ p in Ioo (0 : ℝ) R ×ˢ Ioo (-π) π, H p := hpolar
    _ = ∫ r in Ioo (0 : ℝ) R, ∫ t in Ioo (-π) π, H (r, t) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ (hbox H hH)]
    _ = ∫ r in Ioo (0 : ℝ) R, ∫ t in Ioo (-π) π, J (r, t) :=
      setIntegral_congr_fun measurableSet_Ioo fun r hr => hangular r hr.1
    _ = ∫ t in Ioo (-π) π, ∫ r in Ioo (0 : ℝ) R, J (r, t) := by
      rw [← integral_prod _ (hbox J hJ), integral_prod_symm _ (hbox J hJ)]
    _ = ∫ t in Ioo (-π) π, -(Complex.I * f z) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have hderiv (r : ℝ) : HasDerivAt (fun r => f (q r t)) (A (q r t) (-unitAngle t)) r := by
        have hs : HasDerivAt (fun s : ℝ => s • unitAngle t) (unitAngle t) r := by
          simpa using (hasDerivAt_id' r).smul_const (unitAngle t)
        exact (hd (q r t)).comp_hasDerivAt r (hs.const_sub z)
      have hqt : Continuous (fun r => q r t) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have hc : Continuous (fun r => A (q r t) (-unitAngle t)) :=
        (hA.comp hqt).clm_apply continuous_const
      change (∫ r in Ioo (0 : ℝ) R, Complex.I * A (q r t) (-unitAngle t)) = _
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hR.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r) (hc.intervalIntegrable _ _),
        show f (q R t) = 0 from Function.notMem_support.mp
          (fun h => hznot R le_rfl t (subset_tsupport _ h))]
      simp [q]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_const]
      simp [Complex.real_smul]
      ring

theorem planarDbar_solve {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ ∀ z, planarDbar u z = f z := by
  let c : ℂ := -(2 * π : ℝ) * Complex.I
  have hc : c ≠ 0 := by
    dsimp [c]
    push_cast
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))) I_ne_zero
  refine ⟨fun z => c⁻¹ * cauchyTransform f z,
    contDiff_const.mul (cauchyTransform_contDiff hf hcf), fun z => ?_⟩
  have hg := (cauchyTransform_contDiff hf hcf).differentiable (by simp) z
  have hd := (hg.hasFDerivAt.const_mul c⁻¹).fderiv
  have he := planarDbar_cauchyTransform_eq_integral (f := f) (hf.of_le (by simp)) hcf z
  rw [planarDbar_integral_cauchyKernel (hf.of_le (by simp)) hcf] at he
  change planarDbar (fun z => c⁻¹ * cauchyTransform f z) z = _
  rw [planarDbar, hd]
  simp only [smul_apply, smul_eq_mul]
  calc
    _ = c⁻¹ * planarDbar (cauchyTransform f) z := by unfold planarDbar; ring
    _ = f z := by rw [he]; exact inv_mul_cancel_left₀ hc _

end PlanarCauchyTransform

theorem realSmoothManifold [IsManifold 𝓘(ℂ, ℂ) 1 X] :
    IsManifold 𝓘(ℝ, ℂ) ∞ X := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (contDiffGroupoid 1 𝓘(ℂ, ℂ)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have hc := h.1
  simp only [contDiffPregroupoid, mfld_simps] at hc ⊢
  have ho := (e.symm.trans e').open_source
  exact (((hc.differentiableOn one_ne_zero).analyticOnNhd ho).restrictScalars (𝕜 := ℝ)).contDiffOn
    ho.uniqueDiffOn

theorem holomorphic_realSmoothAt [IsManifold 𝓘(ℂ, ℂ) 1 X] {f : X → ℂ} {s : Set X}
    (hs : IsOpen s) (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f s)
    {x : X} (hx : x ∈ s) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f x := by
  let e := chartAt ℂ x
  let V := e.target ∩ e.symm ⁻¹' s
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hs
  have hxe : e x ∈ V := ⟨e.map_source (mem_chart_source ℂ x), by simpa [e] using hx⟩
  have hd : DifferentiableOn ℂ (f ∘ e.symm) V := by
    intro z hz
    have hz' := (hf _ hz.2).mdifferentiableAt (hs.mem_nhds hz.2)
    have hn := e.symm.map_source hz.1
    have hh := (mdifferentiableAt_iff_source_of_mem_source («I» := 𝓘(ℂ, ℂ))
      (I' := 𝓘(ℂ, ℂ)) (x := x) hn).mp hz'
    have hh' : DifferentiableAt ℂ (f ∘ e.symm) (e (e.symm z)) := by
      simpa only [mfld_simps, mdifferentiableWithinAt_univ, mdifferentiableAt_iff_differentiableAt] using hh
    rw [e.right_inv hz.1] at hh'
    exact hh'.differentiableWithinAt
  have hr := ((hd.analyticOnNhd hV (e x) hxe).restrictScalars (𝕜 := ℝ)).contDiffAt (n := ∞)
  refine (contMDiffAt_iff («I» := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))).mpr ⟨?_, ?_⟩
  · exact ((hf x hx).mdifferentiableAt (hs.mem_nhds hx)).continuousAt
  · simpa only [mfld_simps, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_def, id] using hr.contDiffWithinAt

theorem realDifferentiable_chart {f : X → ℂ} {x : X}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :
    DifferentiableAt ℝ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  simpa only [mfld_simps, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_def, id,
    differentiableWithinAt_univ] using ((mdifferentiableAt_iff f x).mp hf).2

noncomputable def dbar (f : X → ℂ) (x : X) : ℂ :=
  planarDbar (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

theorem dbar_sub {f g : X → ℂ} {x : X}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x) :
    dbar (f - g) x = dbar f x - dbar g x := by
  have he : (f - g) ∘ (chartAt ℂ x).symm =
      (f ∘ (chartAt ℂ x).symm) - (g ∘ (chartAt ℂ x).symm) := rfl
  simp only [dbar, planarDbar, he, fderiv_sub (realDifferentiable_chart hf) (realDifferentiable_chart hg),
    ContinuousLinearMap.sub_apply]
  ring

theorem cr_operator_mul (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A (Complex.I * w) - Complex.I * A w =
      (starRingEnd ℂ) w * (A Complex.I - Complex.I * A 1) := by
  have hw : w.re • (1 : ℂ) + w.im • Complex.I = w := by
    apply Complex.ext <;> simp
  have hIw : Complex.I * w = -w.im • (1 : ℂ) + w.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hA : A w = w.re • A 1 + w.im • A Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add, hw]
  have hc : (starRingEnd ℂ) w = (w.re : ℂ) + (w.im : ℂ) * (-Complex.I) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hIw, hA, hc, map_add, map_smul, map_smul]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  linear_combination -(w.im : ℂ) * A 1 * Complex.I_sq

theorem cr_coordinate_change {f h : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (h z)) (hh : DifferentiableAt ℂ h z) :
    planarDbar (f ∘ h) z = (starRingEnd ℂ) (deriv h z) * planarDbar f (h z) := by
  let A := fderiv ℝ f (h z)
  let B := fderiv ℂ h z
  have hhR := hh.hasFDerivAt.restrictScalars (𝕜 := ℝ)
  have hfR : HasFDerivAt f A (h z) := hf.hasFDerivAt
  rw [planarDbar, (hfR.comp z hhR).fderiv]
  have hBi : B Complex.I = Complex.I * B 1 := by
    simpa using B.map_smul Complex.I (1 : ℂ)
  change A (B Complex.I) - Complex.I * A (B 1) = _
  rw [hBi, cr_operator_mul]
  rfl

theorem dbar_eq_chart [IsManifold 𝓘(ℂ, ℂ) 1 X]
    {f : X → ℂ} {x y : X} (hxy : x ∈ (chartAt ℂ y).source)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :
    dbar f x =
      (starRingEnd ℂ) (deriv ((chartAt ℂ y) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) *
        planarDbar (f ∘ (chartAt ℂ y).symm) (chartAt ℂ y x) := by
  let : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  let e := chartAt ℂ x
  let c := chartAt ℂ y
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have het : e x ∈ e.target := e.map_source hx
  have hcenter : e.symm (e x) = x := e.left_inv hx
  have hcoord : DifferentiableAt ℂ (c ∘ e.symm) (e x) := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    apply MDifferentiableAt.comp (e x) _ (mdifferentiableAt_atlas_symm
      (ChartedSpace.chart_mem_atlas x) het)
    rw [hcenter]
    exact mdifferentiableAt_atlas (ChartedSpace.chart_mem_atlas y) hxy
  have hfcoord : DifferentiableAt ℝ (f ∘ c.symm) ((c ∘ e.symm) (e x)) := by
    rw [Function.comp_apply, hcenter]
    have hm := (mdifferentiableAt_iff_source_of_mem_source («I» := 𝓘(ℝ, ℂ))
      (I' := 𝓘(ℝ, ℂ)) (x := y) hxy).mp hf
    simpa only [mfld_simps, mdifferentiableWithinAt_univ, mdifferentiableAt_iff_differentiableAt] using hm
  have hagree : (f ∘ c.symm) ∘ (c ∘ e.symm) =ᶠ[𝓝 (e x)] f ∘ e.symm := by
    have ht := e.continuousAt_symm het
    filter_upwards [ht.eventually (show c.source ∈ 𝓝 (e.symm (e x)) by
      rw [hcenter]; exact c.open_source.mem_nhds hxy)] with z hz
    simp only [Function.comp_apply, c.left_inv hz]
  change planarDbar (f ∘ e.symm) (e x) = _
  rw [planarDbar, ← hagree.fderiv_eq, ← planarDbar, cr_coordinate_change hfcoord hcoord]
  rw [Function.comp_apply, hcenter]

theorem rdifferentiable_iff_holomorphic {f : X → ℂ} {x : X}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :
    dbar f x = 0 ↔ MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x := by
  let e := chartAt ℂ x
  let F := f ∘ e.symm
  let A := fderiv ℝ F (e x)
  have ha : HasFDerivAt F A (e x) := (realDifferentiable_chart hf).hasFDerivAt
  have he : dbar f x = A Complex.I - Complex.I * A 1 := rfl
  rw [he, sub_eq_zero]
  constructor
  · intro h
    let B : ℂ →L[ℂ] ℂ := (1 : ℂ →L[ℂ] ℂ).smulRight (A 1)
    have hA : B.restrictScalars ℝ = A := by
      ext z
      have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
        apply Complex.ext <;> simp [Complex.smul_re, Complex.smul_im]
      change z * A 1 = A z
      conv_rhs => rw [hz, map_add, map_smul, map_smul, h]
      nth_rw 1 [hz]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    have hB : HasFDerivAt F B (e x) := hasFDerivAt_of_restrictScalars ℝ ha hA
    refine (mdifferentiableAt_iff f x).mpr ⟨hf.continuousAt, ?_⟩
    simpa only [mfld_simps, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_def, id, F, e, differentiableWithinAt_univ] using hB.differentiableAt
  · intro h
    have hd : DifferentiableAt ℂ F (e x) := by
      have hd := ((mdifferentiableAt_iff f x).mp h).2
      simpa only [mfld_simps, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_def, id, F, e, differentiableWithinAt_univ] using hd
    have hA := (hd.hasFDerivAt.restrictScalars (𝕜 := ℝ)).unique ha
    rw [← hA]
    simpa only [ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, mul_one] using
      (fderiv ℂ F (e x)).map_smul Complex.I (1 : ℂ)

open Set Filter MeasureTheory Topology


noncomputable def cauchyFamily {B : Type*} [TopologicalSpace B] (k w : C(B, ℂ)) (z : ℂ) :
    C(B, ℂ) :=
  w * Ring.inverse (z • 1 - k)

theorem cauchyFamily_evaluation {B : Type*} [TopologicalSpace B]
    (k w : C(B, ℂ)) {z : ℂ} (hz : z ∉ range k) (b : B) :
    cauchyFamily k w z b = w b * (z - k b)⁻¹ := by
  have hun : IsUnit (z • 1 - k : C(B, ℂ)) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun b =>
      sub_ne_zero.mpr (fun h => hz ⟨b, by simpa using h.symm⟩)
  obtain ⟨u, hu⟩ := hun
  rw [cauchyFamily, ← hu, Ring.inverse_unit]
  have hm : (u : C(B, ℂ)) b * (↑u⁻¹ : C(B, ℂ)) b = 1 := by
    rw [← ContinuousMap.mul_apply, Units.mul_inv]
    rfl
  have he : (u : C(B, ℂ)) b = z - k b := by
    rw [hu]
    simp
  rw [he] at hm
  rw [ContinuousMap.mul_apply, ← eq_inv_of_mul_eq_one_right hm]

theorem cauchyFamily_differentiableAt {B : Type*} [TopologicalSpace B] [CompactSpace B]
    (k w : C(B, ℂ)) {z : ℂ} (hz : z ∉ range k) :
    DifferentiableAt ℂ (cauchyFamily k w) z := by
  have hun : IsUnit (z • 1 - k : C(B, ℂ)) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun b =>
      sub_ne_zero.mpr (fun h => hz ⟨b, by simpa using h.symm⟩)
  have h : DifferentiableAt ℂ (fun v : ℂ => v • (1 : C(B, ℂ)) - k) z := by
    fun_prop
  have hinv : DifferentiableAt ℂ (@Ring.inverse C(B, ℂ) _) (z • 1 - k) :=
    differentiableAt_inverse hun
  have hi := hinv.comp z h
  exact (differentiableAt_const (c := w)).mul hi

theorem apply_cauchyFamily_analyticOnNhd {B : Type*} [TopologicalSpace B] [CompactSpace B]
    (k w : C(B, ℂ)) (L : C(B, ℂ) →L[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun z => L (cauchyFamily k w z)) (range k)ᶜ := by
  have hO : IsOpen (range k)ᶜ := (isCompact_range k.continuous).isClosed.isOpen_compl
  apply DifferentiableOn.analyticOnNhd _ hO
  intro z hz
  exact (L.differentiableAt.comp z (cauchyFamily_differentiableAt k w hz)).differentiableWithinAt

theorem cauchyFamily_integral_apply {A B : Type*}
    [MeasurableSpace A] [TopologicalSpace B] [CompactSpace B]
    {μ : Measure A} {k w : C(B, ℂ)} {f g : A → ℂ}
    (h : Integrable (fun a => f a • cauchyFamily k w (g a)) μ)
    (L : C(B, ℂ) →L[ℂ] ℂ) :
    L (∫ a, f a • cauchyFamily k w (g a) ∂μ) =
      ∫ a, f a * L (cauchyFamily k w (g a)) ∂μ := by
  rw [← L.integral_comp_comm h]
  simp only [map_smul, smul_eq_mul]


noncomputable def continuousMap_weightedIntegral {B : Type*}
    [MeasurableSpace B] [TopologicalSpace B] [BorelSpace B] [CompactSpace B]
    {μ : Measure B} {f : B → ℂ} (hf : Integrable f μ) : C(B, ℂ) →L[ℂ] ℂ := by
  have hi (g : C(B, ℂ)) : Integrable (fun b => f b * g b) μ :=
    hf.mul_bdd g.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall g.norm_coe_le_norm)
  refine LinearMap.mkContinuous
    { toFun := fun g => ∫ b, f b * g b ∂μ
      map_add' := fun g h => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (hi g) (hi h)
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm _ c]
        exact integral_const_mul c _ }
    (∫ b, ‖f b‖ ∂μ) fun g => ?_
  change ‖∫ b, f b * g b ∂μ‖ ≤ _
  calc
    ‖∫ b, f b * g b ∂μ‖ ≤ ∫ b, ‖f b * g b‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ b, ‖f b‖ * ‖g‖ ∂μ :=
      integral_mono (hi g).norm (hf.norm.mul_const _) fun b => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm b) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

theorem cauchyIntegral_analytic_off_compact {S : Set ℂ} {f : ℂ → ℂ}
    (hS : IsCompact S) (hf : IntegrableOn f S) :
    AnalyticOnNhd ℂ (fun z => ∫ w in S, (z - w)⁻¹ * f w) Sᶜ := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let k : C(S, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hk : range k = S := Subtype.range_val
  let μ : Measure S := (volume : Measure ℂ).comap Subtype.val
  have hi : Integrable (f ∘ Subtype.val : S → ℂ) μ :=
    (integrableOn_iff_comap_subtypeVal hS.measurableSet).mp hf
  let L := continuousMap_weightedIntegral hi
  have ha := apply_cauchyFamily_analyticOnNhd k 1 L
  rw [hk] at ha
  intro z hz
  apply (ha z hz).congr
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hz] with x hx
  have hxr : x ∉ range k := by rwa [hk]
  rw [← integral_subtype hS.measurableSet]
  change (∫ (a : S), f ↑a * cauchyFamily k 1 x a ∂μ) =
    ∫ (a : S), (x - ↑a)⁻¹ * f ↑a ∂μ
  congr 1
  funext a
  rw [cauchyFamily_evaluation k 1 hxr]
  simp [k, mul_comm]

open scoped Manifold Pointwise
open Function


theorem cauchyTransform_eq_integral_sub (f : ℂ → ℂ) (z : ℂ) :
    cauchyTransform f z = ∫ w, (z - w)⁻¹ * f w := by
  change (∫ w, w⁻¹ * f (z - w)) = _
  convert (integral_sub_left_eq_self (fun w : ℂ => (z - w)⁻¹ * f w) volume z) using 2
  simp

theorem cauchyTransform_analytic_off_compact {S : Set ℂ} {f : ℂ → ℂ}
    (hS : IsCompact S) (hf : Integrable f) (hs : support f ⊆ S) :
    AnalyticOnNhd ℂ (cauchyTransform f) Sᶜ := by
  convert cauchyIntegral_analytic_off_compact hS hf.integrableOn using 1
  ext z
  rw [cauchyTransform_eq_integral_sub]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  simp [notMem_support.mp (fun h => hx (hs h))]

theorem cauchyTransform_integrable_bound {K : Set ℂ} (hK : IsCompact K)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume) (hs : support f ⊆ K)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) {z : ℂ} :
    Integrable (fun w => w⁻¹ * f (z - w)) := by
  let J := (fun u : ℂ => z - u) '' K
  have hJ : IsCompact J := hK.image (continuous_const.sub continuous_id)
  have hi : IntegrableOn (fun w : ℂ => w⁻¹) J := cauchyKernel_locallyIntegrable.integrableOn_isCompact hJ
  have hm : AEStronglyMeasurable (fun w : ℂ => f (z - w)) volume :=
    hf.comp_measurePreserving (volume.measurePreserving_sub_left z)
  have hsmall : IntegrableOn (fun w => w⁻¹ * f (z - w)) J :=
    hi.mul_bdd (hm.mono_measure Measure.restrict_le_self) (Eventually.of_forall fun w => hM (z - w))
  have him := (integrable_indicator_iff hJ.measurableSet).mpr hsmall
  apply him.congr (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ J
  · simp [indicator_of_mem hw]
  · have hsw : z - w ∉ support f := fun h => hw ⟨z - w, hs h, by abel⟩
    simp [indicator_of_notMem hw, notMem_support.mp hsw]

theorem cauchyTransform_norm_le_on_compact {K L : Set ℂ}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ C ≥ (0 : ℝ), ∀ (f : ℂ → ℂ) (M : ℝ), AEStronglyMeasurable f volume →
      support f ⊆ K → (∀ x, ‖f x‖ ≤ M) →
      ∀ z ∈ L, ‖cauchyTransform f z‖ ≤ C * M := by
  let J := (fun p : ℂ × ℂ => p.1 - p.2) '' (L ×ˢ K)
  have hJ : IsCompact J := (hL.prod hK).image (continuous_fst.sub continuous_snd)
  refine ⟨∫ w in J, ‖(w : ℂ)⁻¹‖, integral_nonneg fun w => norm_nonneg _, ?_⟩
  intro f M hf hs hM z hz
  have hi : IntegrableOn (fun w : ℂ => w⁻¹) J := cauchyKernel_locallyIntegrable.integrableOn_isCompact hJ
  have hprod := cauchyTransform_integrable_bound hK hf hs hM (z := z)
  change ‖∫ w, w⁻¹ * f (z - w)‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J)
    (f := fun w => w⁻¹ * f (z - w)) (fun w hw => ?_)]
  · calc
      _ ≤ ∫ w in J, ‖w⁻¹ * f (z - w)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w in J, ‖(w : ℂ)⁻¹‖ * M :=
        integral_mono hprod.integrableOn.norm (hi.norm.mul_const M) fun w => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
      _ = _ := integral_mul_const _ _
  · have hn : z - w ∉ support f := fun h => hw ⟨(z, z - w), ⟨hz, hs h⟩, by change z - (z - w) = w; abel⟩
    simp [notMem_support.mp hn]

theorem planarDbar_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    planarDbar (f + g) z = planarDbar f z + planarDbar g z := by
  simp only [planarDbar, fderiv_add hf hg, ContinuousLinearMap.add_apply]
  ring

theorem planarDbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : planarDbar f z = 0 := by
  rw [planarDbar, (hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  change fderiv ℂ f z Complex.I - Complex.I * fderiv ℂ f z 1 = 0
  rw [sub_eq_zero]
  simpa using (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)

theorem cauchyTransform_locally_smooth_of_split {g h : ℂ → ℂ} {z : ℂ} {K S : Set ℂ}
    (hK : IsCompact K) (hS : IsCompact S) (hz : z ∉ S)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgK : support g ⊆ K)
    (hh : Integrable h) (hhS : support h ⊆ S)
    {Mg Mh : ℝ} (hMg : ∀ x, ‖g x‖ ≤ Mg) (hMh : ∀ x, ‖h x‖ ≤ Mh) :
    ContDiffAt ℝ ∞ (cauchyTransform (g + h)) z ∧
      planarDbar (cauchyTransform (g + h)) z = -(2 * Real.pi : ℝ) * Complex.I * g z := by
  have hsum : cauchyTransform (g + h) = cauchyTransform g + cauchyTransform h := by
    ext x
    change (∫ w, w⁻¹ * (g (x - w) + h (x - w))) =
      (∫ w, w⁻¹ * g (x - w)) + ∫ w, w⁻¹ * h (x - w)
    simp_rw [mul_add]
    exact integral_add
      (cauchyTransform_integrable_bound hK hg.continuous.aestronglyMeasurable hgK hMg)
      (cauchyTransform_integrable_bound hS hh.aestronglyMeasurable hhS hMh)
  have hgct := cauchyTransform_contDiff hg hgc
  have hha := cauchyTransform_analytic_off_compact hS hh hhS z hz
  have hhct : ContDiffAt ℝ ∞ (cauchyTransform h) z := (hha.restrictScalars (𝕜 := ℝ)).contDiffAt
  rw [hsum]
  refine ⟨hgct.contDiffAt.add hhct, ?_⟩
  rw [planarDbar_add (hgct.differentiable (by simp) z)
    (hhct.differentiableAt (by simp)), planarDbar_eq_zero_of_differentiableAt
      hha.differentiableAt, add_zero, planarDbar_cauchyTransform_eq_integral (hg.of_le (by simp)) hgc]
  exact planarDbar_integral_cauchyKernel (hg.of_le (by simp)) hgc z


open scoped ContDiff BigOperators
open Metric Function
theorem compact_perturbation_closed_range {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) :
    IsClosed ((ContinuousLinearMap.id ℂ E + T).range : Set E) := by
  let A : E →L[ℂ] E := ContinuousLinearMap.id ℂ E + T
  let N := A.ker
  let : IsClosed (N : Set E) := A.isClosed_ker
  let B : E ⧸ N →L[ℂ] E := N.liftQL A le_rfl
  have hB (x : E) : B (N.mkQL x) = A x := rfl
  have hA (x : E) : A x = x + T x := rfl
  have hAB : range B = (A.range : Set E) := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N q
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨N.mkQL x, hB x⟩
  change IsClosed (A.range : Set E)
  rw [← hAB]
  suffices ∃ k, AntilipschitzWith k B by
    obtain ⟨k, hk⟩ := this
    exact hk.isClosed_range B.uniformContinuous
  rw [antilipschitzWith_iff_exists_mul_le_norm]
  by_contra! h
  have hnormalized (ε : ℝ) (hε : 0 < ε) :
      ∃ q : E ⧸ N, ‖q‖ = 1 ∧ ‖B q‖ < ε := by
    obtain ⟨q, hq⟩ := h ε hε
    have hn : 0 < ‖q‖ := norm_pos_iff.mpr (by rintro rfl; simp at hq)
    let c : ℂ := ((‖q‖⁻¹ : ℝ) : ℂ)
    have hc : ‖c‖ = ‖q‖⁻¹ := by simp [c]
    refine ⟨c • q, by rw [norm_smul, hc, inv_mul_cancel₀ hn.ne'], ?_⟩
    rw [map_smul, norm_smul, hc]
    calc
      _ < ‖q‖⁻¹ * (ε * ‖q‖) := mul_lt_mul_of_pos_left hq (inv_pos.mpr hn)
      _ = ε := by field_simp
  obtain ⟨φ, _, hφpos, hφ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose q hqnorm hqA using fun n => hnormalized (φ n) (hφpos n)
  choose x hxq hxnorm using fun n => Submodule.Quotient.norm_mk_lt (q n) zero_lt_one
  have hxball (n : ℕ) : x n ∈ closedBall (0 : E) 2 := by
    rw [mem_closedBall, dist_zero_right]
    have hx := hxnorm n
    rw [hqnorm] at hx
    linarith
  have hxA : Tendsto (fun n => A (x n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hφ
    intro n
    rw [← hB, show N.mkQL (x n) = q n from hxq n]
    exact (hqA n).le
  obtain ⟨K, hK, hKT⟩ := hT.image_closedBall_subset_compact 2
  obtain ⟨y, _, ψ, hψ, hψy⟩ := hK.tendsto_subseq (x := fun n => T (x n))
    (fun n => hKT ⟨x n, hxball n, rfl⟩)
  have hψA := hxA.comp hψ.tendsto_atTop
  have hlim : Tendsto (fun n => x (ψ n)) atTop (𝓝 (-y)) := by
    convert hψA.sub hψy using 1
    · funext n
      simp [hA]
    · simp
  have hy : A (-y) = 0 :=
    tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp hlim) hψA
  have hmky : N.mkQL (-y) = 0 := (Submodule.Quotient.mk_eq_zero N).2 hy
  have hqzero : Tendsto (fun n => q (ψ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hmky, show ∀ n, N.mkQL (x n) = q n from hxq] using
      (N.mkQL.continuous.continuousAt.tendsto.comp hlim)
  have hqone : Tendsto (fun n => ‖q (ψ n)‖) atTop (𝓝 (1 : ℝ)) := by
    simp [hqnorm]
  have he := tendsto_nhds_unique hqone hqzero.norm
  norm_num at he

theorem compact_perturbation_finite_cokernel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) :
    FiniteDimensional ℂ (E ⧸ (ContinuousLinearMap.id ℂ E + T).range) := by
  let A : E →L[ℂ] E := ContinuousLinearMap.id ℂ E + T
  let R := A.range
  let : IsClosed (R : Set E) := compact_perturbation_closed_range T hT
  change FiniteDimensional ℂ (E ⧸ R)
  apply FiniteDimensional.of_isCompact_closedBall₀ ℂ zero_lt_one
  obtain ⟨K, hK, hKT⟩ := hT.image_closedBall_subset_compact 2
  refine (hK.image (R.mkQL.continuous.neg)).of_isClosed_subset isClosed_closedBall ?_
  intro q hq
  obtain ⟨x, hx, hxn⟩ := Submodule.Quotient.norm_mk_lt q zero_lt_one
  have hxball : x ∈ closedBall (0 : E) 2 := by
    rw [mem_closedBall, dist_zero_right] at *
    linarith
  refine ⟨T x, hKT ⟨x, hxball, rfl⟩, ?_⟩
  have hzero : R.mkQL (A x) = 0 := (Submodule.Quotient.mk_eq_zero R).2 ⟨x, rfl⟩
  change -(R.mkQL (T x)) = q
  rw [← hx]
  change R.mkQL (x + T x) = 0 at hzero
  rw [map_add] at hzero
  exact neg_eq_of_add_eq_zero_left hzero


theorem compact_perturbation_sup_eq_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) (S : Submodule ℂ E)
    (hann : ∀ Λ : E →L[ℂ] ℂ, (∀ s ∈ S, Λ s = 0) → Λ = 0) :
    (ContinuousLinearMap.id ℂ E + T).range ⊔ S = ⊤ := by
  let R := (ContinuousLinearMap.id ℂ E + T).range
  let P := R ⊔ S
  letI : FiniteDimensional ℂ (E ⧸ R) := compact_perturbation_finite_cokernel T hT
  let : IsClosed (P : Set E) :=
    Submodule.isClosed_mono_of_finiteDimensional_quotient
      (compact_perturbation_closed_range T hT) (show R ≤ P from le_sup_left)
  change P = ⊤
  apply top_unique
  intro e _
  by_contra hn
  have he : ‖P.mkQL e‖ ≠ 0 := by
    intro he
    exact hn ((Submodule.Quotient.mk_eq_zero P).mp (norm_eq_zero.mp he))
  obtain ⟨Λ, _, hΛ⟩ := exists_dual_vector ℂ (P.mkQL e) he
  have hcomp : Λ.comp P.mkQL = 0 := hann _ fun s hs => by
    change Λ (P.mkQL s) = 0
    rw [show P.mkQL s = 0 from (Submodule.Quotient.mk_eq_zero P).mpr ((show S ≤ P from le_sup_right) hs),
      map_zero]
  have he' := DFunLike.congr_fun hcomp e
  change Λ (P.mkQL e) = 0 at he'
  exact he (Complex.ofReal_eq_zero.mp (hΛ.symm.trans he'))

theorem compact_perturbation_controlled_decomposition {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [AddCommGroup F] [Module ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T)
    (D : F →ₗ[ℂ] E) (H : F →ₗ[ℂ] G)
    (hsurj : (ContinuousLinearMap.id ℂ E + T).range ⊔ D.range = ⊤) :
    ∃ C > (0 : ℝ), ∀ p : E, ∃ (e : E) (u : F),
      p = e + T e + D u ∧ ‖e‖ ≤ C * ‖p‖ ∧ ‖H u‖ ≤ C * ‖p‖ := by
  let A : E →L[ℂ] E := ContinuousLinearMap.id ℂ E + T
  let R := A.range
  let : IsClosed (R : Set E) := compact_perturbation_closed_range T hT
  letI : FiniteDimensional ℂ (E ⧸ R) := compact_perturbation_finite_cokernel T hT
  let Dq : F →ₗ[ℂ] E ⧸ R := R.mkQ.comp D
  have hDq : Function.Surjective Dq := by
    intro q
    obtain ⟨p, rfl⟩ := R.mkQ_surjective q
    have hp : p ∈ R ⊔ D.range := hsurj.symm ▸ Submodule.mem_top
    obtain ⟨r, hr, _, ⟨u, rfl⟩, hru⟩ := Submodule.mem_sup.mp hp
    refine ⟨u, ?_⟩
    change R.mkQ (D u) = R.mkQ p
    have hr' : R.mkQ r = 0 := (Submodule.Quotient.mk_eq_zero R).mpr hr
    rw [← hru, map_add, hr', zero_add]
  obtain ⟨lift, hlift⟩ := Dq.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hDq)
  let L : E ⧸ R →L[ℂ] E := ⟨D.comp lift, LinearMap.continuous_of_finiteDimensional _⟩
  let J : E ⧸ R →L[ℂ] G := ⟨H.comp lift, LinearMap.continuous_of_finiteDimensional _⟩
  let M := L.comp R.mkQL
  let N := J.comp R.mkQL
  let B : E →L[ℂ] R := A.codRestrict R (fun e => ⟨e, rfl⟩)
  have hB : Function.Surjective B := by
    intro y
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨c, hc, hpre⟩ := B.exists_preimage_norm_le hB
  refine ⟨max (c * (1 + ‖M‖)) (‖N‖ + 1), ?_, fun p => ?_⟩
  · exact lt_of_lt_of_le (by positivity : (0 : ℝ) < ‖N‖ + 1) (le_max_right ..)
  let u := lift (R.mkQ p)
  have hres : p - D u ∈ R := by
    apply (Submodule.Quotient.mk_eq_zero R).mp
    change R.mkQ (p - D u) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hlift (R.mkQ p)).symm
  obtain ⟨e, he, hnorm⟩ := hpre ⟨p - D u, hres⟩
  have he' : A e = p - D u := congrArg Subtype.val he
  refine ⟨e, u, ?_, ?_, ?_⟩
  · change p = A e + D u
    rw [he', sub_add_cancel]
  · calc
      ‖e‖ ≤ c * ‖p - D u‖ := hnorm
      _ ≤ c * (‖p‖ + ‖M‖ * ‖p‖) :=
        mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add_right (M.le_opNorm p) _)) hc.le
      _ = (c * (1 + ‖M‖)) * ‖p‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg p)
  · calc
      ‖H u‖ ≤ ‖N‖ * ‖p‖ := N.le_opNorm p
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right ..)) (norm_nonneg p)

section IntegralOperator

variable {B E : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (μ : Measure B) [IsFiniteMeasure μ] (k : C(B, E))

theorem integrable_kernel (f : C(B, ℂ)) : Integrable (fun b => f b • k b) μ :=
  (f.continuous.smul k.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

noncomputable def integralKernel : C(B, ℂ) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ b, f b • k b ∂μ
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, add_smul,
          integral_add (integrable_kernel μ k f) (integrable_kernel μ k g)]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_smul,
          integral_smul] }
    (‖k‖ * μ.real univ)
    (fun f => by
      calc
        _ ≤ (‖f‖ * ‖k‖) * μ.real univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall fun b => by
            rw [norm_smul]
            exact mul_le_mul (f.norm_coe_le_norm b) (k.norm_coe_le_norm b) (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring)

theorem integralKernel_isCompact : IsCompactOperator (integralKernel μ k) := by
  by_cases hm : μ = 0
  · have he : integralKernel μ k = 0 := by
      ext f
      change (∫ b, f b • k b ∂μ) = 0
      simp [hm]
    rw [he]
    exact isCompactOperator_zero
  letI : NeZero μ := ⟨hm⟩
  let C : Set E := (fun p : ℂ × B => p.1 • k p.2) '' (closedBall 0 1 ×ˢ univ)
  have hC : IsCompact C :=
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_univ).image
      (continuous_fst.smul (k.continuous.comp continuous_snd))
  let D := closure (convexHull ℝ C)
  have hD : IsCompact D := (totallyBounded_convexHull.mpr hC.totallyBounded).closure.isCompact_of_isClosed isClosed_closure
  let M : Set E := (fun e : E => μ.real univ • e) '' D
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (integralKernel μ k : C(B, ℂ) →ₛₗ[RingHom.id ℂ] E) zero_lt_one).2
      ⟨M, hD.image (continuous_const_smul _), ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have havg : (⨍ b, f b • k b ∂μ) ∈ D := by
    refine (convex_convexHull ℝ C).closure.average_mem isClosed_closure
      (Eventually.of_forall fun b => ?_) (integrable_kernel μ k f)
    apply subset_closure
    apply subset_convexHull ℝ C
    refine ⟨(f b, b), ⟨?_, mem_univ b⟩, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hf ⊢
    exact (f.norm_coe_le_norm b).trans hf
  exact ⟨_, havg, measure_smul_average μ _⟩

end IntegralOperator
theorem eqOn_zero_of_integral_smooth_test {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : ContinuousOn f U)
    (h : ∀ (g : ℂ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ U → ∫ x, g x • f x = 0) : EqOn f 0 U := by
  have hae : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ U → f x = 0 :=
    hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrableOn hU.measurableSet) h
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2 hae) hU hf continuousOn_const

theorem integral_smooth_test_eq_zero_of_eqOn {f : ℂ → ℂ} {U : Set ℂ}
    (hf : EqOn f 0 U) (g : ℂ → ℝ) (hg : tsupport g ⊆ U) :
    (∫ x, g x • f x) = 0 := by
  have hpt : (fun x => g x • f x) = 0 := by
    ext x
    by_cases hx : x ∈ tsupport g
    · simp [hf (hg hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [hpt]; simp

theorem analytic_eqOn_zero_of_local_annihilation
    {f : ℂ → ℂ} {V U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hU : IsPreconnected U) (hV : IsOpen V) (hVU : V ⊆ U) (hVne : V.Nonempty)
    (h : ∀ (g : ℂ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ V → ∫ x, g x • f x = 0) : EqOn f 0 U := by
  obtain ⟨z, hz⟩ := hVne
  have hcont : ContinuousOn f V := fun w hw => (hf w (hVU hw)).continuousAt.continuousWithinAt
  have hzV := eqOn_zero_of_integral_smooth_test hV hcont h
  refine hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU (hVU hz) ?_
  filter_upwards [hV.mem_nhds hz] with w hw using hzV hw

theorem IsPreconnected.subset_of_locally_propagating {Y : Type*}
    [TopologicalSpace Y] {W S C : Set Y} (hC : IsPreconnected C) (hCW : C ⊆ W)
    (hmeet : (C ∩ S).Nonempty)
    (hloc : ∀ x ∈ W, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧
      ((U ∩ S).Nonempty → U ⊆ S)) : C ⊆ S := by
  haveI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  let B : Set C := Subtype.val ⁻¹' S
  have hBo : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hxU, hprop⟩ := hloc x (hCW x.property)
    exact Filter.mem_of_superset
      ((hU.preimage continuous_subtype_val).mem_nhds hxU) fun y hy =>
        hprop ⟨x, hxU, hx⟩ hy
  have hBco : IsOpen Bᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hxU, hprop⟩ := hloc x (hCW x.property)
    exact Filter.mem_of_superset
      ((hU.preimage continuous_subtype_val).mem_nhds hxU) fun y hy hyB =>
        hx (hprop ⟨y, hy, hyB⟩ hxU)
  have hBne : B.Nonempty := by
    obtain ⟨x, hxC, hxS⟩ := hmeet
    exact ⟨⟨x, hxC⟩, hxS⟩
  have hall : B = univ := (show IsClopen B from ⟨isOpen_compl_iff.mp hBco, hBo⟩).eq_univ hBne
  intro x hx
  change (⟨x, hx⟩ : C) ∈ B
  rw [hall]
  exact mem_univ _

noncomputable def regularCauchyKernel {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [CompactSpace B]
    (s : C(A, ℂ)) (k w : C(B, ℂ)) (v : C(A, ℂ))
    (h : Disjoint (range s) (range k)) : C(A, C(B, ℂ)) :=
  ⟨fun a => v a • cauchyFamily k w (s a), v.continuous.smul (continuous_iff_continuousAt.2 fun a =>
    (cauchyFamily_differentiableAt k w (fun hz => disjoint_left.mp h (mem_range_self a) hz)).continuousAt.comp
      s.continuous.continuousAt)⟩

theorem regularCauchyOperator_evaluation {A B : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [T2Space A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B]
    (μ : Measure A) [IsFiniteMeasure μ] (s : C(A, ℂ)) (k w : C(B, ℂ)) (v : C(A, ℂ))
    (h : Disjoint (range s) (range k)) (f : C(A, ℂ)) (b : B) :
    integralKernel μ (regularCauchyKernel s k w v h) f b =
      ∫ a, f a * (v a * (w b * (s a - k b)⁻¹)) ∂μ := by
  let K := regularCauchyKernel s k w v h
  let ev : C(B, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ b
  change ev (∫ a, f a • K a ∂μ) = _
  rw [← ev.integral_comp_comm (integrable_kernel μ K f)]
  congr 1
  funext a
  have ha : s a ∉ range k := fun hs => disjoint_left.mp h (mem_range_self a) hs
  simp [ev, K, regularCauchyKernel, cauchyFamily_evaluation k w ha, smul_eq_mul]

theorem regularCauchyOperator_isCompact {A B : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [T2Space A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B]
    (μ : Measure A) [IsFiniteMeasure μ] (s : C(A, ℂ)) (k w : C(B, ℂ)) (v : C(A, ℂ))
    (h : Disjoint (range s) (range k)) :
    IsCompactOperator (integralKernel μ (regularCauchyKernel s k w v h)) :=
  integralKernel_isCompact _ _


section Coefficients

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι] (S : ι → Set X)
  [∀ i, CompactSpace (S i : Type _)]

abbrev CoefficientProduct := ∀ i, C(S i, ℂ)

noncomputable def coefficientMismatch (T : ∀ i j, (S i ∩ S j : Set X) → ℂ)
    (i j : ι) (x : (S i ∩ S j : Set X)) : CoefficientProduct S →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ ⟨x, x.property.2⟩).comp (ContinuousLinearMap.proj j) -
    T i j x • (ContinuousMap.evalCLM ℂ ⟨x, x.property.1⟩).comp (ContinuousLinearMap.proj i)

noncomputable def compatibleCoefficients (T : ∀ i j, (S i ∩ S j : Set X) → ℂ) :
    Submodule ℂ (CoefficientProduct S) :=
  ⨅ i, ⨅ j, ⨅ x : (S i ∩ S j : Set X), (coefficientMismatch S T i j x).ker

theorem mem_compatibleCoefficients
    (T : ∀ i j, (S i ∩ S j : Set X) → ℂ) (f : CoefficientProduct S) :
    f ∈ compatibleCoefficients S T ↔
      ∀ i j (x : (S i ∩ S j : Set X)),
        f j ⟨x, x.property.2⟩ = T i j x * f i ⟨x, x.property.1⟩ := by
  simp only [compatibleCoefficients, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    coefficientMismatch, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousMap.evalCLM_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, sub_eq_zero]

theorem compatibleCoefficients_closed
    (T : ∀ i j, (S i ∩ S j : Set X) → ℂ) :
    IsClosed (compatibleCoefficients S T : Set (CoefficientProduct S)) := by
  simp only [compatibleCoefficients, Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun x =>
    (coefficientMismatch S T i j x).isClosed_ker

theorem compatibleCoefficients_complete
    (T : ∀ i j, (S i ∩ S j : Set X) → ℂ) : CompleteSpace (compatibleCoefficients S T) :=
  (compatibleCoefficients_closed S T).isComplete.completeSpace_coe

end Coefficients

noncomputable def chartTransitionBar (i j : X) (x : X) : ℂ :=
  (starRingEnd ℂ) (deriv ((chartAt ℂ i) ∘ (chartAt ℂ j).symm) (chartAt ℂ j x))

theorem continuousOn_chartTransitionBar [IsManifold 𝓘(ℂ, ℂ) 1 X] (i j : X) :
    ContinuousOn (chartTransitionBar i j)
      ((chartAt ℂ i).source ∩ (chartAt ℂ j).source) := by
  let e := chartAt ℂ j
  let c := chartAt ℂ i
  let W := e.target ∩ e.symm ⁻¹' c.source
  have hW : IsOpen W := e.isOpen_inter_preimage_symm c.open_source
  have hd : DifferentiableOn ℂ (c ∘ e.symm) W := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact (mdifferentiableAt_atlas (ChartedSpace.chart_mem_atlas i) hz.2).comp z
      (mdifferentiableAt_atlas_symm (ChartedSpace.chart_mem_atlas j) hz.1)
  have hder : ContinuousOn (deriv (c ∘ e.symm)) W :=
    ((hd.analyticOnNhd hW).contDiffOn (n := 1) hW.uniqueDiffOn).deriv_of_isOpen hW (m := 0) (by simp) |>.continuousOn
  have hm : MapsTo e (c.source ∩ e.source) W :=
    fun x hx => ⟨e.map_source hx.2, by simpa only [mem_preimage, e.left_inv hx.2] using hx.1⟩
  exact Complex.continuous_conj.continuousOn.comp
    (hder.comp (e.continuousOn.mono inter_subset_right) hm) (mapsTo_univ _ _)

theorem planarDbar_in_charts [IsManifold 𝓘(ℂ, ℂ) 1 X]
    {f : X → ℂ} {x i j : X} (hi : x ∈ (chartAt ℂ i).source)
    (hj : x ∈ (chartAt ℂ j).source)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :
    planarDbar (f ∘ (chartAt ℂ j).symm) (chartAt ℂ j x) =
      chartTransitionBar i j x * planarDbar (f ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) := by
  let : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  let e := chartAt ℂ j
  let c := chartAt ℂ i
  have het : e x ∈ e.target := e.map_source hj
  have hcenter : e.symm (e x) = x := e.left_inv hj
  have hcoord : DifferentiableAt ℂ (c ∘ e.symm) (e x) := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    apply MDifferentiableAt.comp (e x) _ (mdifferentiableAt_atlas_symm
      (ChartedSpace.chart_mem_atlas j) het)
    rw [hcenter]
    exact mdifferentiableAt_atlas (ChartedSpace.chart_mem_atlas i) hi
  have hfcoord : DifferentiableAt ℝ (f ∘ c.symm) ((c ∘ e.symm) (e x)) := by
    rw [Function.comp_apply, hcenter]
    have hm := (mdifferentiableAt_iff_source_of_mem_source («I» := 𝓘(ℝ, ℂ))
      (I' := 𝓘(ℝ, ℂ)) (x := i) hi).mp hf
    simpa only [mfld_simps, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_def, id, mdifferentiableWithinAt_univ, mdifferentiableAt_iff_differentiableAt] using hm
  have hagree : (f ∘ c.symm) ∘ (c ∘ e.symm) =ᶠ[𝓝 (e x)] f ∘ e.symm := by
    filter_upwards [(e.continuousAt_symm het).eventually
      (show c.source ∈ 𝓝 (e.symm (e x)) by rw [hcenter]; exact c.open_source.mem_nhds hi)]
      with z hz
    simp only [Function.comp_apply, c.left_inv hz]
  change planarDbar (f ∘ e.symm) (e x) = _
  rw [planarDbar, ← hagree.fderiv_eq, ← planarDbar, cr_coordinate_change hfcoord hcoord]
  rw [Function.comp_apply, hcenter]
  rfl

theorem continuousOn_planarDbar {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : ContDiffOn ℝ 1 f V) : ContinuousOn (planarDbar f) V := by
  have hA : ContinuousOn (fderiv ℝ f) V :=
    (hf.fderiv_of_isOpen hV (m := 0) (by simp)).continuousOn
  exact (hA.clm_apply continuousOn_const).sub (continuousOn_const.mul
    (hA.clm_apply continuousOn_const))

theorem planarDbar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    planarDbar (f * g) z = f z * planarDbar g z + g z * planarDbar f z := by
  have hm := hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [planarDbar, hm.fderiv]
  simp only [planarDbar, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem chartTransitionBar_ne_zero [IsManifold 𝓘(ℂ, ℂ) 1 X]
    {i j x : X} (hi : x ∈ (chartAt ℂ i).source) (hj : x ∈ (chartAt ℂ j).source) :
    chartTransitionBar i j x ≠ 0 := by
  let c := chartAt ℂ i
  let e := chartAt ℂ j
  let z := e x
  have he : e.symm z = x := e.left_inv hj
  have hc : c.symm (c x) = x := c.left_inv hi
  have hF : DifferentiableAt ℂ (c ∘ e.symm) z := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    apply MDifferentiableAt.comp z _ (mdifferentiableAt_atlas_symm
      (ChartedSpace.chart_mem_atlas j) (e.map_source hj))
    rw [he]
    exact mdifferentiableAt_atlas (ChartedSpace.chart_mem_atlas i) hi
  have hG : DifferentiableAt ℂ (e ∘ c.symm) ((c ∘ e.symm) z) := by
    rw [Function.comp_apply, he]
    apply mdifferentiableAt_iff_differentiableAt.mp
    apply MDifferentiableAt.comp (c x) _ (mdifferentiableAt_atlas_symm
      (ChartedSpace.chart_mem_atlas i) (c.map_source hi))
    rw [hc]
    exact mdifferentiableAt_atlas (ChartedSpace.chart_mem_atlas j) hj
  have heq : (e ∘ c.symm) ∘ (c ∘ e.symm) =ᶠ[𝓝 z] id := by
    have ht : e.target ∈ 𝓝 z := e.open_target.mem_nhds (e.map_source hj)
    have hs : c.source ∈ 𝓝 (e.symm z) := by rw [he]; exact c.open_source.mem_nhds hi
    filter_upwards [ht, (e.continuousAt_symm (e.map_source hj)).eventually hs] with w hw hwc
    simp only [Function.comp_apply, c.left_inv hwc, e.right_inv hw, id_eq]
  have hchain := (hG.hasDerivAt.comp z hF.hasDerivAt).congr_of_eventuallyEq heq.symm
  have hmul := hchain.deriv
  rw [deriv_id] at hmul
  intro hzero
  have hD : deriv (c ∘ e.symm) z = 0 := by
    apply (starRingEnd ℂ).injective
    simpa [chartTransitionBar, c, e, z] using hzero
  simp [hD] at hmul

section Patch
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [SecondCountableTopology X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]

theorem exists_finite_chart_cutoffs {K : Set X} (hK : IsCompact K) :
    ∃ (ι : Type u) (_ : Fintype ι) (center : ι → X)
      (ρ η : ι → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯),
        (∀ x ∈ K, ∑ i, ρ i x = 1) ∧
        (∀ i, HasCompactSupport (ρ i) ∧ HasCompactSupport (η i) ∧
          tsupport (η i) ⊆ (chartAt ℂ (center i)).source ∧
          ∀ᶠ x in 𝓝ˢ (tsupport (ρ i)), η i x = 1) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  obtain ⟨J, b, _⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, ℂ)
    hK.isClosed (U := fun x => (chartAt ℂ x).source)
    (fun x _ => (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
  let p := b.toSmoothPartitionOfUnity
  let S := {i : J | (support (p i) ∩ K).Nonempty}
  have hS : S.Finite := p.locallyFinite.finite_nonempty_inter_compact hK
  letI : Fintype S := hS.fintype
  have hp (i : S) : HasCompactSupport (p i) ∧
      tsupport (p i) ⊆ (chartAt ℂ (b.c i)).source := by
    have hsub : tsupport (p i) ⊆ tsupport (b i) :=
      closure_mono (b.support_toSmoothPartitionOfUnity_subset i)
    exact ⟨(b i).hasCompactSupport.of_isClosed_subset isClosed_closure hsub,
      hsub.trans (b i).tsupport_subset_chartAt_source⟩
  have cutoff (i : S) : ∃ e : C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯,
      HasCompactSupport e ∧ tsupport e ⊆ (chartAt ℂ (b.c i)).source ∧
      ∀ᶠ x in 𝓝ˢ (tsupport (p i)), e x = 1 := by
    obtain ⟨L, hL, hLi, hLs⟩ :=
      exists_compact_between (hp i).1 (chartAt ℂ (b.c i)).open_source (hp i).2
    obtain ⟨e, he, he0, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
      𝓘(ℝ, ℂ) (n := ⊤) isClosed_closure hLi
    have hsub : tsupport e ⊆ L :=
      closure_minimal (fun x hx => not_not.mp (mt (he0 x) hx)) hL.isClosed
    exact ⟨e, hL.of_isClosed_subset isClosed_closure hsub, hsub.trans hLs, he⟩
  choose η hη using cutoff
  refine ⟨(S : Type u), inferInstance, fun i => b.c i, fun i => p i, η, ?_, ?_⟩
  · intro x hx
    have hsx : support (fun i => p i x) ⊆ S := by
      intro i hi
      exact ⟨x, hi, hx⟩
    change ∑ i : S, p i x = 1
    calc
      ∑ i : S, p i x = ∑ i ∈ hS.toFinset, p i x := by
        exact (Finset.sum_subtype hS.toFinset (fun i => hS.mem_toFinset) (fun i : J => p i x)).symm
      _ = ∑ᶠ i, p i x := (finsum_eq_sum_of_support_subset_of_finite _
        hsx hS).symm
      _ = 1 := p.sum_eq_one hx
  · intro i
    exact ⟨(hp i).1, hη i⟩


theorem exists_smooth_cutoff_mul {K U : Set X} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {f : X → ℂ} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U) :
    ∃ g : X → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g ∧
      HasCompactSupport g ∧ tsupport g ⊆ U ∧ g =ᶠ[𝓝ˢ K] f := by
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ, hχL, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, ℂ) (n := ⊤) hK.isClosed hKL
  let g (x : X) := χ x • f x
  have hs : tsupport g ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra hn
    exact hx (by simp [g, hχL x hn])
  refine ⟨g, ?_, hL.of_isClosed_subset isClosed_closure hs, hs.trans hLU, ?_⟩
  · apply contMDiff_of_tsupport
    intro x hx
    exact χ.contMDiff.contMDiffAt.smul ((hf x (hLU (hs hx))).contMDiffAt (hU.mem_nhds (hLU (hs hx))))
  · filter_upwards [hχ] with x hx
    simp [g, hx]

end Patch

end Analytic
end OMA.Mo273178

end

section

open Set Filter Topology Function
open scoped Manifold ContDiff BigOperators
open OMA.Mo273178

universe u

namespace OMA.Mo273178

section SurfaceCoefficients

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]

noncomputable def fixedDbar (i : X) (f : X → ℂ) (x : X) : ℂ :=
  planarDbar (f ∘ (chartAt ℂ i).symm) (chartAt ℂ i x)

theorem contDiffOn_in_chart {f : X → ℂ} {U : Set X} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U) (i : X) :
    ContDiffOn ℝ ∞ (f ∘ (chartAt ℂ i).symm)
      ((chartAt ℂ i).target ∩ (chartAt ℂ i).symm ⁻¹' U) := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  let e := chartAt ℂ i
  apply contMDiffOn_iff_contDiffOn.mp
  apply hf.comp
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := i) (n := ∞)).mono
      inter_subset_left
  · exact inter_subset_right

theorem contDiffOn_planarDbar_infty {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) : ContDiffOn ℝ ∞ (planarDbar f) V := by
  have hA : ContDiffOn ℝ ∞ (fderiv ℝ f) V :=
    hf.fderiv_of_isOpen hV (m := ∞) (by simp)
  exact (hA.clm_apply contDiffOn_const).sub (contDiffOn_const.mul (hA.clm_apply contDiffOn_const))

theorem contMDiffOn_fixedDbar {f : X → ℂ} {U : Set X} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U) (i : X) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fixedDbar i f) (U ∩ (chartAt ℂ i).source) := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  let e := chartAt ℂ i
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  have hs : MapsTo e (U ∩ e.source) (e.target ∩ e.symm ⁻¹' U) :=
    fun x hx => ⟨e.map_source hx.2, by simpa only [mem_preimage, e.left_inv hx.2] using hx.1⟩
  have hc := contDiffOn_planarDbar_infty hV (contDiffOn_in_chart hU hf i)
  apply (contMDiffOn_iff_contDiffOn.mpr hc).comp _ hs
  exact (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := i) (n := ∞)).mono
    inter_subset_right

theorem fixedDbar_eq_of_eventuallyEq {f g : X → ℂ} {x i : X}
    (hi : x ∈ (chartAt ℂ i).source) (he : f =ᶠ[𝓝 x] g) :
    fixedDbar i f x = fixedDbar i g x := by
  let e := chartAt ℂ i
  have hcont : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hi)
  have hfg : f ∘ e.symm =ᶠ[𝓝 (e x)] g ∘ e.symm := by
    apply EventuallyEq.comp_tendsto he
    simpa only [e.left_inv hi] using hcont.tendsto
  change planarDbar (f ∘ e.symm) (e x) = planarDbar (g ∘ e.symm) (e x)
  rw [planarDbar, planarDbar, hfg.fderiv_eq]

theorem fixedDbar_const (i x : X) (c : ℂ) : fixedDbar i (fun _ => c) x = 0 := by
  simp [fixedDbar, planarDbar, Function.comp_def]

theorem fixedDbar_add {f g : X → ℂ} {i x : X}
    (hi : x ∈ (chartAt ℂ i).source)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x) :
    fixedDbar i (f + g) x = fixedDbar i f x + fixedDbar i g x := by
  rw [show fixedDbar i (f + g) x = dbar (f + g) x /
    chartTransitionBar i x x by
      rw [dbar_eq_chart hi (hf.add hg)]
      exact (mul_div_cancel_left₀ _ (chartTransitionBar_ne_zero hi (mem_chart_source ℂ x))).symm]
  have hf' := dbar_eq_chart hi hf
  have hg' := dbar_eq_chart hi hg
  have he : (f + g) ∘ (chartAt ℂ x).symm =
      (f ∘ (chartAt ℂ x).symm) + (g ∘ (chartAt ℂ x).symm) := rfl
  have hAdd : dbar (f + g) x = dbar f x + dbar g x := by
    simpa only [dbar, he] using planarDbar_add (realDifferentiable_chart hf)
      (realDifferentiable_chart hg)
  rw [hAdd, hf', hg', ← mul_add]
  exact mul_div_cancel_left₀ _ (chartTransitionBar_ne_zero hi (mem_chart_source ℂ x))

theorem fixedDbar_smul {f : X → ℂ} (c : ℂ) {i x : X}
    (hi : x ∈ (chartAt ℂ i).source)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :
    fixedDbar i (c • f) x = c * fixedDbar i f x := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  have h := (mdifferentiableAt_iff_source_of_mem_source («I» := 𝓘(ℝ, ℂ))
    (I' := 𝓘(ℝ, ℂ)) (x := i) hi).mp hf
  have hF : DifferentiableAt ℝ (f ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) := by
    simpa only [mfld_simps, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_def, id,
      mdifferentiableWithinAt_univ, mdifferentiableAt_iff_differentiableAt] using h
  simp only [fixedDbar, planarDbar,
    show (c • f) ∘ (chartAt ℂ i).symm = c • (f ∘ (chartAt ℂ i).symm) from rfl]
  rw [(hF.hasFDerivAt.const_smul c).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem mdifferentiableAt_conj_chart {i x : X} (hi : x ∈ (chartAt ℂ i).source) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ ∘ chartAt ℂ i) x := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  have hc : DifferentiableAt ℝ (starRingEnd ℂ) (chartAt ℂ i x) :=
    Complex.conjCLE.differentiableAt
  exact (mdifferentiableAt_iff_differentiableAt.mpr hc).comp x
    (mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (ChartedSpace.chart_mem_atlas i) hi)

theorem fixedDbar_conj_chart {i x : X} (hi : x ∈ (chartAt ℂ i).source) :
    fixedDbar i (starRingEnd ℂ ∘ chartAt ℂ i) x = -2 * Complex.I := by
  let e := chartAt ℂ i
  have he : (starRingEnd ℂ ∘ e) ∘ e.symm =ᶠ[𝓝 (e x)] (starRingEnd ℂ : ℂ → ℂ) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hi)] with z hz
    simp only [comp_apply, e.right_inv hz]
  change planarDbar ((starRingEnd ℂ ∘ e) ∘ e.symm) (e x) = _
  rw [planarDbar, he.fderiv_eq]
  change fderiv ℝ Complex.conjCLE (e x) Complex.I -
    Complex.I * fderiv ℝ Complex.conjCLE (e x) 1 = _
  rw [ContinuousLinearEquiv.fderiv]
  change (starRingEnd ℂ) Complex.I - Complex.I * (starRingEnd ℂ) 1 = _
  rw [Complex.conj_I, map_one, mul_one]
  ring

theorem chartTransitionBar_comp {i j k x : X} (hi : x ∈ (chartAt ℂ i).source)
    (hj : x ∈ (chartAt ℂ j).source) (hk : x ∈ (chartAt ℂ k).source) :
    chartTransitionBar j k x * chartTransitionBar i j x = chartTransitionBar i k x := by
  let f : X → ℂ := starRingEnd ℂ ∘ chartAt ℂ i
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x := mdifferentiableAt_conj_chart hi
  have hij : fixedDbar j f x = chartTransitionBar i j x * fixedDbar i f x :=
    planarDbar_in_charts hi hj hf
  have hjk : fixedDbar k f x = chartTransitionBar j k x * fixedDbar j f x :=
    planarDbar_in_charts hj hk hf
  have hik : fixedDbar k f x = chartTransitionBar i k x * fixedDbar i f x :=
    planarDbar_in_charts hi hk hf
  rw [hij, ← mul_assoc, hik, fixedDbar_conj_chart hi] at hjk
  exact (mul_right_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero) hjk).symm

theorem chartTransitionBar_self {i x : X} (hi : x ∈ (chartAt ℂ i).source) :
    chartTransitionBar i i x = 1 := by
  have h := chartTransitionBar_comp hi hi hi
  exact mul_right_cancel₀ (chartTransitionBar_ne_zero hi hi) (h.trans (one_mul _).symm)

end SurfaceCoefficients

end OMA.Mo273178

end

section

open Set Filter Topology Function
open scoped Manifold ContDiff BigOperators

universe u

namespace OMA.Mo273178

section ChartSupport

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]

noncomputable def pullbackChart (q : X) (f : ℂ → ℂ) (x : X) : ℂ :=
  open scoped Classical in
  if x ∈ (chartAt ℂ q).source then f (chartAt ℂ q x) else 0

theorem pullbackChart_of_mem {q x : X} (hx : x ∈ (chartAt ℂ q).source) (f : ℂ → ℂ) :
    pullbackChart q f x = f (chartAt ℂ q x) := by
  classical
  simp only [pullbackChart, if_pos hx]

theorem pullbackChart_of_notMem {q x : X} (hx : x ∉ (chartAt ℂ q).source) (f : ℂ → ℂ) :
    pullbackChart q f x = 0 := by
  classical
  simp only [pullbackChart, if_neg hx]

theorem pullbackChart_eventuallyEq {q x : X} (hx : x ∈ (chartAt ℂ q).source) (f : ℂ → ℂ) :
    pullbackChart q f =ᶠ[𝓝 x] f ∘ chartAt ℂ q := by
  filter_upwards [(chartAt ℂ q).open_source.mem_nhds hx] with y hy
  exact pullbackChart_of_mem hy f

theorem fixedDbar_pullbackChart {q x : X} (hx : x ∈ (chartAt ℂ q).source) (f : ℂ → ℂ) :
    fixedDbar q (pullbackChart q f) x = planarDbar f (chartAt ℂ q x) := by
  let e := chartAt ℂ q
  have he : (pullbackChart q f) ∘ e.symm =ᶠ[𝓝 (e x)] f := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
    rw [comp_apply, pullbackChart_of_mem (e.symm.map_source hz), e.right_inv hz]
  change planarDbar (pullbackChart q f ∘ e.symm) (e x) = planarDbar f (e x)
  rw [planarDbar, planarDbar, he.fderiv_eq]

theorem tsupport_pullbackChart_subset [T2Space X] {q : X} {C : Set ℂ}
    (hC : IsCompact C) (hCt : C ⊆ (chartAt ℂ q).target)
    {f : ℂ → ℂ} (hf : support f ⊆ C) :
    tsupport (pullbackChart q f) ⊆ (chartAt ℂ q).symm '' C := by
  let e := chartAt ℂ q
  have hclosed := (hC.image_of_continuousOn (e.continuousOn_symm.mono hCt)).isClosed
  apply closure_minimal _ hclosed
  intro x hx
  by_cases hxs : x ∈ e.source
  · refine ⟨e x, hf ?_, e.left_inv hxs⟩
    simpa only [mem_support, pullbackChart_of_mem hxs] using hx
  · exact (hx (pullbackChart_of_notMem hxs f)).elim

theorem hasCompactSupport_pullbackChart [T2Space X] {q : X} {C : Set ℂ}
    (hC : IsCompact C) (hCt : C ⊆ (chartAt ℂ q).target)
    {f : ℂ → ℂ} (hf : support f ⊆ C) :
    HasCompactSupport (pullbackChart q f) :=
  (hC.image_of_continuousOn ((chartAt ℂ q).continuousOn_symm.mono hCt)).of_isClosed_subset
    isClosed_closure (tsupport_pullbackChart_subset hC hCt hf)

theorem contMDiffOn_pullbackChart {q : X} {f : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pullbackChart q f)
      ((chartAt ℂ q).source ∩ (chartAt ℂ q) ⁻¹' V) := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  apply (hf.contMDiffOn.comp
    ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := q) (n := ∞)).mono inter_subset_left)
    (fun _ hx => hx.2)).congr
  intro x hx
  exact pullbackChart_of_mem hx.1 f

theorem contMDiff_pullbackChart [T2Space X] {q : X} {C : Set ℂ}
    (hC : IsCompact C) (hCt : C ⊆ (chartAt ℂ q).target)
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hfs : support f ⊆ C) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pullbackChart q f) := by
  apply contMDiff_of_tsupport
  intro x hx
  obtain ⟨z, hz, rfl⟩ := tsupport_pullbackChart_subset hC hCt hfs hx
  have hxs := (chartAt ℂ q).symm.map_source (hCt hz)
  apply ContMDiffWithinAt.contMDiffAt (s := (chartAt ℂ q).source)
  · apply (contMDiffOn_pullbackChart (q := q) isOpen_univ hf.contDiffOn).mono _ _ hxs
    intro y hy
    exact ⟨hy, mem_univ _⟩
  · exact (chartAt ℂ q).open_source.mem_nhds hxs

noncomputable def chartDbar (q : X) (f : X → ℂ) (x : X) : ℂ :=
  open scoped Classical in
  if x ∈ (chartAt ℂ q).source then fixedDbar q f x else 0

theorem chartDbar_of_mem {q x : X} (hx : x ∈ (chartAt ℂ q).source) (f : X → ℂ) :
    chartDbar q f x = fixedDbar q f x := by
  classical
  simp only [chartDbar, if_pos hx]

theorem chartDbar_of_notMem {q x : X} (hx : x ∉ (chartAt ℂ q).source) (f : X → ℂ) :
    chartDbar q f x = 0 := by
  classical
  simp only [chartDbar, if_neg hx]

theorem chartDbar_eq_zero_of_eventuallyEq_const {q x : X} {f : X → ℂ} (c : ℂ)
    (he : f =ᶠ[𝓝 x] fun _ => c) : chartDbar q f x = 0 := by
  by_cases hx : x ∈ (chartAt ℂ q).source
  · rw [chartDbar_of_mem hx, fixedDbar_eq_of_eventuallyEq hx he, fixedDbar_const]
  · exact chartDbar_of_notMem hx f

theorem tsupport_chartDbar_subset (q : X) (f : X → ℂ) :
    tsupport (chartDbar q f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  have he : f =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hn)
      fun y hy => image_eq_zero_of_notMem_tsupport hy
  exact hx (chartDbar_eq_zero_of_eventuallyEq_const 0 he)

theorem chartDbar_disjoint_tsupport_of_one_nhds (q : X) {f : X → ℂ} {S : Set X}
    (he : f =ᶠ[𝓝ˢ S] fun _ => 1) : Disjoint S (tsupport (chartDbar q f)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hev : f =ᶠ[𝓝 x] fun _ => 1 := (nhds_le_nhdsSet hx) he
  obtain ⟨W, h1, hW, hxW⟩ := eventually_nhds_iff.mp hev
  have hzero : W ⊆ (support (chartDbar q f))ᶜ := by
    intro y hy hne
    exact hne (chartDbar_eq_zero_of_eventuallyEq_const 1 (Filter.mem_of_superset (hW.mem_nhds hy) h1))
  obtain ⟨y, hy⟩ := mem_closure_iff.mp hx' W hW hxW
  exact hzero hy.1 hy.2

theorem contMDiff_chartDbar (q : X) {f : X → ℂ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (hs : tsupport f ⊆ (chartAt ℂ q).source) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartDbar q f) := by
  apply contMDiff_of_tsupport
  intro x hx
  have hxs := hs (tsupport_chartDbar_subset q f hx)
  have he : fixedDbar q f =ᶠ[𝓝 x] chartDbar q f := by
    filter_upwards [(chartAt ℂ q).open_source.mem_nhds hxs] with y hy
    exact (chartDbar_of_mem hy f).symm
  exact ((contMDiffOn_fixedDbar isOpen_univ hf.contMDiffOn q
    x ⟨mem_univ _, hxs⟩).contMDiffAt
      ((isOpen_univ.inter (chartAt ℂ q).open_source).mem_nhds ⟨mem_univ _, hxs⟩)).congr_of_eventuallyEq he.symm

end ChartSupport

end OMA.Mo273178

end

section

open Set Filter Topology Function
open scoped Manifold ContDiff BigOperators

universe u v

namespace OMA.Mo273178

section SurfaceTransport

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]
variable {J : Type v} [Fintype J] (S : J → Set X) [∀ j, CompactSpace (S j)]
  (center : J → X)

noncomputable abbrev surfaceCoefficients : Submodule ℂ (CoefficientProduct S) :=
  compatibleCoefficients S (fun i j x => chartTransitionBar (center i) (center j) x)

theorem surfaceCoefficients_trans (f : surfaceCoefficients S center) (i j : J)
    {x : X} (hi : x ∈ S i) (hj : x ∈ S j) :
    f.val j ⟨x, hj⟩ = chartTransitionBar (center i) (center j) x * f.val i ⟨x, hi⟩ :=
  (mem_compatibleCoefficients S _ _).mp f.property i j ⟨x, hi, hj⟩

theorem surfaceCoefficients_complete : CompleteSpace (surfaceCoefficients S center) :=
  compatibleCoefficients_complete S _

theorem surfaceCoefficients_norm_apply_le (f : surfaceCoefficients S center)
    (j : J) (x : S j) : ‖f.val j x‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_coe_le_norm _ _).trans (norm_le_pi_norm _ _)

variable (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)
variable (q : X) {B : Set X} (hB : B ⊆ (chartAt ℂ q).source)
  (w : X → ℂ) (hw : ContinuousOn w (chartAt ℂ q).source) (hs : tsupport w ⊆ interior B)

noncomputable def surfaceTransportValue [DecidablePred (· ∈ interior B)]
    (f : C(B, ℂ)) (j : J) (x : S j) : ℂ :=
  if hx : (x : X) ∈ interior B then
    (chartTransitionBar q (center j) x * w x) * f ⟨x, interior_subset hx⟩
  else 0

include hS hB hw hs

theorem surfaceTransportValue_continuous [DecidablePred (· ∈ interior B)]
    (f : C(B, ℂ)) (j : J) : Continuous (surfaceTransportValue S center q w f j) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : (x : X) ∈ interior B
  · let V : Set (S j) := Subtype.val ⁻¹' interior B
    have hVo : IsOpen V := isOpen_interior.preimage continuous_subtype_val
    have hU : MapsTo (Subtype.val : S j → X) V
        ((chartAt ℂ q).source ∩ (chartAt ℂ (center j)).source) :=
      fun y hy => ⟨hB (interior_subset hy), hS j y.property⟩
    have hT : ContinuousOn (fun y : S j => chartTransitionBar q (center j) y) V :=
      (continuousOn_chartTransitionBar q (center j)).comp continuous_subtype_val.continuousOn hU
    have hw' : ContinuousOn (fun y : S j => w y) V :=
      hw.comp continuous_subtype_val.continuousOn (fun y hy => (hU hy).1)
    have hf' : ContinuousOn (surfaceTransportValue S center q w f j) V := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : V.domRestrict (surfaceTransportValue S center q w f j) =
          fun y : V => (chartTransitionBar q (center j) y.val.val * w y.val.val) *
            f ⟨y.val, interior_subset y.property⟩ := by
        funext y
        have hy : (y.val : X) ∈ interior B := y.property
        simp only [Set.domRestrict_apply, surfaceTransportValue, dif_pos hy]
      rw [hfun]
      have hc : Continuous (fun y : V => (y.val : X)) :=
        continuous_subtype_val.comp continuous_subtype_val
      have hd : Continuous (fun y : V => (⟨y.val.val, interior_subset y.property⟩ : B)) :=
        hc.subtype_mk (fun y => interior_subset y.property)
      exact (continuousOn_iff_continuous_domRestrict.mp (hT.mul hw')).mul
        (f.continuous.comp hd)
    exact hf'.continuousAt (hVo.mem_nhds hx)
  · have hx' : (x : X) ∈ (tsupport w)ᶜ := fun hn => hx (hs hn)
    have hzero : surfaceTransportValue S center q w f j =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_subtype_val).mem_nhds hx']
        with y hy
      simp [surfaceTransportValue, image_eq_zero_of_notMem_tsupport hy]
    exact continuousAt_const.congr hzero.symm

noncomputable def surfaceTransportElement [DecidablePred (· ∈ interior B)]
    (f : C(B, ℂ)) : surfaceCoefficients S center := by
  refine ⟨fun j => ⟨surfaceTransportValue S center q w f j,
    surfaceTransportValue_continuous S center hS q hB w hw hs f j⟩, ?_⟩
  apply (mem_compatibleCoefficients S _ _).mpr
  intro i j x
  change surfaceTransportValue S center q w f j ⟨x, x.property.2⟩ =
    chartTransitionBar (center i) (center j) x *
      surfaceTransportValue S center q w f i ⟨x, x.property.1⟩
  by_cases h : (x : X) ∈ interior B
  · simp only [surfaceTransportValue, dif_pos h]
    rw [← mul_assoc, ← mul_assoc,
      chartTransitionBar_comp (hB (interior_subset h)) (hS i x.property.1) (hS j x.property.2)]
  · simp [surfaceTransportValue, h]

variable [CompactSpace B]

set_option maxHeartbeats 1500000 in
noncomputable def surfaceTransport : C(B, ℂ) →L[ℂ] surfaceCoefficients S center := by
  classical
  let F := surfaceTransportElement S center hS q hB w hw hs
  let T : C(B, ℂ) →ₗ[ℂ] surfaceCoefficients S center :=
    { toFun := F
      map_add' := by
        intro f g
        apply Subtype.ext
        funext j
        ext x
        change surfaceTransportValue S center q w (f + g) j x =
          surfaceTransportValue S center q w f j x + surfaceTransportValue S center q w g j x
        by_cases hx : (x : X) ∈ interior B <;> simp [surfaceTransportValue, hx, mul_add]
      map_smul' := by
        intro a f
        apply Subtype.ext
        funext j
        ext x
        change surfaceTransportValue S center q w (a • f) j x =
          a * surfaceTransportValue S center q w f j x
        by_cases hx : (x : X) ∈ interior B <;>
          simp [surfaceTransportValue, hx, mul_left_comm] }
  apply T.mkContinuous ‖F 1‖
  intro f
  change ‖(F f).val‖ ≤ ‖F 1‖ * ‖f‖
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro j
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  change ‖surfaceTransportValue S center q w f j x‖ ≤ ‖F 1‖ * ‖f‖
  by_cases hx : (x : X) ∈ interior B
  · simp only [surfaceTransportValue, dif_pos hx, norm_mul]
    apply mul_le_mul
    · have ht := surfaceCoefficients_norm_apply_le S center (F 1) j x
      change ‖surfaceTransportValue S center q w (1 : C(B, ℂ)) j x‖ ≤ _ at ht
      simpa only [surfaceTransportValue, dif_pos hx, ContinuousMap.one_apply, mul_one, norm_mul] using ht
    · exact ContinuousMap.norm_coe_le_norm _ _
    · exact norm_nonneg _
    · exact norm_nonneg _
  · simpa only [surfaceTransportValue, dif_neg hx, norm_zero] using
      mul_nonneg (norm_nonneg (F 1)) (norm_nonneg f)

theorem surfaceTransport_apply (f : C(B, ℂ)) (j : J) (x : S j)
    (hx : (x : X) ∈ interior B) :
    (surfaceTransport S center hS q hB w hw hs f).val j x =
      (chartTransitionBar q (center j) x * w x) * f ⟨x, interior_subset hx⟩ := by
  classical
  change surfaceTransportValue S center q w f j x = _
  simp only [surfaceTransportValue, dif_pos hx]

theorem surfaceTransport_apply_of_notMem_tsupport (f : C(B, ℂ)) (j : J)
    (x : S j) (hx : (x : X) ∉ tsupport w) :
    (surfaceTransport S center hS q hB w hw hs f).val j x = 0 := by
  classical
  change surfaceTransportValue S center q w f j x = 0
  simp [surfaceTransportValue, image_eq_zero_of_notMem_tsupport hx]

end SurfaceTransport

end OMA.Mo273178

end

section

open Set Filter Topology Function
open scoped Manifold ContDiff BigOperators

universe u v

namespace OMA.Mo273178

instance complexRealContMDiffMul : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ (@id (ℂ × ℂ)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact ((contDiff_fst.mul contDiff_snd).contMDiff :
      ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × ℂ => p.1 * p.2)).comp h

section SmoothCoefficients

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]
variable {J : Type v} [Fintype J] (S : J → Set X) [∀ j, CompactSpace (S j)] (center : J → X)

def LocallySmoothCoefficients (V : Set X) (f : surfaceCoefficients S center) : Prop :=
  ∀ j (x : S j), (x : X) ∈ V →
    ∃ (W : Set X) (F : X → ℂ), IsOpen W ∧ (x : X) ∈ W ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F W ∧
      ∀ y : S j, (y : X) ∈ W → f.val j y = F y

theorem LocallySmoothCoefficients.sub {V : Set X} {f g : surfaceCoefficients S center}
    (hf : LocallySmoothCoefficients S center V f) (hg : LocallySmoothCoefficients S center V g) :
    LocallySmoothCoefficients S center V (f - g) := by
  intro j x hx
  obtain ⟨W, F, hW, hxW, hF, hfe⟩ := hf j x hx
  obtain ⟨U, G, hU, hxU, hG, hge⟩ := hg j x hx
  refine ⟨W ∩ U, F - G, hW.inter hU, ⟨hxW, hxU⟩,
    (hF.mono inter_subset_left).sub (hG.mono inter_subset_right), ?_⟩
  intro y hy
  change f.val j y - g.val j y = F y - G y
  rw [hfe y hy.1, hge y hy.2]

noncomputable def smoothPotentials : Submodule ℂ (X → ℂ) where
  carrier := {f | ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f}
  zero_mem' := contMDiff_const
  add_mem' hf hg := hf.add hg
  smul_mem' a f hf := by
    change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => a * f x)
    exact contMDiff_const.mul hf

theorem smoothPotentials_smooth (f : smoothPotentials (X := X)) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.val := f.property

variable (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)

noncomputable def potentialCoefficients (f : smoothPotentials (X := X)) :
    surfaceCoefficients S center := by
  have hc (j : J) : ContinuousOn (fixedDbar (center j) f.val) (S j) :=
    ((contMDiffOn_fixedDbar isOpen_univ (smoothPotentials_smooth f).contMDiffOn _).mono
      (fun x hx => ⟨mem_univ _, hS j hx⟩)).continuousOn
  refine ⟨fun j => ⟨fun x => fixedDbar (center j) f.val x,
    continuousOn_iff_continuous_domRestrict.mp (hc j)⟩, ?_⟩
  apply (mem_compatibleCoefficients S _ _).mpr
  intro i j x
  exact planarDbar_in_charts (hS i x.property.1) (hS j x.property.2)
    ((smoothPotentials_smooth f).contMDiffAt.mdifferentiableAt (by simp))

noncomputable def potentialDerivative : smoothPotentials (X := X) →ₗ[ℂ]
    surfaceCoefficients S center where
  toFun := potentialCoefficients S center hS
  map_add' := by
    intro f g
    apply Subtype.ext
    funext j
    ext x
    exact fixedDbar_add (hS j x.property) ((smoothPotentials_smooth f).contMDiffAt.mdifferentiableAt (by simp))
      ((smoothPotentials_smooth g).contMDiffAt.mdifferentiableAt (by simp))
  map_smul' := by
    intro c f
    apply Subtype.ext
    funext j
    ext x
    exact fixedDbar_smul c (hS j x.property) ((smoothPotentials_smooth f).contMDiffAt.mdifferentiableAt (by simp))

theorem potentialDerivative_apply (f : smoothPotentials (X := X)) (j : J) (x : S j) :
    (potentialDerivative S center hS f).val j x = fixedDbar (center j) f.val x :=
  rfl

theorem potentialDerivative_locallySmooth (V : Set X) (f : smoothPotentials (X := X)) :
    LocallySmoothCoefficients S center V (potentialDerivative S center hS f) := by
  intro j x _
  refine ⟨(chartAt ℂ (center j)).source, fixedDbar (center j) f.val,
    (chartAt ℂ (center j)).open_source, hS j x.property, ?_, fun _ _ => rfl⟩
  simpa only [univ_inter] using contMDiffOn_fixedDbar isOpen_univ (smoothPotentials_smooth f).contMDiffOn (center j)

variable {ι : Type*} (U : ι → Set X) (a : ι → X → ℂ)
  (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
  (ha : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (a i) (U i))
  (hcompat : ∀ i j x, x ∈ U i → x ∈ U j → dbar (a i) x = dbar (a j) x)

noncomputable def localDatum (q x : X) : ℂ :=
  fixedDbar q (a ((hcover x).choose)) x

include hU ha hcompat

theorem localDatum_apply {q x : X} (hx : x ∈ (chartAt ℂ q).source) {i : ι} (hi : x ∈ U i) :
    localDatum U a hcover q x = fixedDbar q (a i) x := by
  have hd (i : ι) (hi : x ∈ U i) :
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a i) x :=
    ((ha i x hi).contMDiffAt ((hU i).mem_nhds hi)).mdifferentiableAt (by simp)
  have hh := (hcover x).choose_spec
  have h := hcompat _ _ x hh hi
  rw [dbar_eq_chart hx (hd _ hh), dbar_eq_chart hx (hd i hi)] at h
  exact mul_left_cancel₀ (chartTransitionBar_ne_zero hx (mem_chart_source ℂ x)) h

theorem localDatum_continuousOn (q : X) :
    ContinuousOn (localDatum U a hcover q) (chartAt ℂ q).source := by
  intro x hx
  obtain ⟨i, hi⟩ := hcover x
  let W := U i ∩ (chartAt ℂ q).source
  have hW : IsOpen W := (hU i).inter (chartAt ℂ q).open_source
  have he : localDatum U a hcover q =ᶠ[𝓝 x] fixedDbar q (a i) := by
    filter_upwards [hW.mem_nhds ⟨hi, hx⟩] with y hy
    exact localDatum_apply U a hU hcover ha hcompat hy.2 hy.1
  exact (((contMDiffOn_fixedDbar (hU i) (ha i) q).continuousOn x ⟨hi, hx⟩).continuousAt
    (hW.mem_nhds ⟨hi, hx⟩)).congr he.symm |>.continuousWithinAt

noncomputable def datumCoefficients : surfaceCoefficients S center := by
  refine ⟨fun j => ⟨fun x => localDatum U a hcover (center j) x,
    continuousOn_iff_continuous_domRestrict.mp
      ((localDatum_continuousOn U a hU hcover ha hcompat (center j)).mono (hS j))⟩, ?_⟩
  apply (mem_compatibleCoefficients S _ _).mpr
  intro i j x
  obtain ⟨k, hk⟩ := hcover x
  change localDatum U a hcover (center j) x =
    chartTransitionBar (center i) (center j) x * localDatum U a hcover (center i) x
  rw [localDatum_apply U a hU hcover ha hcompat (hS i x.property.1) hk,
    localDatum_apply U a hU hcover ha hcompat (hS j x.property.2) hk]
  exact planarDbar_in_charts (hS i x.property.1) (hS j x.property.2)
    (((ha k x hk).contMDiffAt ((hU k).mem_nhds hk)).mdifferentiableAt (by simp))

theorem datumCoefficients_apply (j : J) (x : S j) {i : ι} (hi : (x : X) ∈ U i) :
    (datumCoefficients S center hS U a hU hcover ha hcompat).val j x =
      fixedDbar (center j) (a i) x :=
  localDatum_apply U a hU hcover ha hcompat (hS j x.property) hi

theorem datumCoefficients_locallySmooth (V : Set X) :
    LocallySmoothCoefficients S center V (datumCoefficients S center hS U a hU hcover ha hcompat) := by
  intro j x _
  obtain ⟨i, hi⟩ := hcover x
  exact ⟨U i ∩ (chartAt ℂ (center j)).source, fixedDbar (center j) (a i),
    (hU i).inter (chartAt ℂ (center j)).open_source, ⟨hi, hS j x.property⟩,
    contMDiffOn_fixedDbar (hU i) (ha i) (center j),
    fun y hy => datumCoefficients_apply S center hS U a hU hcover ha hcompat j y hy.1⟩

end SmoothCoefficients

end OMA.Mo273178

end

section

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff Real

namespace OMA.Mo273178

noncomputable def cauchyNormalization : ℂ := (-(2 * Real.pi : ℝ) * Complex.I)⁻¹

theorem cauchyNormalization_mul : cauchyNormalization * (-(2 * Real.pi : ℝ) * Complex.I) = 1 :=
  inv_mul_cancel₀ (mul_ne_zero (by exact_mod_cast (neg_ne_zero.mpr (mul_ne_zero
    (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero))) Complex.I_ne_zero)

noncomputable def cauchyRightInverse (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  cauchyNormalization * cauchyTransform f z

theorem cauchyRightInverse_regular {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume) (hfs : support f ⊆ K)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (hfd : ContDiffOn ℝ ∞ f V)
    {z : ℂ} (hz : z ∈ V) :
    ContDiffAt ℝ ∞ (cauchyRightInverse f) z ∧ planarDbar (cauchyRightInverse f) z = f z := by
  classical
  have hmeasure : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := (volume : Measure ℂ))⟩
  have hfinite : Integrable f := by
    have hi : Integrable (K.indicator f) := IntegrableOn.integrable_indicator
      ((integrable_const (μ := volume.restrict K) M).mono' hf.restrict (Eventually.of_forall hM))
      hK.isClosed.measurableSet
    rwa [indicator_eq_self.mpr hfs] at hi
  obtain ⟨g, hg, hgc, _, he⟩ := exists_smooth_cutoff_mul (X := ℂ)
    (K := {z}) isCompact_singleton hV (singleton_subset_iff.mpr hz) hfd.contMDiffOn
  have hg' : ContDiff ℝ ∞ g := hg.contDiff
  have he' : g =ᶠ[𝓝 z] f := by simpa only [nhdsSet_singleton] using he
  obtain ⟨W, hW, hWo, hzW⟩ := _root_.eventually_nhds_iff.mp he'
  let r := f - g
  let S := (K ∪ tsupport g) \ W
  have hS : IsCompact S := (hK.union hgc).diff hWo
  have hrS : support r ⊆ S := by
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra hn
      simp only [mem_union, not_or] at hn
      have hf0 : f x = 0 := notMem_support.mp (fun h => hn.1 (hfs h))
      have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hn.2
      exact hx (by simp [r, hf0, hg0])
    · intro hxW
      exact hx (by simp [r, hW x hxW])
  have hri : Integrable r := hfinite.sub (hg'.continuous.integrable_of_hasCompactSupport hgc)
  obtain ⟨N, hN⟩ := hgc.exists_bound_of_continuous hg'.continuous
  have hrN (x : ℂ) : ‖r x‖ ≤ M + N :=
    (norm_sub_le (f x) (g x)).trans (add_le_add (hM x) (hN x))
  have hsplit : g + r = f := by ext x; simp [r]
  obtain ⟨hc, hd⟩ := cauchyTransform_locally_smooth_of_split
    (K := tsupport g) hgc hS (fun hn => hn.2 hzW) hg' hgc (subset_tsupport g) hri hrS hN hrN
  rw [hsplit] at hc hd
  refine ⟨contDiffAt_const.mul hc, ?_⟩
  have hder := (hc.differentiableAt (by simp)).hasFDerivAt.const_smul cauchyNormalization
  unfold cauchyRightInverse
  change planarDbar (cauchyNormalization • cauchyTransform f) z = f z
  rw [planarDbar, hder.fderiv]
  calc
    _ = cauchyNormalization * planarDbar (cauchyTransform f) z := by
      simp only [planarDbar, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [hd, ← mul_assoc, cauchyNormalization_mul, one_mul, hW z hzW]

end OMA.Mo273178

end

section

open Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff

namespace OMA.Mo273178

noncomputable def compactCauchyExtension {A : Set ℂ} (f : C(A, ℂ)) : ℂ → ℂ :=
  Function.extend Subtype.val f 0

theorem compactCauchyExtension_on {A : Set ℂ} (f : C(A, ℂ)) (a : A) :
    compactCauchyExtension f a = f a :=
  Subtype.val_injective.extend_apply f 0 a

theorem compactCauchyExtension_off {A : Set ℂ} (f : C(A, ℂ)) {a : ℂ} (ha : a ∉ A) :
    compactCauchyExtension f a = 0 :=
  Function.extend_apply' _ _ _ (by simpa using ha)

theorem compactCauchyExtension_support {A : Set ℂ} (f : C(A, ℂ)) :
    support (compactCauchyExtension f) ⊆ A :=
  fun _ hz => by by_contra h; exact hz (compactCauchyExtension_off f h)

theorem compactCauchyExtension_measurable {A : Set ℂ} (hA : IsCompact A) (f : C(A, ℂ)) :
    Measurable (compactCauchyExtension f) :=
  (MeasurableEmbedding.subtype_coe hA.isClosed.measurableSet).measurable_extend
    f.continuous.measurable measurable_const

theorem compactCauchyExtension_norm_le {A : Set ℂ} [CompactSpace A] (f : C(A, ℂ)) (z : ℂ) :
    ‖compactCauchyExtension f z‖ ≤ ‖f‖ := by
  by_cases hz : z ∈ A
  · rw [compactCauchyExtension_on f ⟨z, hz⟩]
    exact ContinuousMap.norm_coe_le_norm _ _
  · rw [compactCauchyExtension_off f hz, norm_zero]
    exact norm_nonneg _

variable {A : Set ℂ} (hA : IsCompact A) [CompactSpace A]
variable {B : Type*} [TopologicalSpace B] [CompactSpace B] (k : C(B, ℂ))
  (h : Disjoint A (range k))

include hA in
theorem compactCauchy_comap_finite : IsFiniteMeasure ((volume : Measure ℂ).comap (Subtype.val : A → ℂ)) := by
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtype_coe hA.isClosed.measurableSet).comap_apply]
  simpa only [Subtype.coe_image_univ] using hA.measure_lt_top (μ := (volume : Measure ℂ))

noncomputable def compactCauchyOperator : C(A, ℂ) →L[ℂ] C(B, ℂ) := by
  haveI := compactCauchy_comap_finite hA
  exact integralKernel (volume.comap (Subtype.val : A → ℂ))
    (regularCauchyKernel (⟨Subtype.val, continuous_subtype_val⟩ : C(A, ℂ)) k 1
      (ContinuousMap.const _ (-cauchyNormalization)) (by simpa using h))

include hA in
theorem compactCauchyOperator_isCompact : IsCompactOperator (compactCauchyOperator hA k h) := by
  haveI := compactCauchy_comap_finite hA
  exact regularCauchyOperator_isCompact _ _ _ _ _ _

include hA in
theorem compactCauchyOperator_apply (f : C(A, ℂ)) (b : B) :
    compactCauchyOperator hA k h f b = cauchyRightInverse (compactCauchyExtension f) (k b) := by
  haveI := compactCauchy_comap_finite hA
  unfold compactCauchyOperator
  rw [regularCauchyOperator_evaluation, cauchyRightInverse, cauchyTransform_eq_integral_sub]
  simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, ContinuousMap.one_apply, one_mul]
  rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A)
    (fun z hz => by rw [compactCauchyExtension_off f hz, mul_zero, mul_zero]),
    ← integral_subtype_comap hA.isClosed.measurableSet]
  congr 1
  funext a
  rw [compactCauchyExtension_on, ← neg_sub, inv_neg]
  ring

end OMA.Mo273178

end

section

open Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff BigOperators

universe u v

namespace OMA.Mo273178

section PatchParametrix

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]
variable {J : Type v} [Fintype J] (S : J → Set X) [∀ j, CompactSpace (S j)] (center : J → X)
variable (j : J) (A : Set ℂ) [CompactSpace A] (ρ : X → ℂ)
  (ha : MapsTo (chartAt ℂ (center j)).symm A (S j)) (hρ : Continuous ρ)
  (hat : A ⊆ (chartAt ℂ (center j)).target)

noncomputable def parametrixInputValue (f : surfaceCoefficients S center) (a : A) : ℂ :=
  ρ ((chartAt ℂ (center j)).symm a) * f.val j ⟨_, ha a.property⟩

noncomputable def parametrixInputMap (f : surfaceCoefficients S center) : C(A, ℂ) := by
  let e := chartAt ℂ (center j)
  have hc : Continuous (fun x : A => e.symm x) :=
    continuousOn_iff_continuous_domRestrict.mp (e.continuousOn_symm.mono hat)
  exact ⟨parametrixInputValue S center j A ρ ha f,
    (hρ.comp hc).mul ((f.val j).continuous.comp (hc.subtype_mk (fun x => ha x.property)))⟩

set_option maxHeartbeats 600000 in
noncomputable def parametrixInput : surfaceCoefficients S center →L[ℂ] C(A, ℂ) := by
  let F := parametrixInputMap S center j A ρ ha hρ hat
  let D : surfaceCoefficients S center →ₗ[ℂ] C(A, ℂ) :=
    { toFun := F
      map_add' := by
        intro f g
        ext a
        exact mul_add _ _ _
      map_smul' := by
        intro a f
        ext x
        change _ * (a * _) = a * (_ * _)
        exact mul_left_comm _ _ _ }
  let r : C(A, ℂ) := ⟨fun a => ρ ((chartAt ℂ (center j)).symm a),
    hρ.comp (continuousOn_iff_continuous_domRestrict.mp
      ((chartAt ℂ (center j)).continuousOn_symm.mono hat))⟩
  apply D.mkContinuous ‖r‖
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro a
  change ‖r a * f.val j ⟨_, ha a.property⟩‖ ≤ ‖r‖ * ‖f‖
  rw [norm_mul]
  exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ _)
    (surfaceCoefficients_norm_apply_le S center f j _) (norm_nonneg _) (norm_nonneg _)

theorem parametrixInput_apply (f : surfaceCoefficients S center) (a : A) :
    parametrixInput S center j A ρ ha hρ hat f a =
      ρ ((chartAt ℂ (center j)).symm a) * f.val j ⟨_, ha a.property⟩ := rfl

variable {B : Set X} [CompactSpace B]
  (hB : B ⊆ (chartAt ℂ (center j)).source)

noncomputable def parametrixCoordinates : C(B, ℂ) :=
  ⟨fun b => chartAt ℂ (center j) b,
   continuousOn_iff_continuous_domRestrict.mp ((chartAt ℂ (center j)).continuousOn.mono hB)⟩

theorem parametrixCoordinates_range :
    range (parametrixCoordinates center j hB) = chartAt ℂ (center j) '' B :=
  by
    ext z
    exact ⟨fun ⟨b, hb⟩ => ⟨b, b.property, hb⟩,
      fun ⟨x, hx, hz⟩ => ⟨⟨x, hx⟩, hz⟩⟩

variable (hA : IsCompact A)
  (hdisj : Disjoint A (range (parametrixCoordinates center j hB)))
  (hS : ∀ l, S l ⊆ (chartAt ℂ (center l)).source)
  (w : X → ℂ) (hw : ContinuousOn w (chartAt ℂ (center j)).source)
  (hs : tsupport w ⊆ interior B)

noncomputable def parametrixRemainder : surfaceCoefficients S center →L[ℂ]
    surfaceCoefficients S center :=
  (surfaceTransport S center hS (center j) hB w hw hs).comp
    ((compactCauchyOperator hA (parametrixCoordinates center j hB) hdisj).comp
      (parametrixInput S center j A ρ ha hρ hat))

theorem parametrixRemainder_isCompact :
    IsCompactOperator (parametrixRemainder S center j A ρ ha hρ hat hB hA hdisj hS w hw hs) := by
  dsimp only [parametrixRemainder]
  exact ((compactCauchyOperator_isCompact hA (parametrixCoordinates center j hB) hdisj).comp_clm (parametrixInput S center j A ρ ha hρ hat)).clm_comp
    (surfaceTransport S center hS (center j) hB w hw hs)

theorem parametrixRemainder_apply (f : surfaceCoefficients S center) (l : J) (x : S l) :
    (parametrixRemainder S center j A ρ ha hρ hat hB hA hdisj hS w hw hs f).val l x =
      (chartTransitionBar (center j) (center l) x * w x) *
        cauchyRightInverse (compactCauchyExtension (parametrixInput S center j A ρ ha hρ hat f))
          (chartAt ℂ (center j) x) := by
  change (surfaceTransport S center hS (center j) hB w hw hs
    (compactCauchyOperator hA (parametrixCoordinates center j hB) hdisj
      (parametrixInput S center j A ρ ha hρ hat f))).val l x = _
  by_cases hx : (x : X) ∈ interior B
  · rw [surfaceTransport_apply _ _ _ _ _ _ _ _ _ _ _ hx, compactCauchyOperator_apply]
    rfl
  · have hx' : (x : X) ∉ tsupport w := fun ht => hx (hs ht)
    rw [surfaceTransport_apply_of_notMem_tsupport _ _ _ _ _ _ _ _ _ _ _ hx',
      image_eq_zero_of_notMem_tsupport hx', mul_zero, zero_mul]

end PatchParametrix

end OMA.Mo273178

end

section

open Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff BigOperators

universe u v

namespace OMA.Mo273178

section SurfacePatch

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]
variable {J : Type v} [Fintype J] {K : Set X} (S : J → Set X)
  [∀ j, CompactSpace (S j)] (center : J → X) (j : J)

structure SurfacePatch (K : Set X) (S : J → Set X) (center : J → X) (j : J) where
  ρ : X → ℂ
  η : X → ℂ
  smoothρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ρ
  smoothη : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ η
  compactη : HasCompactSupport η
  supportη : tsupport η ⊆ (chartAt ℂ (center j)).source
  η_one : η =ᶠ[𝓝ˢ (tsupport ρ)] fun _ => 1
  source_in_S : K ∩ tsupport ρ ⊆ S j

namespace SurfacePatch

variable {S center j}

variable (p : SurfacePatch K S center j)

theorem ρ_sub_η : tsupport p.ρ ⊆ tsupport p.η := by
  intro x hx
  have he : p.η =ᶠ[𝓝 x] fun _ => 1 := nhds_le_nhdsSet hx p.η_one
  exact subset_tsupport _ (show p.η x ≠ 0 from by rw [he.self_of_nhds]; exact one_ne_zero)

theorem source_in_chart : K ∩ tsupport p.ρ ⊆ (chartAt ℂ (center j)).source :=
  fun _ hx => p.supportη (p.ρ_sub_η hx.2)

def A : Set ℂ := chartAt ℂ (center j) '' (K ∩ tsupport p.ρ)

theorem compactA (hK : IsCompact K) : IsCompact p.A :=
  (hK.inter_right isClosed_closure).image_of_continuousOn
    ((chartAt ℂ (center j)).continuousOn.mono p.source_in_chart)

theorem A_in_target : p.A ⊆ (chartAt ℂ (center j)).target := by
  rintro _ ⟨x, hx, rfl⟩
  exact (chartAt ℂ (center j)).map_source (p.source_in_chart hx)

theorem inverse_in_S : MapsTo (chartAt ℂ (center j)).symm p.A (S j) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [(chartAt ℂ (center j)).left_inv (p.source_in_chart hx)]
  exact p.source_in_S hx

noncomputable def input (hK : IsCompact K) (f : surfaceCoefficients S center) : C(p.A, ℂ) :=
  letI := isCompact_iff_compactSpace.mp (p.compactA hK)
  parametrixInput S center j p.A p.ρ p.inverse_in_S p.smoothρ.continuous p.A_in_target f

theorem input_on (hK : IsCompact K) (f : surfaceCoefficients S center)
    {x : X} (hx : x ∈ K ∩ tsupport p.ρ) :
    compactCauchyExtension (p.input hK f) (chartAt ℂ (center j) x) =
      p.ρ x * f.val j ⟨x, p.source_in_S hx⟩ := by
  let e := chartAt ℂ (center j)
  let y : p.A := ⟨e x, mem_image_of_mem e hx⟩
  rw [compactCauchyExtension_on (p.input hK f) y]
  have h := e.left_inv (p.source_in_chart hx)
  change p.ρ (e.symm (e x)) * f.val j ⟨e.symm (e x), _⟩ = _
  congr 1
  · exact congrArg p.ρ h
  · exact congrArg (f.val j) (Subtype.ext h)

theorem input_off (hK : IsCompact K) (f : surfaceCoefficients S center)
    {x : X} (hx : x ∈ (chartAt ℂ (center j)).source) (hxs : x ∉ tsupport p.ρ) :
    compactCauchyExtension (p.input hK f) (chartAt ℂ (center j) x) = 0 := by
  apply compactCauchyExtension_off
  rintro ⟨y, hy, he⟩
  exact hxs (((chartAt ℂ (center j)).injOn (p.source_in_chart hy) hx he) ▸ hy.2)

theorem input_smoothAt (hK : IsCompact K) {f : surfaceCoefficients S center}
    (hf : LocallySmoothCoefficients S center (interior K) f) {x : X}
    (hKx : x ∈ interior K) (hx : x ∈ (chartAt ℂ (center j)).source) :
    ContDiffAt ℝ ∞ (compactCauchyExtension (p.input hK f)) (chartAt ℂ (center j) x) := by
  let e := chartAt ℂ (center j)
  by_cases hr : x ∈ tsupport p.ρ
  · let y : S j := ⟨x, p.source_in_S ⟨interior_subset hKx, hr⟩⟩
    obtain ⟨W, F, hW, hxW, hF, he⟩ := hf j y hKx
    let V := e.target ∩ e.symm ⁻¹' (W ∩ interior K)
    have hV : IsOpen V := e.isOpen_inter_preimage_symm (hW.inter isOpen_interior)
    have hxV : e x ∈ V := ⟨e.map_source hx, by simpa only [mem_preimage, e.left_inv hx] using
      (show x ∈ W ∩ interior K from ⟨hxW, hKx⟩)⟩
    have hs : ContDiffOn ℝ ∞ ((p.ρ * F) ∘ e.symm) V :=
      contDiffOn_in_chart (hW.inter isOpen_interior)
        ((p.smoothρ.contMDiffOn).mul (hF.mono inter_subset_left)) (center j)
    apply (hs.contDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds hxV] with z hz
    have ht : z ∈ e.target := hz.1
    have hzW : e.symm z ∈ W ∩ interior K := hz.2
    have hzr : e.symm z ∈ e.source := e.map_target ht
    by_cases h : e.symm z ∈ tsupport p.ρ
    · rw [← e.right_inv ht, p.input_on hK f ⟨interior_subset hzW.2, h⟩, he _ hzW.1]
      simp only [Function.comp_apply, Pi.mul_apply, e.right_inv ht]
    · rw [← e.right_inv ht, p.input_off hK f hzr h]
      change 0 = p.ρ (e.symm (e (e.symm z))) * F (e.symm (e (e.symm z)))
      rw [e.left_inv hzr, image_eq_zero_of_notMem_tsupport h, zero_mul]
  · have hxA : e x ∉ p.A := by
      rintro ⟨y, hy, he⟩
      exact hr ((e.injOn (p.source_in_chart hy) hx he) ▸ hy.2)
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(p.compactA hK).isClosed.isOpen_compl.mem_nhds hxA] with z hz
    exact compactCauchyExtension_off _ hz

noncomputable def primitive (hK : IsCompact K) (f : surfaceCoefficients S center) : X → ℂ :=
  pullbackChart (center j) (cauchyRightInverse (compactCauchyExtension (p.input hK f)))

theorem primitive_regular (hK : IsCompact K) {f : surfaceCoefficients S center}
    (hf : LocallySmoothCoefficients S center (interior K) f) {x : X}
    (hKx : x ∈ interior K) (hx : x ∈ (chartAt ℂ (center j)).source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (p.primitive hK f) x ∧
      fixedDbar (center j) (p.primitive hK f) x =
        compactCauchyExtension (p.input hK f) (chartAt ℂ (center j) x) := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  letI := isCompact_iff_compactSpace.mp (p.compactA hK)
  let F := p.input hK f
  let e := chartAt ℂ (center j)
  let V := e.target ∩ e.symm ⁻¹' interior K
  have hV : IsOpen V := e.isOpen_inter_preimage_symm isOpen_interior
  have hs : ContDiffOn ℝ ∞ (compactCauchyExtension F) V := by
    intro z hz
    have h₁ : z ∈ e.target := hz.1
    have h₂ : e.symm z ∈ interior K := hz.2
    have hh := (p.input_smoothAt hK hf h₂ (e.map_target h₁)).contDiffWithinAt (s := V)
    change ContDiffWithinAt ℝ ∞ (compactCauchyExtension F) V (e (e.symm z)) at hh
    rwa [e.right_inv h₁] at hh
  have hxV : e x ∈ V :=
    ⟨e.map_source hx, by simpa only [mem_preimage, e.left_inv hx] using hKx⟩
  obtain ⟨hc, hd⟩ := cauchyRightInverse_regular (p.compactA hK) hV
    (compactCauchyExtension_measurable (p.compactA hK) F).aestronglyMeasurable
    (compactCauchyExtension_support F) (compactCauchyExtension_norm_le F) hs hxV
  refine ⟨?_, (fixedDbar_pullbackChart hx _).trans hd⟩
  have hs' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => cauchyRightInverse (compactCauchyExtension F) (e y)) x :=
    hc.contMDiffAt.comp x ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := center j)
      (n := ∞) x hx).contMDiffAt (e.open_source.mem_nhds hx))
  exact hs'.congr_of_eventuallyEq (pullbackChart_eventuallyEq hx _)

end SurfacePatch
end SurfacePatch
end OMA.Mo273178

end

section

open Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff BigOperators

universe u v

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]

theorem contMDiffOn_chartTransitionBar (i j : X) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartTransitionBar i j)
      ((chartAt ℂ i).source ∩ (chartAt ℂ j).source) := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  let f : X → ℂ := starRingEnd ℂ ∘ chartAt ℂ i
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (starRingEnd ℂ : ℂ → ℂ) :=
    Complex.conjCLE.contDiff.contMDiff
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (chartAt ℂ i).source :=
    hc.comp_contMDiffOn (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := i) (n := ∞))
  have hd := contMDiffOn_fixedDbar (chartAt ℂ i).open_source hf j
  refine (hd.mul (contMDiffOn_const (c := (-2 * Complex.I : ℂ)⁻¹))).congr ?_
  intro x hx
  have ht : fixedDbar j f x = chartTransitionBar i j x * fixedDbar i f x :=
    planarDbar_in_charts hx.1 hx.2 (mdifferentiableAt_conj_chart hx.1)
  change chartTransitionBar i j x = fixedDbar j f x * _
  rw [ht, fixedDbar_conj_chart hx.1, mul_inv_cancel_right₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]

theorem fixedDbar_mul {f g : X → ℂ} {q x : X}
    (hx : x ∈ (chartAt ℂ q).source)
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g x) :
    fixedDbar q (f * g) x = f x * fixedDbar q g x + g x * fixedDbar q f x := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  let e := chartAt ℂ q
  have ht := e.map_source hx
  have hc := (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := q) (n := ∞) (e x) ht)
    |>.contMDiffAt (e.open_target.mem_nhds ht)
  have hf' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f ∘ e.symm) (e x) :=
    (show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (e.symm (e x)) by rwa [e.left_inv hx]).comp _ hc
  have hg' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g ∘ e.symm) (e x) :=
    (show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (e.symm (e x)) by rwa [e.left_inv hx]).comp _ hc
  change planarDbar ((f ∘ e.symm) * (g ∘ e.symm)) (e x) =
    f x * planarDbar (g ∘ e.symm) (e x) + g x * planarDbar (f ∘ e.symm) (e x)
  simpa only [Function.comp_apply, e.left_inv hx] using
    planarDbar_mul (hf'.contDiffAt.differentiableAt (by simp)) (hg'.contDiffAt.differentiableAt (by simp))

section

variable {J : Type v} [Fintype J] {K : Set X} {S : J → Set X}
  [∀ j, CompactSpace (S j)] {center : J → X} {j : J}
  (p : SurfacePatch K S center j) (hK : IsCompact K)

namespace SurfacePatch

noncomputable def potential (f : surfaceCoefficients S center) : X → ℂ :=
  p.η * p.primitive hK f

theorem potential_smooth {f : surfaceCoefficients S center}
    (hf : LocallySmoothCoefficients S center (interior K) f) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (p.potential hK f) (interior K) := by
  intro x hx
  by_cases h : x ∈ tsupport p.η
  · exact (p.smoothη.contMDiffAt.mul (p.primitive_regular hK hf hx (p.supportη h)).1).contMDiffWithinAt
  · apply (contMDiffAt_const (c := (0 : ℂ))).contMDiffWithinAt.congr_of_eventuallyEq
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    change p.η y * p.primitive hK f y = 0
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    change p.η x * p.primitive hK f x = 0
    rw [image_eq_zero_of_notMem_tsupport h, zero_mul]

noncomputable def w : X → ℂ := chartDbar (center j) p.η

theorem w_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p.w :=
  contMDiff_chartDbar _ p.smoothη p.supportη

theorem w_tsupport : tsupport p.w ⊆ tsupport p.η := tsupport_chartDbar_subset _ _

theorem w_disjoint_ρ : Disjoint (tsupport p.w) (tsupport p.ρ) :=
  (chartDbar_disjoint_tsupport_of_one_nhds _ p.η_one).symm

theorem exists_output :
    ∃ B : Set X, IsCompact B ∧ tsupport p.w ⊆ interior B ∧
      B ⊆ (chartAt ℂ (center j)).source ∧ Disjoint B (tsupport p.ρ) := by
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  have ho : IsOpen ((chartAt ℂ (center j)).source \ (tsupport p.ρ)) :=
    (chartAt ℂ (center j)).open_source.sdiff isClosed_closure
  have hw : HasCompactSupport p.w := p.compactη.of_isClosed_subset isClosed_closure p.w_tsupport
  obtain ⟨B, hB, hi, hsub⟩ := exists_compact_between hw ho
    (fun x hx => ⟨p.supportη (p.w_tsupport hx), (Set.disjoint_left.mp p.w_disjoint_ρ hx)⟩)
  exact ⟨B, hB, hi, hsub.trans diff_subset, Set.disjoint_left.mpr fun x hx hρ => (hsub hx).2 hρ⟩

variable (hS : ∀ l, S l ⊆ (chartAt ℂ (center l)).source)

include hS in
theorem has_remainder :
    ∃ R : surfaceCoefficients S center →L[ℂ] surfaceCoefficients S center,
      IsCompactOperator R ∧ ∀ f l (x : S l),
        (R f).val l x = chartTransitionBar (center j) (center l) x * p.w x *
          cauchyRightInverse (compactCauchyExtension (p.input hK f)) (chartAt ℂ (center j) x) := by
  obtain ⟨B, hB, hw, hsub, hdis⟩ := p.exists_output
  letI := isCompact_iff_compactSpace.mp hB
  letI := isCompact_iff_compactSpace.mp (p.compactA hK)
  have hd : Disjoint p.A (range (parametrixCoordinates center j hsub)) := by
    rw [parametrixCoordinates_range]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy := (chartAt ℂ (center j)).injOn (hsub hy) (p.source_in_chart hx) he
    exact Set.disjoint_left.mp hdis (hxy ▸ hy) hx.2
  refine ⟨_, parametrixRemainder_isCompact S center j p.A p.ρ p.inverse_in_S p.smoothρ.continuous
      p.A_in_target hsub (p.compactA hK) hd hS p.w p.w_smooth.continuous.continuousOn hw, ?_⟩
  exact parametrixRemainder_apply S center j p.A p.ρ p.inverse_in_S p.smoothρ.continuous
    p.A_in_target hsub (p.compactA hK) hd hS p.w p.w_smooth.continuous.continuousOn hw

end SurfacePatch
end
end OMA.Mo273178

namespace OMA.Mo273178
open Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff BigOperators

universe u' v'

variable {X : Type u'} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]
variable {J : Type v'} [Fintype J] {K : Set X} {S : J → Set X}
  [∀ j, CompactSpace (S j)] {center : J → X} {j : J}
namespace SurfacePatch

variable (p : SurfacePatch K S center j) (hK : IsCompact K)
  (hS : ∀ l, S l ⊆ (chartAt ℂ (center l)).source)

include hS in
set_option maxHeartbeats 600000 in
theorem potential_derivative {f : surfaceCoefficients S center}
    (hf : LocallySmoothCoefficients S center (interior K) f)
    (l : J) (x : S l) (hx : (x : X) ∈ interior K) :
    fixedDbar (center l) (p.potential hK f) x =
      p.ρ x * f.val l x + chartTransitionBar (center j) (center l) x * p.w x *
        cauchyRightInverse (compactCauchyExtension (p.input hK f)) (chartAt ℂ (center j) x) := by
  by_cases he : (x : X) ∈ tsupport p.η
  · have hq := p.supportη he
    obtain ⟨hs, hd⟩ := p.primitive_regular hK hf hx hq
    have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p.potential hK f) x :=
      (p.smoothη.contMDiffAt.mul hs).mdifferentiableAt (by simp)
    have hpr := pullbackChart_of_mem hq (cauchyRightInverse (compactCauchyExtension (p.input hK f)))
    change p.primitive hK f x = _ at hpr
    have htr : fixedDbar (center l) (p.potential hK f) x =
        chartTransitionBar (center j) (center l) x * fixedDbar (center j) (p.potential hK f) x :=
      planarDbar_in_charts hq (hS l x.property) hm
    rw [htr, SurfacePatch.potential, fixedDbar_mul hq p.smoothη.contMDiffAt hs, hd]
    rw [show fixedDbar (center j) p.η x = p.w x from (chartDbar_of_mem hq _).symm, hpr]
    by_cases hr : (x : X) ∈ tsupport p.ρ
    · have hxr : (x : X) ∈ K ∩ tsupport p.ρ := ⟨interior_subset hx, hr⟩
      have hv : p.η =ᶠ[𝓝 (x : X)] fun _ => 1 := nhds_le_nhdsSet hr p.η_one
      rw [p.input_on hK f hxr, hv.self_of_nhds, one_mul,
        surfaceCoefficients_trans S center f j l (p.source_in_S hxr) x.property]
      ring
    · rw [p.input_off hK f hq hr, image_eq_zero_of_notMem_tsupport hr, mul_zero, zero_mul, zero_add]
      ring
  · have hv : p.potential hK f =ᶠ[𝓝 (x : X)] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds he] with y hy
      change p.η y * p.primitive hK f y = _
      simp [image_eq_zero_of_notMem_tsupport hy]
    have hw : (x : X) ∉ tsupport p.w := fun h => he (p.w_tsupport h)
    have hr : (x : X) ∉ tsupport p.ρ := fun h => he (p.ρ_sub_η h)
    rw [fixedDbar_eq_of_eventuallyEq (hS l x.property) hv, fixedDbar_const,
      image_eq_zero_of_notMem_tsupport hw, image_eq_zero_of_notMem_tsupport hr,
      zero_mul, mul_zero, zero_mul, add_zero]

theorem potential_bound :
    ∃ b ≥ (0 : ℝ), ∀ f x, ‖p.potential hK f x‖ ≤ b * ‖f‖ := by
  letI := isCompact_iff_compactSpace.mp (p.compactA hK)
  let e := chartAt ℂ (center j)
  have hL : IsCompact (e '' tsupport p.η) :=
    p.compactη.image_of_continuousOn (e.continuousOn.mono p.supportη)
  obtain ⟨C, hC, hnorm⟩ := cauchyTransform_norm_le_on_compact (p.compactA hK) hL
  obtain ⟨M, hM⟩ := p.compactη.exists_bound_of_continuous p.smoothη.continuous
  let F := parametrixInput S center j p.A p.ρ p.inverse_in_S p.smoothρ.continuous p.A_in_target
  refine ⟨max M 0 * ‖cauchyNormalization‖ * C * ‖F‖, by positivity, ?_⟩
  intro f x
  by_cases hx : x ∈ tsupport p.η
  · have hpr := pullbackChart_of_mem (p.supportη hx)
      (cauchyRightInverse (compactCauchyExtension (p.input hK f)))
    have hs := hnorm (compactCauchyExtension (p.input hK f)) ‖F f‖
      (compactCauchyExtension_measurable (p.compactA hK) _).aestronglyMeasurable
      (compactCauchyExtension_support _) (compactCauchyExtension_norm_le _) (e x)
      (mem_image_of_mem _ hx)
    change ‖p.η x * pullbackChart (center j) (cauchyRightInverse (compactCauchyExtension (p.input hK f))) x‖ ≤ _
    rw [hpr, cauchyRightInverse, norm_mul, norm_mul, ← mul_assoc]
    calc
      _ ≤ (max M 0 * ‖cauchyNormalization‖) * (C * ‖F f‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _))
          hs (norm_nonneg _) (by positivity)
      _ ≤ (max M 0 * ‖cauchyNormalization‖) * (C * (‖F‖ * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (F.le_opNorm f) hC) (by positivity)
      _ = _ := by ring
  · change ‖p.η x * p.primitive hK f x‖ ≤ _
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero]
    positivity

include hS in
set_option maxHeartbeats 700000 in
theorem remainder_smooth
    (R : surfaceCoefficients S center →L[ℂ] surfaceCoefficients S center)
    (hR : ∀ f l (x : S l), (R f).val l x =
      chartTransitionBar (center j) (center l) x * p.w x *
        cauchyRightInverse (compactCauchyExtension (p.input hK f)) (chartAt ℂ (center j) x))
    (V : Set X) (f : surfaceCoefficients S center) :
    LocallySmoothCoefficients S center V (R f) := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  letI := isCompact_iff_compactSpace.mp (p.compactA hK)
  intro l x _
  by_cases h : (x : X) ∈ tsupport p.w
  · let e := chartAt ℂ (center j)
    let W := (e.source ∩ (chartAt ℂ (center l)).source) ∩ e ⁻¹' p.Aᶜ
    have hW : IsOpen W := by
      simpa only [W, inter_assoc, inter_left_comm, inter_comm] using
        (e.isOpen_inter_preimage (p.compactA hK).isClosed.isOpen_compl).inter
          (chartAt ℂ (center l)).open_source
    have hxq : (x : X) ∈ e.source := p.supportη (p.w_tsupport h)
    have hxA : e x ∉ p.A := by
      rintro ⟨y, hy, he⟩
      have hxy := e.injOn (p.source_in_chart hy) hxq he
      exact Set.disjoint_left.mp p.w_disjoint_ρ h (hxy ▸ hy.2)
    let F := compactCauchyExtension (p.input hK f)
    have hi : Integrable F := by
      letI : IsFiniteMeasure (volume.restrict p.A) := ⟨by
        simpa only [Measure.restrict_apply_univ] using
          (p.compactA hK).measure_lt_top (μ := (volume : Measure ℂ))⟩
      have hs := compactCauchyExtension_support (p.input hK f)
      have hm : AEStronglyMeasurable F volume := (compactCauchyExtension_measurable (p.compactA hK) (p.input hK f)).aestronglyMeasurable
      have hn := compactCauchyExtension_norm_le (p.input hK f)
      have h' : Integrable (p.A.indicator F) := IntegrableOn.integrable_indicator
        ((integrable_const (μ := volume.restrict p.A) ‖p.input hK f‖).mono' hm.restrict
          (Eventually.of_forall hn)) (p.compactA hK).isClosed.measurableSet
      rwa [indicator_eq_self.mpr hs] at h'
    have han := cauchyTransform_analytic_off_compact (p.compactA hK) hi (compactCauchyExtension_support _)
    have hcs : ContDiffOn ℝ ∞ (cauchyRightInverse F) p.Aᶜ := by
      intro z hz
      exact ((contDiffAt_const).mul ((han z hz).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
    have hchart : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e W :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := center j) (n := ∞)).mono
        (fun _ hy => hy.1.1)
    have ht := (contMDiffOn_chartTransitionBar (center j) (center l)).mono
      (show W ⊆ _ from inter_subset_left)
    refine ⟨W, fun y => chartTransitionBar (center j) (center l) y * p.w y *
      cauchyRightInverse F (e y), hW, ⟨⟨hxq, hS l x.property⟩, hxA⟩, ?_, fun y _ => hR f l y⟩
    exact (ht.mul p.w_smooth.contMDiffOn).mul (hcs.contMDiffOn.comp hchart (fun y hy => hy.2))
  · let W := (tsupport p.w)ᶜ
    refine ⟨W, fun _ => 0, isClosed_closure.isOpen_compl, h, contMDiffOn_const, ?_⟩
    intro y hy
    rw [hR, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul]

end SurfacePatch
end OMA.Mo273178

end

section

open Set Filter Topology Function
open scoped Manifold ContDiff BigOperators

universe u v

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]

theorem exists_partitioned_patches [SecondCountableTopology X] {K : Set X} (hK : IsCompact K) :
    ∃ (J : Type u) (inst : Fintype J) (center : J → X) (S : J → Set X),
      letI := inst
      (∀ j, IsCompact (S j)) ∧ (∀ j, S j ⊆ (chartAt ℂ (center j)).source) ∧
      (∀ j, S j ⊆ K) ∧ (∀ x ∈ K, ∃ j, x ∈ S j) ∧
      ∃ P : ∀ j, SurfacePatch K S center j, ∀ x ∈ K, ∑ j, (P j).ρ x = 1 := by
  classical
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  obtain ⟨J, inst, center, ρ, η, hsum, hcut⟩ := exists_finite_chart_cutoffs hK
  letI := inst
  let S (j : J) := K ∩ tsupport (η j)
  have he (j : J) : tsupport (fun x => ((η j x : ℝ) : ℂ)) = tsupport (η j) := by
    unfold tsupport
    congr 1
    ext x
    simp
  refine ⟨J, inst, center, S, fun j => hK.inter_right isClosed_closure,
    fun j _ h => (hcut j).2.2.1 h.2, fun j => inter_subset_left, ?_, ?_⟩
  · intro x hx
    have hn : ∃ j, ρ j x ≠ 0 := by
      by_contra! h
      simpa [h] using hsum x hx
    obtain ⟨j, hj⟩ := hn
    have hs : x ∈ tsupport (ρ j) := subset_tsupport _ hj
    have hev : (fun y => η j y) =ᶠ[𝓝 x] fun _ => 1 := nhds_le_nhdsSet hs (hcut j).2.2.2
    have hη := hev.self_of_nhds
    exact ⟨j, hx, subset_tsupport _ (by change η j x ≠ 0; exact hη.trans_ne one_ne_zero)⟩
  · let P (j : J) : SurfacePatch K S center j := {
      ρ := fun x => (ρ j x : ℂ)
      η := fun x => (η j x : ℂ)
      smoothρ := Complex.ofRealCLM.contDiff.contMDiff.comp (ρ j).contMDiff
      smoothη := Complex.ofRealCLM.contDiff.contMDiff.comp (η j).contMDiff
      compactη := by simpa only [HasCompactSupport, he] using (hcut j).2.1
      supportη := by rw [he]; exact (hcut j).2.2.1
      η_one := by
        have hr : tsupport (fun x => ((ρ j x : ℝ) : ℂ)) = tsupport (ρ j) := by
          unfold tsupport
          congr 1
          ext x
          simp
        rw [hr]
        filter_upwards [(hcut j).2.2.2] with x hx
        simp [hx]
      source_in_S := by
        intro x hx
        refine ⟨hx.1, ?_⟩
        have hh : x ∈ tsupport (ρ j) := by
          convert hx.2 using 1
          unfold tsupport
          congr 1
          ext y
          simp
        have hev : (fun y => η j y) =ᶠ[𝓝 x] fun _ => 1 := nhds_le_nhdsSet hh (hcut j).2.2.2
        have h := hev.self_of_nhds
        exact subset_tsupport _ (by change η j x ≠ 0; exact h.trans_ne one_ne_zero) }
    refine ⟨P, fun x hx => ?_⟩
    change ∑ i, ((ρ i x : ℝ) : ℂ) = 1
    exact_mod_cast hsum x hx

end OMA.Mo273178

end

section

open Set Filter Function Topology MeasureTheory
open scoped ContDiff

namespace OMA.Mo273178

variable {A : Set ℂ} (hA : IsCompact A) [CompactSpace A]
variable {B : Type*} [TopologicalSpace B] [CompactSpace B]
  (k : C(B, ℂ)) (hd : Disjoint A (range k))
  (L : C(B, ℂ) →L[ℂ] ℂ)

noncomputable def cauchyDualDensity (z : ℂ) : ℂ :=
  -cauchyNormalization * L (cauchyFamily k 1 z)

theorem cauchyDualDensity_analytic :
    AnalyticOnNhd ℂ (cauchyDualDensity k L) (range k)ᶜ :=
  analyticOnNhd_const.mul (apply_cauchyFamily_analyticOnNhd k 1 L)

include hA in
theorem compactCauchyOperator_apply_dual (f : C(A, ℂ)) :
    L (compactCauchyOperator hA k hd f) =
      ∫ z, compactCauchyExtension f z * cauchyDualDensity k L z := by
  haveI := compactCauchy_comap_finite hA
  let K := regularCauchyKernel (⟨Subtype.val, continuous_subtype_val⟩ : C(A, ℂ)) k 1
    (ContinuousMap.const _ (-cauchyNormalization)) (by simpa using hd)
  have hi := integrable_kernel ((volume : Measure ℂ).comap (Subtype.val : A → ℂ)) K f
  change L (∫ a, f a • K a ∂volume.comap (Subtype.val : A → ℂ)) = _
  rw [← L.integral_comp_comm hi, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A)
    (fun z hz => by rw [compactCauchyExtension_off f hz, zero_mul]), ← integral_subtype_comap hA.isClosed.measurableSet]
  congr 1
  funext a
  simp only [K, regularCauchyKernel, ContinuousMap.coe_mk, ContinuousMap.const_apply, map_smul,
    smul_eq_mul, compactCauchyExtension_on, cauchyDualDensity]

noncomputable def restrictComplexContinuous (A : Set ℂ) (g : C(ℂ, ℂ)) : C(A, ℂ) :=
  ⟨fun a => g a, g.continuous.comp continuous_subtype_val⟩

theorem compactCauchyExtension_restrictComplexContinuous (g : C(ℂ, ℂ))
    (hg : support g ⊆ A) :
    compactCauchyExtension (restrictComplexContinuous A g) = g := by
  funext z
  by_cases hz : z ∈ A
  · exact compactCauchyExtension_on _ (⟨z, hz⟩ : A)
  · rw [compactCauchyExtension_off _ hz, notMem_support.mp (fun hs => hz (hg hs))]

include hA in
theorem compactCauchyOperator_dual_propagate {U V : Set ℂ}
    (hU : IsPreconnected U) (hUA : U ⊆ A)
    (hV : IsOpen V) (hVU : V ⊆ U) (hVne : V.Nonempty)
    (hvan : ∀ (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g), HasCompactSupport g → tsupport g ⊆ V →
      L (compactCauchyOperator hA k hd
        (restrictComplexContinuous A ⟨fun z => (g z : ℂ), Complex.continuous_ofReal.comp hg.continuous⟩)) = 0)
    (g : C(ℂ, ℂ)) (hg : support g ⊆ U) :
    L (compactCauchyOperator hA k hd (restrictComplexContinuous A g)) = 0 := by
  have hUdis : U ⊆ (range k)ᶜ :=
    fun z hz hr => Set.disjoint_left.mp hd (hUA hz) hr
  have he := analytic_eqOn_zero_of_local_annihilation
    ((cauchyDualDensity_analytic k L).mono hUdis) hU hV hVU hVne
  have hh : EqOn (cauchyDualDensity k L) 0 U := he (fun a ha hac hsa => by
    let b : C(ℂ, ℂ) := ⟨fun z => (a z : ℂ), Complex.continuous_ofReal.comp ha.continuous⟩
    have hab : support b ⊆ A := fun z hz =>
      hUA (hVU (hsa (subset_tsupport a (by simpa [b] using hz))))
    have h := hvan a ha hac hsa
    change L (compactCauchyOperator hA k hd (restrictComplexContinuous A b)) = 0 at h
    rwa [compactCauchyOperator_apply_dual, compactCauchyExtension_restrictComplexContinuous b hab] at h)
  rw [compactCauchyOperator_apply_dual,
    compactCauchyExtension_restrictComplexContinuous g (hg.trans hUA)]
  have hzero : (fun z => g z * cauchyDualDensity k L z) = 0 := by
    funext z
    by_cases hz : z ∈ U
    · simpa only [hh hz, Pi.zero_apply, mul_zero]
    · rw [notMem_support.mp (fun hs => hz (hg hs)), zero_mul, Pi.zero_apply]
  rw [hzero]
  exact integral_zero _ _

end OMA.Mo273178

end

section

open Set Filter Function Topology MeasureTheory
open scoped ContDiff Manifold BigOperators

universe u v

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]
variable {J : Type v} [Fintype J] (S : J → Set X) [∀ j, CompactSpace (S j)] (center : J → X)
  (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)
variable (q : X) {g : X → ℂ}

noncomputable def chartTest (hg : Continuous g) (hgc : HasCompactSupport g)
    (hs : tsupport g ⊆ (chartAt ℂ q).source) : surfaceCoefficients S center := by
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  let h := exists_compact_between hgc (chartAt ℂ q).open_source hs
  let B := h.choose
  have hB := h.choose_spec
  letI := isCompact_iff_compactSpace.mp hB.1
  exact surfaceTransport S center hS q hB.2.2 g hg.continuousOn hB.2.1 1

theorem chartTest_apply (hg : Continuous g) (hgc : HasCompactSupport g)
    (hs : tsupport g ⊆ (chartAt ℂ q).source) (l : J) (x : S l) :
    (chartTest S center hS q hg hgc hs).val l x = chartTransitionBar q (center l) x * g x := by
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  let h := exists_compact_between hgc (chartAt ℂ q).open_source hs
  let B := h.choose
  have hB := h.choose_spec
  letI := isCompact_iff_compactSpace.mp hB.1
  change (surfaceTransport S center hS q hB.2.2 g hg.continuousOn hB.2.1 (1 : C(B, ℂ))).val l x = _
  have hi := hB.2.1
  by_cases hx : (x : X) ∈ interior B
  · rw [surfaceTransport_apply _ _ _ _ _ _ _ _ _ _ _ hx, ContinuousMap.one_apply, mul_one]
  · have hx' : (x : X) ∉ tsupport g := fun hn => hx (hi hn)
    rw [surfaceTransport_apply_of_notMem_tsupport _ _ _ _ _ _ _ _ _ _ _ hx',
      image_eq_zero_of_notMem_tsupport hx', mul_zero]

theorem chartTest_zero_of_support_disjoint (hg : Continuous g) (hgc : HasCompactSupport g)
    (hs : tsupport g ⊆ (chartAt ℂ q).source) (h : ∀ l, Disjoint (S l) (tsupport g)) :
    chartTest S center hS q hg hgc hs = 0 := by
  apply Subtype.ext
  funext l
  ext x
  rw [chartTest_apply, image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp (h l) x.property),
    mul_zero]
  rfl

theorem chartTest_eq_of_change_chart (q' : X) {g' : X → ℂ}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hs : tsupport g ⊆ (chartAt ℂ q).source)
    (hg' : Continuous g') (hgc' : HasCompactSupport g')
    (hs' : tsupport g' ⊆ (chartAt ℂ q').source)
    (hss : tsupport g ⊆ (chartAt ℂ q').source)
    (he : ∀ x, g' x = chartTransitionBar q q' x * g x) :
    chartTest S center hS q hg hgc hs = chartTest S center hS q' hg' hgc' hs' := by
  apply Subtype.ext
  funext l
  ext x
  rw [chartTest_apply, chartTest_apply, he]
  by_cases hx : (x : X) ∈ tsupport g
  · rw [← mul_assoc, chartTransitionBar_comp (hs hx) (hss hx) (hS l x.property)]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero, mul_zero]

end OMA.Mo273178

end

section

open Set Filter Function Topology MeasureTheory
open scoped ContDiff Manifold BigOperators

universe u v

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]
variable {J : Type v} [Fintype J] (S : J → Set X) [∀ j, CompactSpace (S j)] (center : J → X)
  (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)
variable (q : X) {A : Set ℂ} (hA : IsCompact A) [CompactSpace A]
  (hAq : A ⊆ (chartAt ℂ q).target) (η : X → ℂ)
  (hη : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ η)
  (hηc : HasCompactSupport η) (hηq : tsupport η ⊆ (chartAt ℂ q).source)
  (hone : η =ᶠ[𝓝ˢ ((chartAt ℂ q).symm '' A)] fun _ => 1)

noncomputable def chartOutputCoordinates {B : Set X}
    (hB : B ⊆ (chartAt ℂ q).source) : C(B, ℂ) :=
  ⟨fun b => chartAt ℂ q b,
    continuousOn_iff_continuous_domRestrict.mp ((chartAt ℂ q).continuousOn.mono hB)⟩

theorem chartOutputCoordinates_range {B : Set X}
    (hB : B ⊆ (chartAt ℂ q).source) :
    range (chartOutputCoordinates q hB) = chartAt ℂ q '' B := by
  ext z
  exact ⟨fun ⟨b, hb⟩ => ⟨b, b.property, hb⟩,
    fun ⟨x, hx, hz⟩ => ⟨⟨x, hx⟩, hz⟩⟩

include hA hAq hηc hηq hone in
theorem exists_chartTest_output :
    ∃ B : Set X, ∃ (hB : IsCompact B) (hBq : B ⊆ (chartAt ℂ q).source),
      tsupport (chartDbar q η) ⊆ interior B ∧ Disjoint A (range (chartOutputCoordinates q hBq)) := by
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  let e := chartAt ℂ q
  let C := e.symm '' A
  have hC : IsCompact C := hA.image_of_continuousOn (e.continuousOn_symm.mono hAq)
  have hw := tsupport_chartDbar_subset q η
  have hd := chartDbar_disjoint_tsupport_of_one_nhds q hone
  have hc : HasCompactSupport (chartDbar q η) := hηc.of_isClosed_subset isClosed_closure hw
  obtain ⟨B, hB, hi, hsub⟩ := exists_compact_between hc
    (e.open_source.sdiff hC.isClosed)
    (show tsupport (chartDbar q η) ⊆ e.source \ C from
      fun x hx => ⟨hηq (hw hx), fun hz => Set.disjoint_left.mp hd hz hx⟩)
  have hs : B ⊆ e.source := hsub.trans diff_subset
  refine ⟨B, hB, hs, hi, ?_⟩
  rw [chartOutputCoordinates_range]
  apply Set.disjoint_left.mpr
  rintro t ht ⟨b, hb, rfl⟩
  exact (hsub hb).2 ⟨e b, ht, e.left_inv (hs hb)⟩

theorem cauchyRightInverse_smooth_support (g : C(ℂ, ℂ)) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (cauchyRightInverse g) ∧ ∀ z, planarDbar (cauchyRightInverse g) z = g z := by
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous g.continuous
  have hr (z : ℂ) := cauchyRightInverse_regular hgc isOpen_univ
    g.continuous.measurable.aestronglyMeasurable (subset_tsupport g) hM hg.contDiffOn
    (mem_univ z)
  exact ⟨contDiff_iff_contDiffAt.mpr (fun z => (hr z).1), fun z => (hr z).2⟩

noncomputable def chartTestPotential (g : C(ℂ, ℂ)) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) : smoothPotentials (X := X) := by
  let F := pullbackChart q (cauchyRightInverse g)
  refine ⟨η * F, ?_⟩
  change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (η * F)
  apply contMDiff_of_tsupport
  intro x hx
  have hsub : support (η * F) ⊆ support η := by
    intro y hy
    exact fun h => hy (by change η y * F y = 0; rw [h, zero_mul])
  have hxs : x ∈ (chartAt ℂ q).source := hηq (closure_mono hsub hx)
  have hf := (contMDiffOn_pullbackChart (q := q) isOpen_univ
    (cauchyRightInverse_smooth_support g hg hgc).1.contDiffOn x
    ⟨hxs, mem_univ _⟩).contMDiffAt (by simpa only [preimage_univ, inter_univ] using
      (chartAt ℂ q).open_source.mem_nhds hxs)
  exact hη.contMDiffAt.mul hf

include hηq in
theorem chartTestPotential_support (g : C(ℂ, ℂ)) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    tsupport (chartTestPotential q η hη hηq g hg hgc).val ⊆ tsupport η :=
  closure_mono fun y hy => show y ∈ support η from fun h => hy (by
    change η y * pullbackChart q (cauchyRightInverse g) y = 0
    rw [h, zero_mul])

include hone in
set_option maxHeartbeats 900000 in
theorem chartTestPotential_derivative
    {B : Set X} [CompactSpace B] (hBq : B ⊆ (chartAt ℂ q).source)
    (hBi : tsupport (chartDbar q η) ⊆ interior B)
    (hd : Disjoint A (range (chartOutputCoordinates q hBq)))
    (g : C(ℂ, ℂ)) (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ A) :
    let hgc : HasCompactSupport g := hA.of_isClosed_subset isClosed_closure hgs
    let G := pullbackChart q g
    potentialDerivative S center hS (chartTestPotential q η hη hηq g hg hgc) =
      chartTest S center hS q
        (contMDiff_pullbackChart hA hAq hg ((subset_tsupport g).trans hgs)).continuous
        (hasCompactSupport_pullbackChart hA hAq ((subset_tsupport g).trans hgs))
        ((tsupport_pullbackChart_subset hA hAq ((subset_tsupport g).trans hgs)).trans
          (image_subset_iff.mpr fun y hy => (chartAt ℂ q).map_target (hAq hy))) +
      surfaceTransport S center hS q hBq (chartDbar q η)
        (contMDiff_chartDbar q hη hηq).continuous.continuousOn hBi
        (compactCauchyOperator hA (chartOutputCoordinates q hBq) hd (restrictComplexContinuous A g)) := by
  dsimp only
  let e := chartAt ℂ q
  let F := pullbackChart q (cauchyRightInverse g)
  have hgc : HasCompactSupport g := hA.of_isClosed_subset isClosed_closure hgs
  let E := compactCauchyOperator hA (chartOutputCoordinates q hBq) hd (restrictComplexContinuous A g)
  let W := surfaceTransport S center hS q hBq (chartDbar q η)
        (contMDiff_chartDbar q hη hηq).continuous.continuousOn hBi E
  apply Subtype.ext
  funext l
  ext x
  rw [potentialDerivative_apply]
  change fixedDbar (center l) (η * F) x = _ + W.val l x
  rw [chartTest_apply]
  have hW : W.val l x = chartTransitionBar q (center l) x * chartDbar q η x *
        cauchyRightInverse g (e x) := by
    by_cases h : (x : X) ∈ interior B
    · unfold W
      rw [surfaceTransport_apply _ _ _ _ _ _ _ _ _ _ _ h, compactCauchyOperator_apply,
        compactCauchyExtension_restrictComplexContinuous g ((subset_tsupport g).trans hgs)]
      rfl
    · have h' : (x : X) ∉ tsupport (chartDbar q η) := fun hh => h (hBi hh)
      unfold W
      rw [surfaceTransport_apply_of_notMem_tsupport _ _ _ _ _ _ _ _ _ _ _ h',
        image_eq_zero_of_notMem_tsupport h', mul_zero, zero_mul]
  rw [hW]
  by_cases hx : (x : X) ∈ e.source
  · have hx' : (x : X) ∈ (chartAt ℂ q).source := hx
    have hf := (contMDiffOn_pullbackChart (q := q) isOpen_univ
      (cauchyRightInverse_smooth_support g hg hgc).1.contDiffOn x
      ⟨hx, mem_univ _⟩).contMDiffAt (by simpa only [preimage_univ, inter_univ] using e.open_source.mem_nhds hx)
    have hder : fixedDbar (center l) (η * F) x =
        chartTransitionBar q (center l) x * fixedDbar q (η * F) x :=
      planarDbar_in_charts hx' (hS l x.property) ((hη.contMDiffAt.mul hf).mdifferentiableAt (by simp))
    rw [hder, fixedDbar_mul hx' hη.contMDiffAt hf, show fixedDbar q F x = _ from fixedDbar_pullbackChart hx' _,
      (cauchyRightInverse_smooth_support g hg hgc).2, pullbackChart_of_mem hx',
      ← chartDbar_of_mem hx', pullbackChart_of_mem hx']
    have heq : η x * g (e x) = g (e x) := by
      by_cases hz : e x ∈ A
      · have hy : (x : X) ∈ e.symm '' A := ⟨e x, hz, e.left_inv hx⟩
        have hH : η =ᶠ[𝓝 (x : X)] fun _ => 1 := nhds_le_nhdsSet hy hone
        rw [hH.self_of_nhds, one_mul]
      · rw [notMem_support.mp (fun hh => hz (hgs (subset_tsupport g hh))), mul_zero]
    rw [heq]
    change _ = _ + chartTransitionBar q (center l) x * chartDbar q η x *
      cauchyRightInverse g ((chartAt ℂ q) x)
    ring
  · have hn : (x : X) ∉ tsupport η := fun ht => hx (hηq ht)
    have he : η * F =ᶠ[𝓝 (x : X)] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      change η y * F y = 0
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [fixedDbar_eq_of_eventuallyEq (hS l x.property) he, fixedDbar_const,
      pullbackChart_of_notMem hx, chartDbar_of_notMem hx]
    simp

end OMA.Mo273178

end

section

open Set Filter Function Topology MeasureTheory
open scoped ContDiff Manifold BigOperators

universe u v

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X] [SecondCountableTopology X]
variable {J : Type v} [Fintype J] (S : J → Set X) [∀ j, CompactSpace (S j)] (center : J → X)
  (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)
variable (q : X) {A : Set ℂ} (hA : IsCompact A)
  (hAq : A ⊆ (chartAt ℂ q).target)

noncomputable def planarChartTest (g : C(ℂ, ℂ)) (hg : ContDiff ℝ ∞ g)
    (hgs : tsupport g ⊆ A) : surfaceCoefficients S center :=
  chartTest S center hS q
    (contMDiff_pullbackChart hA hAq hg ((subset_tsupport g).trans hgs)).continuous
    (hasCompactSupport_pullbackChart hA hAq ((subset_tsupport g).trans hgs))
    ((tsupport_pullbackChart_subset hA hAq ((subset_tsupport g).trans hgs)).trans
      (image_subset_iff.mpr fun y hy => (chartAt ℂ q).map_target (hAq hy)))

include hS in
set_option maxHeartbeats 1000000 in
theorem chartTest_propagate {W : Set X} (hW : IsOpen W)
    (hAW : (chartAt ℂ q).symm '' A ⊆ W)
    {U V : Set ℂ} (hU : IsPreconnected U) (hUA : U ⊆ A)
    (hV : IsOpen V) (hVU : V ⊆ U) (hVne : V.Nonempty)
    (Λ : surfaceCoefficients S center →L[ℂ] ℂ)
    (hΛ : ∀ m : smoothPotentials (X := X),
      tsupport m.val ⊆ W → Λ (potentialDerivative S center hS m) = 0)
    (hv : ∀ (g : C(ℂ, ℂ)) (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ V),
      Λ (planarChartTest S center hS q hA hAq g hg (hs.trans (hVU.trans hUA))) = 0) :
    ∀ (g : C(ℂ, ℂ)) (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ U),
      Λ (planarChartTest S center hS q hA hAq g hg (hs.trans hUA)) = 0 := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let e := chartAt ℂ q
  have hC := hA.image_of_continuousOn (e.continuousOn_symm.mono hAq)
  have hCs : e.symm '' A ⊆ e.source :=
    image_subset_iff.mpr fun _ hz => e.map_target (hAq hz)
  obtain ⟨η, hη, hηc, hηWs, hone⟩ :=
    exists_smooth_cutoff_mul hC (hW.inter e.open_source)
      (subset_inter hAW hCs)
      (contMDiffOn_const (c := (1 : ℂ)))
  have hηq := hηWs.trans inter_subset_right
  obtain ⟨B, hB, hBq, hBi, hd⟩ := exists_chartTest_output q hA hAq η hηc hηq hone
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let T := surfaceTransport S center hS q hBq (chartDbar q η)
      (contMDiff_chartDbar q hη hηq).continuous.continuousOn hBi
  let L := Λ.comp T
  have hrel (g : C(ℂ, ℂ)) (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ A) :
      Λ (planarChartTest S center hS q hA hAq g hg hgs) +
        L (compactCauchyOperator hA (chartOutputCoordinates q hBq) hd
          (restrictComplexContinuous A g)) = 0 := by
    let hgc := hA.of_isClosed_subset isClosed_closure hgs
    have h := hΛ (chartTestPotential q η hη hηq g hg hgc)
      ((chartTestPotential_support q η hη hηq g hg hgc).trans (hηWs.trans inter_subset_left))
    rw [chartTestPotential_derivative S center hS q hA hAq η hη hηq hone hBq hBi hd g hg hgs,
      map_add] at h
    exact h
  intro g hg hs
  have hz := compactCauchyOperator_dual_propagate hA (chartOutputCoordinates q hBq) hd L
    hU hUA hV hVU hVne (fun a ha _ hsa => by
      let b : C(ℂ, ℂ) :=
        ⟨fun z => (a z : ℂ), Complex.continuous_ofReal.comp ha.continuous⟩
      have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp ha
      have he : tsupport b = tsupport a := by
        unfold tsupport
        congr 1
        ext z
        simp [b]
      have hvb : tsupport b ⊆ V := he ▸ hsa
      have h := hrel b hb (hvb.trans (hVU.trans hUA))
      rwa [hv b hb hvb, zero_add] at h) g ((subset_tsupport g).trans hs)
  have h := hrel g hg (hs.trans hUA)
  rwa [hz, add_zero] at h

end OMA.Mo273178

end

section

open Set Filter Function Topology
open scoped ContDiff Manifold

universe u

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]

open scoped Classical in
noncomputable def pushforwardChart (q : X) (f : X → ℂ) (z : ℂ) : ℂ :=
  if z ∈ (chartAt ℂ q).target then f ((chartAt ℂ q).symm z) else 0

theorem tsupport_pushforwardChart_subset (q : X) {f : X → ℂ}
    (hfc : HasCompactSupport f) (hfq : tsupport f ⊆ (chartAt ℂ q).source) :
    tsupport (pushforwardChart q f) ⊆ chartAt ℂ q '' tsupport f := by
  let e := chartAt ℂ q
  apply closure_minimal _ (hfc.image_of_continuousOn (e.continuousOn.mono hfq)).isClosed
  intro z hz
  by_cases h : z ∈ e.target
  · have hn : f (e.symm z) ≠ 0 := by simpa [pushforwardChart, e, h] using hz
    exact ⟨e.symm z, subset_tsupport f hn, e.right_inv h⟩
  · exact (hz (by simp [pushforwardChart, e, h])).elim

theorem pushforwardChart_smooth (q : X) {f : X → ℂ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (hfc : HasCompactSupport f) (hfq : tsupport f ⊆ (chartAt ℂ q).source) :
    ContDiff ℝ ∞ (pushforwardChart q f) := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  let e := chartAt ℂ q
  apply ContMDiff.contDiff
  apply contMDiff_of_tsupport
  intro z hz
  have hzt : z ∈ e.target := by
    obtain ⟨x, hx, rfl⟩ := tsupport_pushforwardChart_subset q hfc hfq hz
    exact e.map_source (hfq hx)
  have he : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pushforwardChart q f) e.target z :=
    ((hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := q) (n := ∞))).congr
      (fun y hy => by simp [pushforwardChart, e, hy])) z hzt
  exact he.contMDiffAt (e.open_target.mem_nhds hzt)

theorem pullbackChart_pushforwardChart (q : X) {f : X → ℂ}
    (hfq : tsupport f ⊆ (chartAt ℂ q).source) :
    pullbackChart q (pushforwardChart q f) = f := by
  let e := chartAt ℂ q
  funext x
  by_cases hx : x ∈ e.source
  · rw [pullbackChart_of_mem hx]
    simp [pushforwardChart, e, e.map_source hx, e.left_inv hx]
  · rw [pullbackChart_of_notMem hx]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hfq h))).symm

end OMA.Mo273178

end

section

open Set Filter Function Topology
open scoped ContDiff Manifold BigOperators

universe u v

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]
variable {J : Type v} [Fintype J] (S : J → Set X) [∀ j, CompactSpace (S j)] (center : J → X)
  (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)
variable (Λ : surfaceCoefficients S center →L[ℂ] ℂ)

def TestsVanishOn (V : Set X) : Prop :=
  ∀ (r : X) (f : X → ℂ) (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
    (hfc : HasCompactSupport f) (hfr : tsupport f ⊆ (chartAt ℂ r).source),
    tsupport f ⊆ V → Λ (chartTest S center hS r hf.continuous hfc hfr) = 0

def testZeroLocus : Set X :=
  {x | ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ TestsVanishOn S center hS Λ V}

theorem isOpen_testZeroLocus : IsOpen (testZeroLocus S center hS Λ) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨V, hV, hx, htest⟩
  exact Filter.mem_of_superset (hV.mem_nhds hx) fun y hy => ⟨V, hV, hy, htest⟩

theorem testsVanishOn_of_chart {V : Set X} (q : X)
    (hVq : V ⊆ (chartAt ℂ q).source)
    (h : ∀ (f : X → ℂ) (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f)
      (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ V),
      Λ (chartTest S center hS q hf.continuous hfc (hfs.trans hVq)) = 0) :
    TestsVanishOn S center hS Λ V := by
  intro r f hf hfc hfr hfs
  let g (x : X) := chartTransitionBar r q x * f x
  have hsub : tsupport g ⊆ tsupport f := by
    apply closure_mono
    exact fun x hx h => hx (by simp [g, h])
  have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g := by
    apply contMDiff_of_tsupport
    intro x hx
    have ho := (chartAt ℂ r).open_source.inter (chartAt ℂ q).open_source
    have hs : x ∈ (chartAt ℂ r).source ∩ (chartAt ℂ q).source :=
      ⟨hfr (hsub hx), hVq (hfs (hsub hx))⟩
    exact ((contMDiffOn_chartTransitionBar r q x hs).contMDiffAt
      (ho.mem_nhds hs)).mul hf.contMDiffAt
  have hgc := hfc.of_isClosed_subset isClosed_closure hsub
  have hgs := hsub.trans hfs
  rw [chartTest_eq_of_change_chart S center hS r q hf.continuous hfc hfr
    hg.continuous hgc (hgs.trans hVq) (hfs.trans hVq) (fun _ => rfl)]
  exact h g hg hgc hgs

theorem planarChartTest_eq_chartTest (q : X) {A : Set ℂ} (hA : IsCompact A)
    (hAq : A ⊆ (chartAt ℂ q).target) (f : X → ℂ)
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (hfc : HasCompactSupport f)
    (hfq : tsupport f ⊆ (chartAt ℂ q).source)
    (hfs : chartAt ℂ q '' tsupport f ⊆ A) :
    let g : C(ℂ, ℂ) :=
      ⟨pushforwardChart q f, (pushforwardChart_smooth q hf hfc hfq).continuous⟩
    planarChartTest S center hS q hA hAq g (pushforwardChart_smooth q hf hfc hfq)
      ((tsupport_pushforwardChart_subset q hfc hfq).trans hfs) =
      chartTest S center hS q hf.continuous hfc hfq := by
  dsimp only [planarChartTest]
  apply Subtype.ext
  funext l
  ext x
  rw [chartTest_apply, chartTest_apply]
  change chartTransitionBar q (center l) x * pullbackChart q (pushforwardChart q f) x = _
  rw [pullbackChart_pushforwardChart q hfq]

theorem testsVanishOn_disjoint (L : Set X) (hSL : ∀ j, S j ⊆ L) :
    TestsVanishOn S center hS Λ Lᶜ := by
  intro q f hf hfc hfq hfs
  rw [chartTest_zero_of_support_disjoint S center hS q hf.continuous hfc hfq
    (fun j => Set.disjoint_left.mpr fun x hx hsf => hfs hsf (hSL j hx)), map_zero]

end OMA.Mo273178

end

section

open Set Filter Function Topology Metric
open scoped ContDiff Manifold BigOperators

universe u v

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X] [SecondCountableTopology X]
variable {J : Type v} [Fintype J] (S : J → Set X) [∀ j, CompactSpace (S j)] (center : J → X)
  (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)
variable (Λ : surfaceCoefficients S center →L[ℂ] ℂ)

set_option maxHeartbeats 1000000 in
theorem testZeroLocus_locally_propagates {W : Set X} (hW : IsOpen W)
    (hΛ : ∀ m : smoothPotentials (X := X),
      tsupport m.val ⊆ W → Λ (potentialDerivative S center hS m) = 0) :
    ∀ q ∈ W, ∃ D : Set X, IsOpen D ∧ q ∈ D ∧
      ((D ∩ testZeroLocus S center hS Λ).Nonempty → D ⊆ testZeroLocus S center hS Λ) := by
  intro q hq
  let e := chartAt ℂ q
  let z := e q
  have hqS : q ∈ e.source := mem_chart_source ℂ q
  have hz : z ∈ e.target ∩ e.symm ⁻¹' W := ⟨e.map_source hqS, by
    change e.symm (e q) ∈ W
    rwa [e.left_inv hqS]⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (e.isOpen_inter_preimage_symm hW) z hz
  let A := closedBall z (r / 2)
  let U := ball z (r / 2)
  let D := e.source ∩ e ⁻¹' U
  have hA : IsCompact A := isCompact_closedBall _ _
  have hAU : A ⊆ e.target ∩ e.symm ⁻¹' W :=
    (closedBall_subset_ball (by linarith : r / 2 < r)).trans hball
  have hUt : U ⊆ e.target := ball_subset_closedBall.trans (hAU.trans inter_subset_left)
  have hD : IsOpen D := e.isOpen_inter_preimage isOpen_ball
  refine ⟨D, hD, ⟨hqS, mem_ball_self (by linarith)⟩, ?_⟩
  rintro ⟨y, hyD, ⟨N, hN, hyN, hNtest⟩⟩
  have hyDs : y ∈ e.source := hyD.1
  let V := (e.target ∩ e.symm ⁻¹' N) ∩ U
  have hV : IsOpen V := (e.isOpen_inter_preimage_symm hN).inter isOpen_ball
  have hVne : V.Nonempty := ⟨e y, ⟨e.map_source hyDs, by
    change e.symm (e y) ∈ N
    rwa [e.left_inv hyDs]⟩, hyD.2⟩
  have hAq : A ⊆ e.target := hAU.trans inter_subset_left
  have hAW : e.symm '' A ⊆ W := image_subset_iff.mpr (hAU.trans inter_subset_right)
  have hp := chartTest_propagate S center hS q hA hAq hW hAW
    (convex_ball z (r / 2)).isPreconnected ball_subset_closedBall hV inter_subset_right hVne Λ hΛ
  have hdone : TestsVanishOn S center hS Λ D := by
    apply testsVanishOn_of_chart S center hS Λ q inter_subset_left
    intro f hf hfc hfs
    have hfq : tsupport f ⊆ e.source := hfs.trans inter_subset_left
    let θ := pushforwardChart_smooth q hf hfc hfq
    let g : C(ℂ, ℂ) := ⟨pushforwardChart q f, θ.continuous⟩
    have hsu : e '' tsupport f ⊆ U := image_subset_iff.mpr (hfs.trans inter_subset_right)
    have hsg : tsupport g ⊆ U := (tsupport_pushforwardChart_subset q hfc hfq).trans hsu
    have heq := planarChartTest_eq_chartTest S center hS q hA hAq f hf hfc hfq
      (hsu.trans ball_subset_closedBall)
    rw [← heq]
    refine hp ?_ g θ hsg
    intro a ha hsa
    let C := tsupport a
    have hC : IsCompact C := hA.of_isClosed_subset isClosed_closure
      (hsa.trans (inter_subset_right.trans ball_subset_closedBall))
    have hCq : C ⊆ e.target := hsa.trans (inter_subset_right.trans hUt)
    have hsC := subset_tsupport a
    have haj := tsupport_pullbackChart_subset hC hCq hsC
    have hh := hNtest q (pullbackChart q a)
      (contMDiff_pullbackChart hC hCq ha hsC) (hasCompactSupport_pullbackChart hC hCq hsC)
      (haj.trans (image_subset_iff.mpr fun _ hv => e.map_target (hCq hv)))
      (haj.trans (image_subset_iff.mpr (hsa.trans (inter_subset_left.trans inter_subset_right))))
    exact hh
  exact fun x hx => ⟨D, hD, hx, hdone⟩

end OMA.Mo273178

end

section

open Set Filter Function Topology
open scoped ContDiff Manifold BigOperators

universe u v

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X] [SecondCountableTopology X]
variable {J : Type v} [Fintype J] (S : J → Set X) [∀ j, CompactSpace (S j)] (center : J → X)
  (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)
variable (Λ : surfaceCoefficients S center →L[ℂ] ℂ)

set_option maxHeartbeats 1000000 in
theorem testsVanishOn_testZeroLocus :
    TestsVanishOn S center hS Λ (testZeroLocus S center hS Λ) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  intro r f hf hfc hfr hfs
  let L := {V : Set X // IsOpen V ∧ TestsVanishOn S center hS Λ V}
  have hcover : tsupport f ⊆ ⋃ l : L, l.val := by
    intro x hx
    obtain ⟨V, hV, hxV, htest⟩ := hfs hx
    exact mem_iUnion.mpr ⟨⟨V, hV, htest⟩, hxV⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    (s := tsupport f) (isClosed_closure) (fun l : L => l.val)
    (fun l => l.property.1) hcover
  let B := {l : L | (support (ρ l) ∩ tsupport f).Nonempty}
  have hB : B.Finite := ρ.locallyFinite.finite_nonempty_inter_compact hfc
  let g (l : L) (x : X) := ((ρ l x : ℝ) : ℂ) * f x
  have hg (l : L) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g l) :=
    (Complex.ofRealCLM.contDiff.contMDiff.comp (ρ l).contMDiff).mul hf
  have hs (l : L) : tsupport (g l) ⊆ tsupport f := by
    apply closure_mono
    exact fun x hx h => hx (by simp [g, h])
  have hs' (l : L) : tsupport (g l) ⊆ tsupport (ρ l) := by
    apply closure_mono
    exact fun x hx h => hx (by simp [g, h])
  let F (l : L) := chartTest S center hS r (hg l).continuous
    (hfc.of_isClosed_subset isClosed_closure (hs l)) ((hs l).trans hfr)
  have hF (l : L) : Λ (F l) = 0 := l.property.2 r (g l) (hg l) _ _ ((hs' l).trans (hρ l))
  have he : chartTest S center hS r hf.continuous hfc hfr = ∑ l ∈ hB.toFinset, F l := by
    apply Subtype.ext
    funext j
    ext x
    rw [chartTest_apply]
    have hr : (∑ l ∈ hB.toFinset, F l).val j x = ∑ l ∈ hB.toFinset, (F l).val j x :=
      map_sum ((ContinuousMap.evalCLM ℂ x).toLinearMap.comp
        ((LinearMap.proj j).comp (surfaceCoefficients S center).subtype)) _ _
    rw [hr]
    simp_rw [show ∀ l, (F l).val j x = chartTransitionBar r (center j) x * g l x from
      fun l => chartTest_apply S center hS r _ _ _ j x, ← Finset.mul_sum]
    congr 1
    by_cases hxf : (x : X) ∈ tsupport f
    · have hxs : support (fun l => ρ l x) ⊆ B := fun l hl => ⟨x, hl, hxf⟩
      have hsum : ∑ l ∈ hB.toFinset, ρ l x = 1 :=
        (finsum_eq_sum_of_support_subset_of_finite _ hxs hB).symm.trans (ρ.sum_eq_one hxf)
      simp_rw [g]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
    · simp [g, image_eq_zero_of_notMem_tsupport hxf]
  rw [he, map_sum]
  simp [hF]

end OMA.Mo273178

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X] [SecondCountableTopology X]
variable {J : Type v} [Fintype J] (S : J → Set X) [∀ j, CompactSpace (S j)] (center : J → X)
  (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)
variable (Λ : surfaceCoefficients S center →L[ℂ] ℂ)

theorem testsVanishOn_of_component_escape {W L : Set X} (hW : IsOpen W)
    (hL : IsClosed L) (hSL : ∀ j, S j ⊆ L)
    (hΛ : ∀ m : smoothPotentials (X := X),
      tsupport m.val ⊆ W → Λ (potentialDerivative S center hS m) = 0)
    (hesc : ∀ x ∈ W, ∃ y ∈ connectedComponentIn W x, y ∉ L) :
    TestsVanishOn S center hS Λ W := by
  have hsub : W ⊆ testZeroLocus S center hS Λ := by
    intro x hx
    obtain ⟨y, hy, hyL⟩ := hesc x hx
    have hmeet : (connectedComponentIn W x ∩ testZeroLocus S center hS Λ).Nonempty :=
      ⟨y, hy, ⟨Lᶜ, hL.isOpen_compl, hyL, testsVanishOn_disjoint S center hS Λ L hSL⟩⟩
    exact IsPreconnected.subset_of_locally_propagating
      (C := connectedComponentIn W x) (W := W) isPreconnected_connectedComponentIn
      (connectedComponentIn_subset W x) hmeet
      (testZeroLocus_locally_propagates S center hS Λ hW hΛ)
      (mem_connectedComponentIn hx)
  intro q g hg hgc hgq hgs
  exact testsVanishOn_testZeroLocus S center hS Λ q g hg hgc hgq (hgs.trans hsub)

end OMA.Mo273178

end

section

open Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff BigOperators

universe u v

namespace OMA.Mo273178.SurfacePatch

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]
variable {J : Type v} [Fintype J] {K : Set X} {S : J → Set X}
  [∀ j, CompactSpace (S j)] {center : J → X} {j : J}
variable (p : SurfacePatch K S center j) (hK : IsCompact K)
  (hS : ∀ l, S l ⊆ (chartAt ℂ (center l)).source)

set_option maxHeartbeats 900000 in
theorem remainder_is_chartTest
    (R : surfaceCoefficients S center →L[ℂ] surfaceCoefficients S center)
    (hR : ∀ f l (x : S l), (R f).val l x =
      chartTransitionBar (center j) (center l) x * p.w x *
        cauchyRightInverse (compactCauchyExtension (p.input hK f)) (chartAt ℂ (center j) x))
    (f : surfaceCoefficients S center) :
    ∃ g : X → ℂ, ∃ (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g)
      (hc : HasCompactSupport g) (hG : tsupport g ⊆ (chartAt ℂ (center j)).source),
      R f = chartTest S center hS (center j) hg.continuous hc hG := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  letI := isCompact_iff_compactSpace.mp (p.compactA hK)
  let e := chartAt ℂ (center j)
  let F := compactCauchyExtension (p.input hK f)
  let g (x : X) := p.w x * cauchyRightInverse F (e x)
  have hsub : tsupport g ⊆ tsupport p.w := by
    apply closure_mono
    exact fun x hx h => hx (by simp [g, h])
  have hwc : HasCompactSupport p.w := p.compactη.of_isClosed_subset isClosed_closure p.w_tsupport
  have hws := p.w_tsupport.trans p.supportη
  have hi : Integrable F := by
    letI : IsFiniteMeasure (volume.restrict p.A) := ⟨by
      simpa only [Measure.restrict_apply_univ] using
        (p.compactA hK).measure_lt_top (μ := (volume : Measure ℂ))⟩
    have hs := compactCauchyExtension_support (p.input hK f)
    have hm : AEStronglyMeasurable F volume :=
      (compactCauchyExtension_measurable (p.compactA hK) (p.input hK f)).aestronglyMeasurable
    have hn := compactCauchyExtension_norm_le (p.input hK f)
    have h' : Integrable (p.A.indicator F) := IntegrableOn.integrable_indicator
      ((integrable_const (μ := volume.restrict p.A) ‖p.input hK f‖).mono' hm.restrict
        (Eventually.of_forall hn)) (p.compactA hK).isClosed.measurableSet
    rwa [indicator_eq_self.mpr hs] at h'
  have han := cauchyTransform_analytic_off_compact (p.compactA hK) hi (compactCauchyExtension_support _)
  have hcs : ContDiffOn ℝ ∞ (cauchyRightInverse F) p.Aᶜ := by
    intro z hz
    exact ((contDiffAt_const).mul ((han z hz).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
  have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g := by
    apply contMDiff_of_tsupport
    intro x hx
    let U := e.source ∩ e ⁻¹' p.Aᶜ
    have hU : IsOpen U := e.isOpen_inter_preimage (p.compactA hK).isClosed.isOpen_compl
    have hxq := hws (hsub hx)
    have hxA : e x ∉ p.A := by
      rintro ⟨y, hy, he⟩
      have hxy := e.injOn (p.source_in_chart hy) hxq he
      exact Set.disjoint_left.mp p.w_disjoint_ρ (hsub hx) (hxy ▸ hy.2)
    have hxU : x ∈ U := ⟨hxq, hxA⟩
    have hchart : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e U :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := center j) (n := ∞)).mono inter_subset_left
    exact ((p.w_smooth.contMDiffOn.mul (hcs.contMDiffOn.comp hchart (fun _ hy => hy.2))) x hxU)
      |>.contMDiffAt (hU.mem_nhds hxU)
  have hc : HasCompactSupport g := hwc.of_isClosed_subset isClosed_closure hsub
  refine ⟨g, hg, hc, hsub.trans hws, ?_⟩
  apply Subtype.ext
  funext l
  ext x
  rw [chartTest_apply S center hS (center j) hg.continuous hc _ l x, hR, mul_assoc]

end OMA.Mo273178.SurfacePatch

end

section

namespace OMA.Mo273178

theorem compact_perturbation_sup_eq_top_of_joint_annihilator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) (S : Submodule ℂ E)
    (hann : ∀ Λ : E →L[ℂ] ℂ, (∀ s ∈ S, Λ s = 0) → (∀ e, Λ (e + T e) = 0) → Λ = 0) :
    (ContinuousLinearMap.id ℂ E + T).range ⊔ S = ⊤ := by
  let R := (ContinuousLinearMap.id ℂ E + T).range
  have h := compact_perturbation_sup_eq_top T hT (R ⊔ S) (fun Λ hΛ =>
    hann Λ (fun s hs => hΛ s (le_sup_right (a := R) hs))
      (fun e => hΛ (e + T e) (le_sup_left (b := S) ⟨e, rfl⟩)))
  change R ⊔ (R ⊔ S) = ⊤ at h
  simpa only [← sup_assoc, sup_idem] using h

end OMA.Mo273178

end

section

open Set Filter Topology Function
open scoped Manifold ContDiff

universe u v

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]
variable {J : Type v} [Fintype J] (S : J → Set X)
  [∀ j, CompactSpace (S j)] (center : J → X)
  (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)
variable {V Q : Set X} [CompactSpace Q] (hV : IsOpen V)

noncomputable def potentialRestriction : smoothPotentials (X := X) →ₗ[ℂ] C(Q, ℂ) where
  toFun f := ⟨fun x => f.val x, (smoothPotentials_smooth f).continuous.comp continuous_subtype_val⟩
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

include hV in
set_option maxHeartbeats 1200000 in
theorem controlled_local_solution_joint
    (T : surfaceCoefficients S center →L[ℂ] surfaceCoefficients S center) (hT : IsCompactOperator T)
    (hsmoothT : ∀ e, LocallySmoothCoefficients S center V (T e))
    (P : surfaceCoefficients S center → X → ℂ)
    {b : ℝ} (hb : 0 ≤ b) (hPbound : ∀ e x, x ∈ Q → ‖P e x‖ ≤ b * ‖e‖)
    (hP : ∀ e, LocallySmoothCoefficients S center V e →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P e) V ∧
      ∀ j (x : S j), (x : X) ∈ V →
        fixedDbar (center j) (P e) x = e.val j x + (T e).val j x)
    (hann : ∀ Λ : surfaceCoefficients S center →L[ℂ] ℂ,
      (∀ u, Λ (potentialDerivative S center hS u) = 0) → (∀ e, Λ (e + T e) = 0) → Λ = 0) :
    ∃ M > (0 : ℝ), ∀ p, LocallySmoothCoefficients S center V p →
      ∃ g : X → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g V ∧
        (∀ j (x : S j), (x : X) ∈ V → fixedDbar (center j) g x = p.val j x) ∧
        ∀ x ∈ Q, ‖g x‖ ≤ M * ‖p‖ := by
  letI := surfaceCoefficients_complete S center
  let D := potentialDerivative S center hS
  have hs := compact_perturbation_sup_eq_top_of_joint_annihilator T hT D.range (fun Λ hΛ hR =>
    hann Λ (fun u => hΛ _ ⟨u, rfl⟩) hR)
  obtain ⟨C, hC, hdec⟩ := compact_perturbation_controlled_decomposition T hT D
    (potentialRestriction (Q := Q)) hs
  refine ⟨(b + 1) * C, mul_pos (by linarith) hC, ?_⟩
  intro p hp
  obtain ⟨e, u, hde, he, hu⟩ := hdec p
  have heq : e = p - T e - D u := by rw [hde]; abel
  have hsm : LocallySmoothCoefficients S center V e := by
    rw [heq]
    exact (hp.sub S center (hsmoothT e)).sub S center
      (potentialDerivative_locallySmooth S center hS V u)
  obtain ⟨hc, hd⟩ := hP e hsm
  refine ⟨P e + u.val, hc.add (smoothPotentials_smooth u).contMDiffOn, ?_, ?_⟩
  · intro j x hx
    rw [fixedDbar_add (hS j x.property)
      (((hc x hx).contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp))
      ((smoothPotentials_smooth u).contMDiffAt.mdifferentiableAt (by simp)),
      hd j x hx, hde]
    rfl
  · intro x hx
    calc
      _ ≤ ‖P e x‖ + ‖u.val x‖ := norm_add_le _ _
      _ ≤ b * ‖e‖ + ‖potentialRestriction (Q := Q) u‖ :=
        add_le_add (hPbound e x hx) (ContinuousMap.norm_coe_le_norm (potentialRestriction (Q := Q) u) ⟨x, hx⟩)
      _ ≤ b * (C * ‖p‖) + C * ‖p‖ := add_le_add (mul_le_mul_of_nonneg_left he hb) hu
      _ = _ := by ring

end OMA.Mo273178

end

section

open Set Filter Topology Function
open scoped Manifold ContDiff BigOperators

universe u v

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X]

theorem fixedDbar_sum {J : Type v} (s : Finset J) (f : J → X → ℂ) {q x : X}
    (hx : x ∈ (chartAt ℂ q).source)
    (hf : ∀ i ∈ s, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f i) x) :
    fixedDbar q (∑ i ∈ s, f i) x = ∑ i ∈ s, fixedDbar q (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fixedDbar_const _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, fixedDbar_add hx, ih]
    · exact fun k hk => hf k (Finset.mem_insert_of_mem hk)
    · exact (hf i (Finset.mem_insert_self _ _)).mdifferentiableAt (by simp)
    · have hEq : (∑ k ∈ s, f k) = fun y => ∑ k ∈ s, f k y :=
        funext fun y => Finset.sum_apply y s f
      rw [hEq]
      exact (ContMDiffAt.sum (fun k hk => hf k (Finset.mem_insert_of_mem hk))).mdifferentiableAt
        (by simp)

section Finite

variable {J : Type v} [Fintype J] {K : Set X} {S : J → Set X}
  [∀ j, CompactSpace (S j)] {center : J → X}
  (P : ∀ j, SurfacePatch K S center j) (hK : IsCompact K)
  (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)
  (hone : ∀ x ∈ K, ∑ j, (P j).ρ x = 1)

include P hK hS hone in
set_option maxHeartbeats 1300000 in
theorem finite_patch_parametrix_with_remainders :
    ∃ (T : surfaceCoefficients S center →L[ℂ] surfaceCoefficients S center)
      (F : surfaceCoefficients S center → X → ℂ) (b : ℝ)
      (R : J → surfaceCoefficients S center →L[ℂ] surfaceCoefficients S center),
      T = ∑ j, R j ∧
      (∀ j f l (x : S l), (R j f).val l x =
        chartTransitionBar (center j) (center l) x * (P j).w x *
          cauchyRightInverse (compactCauchyExtension ((P j).input hK f)) (chartAt ℂ (center j) x)) ∧
      IsCompactOperator T ∧ (∀ e, LocallySmoothCoefficients S center (interior K) (T e)) ∧
      0 ≤ b ∧ (∀ e x, ‖F e x‖ ≤ b * ‖e‖) ∧
      (∀ e, LocallySmoothCoefficients S center (interior K) e →
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F e) (interior K) ∧
        ∀ j (x : S j), (x : X) ∈ interior K →
          fixedDbar (center j) (F e) x = e.val j x + (T e).val j x) := by
  classical
  choose R hRc hR using fun j => (P j).has_remainder hK hS
  choose c hc hbound using fun j => (P j).potential_bound hK
  let F (e : surfaceCoefficients S center) : X → ℂ := ∑ j, (P j).potential hK e
  refine ⟨∑ j, R j, F, ∑ j, c j, R, rfl, hR, ?_, ?_, Finset.sum_nonneg (fun j _ => hc j), ?_, ?_⟩
  · have hsum (s : Finset J) : IsCompactOperator (∑ j ∈ s, R j) := by
      induction s using Finset.induction_on with
      | empty => simpa using (isCompactOperator_zero : IsCompactOperator
          (0 : surfaceCoefficients S center →L[ℂ] surfaceCoefficients S center))
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact (hRc j).add ih
    have heq : (⇑(∑ j, R j) : surfaceCoefficients S center → surfaceCoefficients S center) =
        ∑ j, ⇑(R j) := by
      funext e
      rw [Finset.sum_apply, ContinuousLinearMap.sum_apply]
    rw [heq]
    exact hsum Finset.univ
  · have hsum (s : Finset J) (e : surfaceCoefficients S center) :
        LocallySmoothCoefficients S center (interior K) (∑ j ∈ s, R j e) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        intro j x _
        exact ⟨univ, 0, isOpen_univ, mem_univ _, contMDiffOn_const, fun _ _ => rfl⟩
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        intro l x hx
        obtain ⟨U, u, hU, hxU, hu, hue⟩ := (P j).remainder_smooth hK hS (R j) (hR j) _ e l x hx
        obtain ⟨V, v, hV, hxV, hv, hve⟩ := ih l x hx
        refine ⟨U ∩ V, u + v, hU.inter hV, ⟨hxU, hxV⟩,
          (hu.mono inter_subset_left).add (hv.mono inter_subset_right), ?_⟩
        intro y hy
        change (R j e).val l y + (∑ k ∈ s, R k e).val l y = u y + v y
        rw [hue y hy.1, hve y hy.2]
    intro e
    simpa only [ContinuousLinearMap.sum_apply] using hsum Finset.univ e
  · intro e x
    change ‖(∑ j, (P j).potential hK e) x‖ ≤ (∑ j, c j) * ‖e‖
    rw [Finset.sum_apply, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hbound j e x)
  · intro e he
    have hF : ∀ j, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((P j).potential hK e) (interior K) :=
      fun j => (P j).potential_smooth hK he
    refine ⟨?_, ?_⟩
    · intro x hx
      change ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (∑ j, (P j).potential hK e) (interior K) x
      rw [show (∑ j, (P j).potential hK e) = fun y => ∑ j, (P j).potential hK e y by
        funext y
        exact Finset.sum_apply y _ _]
      exact (ContMDiffAt.sum (fun j _ => (hF j x hx).contMDiffAt
        (isOpen_interior.mem_nhds hx))).contMDiffWithinAt
    intro l x hx
    change fixedDbar (center l) (∑ j, (P j).potential hK e) x = _
    rw [fixedDbar_sum _ _ (hS l x.property)
      (fun j _ => (hF j x hx).contMDiffAt (isOpen_interior.mem_nhds hx))]
    simp_rw [fun j => (P j).potential_derivative hK hS he l x hx, ← hR, Finset.sum_add_distrib,
      ← Finset.sum_mul, hone x (interior_subset hx), one_mul]
    congr 1
    simp only [ContinuousLinearMap.sum_apply]
    exact (map_sum ((ContinuousMap.evalCLM ℂ x).toLinearMap.comp
      ((LinearMap.proj l).comp (surfaceCoefficients S center).subtype)) _ _).symm

end Finite

end OMA.Mo273178

end

section

open Set Filter Topology Function
open scoped Manifold ContDiff BigOperators

universe u v

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X] [SecondCountableTopology X] [ConnectedSpace X]

set_option maxHeartbeats 1400000 in
theorem controlled_solver_for_patches (hn : ¬ IsCompact (univ : Set X))
    {J : Type v} [Fintype J] {K : Set X} {S : J → Set X} [∀ j, CompactSpace (S j)]
    {center : J → X} (P : ∀ j, SurfacePatch K S center j) (hK : IsCompact K)
    (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)
    (hSK : ∀ j, S j ⊆ K) (hone : ∀ x ∈ K, ∑ j, (P j).ρ x = 1)
    {Q : Set X} [CompactSpace Q] :
    ∃ M > (0 : ℝ), ∀ p : surfaceCoefficients S center,
      LocallySmoothCoefficients S center (interior K) p →
      ∃ g : X → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (interior K) ∧
        (∀ j (x : S j), (x : X) ∈ interior K → fixedDbar (center j) g x = p.val j x) ∧
        ∀ x ∈ Q, ‖g x‖ ≤ M * ‖p‖ := by
  obtain ⟨T, F, b, R, hTR, hR, hTc, hTs, hb, hbound, hF⟩ :=
    finite_patch_parametrix_with_remainders P hK hS hone
  apply controlled_local_solution_joint S center hS (Q := Q) isOpen_interior
    T hTc hTs F hb (fun e x _ => hbound e x) hF
  intro Λ hΛ hI
  have htests := testsVanishOn_of_component_escape S center hS Λ
    (W := univ) isOpen_univ hK.isClosed hSK (fun m _ => hΛ m) (by
      obtain ⟨y, hy⟩ := not_subset.mp (show ¬ (univ : Set X) ⊆ K from fun h =>
        hn (by rwa [eq_univ_of_univ_subset h] at hK))
      intro x _
      exact ⟨y, by rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]; exact hy.1, hy.2⟩)
  have hkill (e : surfaceCoefficients S center) : Λ (T e) = 0 := by
    rw [hTR, ContinuousLinearMap.sum_apply, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨f, hf, hfc, hfs, he⟩ := (P j).remainder_is_chartTest hK hS (R j) (hR j) e
    rw [he]
    exact htests (center j) f hf hfc hfs (subset_univ _)
  ext e
  simpa only [map_add, hkill, add_zero, ContinuousLinearMap.zero_apply] using hI e

set_option maxHeartbeats 1200000 in
theorem dbar_solve_on_interior (hn : ¬ IsCompact (univ : Set X))
    {K : Set X} (hK : IsCompact K) {ι : Type u} (U : ι → Set X) (a : ι → X → ℂ)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (ha : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (a i) (U i))
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j → dbar (a i) x = dbar (a j) x) :
    ∃ g : X → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (interior K) ∧
      ∀ i x, x ∈ interior K → x ∈ U i → dbar g x = dbar (a i) x := by
  obtain ⟨J, inst, center, S, hcomp, hS, hSK, hcov, P, hone⟩ := exists_partitioned_patches hK
  letI := inst
  letI (j : J) : CompactSpace (S j) := isCompact_iff_compactSpace.mp (hcomp j)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨M, hM, solve⟩ := controlled_solver_for_patches hn P hK hS hSK hone (Q := K)
  obtain ⟨g, hg, hd, _⟩ := solve _
    (datumCoefficients_locallySmooth S center hS U a hU hcover ha hcompat (interior K))
  refine ⟨g, hg, ?_⟩
  intro i x hx hi
  obtain ⟨j, hj⟩ := hcov x (interior_subset hx)
  have hs := hS j hj
  have hdg := ((hg x hx).contMDiffAt (isOpen_interior.mem_nhds hx)).mdifferentiableAt (by simp)
  have hda := ((ha i x hi).contMDiffAt ((hU i).mem_nhds hi)).mdifferentiableAt (by simp)
  rw [dbar_eq_chart hs hdg, dbar_eq_chart hs hda]
  exact congrArg _ ((hd j ⟨x, hj⟩ hx).trans
    (datumCoefficients_apply S center hS U a hU hcover ha hcompat j ⟨x, hj⟩ hi))

end OMA.Mo273178

end

section

open Set Filter Topology Function
open scoped Manifold ContDiff BigOperators

universe u v

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ, ℂ) 1 X] [SecondCountableTopology X]
variable {J : Type v} [Fintype J] (S : J → Set X) [∀ j, CompactSpace (S j)] (center : J → X)
  (hS : ∀ j, S j ⊆ (chartAt ℂ (center j)).source)

set_option maxHeartbeats 1400000 in
theorem potentialDerivative_annihilated_by_tests
    (Λ : surfaceCoefficients S center →L[ℂ] ℂ)
    {Q U : Set X} (hU : IsOpen U) (hQU : Q ⊆ U)
    (hΛ : TestsVanishOn S center hS Λ Qᶜ)
    (f : smoothPotentials (X := X)) (hfc : HasCompactSupport f.val)
    (hf0 : ∀ x ∈ U, dbar f.val x = 0) :
    Λ (potentialDerivative S center hS f) = 0 := by
  classical
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  obtain ⟨ι, inst, q, ρ, η, hone, hcut⟩ := exists_finite_chart_cutoffs hfc
  letI := inst
  have hf := smoothPotentials_smooth f
  have hdiff (x : X) := (hf x).mdifferentiableAt (by simp)
  let g (i : ι) (x : X) := ((ρ i x : ℝ) : ℂ) * chartDbar (q i) f.val x
  have hρ (i : ι) : tsupport (ρ i) ⊆ (chartAt ℂ (q i)).source := by
    intro x hx
    have he : (fun y => η i y) =ᶠ[𝓝 x] fun _ => 1 :=
      nhds_le_nhdsSet hx (hcut i).2.2.2
    have hη := he.self_of_nhds
    exact (hcut i).2.2.1 (subset_tsupport _ (hη.trans_ne one_ne_zero))
  have hs (i : ι) : tsupport (g i) ⊆ tsupport (ρ i) := by
    apply closure_mono
    exact fun x hx he => hx (by simp [g, he])
  have hgs (i : ι) := (hs i).trans (hρ i)
  have hgc (i : ι) : HasCompactSupport (g i) :=
    (hcut i).1.of_isClosed_subset isClosed_closure (hs i)
  have hsm (i : ι) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g i) := by
    apply contMDiff_of_tsupport
    intro x hx
    have hxs := hgs i hx
    have he : g i =ᶠ[𝓝 x] fun y => ((ρ i y : ℝ) : ℂ) * fixedDbar (q i) f.val y := by
      filter_upwards [(chartAt ℂ (q i)).open_source.mem_nhds hxs] with y hy
      simp only [g, chartDbar_of_mem hy]
    apply ContMDiffAt.congr_of_eventuallyEq _ he
    exact (Complex.ofRealCLM.contDiff.contMDiff.comp (ρ i).contMDiff).contMDiffAt.mul
      ((contMDiffOn_fixedDbar isOpen_univ hf.contMDiffOn (q i) x ⟨mem_univ _, hxs⟩).contMDiffAt
        ((isOpen_univ.inter (chartAt ℂ (q i)).open_source).mem_nhds ⟨mem_univ _, hxs⟩))
  have hzero (i : ι) (x : X) (hx : x ∈ U) : g i x = 0 := by
    by_cases hq : x ∈ (chartAt ℂ (q i)).source
    · have hz := planarDbar_in_charts (mem_chart_source ℂ x) hq (hdiff x)
      change fixedDbar (q i) f.val x = chartTransitionBar x (q i) x * dbar f.val x at hz
      simp [g, chartDbar_of_mem hq, hz, hf0 x hx]
    · simp [g, chartDbar_of_notMem hq]
  have hsupport (i : ι) : tsupport (g i) ⊆ Qᶜ :=
    (closure_minimal (s := Function.support (g i))
      (fun x hx hxU => hx (hzero i x hxU)) hU.isClosed_compl).trans (compl_subset_compl.mpr hQU)
  let E (i : ι) := chartTest S center hS (q i) (hsm i).continuous (hgc i) (hgs i)
  have he : potentialDerivative S center hS f = ∑ i, E i := by
    apply Subtype.ext
    funext j
    ext x
    rw [potentialDerivative_apply]
    have hr : (∑ i, E i).val j x = ∑ i, (E i).val j x :=
      map_sum ((ContinuousMap.evalCLM ℂ x).toLinearMap.comp
        ((LinearMap.proj j).comp (surfaceCoefficients S center).subtype)) _ _
    rw [hr]
    have hterm (i : ι) : (E i).val j x = ((ρ i x : ℝ) : ℂ) * fixedDbar (center j) f.val x := by
      rw [chartTest_apply]
      by_cases hq : (x : X) ∈ (chartAt ℂ (q i)).source
      · rw [show g i x = ((ρ i x : ℝ) : ℂ) * fixedDbar (q i) f.val x by
          simp only [g, chartDbar_of_mem hq]]
        rw [show fixedDbar (center j) f.val x =
          chartTransitionBar (q i) (center j) x * fixedDbar (q i) f.val x from
          planarDbar_in_charts hq (hS j x.property) (hdiff x)]
        ring
      · have hz : ρ i x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => hq (hρ i hx))
        simp [g, hz]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    by_cases hx : (x : X) ∈ tsupport f.val
    · rw [← Complex.ofReal_sum, hone x hx, Complex.ofReal_one, one_mul]
    · have hfz : f.val =ᶠ[𝓝 (x : X)] fun _ => 0 :=
        Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hx)
          fun y hy => image_eq_zero_of_notMem_tsupport hy
      rw [fixedDbar_eq_of_eventuallyEq (hS j x.property) hfz, fixedDbar_const, mul_zero]
  rw [he, map_sum]
  exact Finset.sum_eq_zero fun i _ => hΛ (q i) (g i) (hsm i) (hgc i) (hgs i) (hsupport i)

end OMA.Mo273178

end

section

open Set Filter Topology Function
open scoped Manifold ContDiff BigOperators

universe u v

namespace OMA.Mo273178

private theorem exists_bounded_factorization {A E : Type*} [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (D : A →ₗ[ℂ] E) (F : A →ₗ[ℂ] ℂ)
    {c : ℝ} (h : ∀ u, ‖F u‖ ≤ c * ‖D u‖) :
    ∃ Λ : E →L[ℂ] ℂ, ∀ u, Λ (D u) = F u := by
  have hk : D.ker ≤ F.ker := by
    intro u hu
    apply LinearMap.mem_ker.mpr
    exact norm_eq_zero.mp (le_antisymm
      (by simpa only [LinearMap.mem_ker.mp hu, norm_zero, mul_zero] using h u)
      (norm_nonneg _))
  let G : D.range →ₗ[ℂ] ℂ := (D.ker.liftQ F hk).comp D.quotKerEquivRange.symm.toLinearMap
  have hG (u : A) : G (D.rangeRestrict u) = F u := by
    change D.ker.liftQ F hk (D.quotKerEquivRange.symm (D.rangeRestrict u)) = F u
    have he : D.quotKerEquivRange.symm (D.rangeRestrict u) = D.ker.mkQ u := by
      apply D.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      exact (D.quotKerEquivRange_apply_mk u).symm
    rw [he]
    rfl
  let H : D.range →L[ℂ] ℂ := G.mkContinuous c fun y => by
    obtain ⟨u, rfl⟩ := D.surjective_rangeRestrict y
    rw [hG]
    exact h u
  obtain ⟨Λ, hΛ, _⟩ := exists_extension_norm_eq D.range H
  exact ⟨Λ, fun u => (hΛ (D.rangeRestrict u)).trans (hG u)⟩

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

private def holomorphicOnFunctions (V : Set X) : Submodule ℂ (X → ℂ) where
  carrier := {f | MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f V}
  zero_mem' := mdifferentiableOn_const
  add_mem' hf hg := MDifferentiableOn.add hf hg
  smul_mem' := by
    intro c f hf
    exact MDifferentiableOn.const_smul c hf

private def holomorphicRestriction {Q V : Set X} (hQV : Q ⊆ V) :
    holomorphicOnFunctions V →ₗ[ℂ] C(Q, ℂ) where
  toFun f := ⟨fun x => f.val x, continuousOn_iff_continuous_domRestrict.mp
    ((show MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f.val V from f.property).continuousOn.mono hQV)⟩
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

private theorem mem_closure_of_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) (x : E)
    (h : ∀ Λ : E →L[ℂ] ℂ, (∀ s ∈ S, Λ s = 0) → Λ x = 0) :
    x ∈ closure (S : Set E) := by
  let P := S.topologicalClosure
  let : IsClosed (P : Set E) := S.isClosed_topologicalClosure
  by_contra hn
  have hx : ‖P.mkQL x‖ ≠ 0 := fun hz =>
    hn ((Submodule.Quotient.mk_eq_zero P).mp (norm_eq_zero.mp hz))
  obtain ⟨Λ, _, hΛ⟩ := exists_dual_vector ℂ (P.mkQL x) hx
  have hzero := h (Λ.comp P.mkQL) fun s hs => by
    change Λ (P.mkQL s) = 0
    rw [show P.mkQL s = 0 from (Submodule.Quotient.mk_eq_zero P).mpr (subset_closure hs), map_zero]
  change Λ (P.mkQL x) = 0 at hzero
  exact hx (Complex.ofReal_eq_zero.mp (hΛ.symm.trans hzero))

variable [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [SecondCountableTopology X] [ConnectedSpace X]

set_option maxHeartbeats 1600000 in
theorem holomorphic_approximation (hn : ¬ IsCompact (univ : Set X))
    {Q K U V : Set X} (hQ : IsCompact Q) (hK : IsCompact K) (hU : IsOpen U)
    (hQU : Q ⊆ U) (hQV : Q ⊆ V) (hVK : V ⊆ interior K)
    (hesc : ∀ x ∈ Qᶜ, ∃ y ∈ connectedComponentIn Qᶜ x, y ∉ K)
    {F : X → ℂ} (hF : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) F U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : X → ℂ, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k V ∧
      ∀ x ∈ Q, ‖F x - k x‖ ≤ ε := by
  classical
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  obtain ⟨J, inst, center, S, hcomp, hS, hSK, hcov, P, hone⟩ := exists_partitioned_patches hK
  letI := inst
  letI (j : J) : CompactSpace (S j) := isCompact_iff_compactSpace.mp (hcomp j)
  obtain ⟨M, hM, solve⟩ := controlled_solver_for_patches hn P hK hS hSK hone (Q := Q)
  let D := potentialDerivative S center hS
  let R := holomorphicRestriction hQV
  let FQ : C(Q, ℂ) := ⟨fun x => F x, continuousOn_iff_continuous_domRestrict.mp (hF.continuousOn.mono hQU)⟩
  have hclose : FQ ∈ closure (R.range : Set C(Q, ℂ)) := by
    apply mem_closure_of_dual
    intro L hL
    let A := L.toLinearMap.comp (potentialRestriction (Q := Q))
    have hbound (u : smoothPotentials (X := X)) : ‖A u‖ ≤ (‖L‖ * M) * ‖D u‖ := by
      obtain ⟨g, hg, hd, hsmall⟩ := solve (D u) (potentialDerivative_locallySmooth S center hS _ u)
      have hk : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (u.val - g) V := by
        intro x hx
        have hxK := hVK hx
        obtain ⟨j, hj⟩ := hcov x (interior_subset hxK)
        have hdu := (smoothPotentials_smooth u x).mdifferentiableAt (by simp)
        have hdg := ((hg x hxK).contMDiffAt (isOpen_interior.mem_nhds hxK)).mdifferentiableAt (by simp)
        have he : fixedDbar (center j) g x = fixedDbar (center j) u.val x :=
          (hd j ⟨x, hj⟩ hxK).trans (potentialDerivative_apply S center hS u j ⟨x, hj⟩)
        apply MDifferentiableAt.mdifferentiableWithinAt
        apply (rdifferentiable_iff_holomorphic (hdu.sub hdg)).mp
        rw [dbar_sub hdu hdg, dbar_eq_chart (hS j hj) hdu, dbar_eq_chart (hS j hj) hdg]
        change chartTransitionBar (center j) x x * fixedDbar (center j) u.val x -
          chartTransitionBar (center j) x x * fixedDbar (center j) g x = 0
        rw [he, sub_self]
      let k : holomorphicOnFunctions V := ⟨u.val - g, hk⟩
      let e : C(Q, ℂ) := potentialRestriction u - R k
      have he (x : Q) : e x = g x := by
        change u.val x - (u.val x - g x) = g x
        abel
      have heNorm : ‖e‖ ≤ M * ‖D u‖ := by
        apply (ContinuousMap.norm_le (f := e) (mul_nonneg hM.le (norm_nonneg _))).mpr
        intro x
        rw [he x]
        exact hsmall x x.property
      have hLk := hL _ (show R k ∈ R.range from ⟨k, rfl⟩)
      have hA : A u = L e := by
        change L (potentialRestriction u) = L (potentialRestriction u - R k)
        rw [map_sub, hLk, sub_zero]
      rw [hA, mul_assoc]
      exact (L.le_opNorm e).trans (mul_le_mul_of_nonneg_left heNorm (norm_nonneg _))
    obtain ⟨Λ, hΛ⟩ := exists_bounded_factorization D A hbound
    have hΛ0 (m : smoothPotentials (X := X)) (hm : tsupport m.val ⊆ Qᶜ) : Λ (D m) = 0 := by
      have he : potentialRestriction (Q := Q) m = 0 := by
        ext x
        change m.val x = 0
        exact image_eq_zero_of_notMem_tsupport (fun hx => hm hx x.property)
      rw [hΛ]
      change L (potentialRestriction m) = 0
      rw [he, map_zero]
    have htests := testsVanishOn_of_component_escape S center hS Λ
      hQ.isClosed.isOpen_compl hK.isClosed hSK hΛ0 hesc
    have hFR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F U :=
      fun x hx => (holomorphic_realSmoothAt hU hF hx).contMDiffWithinAt
    obtain ⟨f, hf, hfc, _, hfe⟩ := exists_smooth_cutoff_mul hQ hU hQU hFR
    obtain ⟨B, hB, hQB, hBF⟩ := eventually_nhdsSet_iff_exists.mp hfe
    let m : smoothPotentials (X := X) := ⟨f, hf⟩
    have hzero (x : X) (hx : x ∈ B ∩ U) : dbar m.val x = 0 := by
      have he : f =ᶠ[𝓝 x] F := Filter.mem_of_superset (hB.mem_nhds hx.1) fun _ hy => hBF _ hy
      have hFRx := (holomorphic_realSmoothAt hU hF hx.2).mdifferentiableAt (by simp)
      change fixedDbar x f x = 0
      rw [fixedDbar_eq_of_eventuallyEq (mem_chart_source ℂ x) he]
      exact (rdifferentiable_iff_holomorphic hFRx).mpr ((hF x hx.2).mdifferentiableAt (hU.mem_nhds hx.2))
    have hLm : Λ (D m) = 0 := potentialDerivative_annihilated_by_tests S center hS Λ
      (hB.inter hU) (fun x hx => ⟨hQB hx, hQU hx⟩) htests m hfc hzero
    have hmQ : potentialRestriction (Q := Q) m = FQ := by
      ext x
      exact hBF x (hQB x.property)
    rw [hΛ] at hLm
    change L (potentialRestriction m) = 0 at hLm
    rwa [hmQ] at hLm
  obtain ⟨kQ, ⟨k, rfl⟩, hkQ⟩ := Metric.mem_closure_iff.mp hclose ε hε
  refine ⟨k.val, k.property, fun x hx => ?_⟩
  rw [dist_eq_norm] at hkQ
  exact (ContinuousMap.norm_coe_le_norm (FQ - R k) ⟨x, hx⟩).trans hkQ.le

end OMA.Mo273178

end

open OMA.S_mo_273178 Set Filter Topology
open scoped Manifold BigOperators unitInterval

universe u

namespace OMA.Mo273178

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

section RungeTopology

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [LocallyConnectedSpace X] [LocallyCompactSpace X]

private def HasRungeComplement (s : Set X) : Prop :=
  ∀ x ∈ sᶜ, ¬ IsCompact (closure (connectedComponentIn sᶜ x))

private theorem runge_compact_superset {K₀ : Set X} (hK₀ : IsCompact K₀) (hKn₀ : K₀.Nonempty) :
    ∃ Q : Set X, IsCompact Q ∧ K₀ ⊆ interior Q ∧ HasRungeComplement Q := by
  classical
  obtain ⟨K, hK, hK₀K⟩ := exists_compact_superset hK₀
  have hKn := hKn₀.mono (hK₀K.trans interior_subset)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  let W := interior L
  have hW : IsOpen W := isOpen_interior
  let C (x : (Kᶜ : Set X)) := connectedComponentIn Kᶜ x.val
  have hCW (x : (Kᶜ : Set X)) : (C x ∩ W).Nonempty := by
    by_contra h
    have hsub : C x ⊆ Wᶜ := by
      intro y hy hyW
      exact h ⟨y, hy, hyW⟩
    have hcl : closure (C x) ⊆ Kᶜ :=
      (closure_minimal hsub isOpen_interior.isClosed_compl).trans (compl_subset_compl.mpr hKL)
    have hclosed : IsClosed (C x) := closure_subset_iff_isClosed.mp
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn x.property)) hcl)
    have hAll : C x = univ := IsClopen.eq_univ
      ⟨hclosed, hK.isClosed.isOpen_compl.connectedComponentIn⟩
      ⟨x.val, mem_connectedComponentIn x.property⟩
    obtain ⟨z, hz⟩ := hKn
    have hzC : z ∈ C x := hAll.symm ▸ mem_univ z
    exact connectedComponentIn_subset _ _ hzC hz
  have hFront : IsCompact (frontier W) :=
    hL.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal interior_subset hL.isClosed))
  obtain ⟨T, hT⟩ := hFront.elim_finite_subcover C
    (fun _ => hK.isClosed.isOpen_compl.connectedComponentIn) (by
      intro y (hy : y ∈ frontier W)
      have hyK : y ∈ Kᶜ := by
        intro hyK
        exact hy.2 (hW.interior_eq.symm ▸ (hKL hyK : y ∈ W))
      exact mem_iUnion.mpr ⟨⟨y, hyK⟩, mem_connectedComponentIn hyK⟩)
  have covered (x : (Kᶜ : Set X)) (hx : ¬ C x ⊆ W) : ∃ y ∈ T, C x = C y := by
    obtain ⟨z, hz⟩ : (C x ∩ frontier W).Nonempty := by
      by_contra he
      obtain ⟨y, hy, hyW⟩ := not_subset.mp hx
      have hn (q : X) (hq : q ∈ C x) (hqW : q ∉ W) : q ∉ closure W := by
        intro hqC
        exact he ⟨q, hq, hqC, fun h => hqW (interior_subset h)⟩
      have hU : C x ⊆ W ∪ (closure W)ᶜ := fun q hq =>
        if hqW : q ∈ W then Or.inl hqW else Or.inr (hn q hq hqW)
      obtain ⟨q, _, hqW, hqC⟩ := (isPreconnected_connectedComponentIn (x := x.val) (F := Kᶜ))
        W (closure W)ᶜ isOpen_interior isClosed_closure.isOpen_compl hU (hCW x) ⟨y, hy, hn y hy hyW⟩
      exact hqC (subset_closure hqW)
    obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.mp (hT hz.2)
    exact ⟨y, hy, (connectedComponentIn_eq hz.1).trans (connectedComponentIn_eq hyz).symm⟩
  let B := ⋃ i : {i : (Kᶜ : Set X) // ¬ IsCompact (closure (C i))}, C i.val
  let Q := Bᶜ
  have hB : IsOpen B := isOpen_iUnion fun _ => hK.isClosed.isOpen_compl.connectedComponentIn
  have hKQ : K ⊆ Q := by
    intro x hxK hxB
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxB
    exact connectedComponentIn_subset _ _ hi hxK
  let T₀ := T.filter fun i => IsCompact (closure (C i))
  let L' := L ∪ ⋃ i ∈ T₀, closure (C i)
  have hL' : IsCompact L' := hL.union (T₀.isCompact_biUnion fun i hi => (Finset.mem_filter.mp hi).2)
  have hQL' : Q ⊆ L' := by
    intro x hx
    by_cases hxL : x ∈ L
    · exact Or.inl hxL
    have hxK : x ∈ Kᶜ := fun h => hxL (interior_subset (hKL h))
    let z : (Kᶜ : Set X) := ⟨x, hxK⟩
    obtain ⟨i, hi, he⟩ := covered z fun h => hxL (interior_subset (h (mem_connectedComponentIn hxK)))
    have hxi : x ∈ C i := he ▸ mem_connectedComponentIn hxK
    by_cases hc : IsCompact (closure (C i))
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hc⟩, subset_closure hxi⟩)
    · exact (hx (mem_iUnion.mpr ⟨⟨i, hc⟩, hxi⟩)).elim
  refine ⟨Q, hL'.of_isClosed_subset hB.isClosed_compl hQL',
    hK₀K.trans (interior_mono hKQ), ?_⟩
  intro x hx hc
  have hQB : Qᶜ = B := compl_compl _
  rw [hQB] at hx hc
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hs : C i.val ⊆ connectedComponentIn B x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hi (subset_iUnion (fun j : {i : (Kᶜ : Set X) // ¬ IsCompact (closure (C i))} => C j.val) i)
  exact i.property (hc.of_isClosed_subset isClosed_closure (closure_mono hs))

private theorem runge_compact_exhaustion [SigmaCompactSpace X] :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (∀ n, HasRungeComplement (K n)) ∧
      (∀ n, K n ⊆ interior (K (n + 1))) ∧ (∀ x : X, ∃ n, x ∈ interior (K n)) := by
  classical
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  let S := {K : Set X // IsCompact K ∧ HasRungeComplement K}
  have hbase : Nonempty S := by
    obtain ⟨K, hc, _, hr⟩ := runge_compact_superset (isCompact_singleton (x := x₀))
      (singleton_nonempty x₀)
    exact ⟨⟨K, hc, hr⟩⟩
  have hstep (n : ℕ) (W : S) :
      ∃ K : S, W.val ∪ compactCovering X n ⊆ interior K.val := by
    let L := (W.val ∪ compactCovering X n) ∪ {x₀}
    have hc : IsCompact L :=
      (W.property.1.union (isCompact_compactCovering X n)).union isCompact_singleton
    have hn : L.Nonempty := ⟨x₀, Or.inr rfl⟩
    obtain ⟨K, hK, hs, hr⟩ := runge_compact_superset hc hn
    exact ⟨⟨K, hK, hr⟩, fun _ hx => hs (Or.inl hx)⟩
  let f : ℕ → S := Nat.rec (Classical.choice hbase) fun n W => Classical.choose (hstep n W)
  have hf (n : ℕ) : (f n).val ∪ compactCovering X n ⊆ interior (f (n + 1)).val :=
    Classical.choose_spec (hstep n (f n))
  refine ⟨fun n => (f n).val, fun n => (f n).property.1, fun n => (f n).property.2,
    fun n _ hx => hf n (Or.inl hx), ?_⟩
  intro x
  obtain ⟨n, hn⟩ := exists_mem_compactCovering x
  exact ⟨n + 1, hf n (Or.inr hn)⟩

private theorem runge_components_escape_compact {K W L : Set X}
    (hK : IsClosed K) (hW : IsOpen W) (hL : IsCompact L) (hLW : L ⊆ W)
    (hr : HasRungeComplement K) {x : X} (hx : x ∈ W ∩ Kᶜ) :
    ∃ y ∈ connectedComponentIn (W ∩ Kᶜ) x, y ∉ L := by
  classical
  by_contra! h
  let C := connectedComponentIn (W ∩ Kᶜ) x
  let D := connectedComponentIn Kᶜ x
  have hCD : C ⊆ D := connectedComponentIn_mono x inter_subset_right
  have hCopen : IsOpen C := (hW.inter hK.isOpen_compl).connectedComponentIn
  have hclW : closure C ⊆ W := (closure_minimal h hL.isClosed).trans hLW
  have hCcl : closure C ∩ D ⊆ C := by
    intro y hy
    have hy' : y ∈ W ∩ Kᶜ := ⟨hclW hy.1, connectedComponentIn_subset _ _ hy.2⟩
    have hop : IsOpen (connectedComponentIn (W ∩ Kᶜ) y) :=
      (hW.inter hK.isOpen_compl).connectedComponentIn
    obtain ⟨z, hz, hzC⟩ := mem_closure_iff.mp hy.1 _ hop (mem_connectedComponentIn hy')
    have he := (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzC).symm
    change y ∈ connectedComponentIn (W ∩ Kᶜ) x
    rw [← he]
    exact mem_connectedComponentIn hy' 
  have hDsubset : D ⊆ C := by
    by_contra! hDC
    obtain ⟨y, hy, hyC⟩ := not_subset.mp hDC
    have hycl : y ∉ closure C := fun h' => hyC (hCcl ⟨h', hy⟩)
    have hun : D ⊆ C ∪ (closure C)ᶜ := fun z hz =>
      if hz' : z ∈ closure C then Or.inl (hCcl ⟨hz', hz⟩) else Or.inr hz'
    have hxx : x ∈ C := mem_connectedComponentIn hx
    obtain ⟨z, _, hz, hzc⟩ := (isPreconnected_connectedComponentIn (x := x) (F := Kᶜ))
      C (closure C)ᶜ hCopen isClosed_closure.isOpen_compl hun ⟨x, hCD hxx, hxx⟩ ⟨y, hy, hycl⟩
    exact hzc (subset_closure hz)
  exact hr x hx.2 (hL.of_isClosed_subset isClosed_closure (closure_minimal (hDsubset.trans h) hL.isClosed))

end RungeTopology

section Analytic

open scoped ContDiff

private theorem uniformLimit_holomorphicOn [IsManifold 𝓘(ℂ, ℂ) 1 X]
    {V : Set X} (hV : IsOpen V) {f : ℕ → X → ℂ} {g : X → ℂ}
    (hu : TendstoUniformlyOn f g atTop V)
    (hf : ∀ᶠ n in atTop, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (f n) V) :
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g V := by
  have hg : ContinuousOn g V := hu.continuousOn (hf.frequently.mono fun _ h => h.continuousOn)
  intro x hx
  let e := chartAt ℂ x
  let W := e.target ∩ e.symm ⁻¹' V
  have hW : IsOpen W := e.isOpen_inter_preimage_symm hV
  have hw : e x ∈ W := ⟨e.map_source (mem_chart_source ℂ x), by simpa [e] using hx⟩
  have he : TendstoUniformlyOn (fun n => f n ∘ e.symm) (g ∘ e.symm) atTop W :=
    (hu.comp e.symm).mono inter_subset_right
  have hF : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n ∘ e.symm) W := by
    filter_upwards [hf] with n hn z hz
    have hM := (hn _ hz.2).mdifferentiableAt (hV.mem_nhds hz.2)
    have hS := (mdifferentiableAt_iff_source_of_mem_source («I» := 𝓘(ℂ, ℂ))
      (I' := 𝓘(ℂ, ℂ)) (x := x) (e.symm.map_source hz.1)).mp hM
    have hD : DifferentiableAt ℂ (f n ∘ e.symm) (e (e.symm z)) := by
      simpa only [mfld_simps, mdifferentiableWithinAt_univ,
        mdifferentiableAt_iff_differentiableAt] using hS
    rw [e.right_inv hz.1] at hD
    exact hD.differentiableWithinAt
  have hD := ((he.tendstoLocallyUniformlyOn.differentiableOn hF hW) _ hw).differentiableAt (hW.mem_nhds hw)
  apply MDifferentiableAt.mdifferentiableWithinAt
  refine (mdifferentiableAt_iff g x).mpr ⟨(hg x hx).continuousAt (hV.mem_nhds hx), ?_⟩
  simpa only [mfld_simps, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_def, id, differentiableWithinAt_univ] using hD

private theorem globalDbar_of_approximants [IsManifold 𝓘(ℂ, ℂ) 1 X]
    {ι : Type u} {U : ι → Set X} (a : ι → X → ℂ)
    (V : ℕ → Set X) (hV : ∀ n, IsOpen (V n)) (hmono : Monotone V)
    (hcover : ∀ x : X, ∃ n, x ∈ V n) (f : ℕ → X → ℂ)
    (hf : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f n) (V n))
    (hd : ∀ n i x, x ∈ V n → x ∈ U i → dbar (f n) x = dbar (a i) x)
    (hUcover : ∀ x : X, ∃ i, x ∈ U i)
    (hstep : ∀ n, 0 < n → ∀ x ∈ V (n - 1), ‖f (n + 1) x - f n x‖ ≤ (1 / 2 : ℝ) ^ n) :
    ∃ g : X → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g ∧
      ∀ i x, x ∈ U i → dbar g x = dbar (a i) x := by
  let Δ (k : ℕ) (x : X) := f (k + 1) x - f k x
  let g (x : X) := (∑' k, Δ k x) + f 0 x
  have hsum (n : ℕ) (x : X) : ∑ k ∈ Finset.range n, Δ k x = f n x - f 0 x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [Δ]
      abel
  have hu (m : ℕ) : TendstoUniformlyOn f g atTop (V m) := by
    have ht := tendstoUniformlyOn_tsum_nat_eventually (f := Δ) (s := V m)
      (u := fun n => (1 / 2 : ℝ) ^ n)
      (summable_geometric_of_norm_lt_one (by norm_num)) (by
        filter_upwards [eventually_ge_atTop (m + 1)] with n hn x hx
        exact hstep n (by omega) x (hmono (by omega) hx))
    rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
    intro ε hε
    filter_upwards [ht ε hε] with n hn x hx
    specialize hn x hx
    rw [hsum, dist_eq_norm] at hn
    rw [dist_eq_norm]
    apply lt_of_eq_of_lt _ hn
    congr 1
    dsimp [g]
    abel
  have hfAt (n : ℕ) (x : X) (hx : x ∈ V n) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f n) x :=
    (hf n x hx).contMDiffAt ((hV n).mem_nhds hx)
  have hhol (m : ℕ) :
      MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (g - f m) (V m) := by
    apply uniformLimit_holomorphicOn (hV m) (f := fun n => f n - f m)
    · have h := hu m
      rw [Metric.tendstoUniformlyOn_iff] at h ⊢
      intro ε hε
      filter_upwards [h ε hε] with n hn x hx
      simpa only [Pi.sub_apply, dist_sub_right] using hn x hx
    · filter_upwards [eventually_ge_atTop m] with n hn x hx
      obtain ⟨i, hi⟩ := hUcover x
      have hxn := hmono hn hx
      have hrn := (hfAt n x hxn).mdifferentiableAt (by simp)
      have hrm := (hfAt m x hx).mdifferentiableAt (by simp)
      apply MDifferentiableAt.mdifferentiableWithinAt
      apply (rdifferentiable_iff_holomorphic (hrn.sub hrm)).mp
      rw [dbar_sub hrn hrm, hd n i x hxn hi, hd m i x hx hi, sub_self]
  have hdiff (m : ℕ) (x : X) (hx : x ∈ V m) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g - f m) x :=
    holomorphic_realSmoothAt (hV m) (hhol m) hx
  have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g := by
    intro x
    obtain ⟨m, hm⟩ := hcover x
    have hadd := (hdiff m x hm).add (hfAt m x hm)
    simpa only [sub_add_cancel] using hadd
  refine ⟨g, hg, ?_⟩
  intro i x hx
  obtain ⟨m, hm⟩ := hcover x
  have hG := (hg x).mdifferentiableAt (by simp)
  have hM := (hfAt m x hm).mdifferentiableAt (by simp)
  have hz := (rdifferentiable_iff_holomorphic (hG.sub hM)).mpr
    ((hhol m x hm).mdifferentiableAt ((hV m).mem_nhds hm))
  rw [dbar_sub hG hM, sub_eq_zero] at hz
  exact hz.trans (hd m i x hm hx)

private theorem globalDbar_of_rungeExhaustion [IsManifold 𝓘(ℂ, ℂ) 1 X]
    {ι : Type u} {U : ι → Set X} (hUcover : ∀ x : X, ∃ i, x ∈ U i)
    (a : ι → X → ℂ) (V : ℕ → Set X) (hV : ∀ n, IsOpen (V n)) (hmono : Monotone V)
    (hcover : ∀ x : X, ∃ n, x ∈ V n)
    (hlocal : ∀ n, ∃ f : X → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (V n) ∧
      ∀ i x, x ∈ V n → x ∈ U i → dbar f x = dbar (a i) x)
    (hrunge : ∀ (n : ℕ), 0 < n → ∀ (F : X → ℂ),
      MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) F (V n) →
      ∀ ε : ℝ, 0 < ε → ∃ k : X → ℂ,
        MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k (V (n + 1)) ∧
        ∀ x ∈ V (n - 1), ‖F x - k x‖ ≤ ε) :
    ∃ g : X → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g ∧
      ∀ i x, x ∈ U i → dbar g x = dbar (a i) x := by
  classical
  let S (n : ℕ) := { f : X → ℂ // ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (V n) ∧
    ∀ i x, x ∈ V n → x ∈ U i → dbar f x = dbar (a i) x }
  have extend (n : ℕ) (f : S n) :
      ∃ f' : S (n + 1), 0 < n → ∀ x ∈ V (n - 1),
        ‖f'.val x - f.val x‖ ≤ (1 / 2 : ℝ) ^ n := by
    obtain ⟨u, hu, hdu⟩ := hlocal (n + 1)
    by_cases hn : 0 < n
    · have hdiff : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (u - f.val) (V n) := by
        intro x hx
        obtain ⟨i, hi⟩ := hUcover x
        have hx' := hmono n.le_succ hx
        have huR := ((hu x hx').contMDiffAt ((hV _).mem_nhds hx')).mdifferentiableAt (by simp)
        have hfR := ((f.property.1 x hx).contMDiffAt ((hV _).mem_nhds hx)).mdifferentiableAt (by simp)
        apply MDifferentiableAt.mdifferentiableWithinAt
        apply (rdifferentiable_iff_holomorphic (huR.sub hfR)).mp
        rw [dbar_sub huR hfR, hdu i x hx' hi, f.property.2 i x hx hi, sub_self]
      obtain ⟨k, hk, hclose⟩ := hrunge n hn (u - f.val) hdiff ((1 / 2) ^ n) (by positivity)
      have hkR (x : X) (hx : x ∈ V (n + 1)) :=
        holomorphic_realSmoothAt (hV (n + 1)) hk hx
      have hG : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (u - k) (V (n + 1)) := by
        intro x hx
        exact (hu x hx).sub (hkR x hx).contMDiffWithinAt
      have hGd (i : ι) (x : X) (hx : x ∈ V (n + 1)) (hi : x ∈ U i) :
          dbar (u - k) x = dbar (a i) x := by
        have huR := ((hu x hx).contMDiffAt ((hV _).mem_nhds hx)).mdifferentiableAt (by simp)
        have hkd := (hkR x hx).mdifferentiableAt (by simp)
        have hz := (rdifferentiable_iff_holomorphic hkd).mpr
          ((hk x hx).mdifferentiableAt ((hV _).mem_nhds hx))
        rw [dbar_sub huR hkd, hz, sub_zero, hdu i x hx hi]
      refine ⟨⟨u - k, hG, hGd⟩, fun _ x hx => ?_⟩
      change ‖u x - k x - f.val x‖ ≤ _
      convert hclose x hx using 2
      change u x - k x - f.val x = u x - f.val x - k x
      abel
    · exact ⟨⟨u, hu, hdu⟩, fun hn' => (hn hn').elim⟩
  have hbase : Nonempty (S 0) := by
    obtain ⟨u, hu, hdu⟩ := hlocal 0
    exact ⟨⟨u, hu, hdu⟩⟩
  let f : (n : ℕ) → S n := Nat.rec (Classical.choice hbase) fun n p =>
    Classical.choose (extend n p)
  exact globalDbar_of_approximants a V hV hmono hcover (fun n => (f n).val)
    (fun n => (f n).property.1) (fun n => (f n).property.2) hUcover
    (fun n => Classical.choose_spec (extend n (f n)))

private theorem globalDbar [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    [IsManifold 𝓘(ℂ, ℂ) 1 X] (hn : ¬ IsCompact (univ : Set X))
    (ι : Type u) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x : X, ∃ i, x ∈ U i)
    (a : ι → X → ℂ)
    (ha : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (a i) (U i))
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j → dbar (a i) x = dbar (a j) x) :
    ∃ g : X → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g ∧
      ∀ i x, x ∈ U i → dbar g x = dbar (a i) x := by
  letI : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  obtain ⟨K, hK, hKr, hKn, hKcover⟩ := runge_compact_exhaustion (X := X)
  let V (n : ℕ) := interior (K n)
  have hV (n : ℕ) : IsOpen (V n) := isOpen_interior
  have hmono : Monotone V := monotone_nat_of_le_succ
    (fun n => interior_subset.trans (hKn n))
  have hlocal (n : ℕ) := dbar_solve_on_interior hn (hK n) U a hU hcover ha hcompat
  apply globalDbar_of_rungeExhaustion hcover a V hV hmono hKcover hlocal
  intro n hn₀ F hF ε hε
  have hQU : K (n - 1) ⊆ V n := by
    have he : n - 1 + 1 = n := by omega
    simpa only [he] using hKn (n - 1)
  have hQV := hQU.trans (hmono n.le_succ)
  have hesc (x : X) (hx : x ∈ (K (n - 1))ᶜ) :
      ∃ y ∈ connectedComponentIn (K (n - 1))ᶜ x, y ∉ K (n + 2) := by
    simpa only [univ_inter] using
      runge_components_escape_compact (W := (univ : Set X)) ((hK (n - 1)).isClosed)
        isOpen_univ (hK (n + 2)) (subset_univ _) (hKr (n - 1)) ⟨mem_univ x, hx⟩
  obtain ⟨k, hk, hclose⟩ := holomorphic_approximation hn (hK (n - 1))
    (hK (n + 2)) (hV n) hQU hQV
    (interior_subset.trans (hKn (n + 1))) hesc hF hε
  exact ⟨k, hk, fun x hx => hclose x (interior_subset hx)⟩

private theorem cech_vanishes [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [IsManifold 𝓘(ℂ, ℂ) 1 X]
    (hn : ¬ IsCompact (Set.univ : Set X)) : HolomorphicCechH1Vanishes X := by
  classical
  intro ι U hU hcover c hc hcc
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ X := realSmoothManifold
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    isClosed_univ U hU (fun x _ => mem_iUnion.mpr (hcover x))
  let a (i : ι) (x : X) : ℂ := ∑ᶠ k, ρ k x • c k i x
  have ha (i : ι) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (a i) (U i) := by
    intro x hxi
    apply ContMDiffAt.contMDiffWithinAt
    apply ρ.contMDiffAt_finsum
    intro k hxk
    exact holomorphic_realSmoothAt ((hU k).inter (hU i)) (hc k i) ⟨hρ k hxk, hxi⟩
  have ha_split (i j : ι) (x : X) (hxi : x ∈ U i) (hxj : x ∈ U j) :
      a j x = a i x + c i j x := by
    simp only [a, ← ρ.sum_finsupport_smul_eq_finsum]
    calc
      ∑ k ∈ ρ.finsupport x, ρ k x • c k j x =
          ∑ k ∈ ρ.finsupport x, ρ k x • (c k i x + c i j x) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hxk : x ∈ U k := hρ k (subset_tsupport _ ((ρ.mem_finsupport x).mp hk))
        rw [hcc k i j x hxk hxi hxj]
      _ = _ := by
        simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
          ρ.sum_finsupport x (mem_univ x), one_smul]
  have had (i : ι) (x : X) (hxi : x ∈ U i) :
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a i) x :=
    ((ha i x hxi).contMDiffAt ((hU i).mem_nhds hxi)).mdifferentiableAt (by simp)
  have hcompat (i j : ι) (x : X) (hxi : x ∈ U i) (hxj : x ∈ U j) :
      dbar (a i) x = dbar (a j) x := by
    have he : a j - a i =ᶠ[𝓝 x] c i j := by
      filter_upwards [(hU i).mem_nhds hxi, (hU j).mem_nhds hxj] with y hyi hyj
      change a j y - a i y = _
      rw [ha_split i j y hyi hyj]
      abel
    have hcAt := (hc i j x ⟨hxi, hxj⟩).mdifferentiableAt
      (((hU i).inter (hU j)).mem_nhds ⟨hxi, hxj⟩)
    have hhol := he.mdifferentiableAt_iff.mpr hcAt
    have hz := (rdifferentiable_iff_holomorphic ((had j x hxj).sub (had i x hxi))).mpr hhol
    rw [dbar_sub (had j x hxj) (had i x hxi), sub_eq_zero] at hz
    exact hz.symm
  obtain ⟨g, hg, hgd⟩ := globalDbar hn ι U hU hcover a ha hcompat
  refine ⟨fun i => a i - g, ?_, ?_⟩
  · intro i x hx
    have hgAt : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x :=
      hg.contMDiffAt.mdifferentiableAt (by simp)
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply (rdifferentiable_iff_holomorphic ((had i x hx).sub hgAt)).mp
    rw [dbar_sub (had i x hx) hgAt, hgd i x hx, sub_self]
  · intro i j x hxi hxj
    change c i j x = (a j x - g x) - (a i x - g x)
    rw [ha_split i j x hxi hxj]
    abel

end Analytic

variable [IsManifold 𝓘(ℂ, ℂ) 1 X]

private theorem zero_deriv_eventually_const {f : X → ℂ} {U : Set X}
    (hU : IsOpen U) (hf : IsPrimitiveOn f (fun _ => 0) U) {x : X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  let e := chartAt ℂ x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  let V : Set ℂ := e.target ∩ e.symm ⁻¹' U
  have hV : IsOpen V :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hxV : e x ∈ V := ⟨e.map_source hxs, by simpa only [mem_preimage, e.left_inv hxs]⟩
  have hD (z : ℂ) (hz : z ∈ V) : HasFDerivAt (f ∘ e.symm) (0 : ℂ →L[ℂ] ℂ) z := by
    have h := (hf (e.symm z) hz.2).comp z
      (mdifferentiableAt_atlas_symm («I» := 𝓘(ℂ, ℂ))
        (ChartedSpace.chart_mem_atlas x) hz.1).hasMFDerivAt
    exact (h.congr_mfderiv (ContinuousLinearMap.zero_comp _)).hasFDerivAt
  have hW : IsOpen (V ∩ (f ∘ e.symm) ⁻¹' {f x}) :=
    hV.isOpen_inter_preimage_of_fderiv_eq_zero
      (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hD z hz).fderiv) _
  have hmem : e x ∈ V ∩ (f ∘ e.symm) ⁻¹' {f x} :=
    ⟨hxV, by simp [Function.comp_def, e.left_inv hxs]⟩
  have he : ContinuousAt e x :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hxs)
  filter_upwards [he (hW.mem_nhds hmem), e.open_source.mem_nhds hxs] with y hy hys
  simpa [Function.comp_def, e.left_inv hys] using hy.2

private theorem primitive_difference {ω : CotangentSection X} {U V : Set X}
    {f g : X → ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hf : IsPrimitiveOn f ω U) (hg : IsPrimitiveOn g ω V) {x : X}
    (hxU : x ∈ U) (hxV : x ∈ V) :
    ∀ᶠ y in 𝓝 x, f y - g y = f x - g x := by
  apply zero_deriv_eventually_const (hU.inter hV) _ ⟨hxU, hxV⟩
  intro y hy
  change HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (f - g) y 0
  exact ((hf y hy.1).sub (hg y hy.2)).congr_mfderiv (sub_self _)

private structure PrimitiveSpace (ω : CotangentSection X) where
  base : X
  value : ℂ

namespace PrimitiveSpace

variable {ω : CotangentSection X}

private def graph (U : Set X) (f : X → ℂ) : Set (PrimitiveSpace ω) :=
  {p | p.base ∈ U ∧ p.value = f p.base}

private def generators (ω : CotangentSection X) : Set (Set (PrimitiveSpace ω)) :=
  {W | (∃ U : Set X, IsOpen U ∧ W = base ⁻¹' U) ∨
    ∃ (U : Set X) (f : X → ℂ), IsOpen U ∧ IsPrimitiveOn f ω U ∧ W = graph U f}

private instance : TopologicalSpace (PrimitiveSpace ω) :=
  TopologicalSpace.generateFrom (generators ω)

private theorem open_graph {U : Set X} {f : X → ℂ} (hU : IsOpen U)
    (hf : IsPrimitiveOn f ω U) : IsOpen (graph (ω := ω) U f) :=
  TopologicalSpace.GenerateOpen.basic _ (Or.inr ⟨U, f, hU, hf, rfl⟩)

private theorem continuous_base : Continuous (base : PrimitiveSpace ω → X) :=
  continuous_def.mpr fun U hU =>
    TopologicalSpace.GenerateOpen.basic _ (Or.inl ⟨U, hU, rfl⟩)

private theorem primitive_add_const {U : Set X} {f : X → ℂ}
    (hf : IsPrimitiveOn f ω U) (c : ℂ) :
    IsPrimitiveOn (fun x => f x + c) ω U := by
  intro x hx
  change HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (f + fun _ => c) x (ω x)
  exact ((hf x hx).add (hasMFDerivAt_const c x)).congr_mfderiv (add_zero _)

private theorem continuous_section {U : Set X} {f : X → ℂ} (hU : IsOpen U)
    (hf : IsPrimitiveOn f ω U) :
    Continuous (fun x : U => (⟨x, f x⟩ : PrimitiveSpace ω)) := by
  apply continuous_generateFrom_iff.mpr
  rintro W (⟨V, hV, rfl⟩ | ⟨V, g, hV, hg, rfl⟩)
  · exact hV.preimage continuous_subtype_val
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    change (x : X) ∈ V ∧ f x = g x at hx
    have h := primitive_difference hU hV hf hg x.2 hx.1
    have hv := hV.mem_nhds hx.1
    have hs : ContinuousAt (Subtype.val : U → X) x := continuous_subtype_val.continuousAt
    filter_upwards [hs h, hs hv] with y hy hyv
    exact ⟨hyv, sub_eq_zero.mp (hy.trans (sub_eq_zero.mpr hx.2))⟩

private theorem locally_graph {A : Type*} [TopologicalSpace A]
    {U : Set X} {f : X → ℂ} (hU : IsOpen U) (hf : IsPrimitiveOn f ω U)
    {P : A → PrimitiveSpace ω} (hP : Continuous P) {t : A} (ht : (P t).base ∈ U) :
    ∀ᶠ s in 𝓝 t, (P s).value - f (P s).base = (P t).value - f (P t).base := by
  let c := (P t).value - f (P t).base
  have h : P t ∈ graph U (fun x => f x + c) := ⟨ht, by dsimp [c]; abel⟩
  filter_upwards [(open_graph hU (primitive_add_const hf c)).preimage hP |>.mem_nhds h]
    with s hs
  change (P s).base ∈ U ∧ (P s).value = f (P s).base + c at hs
  rw [hs.2]
  change f (P s).base + c - f (P s).base = c
  abel

private theorem covering (ω : holomorphicOneForms X) :
    IsCoveringMap (base : PrimitiveSpace ω → X) := by
  intro x
  obtain ⟨U, hU, hx, f, hf⟩ := ω.property x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage («I» := WithDiscreteTopology ℂ)
  refine ⟨inferInstance, U, hx, hU, hU.preimage continuous_base,
    { toFun := fun p => (⟨p.1.base, p.2⟩, .toTopology ⊥ (p.1.value - f p.1.base))
      invFun := fun q => ⟨⟨q.1, f q.1 + q.2.ofTopology⟩, q.1.2⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, ?_⟩
  · rintro ⟨⟨x, v⟩, hx⟩
    apply Subtype.ext
    change (⟨x, f x + (v - f x)⟩ : PrimitiveSpace (ω : CotangentSection X)) = ⟨x, v⟩
    congr 1
    abel
  · rintro ⟨p, ⟨v⟩⟩
    apply Prod.ext
    · rfl
    · change WithTopology.toTopology ⊥ (f p + v - f p) = WithTopology.toTopology ⊥ v
      congr 1
      abel
  · refine Continuous.prodMk (Continuous.subtype_mk
      (continuous_base.comp continuous_subtype_val) _) ?_
    refine (IsLocallyConstant.iff_continuous _).mp
      ((IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_)
    filter_upwards [locally_graph hU hf continuous_subtype_val p.2] with q hq
    exact congr_arg (WithTopology.toTopology ⊥) hq
  · refine Continuous.subtype_mk ?_ _
    simp only [continuous_iff_continuousAt, continuousAt_prod_of_discrete_right]
    intro q
    exact (continuous_section hU (primitive_add_const hf q.2.ofTopology)).continuousAt
  · intro p
    rfl

end PrimitiveSpace

open PrimitiveSpace

private noncomputable def lift {a b : X} (ω : holomorphicOneForms X)
    (γ : Path a b) (c : ℂ) : C(I, PrimitiveSpace (ω : CotangentSection X)) :=
  (covering ω).liftPath γ ⟨a, c⟩ γ.source

private theorem lift_base {a b : X} (ω : holomorphicOneForms X)
    (γ : Path a b) (c : ℂ) (r : I) : (lift ω γ c r).base = γ r :=
  congr_fun ((covering ω).liftPath_lifts γ ⟨a, c⟩ γ.source) r

private theorem lift_zero {a b : X} (ω : holomorphicOneForms X)
    (γ : Path a b) (c : ℂ) : lift ω γ c 0 = ⟨a, c⟩ :=
  (covering ω).liftPath_zero γ ⟨a, c⟩ γ.source

private noncomputable def integral {a b : X} (ω : holomorphicOneForms X)
    (γ : Path a b) : ℂ := (lift ω γ 0 1).value

private noncomputable def extendLift {a b : X} (ω : holomorphicOneForms X)
    (γ : Path a b) (r : ℝ) : PrimitiveSpace (ω : CotangentSection X) :=
  lift ω γ 0 (projIcc 0 1 zero_le_one r)

private theorem extendLift_base {a b : X} (ω : holomorphicOneForms X)
    (γ : Path a b) (r : ℝ) : (extendLift ω γ r).base = γ.extend r :=
  lift_base ω γ 0 _

private theorem increment {a b : X} (ω : holomorphicOneForms X) (γ : Path a b)
    {s t : ℝ} (hst : s ≤ t) {U : Set X} {f : X → ℂ} (hU : IsOpen U)
    (hf : IsPrimitiveOn f ω U) (hm : MapsTo γ.extend (Icc s t) U) :
    (extendLift ω γ t).value - (extendLift ω γ s).value =
      f (γ.extend t) - f (γ.extend s) := by
  let P : Icc s t → PrimitiveSpace (ω : CotangentSection X) := fun r => extendLift ω γ r
  have hc : Continuous P := (lift ω γ 0).continuous.comp
    (continuous_projIcc.comp continuous_subtype_val)
  let F := fun r : Icc s t => (P r).value - f (P r).base
  have hF : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq _).mpr fun r =>
    locally_graph hU hf hc (by simpa only [P, extendLift_base] using hm r.2)
  letI : PreconnectedSpace (Icc s t) := Subtype.preconnectedSpace isPreconnected_Icc
  have he := hF.apply_eq_of_preconnectedSpace ⟨t, right_mem_Icc.mpr hst⟩
    ⟨s, left_mem_Icc.mpr hst⟩
  dsimp only [F, P] at he
  rw [extendLift_base, extendLift_base] at he
  linear_combination he

private theorem exists_subdivision {a b : X} (γ : Path a b) {ι : Type*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ (n : ℕ) (t : ℕ → ℝ) (j : ℕ → ι), t 0 = 0 ∧ t n = 1 ∧ Monotone t ∧
      ∀ k, MapsTo γ.extend (Icc (t k) (t (k + 1))) (U (j k)) := by
  classical
  obtain ⟨t, h0, hm, ⟨n, hn⟩, hp⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' U i) (fun i => (hU i).preimage γ.continuous)
    (fun r _ => mem_iUnion.mpr (hcover (γ r)))
  choose j hj using hp
  refine ⟨n, fun k => t k, j, congr_arg Subtype.val h0, congr_arg Subtype.val (hn n le_rfl),
    fun i k hik => hm hik, ?_⟩
  intro k r hr
  have hri : r ∈ (Icc 0 1 : Set ℝ) :=
    ⟨(t k).2.1.trans hr.1, hr.2.trans (t (k + 1)).2.2⟩
  rw [γ.extend_apply hri]
  exact hj k (show (⟨r, hri⟩ : I) ∈ Icc (t k) (t (k + 1)) from hr)

private theorem integral_eq_sum {a b : X} (ω : holomorphicOneForms X) (γ : Path a b)
    {n : ℕ} {t : ℕ → ℝ} {U : ℕ → Set X} {f : ℕ → X → ℂ}
    (h0 : t 0 = 0) (h1 : t n = 1) (ht : ∀ i < n, t i ≤ t (i + 1))
    (hp : ∀ i < n, IsOpen (U i) ∧ MapsTo γ.extend (Icc (t i) (t (i + 1))) (U i) ∧
      IsPrimitiveOn (f i) ω (U i)) :
    integral ω γ = ∑ i ∈ Finset.range n, (f i (γ.extend (t (i + 1))) - f i (γ.extend (t i))) := by
  calc
    integral ω γ = (extendLift ω γ (t n)).value - (extendLift ω γ (t 0)).value := by
      rw [h0, h1]
      simp [extendLift, integral, projIcc_of_mem, lift_zero]
    _ = ∑ i ∈ Finset.range n, ((extendLift ω γ (t (i + 1))).value -
        (extendLift ω γ (t i)).value) := (Finset.sum_range_sub (fun i =>
          (extendLift ω γ (t i)).value) n).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact increment ω γ (ht i hi') (hp i hi').1 (hp i hi').2.2 (hp i hi').2.1

private theorem integral_spec {a b : X} (ω : holomorphicOneForms X)
    (γ : Path a b) (z : ℂ) : HasPathIntegral ω γ z ↔ integral ω γ = z := by
  constructor
  · rintro ⟨n, t, U, f, h0, h1, ht, hp, rfl⟩
    exact integral_eq_sum ω γ h0 h1 ht hp
  · rintro rfl
    classical
    choose U hU hx f hf using ω.property
    obtain ⟨n, t, j, h0, h1, hm, hp⟩ :=
      exists_subdivision γ U hU (fun x => ⟨x, hx x⟩)
    refine ⟨n, t, U ∘ j, f ∘ j, h0, h1, fun i _ => hm i.le_succ,
      fun i _ => ⟨hU _, hp i, hf _⟩, ?_⟩
    exact integral_eq_sum ω γ h0 h1 (fun i _ => hm i.le_succ)
      (fun i _ => ⟨hU (j i), hp i, hf (j i)⟩)

private theorem integral_of_primitive {a b : X} (ω : holomorphicOneForms X)
    (γ : Path a b) {U : Set X} {f : X → ℂ} (hU : IsOpen U)
    (hf : IsPrimitiveOn f ω U) (hm : range γ ⊆ U) : integral ω γ = f b - f a := by
  have h := increment ω γ zero_le_one hU hf fun x hx => hm ⟨⟨x, hx⟩, (γ.extend_apply hx).symm⟩
  simpa [extendLift, integral, Path.extend_zero, Path.extend_one, projIcc_of_mem, lift_zero] using h

private theorem integral_add {a b : X} (ω η : holomorphicOneForms X) (γ : Path a b) :
    integral (ω + η) γ = integral ω γ + integral η γ := by
  classical
  choose U hU hx f hf using ω.property
  choose V hV hy g hg using η.property
  obtain ⟨n, t, j, h0, h1, hm, hp⟩ :=
    exists_subdivision γ (fun x => U x ∩ V x) (fun x => (hU x).inter (hV x))
      (fun x => ⟨x, hx x, hy x⟩)
  have ht (i : ℕ) (_ : i < n) := hm i.le_succ
  have hω := integral_eq_sum ω γ (U := U ∘ j) (f := f ∘ j) h0 h1 ht
    (fun i _ => ⟨hU _, fun r hr => (hp i hr).1, hf _⟩)
  have hη := integral_eq_sum η γ (U := V ∘ j) (f := g ∘ j) h0 h1 ht
    (fun i _ => ⟨hV _, fun r hr => (hp i hr).2, hg _⟩)
  rw [hω, hη, ← Finset.sum_add_distrib,
    integral_eq_sum (ω + η) γ (U := fun i => U (j i) ∩ V (j i))
      (f := fun i => f (j i) + g (j i)) h0 h1 ht
      (fun i _ => ⟨(hU _).inter (hV _), hp i, fun r hr => (hf _ r hr.1).add (hg _ r hr.2)⟩)]
  apply Finset.sum_congr rfl
  intro i _
  change f (j i) _ + g (j i) _ - (f (j i) _ + g (j i) _) = _
  dsimp only [Function.comp_apply]
  abel

private theorem integral_smul {a b : X} (c : ℂ) (ω : holomorphicOneForms X) (γ : Path a b) :
    integral (c • ω) γ = c • integral ω γ := by
  classical
  choose U hU hx f hf using ω.property
  obtain ⟨n, t, j, h0, h1, hm, hp⟩ :=
    exists_subdivision γ U hU (fun x => ⟨x, hx x⟩)
  have ht (i : ℕ) (_ : i < n) := hm i.le_succ
  rw [integral_eq_sum ω γ (U := U ∘ j) (f := f ∘ j) h0 h1 ht
      (fun i _ => ⟨hU _, hp i, hf _⟩), Finset.smul_sum,
    integral_eq_sum (c • ω) γ (U := U ∘ j) (f := fun i => c • f (j i)) h0 h1 ht
      (fun i _ => ⟨hU _, hp i, fun r hr => (hf _ r hr).const_smul c⟩)]
  apply Finset.sum_congr rfl
  intro i _
  exact (smul_sub c (f (j i) (γ.extend (t (i + 1)))) (f (j i) (γ.extend (t i)))).symm

private theorem integral_homotopic {a b : X} (ω : holomorphicOneForms X)
    {γ δ : Path a b} (h : γ.Homotopic δ) : integral ω γ = integral ω δ :=
  congr_arg PrimitiveSpace.value
    ((covering ω).liftPath_apply_one_eq_of_homotopicRel h ⟨a, 0⟩ γ.source δ.source)

private theorem continuous_shift {ω : CotangentSection X} (c : ℂ) :
    Continuous (fun p : PrimitiveSpace ω => (⟨p.base, p.value + c⟩ : PrimitiveSpace ω)) := by
  apply continuous_generateFrom_iff.mpr
  rintro W (⟨U, hU, rfl⟩ | ⟨U, f, hU, hf, rfl⟩)
  · exact hU.preimage continuous_base
  · convert open_graph hU (primitive_add_const hf (-c)) using 1
    ext p
    change (p.base ∈ U ∧ p.value + c = f p.base) ↔
      (p.base ∈ U ∧ p.value = f p.base + -c)
    exact and_congr_right fun _ => by constructor <;> intro h <;> linear_combination h

private theorem lift_shift {a b : X} (ω : holomorphicOneForms X) (γ : Path a b) (c : ℂ) :
    (lift ω γ c 1).value = integral ω γ + c := by
  let F : C(I, PrimitiveSpace (ω : CotangentSection X)) :=
    ⟨fun r => ⟨(lift ω γ 0 r).base, (lift ω γ 0 r).value + c⟩,
      (continuous_shift c).comp (lift ω γ 0).continuous⟩
  have hF : F = lift ω γ c := ((covering ω).eq_liftPath_iff' γ.source).mpr
    ⟨funext fun r => lift_base ω γ 0 r, by
      dsimp [F]
      rw [lift_zero]
      simp⟩
  rw [← hF]
  rfl

private theorem integral_trans {a b c : X} (ω : holomorphicOneForms X)
    (γ : Path a b) (δ : Path b c) : integral ω (γ.trans δ) = integral ω γ + integral ω δ := by
  have h := (covering ω).liftPath_trans (e := ⟨a, 0⟩) rfl γ δ
  unfold integral
  change (lift ω (γ.trans δ) 0 1).value = _
  unfold lift at h ⊢
  have he := (congr($(h) (1 : I))).trans (Path.target _)
  rw [he]
  change ((covering ω).liftPath δ _ _ 1).value = _
  have hshift : ∀ (p : PrimitiveSpace (ω : CotangentSection X)) (hp : δ 0 = p.base),
      ((covering ω).liftPath δ p hp 1).value = integral ω δ + p.value := by
    intro ⟨x, z⟩ hp
    have hxb : b = x := δ.source.symm.trans hp
    subst x
    exact lift_shift ω δ z
  rw [hshift]
  exact add_comm _ _

private abbrev PathClass (a b : X) := Path.Homotopic.Quotient a b

private noncomputable def classIntegral {a b : X} (ω : holomorphicOneForms X)
    (p : PathClass a b) : ℂ :=
  Quotient.lift (integral ω) (fun _ _ h => integral_homotopic ω h) p

private theorem classIntegral_trans {a b c : X} (ω : holomorphicOneForms X)
    (p : PathClass a b) (q : PathClass b c) :
    classIntegral ω (p.trans q) = classIntegral ω p + classIntegral ω q := by
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  exact integral_trans ω p q

private theorem classIntegral_refl {a : X} (ω : holomorphicOneForms X) :
    classIntegral ω (Path.Homotopic.Quotient.refl a) = 0 := by
  have h := classIntegral_trans ω (Path.Homotopic.Quotient.refl a)
    (Path.Homotopic.Quotient.refl a)
  rw [Path.Homotopic.Quotient.refl_trans] at h
  linear_combination -h

private theorem classIntegral_symm {a b : X} (ω : holomorphicOneForms X)
    (p : PathClass a b) : classIntegral ω p.symm = -classIntegral ω p := by
  have h := classIntegral_trans ω p p.symm
  rw [Path.Homotopic.Quotient.trans_symm, classIntegral_refl] at h
  linear_combination -h

private noncomputable def periods (x₀ : X) :
    holomorphicOneForms X →ₗ[ℂ] singularH1Characters x₀ where
  toFun ω := ⟨fun p => classIntegral ω p, fun p q => by
    change classIntegral ω (q.trans p) = classIntegral ω p + classIntegral ω q
    rw [classIntegral_trans, add_comm]⟩
  map_add' := by
    intro ω η
    apply Subtype.ext
    funext p
    change classIntegral (ω + η) (FundamentalGroup.toPath p) =
      classIntegral ω (FundamentalGroup.toPath p) + classIntegral η (FundamentalGroup.toPath p)
    obtain ⟨p⟩ := FundamentalGroup.toPath p
    exact integral_add ω η p
  map_smul' := by
    intro c ω
    apply Subtype.ext
    funext p
    change classIntegral (c • ω) (FundamentalGroup.toPath p) =
      c • classIntegral ω (FundamentalGroup.toPath p)
    obtain ⟨p⟩ := FundamentalGroup.toPath p
    exact integral_smul c ω p

variable [ConnectedSpace X]

local instance : LocallyPathConnectedSpace X :=
  ChartedSpace.locallyPathConnectedSpace ℂ X

local instance : PathConnectedSpace X :=
  PathConnectedSpace.of_locallyPathConnectedSpace

private theorem periods_kernel (x₀ : X) :
    (periods x₀).ker = (holomorphicDifferential (X := X)).range := by
  classical
  ext ω
  constructor
  · intro hω
    have hzero (p : PathClass x₀ x₀) : classIntegral ω p = 0 :=
      congr_fun (congr_arg Subtype.val (LinearMap.mem_ker.mp hω)) (FundamentalGroup.fromPath p)
    let p : ∀ x : X, PathClass x₀ x := fun x =>
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)
    let F : X → ℂ := fun x => classIntegral ω (p x)
    have hind {x : X} (q r : PathClass x₀ x) : classIntegral ω q = classIntegral ω r := by
      have h := hzero (q.trans r.symm)
      rw [classIntegral_trans, classIntegral_symm] at h
      linear_combination h
    have hF : IsPrimitiveOn F ω univ := by
      intro x _
      obtain ⟨U, hU, hxU, f, hf⟩ := ω.property x
      obtain ⟨V, ⟨hV, hconn, hVU⟩, _⟩ :=
        (pathConnected_subset_basis hU hxU).mem_iff.mp (show U ∈ 𝓝 x from hU.mem_nhds hxU)
      have hloc : F =ᶠ[𝓝 x] fun y => f y + (F x - f x) := by
        filter_upwards [hV] with y hy
        obtain ⟨γ, hγ⟩ := hconn.joinedIn x (mem_of_mem_nhds hV) y hy
        have hγU : range γ ⊆ U := by
          rintro _ ⟨r, rfl⟩
          exact hVU (hγ r)
        have h := hind (p y) ((p x).trans (Path.Homotopic.Quotient.mk γ))
        rw [classIntegral_trans] at h
        change F y = F x + integral ω γ at h
        rw [integral_of_primitive ω γ hU hf hγU] at h
        linear_combination h
      exact (primitive_add_const hf (F x - f x) x hxU).congr_of_eventuallyEq hloc
    refine ⟨⟨F, fun x => (hF x (mem_univ _)).mdifferentiableAt⟩, ?_⟩
    apply Subtype.ext
    funext x
    exact (hF x (mem_univ _)).mfderiv
  · rintro ⟨f, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext p
    change classIntegral (holomorphicDifferential f) (FundamentalGroup.toPath p) = 0
    obtain ⟨γ⟩ := FundamentalGroup.toPath p
    change integral (holomorphicDifferential f) γ = 0
    exact (integral_of_primitive _ γ isOpen_univ (fun x _ => (f.property x).hasMFDerivAt)
      (subset_univ _)).trans (sub_self _)

private theorem open_simplyConnected (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let B := Metric.ball (e x) r
  let C : Set e.target := Subtype.val ⁻¹' B
  let D : Set e.source := e.toHomeomorphSourceTarget ⁻¹' C
  have hC : IsSimplyConnected C := by
    apply Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp
    have he : Subtype.val '' C = B := by
      ext z
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hz
        exact ⟨⟨z, hB hz⟩, hz, rfl⟩
    rw [he]
    letI : ContractibleSpace B :=
      (convex_ball (e x) r).contractibleSpace ⟨e x, Metric.mem_ball_self hr⟩
    exact SimplyConnectedSpace.ofContractible _
  exact ⟨Subtype.val '' D,
    e.open_source.isOpenMap_subtype_val _ (e.toHomeomorphSourceTarget.continuous.isOpen_preimage _
      (Metric.isOpen_ball.preimage continuous_subtype_val)),
    ⟨⟨x, hx⟩, Metric.mem_ball_self hr, rfl⟩,
    Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mpr
      (e.toHomeomorphSourceTarget.isSimplyConnected_preimage.mpr hC)⟩

private theorem periods_surjective (x₀ : X) (hv : HolomorphicCechH1Vanishes X) :
    Function.Surjective (periods x₀) := by
  classical
  intro χ
  have char_trans (p q : PathClass x₀ x₀) : χ.val (p.trans q) = χ.val p + χ.val q := by
    change χ.val (FundamentalGroup.fromPath q * FundamentalGroup.fromPath p) = _
    rw [χ.property, add_comm]
  have char_zero : χ.val (1 : FundamentalGroup X x₀) = 0 := by
    have h := χ.property 1 1
    rw [one_mul] at h
    linear_combination -h
  let P (x : X) : PathClass x₀ x :=
    if h : x₀ = x then h ▸ Path.Homotopic.Quotient.refl x₀ else
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)
  have hP : P x₀ = Path.Homotopic.Quotient.refl x₀ := by simp [P]
  let w {a b : X} (p : PathClass a b) : ℂ := χ.val ((P a).trans (p.trans (P b).symm))
  have w_refl (a : X) : w (Path.Homotopic.Quotient.refl a) = 0 := by
    simpa only [w, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm] using
      (show χ.val (Path.Homotopic.Quotient.refl x₀) = 0 from char_zero)
  have w_trans {a b c : X} (p : PathClass a b) (q : PathClass b c) :
      w (p.trans q) = w p + w q := by
    dsimp only [w]
    rw [← char_trans]
    apply congr_arg χ.val
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (P b).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have w_loop (p : PathClass x₀ x₀) : w p = χ.val p := by
    have hs : (Path.Homotopic.Quotient.refl x₀).symm = Path.Homotopic.Quotient.refl x₀ :=
      (Path.Homotopic.Quotient.symm_trans _).symm.trans
        (Path.Homotopic.Quotient.trans_refl _)
    simp only [w, hP, hs, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  choose U hU hi hs using (fun x : X => open_simplyConnected x)
  let q (i : X) (x : U i) : Path (⟨i, hi i⟩ : U i) x := by
    letI := (hs i).simplyConnectedSpace
    exact PathConnectedSpace.somePath _ _
  let h (i x : X) : ℂ :=
    if hx : x ∈ U i then w (Path.Homotopic.Quotient.mk
      ((q i ⟨x, hx⟩).map continuous_subtype_val)) else 0
  have local_weight (i : X) {a b : X} (γ : Path a b) (hm : range γ ⊆ U i) :
      h i b = h i a + w (Path.Homotopic.Quotient.mk γ) := by
    have ha : a ∈ U i := hm ⟨0, γ.source⟩
    have hb : b ∈ U i := hm ⟨1, γ.target⟩
    let δ : Path (⟨a, ha⟩ : U i) ⟨b, hb⟩ :=
      { toFun := fun t => ⟨γ t, hm (mem_range_self t)⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have hδ : δ.map continuous_subtype_val = γ := by ext t; rfl
    letI := (hs i).simplyConnectedSpace
    have he := (SimplyConnectedSpace.paths_homotopic ((q i ⟨a, ha⟩).trans δ)
        (q i ⟨b, hb⟩)).map ⟨Subtype.val, continuous_subtype_val⟩
    change (((q i ⟨a, ha⟩).trans δ).map continuous_subtype_val).Homotopic
      ((q i ⟨b, hb⟩).map continuous_subtype_val) at he
    rw [Path.map_trans, hδ] at he
    simp only [h, dif_pos ha, dif_pos hb]
    rw [← Path.Homotopic.Quotient.eq.mpr he, Path.Homotopic.Quotient.mk_trans, w_trans]
  let c (i j x : X) := h j x - h i x
  have c_const (i j x : X) (hxi : x ∈ U i) (hxj : x ∈ U j) :
      c i j =ᶠ[𝓝 x] fun _ => c i j x := by
    have hx : x ∈ U i ∩ U j := ⟨hxi, hxj⟩
    have hu := (hU i).inter (hU j)
    obtain ⟨V, ⟨hV, hconn, hVU⟩, _⟩ :=
      (pathConnected_subset_basis hu hx).mem_iff.mp (hu.mem_nhds hx)
    filter_upwards [hV] with y hy
    obtain ⟨γ, hγ⟩ := hconn.joinedIn x (mem_of_mem_nhds hV) y hy
    have hγV : range γ ⊆ U i ∩ U j := by
      rintro _ ⟨r, rfl⟩
      exact hVU (hγ r)
    have h1 := local_weight i γ (hγV.trans inter_subset_left)
    have h2 := local_weight j γ (hγV.trans inter_subset_right)
    change h j y - h i y = h j x - h i x
    linear_combination h2 - h1
  have c_holo (i j : X) : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (c i j) (U i ∩ U j) := by
    intro x hx
    exact ((hasMFDerivAt_const (c i j x) x).congr_of_eventuallyEq
      (c_const i j x hx.1 hx.2)).mdifferentiableAt.mdifferentiableWithinAt
  obtain ⟨b, hb, hsplit⟩ := hv X U hU (fun x => ⟨x, hi x⟩) c c_holo
    (by intro i j k x _ _ _; dsimp [c]; abel)
  have db (i : X) (x : X) (hx : x ∈ U i) :
      HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (b i) x
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (b i) x) :=
    ((hb i x hx).mdifferentiableAt ((hU i).mem_nhds hx)).hasMFDerivAt
  have db_agree (i j x : X) (hxi : x ∈ U i) (hxj : x ∈ U j) :
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (b i) x = mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (b j) x := by
    have hloc : b j - b i =ᶠ[𝓝 x] fun _ => c i j x := by
      filter_upwards [c_const i j x hxi hxj, (hU i).mem_nhds hxi, (hU j).mem_nhds hxj]
        with y hy hyi hyj
      change b j y - b i y = _
      exact (hsplit i j y hyi hyj).symm.trans hy
    have he := ((db j x hxj).sub (db i x hxi)).mfderiv.symm.trans
      ((hasMFDerivAt_const (c i j x) x).congr_of_eventuallyEq hloc).mfderiv
    exact (sub_eq_zero.mp he).symm
  let ω₀ : CotangentSection X := fun x => mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (b x) x
  have hp (i : X) : IsPrimitiveOn (b i) ω₀ (U i) := by
    intro x hx
    exact (db i x hx).congr_mfderiv (db_agree i x x hx (hi x))
  let ω : holomorphicOneForms X := ⟨ω₀, fun x => ⟨U x, hU x, hi x, b x, hp x⟩⟩
  let H (x : X) := b x x - h x x
  have bh (i x : X) (hx : x ∈ U i) : b i x = h i x + H x := by
    have hh := hsplit i x x hx (hi x)
    change h x x - h i x = b x x - b i x at hh
    dsimp [H]
    linear_combination hh
  let E {a b : X} (p : PathClass a b) := classIntegral ω p - w p - (H b - H a)
  have E_trans {a b c : X} (p : PathClass a b) (q : PathClass b c) :
      E (p.trans q) = E p + E q := by
    dsimp only [E]
    rw [classIntegral_trans, w_trans]
    abel
  have E_small {a b : X} (p : Path a b) (i : X) (hm : range p ⊆ U i) :
      E (Path.Homotopic.Quotient.mk p) = 0 := by
    change integral ω p - w (Path.Homotopic.Quotient.mk p) - (H b - H a) = 0
    rw [integral_of_primitive ω p (hU i) (hp i) hm, bh i a (hm ⟨0, p.source⟩),
      bh i b (hm ⟨1, p.target⟩), local_weight i p hm]
    abel
  refine ⟨ω, ?_⟩
  apply Subtype.ext
  funext p
  change classIntegral ω (FundamentalGroup.toPath p) =
    χ.val (FundamentalGroup.fromPath (FundamentalGroup.toPath p))
  obtain ⟨γ⟩ := FundamentalGroup.toPath p
  let Q {a b : X} (γ : Path a b) := Path.Homotopic.Quotient.mk γ
  change classIntegral ω (Q γ) = χ.val (Q γ)
  suffices he : E (Q γ) = 0 by
    change classIntegral ω (Q γ) - w (Q γ) - (H x₀ - H x₀) = 0 at he
    rw [w_loop, sub_self, sub_zero] at he
    exact sub_eq_zero.mp he
  obtain ⟨t, ht0, ht, ⟨n, hn⟩, htU⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' U i) (fun i => (hU i).preimage γ.continuous)
    (fun r _ => mem_iUnion.mpr ⟨γ r, hi (γ r)⟩)
  have hstep (k : ℕ) : E (Q (γ.subpath 0 (t k))) = 0 := by
    induction k with
    | zero =>
      rw [ht0, Path.subpath_self]
      change E (Path.Homotopic.Quotient.refl (γ 0)) = 0
      simp [E, w_refl, classIntegral_refl]
    | succ k ih =>
      have he := Path.Homotopic.Quotient.eq.mpr
        (show ((γ.subpath 0 (t k)).trans (γ.subpath (t k) (t (k + 1)))).Homotopic
          (γ.subpath 0 (t (k + 1))) from ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩)
      dsimp only [Q] at ih ⊢
      rw [← he, Path.Homotopic.Quotient.mk_trans, E_trans, ih, zero_add]
      obtain ⟨i, hii⟩ := htU k
      apply E_small _ i
      rw [Path.range_subpath_of_le γ _ _ (ht k.le_succ)]
      exact image_subset_iff.mpr hii
  have hfinal := hstep n
  rw [hn n le_rfl, Path.subpath_zero_one] at hfinal
  have cast_invariant {a b a' b' : X} (p : Path a b) (ha : a' = a) (hb : b' = b) :
      E (Q (p.cast ha hb)) = E (Q p) := by
    subst a'
    subst b'
    rfl
  rwa [cast_invariant] at hfinal

private theorem solution_of_cech (x₀ : X) (hv : HolomorphicCechH1Vanishes X) :
    ∃ J : HolomorphicDeRhamH1 X ≃ₗ[ℂ] singularH1Characters x₀,
      ∀ (ω : holomorphicOneForms X) (γ : Path x₀ x₀) (z : ℂ),
        HasPathIntegral ω γ z ↔
          (J (Submodule.Quotient.mk ω)).val
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = z := by
  let D := (holomorphicDifferential (X := X)).range
  have hD : D = (periods x₀).ker := (periods_kernel x₀).symm
  let J := D.liftQ (periods x₀) hD.le
  have hj : Function.Bijective J := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      exact D.ker_liftQ_eq_bot' (periods x₀) hD
    · intro χ
      obtain ⟨ω, rfl⟩ := periods_surjective x₀ hv χ
      exact ⟨Submodule.Quotient.mk ω, rfl⟩
  refine ⟨LinearEquiv.ofBijective J hj, ?_⟩
  exact integral_spec

end OMA.Mo273178

theorem OMA.solution : type_of% @OMA.S_mo_273178.main := by
  intro X _ _ _ _ _ _ hn x₀
  exact OMA.Mo273178.solution_of_cech x₀ (OMA.Mo273178.cech_vanishes hn)
