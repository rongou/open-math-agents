import OMAStatements.S_mo_330947
import Mathlib

open OMA.S_mo_330947 MeasureTheory Filter Metric
open scoped Topology ContDiff

namespace OMA.P_mo_330947
open Complex Metric Set
open scoped Topology ContDiff

lemma q0 (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hboundary : ∀ z ∈ sphere (0:ℂ) (1/2), (1:ℝ)/2 ≤ ‖g z‖)
    (hcenter : ‖g 0‖ < (1:ℝ)/2) : ∃ z ∈ ball (0:ℂ) 1, g z = 0 := by
  by_contra h
  have hn : ∀ z ∈ ball (0:ℂ) 1, g z ≠ 0 := by simpa using h
  have hsub : closedBall (0:ℂ) (1/2) ⊆ ball (0:ℂ) 1 := closedBall_subset_ball (by norm_num)
  have hi : DifferentiableOn ℂ (fun z => (g z)⁻¹) (closedBall (0:ℂ) (1/2)) :=
    (hg.mono hsub).inv (fun z hz => hn z (hsub hz))
  have hb : ∀ z ∈ frontier (ball (0:ℂ) (1/2)), ‖(g z)⁻¹‖ ≤ (2:ℝ) := by
    intro z hz
    have hz' : z ∈ sphere (0:ℂ) (1/2) := frontier_ball_subset_sphere hz
    rw [norm_inv]
    have hpos : 0 < ‖g z‖ := lt_of_lt_of_le (by norm_num) (hboundary z hz')
    apply (inv_le_iff_one_le_mul₀ hpos).2
    nlinarith [hboundary z hz']
  have hm : ‖(g 0)⁻¹‖ ≤ (2:ℝ) := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hi.diffContOnCl_ball subset_rfl) hb
    apply subset_closure
    simp
  rw [norm_inv] at hm
  have hz : g 0 ≠ 0 := hn 0 (by simp)
  have hp : 0 < ‖g 0‖ := norm_pos_iff.mpr hz
  have hx := (inv_le_iff_one_le_mul₀ hp).1 hm
  nlinarith

lemma q1 (g : ℕ → ℂ → ℂ)
    (hg : ∀ k, DifferentiableOn ℂ (g k) (ball 0 1))
    (hclose : ∀ᶠ k in Filter.atTop, ∀ z ∈ closedBall (0:ℂ) (1/2), ‖g k z - 4*z‖ < (1:ℝ)/2) :
    ∀ᶠ k in Filter.atTop, ∃ z ∈ ball (0:ℂ) 1, g k z = 0 := by
  filter_upwards [hclose] with k hk
  apply q0 (g k) (hg k)
  · intro z hz
    have hz' : z ∈ closedBall (0:ℂ) (1/2) := sphere_subset_closedBall hz
    have hnorm : ‖z‖ = (1:ℝ)/2 := by simpa [mem_sphere, dist_zero_right] using hz
    have htarget : ‖(4:ℂ) * z‖ = 2 := by rw [norm_mul, hnorm]; norm_num
    have htriangle := norm_sub_norm_le (4*z) (g k z)
    rw [norm_sub_rev] at htriangle
    have h := hk z hz'
    rw [htarget] at htriangle
    linarith
  · have h0 := hk 0 (by simp)
    simpa using h0

noncomputable def q2 (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ u z 1 : ℂ) - Complex.I * (fderiv ℝ u z Complex.I : ℂ)

noncomputable def q3 (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  q2 (Complex.re ∘ f) z + Complex.I * q2 (Complex.im ∘ f) z

lemma q4 {U : Set ℂ} {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f U) :
    AnalyticOnNhd ℂ (q3 f) U := by
  intro z hz
  have hu : InnerProductSpace.HarmonicAt (Complex.re ∘ f) z := (hf z hz).comp_CLM Complex.reCLM
  have hv : InnerProductSpace.HarmonicAt (Complex.im ∘ f) z := (hf z hz).comp_CLM Complex.imCLM
  exact (HarmonicAt.analyticAt_complex_partial hu).add (analyticAt_const.mul (HarmonicAt.analyticAt_complex_partial hv))

lemma q5 (L : ℂ →ₗ[ℝ] ℂ) (hL : 0 < L.det) :
    L 1 - Complex.I * L Complex.I ≠ 0 := by
  intro h
  have hm : L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, Complex.zero_re, Complex.zero_im] at hre him
  have hre' : (L 1).re = -(L Complex.I).im := by linarith
  have him' : (L 1).im = (L Complex.I).re := by linarith
  rw [hm, hre', him'] at hL
  nlinarith [sq_nonneg ((L Complex.I).re), sq_nonneg ((L Complex.I).im)]

lemma q6 {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    q3 f z = (fderiv ℝ f z) 1 - Complex.I * (fderiv ℝ f z) Complex.I := by
  unfold q3 q2
  have hre : fderiv ℝ (Complex.re ∘ f) z = Complex.reCLM ∘L fderiv ℝ f z := by
    exact Complex.reCLM.hasFDerivAt.comp z hf.hasFDerivAt |>.fderiv
  have him : fderiv ℝ (Complex.im ∘ f) z = Complex.imCLM ∘L fderiv ℝ f z := by
    exact Complex.imCLM.hasFDerivAt.comp z hf.hasFDerivAt |>.fderiv
  rw [hre, him]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

lemma q7 {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (h : 0 < (fderiv ℝ f z).toLinearMap.det) :
    q3 f z ≠ 0 := by
  rw [q6 hf]
  exact q5 (fderiv ℝ f z).toLinearMap h

lemma q8 {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ‖q3 f z - q3 g z‖ ≤
      2 * ‖fderiv ℝ f z - fderiv ℝ g z‖ := by
  rw [q6 hf, q6 hg]
  let T := fderiv ℝ f z - fderiv ℝ g z
  have heq : ((fderiv ℝ f z) 1 - I * (fderiv ℝ f z) I) -
      ((fderiv ℝ g z) 1 - I * (fderiv ℝ g z) I) = T 1 - I * T I := by
    simp only [T, ContinuousLinearMap.sub_apply]
    ring
  rw [heq]
  calc
    ‖T 1 - I * T I‖ ≤ ‖T 1‖ + ‖I * T I‖ := norm_sub_le _ _
    _ = ‖T 1‖ + ‖T I‖ := by simp
    _ ≤ ‖T‖ * ‖(1:ℂ)‖ + ‖T‖ * ‖I‖ := add_le_add (T.le_opNorm _) (T.le_opNorm _)
    _ = 2 * ‖T‖ := by simp; ring

open MeasureTheory Metric Set Complex Real
open scoped Topology ContDiff

lemma q9 (f : ℂ → ℂ) (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) :
    (∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 r θ)) = (2*Real.pi : ℝ) • f 0 := by
  have hsub : closedBall (0:ℂ) |r| ⊆ ball 0 R := by
    rw [abs_of_pos hr]
    exact closedBall_subset_ball hrR
  have hm : Real.circleAverage f 0 r = f 0 := by
    apply DiffContOnCl.circleAverage
    exact (hf.mono hsub).diffContOnCl_ball subset_rfl
  rw [Real.circleAverage_eq_integral_add (-Real.pi)] at hm
  rw [intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 r θ)) (-Real.pi)] at hm
  have hpi : (2:ℝ)*Real.pi ≠ 0 := by positivity
  simp only [zero_add] at hm
  have harg : 2 * Real.pi + -Real.pi = Real.pi := by ring
  rw [harg] at hm
  calc
    (∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 r θ)) =
        (2*Real.pi : ℝ) • ((2*Real.pi : ℝ)⁻¹ • ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 r θ)) := by
          rw [smul_smul, mul_inv_cancel₀ hpi, one_smul]
    _ = _ := by rw [hm]

lemma q10 (f : ℂ → ℂ) (R : ℝ) :
    (∫ z in ball (0:ℂ) R, f z) =
      ∫ p in (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi),
        p.1 • f (Complex.polarCoord.symm p) := by
  rw [← integral_indicator measurableSet_ball]
  rw [← Complex.integral_comp_polarCoord_symm]
  rw [polarCoord_target]
  let A : Set (ℝ × ℝ) := Set.Iio R ×ˢ Set.univ
  have hA : MeasurableSet A := measurableSet_Iio.prod MeasurableSet.univ
  have heq : (∫ p in Set.Ioi (0:ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • (ball (0:ℂ) R).indicator f (Complex.polarCoord.symm p)) =
      ∫ p in Set.Ioi (0:ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        A.indicator (fun p => p.1 • f (Complex.polarCoord.symm p)) p := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    by_cases hpr : p.1 < R
    · simp [A, Set.indicator_of_mem, hpr, mem_ball, dist_zero_right,
        Complex.norm_polarCoord_symm, abs_of_pos hp0]
    · simp [A, Set.indicator_of_notMem, hpr, mem_ball, dist_zero_right,
        Complex.norm_polarCoord_symm, abs_of_pos hp0]
  rw [heq, integral_indicator hA]
  rw [Measure.restrict_restrict hA]
  congr 2
  ext p
  simp [A, and_comm, and_left_comm, and_assoc]

lemma q11 (f : ℂ → ℂ) (R R' : ℝ)
    (hR : 0 < R) (hRR : R < R') (hf : DifferentiableOn ℂ f (ball 0 R')) :
    (∫ z in ball (0:ℂ) R, f z) = (Real.pi * R^2 : ℝ) • f 0 := by
  rw [q10]
  let u : ℝ × ℝ → ℂ := fun p => p.1 • f (Complex.polarCoord.symm p)
  have hpcont : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hmap : MapsTo (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
      (Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi) (ball 0 R') := by
    intro p hp
    simp only [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm]
    rw [abs_of_nonneg hp.1.1]
    exact lt_of_le_of_lt hp.1.2 hRR
  have hc : ContinuousOn u (Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    apply continuous_fst.continuousOn.smul
    exact hf.continuousOn.comp hpcont.continuousOn hmap
  have hi : IntegrableOn u (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    apply (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  change (∫ p in (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi), u p) = _
  rw [MeasureTheory.Measure.volume_eq_prod, setIntegral_prod u hi]
  have hr : ∀ r ∈ Set.Ioo 0 R,
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, u (r, θ)) = (2*Real.pi*r : ℝ) • f 0 := by
    intro r hr
    have hm := q9 f R' r hr.1 (lt_trans hr.2 hRR) hf
    have hs : (∫ θ in Set.Ioo (-Real.pi) Real.pi, f (circleMap 0 r θ)) =
        ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 r θ) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      apply setIntegral_congr_set
      exact MeasureTheory.Ioo_ae_eq_Ioc
    unfold u
    have hfun : (fun θ : ℝ => f (Complex.polarCoord.symm (r, θ))) =
        (fun θ : ℝ => f (circleMap 0 r θ)) := by
      funext θ
      congr 1
      simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, mul_add]
    simp only [hfun, integral_smul, hs, hm, smul_smul]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hr]
  have hconst : (fun r : ℝ => (2*Real.pi*r : ℝ) • f 0) =
      fun r => r • ((2*Real.pi : ℝ) • f 0) := by
    funext r
    rw [smul_smul]
    congr 1
    ring
  rw [hconst, integral_smul_const]
  have hid : (∫ r in Set.Ioo (0:ℝ) R, r) = R^2/2 := by
    have heq : (∫ r in Set.Ioo (0:ℝ) R, r) = ∫ r in Set.Ioc (0:ℝ) R, r :=
      setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc
    rw [heq, ← intervalIntegral.integral_of_le hR.le]
    simp [integral_id]
  rw [hid, smul_smul]
  congr 1
  ring

lemma q12 (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    (∫ z in ball c R, f z) = ∫ z in ball (0:ℂ) R, f (z+c) := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have heq : (fun z : ℂ => (ball c R).indicator f (z+c)) =
      (ball (0:ℂ) R).indicator (fun z => f (z+c)) := by
    funext z
    by_cases hz : z ∈ ball (0:ℂ) R
    · have hz' : z+c ∈ ball c R := by
        simpa [mem_ball, dist_add_right] using hz
      simp [hz, hz']
    · have hz' : z+c ∉ ball c R := by
        simpa [mem_ball, dist_add_right] using hz
      simp [hz, hz']
  rw [← heq]
  exact (MeasureTheory.integral_add_right_eq_self ((ball c R).indicator f) c).symm

lemma q13 (f : ℂ → ℂ) (c : ℂ) (R R' : ℝ)
    (hR : 0 < R) (hRR : R < R') (hf : DifferentiableOn ℂ f (ball c R')) :
    (∫ z in ball c R, f z) = (Real.pi * R^2 : ℝ) • f c := by
  have hs : MapsTo (fun z : ℂ => z+c) (ball 0 R') (ball c R') := by
    intro z hz
    simpa [mem_ball, dist_add_right] using hz
  have hd : DifferentiableOn ℂ (fun z : ℂ => f (z+c)) (ball 0 R') :=
    hf.comp (differentiableOn_id.add_const c) hs
  rw [q12]
  simpa using q11 (fun z => f (z+c)) R R' hR hRR hd

lemma q14 (c : ℂ) : volume.real (ball c ((1:ℝ)/4)) = Real.pi / 16 := by
  simp [MeasureTheory.measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal, NNReal.coe_real_pi]
  ring

lemma q15 (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (ball (0:ℂ) 1))
    (hint : IntegrableOn (fun z : ℂ => ‖h z‖^2) (ball 0 1))
    (hsmall : (∫ z in ball (0:ℂ) 1, ‖h z‖^2) < Real.pi/128) :
    ∀ c ∈ closedBall (0:ℂ) (1/2), ‖h c‖ < (1:ℝ)/2 := by
  intro c hc
  have hcn : ‖c‖ ≤ (1:ℝ)/2 := by simpa [mem_closedBall, dist_zero_right] using hc
  have hsub : closedBall c ((1:ℝ)/3) ⊆ ball (0:ℂ) 1 := by
    intro z hz
    have hz' : ‖z-c‖ ≤ (1:ℝ)/3 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have := norm_add_le (z-c) c
    have : ‖z‖ ≤ ‖z-c‖ + ‖c‖ := by simpa using this
    simp only [mem_ball, dist_zero_right]
    linarith
  have hsub' : ball c ((1:ℝ)/4) ⊆ ball (0:ℂ) 1 := by
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans hsub
  have hd : DifferentiableOn ℂ h (ball c ((1:ℝ)/3)) := hh.mono (ball_subset_closedBall.trans hsub)
  have hmean := q13 h c ((1:ℝ)/4) ((1:ℝ)/3) (by norm_num) (by norm_num) hd
  have hcont : ContinuousOn h (closedBall c ((1:ℝ)/3)) := hh.continuousOn.mono hsub
  have hfint : IntegrableOn h (ball c ((1:ℝ)/4)) :=
    (hcont.integrableOn_compact (isCompact_closedBall c ((1:ℝ)/3))).mono_set
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hsint : IntegrableOn (fun z : ℂ => ‖h z‖^2) (ball c ((1:ℝ)/4)) := hint.mono_set hsub'
  have hconst : IntegrableOn (fun _ : ℂ => (1:ℝ)/8) (ball c ((1:ℝ)/4)) :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall c ((1:ℝ)/4))).mono_set ball_subset_closedBall
  have hupper : (∫ z in ball c ((1:ℝ)/4), ‖h z‖) ≤
      ∫ z in ball c ((1:ℝ)/4), ((1:ℝ)/8 + 2*‖h z‖^2) := by
    apply integral_mono hfint.norm (hconst.add (hsint.const_mul 2))
    intro z
    change ‖h z‖ ≤ (1:ℝ)/8 + 2 * ‖h z‖^2
    nlinarith [sq_nonneg (‖h z‖ - (1:ℝ)/4)]
  have hsbound : (∫ z in ball c ((1:ℝ)/4), ‖h z‖^2) ≤ ∫ z in ball (0:ℂ) 1, ‖h z‖^2 := by
    apply setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    exact Filter.Eventually.of_forall fun _ hz => hsub' hz
  have hnorm := norm_integral_le_integral_norm (μ := volume.restrict (ball c ((1:ℝ)/4))) h
  rw [hmean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.pi*((1:ℝ)/4)^2)] at hnorm
  rw [integral_add hconst (hsint.const_mul 2), setIntegral_const, integral_const_mul,
    q14] at hupper
  simp only [smul_eq_mul] at hupper
  have hpi := Real.pi_pos
  nlinarith


noncomputable def q16 (z : ℂ) : ℂ := z^2

lemma q17 : InnerProductSpace.HarmonicOnNhd q16 (ball (0:ℂ) 1) := by
  intro z hz
  exact (analyticAt_id.pow 2).harmonicAt

lemma q18 : ContDiff ℝ ⊤ q16 := by
  unfold q16
  fun_prop

lemma q19 : AnalyticOnNhd ℝ q16 (ball (0:ℂ) 1) := by
  intro z hz
  exact (analyticAt_id.pow 2)

lemma q20 : admissible q16 := by
  exact ⟨q18.contDiffOn.differentiableOn (by simp), q19, q17⟩

lemma q21 (z : ℂ) : q3 q16 z = 4*z := by
  rw [q6 (q18.differentiable (by simp)).differentiableAt]
  unfold q16
  change (fderiv ℝ ((id : ℂ → ℂ)^2) z) 1 - I * (fderiv ℝ ((id : ℂ → ℂ)^2) z) I = 4*z
  rw [fderiv_pow 2 (differentiableAt_id)]
  simp [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring


lemma q22 : UniqueDiffOn ℝ (closedBall (0:ℂ) 1) := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ (by norm_num)]
  exact ⟨0, by simp⟩

lemma q23 (f g : ℂ → ℂ) (henergy : finiteEnergy f g) :
    (∫ z in ball (0:ℂ) 1, derivativeError f g z) ≤ distanceSq f g := by
  have hv := henergy.1
  have hd := henergy.2
  unfold ballOpen at hv hd
  unfold distanceSq ballOpen
  rw [integral_add hv hd]
  have hnonneg : 0 ≤ ∫ z in ball (0:ℂ) 1, valueError f g z := by
    apply integral_nonneg
    intro z
    exact sq_nonneg _
  linarith


lemma q24 (f : ℂ → ℂ) (hf : admissible f)
    (henergy : finiteEnergy f q16) :
    let h := fun z => q3 f z - 4*z
    DifferentiableOn ℂ h (ball 0 1) ∧
    IntegrableOn (fun z : ℂ => ‖h z‖^2) (ball 0 1) ∧
    (∫ z in ball (0:ℂ) 1, ‖h z‖^2) ≤ 4 * distanceSq f q16 := by
  let h : ℂ → ℂ := fun z => q3 f z - 4*z
  have han : AnalyticOnNhd ℂ (q3 f) (ball 0 1) :=
    q4 hf.2.2
  have hd : DifferentiableOn ℂ h (ball 0 1) := by
    unfold h
    apply han.differentiableOn.sub
    fun_prop
  have hpoint : ∀ z ∈ ball (0:ℂ) 1, ‖h z‖^2 ≤ 4 * derivativeError f q16 z := by
    intro z hz
    have hdf : DifferentiableAt ℝ f z := (hf.2.2 z hz).1.differentiableAt (by norm_num)
    have hdg : DifferentiableAt ℝ q16 z := (q18.differentiable (by simp)).differentiableAt
    have hnear : (closedBall (0:ℂ) 1) ∈ 𝓝 z :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    have hwithin_f : fderivWithin ℝ f (closedBall 0 1) z = fderiv ℝ f z :=
      fderivWithin_of_mem_nhds hnear
    have hwithin_g : fderivWithin ℝ q16 (closedBall 0 1) z = fderiv ℝ q16 z :=
      fderivWithin_of_mem_nhds hnear
    have hb := q8 hdf hdg
    rw [q21 z] at hb
    change ‖q3 f z - 4*z‖^2 ≤
      4 * ‖fderivWithin ℝ f (closedBall 0 1) z - fderivWithin ℝ q16 (closedBall 0 1) z‖^2
    rw [hwithin_f, hwithin_g]
    nlinarith [norm_nonneg (q3 f z - 4*z),
      norm_nonneg (fderiv ℝ f z - fderiv ℝ q16 z)]
  have hder : IntegrableOn (fun z : ℂ => 4 * derivativeError f q16 z) (ball 0 1) :=
    henergy.2.const_mul 4
  have hmeas : AEStronglyMeasurable (fun z : ℂ => ‖h z‖^2) (volume.restrict (ball 0 1)) :=
    (hd.continuousOn.norm.pow 2).aestronglyMeasurable measurableSet_ball
  have hint : IntegrableOn (fun z : ℂ => ‖h z‖^2) (ball 0 1) := by
    apply hder.mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpoint z hz
  refine ⟨hd, hint, ?_⟩
  have hi : (∫ z in ball (0:ℂ) 1, ‖h z‖^2) ≤
      ∫ z in ball (0:ℂ) 1, 4 * derivativeError f q16 z := by
    apply integral_mono_ae hint hder
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hpoint z hz
  rw [integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (q23 f q16 henergy) (by norm_num))


lemma q25 (L : ℂ →ₗ[ℝ] ℂ) :
    L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI]

lemma q26 (z : ℂ) :
    (fderiv ℝ q16 z).toLinearMap.det = 4*Complex.normSq z := by
  rw [q25]
  have hd : fderiv ℝ q16 z = (2 • z) • ContinuousLinearMap.id ℝ ℂ := by
    unfold q16
    change fderiv ℝ ((id : ℂ → ℂ)^2) z = _
    rw [fderiv_pow 2 differentiableAt_id]
    simp
  rw [hd]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  ring


lemma q27 : ∀ᵐ z ∂(volume.restrict (ballClosed : Set ℂ)), 0 < jacobian q16 z := by
  have hnonzero : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem (measurableSet_closedBall), ae_restrict_of_ae hnonzero] with z hz hne
  unfold jacobian ballClosed
  rw [fderivWithin_eq_fderiv (q22 z hz)
    ((q18.differentiable (by simp)).differentiableAt), q26]
  exact mul_pos (by norm_num) (Complex.normSq_pos.mpr hne)

lemma q28 (approx : ℕ → ℂ → ℂ)
    (happrox : ∀ k, admissible (approx k)) (henergy : ∀ k, finiteEnergy (approx k) q16)
    (hconv : Tendsto (fun k => distanceSq (approx k) q16) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∃ z ∈ ball (0:ℂ) 1, q3 (approx k) z = 0 := by
  apply q1 (fun k => q3 (approx k))
  · intro k
    exact (q4 (happrox k).2.2).differentiableOn
  · have hsmall : ∀ᶠ k in atTop, distanceSq (approx k) q16 < Real.pi/512 :=
      hconv.eventually_lt_const (by positivity)
    filter_upwards [hsmall] with k hk
    have he := q24 (approx k) (happrox k) (henergy k)
    have hsmall' : (∫ z in ball (0:ℂ) 1, ‖q3 (approx k) z - 4*z‖^2) < Real.pi/128 := by
      have hp := Real.pi_pos
      nlinarith [he.2.2]
    exact q15 _ he.1 he.2.1 hsmall'

lemma q29 : ¬ ∃ approx : ℕ → ℂ → ℂ,
    (∀ k, admissible (approx k) ∧ finiteEnergy (approx k) q16 ∧ ∀ z ∈ ballClosed, 0 < jacobian (approx k) z) ∧
    Tendsto (fun k => distanceSq (approx k) q16) atTop (𝓝 0) := by
  rintro ⟨approx, happrox, hconv⟩
  have hz := q28 approx (fun k => (happrox k).1) (fun k => (happrox k).2.1) hconv
  obtain ⟨k, z, hzin, hzero⟩ := hz.exists
  have hpos := (happrox k).2.2 z (ball_subset_closedBall hzin)
  have hdf : DifferentiableAt ℝ (approx k) z := ((happrox k).1.2.2 z hzin).1.differentiableAt (by norm_num)
  have hnear : (closedBall (0:ℂ) 1) ∈ 𝓝 z :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hzin) ball_subset_closedBall
  unfold jacobian ballClosed at hpos
  rw [fderivWithin_of_mem_nhds hnear] at hpos
  exact (q7 hdf hpos) hzero

end OMA.P_mo_330947

open OMA.P_mo_330947 OMA.S_mo_330947 MeasureTheory Filter
open scoped Topology ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330947.main) := by
  intro h
  exact q29
    (h 2 (by norm_num) ℂ Complex.finrank_real_complex q16 (q18.contDiffOn.of_le (by simp)) q20 q27)

