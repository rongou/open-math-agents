import OMAStatements.S_mo_398090

/-!
Write s = 1−‖x‖². The first component of the map is s² sin(1/s), and the
second is zero. The gradient matrix stays in a ball on which the integrand
is constant at its global minimum. Along each inward normal, the phases
2πk and (2k+1)π give distinct limits for the gradient. Open subsets of the
interior have positive volume, so this oscillation persists for every
representative of the weak gradient. Smooth cutoffs give the zero-trace
Sobolev approximation. Orthogonal coordinate projection onto a planar disk
gives positive two-dimensional Hausdorff measure of the boundary.
-/
section
noncomputable section
open Set Real Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace OMA.S_mo_398090

def axis : V := EuclideanSpace.single 0 1

lemma norm_axis : ‖axis‖ = 1 := by simp [axis]

def gap (x : E) : ℝ := 1 - ‖x‖^2
def wave (s : ℝ) : ℝ := s^2 * sin s⁻¹
def waveSlope (s : ℝ) : ℝ := 2*s*sin s⁻¹-cos s⁻¹
def field (x : E) : V := wave (gap x) • axis

lemma gap_smooth : ContDiff ℝ ∞ gap := by
  exact contDiff_const.sub (contDiff_norm_sq ℝ)

lemma gap_deriv (x : E) : HasFDerivAt gap (-(2 • innerSL ℝ x)) x := by
  exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1

lemma gap_bounds {x : E} (hx : x ∈ ball 0 1) : 0 < gap x ∧ gap x ≤ 1 := by
  have hx' : ‖x‖ < 1 := by simpa using hx
  unfold gap
  constructor <;> nlinarith [norm_nonneg x,sq_nonneg ‖x‖,sq_nonneg (1-‖x‖)]

lemma wave_smooth {t : ℝ} (ht : t ≠ 0) : ContDiffAt ℝ ∞ wave t := by
  exact (contDiffAt_id.pow 2).mul (Real.contDiff_sin.contDiffAt.comp t (contDiffAt_id.inv ht))

lemma wave_deriv {t : ℝ} (ht : t ≠ 0) : HasDerivAt wave (waveSlope t) t := by
  have h := ((hasDerivAt_id t).pow 2).mul ((Real.hasDerivAt_sin _).comp t (hasDerivAt_inv ht))
  convert! h using 1 <;> first | rfl | (simp [waveSlope, id_def]; field_simp; ring)

lemma abs_wave (t : ℝ) : |wave t| ≤ t^2 := by
  rw [wave,abs_mul,abs_of_nonneg (sq_nonneg t)]
  exact mul_le_of_le_one_right (sq_nonneg t) (Real.abs_sin_le_one _)

lemma slope_bound {t : ℝ} (ht : 0≤t) (ht' : t≤1) : |waveSlope t| ≤ 3 := by
  calc |waveSlope t| ≤ |2*t*sin t⁻¹| + |cos t⁻¹| := abs_sub _ _
       _ ≤ 3 := by
         rw [abs_mul,abs_of_nonneg (show 0≤2*t by positivity)]
         nlinarith [Real.abs_cos_le_one t⁻¹,mul_nonneg (by linarith : 0≤2*t) (sub_nonneg.mpr (Real.abs_sin_le_one t⁻¹))]

lemma field_smooth {x : E} (hx : x ∈ ball 0 1) : ContDiffAt ℝ ∞ field x :=
  ((wave_smooth (gap_bounds hx).1.ne').comp x gap_smooth.contDiffAt).smul contDiffAt_const

lemma field_deriv {x : E} (hx : x ∈ ball 0 1) :
    HasFDerivAt field ((waveSlope (gap x) • (-(2 • innerSL ℝ x))).smulRight axis) x :=
  ((wave_deriv (gap_bounds hx).1.ne').comp_hasFDerivAt x (gap_deriv x)).smul_const axis

lemma field_grad_bound {x : E} (hx : x ∈ ball 0 1) : ‖fderiv ℝ field x‖ ≤ 6 := by
  have hs := slope_bound (gap_bounds hx).1.le (gap_bounds hx).2
  have hx' : ‖x‖ < 1 := by simpa using hx
  rw [(field_deriv hx).fderiv,ContinuousLinearMap.norm_smulRight_apply,norm_axis,mul_one,
    norm_smul,Real.norm_eq_abs,norm_neg,show (2 • innerSL ℝ x)=(2:ℝ) • innerSL ℝ x by simp only [two_smul],
    norm_smul,innerSL_apply_norm]
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (norm_nonneg x)]

lemma field_zero {x : E} (hx : ‖x‖=1) : field x=0 := by simp [field,gap,wave,hx]

end OMA.S_mo_398090
end

section
noncomputable section
open Set Real Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace OMA.S_mo_398090

def angle (θ : ℝ) (n : ℕ) : ℝ := θ + (n+1:ℕ) * (2*π)
def radial (θ : ℝ) (n : ℕ) : ℝ := sqrt (1-(angle θ n)⁻¹)

lemma angle_large {θ : ℝ} (hθ : 0≤θ) (n : ℕ) : 1 < angle θ n := by
  unfold angle
  push_cast
  nlinarith [Real.pi_gt_three, mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) Real.pi_pos.le]

lemma radial_props {θ : ℝ} (hθ : 0≤θ) (n : ℕ) :
    0≤radial θ n ∧ radial θ n < 1 ∧ (radial θ n)^2=1-(angle θ n)⁻¹ := by
  have ha := angle_large hθ n
  have hpos : 0 < (angle θ n)⁻¹ := inv_pos.mpr (by linarith)
  have hlt : (angle θ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hsq := Real.sq_sqrt (show 0≤1-(angle θ n)⁻¹ by linarith)
  refine ⟨Real.sqrt_nonneg _,?_,hsq⟩
  dsimp [radial]
  nlinarith [Real.sqrt_nonneg (1-(angle θ n)⁻¹)]

lemma radial_limit (θ : ℝ) : Tendsto (radial θ) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ ↦ ((n+1:ℕ):ℝ)) atTop atTop := by
    have h : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [Nat.cast_add,Nat.cast_one] using tendsto_atTop_add_const_right atTop (1:ℝ) h
  have hA : Tendsto (angle θ) atTop atTop :=
    tendsto_atTop_add_const_left atTop θ (hn.atTop_mul_const (by positivity : (0:ℝ)<2*π))
  have h := (tendsto_const_nhds (x:=1)).sub (tendsto_inv_atTop_zero.comp hA)
  change Tendsto (fun n : ℕ ↦ sqrt (1-(angle θ n)⁻¹)) atTop (𝓝 1)
  simpa only [radial, sub_zero, Real.sqrt_one,Function.comp_def] using h.sqrt

lemma radial_mem {θ : ℝ} (hθ : 0≤θ) {x : E} (hx : ‖x‖=1) (n : ℕ) :
    radial θ n • x ∈ ball 0 1 := by
  simpa [mem_ball_zero_iff,norm_smul,hx,abs_of_nonneg (radial_props hθ n).1] using (radial_props hθ n).2.1

lemma oscillation_value {θ : ℝ} (hθ : 0≤θ) (hs : sin θ=0) {x : E} (hx : ‖x‖=1) (n : ℕ) :
    fderiv ℝ field (radial θ n • x) x = (2*radial θ n*cos θ) • axis := by
  have hgap : gap (radial θ n • x) = (angle θ n)⁻¹ := by
    simp only [gap,norm_smul,Real.norm_eq_abs,abs_of_nonneg (radial_props hθ n).1,hx,mul_one,
      (radial_props hθ n).2.2];ring
  have hw : waveSlope (gap (radial θ n • x)) = -cos θ := by
    simp only [waveSlope,hgap,inv_inv,angle,Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi,hs,mul_zero,zero_sub]
  rw [(field_deriv (radial_mem hθ hx n)).fderiv,hw]
  simp [innerSL_apply_apply,real_inner_smul_left,real_inner_self_eq_norm_sq,hx,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul,two_smul]
  <;> congr 1 <;> ring

lemma no_gradient_limit {x : E} (hx : ‖x‖=1) :
    ¬ ∃ A : E →L[ℝ] V, Tendsto (fderiv ℝ field) (𝓝[ball 0 1] x) (𝓝 A) := by
  rintro ⟨A,hA⟩
  have eq_limit (θ : ℝ) (hθ : 0≤θ) (hs : sin θ=0) : A x = (2*cos θ) • axis := by
    have hpath : Tendsto (fun n : ℕ ↦ radial θ n • x) atTop (𝓝[ball 0 1] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (radial_limit θ).smul (tendsto_const_nhds (x:=x)),
        .of_forall (radial_mem hθ hx)⟩
    have he : Continuous (fun F : E →L[ℝ] V ↦ F x) := continuous_id.clm_apply continuous_const
    have h₁ := he.continuousAt.tendsto.comp (hA.comp hpath)
    have hr := ((tendsto_const_nhds (x:=(2:ℝ))).mul (radial_limit θ)).mul (tendsto_const_nhds (x:=cos θ))
    have h₂ := hr.smul (tendsto_const_nhds (x:=axis))
    apply tendsto_nhds_unique h₁
    change Tendsto (fun n : ℕ ↦ fderiv ℝ field (radial θ n • x) x) atTop (𝓝 ((2*cos θ) • axis))
    simpa only [mul_one] using h₂.congr (fun n ↦ (oscillation_value hθ hs hx n).symm)
  have h0 := eq_limit 0 le_rfl Real.sin_zero
  have hπ := eq_limit π Real.pi_pos.le Real.sin_pi
  have e := congrArg (fun v : V ↦ v 0) (h0.symm.trans hπ)
  norm_num [axis,EuclideanSpace.single_apply] at e
end OMA.S_mo_398090
end

section
noncomputable section
open Set Real Filter Metric
open scoped Topology ContDiff
namespace OMA.S_mo_398090

def cut (k t : ℝ) : ℝ := smoothTransition (k*t-1) * wave t

lemma cut_smooth (k : ℝ) : ContDiff ℝ ∞ (cut k) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases h : t=0
  · subst t
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    have hlt : ∀ᶠ s : ℝ in 𝓝 0, k*s-1 < 0 :=
      ((continuous_const.mul continuous_id).sub continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simp)
    filter_upwards [hlt] with s hs
    simp [cut, smoothTransition.zero_of_nonpos hs.le]
  · exact ((smoothTransition.contDiffAt).comp t
      ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)).mul (wave_smooth h)

lemma cut_eq_near {t k : ℝ} (hk : 2<k*t) : cut k =ᶠ[𝓝 t] wave := by
  have hlt : ∀ᶠ s : ℝ in 𝓝 t, (1:ℝ) < k*s-1 :=
    continuousAt_const.eventually_lt ((continuous_const.mul continuous_id).sub continuous_const).continuousAt
      (by linarith)
  filter_upwards [hlt] with y hy
  simp [cut,smoothTransition.one_of_one_le hy.le]

lemma cut_abs (k t : ℝ) : |cut k t| ≤ t^2 := by
  rw [cut,abs_mul,abs_of_nonneg (smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans (abs_wave t)

lemma cut_deriv_uniform : ∃ M : ℝ, 0≤M ∧ ∀ (k t : ℝ), 0<k → 0<t → t≤1 →
    |deriv (cut k) t| ≤ M := by
  have hcont : Continuous (deriv smoothTransition) := smoothTransition.contDiff.continuous_deriv (by decide : 1 ≤ (∞:ℕ∞ω))
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-1:ℝ)≤1))
    (continuous_abs.comp hcont).continuousOn
  let A := |deriv smoothTransition b|
  have hA : 0≤A := abs_nonneg _
  refine ⟨2*A+3,by linarith,?_⟩
  intro k t hk ht ht'
  have hs := slope_bound ht.le ht'
  by_cases hlarge : 2<k*t
  · rw [(cut_eq_near hlarge).deriv_eq,(wave_deriv ht.ne').deriv]
    linarith
  · have harg : k*t-1 ∈ Icc (-1:ℝ) 1 := ⟨by nlinarith [mul_pos hk ht],by linarith⟩
    have hm : |deriv smoothTransition (k*t-1)| ≤ A := hmax harg
    have hlin : HasDerivAt (fun y : ℝ ↦ k*y-1) k t := by simpa using ((hasDerivAt_id t).const_mul k).sub_const 1
    have htheta : HasDerivAt smoothTransition (deriv smoothTransition (k*t-1)) (k*t-1) :=
      ((@smoothTransition.contDiff 1).differentiable (by norm_num) _).hasDerivAt
    have h : HasDerivAt (cut k)
        (deriv smoothTransition (k*t-1)*k*wave t+smoothTransition (k*t-1)*waveSlope t) t := by
      convert! ((htheta.comp t hlin).mul (wave_deriv ht.ne')) using 1 <;> first | rfl | ring
    rw [h.deriv]
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_of_pos hk,abs_of_nonneg (smoothTransition.nonneg _)]
    have hw : k*|wave t| ≤ 2 := calc
      k*|wave t| ≤ k*t^2 := mul_le_mul_of_nonneg_left (abs_wave t) hk.le
      _ ≤ 2 := by nlinarith [mul_nonneg (show 0≤2-k*t by linarith) ht.le]
    have he : |deriv smoothTransition (k*t-1)| * k*|wave t| ≤ 2*A := by
      rw [mul_assoc, mul_comm 2 A]
      exact mul_le_mul hm hw (by positivity) hA
    have hlast := mul_le_of_le_one_left (abs_nonneg (waveSlope t)) (smoothTransition.le_one (k*t-1))
    linarith

end OMA.S_mo_398090
end

section
noncomputable section
open Set Real Filter Metric
open scoped Topology ContDiff
namespace OMA.S_mo_398090

def speed (n : ℕ) : ℝ := (n:ℝ)+2
def testMap (n : ℕ) (x : E) : V := cut (speed n) (gap x) • axis

lemma speed_pos (n : ℕ) : 0<speed n := by unfold speed; positivity

lemma test_smooth (n : ℕ) : ContDiff ℝ ∞ (testMap n) :=
  ((cut_smooth _).comp gap_smooth).smul contDiff_const

lemma test_support (n : ℕ) :
    HasCompactSupport (testMap n) ∧ tsupport (testMap n) ⊆ ball 0 1 := by
  let K := {x : E | 1 ≤ speed n*gap x}
  have hc : IsClosed K := isClosed_le continuous_const (continuous_const.mul gap_smooth.continuous)
  have hs : Function.support (testMap n) ⊆ K := by
    intro x hx
    by_contra hn
    have h : speed n*gap x < 1 := lt_of_not_ge hn
    have e : testMap n x=0 := by
      simp [testMap,cut,smoothTransition.zero_of_nonpos (show speed n*gap x-1≤0 by linarith)]
    exact hx e
  have hi : K ⊆ ball 0 1 := by
    intro x hx
    have hx' : 1 ≤ speed n*gap x := hx
    have hpos : 0<gap x := by
      by_contra! hn; linarith [mul_nonpos_of_nonneg_of_nonpos (speed_pos n).le hn]
    simp only [mem_ball_zero_iff]
    dsimp [gap] at hpos
    nlinarith [norm_nonneg x, sq_nonneg (‖x‖-1)]
  have hts : tsupport (testMap n) ⊆ K := closure_minimal hs hc
  exact ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1)
    (hs.trans (hi.trans ball_subset_closedBall)),hts.trans hi⟩

lemma test_eventually {x : E} (hx : x ∈ ball 0 1) :
    ∀ᶠ n : ℕ in atTop, testMap n =ᶠ[𝓝 x] field := by
  have hspeed : Tendsto speed atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n:ℝ)) _ _)
  have h := (hspeed.atTop_mul_const (gap_bounds hx).1).eventually_gt_atTop 2
  filter_upwards [h] with n hn
  have eq := (cut_eq_near hn).comp_tendsto gap_smooth.continuous.continuousAt.tendsto
  filter_upwards [eq] with y hy
  exact congrArg (fun t : ℝ ↦ t • axis) hy

lemma test_norm_bounds : ∃ C : ℝ, 0≤C ∧ ∀ (n : ℕ) (x : E), x ∈ ball 0 1 →
    ‖testMap n x‖ ≤ 1 ∧ ‖field x‖ ≤ 1 ∧ ‖fderiv ℝ (testMap n) x‖ ≤ C := by
  obtain ⟨M,hM,hm⟩ := cut_deriv_uniform
  refine ⟨2*M,by positivity,?_⟩
  intro n x hx
  have hg := gap_bounds hx
  have hg2 : gap x ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hg.2) hg.1.le]
  have hx' : ‖x‖ ≤ 1 := (show ‖x‖ < 1 by simpa using hx).le
  refine ⟨?_,?_,?_⟩
  · simpa [testMap,norm_smul,norm_axis] using (cut_abs (speed n) (gap x)).trans hg2
  · simpa [field,norm_smul,norm_axis] using (abs_wave (gap x)).trans hg2
  · have hd := (((cut_smooth (speed n)).differentiable (by norm_num) (gap x)).hasDerivAt.comp_hasFDerivAt x (gap_deriv x)).smul_const axis
    change ‖fderiv ℝ (fun y ↦ (cut (speed n) ∘ gap) y • axis) x‖ ≤ _
    rw [hd.fderiv]
    rw [ContinuousLinearMap.norm_smulRight_apply,norm_axis,mul_one,norm_smul,Real.norm_eq_abs,norm_neg,
      show (2 • innerSL ℝ x)=(2:ℝ) • innerSL ℝ x by simp only [two_smul],norm_smul,innerSL_apply_norm]
    norm_num
    have hb := hm (speed n) (gap x) (speed_pos n) hg.1 hg.2
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (norm_nonneg x),mul_nonneg hM (sub_nonneg.mpr hx')]
end OMA.S_mo_398090
end

section
noncomputable section
open Set Real Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace OMA.S_mo_398090

lemma lp_vanish {α B : Type*} [MeasurableSpace α] [NormedAddCommGroup B]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ} (hp : 0<p) {F : ℕ → α → B} {C : ℝ}
    (_hc : 0≤C) (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ C)
    (he : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, F n x = 0) :
    Tendsto (fun n ↦ eLpNorm (F n) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hlim := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n x ↦ ‖F n x‖^p) (f:=fun _ ↦ (0:ℝ)) (fun _ ↦ C^p)
    (fun n ↦ ((hF n).norm.aemeasurable.pow_const _).aestronglyMeasurable) (integrable_const _) (by
      intro n
      filter_upwards [hb n] with x h
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) h hp.le) (by
      filter_upwards [he] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      simp [hn,hp.ne'])
  simp only [integral_zero] at hlim
  have hrt := hlim.rpow_const (p:=p⁻¹) (Or.inr (inv_nonneg.mpr hp.le))
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrt
  have hp' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have eq (n : ℕ) := MemLp.eLpNorm_eq_integral_rpow_norm hp' ENNReal.ofReal_ne_top
    (MemLp.of_bound (hF n) C (hb n))
  simp only [ENNReal.toReal_ofReal hp.le] at eq
  simpa only [eq,Function.comp_def,Real.zero_rpow (inv_ne_zero hp.ne'),ENNReal.ofReal_zero] using hh

lemma field_sobolev {p : ℝ} (hp : 0<p) : ZeroSobolev p field (fderiv ℝ field) := by
  let D := ball (0:E) 1
  let μ := volume.restrict D
  have hD : MeasurableSet D := measurableSet_ball
  let : IsFiniteMeasure μ := ⟨by
    change volume.restrict D univ < (⊤ : ℝ≥0∞)
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hae : ∀ᵐ x ∂μ, x ∈ D := ae_restrict_mem hD
  have hfu : ContinuousOn field D := fun x hx ↦ (field_smooth hx).continuousAt.continuousWithinAt
  have hfg : ContinuousOn (fderiv ℝ field) D := fun x hx ↦
    ((field_smooth hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hU : AEStronglyMeasurable field μ := hfu.aestronglyMeasurable hD
  have hG : AEStronglyMeasurable (fderiv ℝ field) μ := hfg.aestronglyMeasurable hD
  obtain ⟨C,hC,hb⟩ := test_norm_bounds
  refine ⟨MemLp.of_bound hU 1 (hae.mono fun x hx ↦ (hb 0 x hx).2.1),
    MemLp.of_bound hG 6 (hae.mono fun x hx ↦ field_grad_bound hx),testMap,
    fun n ↦ ⟨test_smooth n,test_support n⟩,?_,?_⟩
  · apply lp_vanish (μ:=μ) hp (C:=2) (by norm_num)
    · intro n;exact (test_smooth n).continuous.aestronglyMeasurable.sub hU
    · intro n
      filter_upwards [hae] with x hx
      exact (norm_sub_le ..).trans (by linarith [(hb n x hx).1,(hb n x hx).2.1])
    · filter_upwards [hae] with x hx
      filter_upwards [test_eventually hx] with n hn
      exact sub_eq_zero.mpr hn.self_of_nhds
  · apply lp_vanish (μ:=μ) hp (C:=C+6) (by linarith)
    · intro n;exact ((test_smooth n).continuous_fderiv (by norm_num)).aestronglyMeasurable.sub hG
    · intro n
      filter_upwards [hae] with x hx
      exact (norm_sub_le ..).trans (add_le_add (hb n x hx).2.2 (field_grad_bound hx))
    · filter_upwards [hae] with x hx
      filter_upwards [test_eventually hx] with n hn
      exact sub_eq_zero.mpr hn.fderiv_eq

end OMA.S_mo_398090
end

section
noncomputable section
open Set Real Filter Metric MeasureTheory
open scoped Topology MeasureTheory ENNReal NNReal
namespace OMA.S_mo_398090

lemma sphere_surface : 0 < μH[2] (sphere (0:E) 1) := by
  let proj := fun x : E ↦ (x 0,x 1)
  have hl : LipschitzWith 1 proj := by
    intro x y
    simpa [proj,Prod.edist_eq] using max_le (PiLp.edist_apply_le x y 0) (PiLp.edist_apply_le x y 1)
  have cover : ball (0:ℝ×ℝ) (1/2) ⊆ proj '' sphere (0:E) 1 := by
    intro z hz
    have hnorm : ‖z‖ < 1/2 := by simpa using hz
    have habs : |z.1| < 1/2 ∧ |z.2| < 1/2 := by simpa [Prod.norm_def,max_lt_iff] using hnorm
    have ha := abs_lt.mp habs.1
    have hb := abs_lt.mp habs.2
    have hq : 0 ≤ 1-z.1^2-z.2^2 := by
      nlinarith [mul_nonneg (show 0≤1/2+z.1 by linarith) (show 0≤1/2-z.1 by linarith),
        mul_nonneg (show 0≤1/2+z.2 by linarith) (show 0≤1/2-z.2 by linarith)]
    let x : E := WithLp.toLp 2 ![z.1,z.2,sqrt (1-z.1^2-z.2^2)]
    refine ⟨x,?_,?_⟩
    · have e : ‖x‖^2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [x,Fin.sum_univ_succ,Real.sq_sqrt hq] <;> ring
      simp only [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg x]
    · simp [proj,x]
  have hpos : 0 < (μH[2] : Measure (ℝ×ℝ)) (ball 0 (1/2)) := by
    rw [MeasureTheory.hausdorffMeasure_prod_real]
    exact measure_ball_pos volume _ (by norm_num)
  have hm := hl.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2) (sphere (0:E) 1)
  exact hpos.trans_le ((measure_mono (μ:=(μH[2] : Measure (ℝ×ℝ))) cover).trans (by simpa using hm))

end OMA.S_mo_398090
end

section
noncomputable section
open Real Set Metric MeasureTheory Filter
open scoped Topology ContDiff ENNReal NNReal
namespace OMA.S_mo_398090

def density (p : ℝ) (z : E →L[ℝ] V) : ℝ := (max 108 (matrixSq z))^(p/2)

lemma size_nonneg (z : E →L[ℝ] V) : 0 ≤ matrixSq z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma density_bounds {p : ℝ} (hp : 0<p) (z : E →L[ℝ] V) :
    (matrixSq z)^(p/2) ≤ density p z ∧
    density p z ≤ (108:ℝ)^(p/2)*(1+matrixSq z)^(p/2) := by
  have hz := size_nonneg z
  constructor
  · exact Real.rpow_le_rpow hz (le_max_right ..) (by linarith)
  · rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤108) (by linarith : 0≤1+matrixSq z)]
    apply Real.rpow_le_rpow (le_trans (by norm_num : (0:ℝ)≤108) (le_max_left ..)) _ (by linarith)
    exact max_le (by linarith) (by linarith)

lemma density_continuous {p : ℝ} (hp : 0<p) : Continuous (density p) := by
  have hc : Continuous matrixSq := by
    unfold matrixSq
    exact continuous_finsetSum _ fun i _ ↦
      ((continuous_id.clm_apply (continuous_const (y:=EuclideanSpace.single i (1:ℝ)))).norm).pow 2
  exact (continuous_const.max hc).rpow_const (fun _ ↦ Or.inr (by linarith))

lemma density_constant {x : E} (hx : x ∈ ball 0 1) (p : ℝ) :
    density p (fderiv ℝ field x) = (108:ℝ)^(p/2) := by
  have hs (i : Fin 3) : ‖(fderiv ℝ field x) (EuclideanSpace.single i 1)‖^2 ≤ 36 := by
    have h := (fderiv ℝ field x).le_opNorm (EuclideanSpace.single i 1)
    have hone : ‖(EuclideanSpace.single i 1 : E)‖ = 1 := by simp
    rw [hone,mul_one] at h
    have hb := field_grad_bound hx
    nlinarith [mul_nonneg (show 0 ≤ 6 - ‖(fderiv ℝ field x) (EuclideanSpace.single i 1)‖ by linarith)
      (show 0 ≤ 6 + ‖(fderiv ℝ field x) (EuclideanSpace.single i 1)‖ by positivity)]
  have hsum : matrixSq (fderiv ℝ field x) ≤ 108 := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hs i)
    calc
      _ ≤ ∑ _i : Fin 3, (36:ℝ) := h
      _ = 108 := by norm_num
  simp [density,max_eq_left hsum]

lemma minimizes {p : ℝ} (hp : 0<p) (G : E → E →L[ℝ] V) :
    energy (density p) (fderiv ℝ field) ≤ energy (density p) G := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:E)) (ε:=1))] with x hx
  apply ENNReal.ofReal_le_ofReal
  rw [density_constant hx]
  exact Real.rpow_le_rpow (by norm_num) (le_max_left 108 (matrixSq (G x))) (by linarith)

lemma finite_energy (p : ℝ) : energy (density p) (fderiv ℝ field) < ⊤ := by
  have hk : (fun x ↦ ENNReal.ofReal (density p (fderiv ℝ field x))) =ᵐ[volume.restrict (ball (0:E) 1)]
      fun _ ↦ ENNReal.ofReal ((108:ℝ)^(p/2)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:E)) (ε:=1))] with x hx
    rw [density_constant hx]
  unfold energy
  rw [lintegral_congr_ae hk,lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

lemma field_continuous : Continuous field := by
  have hw : Continuous wave := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases eq_or_ne t 0 with e | e
    · subst t
      have hpow : Tendsto (fun s : ℝ ↦ s^2) (𝓝 0) (𝓝 0) := by simpa using (continuousAt_id (x:=(0:ℝ))).tendsto.pow 2
      have hlim := squeeze_zero (fun s : ℝ ↦ abs_nonneg (wave s)) abs_wave hpow
      simpa [ContinuousAt,show wave 0 = 0 by simp [wave]] using (tendsto_zero_iff_norm_tendsto_zero.mpr (show Tendsto (fun s : ℝ ↦ ‖wave s‖) (𝓝 0) (𝓝 0) from hlim))
    · exact (wave_smooth e).continuousAt
  exact (hw.comp gap_smooth.continuous).smul continuous_const
end OMA.S_mo_398090
end

section
noncomputable section
open Set Real Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace OMA.S_mo_398090

/-- Changing the weak gradient on an interior null set cannot give it a boundary limit. -/
lemma no_representative_limit {x : E} (hx : ‖x‖=1) {H : E → E →L[ℝ] V}
    (hH : H =ᵐ[volume.restrict (ball (0:E) 1)] fderiv ℝ field) :
    ¬ ∃ A, Tendsto H (𝓝[ball 0 1] x) (𝓝 A) := by
  rintro ⟨A,hA⟩
  apply no_gradient_limit hx
  refine ⟨A,Metric.tendsto_nhdsWithin_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hA (ε/2) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro y hy hxy
  have hcont := (field_smooth hy).continuousAt_fderiv (by norm_num)
  obtain ⟨η,hη,he⟩ := Metric.continuousAt_iff.mp hcont (ε/2) (by linarith)
  have hd : Dense {z : E | z ∈ ball 0 1 → H z=fderiv ℝ field z} :=
    Measure.dense_of_ae (μ:=volume) (ae_imp_of_ae_restrict hH)
  let U := (ball (0:E) 1 ∩ ball x δ) ∩ ball y η
  have hU : IsOpen U := (isOpen_ball.inter isOpen_ball).inter isOpen_ball
  obtain ⟨z,hz,hzu⟩ := hd.exists_mem_open hU ⟨y,⟨hy,hxy⟩,mem_ball_self hη⟩
  have zH : H z=fderiv ℝ field z := hz hzu.1.1
  have h₁ := he hzu.2
  have h₂ := hb hzu.1.1 hzu.1.2
  rw [zH] at h₂
  calc
    dist (fderiv ℝ field y) A ≤ dist (fderiv ℝ field y) (fderiv ℝ field z) + dist (fderiv ℝ field z) A := dist_triangle _ _ _
    _ < ε := by rw [dist_comm (fderiv ℝ field y)]; linarith
end OMA.S_mo_398090
end

section
noncomputable section
open Set Real Filter Metric
open scoped Topology ContDiff
namespace OMA.S_mo_398090

def columns : (E →L[ℝ] V) →ₗ[ℝ] PiLp 2 (fun _ : Fin 3 ↦ V) where
  toFun z := WithLp.toLp 2 (fun i ↦ z (EuclideanSpace.single i 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma density_convex {p : ℝ} (hp : 1 ≤ p) : ConvexOn ℝ univ (density p) := by
  have hp0 : 0≤p := by linarith
  have normpow (z : E →L[ℝ] V) : (matrixSq z)^(p/2) = ‖columns z‖^p := by
    have h : ‖columns z‖^2 = matrixSq z := PiLp.norm_sq_eq_of_L2 _ _
    rw [← h, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 1;ring
  have hmax (z : E →L[ℝ] V) : density p z = max ((108:ℝ)^(p/2)) (‖columns z‖^p) := by
    rw [← normpow]
    rcases le_total 108 (matrixSq z) with h | h
    · simp only [density,max_eq_right h,max_eq_right (Real.rpow_le_rpow (by norm_num : (0:ℝ)≤108) h (by linarith : 0≤p/2))]
    · simp only [density,max_eq_left h,max_eq_left (Real.rpow_le_rpow (size_nonneg z) h (by linarith : 0≤p/2))]
  have hnorm : ConvexOn ℝ (univ : Set (E →L[ℝ] V)) (fun z ↦ ‖columns z‖^p) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    have h := norm_add_le (a • columns x) (b • columns y)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,abs_of_nonneg hb] at h
    calc
      ‖columns (a • x+b • y)‖^p ≤ (a*‖columns x‖+b*‖columns y‖)^p := by
        rw [map_add,map_smul,map_smul]
        exact Real.rpow_le_rpow (norm_nonneg _) h hp0
      _ ≤ _ := (convexOn_rpow hp).2 (norm_nonneg _) (norm_nonneg _) ha hb hab
  have hconst : ConvexOn ℝ (univ : Set (E →L[ℝ] V)) (fun _ ↦ (108:ℝ)^(p/2)) := convexOn_const _ convex_univ
  rw [show density p = _ from funext hmax]
  exact hconst.sup hnorm
end OMA.S_mo_398090
end

open Set Real Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
open OMA.S_mo_398090 in
theorem OMA.solution : type_of% @OMA.S_mo_398090.main := by
  intro p hp
  have hpos : 0 < p := by linarith
  have hbd := frontier_ball (0:E) (one_ne_zero : (1:ℝ) ≠ 0)
  refine ⟨density p,field,density_continuous hpos,density_convex hp,?_,field_continuous,
    (fun x hx ↦ (field_smooth hx).contDiffWithinAt),?_,field_sobolev hpos,finite_energy p,
    fun _ G _ ↦ minimizes hpos G,?_,?_⟩
  · refine ⟨1,(108:ℝ)^(p/2),zero_lt_one,Real.rpow_pos_of_pos (by norm_num) _,?_⟩
    intro z
    simpa only [one_mul] using density_bounds hpos z
  · rw [hbd];intro x hx
    exact field_zero (mem_sphere_zero_iff_norm.mp hx)
  · rw [hbd];exact sphere_surface
  · rw [hbd];intro x hx H hH
    exact no_representative_limit (mem_sphere_zero_iff_norm.mp hx) hH
