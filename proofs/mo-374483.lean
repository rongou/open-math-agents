import OMAStatements.S_mo_374483

/- Crux: Set D = {w : ℂ | ‖w‖ < 1}, B = {w : ℂ | ‖w‖ ≤ 1}, and
   g(w) = cos(log(2 - log(1 - w))). Then g is complex differentiable at every w ∈ D,
   there is C : ℝ≥0 such that ‖g(w)‖₊ ≤ C for every w ∈ B,
   w ↦ Im(w * g(w)) is continuous on B, and for every L : ℝ,
   Re(w * g(w)) does not tend to L as w tends to 1 along the real radii 0 < w < 1. -/

noncomputable section

open Complex Set Filter OMA.S_mo_374483
open scoped Topology NNReal ContDiff

private def disk : Set ℂ := Metric.ball 0 1
private def diskCl : Set ℂ := Metric.closedBall 0 1
private def logShift (w : ℂ) : ℂ := 2 - Complex.log (1 - w)
private def phase (w : ℂ) : ℂ := Complex.log (logShift w)
private def seedFactor (w : ℂ) : ℂ := Complex.cos (phase w)
private def seed (w : ℂ) : ℂ := w * seedFactor w

private theorem disk_norm {w : ℂ} (hw : w ∈ disk) : ‖w‖ < 1 := by
  simpa [disk, dist_zero_right] using hw

private theorem diskCl_norm {w : ℂ} (hw : w ∈ diskCl) : ‖w‖ ≤ 1 := by
  simpa [diskCl, dist_zero_right] using hw

private theorem disk_subset_diskCl : disk ⊆ diskCl := Metric.ball_subset_closedBall

private theorem shift_re_pos {w : ℂ} (hw : w ∈ diskCl) : 0 < (logShift w).re := by
  by_cases h : 1 - w = 0
  · simp [logShift, h]
  have hn : 0 < ‖1 - w‖ := norm_pos_iff.mpr h
  have hb : ‖1 - w‖ ≤ 2 := by
    calc
      ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [diskCl_norm hw]
  have hl := Real.log_le_sub_one_of_pos hn
  simp only [logShift, sub_re, log_re]
  norm_num
  linarith

private theorem gap_re_pos {w : ℂ} (hw : w ∈ diskCl) (hne : w ≠ 1) :
    0 < (1 - w).re := by
  have hre := (Complex.re_le_norm w).trans (diskCl_norm hw)
  have hlt : w.re < 1 := by
    by_contra! h
    have he : w.re = 1 := le_antisymm hre h
    have him : w.im = 0 := by
      have hs := Complex.sq_norm w
      have hn : ‖w‖ ^ 2 ≤ 1 := by nlinarith [diskCl_norm hw, norm_nonneg w]
      rw [Complex.normSq_apply, he] at hs
      nlinarith
    exact hne (Complex.ext (by simpa using he) (by simpa using him))
  simpa using sub_pos.mpr hlt

private theorem seedFactor_diff {w : ℂ} (hw : w ∈ diskCl) (hne : w ≠ 1) :
    DifferentiableAt ℂ seedFactor w := by
  have hg : 1 - w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (gap_re_pos hw hne))
  have hs : logShift w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (shift_re_pos hw))
  have hd : DifferentiableAt ℂ logShift w :=
    (differentiableAt_const _).sub
      ((Complex.differentiableAt_log hg).comp w ((differentiableAt_const _).sub differentiableAt_id))
  exact Complex.differentiable_cos.differentiableAt.comp w
    ((Complex.differentiableAt_log hs).comp w hd)

private theorem cos_norm_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  calc
    ‖Complex.exp (z * I) + Complex.exp (-z * I)‖ ≤
        ‖Complex.exp (z * I)‖ + ‖Complex.exp (-z * I)‖ := norm_add_le _ _
    _ ≤ Real.exp |z.im| * 2 := by
      rw [mul_two]
      simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_I_re, neg_neg, neg_mul]
      exact add_le_add (Real.exp_le_exp.mpr (neg_le_abs _)) (Real.exp_le_exp.mpr (le_abs_self _))

private theorem seedFactor_bound : ∃ C : ℝ≥0, ∀ w ∈ diskCl, ‖seedFactor w‖₊ ≤ C := by
  refine ⟨⟨Real.exp Real.pi, (Real.exp_pos _).le⟩, fun w _ => ?_⟩
  change ‖seedFactor w‖ ≤ Real.exp Real.pi
  refine (cos_norm_le _).trans (Real.exp_le_exp.mpr ?_)
  simpa only [phase, Complex.log_im] using Complex.abs_arg_le_pi (logShift w)

private theorem tendsto_phase_im :
    Tendsto (fun w => (phase w).im) (𝓝[diskCl \ {1}] 1) (𝓝 0) := by
  let l : Filter ℂ := 𝓝[diskCl \ {1}] 1
  have hm : ∀ᶠ w in l, w ∈ diskCl \ ({1} : Set ℂ) := self_mem_nhdsWithin
  have hg : Tendsto (fun w : ℂ => ‖1 - w‖) l (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun w : ℂ => ‖1 - w‖) 1 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := diskCl \ {1}) (a := (1 : ℂ)))
    · filter_upwards [hm] with w hw
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (by simpa using hw.2 : w ≠ 1)))
  have hr : Tendsto (fun w => (logShift w).re) l atTop := by
    have hlog := Real.tendsto_log_nhdsGT_zero.comp hg
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hlog.eventually_le_atBot (2 - b)] with w hw
    change Real.log ‖1 - w‖ ≤ 2 - b at hw
    simp only [logShift, sub_re, log_re]
    norm_num
    linarith
  have hn : Tendsto (fun w => ‖logShift w‖) l atTop := by
    exact tendsto_atTop_mono (fun w => Complex.re_le_norm _) hr
  have hb : ∀ w, |(logShift w).im| ≤ Real.pi := by
    intro w
    simpa [logShift, Complex.log_im] using Complex.abs_arg_le_pi (1 - w)
  have hq : Tendsto (fun w => (logShift w).im / ‖logShift w‖) l (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (.of_forall fun w => (abs_le.mp (hb w)).1)
      (.of_forall fun w => (abs_le.mp (hb w)).2) hn
  have ha := Real.continuous_arcsin.continuousAt.tendsto.comp hq
  rw [Real.arcsin_zero] at ha
  refine ha.congr' ?_
  filter_upwards [hm] with w hw
  simpa only [phase, Complex.log_im, Function.comp_apply] using
    (Complex.arg_of_re_nonneg (shift_re_pos hw.1).le).symm

private theorem seed_im_continuous : ContinuousOn (fun w => (seed w).im) diskCl := by
  intro w hw
  by_cases h : w = 1
  · subst w
    rw [← continuousWithinAt_sdiff_self]
    let l : Filter ℂ := 𝓝[diskCl \ {1}] 1
    have hm : ∀ᶠ w in l, w ∈ diskCl \ ({1} : Set ℂ) := self_mem_nhdsWithin
    have him : Tendsto (fun w => (seedFactor w).im) l (𝓝 0) := by
      have hh := Real.continuous_sinh.continuousAt.tendsto.comp tendsto_phase_im
      rw [Real.sinh_zero] at hh
      have hs := bdd_le_mul_tendsto_zero' (l := l) 1
        (.of_forall fun w : ℂ => Real.abs_sin_le_one (phase w).re) hh
      have he : ∀ z : ℂ, (Complex.cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
        intro z
        rw [Complex.cos_eq]
        simp [Complex.sin_ofReal_re, Complex.sinh_ofReal_re]
      simpa only [seedFactor, he, neg_zero, Function.comp_apply] using hs.neg
    have hr : Tendsto Complex.re l (𝓝 1) := by
      simpa using Complex.continuous_re.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := diskCl \ {1}) (a := (1 : ℂ)))
    have hi : Tendsto Complex.im l (𝓝 0) := by
      simpa using Complex.continuous_im.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := diskCl \ {1}) (a := (1 : ℂ)))
    obtain ⟨C, hC⟩ := seedFactor_bound
    have hprod : Tendsto (fun w => (seedFactor w).re * w.im) l (𝓝 0) :=
      bdd_le_mul_tendsto_zero' (C : ℝ)
        (by
          filter_upwards [hm] with w hw
          exact (Complex.abs_re_le_norm _).trans (hC w hw.1)) hi
    have hzero : (seed 1).im = 0 := by
      simp only [seed, one_mul, seedFactor, phase, logShift, sub_self, Complex.log_zero, sub_zero]
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
      exact Complex.cos_ofReal_im _
    change Tendsto (fun w => (seed w).im) l (𝓝 (seed 1).im)
    rw [hzero]
    simpa only [seed, Complex.mul_im, mul_comm, one_mul, mul_zero, zero_mul, add_zero] using (hr.mul him).add hprod
  · exact (Complex.continuous_im.continuousAt.comp
      (continuousAt_id.mul (seedFactor_diff hw h).continuousAt)).continuousWithinAt

private def radius (t : ℝ) : ℝ := 1 - Real.exp (2 - Real.exp t)

private theorem radius_tendsto : Tendsto radius atTop (𝓝[Set.Ioo 0 1] 1) := by
  have hb : Tendsto (fun t : ℝ => 2 - Real.exp t) atTop atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop (2 - b)] with t ht
    linarith
  have he : Tendsto (fun t => Real.exp (2 - Real.exp t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hb
  have ht : Tendsto radius atTop (𝓝 1) := by
    change Tendsto (fun t : ℝ => 1 - Real.exp (2 - Real.exp t)) atTop (𝓝 1)
    simpa only [sub_zero] using he.const_sub (1 : ℝ)
  refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht
  exact ⟨ht, sub_lt_self _ (Real.exp_pos _)⟩

private theorem seed_radius_re (t : ℝ) :
    (seed (radius t : ℂ)).re = radius t * Real.cos t := by
  have hg : 1 - (radius t : ℂ) = (Real.exp (2 - Real.exp t) : ℝ) := by
    simp [radius]
  have hlog : logShift (radius t : ℂ) = (Real.exp t : ℝ) := by
    rw [logShift, hg, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    push_cast
    ring
  simp only [seed, seedFactor, phase, hlog, ← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp, ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem seed_no_limit (L : ℝ) :
    ¬ Tendsto (fun r : ℝ => (seed (r : ℂ)).re) (𝓝[Set.Ioo 0 1] 1) (𝓝 L) := by
  intro hl
  have ht : Tendsto (fun t => radius t * Real.cos t) atTop (𝓝 L) := by
    simpa only [Function.comp_def, seed_radius_re] using hl.comp radius_tendsto
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi) + Real.pi) atTop atTop :=
    tendsto_atTop_add_const_right _ _ h0
  have hr := radius_tendsto.mono_right nhdsWithin_le_nhds
  have he0 : L = 1 := tendsto_nhds_unique
    (by simpa only [Function.comp_def, Real.cos_nat_mul_two_pi, mul_one] using ht.comp h0)
    (hr.comp h0)
  have he1 : L = -1 := tendsto_nhds_unique
    (by simpa only [Function.comp_def, Real.cos_add_pi, Real.cos_nat_mul_two_pi, mul_neg_one]
      using ht.comp h1)
    (by simpa using (hr.comp h1).neg)
  linarith

private structure DiskStage where
  val : ℂ → ℂ
  factor : ℂ → ℂ
  mul_factor : ∀ w ∈ disk, val w = w * factor w
  holomorphic : DifferentiableOn ℂ factor disk
  bounded : ∃ C : ℝ≥0, ∀ w ∈ disk, ‖factor w‖₊ ≤ C
  continuous_im : ContinuousOn (fun w => (val w).im) diskCl

private def seedStage : DiskStage where
  val := seed
  factor := seedFactor
  mul_factor := fun _ _ => rfl
  holomorphic := by
    intro w hw
    have hn : w ≠ 1 := by
      intro he
      have h := disk_norm hw
      simp [he] at h
    exact (seedFactor_diff (disk_subset_diskCl hw) hn).differentiableWithinAt
  bounded := by
    obtain ⟨C, hC⟩ := seedFactor_bound
    exact ⟨C, fun w hw => hC w (disk_subset_diskCl hw)⟩
  continuous_im := seed_im_continuous

private theorem disk_step (A : DiskStage) :
    ∃ B : DiskStage, (∃ C : ℝ≥0, LipschitzWith C B.val) ∧
      ∀ w ∈ disk, HasDerivAt B.val (-I * A.factor w) w := by
  have h0 : (0 : ℂ) ∈ disk := Metric.mem_ball_self zero_lt_one
  have hOpen : IsOpen disk := Metric.isOpen_ball
  have hd : DifferentiableOn ℂ (fun w => -I * A.factor w) disk :=
    (differentiableOn_const (c := -I)).mul A.holomorphic
  obtain ⟨P, hP0, hP⟩ := hd.isExactOn_ball.with_val_at 0 0
  obtain ⟨C, hC⟩ := A.bounded
  have hdBound : ∀ w ∈ disk, ‖-I * A.factor w‖₊ ≤ C := by
    intro w hw
    simpa using hC w hw
  have hLip : LipschitzOnWith C P disk :=
    (convex_ball 0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun w hw => (hP w hw).hasDerivWithinAt) hdBound
  obtain ⟨Q, hQ, hPQ⟩ := hLip.extend_finite_dimension
  have hQD : ∀ w ∈ disk, HasDerivAt Q (-I * A.factor w) w := fun w hw =>
    (hP w hw).congr_of_eventuallyEq ((hPQ.symm).eventuallyEq_of_mem (hOpen.mem_nhds hw))
  let G := dslope P 0
  have hGD : DifferentiableOn ℂ G disk := by
    intro w hw
    by_cases he : w = 0
    · subst w
      have ha : AnalyticAt ℂ P 0 := DifferentiableOn.analyticAt
        (fun w hw => (hP w hw).differentiableAt.differentiableWithinAt) (hOpen.mem_nhds h0)
      obtain ⟨p, hp⟩ := ha
      exact (hp.has_fpower_series_dslope_fslope.analyticAt.differentiableAt).differentiableWithinAt
    · exact ((differentiableAt_dslope_of_ne he).2 (hP w hw).differentiableAt).differentiableWithinAt
  have hGB : ∀ w ∈ disk, ‖G w‖₊ ≤ C := by
    intro w hw
    change ‖G w‖ ≤ (C : ℝ)
    by_cases he : w = 0
    · subst w
      rw [show G 0 = deriv P 0 from dslope_same P 0, (hP 0 h0).deriv]
      exact hdBound 0 h0
    · have hn : 0 < ‖w‖ := norm_pos_iff.mpr he
      have hb := hLip.dist_le_mul w hw 0 h0
      rw [dist_eq_norm, hP0, sub_zero, dist_zero_right] at hb
      change ‖dslope P 0 w‖ ≤ (C : ℝ)
      rw [dslope_of_ne _ he, slope_def_field, hP0, sub_zero, sub_zero, norm_div]
      exact (div_le_iff₀ hn).2 hb
  have hM : ∀ w ∈ disk, Q w = w * G w := by
    intro w hw
    rw [← hPQ hw]
    simpa only [G, hP0, sub_zero, smul_eq_mul] using (sub_smul_dslope P 0 w).symm
  let B : DiskStage :=
    ⟨Q, G, hM, hGD, ⟨C, hGB⟩, (Complex.continuous_im.comp hQ.continuous).continuousOn⟩
  exact ⟨B, ⟨_, hQ⟩, hQD⟩

private def stages : ℕ → DiskStage
  | 0 => seedStage
  | n + 1 => (disk_step (stages n)).choose

private theorem stages_lipschitz (n : ℕ) :
    ∃ C : ℝ≥0, LipschitzWith C (stages (n + 1)).val :=
  (disk_step (stages n)).choose_spec.1

private theorem stages_derivative (n : ℕ) {w : ℂ} (hw : w ∈ disk) :
    HasDerivAt (stages (n + 1)).val (-I * (stages n).factor w) w :=
  (disk_step (stages n)).choose_spec.2 w hw

private def circleExp (z : ℂ) : ℂ := Complex.exp (I * z)

private theorem circleExp_norm (z : ℂ) : ‖circleExp z‖ = Real.exp (-z.im) := by
  rw [circleExp, Complex.norm_exp, Complex.mul_re]
  simp

private theorem circleExp_derivative (z : ℂ) : HasDerivAt circleExp (circleExp z * I) z :=
  (Complex.hasDerivAt_exp (I * z)).comp z ((hasDerivAt_id z).const_mul I) |>.congr_deriv (by simp [circleExp])

private theorem circleExp_periodic :
    Function.Periodic circleExp ((2 * Real.pi : ℝ) : ℂ) := by
  intro z
  rw [circleExp, mul_add, Complex.exp_add]
  have he : Complex.exp (I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [he, mul_one, circleExp]

private theorem radial_disk (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    (r : ℂ) * circleExp (x : ℂ) ∈ disk := by
  change dist ((r : ℂ) * circleExp (x : ℂ)) 0 < 1
  simpa [dist_zero_right, norm_mul, circleExp_norm, abs_of_pos hr.1] using hr.2

private theorem angular_derivative (n : ℕ) (r : ℝ) (z : ℂ)
    (hz : (r : ℂ) * circleExp z ∈ disk) :
    HasDerivAt (fun z => (stages (n + 1)).val ((r : ℂ) * circleExp z))
      ((stages n).val ((r : ℂ) * circleExp z)) z := by
  have hd := (stages_derivative n hz).comp z ((circleExp_derivative z).const_mul (r : ℂ))
  refine hd.congr_deriv ?_
  rw [(stages n).mul_factor _ hz]
  linear_combination (-(r : ℂ) * circleExp z * (stages n).factor ((r : ℂ) * circleExp z)) * Complex.I_sq

private def potential (n : ℕ) (z : ℂ) : ℝ := ((stages n).val (circleExp z)).im

private theorem openStrip_isOpen : IsOpen openStrip :=
  isOpen_Ioo.preimage Complex.continuous_im

private theorem openStrip_subset_closedStrip : openStrip ⊆ closedStrip :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

private theorem closedStrip_convex : Convex ℝ closedStrip :=
  (convex_Icc (0 : ℝ) 1).linear_preimage Complex.imCLM.toLinearMap

private theorem closedStrip_uniqueDiff : UniqueDiffOn ℝ closedStrip := by
  apply uniqueDiffOn_convex closedStrip_convex
  have hz : (⟨0, 1 / 2⟩ : ℂ) ∈ openStrip := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  exact ⟨_, interior_maximal openStrip_subset_closedStrip openStrip_isOpen hz⟩

private theorem circleExp_in_disk {z : ℂ} (hz : 0 < z.im) :
    circleExp z ∈ disk := by
  change dist (circleExp z) 0 < 1
  rw [dist_zero_right, circleExp_norm, Real.exp_lt_one_iff]
  exact neg_neg_of_pos hz

private theorem angular_derivative_one (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun z => (stages (n + 1)).val (circleExp z))
      ((stages n).val (circleExp z)) z := by
  simpa only [Complex.ofReal_one, one_mul] using
    angular_derivative n 1 z (by simpa using circleExp_in_disk hz)

private theorem angular_analytic (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun z => (stages (n + 1)).val (circleExp z)) z := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_Ioi.preimage Complex.continuous_im
  exact DifferentiableOn.analyticAt
    (fun _ hw => (angular_derivative_one n hw).differentiableAt.differentiableWithinAt)
    (ho.mem_nhds hz)

private def radialTrace (n : ℕ) (r x : ℝ) : ℝ :=
  ((stages n).val ((r : ℂ) * circleExp (x : ℂ))).im

private theorem radialTrace_uniform (n : ℕ) :
    TendstoUniformly (radialTrace n) (fun x : ℝ => potential n (x : ℂ))
      (𝓝[Ioo (0 : ℝ) 1] 1) := by
  have hu := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
    (stages n).continuous_im
  have hm : ∀ᶠ (r : ℝ) in 𝓝[Ioo (0 : ℝ) 1] 1, ∀ x : ℝ, (r : ℂ) * circleExp (x : ℂ) ∈ diskCl := by
    filter_upwards [self_mem_nhdsWithin] with r hr x
    exact disk_subset_diskCl (radial_disk r hr x)
  have hmem (x : ℝ) : circleExp (x : ℂ) ∈ diskCl := by
    change dist (circleExp (x : ℂ)) 0 ≤ 1
    simp [dist_zero_right, circleExp_norm]
  apply hu.comp_tendstoUniformly_eventually hm hmem
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (1 : ℝ) hε)] with r hr x
  calc
    dist (circleExp (x : ℂ)) ((r : ℂ) * circleExp (x : ℂ)) =
        ‖((1 - r : ℝ) : ℂ) * circleExp (x : ℂ)‖ := by
      rw [dist_eq_norm, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
    _ = dist r 1 := by
      rw [norm_mul, circleExp_norm]
      simp [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.dist_eq, abs_sub_comm]
    _ < ε := hr

private theorem bottom_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => potential (n + 1) (x : ℂ)) (potential n (x : ℂ)) x := by
  letI : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    infer_instance
  apply hasDerivAt_of_tendstoUniformly (radialTrace_uniform n) _ (radialTrace_uniform (n + 1)).tendsto_at x
  filter_upwards [self_mem_nhdsWithin] with r hr y
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y
    ((angular_derivative n r (y : ℂ) (radial_disk r hr y)).comp_ofReal)

private theorem bottom_smooth (n : ℕ) :
    ContDiff ℝ n (fun x : ℝ => potential n (x : ℂ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    have he : Continuous (fun x : ℝ => circleExp (x : ℂ)) := by unfold circleExp; fun_prop
    exact (stages 0).continuous_im.comp_continuous he (fun x => by
      change dist (circleExp (x : ℂ)) 0 ≤ 1
      simp [dist_zero_right, circleExp_norm])
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (bottom_derivative n x).differentiableAt, by simp, ?_⟩
    have he : (deriv (fun x : ℝ => potential (n + 1) (x : ℂ))) =
        (fun x : ℝ => potential n (x : ℂ)) := funext fun x => (bottom_derivative n x).deriv
    rwa [he]

private theorem strip_direction (n : ℕ) {v : ℂ → ℝ}
    (hv : EqOn v (potential (n + 1)) openStrip) {z : ℂ} (hz : z ∈ openStrip) (e : ℂ) :
    fderivWithin ℝ v closedStrip z e = ((stages n).val (circleExp z) * e).im := by
  have h := (angular_derivative_one n hz.1).complexToReal_fderiv
  have hh := (Complex.imCLM.hasFDerivAt.comp z h).congr_of_eventuallyEq
    (hv.eventuallyEq_of_mem (openStrip_isOpen.mem_nhds hz))
  rw [fderivWithin_of_mem_nhds
    (mem_of_superset (openStrip_isOpen.mem_nhds hz) openStrip_subset_closedStrip), hh.fderiv]
  simp [mul_comm]

private def radialLift (r : ℝ) : ℂ := ((-Real.log r : ℝ) : ℂ) * I

private theorem circleExp_radialLift {r : ℝ} (hr : 0 < r) :
    circleExp (radialLift r) = (r : ℂ) := by
  rw [circleExp, radialLift]
  have he : I * (((-Real.log r : ℝ) : ℂ) * I) = (Real.log r : ℂ) := by
    push_cast
    linear_combination -((Real.log r : ℝ) : ℂ) * Complex.I_sq
  rw [he, ← Complex.ofReal_exp, Real.exp_log hr]

private theorem no_continuous_real_seed {v : ℂ → ℝ} (hv : ContinuousOn v closedStrip)
    (he : EqOn v (fun z => (seed (circleExp z)).re) openStrip) : False := by
  let l : Filter ℝ := 𝓝[Ioo (0 : ℝ) 1] 1
  have hl : Tendsto Real.log l (𝓝 0) := by
    change Tendsto Real.log (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0)
    simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Ioo 0 1))
  have hm : ∀ᶠ r in l, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hs : ∀ᶠ r in l, radialLift r ∈ openStrip := by
    have hb := hl.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    filter_upwards [hm, hb] with r hr hb
    have hi : (radialLift r).im = -Real.log r := by simp [radialLift]
    change 0 < (radialLift r).im ∧ (radialLift r).im < 1
    rw [hi]
    exact ⟨neg_pos.mpr (Real.log_neg hr.1 hr.2), by linarith⟩
  have hL : Tendsto radialLift l (𝓝 0) := by
    have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hl.neg
    have hI := hC.mul_const I
    unfold radialLift
    simpa only [Function.comp_apply, neg_zero, Complex.ofReal_zero, zero_mul] using hI
  have hLW : Tendsto radialLift l (𝓝[closedStrip] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hL, hs.mono fun _ hx => openStrip_subset_closedStrip hx⟩
  have hz : (0 : ℂ) ∈ closedStrip := by norm_num [closedStrip]
  have ht := (hv 0 hz).tendsto.comp hLW
  apply seed_no_limit (v 0)
  refine ht.congr' ?_
  filter_upwards [hm, hs] with r hr hs
  exact (he hs).trans (congrArg (fun w => (seed w).re) (circleExp_radialLift hr.1))

private theorem potential_loss (n : ℕ) {v : ℂ → ℝ}
    (hv : ContDiffOn ℝ (↑(n + 1) : ℕ∞ω) v closedStrip)
    (he : EqOn v (potential (n + 1)) openStrip) : False := by
  induction n generalizing v with
  | zero =>
    let w : ℂ → ℝ := fun z => fderivWithin ℝ v closedStrip z I
    have hw : ContinuousOn w closedStrip := by
      have hfd := hv.continuousOn_fderivWithin closedStrip_uniqueDiff (by norm_num)
      exact hfd.clm_apply continuousOn_const
    apply no_continuous_real_seed hw
    intro z hz
    change fderivWithin ℝ v closedStrip z I = (seed (circleExp z)).re
    rw [strip_direction 0 he hz]
    change (seed (circleExp z) * I).im = _
    exact Complex.mul_I_im _
  | succ n ih =>
    let w : ℂ → ℝ := fun z => fderivWithin ℝ v closedStrip z 1
    have hw : ContDiffOn ℝ (↑(n + 1) : ℕ∞ω) w closedStrip :=
      (hv.fderivWithin closedStrip_uniqueDiff (by rw [← Nat.cast_succ])).clm_apply contDiffOn_const
    apply ih hw
    intro z hz
    change fderivWithin ℝ v closedStrip z 1 = potential (n + 1) z
    rw [strip_direction (n + 1) he hz, mul_one, potential]

private theorem circleExp_lipschitz : LipschitzOnWith 1 circleExp closedStrip := by
  apply closedStrip_convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun z _ => (circleExp_derivative z).hasDerivWithinAt)
  intro z hz
  change ‖circleExp z * I‖ ≤ (1 : ℝ)
  simpa only [norm_mul, Complex.norm_I, mul_one, circleExp_norm] using
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.1)

private theorem shear_eq (u : ℂ → ℝ) :
    angularShear u = id + fun z => (u z : ℂ) := by
  funext z
  apply Complex.ext <;> simp [angularShear]

private theorem smooth_line (k : ℕ) (y : ℝ) :
    ContDiff ℝ k (fun x : ℝ => (⟨x, y⟩ : ℂ)) := by
  have he : (fun x : ℝ => (⟨x, y⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (y : ℂ) * I := by
    funext x
    apply Complex.ext <;> simp
  rw [he]
  exact Complex.ofRealCLM.contDiff.add contDiff_const

private theorem potential_top_smooth (n k : ℕ) :
    ContDiff ℝ k (fun x : ℝ => potential (n + 1) ⟨x, 1⟩) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  have ha := angular_analytic n (z := ⟨x, 1⟩) (by norm_num)
  have hc : ContDiffAt ℝ k (potential (n + 1)) ⟨x, 1⟩ :=
    Complex.imCLM.contDiff.contDiffAt.comp _ (ha.restrictScalars (𝕜 := ℝ)).contDiffAt
  exact ContDiffAt.fun_comp (g := potential (n + 1)) x hc (smooth_line k 1).contDiffAt

theorem OMA.solution : type_of% @OMA.S_mo_374483.main := by
  intro k hk
  cases k with
  | zero => omega
  | succ n =>
    let u := potential (n + 1)
    obtain ⟨C, hC⟩ := stages_lipschitz n
    have hu := Complex.imCLM.lipschitz.comp_lipschitzOnWith
      (hC.comp_lipschitzOnWith circleExp_lipschitz)
    have huc := Complex.ofRealCLM.lipschitz.comp_lipschitzOnWith hu
    have hLip := (LipschitzWith.id.lipschitzOnWith (s := closedStrip)).add huc
    have hharm : InnerProductSpace.HarmonicOnNhd (angularShear u) openStrip := by
      intro z hz
      have hi : InnerProductSpace.HarmonicAt (id : ℂ → ℂ) z :=
        (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) z).harmonicAt
      rw [shear_eq]
      exact hi.add ((angular_analytic n hz.1).harmonicAt_im.comp_CLM Complex.ofRealCLM)
    have hbottom : ContDiff ℝ (↑(n + 1) : ℕ∞ω) (fun x : ℝ => u ⟨x, 0⟩) :=
      bottom_smooth (n + 1)
    have htop : ContDiff ℝ (↑(n + 1) : ℕ∞ω) (fun x : ℝ => u ⟨x, 1⟩) :=
      potential_top_smooth n (n + 1)
    have hL : ∃ K : ℝ≥0, LipschitzOnWith K (angularShear u) closedStrip := by
      rw [shear_eq]
      exact ⟨_, hLip⟩
    obtain ⟨K, hK⟩ := hL
    refine ⟨u, K, fun z => by simp only [u, potential, circleExp_periodic z], hK,
      hharm, ?_, ?_, ?_⟩
    · simpa only [shear_eq, Pi.add_apply, id_eq, Function.comp_apply, Complex.ofRealCLM_apply] using
        (smooth_line (n + 1) 0).add (Complex.ofRealCLM.contDiff.comp hbottom)
    · simpa only [shear_eq, Pi.add_apply, id_eq, Function.comp_apply, Complex.ofRealCLM_apply] using
        (smooth_line (n + 1) 1).add (Complex.ofRealCLM.contDiff.comp htop)
    · intro h
      have hh := (Complex.reCLM.contDiff.comp_contDiffOn h).sub Complex.reCLM.contDiff.contDiffOn
      have hs : ContDiffOn ℝ (↑(n + 1) : ℕ∞ω) u closedStrip := by
        simpa [Function.comp_def, angularShear] using hh
      exact potential_loss n hs (fun _ _ => rfl)
