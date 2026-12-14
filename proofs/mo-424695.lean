import OMAStatements.S_mo_424695

/-
Crux. For every closed complex submodule N of circle L² contained in the
analytic Hardy 2 subspace and invariant under multiplication by the circle
coordinate, and every g in N of boundary modulus one almost everywhere
with g orthogonal to the shifted submodule, every h in N orthogonal to
the image of the analytic Hardy 2 subspace under multiplication by g
is zero. The Poisson extension of a ↦ conj (g a) * h a vanishes by the
two orthogonality conditions, so its almost-everywhere radial trace
vanishes and the unit boundary modulus of g forces h = 0.
-/

namespace OMA.Mo424695

open S_mo_424695
open Filter MeasureTheory Set Topology Metric Real MeromorphicOn InnerProductSpace
open scoped NNReal ENNReal

private theorem log_norm_le_circleAverage {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hc : f c ≠ 0) :
    Real.log ‖f c‖ ≤ circleAverage (fun z ↦ Real.log ‖f z‖) c R := by
  rw [hf.circleAverage_log_norm hR.ne' hc]
  refine le_add_of_nonneg_left (finsum_nonneg fun z ↦ ?_)
  by_cases hz : z ∈ closedBall c |R|
  · by_cases hzc : z = c
    · subst z
      simp [hf.divisor_apply hz, (hf c hz).analyticOrderAt_eq_zero.mpr hc]
    · refine mul_nonneg (by exact_mod_cast hf.divisor_nonneg z) (Real.log_nonneg ?_)
      rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzc)))]
      simpa [mem_closedBall, dist_eq_norm', abs_of_pos hR] using hz
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]

private theorem norm_rpow_submean {f : ℂ → ℂ} {c : ℂ} {R p : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) :
    ‖f c‖ ^ p ≤ circleAverage (fun z ↦ ‖f z‖ ^ p) c R := by
  by_cases hc : f c = 0
  · rw [hc, norm_zero, Real.zero_rpow hp.ne']
    exact circleAverage_nonneg_of_nonneg fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hcp : 0 < ‖f c‖ := norm_pos_iff.mpr hc
  have hlog : CircleIntegrable (fun z ↦ Real.log ‖f z‖) c R :=
    (hf.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hpow : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) c R :=
    ContinuousOn.circleIntegrable hR.le (by
      rw [← abs_of_pos hR]
      exact (hf.continuousOn.mono sphere_subset_closedBall).norm.rpow_const
        (fun _ _ ↦ Or.inr hp.le))
  have hnzt : ∀ z ∈ closedBall c |R|, meromorphicOrderAt f z ≠ ⊤ :=
    (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
      ⟨nonempty_closedBall.mpr (abs_nonneg R), (convex_closedBall c |R|).isPreconnected⟩).mp
      ⟨c, by simp, ((hf c (by simp)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
        hc).trans_ne (by simp)⟩
  have hnz : ∀ᶠ z in codiscreteWithin (sphere c |R|), f z ≠ 0 :=
    codiscreteWithin_mono sphere_subset_closedBall
      (hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero hnzt)
  have hae : ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * π))), f (circleMap c R θ) ≠ 0 :=
    ae_restrict_le_codiscreteWithin measurableSet_Icc
      (codiscreteWithin_mono (by simp)
        (circleMap_preimage_codiscrete hR.ne' hnz))
  let A : ℝ := ‖f c‖ ^ p
  have hA : 0 < A := Real.rpow_pos_of_pos hcp _
  let L : ℂ → ℝ := fun z ↦ A + (A * p) * (Real.log ‖f z‖ - Real.log ‖f c‖)
  have hscaled : CircleIntegrable
      (fun z ↦ (A * p) * (Real.log ‖f z‖ - Real.log ‖f c‖)) c R :=
    (hlog.sub (circleIntegrable_const _ _ _)).const_mul _
  have hL : CircleIntegrable L c R :=
    (circleIntegrable_const _ _ _).add hscaled
  have hle : circleAverage L c R ≤ circleAverage (fun z ↦ ‖f z‖ ^ p) c R := by
    rw [circleAverage_def, circleAverage_def]
    apply smul_le_smul_of_nonneg_left _ (inv_nonneg.mpr two_pi_pos.le)
    apply intervalIntegral.integral_mono_ae_restrict two_pi_pos.le hL hpow
    filter_upwards [hae] with θ hθ
    let z := circleMap c R θ
    change L z ≤ ‖f z‖ ^ p
    have hz : 0 < ‖f z‖ := norm_pos_iff.mpr hθ
    have he := Real.add_one_le_exp ((Real.log ‖f z‖ - Real.log ‖f c‖) * p)
    rw [sub_mul, Real.exp_sub, ← Real.rpow_def_of_pos hz,
      ← Real.rpow_def_of_pos hcp] at he
    have h := (le_div_iff₀ hA).mp he
    dsimp [L]
    dsimp [A] at h ⊢
    linarith only [h, show (Real.log ‖f z‖ * p - Real.log ‖f c‖ * p + 1) *
      ‖f c‖ ^ p = ‖f c‖ ^ p + ‖f c‖ ^ p * p * (Real.log ‖f z‖ - Real.log ‖f c‖) by ring]
  calc
    ‖f c‖ ^ p ≤ circleAverage L c R := by
      unfold L
      rw [circleAverage_fun_add (circleIntegrable_const A c R) hscaled, circleAverage_const]
      change A ≤ A + circleAverage
        (fun z ↦ (A * p) • (Real.log ‖f z‖ - Real.log ‖f c‖)) c R
      rw [circleAverage_fun_smul, circleAverage_fun_sub hlog (circleIntegrable_const _ _ _),
        circleAverage_const]
      exact le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg hA.le hp.le) (sub_nonneg.mpr (log_norm_le_circleAverage hR hf hc)))
    _ ≤ _ := hle

private noncomputable def herglotz (R : ℝ) (g : ℂ → ℝ) (w : ℂ) : ℂ :=
  circleAverage (fun z ↦ herglotzRieszKernel 0 w z • (g z : ℂ)) 0 R

private noncomputable def poisson (R : ℝ) (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  circleAverage (fun z ↦ poissonKernel 0 w z * g z) 0 R

private theorem herglotz_re {R : ℝ} {g : ℂ → ℝ} {w : ℂ}
    (hg : CircleIntegrable g 0 R) (hw : w ∈ ball 0 R) :
    (herglotz R g w).re = poisson R g w := by
  simpa only [herglotz, poisson, ← poissonKernel_eq_re_herglotzRieszKernel,
    Pi.smul_apply, smul_eq_mul, Pi.mul_def] using re_circleAverage_herglotzRieszKernel_smul hg hw

private theorem herglotz_analytic {R : ℝ} {g : ℂ → ℝ} (hg : CircleIntegrable g 0 R) :
    AnalyticOnNhd ℂ (herglotz R g) (ball 0 R) := by
  apply analyticOnNhd_circleAverage_herglotzRieszKernel_smul
  simp only [CircleIntegrable, intervalIntegrable_iff] at hg ⊢
  exact Complex.ofRealCLM.integrable_comp hg

private theorem poissonKernel_nonneg {R : ℝ} {w z : ℂ}
    (hw : w ∈ ball 0 R) (hz : z ∈ sphere 0 R) : 0 ≤ poissonKernel 0 w z := by
  rw [mem_ball_iff_norm, sub_zero] at hw
  rw [mem_sphere_iff_norm, sub_zero] at hz
  rw [poissonKernel_def, sub_zero, sub_zero, hz]
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hw.le _)) (sq_nonneg _)

private theorem poissonKernel_average {R : ℝ} {w : ℂ} (hw : w ∈ ball 0 R) :
    circleAverage (poissonKernel 0 w) 0 R = 1 := by
  have h := (harmonicOnNhd_const (1 : ℝ) :
    HarmonicOnNhd (fun _ : ℂ ↦ (1 : ℝ)) (closedBall 0 R)).circleAverage_poissonKernel_smul hw
  rwa [show poissonKernel 0 w • (fun _ : ℂ ↦ (1 : ℝ)) = poissonKernel 0 w by
    ext z
    simp] at h

private theorem poissonKernel_continuousOn {R : ℝ} {w : ℂ} (hw : w ∈ ball 0 R) :
    ContinuousOn (poissonKernel 0 w) (sphere 0 |R|) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw)

private theorem poisson_tendsto_sphere {R : ℝ} (hR : 0 < R) {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere 0 R)) {a : ℂ} (ha : a ∈ sphere 0 R) :
    Tendsto (poisson R g) (𝓝[ball 0 R] a) (𝓝 (g a)) := by
  have hgc : ContinuousOn (fun z ↦ |g z - g a|) (sphere 0 R) :=
    (hg.sub continuousOn_const).abs
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) R).bddAbove_image hgc
  have hB' : ∀ z ∈ sphere (0 : ℂ) R, |g z - g a| ≤ max B 1 :=
    fun z hz ↦ (hB ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨d, hd, hgd⟩ := Metric.continuousWithinAt_iff.mp (hg a ha) (ε / 4) (by positivity)
  let η := ε / 4 * (d / 2) ^ 2 / C
  have hη : 0 < η := by dsimp [η]; positivity
  have hanorm : ‖a‖ = R := by simpa [mem_sphere, dist_eq_norm] using ha
  have hc : Continuous (fun w : ℂ ↦ R ^ 2 - ‖w‖ ^ 2) := by fun_prop
  obtain ⟨e, he, hce⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := a)) η hη
  refine ⟨min (d / 2) e, lt_min (by positivity) he, ?_⟩
  intro w hw hwclose
  have hwclose₁ : dist w a < d / 2 := hwclose.trans_le (min_le_left _ _)
  have hsmall : R ^ 2 - ‖w‖ ^ 2 < η := by
    have hh := hce (lt_of_lt_of_le hwclose (min_le_right _ _))
    simp only [hanorm, sub_self, Real.dist_eq, sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  have hK := poissonKernel_continuousOn hw
  rw [abs_of_pos hR] at hK
  have hKint := hK.circleIntegrable hR.le
  have hKgint : CircleIntegrable (fun z ↦ poissonKernel 0 w z * g z) 0 R :=
    (hK.mul hg).circleIntegrable hR.le
  have hKcint : CircleIntegrable (fun z ↦ poissonKernel 0 w z * g a) 0 R :=
    (hK.mul continuousOn_const).circleIntegrable hR.le
  have hcavg : circleAverage (fun z ↦ poissonKernel 0 w z * g a) 0 R = g a := by
    simp_rw [mul_comm _ (g a)]
    change circleAverage (fun z ↦ g a • poissonKernel 0 w z) 0 R = g a
    rw [circleAverage_fun_smul, poissonKernel_average hw, smul_eq_mul, mul_one]
  rw [Real.dist_eq, poisson, ← hcavg, ← circleAverage_fun_sub hKgint hKcint]
  refine abs_circleAverage_le_circleAverage_abs.trans_lt (lt_of_le_of_lt ?_ (by linarith :
      ε / 4 + ε / 4 < ε))
  have h₁ : CircleIntegrable (fun z ↦ |poissonKernel 0 w z * g z -
      poissonKernel 0 w z * g a|) 0 R :=
    ((hK.mul hg).sub (hK.mul continuousOn_const)).abs.circleIntegrable hR.le
  have h₂ : CircleIntegrable (fun z ↦ ε / 4 * poissonKernel 0 w z + ε / 4) 0 R :=
    (hKint.const_mul (ε / 4)).add (circleIntegrable_const (ε / 4) 0 R)
  have h₂avg : circleAverage (fun z ↦ ε / 4 * poissonKernel 0 w z + ε / 4) 0 R =
      ε / 4 + ε / 4 := by
    have hs : CircleIntegrable (fun z ↦ ε / 4 * poissonKernel 0 w z) 0 R := hKint.const_mul _
    rw [circleAverage_fun_add hs (circleIntegrable_const (ε / 4) 0 R),
      circleAverage_const]
    change (circleAverage (fun z ↦ (ε / 4) • poissonKernel 0 w z) 0 R) + ε / 4 = _
    rw [circleAverage_fun_smul, poissonKernel_average hw, smul_eq_mul, mul_one]
  rw [← h₂avg]
  apply circleAverage_mono h₁ h₂
  intro z hz
  rw [abs_of_pos hR] at hz
  have hnon := poissonKernel_nonneg hw hz
  rw [← mul_sub, abs_mul, abs_of_nonneg hnon]
  by_cases hzd : dist z a < d
  · have hzg := hgd hz hzd
    rw [Real.dist_eq] at hzg
    linarith only [mul_le_mul_of_nonneg_left hzg.le hnon, hε]
  · have hzw : d / 2 ≤ ‖z - w‖ := by
      rw [← dist_eq_norm]
      linarith only [dist_triangle z w a, le_of_not_gt hzd, hwclose₁]
    have hznorm : ‖z‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
    have hkbound : poissonKernel 0 w z ≤ (ε / 4) / C := by
      rw [poissonKernel_def, sub_zero, sub_zero, hznorm,
        div_le_iff₀ (sq_pos_of_pos ((half_pos hd).trans_le hzw))]
      have hsq := pow_le_pow_left₀ (half_pos hd).le hzw 2
      calc
        R ^ 2 - ‖w‖ ^ 2 ≤ η := hsmall.le
        _ = (ε / 4) / C * (d / 2) ^ 2 := by dsimp [η]; ring
        _ ≤ (ε / 4) / C * ‖z - w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
    have hh : poissonKernel 0 w z * |g z - g a| ≤ ε / 4 := by
      calc
        _ ≤ ((ε / 4) / C) * C :=
          mul_le_mul hkbound (hB' z hz) (abs_nonneg _) (by positivity)
        _ = _ := div_mul_cancel₀ _ hC.ne'
    linarith only [hh, mul_nonneg (show 0 ≤ ε / 4 by positivity) hnon]

private theorem circleAverage_re_analytic {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) :
    circleAverage (fun z ↦ (f z).re) c R = (f c).re :=
  InnerProductSpace.HarmonicOnNhd.circleAverage_eq (fun z hz ↦ (hf z hz).harmonicAt_re)

private theorem circleAverage_norm_sq (c : ℂ) (R : ℝ) :
    circleAverage (fun z : ℂ ↦ ‖z‖ ^ 2) c R = ‖c‖ ^ 2 + R ^ 2 := by
  let L : ℂ → ℂ := fun z ↦ (z - c) * (star c)
  have hL : AnalyticOnNhd ℂ L (closedBall c |R|) := by
    intro z _
    unfold L
    fun_prop
  have hLc : L c = 0 := by simp [L]
  let A := ‖c‖ ^ 2 + R ^ 2
  have hInt : CircleIntegrable (fun z ↦ (L z).re) c R :=
    (Complex.continuous_re.comp_continuousOn
      (hL.continuousOn.mono sphere_subset_closedBall)).circleIntegrable'
  calc
    circleAverage (fun z : ℂ ↦ ‖z‖ ^ 2) c R =
        circleAverage (fun z ↦ A + 2 * (L z).re) c R := by
      apply circleAverage_congr_sphere
      intro z hz
      have hn := mem_sphere_iff_norm.mp hz
      have he := Complex.normSq_add (z - c) c
      rw [sub_add_cancel] at he
      simp only [Complex.normSq_eq_norm_sq, hn, sq_abs] at he
      simpa [L, A, add_comm, add_left_comm, add_assoc] using he
    _ = A := by
      have h : CircleIntegrable (fun z ↦ 2 * (L z).re) c R := hInt.const_mul _
      rw [circleAverage_fun_add (circleIntegrable_const A c R) h, circleAverage_const]
      change A + circleAverage (fun z ↦ (2 : ℝ) • (L z).re) c R = A
      rw [circleAverage_fun_smul, circleAverage_re_analytic hL, hLc]
      simp

private theorem norm_rpow_le_poisson {p R : ℝ} (hp : 0 < p) (hR : 0 < R)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    {w : ℂ} (hw : w ∈ ball 0 R) :
    ‖f w‖ ^ p ≤ poisson R (fun z ↦ ‖f z‖ ^ p) w := by
  classical
  let u : ℂ → ℝ := fun z ↦ ‖f z‖ ^ p
  have hu : ContinuousOn u (closedBall 0 R) :=
    hf.continuousOn.norm.rpow_const (fun _ _ ↦ Or.inr hp.le)
  have huS := hu.mono (sphere_subset_closedBall : sphere (0 : ℂ) R ⊆ closedBall 0 R)
  have hui := huS.circleIntegrable hR.le
  let G : ℂ → ℂ := herglotz R u
  have hG : AnalyticOnNhd ℂ G (ball 0 R) := herglotz_analytic hui
  let v : ℂ → ℝ := fun z ↦ if z ∈ ball 0 R then (G z).re else u z
  have hv : ContinuousOn v (closedBall 0 R) := by
    intro z hz
    by_cases hzb : z ∈ ball 0 R
    · have heq : v =ᶠ[𝓝 z] fun x ↦ (G x).re := by
        filter_upwards [isOpen_ball.mem_nhds hzb] with x hx
        exact if_pos hx
      exact ((Complex.continuous_re.continuousAt.comp (hG z hzb).continuousAt).congr
        heq.symm).continuousWithinAt
    · have hzs : z ∈ sphere 0 R := by
        rw [← ball_union_sphere] at hz
        exact hz.resolve_left hzb
      have hzv : v z = u z := if_neg hzb
      rw [← ball_union_sphere, continuousWithinAt_union]
      constructor
      · rw [ContinuousWithinAt, hzv]
        apply (poisson_tendsto_sphere hR huS hzs).congr'
        exact eventuallyEq_nhdsWithin_of_eqOn (fun x hx ↦ by
          have hvx : v x = (G x).re := if_pos hx
          exact (hvx.trans (herglotz_re hui hx)).symm)
      · apply ((huS z hzs).congr ?_ hzv)
        intro x hx
        have hxb : x ∉ ball (0 : ℂ) R := fun hb ↦ sphere_disjoint_ball.le_bot ⟨hx, hb⟩
        exact if_neg hxb
  have hwv : v w = poisson R u w := (if_pos hw).trans (herglotz_re hui hw)
  change u w ≤ poisson R u w
  rw [← hwv]
  by_contra! hbad
  let ε := (u w - v w) / (2 * R ^ 2)
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (sub_pos.mpr hbad) (by positivity)
  let J : ℂ → ℝ := fun z ↦ u z - v z + ε * ‖z‖ ^ 2
  have hJ : ContinuousOn J (closedBall 0 R) :=
    (hu.sub hv).add (continuousOn_const.mul (continuous_norm.continuousOn.pow 2))
  obtain ⟨x, hx, hxmax⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    (nonempty_closedBall.mpr hR.le) hJ
  have hjw : ε * R ^ 2 < J w := by
    dsimp [J]
    have he : ε * R ^ 2 = (u w - v w) / 2 := by
      dsimp [ε]
      field_simp
    rw [he]
    linarith only [hbad, mul_nonneg hε.le (sq_nonneg ‖w‖)]
  have hxmax' := (isMaxOn_iff.mp hxmax) w (ball_subset_closedBall hw)
  have hxb : x ∈ ball (0 : ℂ) R := by
    by_contra hxnb
    have hxs : x ∈ sphere (0 : ℂ) R := by
      rw [← ball_union_sphere] at hx
      exact hx.resolve_left hxnb
    have hn : ‖x‖ = R := by simpa [mem_sphere, dist_eq_norm] using hxs
    have hs : J x = ε * R ^ 2 := by
      have hvx : v x = u x := if_neg hxnb
      simp [J, hvx, hn]
    exact (hjw.trans_le hxmax').ne' hs
  obtain ⟨d, hd, hsub⟩ := exists_ball_subset_ball hxb
  have hhalf := half_pos hd
  have habs : |d / 2| = d / 2 := abs_of_pos hhalf
  have hsub' : closedBall x |d / 2| ⊆ ball (0 : ℂ) R := by
    rw [habs]
    exact (closedBall_subset_ball (half_lt_self hd)).trans hsub
  have hincl : closedBall x |d / 2| ⊆ closedBall (0 : ℂ) R :=
    hsub'.trans ball_subset_closedBall
  have hvmean : circleAverage v x (d / 2) = v x := by
    rw [circleAverage_congr_sphere (f₂ := fun z ↦ (G z).re) (fun z hz ↦ by
      exact if_pos (hsub' (sphere_subset_closedBall hz)))]
    rw [circleAverage_re_analytic (hG.mono hsub')]
    exact (if_pos hxb).symm
  have hum := norm_rpow_submean hhalf hp (hf.mono hincl)
  change u x ≤ circleAverage u x (d / 2) at hum
  have hIntu := (hu.mono (sphere_subset_closedBall.trans hincl)).circleIntegrable'
  have hIntv := (hv.mono (sphere_subset_closedBall.trans hincl)).circleIntegrable'
  have hIntn : CircleIntegrable (fun z : ℂ ↦ ‖z‖ ^ 2) x (d / 2) :=
    (continuous_norm.pow 2).continuousOn.circleIntegrable'
  have hIntε : CircleIntegrable (fun z : ℂ ↦ ε * ‖z‖ ^ 2) x (d / 2) := hIntn.const_mul _
  have hjavg : circleAverage J x (d / 2) =
      circleAverage u x (d / 2) - v x + ε * (‖x‖ ^ 2 + (d / 2) ^ 2) := by
    change circleAverage (fun z ↦ (u - v) z + ε * ‖z‖ ^ 2) x (d / 2) = _
    rw [circleAverage_fun_add (hIntu.sub hIntv) hIntε, circleAverage_sub hIntu hIntv, hvmean]
    change _ + circleAverage (fun z : ℂ ↦ ε • ‖z‖ ^ 2) x (d / 2) = _
    rw [circleAverage_fun_smul, circleAverage_norm_sq]
    rfl
  have hjle := circleAverage_mono_on_of_le_circle ((hIntu.sub hIntv).add hIntε)
    (fun z hz ↦ (isMaxOn_iff.mp hxmax) z (hincl (sphere_subset_closedBall hz)))
  change circleAverage J x (d / 2) ≤ J x at hjle
  rw [hjavg] at hjle
  dsimp [J] at hjle
  have hpos := mul_pos hε (sq_pos_of_pos hhalf)
  linarith only [hjle, hum, hpos, mul_add ε (‖x‖ ^ 2) ((d / 2) ^ 2)]

private noncomputable def angleMeasure : Measure ℝ :=
  volume.restrict (Ioc 0 (2 * π))

private noncomputable def circleMeasure : Measure ℂ :=
  ENNReal.ofReal (2 * π)⁻¹ • Measure.map (circleMap 0 1) angleMeasure

private theorem measurable_circleMap_one : Measurable (circleMap 0 1) :=
  (continuous_circleMap 0 1).measurable

private instance : IsProbabilityMeasure circleMeasure where
  measure_univ := by
    rw [circleMeasure, Measure.smul_apply, Measure.map_apply measurable_circleMap_one
      MeasurableSet.univ, preimage_univ, angleMeasure, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr two_pi_pos.le),
      inv_mul_cancel₀ two_pi_pos.ne', ENNReal.ofReal_one]

private theorem ae_circleMeasure_sphere :
    ∀ᵐ z ∂circleMeasure, z ∈ sphere (0 : ℂ) 1 := by
  have h : ∀ᵐ z ∂Measure.map (circleMap 0 1) angleMeasure, z ∈ sphere (0 : ℂ) 1 :=
    (ae_map_iff measurable_circleMap_one.aemeasurable isClosed_sphere.measurableSet).2
      (Eventually.of_forall fun θ ↦ circleMap_mem_sphere 0 zero_le_one θ)
  exact Measure.ae_smul_measure h _

private theorem circleAverage_eq_circleIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℂ → E}
    (hg : AEStronglyMeasurable g (Measure.map (circleMap 0 1) angleMeasure)) :
    circleAverage g 0 1 = ∫ z, g z ∂circleMeasure := by
  rw [circleMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr two_pi_pos.le),
    integral_map measurable_circleMap_one.aemeasurable hg, circleAverage_def,
    intervalIntegral.integral_of_le two_pi_pos.le]
  rfl

private theorem circleIntegrable_one_iff {E : Type*} [NormedAddCommGroup E] {g : ℂ → E}
    (hg : AEStronglyMeasurable g (Measure.map (circleMap 0 1) angleMeasure)) :
    CircleIntegrable g 0 1 ↔ Integrable g circleMeasure := by
  rw [circleMeasure, integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr two_pi_pos))
    ENNReal.ofReal_ne_top, integrable_map_measure hg measurable_circleMap_one.aemeasurable,
    CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
  rfl

private theorem weak_cluster {𝕜 E α : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {F : Filter α} [F.NeBot]
    {u : α → E} {B : ℝ} (hB : ∀ᶠ a in F, ‖u a‖ ≤ B) :
    ∃ g : E, ‖g‖ ≤ B ∧ ∃ L : Filter α, L.NeBot ∧ L ≤ F ∧
      ∀ k : E, Tendsto (fun a ↦ inner 𝕜 (u a) k) L (𝓝 (inner 𝕜 g k)) := by
  let v : α → WeakDual 𝕜 E := fun a ↦ (toDual 𝕜 E (u a)).toWeakDual
  have hmem : ∀ᶠ a in F, v a ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) B := by
    filter_upwards [hB] with a ha
    simpa [v, mem_closedBall, dist_zero_right] using ha
  have hcpt : IsCompact (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 E) B) :=
    WeakDual.isCompact_closedBall 0 B
  obtain ⟨b, hb, hc⟩ := hcpt.exists_mapClusterPt_of_frequently hmem.frequently
  let g : E := (toDual 𝕜 E).symm (WeakDual.toStrongDual b)
  let L := F ⊓ comap v (𝓝 b)
  have hL : L.NeBot := neBot_inf_comap_iff_map.mpr
    (by simpa [MapClusterPt, ClusterPt, inf_comm] using hc)
  refine ⟨g, ?_, L, hL, inf_le_left, fun k ↦ ?_⟩
  · simpa [g, mem_closedBall, dist_zero_right] using hb
  · have hv : Tendsto v L (𝓝 b) := tendsto_iff_comap.mpr inf_le_right
    have h := (WeakDual.eval_continuous (𝕜 := 𝕜) k).continuousAt.tendsto.comp hv
    change Tendsto (fun a ↦ toDual 𝕜 E (u a) k) L (𝓝 ((WeakDual.toStrongDual b) k)) at h
    simpa [← toDual_apply_apply, g] using h

private theorem circleAverage_mul_real (a : ℝ) (g : ℂ → ℝ) (c : ℂ) (R : ℝ) :
    circleAverage (fun z ↦ a * g z) c R = a * circleAverage g c R := by
  change circleAverage (fun z ↦ a • g z) c R = a • circleAverage g c R
  rw [circleAverage_fun_smul]

private theorem poisson_sq_le {g : ℂ → ℝ} (hg : CircleIntegrable g 0 1)
    (hg₂ : CircleIntegrable (fun z ↦ g z ^ 2) 0 1) {w : ℂ} (hw : w ∈ ball 0 1) :
    poisson 1 g w ^ 2 ≤ poisson 1 (fun z ↦ g z ^ 2) w := by
  let K := poissonKernel 0 w
  let a := poisson 1 g w
  have hK := poissonKernel_continuousOn hw
  have hKi := hK.circleIntegrable'
  have hKg : CircleIntegrable (fun z ↦ K z * g z) 0 1 := hg.continuousOn_mul hK
  have hKg₂ : CircleIntegrable (fun z ↦ K z * g z ^ 2) 0 1 := hg₂.continuousOn_mul hK
  have hleft : CircleIntegrable (fun z ↦ (2 * a) * (K z * g z)) 0 1 := hKg.const_mul _
  have hright : CircleIntegrable (fun z ↦ a ^ 2 * K z) 0 1 := hKi.const_mul _
  have havg := circleAverage_mono hleft (hKg₂.add hright) (fun z hz ↦ by
    have hnon : 0 ≤ K z := poissonKernel_nonneg hw (by simpa using hz)
    have hs := mul_nonneg hnon (sq_nonneg (g z - a))
    change (2 * a) * (K z * g z) ≤ K z * g z ^ 2 + a ^ 2 * K z
    nlinarith only [hs])
  rw [circleAverage_mul_real, circleAverage_add hKg₂ hright, circleAverage_mul_real,
    show circleAverage K 0 1 = 1 from poissonKernel_average hw, mul_one] at havg
  change 2 * a * a ≤ poisson 1 (fun z ↦ g z ^ 2) w + a ^ 2 at havg
  change a ^ 2 ≤ _
  nlinarith only [havg]

private theorem herglotz_one_zero {g : ℂ → ℝ}
    (hg : AEStronglyMeasurable g (Measure.map (circleMap 0 1) angleMeasure)) :
    herglotz 1 g 0 = ((circleAverage g 0 1 : ℝ) : ℂ) := by
  have h : circleAverage (fun z ↦ herglotzRieszKernel 0 0 z • (g z : ℂ)) 0 1 =
      circleAverage (fun z ↦ (g z : ℂ)) 0 1 := by
    apply circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hz
    have hz' : z ≠ 0 := by intro h; simp [h] at hn
    simp [herglotzRieszKernel_def, hz']
  have hc : AEStronglyMeasurable (fun z ↦ (g z : ℂ)) (Measure.map (circleMap 0 1) angleMeasure) :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hg
  rw [herglotz, h, circleAverage_eq_circleIntegral hc,
    integral_complex_ofReal, circleAverage_eq_circleIntegral hg]

private theorem herglotz_mean_sq_le {g : ℂ → ℝ}
    (hg : AEStronglyMeasurable g (Measure.map (circleMap 0 1) angleMeasure))
    (hi : CircleIntegrable g 0 1) (hi₂ : CircleIntegrable (fun z ↦ g z ^ 2) 0 1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    circleAverage (fun z ↦ ‖herglotz 1 g z‖ ^ 2) 0 r ≤
      2 * circleAverage (fun z ↦ g z ^ 2) 0 1 := by
  let G := herglotz 1 g
  let H := herglotz 1 (fun z ↦ g z ^ 2)
  have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 1 := by
    rw [abs_of_pos hr.1]
    exact closedBall_subset_ball hr.2
  have hG := (herglotz_analytic hi).mono hsub
  have hH := (herglotz_analytic hi₂).mono hsub
  have hIntG : CircleIntegrable (fun z ↦ ‖G z‖ ^ 2) 0 r :=
    ((hG.continuousOn.mono sphere_subset_closedBall).norm.pow 2).circleIntegrable'
  have hIntH : CircleIntegrable (fun z ↦ 2 * (H z).re) 0 r :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (hH.continuousOn.mono sphere_subset_closedBall))).circleIntegrable'
  have hIntG₂ : CircleIntegrable (fun z ↦ (G z ^ 2).re) 0 r :=
    (Complex.continuous_re.comp_continuousOn
      ((hG.pow 2).continuousOn.mono sphere_subset_closedBall)).circleIntegrable'
  have havg := circleAverage_mono hIntG (hIntH.sub hIntG₂) (fun z hz ↦ by
    have hz' := hsub (sphere_subset_closedBall hz)
    have hsq := poisson_sq_le hi hi₂ hz'
    rw [← herglotz_re hi hz', ← herglotz_re hi₂ hz'] at hsq
    change ‖G z‖ ^ 2 ≤ 2 * (H z).re - (G z ^ 2).re
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, Complex.mul_re]
    nlinarith only [hsq])
  have hGp : AnalyticOnNhd ℂ (fun z ↦ G z ^ 2) (closedBall 0 |r|) := hG.pow 2
  rw [circleAverage_sub hIntH hIntG₂, circleAverage_mul_real,
    circleAverage_re_analytic hH, circleAverage_re_analytic hGp] at havg
  change circleAverage (fun z ↦ ‖G z‖ ^ 2) 0 r ≤ 2 * (H 0).re - (G 0 ^ 2).re at havg
  have h0 : G 0 = ((circleAverage g 0 1 : ℝ) : ℂ) := herglotz_one_zero hg
  have h1 : H 0 = ((circleAverage (fun z ↦ g z ^ 2) 0 1 : ℝ) : ℂ) :=
    herglotz_one_zero (hg.pow 2)
  rw [h0, h1, Complex.ofReal_re, ← Complex.ofReal_pow, Complex.ofReal_re] at havg
  exact havg.trans (sub_le_self _ (sq_nonneg _))

private theorem extendByZero_eq {f : DiskFunction} {z : ℂ} (hz : z ∈ UnitDisk) :
    extendByZero f z = f ⟨z, hz⟩ := by
  simp [extendByZero, hz]

private theorem analytic_extendByZero_restrict {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g UnitDisk) :
    AnalyticOnNhd ℂ (extendByZero (fun z : UnitDisk ↦ g z)) UnitDisk :=
  AnalyticOnNhd.congr isOpen_ball hg
    (fun _ hz ↦ (extendByZero_eq (f := fun z : UnitDisk ↦ g z) hz).symm)

private theorem measurable_extendByZero {f : DiskFunction}
    (hf : AnalyticOnNhd ℂ (extendByZero f) UnitDisk) : Measurable (extendByZero f) := by
  classical
  have h : Continuous f := by
    have hc := continuousOn_iff_continuous_domRestrict.mp hf.continuousOn
    convert hc using 1
    ext z
    exact (extendByZero_eq z.property).symm
  unfold extendByZero
  exact Measurable.dite h.measurable measurable_const isOpen_ball.measurableSet

private theorem memLp_of_continuousOn_sphere {E : Type*} [NormedAddCommGroup E]
    {g : ℂ → E} (hm : AEStronglyMeasurable g circleMeasure)
    (hg : ContinuousOn g (sphere 0 1)) : MemLp g 2 circleMeasure := by
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) 1).bddAbove_image hg.norm
  exact MemLp.of_bound hm B (ae_circleMeasure_sphere.mono (fun _ hz ↦ hB ⟨_, hz, rfl⟩))

private theorem circleMeasure_aestronglyMeasurable {E : Type*} [TopologicalSpace E]
    {g : ℂ → E} (hg : AEStronglyMeasurable g circleMeasure) :
    AEStronglyMeasurable g (Measure.map (circleMap 0 1) angleMeasure) :=
  hg.mono_ac (Measure.absolutelyContinuous_smul
    (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr two_pi_pos)))

private theorem radial_scale_analytic {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f UnitDisk)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ f ((r : ℂ) * z)) (closedBall 0 1) := by
  refine hf.comp (fun z _ ↦ by fun_prop) ?_
  intro z hz
  rw [UnitDisk, mem_ball_iff_norm, sub_zero, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr.1]
  have hn : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hz
  exact (mul_le_of_le_one_right hr.1.le hn).trans_lt hr.2

private theorem hardy_majorant {p C : ℝ} (hp : 0 < p) {f : DiskFunction}
    (hf : AnalyticOnNhd ℂ (extendByZero f) UnitDisk)
    (hC : ∀ r ∈ Ioo (0 : ℝ) 1, radialMean p f r ≤ C) :
    ∃ G ∈ Hardy 2, (∀ z : UnitDisk, ‖f z‖ ^ (p / 2) ≤ (G z).re) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, radialMean 2 G r ≤ 2 * C := by
  classical
  let a : ℝ → ℂ → ℝ := fun r z ↦ ‖extendByZero f ((r : ℂ) * z)‖ ^ (p / 2)
  have ha (r : ℝ) : Measurable (a r) :=
    (Real.continuous_rpow_const (half_pos hp).le).measurable.comp
      (((measurable_extendByZero hf).comp (by fun_prop)).norm)
  have haLp (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : MemLp (a r) 2 circleMeasure :=
    memLp_of_continuousOn_sphere (ha r).aestronglyMeasurable
      (((radial_scale_analytic hf hr).continuousOn.mono sphere_subset_closedBall).norm.rpow_const
        (fun _ _ ↦ Or.inr (half_pos hp).le))
  let u : ℝ → Lp ℝ 2 circleMeasure := fun r ↦
    if hr : r ∈ Ioo (0 : ℝ) 1 then (haLp r hr).toLp (a r) else 0
  have hu r (hr : r ∈ Ioo (0 : ℝ) 1) : u r =ᵐ[circleMeasure] a r := by
    unfold u
    rw [dif_pos hr]
    exact (haLp r hr).coeFn_toLp
  have hnorm (v : Lp ℝ 2 circleMeasure) : ‖v‖ ^ 2 = ∫ z, v z ^ 2 ∂circleMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, pow_two]
  have huNorm r (hr : r ∈ Ioo (0 : ℝ) 1) : ‖u r‖ ^ 2 = radialMean p f r := by
    have he : (fun z ↦ u r z ^ 2) =ᵐ[circleMeasure] (fun z ↦ a r z ^ 2) :=
      (hu r hr).mono (fun z hz ↦ congrArg (fun x : ℝ ↦ x ^ 2) hz)
    have heq : (fun z : ℂ ↦ ‖extendByZero f ((r : ℂ) * z)‖ ^ p) =
        (fun z ↦ a r z ^ 2) := by
      funext z
      dsimp [a]
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ two_ne_zero]
    rw [hnorm, integral_congr_ae he, radialMean, circleAverage_eq_circleAverage_zero_one]
    simp only [add_zero]
    have hm : AEStronglyMeasurable (fun z ↦ a r z ^ 2)
        (Measure.map (circleMap 0 1) angleMeasure) := (ha r).aestronglyMeasurable.pow 2
    rw [heq, circleAverage_eq_circleIntegral hm]
  have hC₀ : 0 ≤ C := by
    have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    exact (sq_nonneg ‖u (1 / 2)‖).trans ((huNorm _ hr).trans_le (hC _ hr))
  obtain ⟨g, hg, L, hL, hLle, hweak⟩ :=
    weak_cluster (𝕜 := ℝ) (F := 𝓝[<] (1 : ℝ)) (u := u) (B := Real.sqrt C) (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hC₀, huNorm r hr]
      exact hC r hr)
  letI : L.NeBot := hL
  have hgmeas := circleMeasure_aestronglyMeasurable (Lp.aestronglyMeasurable g)
  have hglp := Lp.memLp g
  have hgi := (circleIntegrable_one_iff hgmeas).2 (hglp.integrable (by norm_num))
  have hg₂m : AEStronglyMeasurable (fun z ↦ g z ^ 2)
      (Measure.map (circleMap 0 1) angleMeasure) := hgmeas.pow 2
  have hg₂i := (circleIntegrable_one_iff hg₂m).2 hglp.integrable_sq
  have hg₂avg : circleAverage (fun z ↦ g z ^ 2) 0 1 ≤ C := by
    rw [circleAverage_eq_circleIntegral hg₂m, ← hnorm]
    calc
      ‖g‖ ^ 2 ≤ (Real.sqrt C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
      _ = C := Real.sq_sqrt hC₀
  let G : DiskFunction := fun z ↦ herglotz 1 g z
  have hG : AnalyticOnNhd ℂ (extendByZero G) UnitDisk :=
    analytic_extendByZero_restrict (herglotz_analytic hgi)
  have hGbound r (hr : r ∈ Ioo (0 : ℝ) 1) : radialMean 2 G r ≤ 2 * C := by
    have hEq : radialMean 2 G r = circleAverage (fun z ↦ ‖herglotz 1 g z‖ ^ 2) 0 r := by
      apply circleAverage_congr_sphere
      intro z hz
      have hzb : z ∈ UnitDisk := by
        apply sphere_subset_ball _ hz
        simpa only [abs_of_pos hr.1] using hr.2
      change ‖extendByZero G z‖ ^ (2 : ℝ) = _
      rw [extendByZero_eq hzb, Real.rpow_two]
    rw [hEq]
    exact (herglotz_mean_sq_le hgmeas hgi hg₂i hr).trans
      (mul_le_mul_of_nonneg_left hg₂avg (by norm_num))
  refine ⟨G, ⟨hG, 2 * C, hGbound⟩, ?_, hGbound⟩
  intro z
  let w : ℂ := z
  have hw : w ∈ ball 0 1 := z.property
  let K := poissonKernel 0 w
  have hKm : Measurable K := by unfold K poissonKernel; fun_prop
  have hKLp : MemLp K 2 circleMeasure := memLp_of_continuousOn_sphere
    hKm.aestronglyMeasurable (by simpa using poissonKernel_continuousOn hw)
  let k := hKLp.toLp K
  have hKm' : ∀ b : ℂ → ℝ, AEStronglyMeasurable b (Measure.map (circleMap 0 1) angleMeasure) →
      AEStronglyMeasurable (fun z ↦ poissonKernel 0 w z * b z)
        (Measure.map (circleMap 0 1) angleMeasure) :=
    fun _ hb ↦ hKm.aestronglyMeasurable.mul hb
  have hpair (b : Lp ℝ 2 circleMeasure) :
      inner ℝ b k = poisson 1 b w := by
    rw [L2.inner_def, poisson, circleAverage_eq_circleIntegral
      (hKm' b (circleMeasure_aestronglyMeasurable (Lp.aestronglyMeasurable b)))]
    apply integral_congr_ae
    filter_upwards [hKLp.coeFn_toLp] with y hy
    change inner ℝ (b y) (k y) = K y * b y
    rw [Real.inner_apply, show k y = K y from hy, mul_comm]
  have hevent : ∀ᶠ r in L, r ∈ Ioo (0 : ℝ) 1 :=
    hLle (Ioo_mem_nhdsLT (zero_lt_one' ℝ))
  have hle : ∀ᶠ r in L, a r w ≤ inner ℝ (u r) k := by
    filter_upwards [hevent] with r hr
    rw [hpair]
    have he : poisson 1 (u r) w = poisson 1 (a r) w := by
      unfold poisson
      rw [circleAverage_eq_circleIntegral
        (hKm' (u r) (circleMeasure_aestronglyMeasurable (Lp.aestronglyMeasurable (u r)))),
        circleAverage_eq_circleIntegral (hKm' (a r) (ha r).aestronglyMeasurable)]
      exact integral_congr_ae ((hu r hr).mono (fun y hy ↦ congrArg ((poissonKernel 0 w y) * ·) hy))
    rw [he]
    exact norm_rpow_le_poisson (half_pos hp) zero_lt_one (radial_scale_analytic hf hr) hw
  have hcs : ContinuousAt (fun r : ℝ ↦ (r : ℂ) * w) 1 := by fun_prop
  have hcF : ContinuousAt (fun r : ℝ ↦ extendByZero f ((r : ℂ) * w)) 1 := by
    have hc : ContinuousAt (extendByZero f) (((1 : ℝ) : ℂ) * w) := by
      simpa using (hf w hw).continuousAt
    exact hc.comp (f := fun r : ℝ ↦ (r : ℂ) * w) (x := (1 : ℝ)) hcs
  have hcont : ContinuousAt (fun r : ℝ ↦ a r w) 1 :=
    hcF.norm.rpow_const (Or.inr (half_pos hp).le)
  have hlim := le_of_tendsto_of_tendsto (hcont.tendsto.mono_left (hLle.trans nhdsWithin_le_nhds))
    (hweak k) hle
  rw [hpair, ← herglotz_re hgi hw] at hlim
  simpa [a, w, G, extendByZero_eq z.property] using hlim

private theorem poisson_zero {R : ℝ} (hR : 0 < R) (g : ℂ → ℝ) :
    poisson R g 0 = circleAverage g 0 R := by
  unfold poisson
  apply circleAverage_congr_sphere
  intro z hz
  have hn : ‖z‖ = R := by
    simpa [mem_sphere_iff_norm, abs_of_pos hR] using hz
  have hk : poissonKernel 0 0 z = 1 := by
    rw [poissonKernel_def, sub_zero, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      sub_zero, sub_zero, hn, div_self (pow_ne_zero _ hR.ne')]
  simp only [hk, one_mul]

private theorem radialMean_mono {p : ℝ} (hp : 0 < p) {f : DiskFunction}
    (hf : AnalyticOnNhd ℂ (extendByZero f) UnitDisk) :
    MonotoneOn (radialMean p f) (Ioo (0 : ℝ) 1) := by
  intro r hr R hR hle
  obtain hlt | rfl := hle.lt_or_eq
  · let u : ℂ → ℝ := fun z ↦ ‖extendByZero f z‖ ^ p
    have hfa := hf.mono (closedBall_subset_ball hR.2 :
      closedBall (0 : ℂ) R ⊆ UnitDisk)
    have hu : ContinuousOn u (closedBall 0 R) :=
      hfa.continuousOn.norm.rpow_const (fun _ _ ↦ Or.inr hp.le)
    have hui : CircleIntegrable u 0 R :=
      (hu.mono sphere_subset_closedBall).circleIntegrable hR.1.le
    let G := herglotz R u
    have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 R := by
      rw [abs_of_pos hr.1]
      exact closedBall_subset_ball hlt
    have hG := (herglotz_analytic hui).mono hsub
    have hri : CircleIntegrable u 0 r :=
      (hu.mono (sphere_subset_closedBall.trans
        (hsub.trans ball_subset_closedBall))).circleIntegrable'
    have hGi : CircleIntegrable (fun z ↦ (G z).re) 0 r :=
      (Complex.continuous_re.comp_continuousOn
        (hG.continuousOn.mono sphere_subset_closedBall)).circleIntegrable'
    calc
      circleAverage u 0 r ≤ circleAverage (fun z ↦ (G z).re) 0 r := by
        apply circleAverage_mono hri hGi
        intro z hz
        have hzb := hsub (sphere_subset_closedBall hz)
        exact (norm_rpow_le_poisson hp hR.1 hfa hzb).trans_eq
          (herglotz_re hui hzb).symm
      _ = (G 0).re := circleAverage_re_analytic hG
      _ = poisson R u 0 := herglotz_re hui (mem_ball_self hR.1)
      _ = circleAverage u 0 R := poisson_zero hR.1 u
  · exact le_rfl

private noncomputable def poissonComplex (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∫ z, poissonKernel 0 w z • g z ∂circleMeasure

private theorem measurable_poissonKernel (w : ℂ) : Measurable (poissonKernel 0 w) := by
  unfold poissonKernel
  fun_prop

private theorem poissonComplex_dilate {f : DiskFunction}
    (hf : AnalyticOnNhd ℂ (extendByZero f) UnitDisk) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : w ∈ ball 0 1) :
    poissonComplex (fun z ↦ extendByZero f ((r : ℂ) * z)) w =
      extendByZero f ((r : ℂ) * w) := by
  have hg : Measurable (fun z : ℂ ↦ extendByZero f ((r : ℂ) * z)) :=
    (measurable_extendByZero hf).comp (by fun_prop)
  have hm : AEStronglyMeasurable (poissonKernel 0 w • (fun z ↦ extendByZero f ((r : ℂ) * z)))
      (Measure.map (circleMap 0 1) angleMeasure) :=
    (measurable_poissonKernel w).aestronglyMeasurable.smul hg.aestronglyMeasurable
  change (∫ z, (poissonKernel 0 w • (fun z ↦ extendByZero f ((r : ℂ) * z))) z ∂circleMeasure) = _
  rw [← circleAverage_eq_circleIntegral hm]
  have ha := radial_scale_analytic hf hr
  exact (ha.differentiableOn.diffContOnCl_ball Subset.rfl).circleAverage_poissonKernel_smul hw

private theorem norm_sq_complexLp (g : Lp ℂ 2 circleMeasure) :
    ‖g‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂circleMeasure := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K]
  change (∫ z, (↑‖g z‖ : ℂ) ^ 2 ∂circleMeasure).re = _
  simp_rw [← Complex.ofReal_pow]
  rw [integral_complex_ofReal, Complex.ofReal_re]

private theorem hardy_two_poisson {f : DiskFunction} (hf : f ∈ Hardy 2) :
    ∃ g : Lp ℂ 2 circleMeasure, ∀ w : UnitDisk, f w = poissonComplex g w := by
  classical
  obtain ⟨ha, C, hC⟩ := hf
  let a : ℝ → ℂ → ℂ := fun r z ↦ extendByZero f ((r : ℂ) * z)
  have hm (r : ℝ) : Measurable (a r) := (measurable_extendByZero ha).comp (by fun_prop)
  have hLp r (hr : r ∈ Ioo (0 : ℝ) 1) : MemLp (a r) 2 circleMeasure :=
    memLp_of_continuousOn_sphere (hm r).aestronglyMeasurable
      ((radial_scale_analytic ha hr).continuousOn.mono sphere_subset_closedBall)
  let u : ℝ → Lp ℂ 2 circleMeasure := fun r ↦
    if hr : r ∈ Ioo (0 : ℝ) 1 then (hLp r hr).toLp (a r) else 0
  have hu r (hr : r ∈ Ioo (0 : ℝ) 1) : u r =ᵐ[circleMeasure] a r := by
    unfold u
    rw [dif_pos hr]
    exact (hLp r hr).coeFn_toLp
  have hnorm r (hr : r ∈ Ioo (0 : ℝ) 1) : ‖u r‖ ^ 2 = radialMean 2 f r := by
    rw [norm_sq_complexLp, radialMean, circleAverage_eq_circleAverage_zero_one]
    simp only [add_zero, Real.rpow_two]
    have hma : AEStronglyMeasurable (fun z ↦ ‖a r z‖ ^ 2)
        (Measure.map (circleMap 0 1) angleMeasure) := (hm r).aestronglyMeasurable.norm.pow 2
    rw [show (fun z : ℂ ↦ ‖extendByZero f ((r : ℂ) * z)‖ ^ 2) =
      (fun z ↦ ‖a r z‖ ^ 2) from rfl, circleAverage_eq_circleIntegral hma]
    apply integral_congr_ae
    exact (hu r hr).mono (fun z hz ↦ congrArg (fun v : ℂ ↦ ‖v‖ ^ 2) hz)
  have hC₀ : 0 ≤ C := by
    have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    exact (sq_nonneg ‖u (1 / 2)‖).trans ((hnorm _ hr).trans_le (hC _ hr))
  obtain ⟨g, _, L, hL, hLle, hweak⟩ :=
    weak_cluster (𝕜 := ℂ) (F := 𝓝[<] (1 : ℝ)) (u := u) (B := Real.sqrt C) (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hC₀, hnorm r hr]
      exact hC r hr)
  letI : L.NeBot := hL
  refine ⟨g, fun w ↦ ?_⟩
  let K : ℂ → ℂ := fun z ↦ (poissonKernel 0 (w : ℂ) z : ℂ)
  have hK : MemLp K 2 circleMeasure := memLp_of_continuousOn_sphere
    (Complex.continuous_ofReal.measurable.comp (measurable_poissonKernel w)).aestronglyMeasurable
    (Complex.continuous_ofReal.comp_continuousOn (by simpa using poissonKernel_continuousOn w.property))
  let k := hK.toLp K
  have hpair (b : Lp ℂ 2 circleMeasure) : inner ℂ k b = poissonComplex b w := by
    rw [L2.inner_def, poissonComplex]
    apply integral_congr_ae
    filter_upwards [hK.coeFn_toLp] with z hz
    change inner ℂ (k z) (b z) = _
    rw [show k z = K z from hz]
    simp [K, RCLike.real_smul_eq_coe_mul, mul_comm]
  have hw : Tendsto (fun r : ℝ ↦ extendByZero f ((r : ℂ) * (w : ℂ)))
      L (𝓝 (f w)) := by
    have hmul : ContinuousAt (fun r : ℝ ↦ (r : ℂ) * (w : ℂ)) 1 := by fun_prop
    have hfa : ContinuousAt (extendByZero f) (((1 : ℝ) : ℂ) * (w : ℂ)) := by
      simpa using (ha w w.property).continuousAt
    have h := hfa.comp (f := fun r : ℝ ↦ (r : ℂ) * (w : ℂ)) (x := (1 : ℝ)) hmul
    have ht := h.tendsto.mono_left (hLle.trans nhdsWithin_le_nhds)
    change Tendsto (fun r : ℝ ↦ extendByZero f ((r : ℂ) * (w : ℂ))) L
      (𝓝 (extendByZero f (((1 : ℝ) : ℂ) * (w : ℂ)))) at ht
    rw [Complex.ofReal_one, one_mul, extendByZero_eq w.property] at ht
    exact ht
  have hlim := Complex.continuous_conj.continuousAt.tendsto.comp (hweak k)
  change Tendsto (fun r ↦ starRingEnd ℂ (inner ℂ (u r) k)) L
    (𝓝 (starRingEnd ℂ (inner ℂ g k))) at hlim
  simp only [inner_conj_symm] at hlim
  rw [hpair g] at hlim
  have he : (fun r ↦ inner ℂ k (u r)) =ᶠ[L]
      (fun r : ℝ ↦ extendByZero f ((r : ℂ) * (w : ℂ))) := by
    filter_upwards [hLle (Ioo_mem_nhdsLT (zero_lt_one' ℝ))] with r hr
    rw [hpair, ← poissonComplex_dilate ha hr w.property]
    unfold poissonComplex
    exact integral_congr_ae ((hu r hr).mono (fun z hz ↦ congrArg
      (fun v : ℂ ↦ poissonKernel 0 (w : ℂ) z • v) hz))
  exact tendsto_nhds_unique hw (hlim.congr' he)

private theorem poissonKernel_radial {r : ℝ} (hr : 0 ≤ r) {a z : ℂ}
    (ha : a ∈ sphere 0 1) (hz : z ∈ sphere 0 1) :
    poissonKernel 0 ((r : ℂ) * a) z =
      (1 - r ^ 2) / ((1 - r) ^ 2 + r * dist z a ^ 2) := by
  have han : ‖a‖ = 1 := by simpa [mem_sphere_iff_norm] using ha
  have hzn : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
  have hasq : Complex.normSq a = 1 := by simp [Complex.normSq_eq_norm_sq, han]
  have hzsq : Complex.normSq z = 1 := by simp [Complex.normSq_eq_norm_sq, hzn]
  have hd : ‖z - (r : ℂ) * a‖ ^ 2 = (1 - r) ^ 2 + r * dist z a ^ 2 := by
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      at hasq hzsq ⊢
    linear_combination (1 - r) * hzsq + (r ^ 2 - r) * hasq
  simp only [poissonKernel_def, sub_zero, hd, hzn, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr, han, mul_one, one_pow]

private theorem poissonKernel_radial_symm {r : ℝ} (hr : 0 ≤ r) {a z : ℂ}
    (ha : a ∈ sphere 0 1) (hz : z ∈ sphere 0 1) :
    poissonKernel 0 ((r : ℂ) * a) z = poissonKernel 0 ((r : ℂ) * z) a := by
  rw [poissonKernel_radial hr ha hz, poissonKernel_radial hr hz ha, dist_comm]

private theorem ae_circleMeasure_small_ball {g : ℂ → ℂ} (hg : Integrable g circleMeasure) :
    ∀ᵐ a ∂circleMeasure, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Ioo (0 : ℝ) δ,
        (∫ z in closedBall a s, ‖g z - g a‖ ∂circleMeasure) ≤
          ε * circleMeasure.real (closedBall a s) := by
  filter_upwards [(Besicovitch.vitaliFamily circleMeasure).ae_tendsto_average_norm_sub
    hg.locallyIntegrable] with a ha
  have hlim := ha.comp (Besicovitch.tendsto_filterAt circleMeasure a)
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hlim ε hε
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hav := h (show s ∈ Ioi (0 : ℝ) from hs.1)
    (by simpa [Real.dist_eq, abs_of_pos hs.1] using hs.2)
  simp only [Function.comp_apply, Real.dist_eq, sub_zero] at hav
  have hav' := (le_abs_self _).trans hav.le
  rw [← measure_smul_setAverage (μ := circleMeasure) (fun z ↦ ‖g z - g a‖)
    (measure_ne_top _ _), smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hav' ENNReal.toReal_nonneg

private theorem integral_le_of_superlevel {e q : ℂ → ℝ} {ε : ℝ}
    (he : ∀ z, 0 ≤ e z) (hq : ∀ z, 0 ≤ q z) (hε : 0 ≤ ε)
    (hem : AEMeasurable e circleMeasure) (hqm : Measurable q)
    (hqe : Integrable (fun z ↦ q z * e z) circleMeasure)
    (hqi : Integrable q circleMeasure)
    (hsets : ∀ t > 0, (∫ z in {z | t ≤ q z}, e z ∂circleMeasure) ≤
      ε * circleMeasure.real {z | t ≤ q z})
    (hei : Integrable e circleMeasure) :
    (∫ z, q z * e z ∂circleMeasure) ≤ ε * ∫ z, q z ∂circleMeasure := by
  let ν := circleMeasure.withDensity (fun z ↦ ENNReal.ofReal (e z))
  let μ := ENNReal.ofReal ε • circleMeasure
  have hν : (∫⁻ z, ENNReal.ofReal (q z) ∂ν) =
      ENNReal.ofReal (∫ z, q z * e z ∂circleMeasure) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hem.ennreal_ofReal hqm.ennreal_ofReal.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hqe (Eventually.of_forall fun z ↦ mul_nonneg (hq z) (he z))]
    apply lintegral_congr
    intro z
    rw [Pi.mul_apply, mul_comm (q z) (e z), ENNReal.ofReal_mul (he z)]
  have hμ : (∫⁻ z, ENNReal.ofReal (q z) ∂μ) =
      ENNReal.ofReal (ε * ∫ z, q z ∂circleMeasure) := by
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul hε,
      ofReal_integral_eq_lintegral_ofReal hqi (Eventually.of_forall hq)]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε
    (integral_nonneg hq))).mp
  rw [← hν, ← hμ, lintegral_eq_lintegral_meas_le ν (Eventually.of_forall hq) hqm.aemeasurable,
    lintegral_eq_lintegral_meas_le μ (Eventually.of_forall hq) hqm.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  let A : Set ℂ := {z | t ≤ q z}
  have hA : MeasurableSet A := measurableSet_le measurable_const hqm
  change ν A ≤ μ A
  rw [MeasureTheory.withDensity_apply _ hA, Measure.smul_apply, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal hei.integrableOn (Eventually.of_forall he),
    ← ENNReal.ofReal_toReal (measure_ne_top circleMeasure A), ← ENNReal.ofReal_mul hε]
  exact ENNReal.ofReal_le_ofReal (hsets t ht)

private theorem radialPoint_mem {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {a : ℂ}
    (ha : a ∈ sphere 0 1) : (r : ℂ) * a ∈ UnitDisk :=
  by
    rw [UnitDisk, mem_ball_iff_norm, sub_zero, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr.1, (show ‖a‖ = 1 by simpa [mem_sphere_iff_norm] using ha), mul_one]
    exact hr.2

private theorem integral_poissonKernel {w : ℂ} (hw : w ∈ UnitDisk) :
    (∫ z, poissonKernel 0 w z ∂circleMeasure) = 1 := by
  rw [← circleAverage_eq_circleIntegral (measurable_poissonKernel w).aestronglyMeasurable]
  exact poissonKernel_average hw

private theorem radialKernel_bound {g : ℂ → ℂ} (hg : Integrable g circleMeasure)
    {a : ℂ} (ha : a ∈ sphere 0 1) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hd : 0 < δ) (hsmall : ∀ s ∈ Ioo (0 : ℝ) δ,
      (∫ z in closedBall a s, ‖g z - g a‖ ∂circleMeasure) ≤
        ε * circleMeasure.real (closedBall a s))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖poissonComplex g ((r : ℂ) * a) - g a‖ ≤ ε +
      ((1 - r ^ 2) / ((1 - r) ^ 2 + r * δ ^ 2)) *
        ∫ z, ‖g z - g a‖ ∂circleMeasure := by
  let e : ℂ → ℝ := fun z ↦ ‖g z - g a‖
  let P : ℝ → ℝ := fun s ↦ (1 - r ^ 2) / ((1 - r) ^ 2 + r * s ^ 2)
  let K : ℂ → ℝ := fun z ↦ P (dist z a)
  let Q : ℂ → ℝ := fun z ↦ max (K z - P δ) 0
  have he : ∀ z, 0 ≤ e z := fun z ↦ norm_nonneg _
  have hei : Integrable e circleMeasure := (hg.sub (integrable_const _)).norm
  have hden (s : ℝ) : 0 < (1 - r) ^ 2 + r * s ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hr.2)) (mul_nonneg hr.1.le (sq_nonneg _))
  have hnum : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hP (s : ℝ) : 0 < P s := div_pos hnum (hden s)
  have hPk (s : ℝ) : P s ≤ P 0 := by
    apply div_le_div_of_nonneg_left hnum.le (hden 0)
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hr.1.le (sq_nonneg _))
  have hKm : Measurable K := by dsimp [K, P]; fun_prop
  have hQm : Measurable Q := hKm.sub_const _ |>.max measurable_const
  have hQ (z : ℂ) : 0 ≤ Q z := le_max_right _ _
  have hQK (z : ℂ) : Q z ≤ K z :=
    max_le (sub_le_self _ (hP δ).le) (hP _).le
  have hKbd (z : ℂ) : ‖K z‖ ≤ P 0 := by
    rw [Real.norm_eq_abs, abs_of_pos (hP _)]
    exact hPk _
  have hQbd (z : ℂ) : ‖Q z‖ ≤ P 0 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hQ z)]
    exact (hQK z).trans (hPk _)
  have hKi : Integrable K circleMeasure := Integrable.of_bound hKm.aestronglyMeasurable _ (.of_forall hKbd)
  have hQi : Integrable Q circleMeasure := Integrable.of_bound hQm.aestronglyMeasurable _ (.of_forall hQbd)
  have hQei : Integrable (fun z ↦ Q z * e z) circleMeasure :=
    hei.bdd_mul hQm.aestronglyMeasurable (.of_forall hQbd)
  have hKei : Integrable (fun z ↦ K z * e z) circleMeasure :=
    hei.bdd_mul hKm.aestronglyMeasurable (.of_forall hKbd)
  have hsets (t : ℝ) (ht : 0 < t) :
      (∫ z in {z | t ≤ Q z}, e z ∂circleMeasure) ≤ ε * circleMeasure.real {z | t ≤ Q z} := by
    let b := ((1 - r ^ 2) / (t + P δ) - (1 - r) ^ 2) / r
    have htp : 0 < t + P δ := add_pos ht (hP δ)
    have hset : {z | t ≤ Q z} = {z | dist z a ^ 2 ≤ b} := by
      ext z
      change t ≤ max (K z - P δ) 0 ↔ dist z a ^ 2 ≤ b
      rw [le_max_iff, or_iff_left (not_le_of_gt ht), le_sub_iff_add_le]
      change t + P δ ≤ (1 - r ^ 2) / ((1 - r) ^ 2 + r * dist z a ^ 2) ↔ _
      constructor
      · intro hh
        apply (le_div_iff₀ hr.1).2
        apply (le_sub_iff_add_le).2
        apply (le_div_iff₀ htp).2
        convert (le_div_iff₀ (hden (dist z a))).1 hh using 1 <;> ring
      · intro hh
        have hh := (le_div_iff₀ htp).1 ((le_sub_iff_add_le).1 ((le_div_iff₀ hr.1).1 hh))
        apply (le_div_iff₀ (hden (dist z a))).2
        convert hh using 1 <;> ring
    have hbδ : b < δ ^ 2 := by
      have h : (1 - r ^ 2) / (t + P δ) < (1 - r) ^ 2 + r * δ ^ 2 := by
        apply (div_lt_iff₀ htp).2
        have hh : P δ * ((1 - r) ^ 2 + r * δ ^ 2) = 1 - r ^ 2 :=
          div_mul_cancel₀ _ (hden δ).ne'
        nlinarith only [hh, mul_pos ht (hden δ)]
      apply (div_lt_iff₀ hr.1).2
      linarith
    rw [hset]
    rcases lt_trichotomy b 0 with hb | hb | hb
    · have hA : {z : ℂ | dist z a ^ 2 ≤ b} = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun z hz ↦
          (not_le_of_gt (hb.trans_le (sq_nonneg (dist z a)))) hz
      simp [hA]
    · have hA : {z : ℂ | dist z a ^ 2 ≤ b} = {a} := by
        ext z
        simp only [hb, mem_setOf_eq, mem_singleton_iff]
        constructor
        · intro hh
          exact dist_eq_zero.mp (le_antisymm (by nlinarith only [hh, dist_nonneg (x := z) (y := a)]) dist_nonneg)
        · rintro rfl
          simp
      rw [hA, integral_singleton]
      simp only [e, sub_self, norm_zero, smul_zero]
      exact mul_nonneg hε ENNReal.toReal_nonneg
    · have hbz : Real.sqrt b ∈ Ioo (0 : ℝ) δ := by
        exact ⟨Real.sqrt_pos.2 hb, (Real.sqrt_lt' hd).2 hbδ⟩
      have hA : {z : ℂ | dist z a ^ 2 ≤ b} = closedBall a (Real.sqrt b) := by
        ext z
        rw [mem_setOf_eq, mem_closedBall, Real.le_sqrt dist_nonneg hb.le]
      rw [hA]
      exact hsmall _ hbz
  have hmass : (∫ z, K z ∂circleMeasure) = 1 := by
    rw [← integral_poissonKernel (radialPoint_mem hr ha)]
    exact integral_congr_ae (ae_circleMeasure_sphere.mono fun z hz ↦ (poissonKernel_radial hr.1.le ha hz).symm)
  have hqbound := integral_le_of_superlevel he hQ hε hei.aemeasurable hQm hQei hQi hsets hei
  have hke : (∫ z, K z * e z ∂circleMeasure) ≤ ε + P δ * ∫ z, e z ∂circleMeasure := by
    have hh : (∫ z, K z * e z ∂circleMeasure) ≤
        ∫ z, Q z * e z + P δ * e z ∂circleMeasure := by
      apply integral_mono hKei (hQei.add (hei.const_mul (P δ)))
      intro z
      dsimp only [Pi.add_apply]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [le_max_left (K z - P δ) 0]) (he z)
    rw [integral_add hQei (hei.const_mul _), integral_const_mul] at hh
    have hqq := integral_mono hQi hKi hQK
    rw [hmass] at hqq
    exact hh.trans (add_le_add_left (hqbound.trans (by simpa using mul_le_mul_of_nonneg_left hqq hε)) _)
  have hi (v : ℂ → ℂ) (hv : Integrable v circleMeasure) :
      Integrable (fun z ↦ K z • v z) circleMeasure :=
    hv.bdd_smul (P 0) hKm.aestronglyMeasurable (.of_forall hKbd)
  have heq : poissonComplex g ((r : ℂ) * a) - g a =
      ∫ z, K z • (g z - g a) ∂circleMeasure := by
    unfold poissonComplex
    rw [integral_congr_ae (ae_circleMeasure_sphere.mono fun z hz ↦
      congrArg (fun k : ℝ ↦ k • g z) (poissonKernel_radial hr.1.le ha hz))]
    simp_rw [smul_sub]
    rw [integral_sub (hi g hg) (hi _ (integrable_const _)), integral_smul_const, hmass, one_smul]
  rw [heq]
  refine (norm_integral_le_integral_norm _).trans ?_
  change (∫ z, ‖K z • (g z - g a)‖ ∂circleMeasure) ≤ ε + P δ * ∫ z, e z ∂circleMeasure
  rw [show (fun z ↦ ‖K z • (g z - g a)‖) = fun z ↦ K z * e z by
    funext z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ K z from (hP _).le)]]
  exact hke

private theorem ae_poissonComplex_radial {g : ℂ → ℂ} (hg : Integrable g circleMeasure) :
    ∀ᵐ a ∂circleMeasure, Tendsto (fun r : ℝ ↦ poissonComplex g ((r : ℂ) * a))
      (𝓝[<] (1 : ℝ)) (𝓝 (g a)) := by
  filter_upwards [ae_circleMeasure_sphere, ae_circleMeasure_small_ball hg] with a ha h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hd, hs⟩ := h (ε / 2) (half_pos hε)
  let v : ℝ → ℝ := fun r ↦ ((1 - r ^ 2) / ((1 - r) ^ 2 + r * δ ^ 2)) *
    ∫ z, ‖g z - g a‖ ∂circleMeasure
  have hc : ContinuousAt v 1 := by
    dsimp [v]
    refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) continuousAt_const
    simp [hd.ne']
  have hv : v 1 = 0 := by simp [v]
  have hv' : Tendsto v (𝓝[<] (1 : ℝ)) (𝓝 0) := hv ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ), hv'.eventually (gt_mem_nhds (half_pos hε))] with r hr hvsmall
  rw [dist_eq_norm]
  exact (radialKernel_bound hg ha (half_pos hε).le hd hs hr).trans_lt (by linarith only [show v r < ε / 2 from hvsmall])


private theorem kernel_bound_on_sphere {𝕜 : Type*} [RCLike 𝕜] {K : ℂ → 𝕜}
    (hK : ContinuousOn K (sphere 0 1)) :
    ∃ B : ℝ, ∀ᵐ z ∂circleMeasure, ‖K z‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) 1).bddAbove_image hK.norm
  exact ⟨B, ae_circleMeasure_sphere.mono (fun z hz ↦ hB ⟨z, hz, rfl⟩)⟩

private noncomputable def poissonReal (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  ∫ z, poissonKernel 0 w z * g z ∂circleMeasure

private theorem poissonReal_eq {g : ℂ → ℝ} (hg : Integrable g circleMeasure) (w : ℂ) :
    poissonReal g w = poisson 1 g w := by
  exact (circleAverage_eq_circleIntegral ((measurable_poissonKernel w).aestronglyMeasurable.mul
    (circleMeasure_aestronglyMeasurable hg.aestronglyMeasurable))).symm

private theorem poissonComplex_norm_le {g : ℂ → ℂ} (hg : Integrable g circleMeasure)
    {w : ℂ} (hw : w ∈ UnitDisk) : ‖poissonComplex g w‖ ≤ poissonReal (fun z ↦ ‖g z‖) w := by
  unfold poissonComplex poissonReal
  apply (norm_integral_le_integral_norm _).trans_eq
  exact integral_congr_ae (ae_circleMeasure_sphere.mono fun z hz ↦ by
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (poissonKernel_nonneg hw hz)])

private theorem poissonComplex_norm_sq_le {g : ℂ → ℂ} (hg : MemLp g 2 circleMeasure)
    {w : ℂ} (hw : w ∈ UnitDisk) :
    ‖poissonComplex g w‖ ^ 2 ≤ poissonReal (fun z ↦ ‖g z‖ ^ 2) w := by
  have hi := hg.integrable (by norm_num)
  have hisq := hg.integrable_norm_pow (p := 2) (by norm_num)
  refine (pow_le_pow_left₀ (norm_nonneg _) (poissonComplex_norm_le hi hw) 2).trans ?_
  rw [poissonReal_eq hi.norm, poissonReal_eq hisq]
  exact poisson_sq_le ((circleIntegrable_one_iff
      (circleMeasure_aestronglyMeasurable hi.norm.aestronglyMeasurable)).2 hi.norm)
    ((circleIntegrable_one_iff
      (circleMeasure_aestronglyMeasurable hisq.aestronglyMeasurable)).2 hisq) hw

private theorem ae_poissonReal_radial {g : ℂ → ℝ} (hg : Integrable g circleMeasure) :
    ∀ᵐ a ∂circleMeasure, Tendsto (fun r : ℝ ↦ poissonReal g ((r : ℂ) * a))
      (𝓝[<] (1 : ℝ)) (𝓝 (g a)) := by
  have hi : Integrable (fun z ↦ (g z : ℂ)) circleMeasure :=
    Complex.ofRealCLM.integrable_comp hg
  filter_upwards [ae_poissonComplex_radial hi] with a ha
  have h := Complex.continuous_re.continuousAt.tendsto.comp ha
  change Tendsto (fun r : ℝ ↦ (poissonComplex (fun z ↦ (g z : ℂ)) ((r : ℂ) * a)).re)
    (𝓝[<] (1 : ℝ)) (𝓝 ((g a : ℂ).re)) at h
  simp only [Complex.ofReal_re] at h
  convert h using 1
  funext r
  unfold poissonComplex poissonReal
  simp_rw [Complex.real_smul, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]

private theorem poissonReal_radial_integral {g : ℂ → ℝ} (hg : Integrable g circleMeasure)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun a ↦ poissonReal g ((r : ℂ) * a)) circleMeasure ∧
    (∫ a, poissonReal g ((r : ℂ) * a) ∂circleMeasure) = ∫ z, g z ∂circleMeasure := by
  let K : ℂ → ℂ → ℝ := fun a z ↦ (1 - r ^ 2) / ((1 - r) ^ 2 + r * dist z a ^ 2)
  have hden (a z : ℂ) : 0 < (1 - r) ^ 2 + r * dist z a ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hr.2)) (mul_nonneg hr.1.le (sq_nonneg _))
  have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hKm : Measurable (Function.uncurry K) := by dsimp [K, Function.uncurry]; fun_prop
  have hKi : Integrable (Function.uncurry fun a z ↦ K a z * g z)
      (circleMeasure.prod circleMeasure) := by
    have hg' : Integrable (fun x : ℂ × ℂ ↦ g x.2) (circleMeasure.prod circleMeasure) := by
      simpa only [one_mul] using (integrable_const (μ := circleMeasure) (1 : ℝ)).mul_prod hg
    apply hg'.bdd_mul (c := (1 - r ^ 2) / (1 - r) ^ 2) hKm.aestronglyMeasurable
    exact .of_forall fun ⟨a, z⟩ ↦ by
      change ‖K a z‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum (hden a z).le)]
      exact div_le_div_of_nonneg_left hnum (sq_pos_of_pos (sub_pos.mpr hr.2))
        (le_add_of_nonneg_right (mul_nonneg hr.1.le (sq_nonneg _)))
  have he : (fun a ↦ poissonReal g ((r : ℂ) * a)) =ᵐ[circleMeasure]
      (fun a ↦ ∫ z, K a z * g z ∂circleMeasure) :=
    ae_circleMeasure_sphere.mono fun a ha ↦ integral_congr_ae
      (ae_circleMeasure_sphere.mono fun z hz ↦ congrArg (· * g z) (poissonKernel_radial hr.1.le ha hz))
  refine ⟨hKi.integral_prod_left.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_integral_swap hKi]
  apply integral_congr_ae
  filter_upwards [ae_circleMeasure_sphere] with z hz
  rw [integral_mul_const]
  have heq : (∫ a, K a z ∂circleMeasure) = 1 := by
    rw [← integral_poissonKernel (radialPoint_mem hr hz)]
    exact integral_congr_ae (ae_circleMeasure_sphere.mono fun a ha ↦ by
      change K a z = poissonKernel 0 ((r : ℂ) * z) a
      rw [poissonKernel_radial hr.1.le hz ha, dist_comm])
  rw [heq, one_mul]

private theorem radialMean_eq_integral {p : ℝ} (hp : 0 ≤ p) {f : DiskFunction}
    (hf : AnalyticOnNhd ℂ (extendByZero f) UnitDisk) (r : ℝ) :
    radialMean p f r = ∫ a, ‖extendByZero f ((r : ℂ) * a)‖ ^ p ∂circleMeasure := by
  rw [radialMean, circleAverage_eq_circleAverage_zero_one]
  simp only [add_zero]
  have hm : Measurable (fun a : ℂ ↦ extendByZero f ((r : ℂ) * a)) :=
    (measurable_extendByZero hf).comp (by fun_prop)
  exact circleAverage_eq_circleIntegral
    ((Real.continuous_rpow_const hp).measurable.comp hm.norm).aestronglyMeasurable

private theorem radialMean_integrable {p : ℝ} (hp : 0 ≤ p) {f : DiskFunction}
    (hf : AnalyticOnNhd ℂ (extendByZero f) UnitDisk) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun a ↦ ‖extendByZero f ((r : ℂ) * a)‖ ^ p) circleMeasure := by
  have hm : Measurable (fun a : ℂ ↦ extendByZero f ((r : ℂ) * a)) :=
    (measurable_extendByZero hf).comp (by fun_prop)
  have hc := ((radial_scale_analytic hf hr).continuousOn.mono sphere_subset_closedBall).norm.rpow_const
    (fun _ _ ↦ Or.inr hp)
  exact (memLp_of_continuousOn_sphere ((Real.continuous_rpow_const hp).measurable.comp
    hm.norm).aestronglyMeasurable hc).integrable (by norm_num)

private theorem radialMean_two_le {f : DiskFunction} (hf : AnalyticOnNhd ℂ (extendByZero f) UnitDisk)
    {g : Lp ℂ 2 circleMeasure} (hfg : ∀ w : UnitDisk, f w = poissonComplex g w)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radialMean 2 f r ≤ ‖g‖ ^ 2 := by
  have hg := (Lp.memLp g).integrable_norm_pow (p := 2) (by norm_num)
  obtain ⟨hri, hre⟩ := poissonReal_radial_integral hg hr
  rw [radialMean_eq_integral (by norm_num) hf, norm_sq_complexLp, ← hre]
  apply integral_mono_ae (radialMean_integrable (by norm_num) hf hr) hri
  filter_upwards [ae_circleMeasure_sphere] with a ha
  have hw := radialPoint_mem hr ha
  rw [extendByZero_eq hw, hfg, Real.rpow_two]
  exact poissonComplex_norm_sq_le (Lp.memLp g) hw

private theorem hardy_two_ae_boundary {f : DiskFunction} {g : Lp ℂ 2 circleMeasure}
    (hfg : ∀ w : UnitDisk, f w = poissonComplex g w) :
    ∀ᵐ a ∂circleMeasure, Tendsto (fun r : ℝ ↦ extendByZero f ((r : ℂ) * a))
      (𝓝[<] (1 : ℝ)) (𝓝 (g a)) := by
  filter_upwards [ae_circleMeasure_sphere, ae_poissonComplex_radial ((Lp.memLp g).integrable (by norm_num))]
    with a ha h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  rw [extendByZero_eq (radialPoint_mem hr ha), hfg]


private abbrev DiskAnalytic (f : DiskFunction) : Prop :=
  AnalyticOnNhd ℂ (extendByZero f) UnitDisk

private abbrev RadialTrace (f : DiskFunction) (g : ℂ → ℂ) : Prop :=
  ∀ᵐ a ∂circleMeasure, Tendsto (fun r : ℝ ↦ extendByZero f ((r : ℂ) * a))
    (𝓝[<] (1 : ℝ)) (𝓝 (g a))

private theorem radialTrace_unique {f : DiskFunction} {g h : ℂ → ℂ}
    (hg : RadialTrace f g) (hh : RadialTrace f h) : g =ᵐ[circleMeasure] h := by
  filter_upwards [hg, hh] with a h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

private theorem analytic_of_bounded {p : ℝ} (hp : 0 ≤ p) {f : DiskFunction}
    (hf : DiskAnalytic f) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) : f ∈ Hardy p := by
  refine ⟨hf, B ^ p, fun r hr ↦ ?_⟩
  rw [radialMean_eq_integral hp hf]
  have h := integral_mono_ae (radialMean_integrable hp hf hr) (integrable_const (B ^ p)) (by
    filter_upwards [ae_circleMeasure_sphere] with a ha
    rw [extendByZero_eq (radialPoint_mem hr ha)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hB _) hp)
  simpa using h

private theorem analytic_mul_disk {f g : DiskFunction} (hf : DiskAnalytic f)
    (hg : DiskAnalytic g) : DiskAnalytic (f * g) :=
  AnalyticOnNhd.congr isOpen_ball (hf.mul hg) (fun _ hz ↦ by simp [extendByZero_eq hz])

private theorem analytic_sub_disk {f g : DiskFunction} (hf : DiskAnalytic f)
    (hg : DiskAnalytic g) : DiskAnalytic (f - g) :=
  AnalyticOnNhd.congr isOpen_ball (hf.sub hg) (fun _ hz ↦ by simp [extendByZero_eq hz])

private theorem radialTrace_mul {f h : DiskFunction} {g k : ℂ → ℂ}
    (hf : RadialTrace f g) (hh : RadialTrace h k) : RadialTrace (f * h) (g * k) := by
  filter_upwards [hf, hh, ae_circleMeasure_sphere] with a hg hk ha
  apply (hg.mul hk).congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  simp only [extendByZero_eq (radialPoint_mem hr ha), Pi.mul_apply]

private theorem radialTrace_sub {f h : DiskFunction} {g k : ℂ → ℂ}
    (hf : RadialTrace f g) (hh : RadialTrace h k) : RadialTrace (f - h) (g - k) := by
  filter_upwards [hf, hh, ae_circleMeasure_sphere] with a hg hk ha
  apply (hg.sub hk).congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  simp only [extendByZero_eq (radialPoint_mem hr ha), Pi.sub_apply]

private theorem radialTrace_norm_le {f : DiskFunction} {g : ℂ → ℂ}
    (hg : RadialTrace f g) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) :
    ∀ᵐ a ∂circleMeasure, ‖g a‖ ≤ B := by
  filter_upwards [hg, ae_circleMeasure_sphere] with a h ha
  apply le_of_tendsto h.norm
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  rw [extendByZero_eq (radialPoint_mem hr ha)]
  exact hB _

private theorem analytic_cutoff_pow {G : DiskFunction} (hG : DiskAnalytic G)
    (hRe : ∀ z, 0 ≤ (G z).re) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    DiskAnalytic (fun z ↦ ((1 + G z / (c : ℂ)) ^ k)⁻¹) ∧
      (∀ z : UnitDisk, ‖((1 + G z / (c : ℂ)) ^ k)⁻¹‖ ≤ 1) := by
  have hnorm (z : UnitDisk) : 1 ≤ ‖1 + G z / (c : ℂ)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re, le_add_iff_nonneg_right]
    exact div_nonneg (hRe z) hc.le
  have hne (z : UnitDisk) : 1 + G z / (c : ℂ) ≠ 0 := by
    intro hz
    have h := hnorm z
    rw [hz, norm_zero] at h
    linarith
  have han : AnalyticOnNhd ℂ (fun z ↦ 1 + extendByZero G z / (c : ℂ)) UnitDisk :=
    analyticOnNhd_const.add (hG.div_const (c := (c : ℂ)))
  have hap : AnalyticOnNhd ℂ (fun z ↦ ((1 + extendByZero G z / (c : ℂ)) ^ k)⁻¹) UnitDisk :=
    (han.pow k).inv fun z hz ↦ by
      change (1 + extendByZero G z / (c : ℂ)) ^ k ≠ 0
      rw [extendByZero_eq hz]
      exact pow_ne_zero _ (hne ⟨z, hz⟩)
  refine ⟨AnalyticOnNhd.congr isOpen_ball hap (fun z hz ↦ by simp [extendByZero_eq hz]), fun z ↦ ?_⟩
  rw [norm_inv, norm_pow, inv_le_one₀]
  · exact one_le_pow₀ (hnorm z)
  · exact pow_pos (zero_lt_one.trans_le (hnorm z)) _

private theorem cutoff_mul_bound {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ (p / 2) * k)
    {x G : ℂ} (hG : ‖x‖ ^ (p / 2) ≤ G.re) {t : ℝ} (ht : 1 ≤ t) :
    ‖x * ((1 + G / (t : ℂ)) ^ k)⁻¹‖ ≤ t ^ k := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  let T := G / (t : ℂ)
  have hT : 0 ≤ T.re := by
    dsimp [T]
    rw [Complex.div_ofReal_re]
    exact div_nonneg ((Real.rpow_nonneg (norm_nonneg _) _).trans hG) ht₀.le
  have hTn : 1 ≤ ‖1 + T‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp [hT]
  have hA : 1 ≤ t * ‖1 + T‖ := one_le_mul_of_one_le_of_one_le ht hTn
  have hcomp : ‖x‖ ^ (p / 2) ≤ t * ‖1 + T‖ := by
    apply hG.trans
    have hB : T.re ≤ ‖1 + T‖ := by
      apply le_trans _ (Complex.re_le_norm _)
      simp
    rw [mul_comm]
    exact (div_le_iff₀ ht₀).mp (by simpa only [T, Complex.div_ofReal_re] using hB)
  have hB : ‖x‖ ≤ (t * ‖1 + T‖) ^ k := by
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · exact hx.trans (one_le_pow₀ hA)
    · calc
        ‖x‖ = ‖x‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ‖x‖ ^ ((p / 2) * k) := Real.rpow_le_rpow_of_exponent_le hx.le hk
        _ = (‖x‖ ^ (p / 2)) ^ k := Real.rpow_mul_natCast (norm_nonneg _) _ _
        _ ≤ (t * ‖1 + T‖) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hcomp _
  rw [norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv, div_le_iff₀]
  · rw [← mul_pow]
    exact hB
  · exact pow_pos (zero_lt_one.trans_le hTn) _

private theorem cutoff_factor_bound {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 1 ≤ (p / 2) * k)
    {x T : ℂ} (hT : ‖x‖ ^ (p / 2) ≤ T.re) :
    ‖x * ((1 + T) ^ k)⁻¹‖ ≤ 1 := by
  simpa only [Complex.ofReal_one, div_one, one_pow] using
    cutoff_mul_bound hp hk hT (t := 1) le_rfl

private theorem exists_integrable_trace_of_majorant {p : ℝ} (hp : 0 < p) {f G : DiskFunction}
    (hf : DiskAnalytic f) (hG : G ∈ Hardy 2)
    (hRe : ∀ z, ‖f z‖ ^ (p / 2) ≤ (G z).re) {g : Lp ℂ 2 circleMeasure}
    (hg : RadialTrace G g) :
    ∃ b : ℂ → ℂ, AEStronglyMeasurable b circleMeasure ∧ RadialTrace f b := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / p)
  have hk' : 1 ≤ (p / 2) * (k : ℝ) := by
    have hh := (div_le_iff₀ hp).1 hk
    nlinarith
  have hGRe (z : UnitDisk) : 0 ≤ (G z).re := (Real.rpow_nonneg (norm_nonneg _) _).trans (hRe z)
  let c : DiskFunction := fun z ↦ ((1 + G z) ^ k)⁻¹
  have hc : DiskAnalytic c := by
    simpa only [Complex.ofReal_one, div_one] using
      (analytic_cutoff_pow hG.1 hGRe (c := 1) one_pos k).1
  let F := f * c
  have hF : F ∈ Hardy 2 := analytic_of_bounded (by norm_num) (analytic_mul_disk hf hc)
    (fun z ↦ cutoff_factor_bound hp hk' (hRe z))
  obtain ⟨b, hb⟩ := hardy_two_poisson hF
  let B : ℂ → ℂ := fun a ↦ b a * (1 + g a) ^ k
  refine ⟨B, (Lp.aestronglyMeasurable b).mul
    ((aestronglyMeasurable_const.add (Lp.aestronglyMeasurable g)).pow k), ?_⟩
  filter_upwards [hardy_two_ae_boundary hb, hg, ae_circleMeasure_sphere] with a ha hga hs
  apply (ha.mul ((tendsto_const_nhds.add hga).pow k)).congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  let w : UnitDisk := ⟨_, radialPoint_mem hr hs⟩
  change extendByZero F ((r : ℂ) * a) * (1 + extendByZero G ((r : ℂ) * a)) ^ k =
    extendByZero f ((r : ℂ) * a)
  rw [extendByZero_eq (f := F) w.property, extendByZero_eq (f := G) w.property,
    extendByZero_eq (f := f) w.property]
  change (f w * ((1 + G w) ^ k)⁻¹) * (1 + G w) ^ k = f w
  have hpos : 0 < (1 + G w).re := by simp only [Complex.add_re, Complex.one_re]; linarith [hGRe w]
  have hn : (1 + G w) ^ k ≠ 0 := pow_ne_zero _ fun hz ↦ by simp [hz] at hpos
  rw [mul_assoc, inv_mul_cancel₀ hn, mul_one]

private theorem integral_fatou_le {F : ℝ → ℂ → ℝ} {b : ℂ → ℝ} {C : ℝ}
    (hb : Integrable b circleMeasure) (hb₀ : 0 ≤ᵐ[circleMeasure] b) (hC : 0 ≤ C)
    (hF : ∀ᶠ r in 𝓝[<] (1 : ℝ), Integrable (F r) circleMeasure ∧ 0 ≤ᵐ[circleMeasure] F r ∧
      (∫ z, F r z ∂circleMeasure) ≤ C)
    (hlim : ∀ᵐ z ∂circleMeasure, Tendsto (fun r ↦ F r z) (𝓝[<] (1 : ℝ)) (𝓝 (b z))) :
    (∫ z, b z ∂circleMeasure) ≤ C := by
  classical
  let U (r : ℝ) (z : ℂ) := if Integrable (F r) circleMeasure then ENNReal.ofReal (F r z) else 0
  have hUm (r : ℝ) : AEMeasurable (U r) circleMeasure := by
    by_cases hi : Integrable (F r) circleMeasure
    · simpa [U, hi] using hi.aemeasurable.ennreal_ofReal
    · simp [U, hi]
  have hUlim : ∀ᵐ z ∂circleMeasure, Tendsto (fun r ↦ U r z) (𝓝[<] (1 : ℝ))
      (𝓝 (ENNReal.ofReal (b z))) := by
    filter_upwards [hlim] with z hz
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz).congr'
    filter_upwards [hF] with r hr
    simp [U, hr.1]
  have hUi : ∀ᶠ r in 𝓝[<] (1 : ℝ), (∫⁻ z, U r z ∂circleMeasure) ≤ ENNReal.ofReal C := by
    filter_upwards [hF] with r hr
    simpa [U, hr.1, ← ofReal_integral_eq_lintegral_ofReal hr.1 hr.2.1] using
      ENNReal.ofReal_le_ofReal hr.2.2
  apply (ENNReal.ofReal_le_ofReal_iff hC).1
  rw [ofReal_integral_eq_lintegral_ofReal hb hb₀]
  calc
    _ = ∫⁻ z, Filter.liminf (fun r ↦ U r z) (𝓝[<] (1 : ℝ)) ∂circleMeasure :=
      lintegral_congr_ae (hUlim.mono fun _ hz ↦ hz.liminf_eq.symm)
    _ ≤ Filter.liminf (fun r ↦ ∫⁻ z, U r z ∂circleMeasure) (𝓝[<] (1 : ℝ)) :=
      lintegral_liminf_le' hUm
    _ ≤ ENNReal.ofReal C := by simpa only [liminf_const] using liminf_le_liminf hUi


private theorem hardy_trace_mean {p : ℝ} (hp : 0 < p) {f : DiskFunction}
    (hf : f ∈ Hardy p) {b : ℂ → ℂ} (hbm : AEStronglyMeasurable b circleMeasure)
    (hb : RadialTrace f b) :
    Integrable (fun z ↦ ‖b z‖ ^ p) circleMeasure ∧
    IsLUB (radialMean p f '' Ioo 0 1) (∫ z, ‖b z‖ ^ p ∂circleMeasure) := by
  rcases hf with ⟨ha, C, hC⟩
  obtain ⟨G, hG, hRe, _⟩ := hardy_majorant hp ha hC
  obtain ⟨g, hg⟩ := hardy_two_poisson hG
  let m : ℂ → ℝ := fun a ↦ ‖g a‖ ^ (2 : ℕ)
  let V (r : ℝ) (a : ℂ) := poissonReal m ((r : ℂ) * a)
  let U (r : ℝ) (a : ℂ) := ‖extendByZero f ((r : ℂ) * a)‖ ^ p
  let u : ℂ → ℝ := fun a ↦ ‖b a‖ ^ p
  have hm : Integrable m circleMeasure := by
    exact (Lp.memLp g).integrable_norm_pow (p := 2) (by norm_num)
  have hV r (hr : r ∈ Ioo (0 : ℝ) 1) := poissonReal_radial_integral hm hr
  have hVlim : ∀ᵐ a ∂circleMeasure, Tendsto (fun r ↦ V r a) (𝓝[<] (1 : ℝ)) (𝓝 (m a)) :=
    ae_poissonReal_radial hm
  have hUlim : ∀ᵐ a ∂circleMeasure, Tendsto (fun r ↦ U r a) (𝓝[<] (1 : ℝ)) (𝓝 (u a)) := by
    filter_upwards [hb] with a h
    exact h.norm.rpow_const (Or.inr hp.le)
  have hle (a : ℂ) (hs : a ∈ sphere 0 1) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      U r a ≤ V r a := by
    let w : UnitDisk := ⟨_, radialPoint_mem hr hs⟩
    calc
      U r a = (‖f w‖ ^ (p / 2)) ^ 2 := by
        dsimp only [U]
        rw [extendByZero_eq w.property, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
        ring_nf
      _ ≤ ‖G w‖ ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _)
        ((hRe w).trans (Complex.re_le_norm _)) 2
      _ ≤ V r a := by
        rw [hg]
        exact poissonComplex_norm_sq_le (Lp.memLp g) w.property
  have hum : ∀ᵐ a ∂circleMeasure, u a ≤ m a := by
    filter_upwards [hUlim, hVlim, ae_circleMeasure_sphere] with a h₁ h₂ hs
    apply le_of_tendsto_of_tendsto h₁ h₂
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact hle a hs r hr
  have hu₀ : ∀ a, 0 ≤ u a := fun a ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hu : Integrable u circleMeasure := by
    apply hm.mono' ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hbm.norm)
    exact hum.mono fun a h ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (hu₀ a)]
  refine ⟨hu, ⟨?_, ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hset : Ioo s 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hs.2
    have hM : 0 ≤ (∫ a, m a ∂circleMeasure) - radialMean p f s := by
      rw [← (hV s hs).2, radialMean_eq_integral hp.le ha]
      exact sub_nonneg.mpr (integral_mono_ae (radialMean_integrable hp.le ha hs) (hV s hs).1
        (ae_circleMeasure_sphere.mono fun a h ↦ hle a h s hs))
    have hh : (∫ a, (m - u) a ∂circleMeasure) ≤ (∫ a, m a ∂circleMeasure) - radialMean p f s := by
      apply integral_fatou_le (hm.sub hu) (hum.mono fun a h ↦ sub_nonneg.mpr h) hM
      · filter_upwards [hset] with r hr
        have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hr.1, hr.2⟩
        have hui := radialMean_integrable hp.le ha hr'
        refine ⟨(hV r hr').1.sub hui,
          ae_circleMeasure_sphere.mono fun a h ↦ sub_nonneg.mpr (hle a h r hr'), ?_⟩
        change (∫ a, V r a - U r a ∂circleMeasure) ≤ _
        rw [integral_sub (hV r hr').1 hui, (hV r hr').2, ← radialMean_eq_integral hp.le ha]
        exact sub_le_sub_left (radialMean_mono hp ha hs hr' hr.1.le) _
      · exact (hVlim.and hUlim).mono fun _ hh ↦ hh.1.sub hh.2
    change (∫ a, m a - u a ∂circleMeasure) ≤ _ at hh
    rw [integral_sub hm hu] at hh
    linarith
  · intro B hB
    have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hB₀ : 0 ≤ B := by
      apply le_trans _ (hB ⟨_, hs, rfl⟩)
      rw [radialMean_eq_integral hp.le ha]
      exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    apply integral_fatou_le hu (.of_forall hu₀) hB₀ _ hUlim
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    refine ⟨radialMean_integrable hp.le ha hr, .of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _, ?_⟩
    rw [← radialMean_eq_integral hp.le ha]
    exact hB ⟨_, hr, rfl⟩

private theorem exists_hardy_trace {p : ℝ} (hp : 0 < p) {f : DiskFunction} (hf : f ∈ Hardy p) :
    ∃ b : ℂ → ℂ, AEStronglyMeasurable b circleMeasure ∧ RadialTrace f b ∧
      Integrable (fun a ↦ ‖b a‖ ^ p) circleMeasure := by
  obtain ⟨ha, C, hC⟩ := hf
  obtain ⟨G, hG, hRe, _⟩ := hardy_majorant hp ha hC
  obtain ⟨g, hg⟩ := hardy_two_poisson hG
  obtain ⟨b, hbm, hb⟩ := exists_integrable_trace_of_majorant hp ha hG hRe (hardy_two_ae_boundary hg)
  exact ⟨b, hbm, hb, (hardy_trace_mean hp ⟨ha, C, hC⟩ hbm hb).1⟩

private theorem hardyTrace_mean_le {p : ℝ} (hp : 0 < p) {f : DiskFunction} (hf : f ∈ Hardy p)
    {b : ℂ → ℂ} (hbm : AEStronglyMeasurable b circleMeasure) (hb : RadialTrace f b)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radialMean p f r ≤ ∫ a, ‖b a‖ ^ p ∂circleMeasure :=
  (hardy_trace_mean hp hf hbm hb).2.1 ⟨r, hr, rfl⟩

private theorem radialMean_mul_le_on_radius {p : ℝ} (hp : 0 ≤ p) {f h : DiskFunction}
    (ha : DiskAnalytic f) (hh : DiskAnalytic h) {B r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hB : ∀ z : UnitDisk, ‖(z : ℂ)‖ = r → ‖h z‖ ≤ B) :
    radialMean p (f * h) r ≤ B ^ p * radialMean p f r := by
  rw [radialMean_eq_integral hp (analytic_mul_disk ha hh)]
  have hi := radialMean_integrable hp ha hr
  have he := integral_mono_ae (radialMean_integrable hp (analytic_mul_disk ha hh) hr) (hi.const_mul (B ^ p)) (by
    filter_upwards [ae_circleMeasure_sphere] with a has
    have ha₁ : ‖a‖ = 1 := by simpa using has
    have hm := radialPoint_mem hr has
    let z : UnitDisk := ⟨_, hm⟩
    have hz : ‖(z : ℂ)‖ = r := by
      change ‖(r : ℂ) * a‖ = r
      simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg hr.1.le, ha₁]
    simp only [extendByZero_eq hm, Pi.mul_apply, norm_mul]
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm (B ^ p)]
    apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hB z hz) hp)
    exact Real.rpow_nonneg (norm_nonneg _) _)
  rwa [integral_const_mul, ← radialMean_eq_integral hp ha] at he

private theorem radialMean_mul_le {p : ℝ} (hp : 0 ≤ p) {f h : DiskFunction}
    (ha : DiskAnalytic f) (hh : DiskAnalytic h) {B : ℝ} (hB : ∀ z, ‖h z‖ ≤ B)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radialMean p (f * h) r ≤ B ^ p * radialMean p f r :=
  radialMean_mul_le_on_radius hp ha hh hr fun z _ ↦ hB z

private theorem hardy_mul_bounded {p : ℝ} (hp : 0 < p) {f h : DiskFunction}
    (hf : f ∈ Hardy p) (hh : DiskAnalytic h) {B : ℝ} (hB : ∀ z, ‖h z‖ ≤ B) :
    f * h ∈ Hardy p := by
  obtain ⟨ha, C, hC⟩ := hf
  have hfa := analytic_mul_disk ha hh
  refine ⟨hfa, B ^ p * C, fun r hr ↦ ?_⟩
  exact (radialMean_mul_le hp.le ha hh hB hr).trans
    (mul_le_mul_of_nonneg_left (hC r hr) (Real.rpow_nonneg
      ((norm_nonneg _).trans (hB ⟨0, mem_ball_self zero_lt_one⟩)) _))

set_option maxHeartbeats 600000 in
private theorem hardyBounded_approx {p : ℝ} (hp : 0 < p) {f : DiskFunction} (hf : f ∈ Hardy p) :
    ∀ ε > (0 : ℝ), ∃ c : DiskFunction, DiskAnalytic c ∧ (∀ z, ‖c z‖ ≤ 1) ∧
      (∃ B : ℝ, ∀ z, ‖(f * c) z‖ ≤ B) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, radialMean p (f - f * c) r < ε := by
  obtain ⟨b, hbm, hb, hbi⟩ := exists_hardy_trace hp hf
  obtain ⟨ha, C, hC⟩ := hf
  obtain ⟨G, hG, hRe, _⟩ := hardy_majorant hp ha hC
  obtain ⟨g, hg⟩ := hardy_two_poisson hG
  have hgt := hardy_two_ae_boundary hg
  have hGRe (z : UnitDisk) : 0 ≤ (G z).re := (Real.rpow_nonneg (norm_nonneg _) _).trans (hRe z)
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / p)
  have hk' : 1 ≤ (p / 2) * (k : ℝ) := by nlinarith [(div_le_iff₀ hp).1 hk]
  let N (n : ℕ) : ℝ := (n : ℝ) + 1
  have hN (n : ℕ) : 0 < N n := by positivity
  let c (n : ℕ) : DiskFunction := fun z ↦ ((1 + G z / (N n : ℂ)) ^ k)⁻¹
  have hc n := analytic_cutoff_pow hG.1 hGRe (hN n) k
  let d (n : ℕ) : ℂ → ℂ := fun a ↦ ((1 + g a / (N n : ℂ)) ^ k)⁻¹
  have hd (n : ℕ) : RadialTrace (c n) (d n) := by
    filter_upwards [hgt, ae_circleMeasure_sphere] with a hg hs
    have hgre : 0 ≤ (g a).re := by
      apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hg)
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      rw [Function.comp_apply, extendByZero_eq (radialPoint_mem hr hs)]
      exact hGRe _
    have hn : (1 + g a / (N n : ℂ)) ^ k ≠ 0 := by
      apply pow_ne_zero
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      linarith [div_nonneg hgre (hN n).le]
    have hlim := ((tendsto_const_nhds.add (hg.div_const (N n : ℂ))).pow k).inv₀ hn
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    rw [extendByZero_eq (radialPoint_mem hr hs), extendByZero_eq (radialPoint_mem hr hs)]
  have hdm (n : ℕ) : AEStronglyMeasurable (d n) circleMeasure :=
    by
      have hm : AEStronglyMeasurable (fun a ↦ g a * ((N n : ℂ))⁻¹) circleMeasure :=
        (Lp.aestronglyMeasurable g).mul aestronglyMeasurable_const
      have hA : AEStronglyMeasurable (fun a ↦ (1 : ℂ) + g a * ((N n : ℂ))⁻¹) circleMeasure :=
        aestronglyMeasurable_const.add hm
      have h : AEStronglyMeasurable (fun a ↦ (1 + g a / (N n : ℂ)) ^ k) circleMeasure := by
        have hpow : Continuous (fun z : ℂ ↦ z ^ k) := continuous_id.pow k
        simpa only [Function.comp_def, div_eq_mul_inv] using hpow.comp_aestronglyMeasurable hA
      exact (measurable_inv.comp_aemeasurable h.aemeasurable).aestronglyMeasurable
  let F (n : ℕ) (a : ℂ) : ℝ := ‖b a - b a * d n a‖ ^ p
  have hFn (n : ℕ) : ∀ᵐ a ∂circleMeasure, ‖F n a‖ ≤ 2 ^ p * ‖b a‖ ^ p := by
    filter_upwards [radialTrace_norm_le (hd n) (hc n).2] with a ha
    have hi : ‖1 - d n a‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [norm_one]
      linarith
    dsimp only [F]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← mul_one_sub, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm (2 ^ p)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hi hp.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hNl : Tendsto N atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hFin (a : ℂ) : Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ ((N n : ℂ))⁻¹) atTop (𝓝 0) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hNl)
      simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_inv] using h
    have hv : Tendsto (fun n ↦ g a / (N n : ℂ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv (a := g a)
    have hpow : Tendsto (fun n ↦ (1 + g a / (N n : ℂ)) ^ k) atTop (𝓝 1) := by
      simpa only [add_zero, one_pow] using (tendsto_const_nhds.add hv (a := (1 : ℂ))).pow k
    have hdi : Tendsto (fun n ↦ d n a) atTop (𝓝 1) := by
      simpa only [inv_one] using hpow.inv₀ one_ne_zero
    have ht : Tendsto (fun n ↦ b a - b a * d n a) atTop (𝓝 (b a - b a * 1)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hdi)
    have h := ht.norm.rpow_const (Or.inr hp.le)
    simpa only [mul_one, sub_self, norm_zero, Real.zero_rpow hp.ne'] using h
  have hFmean : Tendsto (fun n ↦ ∫ a, F n a ∂circleMeasure) atTop (𝓝 0) := by
    have hFm (n : ℕ) : AEStronglyMeasurable (F n) circleMeasure :=
      (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
        (hbm.sub (hbm.mul (hdm n))).norm
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _
      hFm (hbi.const_mul (2 ^ p)) hFn (.of_forall hFin)
  intro ε hε
  obtain ⟨n, hn⟩ := (hFmean.eventually (gt_mem_nhds hε)).exists
  refine ⟨c n, (hc n).1, (hc n).2, ?_, ?_⟩
  · exact ⟨(N n) ^ k, fun z ↦ cutoff_mul_bound hp hk' (hRe z)
      (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  · intro r hr
    have hdiff : f - f * c n ∈ Hardy p := by
      rw [← mul_one_sub]
      apply hardy_mul_bounded hp (show f ∈ Hardy p from ⟨ha, C, hC⟩)
      · exact AnalyticOnNhd.congr isOpen_ball
          ((analyticOnNhd_const (v := (1 : ℂ))).sub (hc n).1)
          (fun _ hz ↦ by simp [extendByZero_eq hz, c])
      · intro z
        change ‖1 - c n z‖ ≤ (2 : ℝ)
        apply (norm_sub_le _ _).trans
        rw [norm_one]
        linarith [(hc n).2 z]
    exact (hardyTrace_mean_le hp hdiff (hbm.sub (hbm.mul (hdm n)))
      (radialTrace_sub hb (radialTrace_mul hb (hd n))) hr).trans_lt hn


private theorem analytic_const_disk (c : ℂ) : DiskAnalytic (fun _ ↦ c) :=
  analytic_extendByZero_restrict analyticOnNhd_const

private theorem analytic_power_disk (n : ℕ) : DiskAnalytic (fun z ↦ (z : ℂ) ^ n) :=
  analytic_extendByZero_restrict (analyticOnNhd_id.pow n)

private theorem analytic_sum_disk {ι : Type*} (s : Finset ι) (f : ι → DiskFunction)
    (hf : ∀ i ∈ s, DiskAnalytic (f i)) : DiskAnalytic (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact analytic_const_disk 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact AnalyticOnNhd.congr isOpen_ball
      ((hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
      (fun _ hz ↦ by simp [extendByZero_eq hz])

private noncomputable def dilate (h : DiskFunction) (r : ℝ) : DiskFunction :=
  fun z ↦ extendByZero h ((r : ℂ) * z)

private theorem dilate_analytic {h : DiskFunction} (hh : DiskAnalytic h)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : DiskAnalytic (dilate h r) :=
  analytic_extendByZero_restrict
    ((radial_scale_analytic hh hr).mono ball_subset_closedBall)

private theorem dilate_bound {h : DiskFunction} {B r : ℝ} (hB : ∀ z, ‖h z‖ ≤ B)
    (hr : r ∈ Ioo (0 : ℝ) 1) (z : UnitDisk) : ‖dilate h r z‖ ≤ B := by
  have hz : ‖(z : ℂ)‖ < 1 := by simpa [UnitDisk, mem_ball_zero_iff] using z.property
  have hw : (r : ℂ) * (z : ℂ) ∈ UnitDisk := by
    change (r : ℂ) * (z : ℂ) ∈ ball 0 1
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_right hr.1.le hz.le).trans_lt hr.2
  rw [dilate, extendByZero_eq hw]
  exact hB _

private theorem shift_power_mem {M : Submodule ℂ DiskFunction}
    (hMs : ∀ f ∈ M, shift f ∈ M) {f : DiskFunction} (hf : f ∈ M) (n : ℕ) :
    (fun z : UnitDisk ↦ (z : ℂ) ^ n * f z) ∈ M := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    convert hMs _ ih using 1
    ext z
    simp [shift, pow_succ', mul_assoc]

private theorem dilate_multiplier_mem {p : ℝ} (hp : 0 < p)
    {M : Submodule ℂ DiskFunction} (hMc : HardyClosed p M)
    (hMs : ∀ f ∈ M, shift f ∈ M) {f h : DiskFunction} (hf : f ∈ M) (hfH : f ∈ Hardy p)
    (hh : DiskAnalytic h) {B r : ℝ} (hB : ∀ z, ‖h z‖ ≤ B)
    (hr : r ∈ Ioo (0 : ℝ) 1) : f * dilate h r ∈ M := by
  let R : ℝ≥0 := ⟨(r + 2) / 3, by linarith [hr.1]⟩
  let R' : ℝ≥0 := ⟨(2 * r + 1) / 3, by linarith [hr.1]⟩
  have hR : (R : ℝ) < 1 := by change (r + 2) / 3 < 1; linarith [hr.2]
  have hR₀ : 0 < R := by change 0 < (r + 2) / 3; linarith [hr.1]
  have hR' : (R' : ℝ≥0∞) < (R : ℝ≥0∞) := by
    rw [ENNReal.coe_lt_coe]
    change (2 * r + 1) / 3 < (r + 2) / 3
    linarith [hr.2]
  have hrr' : r < (R' : ℝ) := by change r < (2 * r + 1) / 3; linarith [hr.2]
  have hs := (hh.differentiableOn.mono (closedBall_subset_ball hR)).hasFPowerSeriesOnBall hR₀
  obtain ⟨a, ha, C, hC, hgeom⟩ := hs.uniform_geometric_approx hR'
  let P := cauchyPowerSeries (extendByZero h) 0 R
  let coef (k : ℕ) : ℂ := (r : ℂ) ^ k * P k (fun _ ↦ 1)
  let Q (n : ℕ) : DiskFunction := ∑ k ∈ Finset.range n, fun z ↦ coef k * (z : ℂ) ^ k
  have hQ (n : ℕ) : DiskAnalytic (Q n) :=
    analytic_sum_disk _ _ fun k _ ↦ analytic_mul_disk (analytic_const_disk _) (analytic_power_disk k)
  have hQapprox (n : ℕ) (z : UnitDisk) : ‖dilate h r z - Q n z‖ ≤ C * a ^ n := by
    have hz : (r : ℂ) * (z : ℂ) ∈ ball 0 (R' : ℝ) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le]
      apply lt_of_le_of_lt _ hrr'
      exact mul_le_of_le_one_right hr.1.le (mem_ball_zero_iff.mp z.property).le
    have he : Q n z = P.partialSum n ((r : ℂ) * z) := by
      simp only [Q, FormalMultilinearSeries.partialSum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      have hm := (P k).map_smul_univ (fun _ ↦ (r : ℂ) * z) (fun _ ↦ (1 : ℂ))
      simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        mul_pow] at hm
      rw [hm]
      dsimp [coef]
      ring
    rw [he, dilate]
    simpa only [zero_add] using hgeom _ hz n
  apply hMc _ (hardy_mul_bounded hp hfH (dilate_analytic hh hr) (dilate_bound hB hr))
  intro ε hε
  obtain ⟨hfA, K, hK⟩ := hfH
  have ht : Tendsto (fun n : ℕ ↦ (C * a ^ n) ^ p * K) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one ha.1.le ha.2)
      (a := C)).rpow_const (Or.inr hp.le)
    simpa [Real.zero_rpow hp.ne'] using h.mul_const K
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨f * Q n, ?_, fun s hs ↦ ?_⟩
  · have he : f * Q n = ∑ k ∈ Finset.range n,
        coef k • (fun z : UnitDisk ↦ (z : ℂ) ^ k * f z) := by
      ext z
      simp only [Q, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [he]
    exact M.sum_mem fun k _ ↦ M.smul_mem _ (shift_power_mem hMs hf k)
  · rw [← mul_sub]
    exact ((radialMean_mul_le hp.le hfA (analytic_sub_disk (dilate_analytic hh hr) (hQ n))
      (hQapprox n) hs).trans (mul_le_mul_of_nonneg_left (hK s hs)
      (Real.rpow_nonneg (mul_nonneg hC.le (pow_nonneg ha.1.le _)) _))).trans_lt hn

private theorem radialTrace_dilate {h : DiskFunction} (hh : DiskAnalytic h)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    RadialTrace (dilate h r) (fun a ↦ extendByZero h ((r : ℂ) * a)) := by
  filter_upwards [ae_circleMeasure_sphere] with a ha
  have hc : ContinuousAt (fun s : ℝ ↦ extendByZero h ((r : ℂ) * ((s : ℂ) * a))) 1 := by
    change ContinuousAt (extendByZero h ∘ fun s : ℝ ↦ (r : ℂ) * ((s : ℂ) * a)) 1
    apply ContinuousAt.comp
    · simpa using (hh _ (radialPoint_mem hr ha)).continuousAt
    · fun_prop
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  simp only [Complex.ofReal_one, one_mul] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
  rw [extendByZero_eq (radialPoint_mem hs ha)]
  rfl

private theorem bounded_multiplier_mem {p : ℝ} (hp : 0 < p)
    {M : Submodule ℂ DiskFunction} (hMH : (M : Set DiskFunction) ⊆ Hardy p)
    (hMc : HardyClosed p M) (hMs : ∀ f ∈ M, shift f ∈ M)
    {f h : DiskFunction} (hf : f ∈ M) (hh : DiskAnalytic h)
    {B : ℝ} (hB : ∀ z, ‖h z‖ ≤ B) : f * h ∈ M := by
  have hfH : f ∈ Hardy p := hMH hf
  obtain ⟨b, hbm, hb, hbi⟩ := exists_hardy_trace hp hfH
  obtain ⟨d, hdm, hd, _⟩ := exists_hardy_trace (p := 2) (by norm_num)
    (analytic_of_bounded (by norm_num) hh hB)
  have hdb := radialTrace_norm_le hd hB
  have hB₀ := (norm_nonneg _).trans (hB ⟨0, mem_ball_self zero_lt_one⟩)
  let D (r : ℝ) (a : ℂ) := extendByZero h ((r : ℂ) * a)
  let U (r : ℝ) (a : ℂ) := ‖b a * (d a - D r a)‖ ^ p
  have hDm (r : ℝ) : AEStronglyMeasurable (D r) circleMeasure :=
    ((measurable_extendByZero hh).comp (by fun_prop)).aestronglyMeasurable
  have hUm (r : ℝ) : AEStronglyMeasurable (U r) circleMeasure :=
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
      (hbm.mul (hdm.sub (hDm r))).norm
  have hl : Tendsto (fun r ↦ ∫ a, U r a ∂circleMeasure) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    rw [← integral_zero (μ := circleMeasure) (α := ℂ) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun a ↦ (2 * B) ^ p * ‖b a‖ ^ p)
      (.of_forall hUm) _ (hbi.const_mul _) _
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      filter_upwards [hdb, ae_circleMeasure_sphere] with a ha hs
      have hD : ‖D r a‖ ≤ B := by
        dsimp [D]
        rw [extendByZero_eq (radialPoint_mem hr hs)]
        exact hB _
      have hsub : ‖d a - D r a‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith)
      dsimp only [U]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm ((2 * B) ^ p)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hsub hp.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    · filter_upwards [hd] with a ha
      have ht := (tendsto_const_nhds.mul (tendsto_const_nhds.sub ha (a := d a))
        (a := b a)).norm.rpow_const (Or.inr hp.le)
      simpa [U, D, Real.zero_rpow hp.ne'] using ht
  apply hMc _ (hardy_mul_bounded hp hfH hh hB)
  intro ε hε
  have hrI : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (zero_lt_one' ℝ)
  obtain ⟨r, hr, hεr⟩ := (hrI.and (hl.eventually (gt_mem_nhds hε))).exists
  refine ⟨f * dilate h r, dilate_multiplier_mem hp hMc hMs hf hfH hh hB hr, fun s hs ↦ ?_⟩
  rw [← mul_sub]
  have hdiff : f * (h - dilate h r) ∈ Hardy p :=
    hardy_mul_bounded hp hfH (analytic_sub_disk hh (dilate_analytic hh hr)) (B := 2 * B)
      (fun z ↦ (norm_sub_le _ _).trans (by have := hB z; have := dilate_bound hB hr z; linarith))
  have hm := hbm.mul (hdm.sub (hDm r))
  have ht := radialTrace_mul hb (radialTrace_sub hd (radialTrace_dilate hh hr))
  exact (hardyTrace_mean_le hp hdiff hm ht hs).trans_lt hεr


private noncomputable abbrev CircleL2 := Lp ℂ 2 circleMeasure

private theorem poissonTest_memLp (w : UnitDisk) :
    MemLp (fun z ↦ (poissonKernel 0 (w : ℂ) z : ℂ)) 2 circleMeasure :=
  memLp_of_continuousOn_sphere
    (Complex.continuous_ofReal.measurable.comp (measurable_poissonKernel w)).aestronglyMeasurable
    (Complex.continuous_ofReal.comp_continuousOn (by simpa using poissonKernel_continuousOn w.property))

private noncomputable def poissonTest (w : UnitDisk) : CircleL2 :=
  (poissonTest_memLp w).toLp _

private noncomputable def hardyEval : CircleL2 →ₗ[ℂ] DiskFunction where
  toFun g w := innerSL ℂ (poissonTest w) g
  map_add' g h := by ext w; exact (innerSL ℂ (poissonTest w)).map_add g h
  map_smul' c g := by ext w; exact (innerSL ℂ (poissonTest w)).map_smul c g

private theorem hardyEval_eq (g : CircleL2) (w : UnitDisk) :
    hardyEval g w = poissonComplex g w := by
  change inner ℂ (poissonTest w) g = _
  rw [L2.inner_def, poissonComplex]
  apply integral_congr_ae
  filter_upwards [(poissonTest_memLp w).coeFn_toLp] with z hz
  rw [show poissonTest w z = (poissonKernel 0 (w : ℂ) z : ℂ) from hz]
  simp [RCLike.real_smul_eq_coe_mul, mul_comm]

private theorem hardyEval_trace (g : CircleL2) : RadialTrace (hardyEval g) g :=
  hardy_two_ae_boundary (hardyEval_eq g)

private theorem hardyEval_of_trace {g : CircleL2} {f : DiskFunction} (hf : f ∈ Hardy 2)
    (hg : RadialTrace f g) : hardyEval g = f := by
  obtain ⟨b, hb⟩ := hardy_two_poisson hf
  have he : b = g := Lp.ext (radialTrace_unique (hardy_two_ae_boundary hb) hg)
  subst g
  funext w
  exact (hardyEval_eq b w).trans (hb w).symm

private theorem hardyEval_injective : Function.Injective hardyEval := by
  intro g h he
  apply Lp.ext
  apply radialTrace_unique (hardyEval_trace g)
  rw [he]
  exact hardyEval_trace h

private theorem poissonKernel_le_uniform {R : ℝ} (hR : R < 1) {w z : ℂ}
    (hw : ‖w‖ ≤ R) (hz : z ∈ sphere 0 1) :
    ‖poissonKernel 0 w z‖ ≤ ((1 - R) ^ 2)⁻¹ := by
  have hw' : w ∈ ball 0 1 := mem_ball_zero_iff.mpr (hw.trans_lt hR)
  have hza : ‖z‖ = 1 := by simpa using hz
  have hdist : 1 - R ≤ ‖z - w‖ := by
    have ht : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
    linarith
  rw [Real.norm_of_nonneg (poissonKernel_nonneg hw' hz),
    poissonKernel_def, sub_zero, sub_zero, hza, one_pow, ← one_div]
  exact (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg ‖w‖)) (sq_nonneg _)).trans
    (one_div_le_one_div_of_le (sq_pos_of_pos (sub_pos.mpr hR))
      (pow_le_pow_left₀ (sub_nonneg.mpr hR.le) hdist _))

private theorem poissonTest_norm_le {R : ℝ} (hR : R < 1) (w : UnitDisk)
    (hw : ‖(w : ℂ)‖ ≤ R) : ‖poissonTest w‖ ≤ ((1 - R) ^ 2)⁻¹ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_complexLp]
  have hi := (Lp.memLp (poissonTest w)).integrable_norm_pow (p := 2) (by norm_num)
  have h := integral_mono_ae hi
    (integrable_const ((((1 - R) ^ (2 : ℕ))⁻¹) ^ (2 : ℕ))) (by
      filter_upwards [(poissonTest_memLp w).coeFn_toLp, ae_circleMeasure_sphere] with z hz hzs
      change ‖poissonTest w z‖ ^ 2 ≤ _
      rw [show poissonTest w z = (poissonKernel 0 (w : ℂ) z : ℂ) from hz, Complex.norm_real]
      exact pow_le_pow_left₀ (norm_nonneg _) (poissonKernel_le_uniform hR hw hzs) _)
  simpa using h

private noncomputable def hardyTwoSpace : Submodule ℂ CircleL2 where
  carrier := {g | DiskAnalytic (hardyEval g)}
  zero_mem' := by
    change DiskAnalytic (hardyEval 0)
    rw [map_zero]
    exact analytic_const_disk 0
  add_mem' := by
    intro g h hg hh
    change DiskAnalytic (hardyEval (g + h))
    rw [map_add]
    exact AnalyticOnNhd.congr isOpen_ball (hg.add hh) (fun _ hz ↦ by simp [extendByZero_eq hz])
  smul_mem' := by
    intro c g hg
    change DiskAnalytic (hardyEval (c • g))
    rw [map_smul]
    exact AnalyticOnNhd.congr isOpen_ball (hg.const_smul (c := c))
      (fun _ hz ↦ by simp [extendByZero_eq hz])

private theorem hardyTwo_mem_iff (g : CircleL2) :
    g ∈ hardyTwoSpace ↔ hardyEval g ∈ Hardy 2 := by
  constructor
  · intro hg
    exact ⟨hg, ‖g‖ ^ 2, fun _ hr ↦ radialMean_two_le hg (hardyEval_eq g) hr⟩
  · exact fun h ↦ h.1

private theorem hardyTwo_closed : IsClosed (hardyTwoSpace : Set CircleL2) := by
  rw [← closure_subset_iff_isClosed]
  intro g hg
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hg
  have hloc : TendstoLocallyUniformlyOn (fun n ↦ extendByZero (hardyEval (u n)))
      (extendByZero (hardyEval g)) atTop UnitDisk := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2
    intro K hK hcompact
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact .of_forall fun _ _ hz ↦ hz.elim
    obtain ⟨v, hv, hvmax⟩ := hcompact.exists_isMaxOn hne continuous_norm.continuousOn
    have hR : ‖v‖ < 1 := mem_ball_zero_iff.mp (hK hv)
    let B : ℝ := ((1 - ‖v‖) ^ 2)⁻¹
    have hB : 0 < B := inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr hR))
    have hdist := (Metric.tendsto_nhds.1 hlim) (ε / B) (div_pos hε hB)
    filter_upwards [hdist] with n hn z hz
    have hd := hK hz
    let w : UnitDisk := ⟨z, hd⟩
    rw [extendByZero_eq hd, extendByZero_eq hd, dist_eq_norm, ← Pi.sub_apply, ← map_sub]
    change ‖inner ℂ (poissonTest w) (g - u n)‖ < ε
    have hn' : ‖g - u n‖ < ε / B := by rwa [← dist_eq_norm, dist_comm]
    apply (norm_inner_le_norm _ _).trans_lt
    apply (mul_le_mul_of_nonneg_right (poissonTest_norm_le hR w (hvmax hz)) (norm_nonneg _)).trans_lt
    simpa only [mul_comm] using (lt_div_iff₀ hB).mp hn'
  change DiskAnalytic (hardyEval g)
  exact (hloc.differentiableOn (.of_forall fun n ↦ (show DiskAnalytic (hardyEval (u n)) from hu n).differentiableOn)
    isOpen_ball).analyticOnNhd isOpen_ball

private theorem hardyTwo_mean (g : CircleL2) (hg : g ∈ hardyTwoSpace) :
    IsLUB (radialMean 2 (hardyEval g) '' Ioo 0 1) (‖g‖ ^ 2) := by
  rw [norm_sq_complexLp]
  simpa only [Real.rpow_two] using
    (hardy_trace_mean (by norm_num) ((hardyTwo_mem_iff g).1 hg)
      (Lp.aestronglyMeasurable g) (hardyEval_trace g)).2

private noncomputable def hardyTwoPart (M : Submodule ℂ DiskFunction) : Submodule ℂ CircleL2 :=
  hardyTwoSpace ⊓ M.comap hardyEval

private noncomputable def hardyTwoClosure (M : Submodule ℂ DiskFunction) : Submodule ℂ CircleL2 :=
  (hardyTwoPart M).topologicalClosure

private theorem hardyTwoClosure_le (M : Submodule ℂ DiskFunction) :
    hardyTwoClosure M ≤ hardyTwoSpace :=
  (hardyTwoPart M).topologicalClosure_minimal inf_le_left hardyTwo_closed

private theorem hardyTwoClosure_nonzero {p : ℝ} (hp : 0 < p)
    {M : Submodule ℂ DiskFunction} (hMne : M ≠ ⊥) (hMH : (M : Set DiskFunction) ⊆ Hardy p)
    (hMc : HardyClosed p M) (hMs : ∀ f ∈ M, shift f ∈ M) : hardyTwoClosure M ≠ ⊥ := by
  intro hN
  apply hMne
  apply le_antisymm _ bot_le
  intro f hf
  have hfH := hMH hf
  have hzero : f = 0 := by
    have hbound : ∀ r ∈ Ioo (0 : ℝ) 1, radialMean p f r ≤ 0 := by
      intro r hr
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨c, hc, hcB, ⟨B, hB⟩, he⟩ := hardyBounded_approx hp hfH ε hε
      have hfc := bounded_multiplier_mem hp hMH hMc hMs hf hc hcB
      have hfcH : f * c ∈ Hardy 2 := analytic_of_bounded (by norm_num)
        (analytic_mul_disk hfH.1 hc) hB
      obtain ⟨g, hg⟩ := hardy_two_poisson hfcH
      have hfg : hardyEval g = f * c := hardyEval_of_trace hfcH (hardy_two_ae_boundary hg)
      have hgM : g ∈ hardyTwoPart M := ⟨(hardyTwo_mem_iff g).2 (hfg.symm ▸ hfcH), by
        change hardyEval g ∈ M
        rwa [hfg]⟩
      have hgN : g ∈ hardyTwoClosure M := (hardyTwoPart M).le_topologicalClosure hgM
      have hg0 : g = 0 := by simpa [hN] using hgN
      have hf0 : f * c = 0 := by rw [← hfg, hg0, map_zero]
      simpa [hf0] using (he r hr).le
    obtain ⟨G, hG, hGf, hGb⟩ := hardy_majorant hp hfH.1 hbound
    obtain ⟨g, hg⟩ := hardy_two_poisson hG
    have hGe : hardyEval g = G := hardyEval_of_trace hG (hardy_two_ae_boundary hg)
    have hnorm : ‖g‖ ^ 2 ≤ 0 := (hardyTwo_mean g ((hardyTwo_mem_iff g).2 (hGe.symm ▸ hG))).2
      (by rintro _ ⟨r, hr, rfl⟩; simpa [hGe] using hGb r hr)
    have hg0 : g = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg g])
    have hG0 : G = 0 := by rw [← hGe, hg0, map_zero]
    have hf0 : f = 0 := by
      funext z
      have hz := hGf z
      rw [hG0, Pi.zero_apply] at hz
      exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) (by linarith : p / 2 ≠ 0)).mp
        (le_antisymm hz (Real.rpow_nonneg (norm_nonneg _) _)))
    exact hf0
  simp [hzero]

private theorem memLp_mul_boundary {d : ℂ → ℂ} (hd : AEStronglyMeasurable d circleMeasure)
    {B : ℝ} (hB : ∀ᵐ a ∂circleMeasure, ‖d a‖ ≤ B) (g : CircleL2) :
    MemLp (fun a ↦ d a * g a) 2 circleMeasure := by
  apply ((Lp.memLp g).norm.const_mul B).mono' (hd.mul (Lp.aestronglyMeasurable g))
  filter_upwards [hB] with a ha
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

private noncomputable def boundaryMul {d : ℂ → ℂ} (hd : AEStronglyMeasurable d circleMeasure)
    {B : ℝ} (hB : ∀ᵐ a ∂circleMeasure, ‖d a‖ ≤ B) : CircleL2 →ₗ[ℂ] CircleL2 where
  toFun g := (memLp_mul_boundary hd hB g).toLp _
  map_add' g h := by
    apply Lp.ext
    filter_upwards [(memLp_mul_boundary hd hB (g + h)).coeFn_toLp,
      (memLp_mul_boundary hd hB g).coeFn_toLp, (memLp_mul_boundary hd hB h).coeFn_toLp,
      Lp.coeFn_add g h, Lp.coeFn_add ((memLp_mul_boundary hd hB g).toLp _)
        ((memLp_mul_boundary hd hB h).toLp _)] with a h₁ h₂ h₃ h₄ h₅
    change (memLp_mul_boundary hd hB (g + h)).toLp _ a = _
    rw [h₁, h₅]
    change d a * (g + h) a = (memLp_mul_boundary hd hB g).toLp _ a +
      (memLp_mul_boundary hd hB h).toLp _ a
    rw [h₂, h₃, h₄]
    exact mul_add _ _ _
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [(memLp_mul_boundary hd hB (c • g)).coeFn_toLp,
      (memLp_mul_boundary hd hB g).coeFn_toLp, Lp.coeFn_smul c g,
      Lp.coeFn_smul c ((memLp_mul_boundary hd hB g).toLp _)] with a h₁ h₂ h₃ h₄
    change (memLp_mul_boundary hd hB (c • g)).toLp _ a =
      (c • (memLp_mul_boundary hd hB g).toLp _) a
    rw [h₁, h₄]
    change d a * (c • g) a = c * (memLp_mul_boundary hd hB g).toLp _ a
    rw [h₂, h₃]
    change d a * (c * g a) = c * (d a * g a)
    exact mul_left_comm _ _ _

private theorem boundaryMul_coe {d : ℂ → ℂ} (hd : AEStronglyMeasurable d circleMeasure)
    {B : ℝ} (hB : ∀ᵐ a ∂circleMeasure, ‖d a‖ ≤ B) (g : CircleL2) :
    boundaryMul hd hB g =ᵐ[circleMeasure] d * g :=
  (memLp_mul_boundary hd hB g).coeFn_toLp

private theorem boundaryMul_norm_le {d : ℂ → ℂ} (hd : AEStronglyMeasurable d circleMeasure)
    {B : ℝ} (hB : ∀ᵐ a ∂circleMeasure, ‖d a‖ ≤ B) (g : CircleL2) :
    ‖boundaryMul hd hB g‖ ≤ B * ‖g‖ := by
  have hB₀ : 0 ≤ B := by
    obtain ⟨a, ha⟩ := hB.exists
    exact (norm_nonneg _).trans ha
  apply le_of_sq_le_sq _ (mul_nonneg hB₀ (norm_nonneg _))
  rw [mul_pow, norm_sq_complexLp, norm_sq_complexLp, ← integral_const_mul]
  apply integral_mono_ae
    ((Lp.memLp (boundaryMul hd hB g)).integrable_norm_pow (p := 2) (by norm_num))
    (((Lp.memLp g).integrable_norm_pow (p := 2) (by norm_num)).const_mul (B ^ 2))
  filter_upwards [boundaryMul_coe hd hB g, hB] with a ha hb
  rw [ha, Pi.mul_apply, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb _) (sq_nonneg _)

private theorem boundaryMul_isometry {d : ℂ → ℂ} (hd : AEStronglyMeasurable d circleMeasure)
    (hB : ∀ᵐ a ∂circleMeasure, ‖d a‖ = 1) (g : CircleL2) :
    ‖boundaryMul hd (hB.mono fun _ h ↦ h.le) g‖ = ‖g‖ := by
  apply le_antisymm
  · simpa only [one_mul] using boundaryMul_norm_le hd (hB.mono fun _ h ↦ h.le) g
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sq_complexLp, norm_sq_complexLp]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [boundaryMul_coe hd (hB.mono fun _ h ↦ h.le) g, hB] with a ha hb
    rw [ha, Pi.mul_apply, norm_mul, hb, one_mul]

private noncomputable def boundaryUnitMul {d : ℂ → ℂ} (hd : AEStronglyMeasurable d circleMeasure)
    (hB : ∀ᵐ a ∂circleMeasure, ‖d a‖ = 1) : CircleL2 →ₗᵢ[ℂ] CircleL2 where
  toLinearMap := boundaryMul hd (hB.mono fun _ h ↦ h.le)
  norm_map' := boundaryMul_isometry hd hB

private theorem diskCoordinate_analytic : DiskAnalytic (fun z ↦ (z : ℂ)) :=
  analytic_extendByZero_restrict analyticOnNhd_id

private theorem diskCoordinate_trace : RadialTrace (fun z ↦ (z : ℂ)) id := by
  filter_upwards [ae_circleMeasure_sphere] with a ha
  have hc : ContinuousAt (fun r : ℝ ↦ (r : ℂ) * a) 1 := by fun_prop
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  simp only [Complex.ofReal_one, one_mul] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact (extendByZero_eq (f := fun z ↦ (z : ℂ)) (radialPoint_mem hr ha)).symm

private theorem sphere_norm_one : ∀ᵐ a : ℂ ∂circleMeasure, ‖a‖ = 1 :=
  ae_circleMeasure_sphere.mono fun _ ha ↦ by simpa using ha

private noncomputable def circleShift : CircleL2 →ₗᵢ[ℂ] CircleL2 :=
  boundaryUnitMul continuous_id.aestronglyMeasurable sphere_norm_one

private theorem boundaryMul_eval {d : ℂ → ℂ} {h : DiskFunction} (ha : DiskAnalytic h)
    (hd : RadialTrace h d) (hdm : AEStronglyMeasurable d circleMeasure) {B : ℝ}
    (hB : ∀ z, ‖h z‖ ≤ B) {g : CircleL2} (hg : g ∈ hardyTwoSpace) :
    hardyEval (boundaryMul hdm (radialTrace_norm_le hd hB) g) = h * hardyEval g := by
  apply hardyEval_of_trace
  · rw [mul_comm]
    exact hardy_mul_bounded (by norm_num) ((hardyTwo_mem_iff g).1 hg) ha hB
  · have ht := radialTrace_mul hd (hardyEval_trace g)
    filter_upwards [ht, boundaryMul_coe hdm (radialTrace_norm_le hd hB) g] with a ha h
    rwa [h]

private theorem circleShift_eval {g : CircleL2} (hg : g ∈ hardyTwoSpace) :
    hardyEval (circleShift g) = shift (hardyEval g) :=
  boundaryMul_eval diskCoordinate_analytic diskCoordinate_trace continuous_id.aestronglyMeasurable
    (fun z ↦ (mem_ball_zero_iff.mp z.property).le) hg

private theorem circleShift_mem_hardyTwo {b : CircleL2} (hb : b ∈ hardyTwoSpace) :
    circleShift b ∈ hardyTwoSpace := by
  apply (hardyTwo_mem_iff _).2
  rw [circleShift_eval hb]
  change (fun z : UnitDisk ↦ (z : ℂ)) * hardyEval b ∈ Hardy 2
  rw [mul_comm]
  exact hardy_mul_bounded (by norm_num) ((hardyTwo_mem_iff _).1 hb) diskCoordinate_analytic
    (fun z ↦ (mem_ball_zero_iff.mp z.property).le)

private theorem hardyTwoPart_shift {M : Submodule ℂ DiskFunction}
    (hMs : ∀ f ∈ M, shift f ∈ M) {g : CircleL2} (hg : g ∈ hardyTwoPart M) :
    circleShift g ∈ hardyTwoPart M := by
  refine ⟨circleShift_mem_hardyTwo hg.1, ?_⟩
  change hardyEval (circleShift g) ∈ M
  rw [circleShift_eval hg.1]
  exact hMs _ hg.2

private theorem hardyTwoClosure_shift {M : Submodule ℂ DiskFunction}
    (hMs : ∀ f ∈ M, shift f ∈ M) {g : CircleL2} (hg : g ∈ hardyTwoClosure M) :
    circleShift g ∈ hardyTwoClosure M := by
  change g ∈ closure (hardyTwoPart M : Set CircleL2) at hg
  change circleShift g ∈ closure (hardyTwoPart M : Set CircleL2)
  apply closure_mono _ (image_closure_subset_closure_image circleShift.continuous ⟨g, hg, rfl⟩)
  rintro _ ⟨h, hh, rfl⟩
  exact hardyTwoPart_shift hMs hh

private theorem hardyEval_map_closed {N : Submodule ℂ CircleL2} (hN : N ≤ hardyTwoSpace)
    (hc : IsClosed (N : Set CircleL2)) : HardyClosed 2 (N.map hardyEval) := by
  intro f hf hclose
  obtain ⟨g, hg⟩ := hardy_two_poisson hf
  have hfg : hardyEval g = f := hardyEval_of_trace hf (hardy_two_ae_boundary hg)
  rw [← hfg]
  refine ⟨g, ?_, rfl⟩
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨v, ⟨b, hb, rfl⟩, h⟩ := hclose (ε ^ 2 / 2) (by positivity)
  have hgH : g ∈ hardyTwoSpace := (hardyTwo_mem_iff g).2 (hfg.symm ▸ hf)
  have hs : ‖g - b‖ ^ 2 ≤ ε ^ 2 / 2 := by
    apply (hardyTwo_mean (g - b) (hardyTwoSpace.sub_mem hgH (hN hb))).2
    rintro _ ⟨r, hr, rfl⟩
    rw [map_sub, hfg]
    exact (h r hr).le
  refine ⟨b, hb, ?_⟩
  rw [dist_eq_norm]
  by_contra! hn
  have hs' := pow_le_pow_left₀ hε.le hn 2
  nlinarith [sq_pos_of_pos hε]

private theorem invariant_boundaryMul {N : Submodule ℂ CircleL2}
    (hNH : N ≤ hardyTwoSpace) (hNc : IsClosed (N : Set CircleL2))
    (hNs : ∀ g ∈ N, circleShift g ∈ N) {g : CircleL2} (hg : g ∈ N)
    {h : DiskFunction} (ha : DiskAnalytic h) {d : ℂ → ℂ} (hd : RadialTrace h d)
    (hdm : AEStronglyMeasurable d circleMeasure) {B : ℝ} (hB : ∀ z, ‖h z‖ ≤ B) :
    boundaryMul hdm (radialTrace_norm_le hd hB) g ∈ N := by
  have hsub : (N.map hardyEval : Set DiskFunction) ⊆ Hardy 2 := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hardyTwo_mem_iff v).1 (hNH hv)
  have hs : ∀ f ∈ N.map hardyEval, shift f ∈ N.map hardyEval := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨circleShift v, hNs v hv, circleShift_eval (hNH hv)⟩
  have hm := bounded_multiplier_mem (by norm_num) hsub (hardyEval_map_closed hNH hNc) hs
    (show hardyEval g ∈ N.map hardyEval from ⟨g, hg, rfl⟩) ha hB
  rw [mul_comm, ← boundaryMul_eval ha hd hdm hB (hNH hg)] at hm
  obtain ⟨b, hb, he⟩ := hm
  rwa [← hardyEval_injective he]

private theorem isClosed_map_isometry (N : Submodule ℂ CircleL2)
    (hc : IsClosed (N : Set CircleL2)) (S : CircleL2 →ₗᵢ[ℂ] CircleL2) :
    IsClosed (N.map S.toLinearMap : Set CircleL2) := by
  change IsClosed (S '' (N : Set CircleL2))
  exact ((isComplete_image_iff S.isometry.isUniformInducing).2 hc.isComplete).isClosed

private theorem exists_shift_preimage_pow {N : Submodule ℂ CircleL2}
    (hNH : N ≤ hardyTwoSpace) (he : N.map circleShift.toLinearMap = N) {g : CircleL2} (hg : g ∈ N) (n : ℕ) :
    ∃ b ∈ N, ‖b‖ = ‖g‖ ∧ ∀ z : UnitDisk,
      hardyEval g z = (z : ℂ) ^ n * hardyEval b z := by
  induction n generalizing g with
  | zero => exact ⟨g, hg, rfl, by simp⟩
  | succ n ih =>
    have hg' : g ∈ N.map circleShift.toLinearMap := he.symm ▸ hg
    obtain ⟨v, hv, rfl⟩ := hg'
    obtain ⟨b, hb, hn, heval⟩ := ih hv
    refine ⟨b, hb, ?_, fun w ↦ ?_⟩
    · simpa using hn
    · rw [show circleShift.toLinearMap v = circleShift v from rfl, circleShift_eval (hNH hv)]
      dsimp [shift]
      rw [heval, pow_succ', mul_assoc]

private theorem circleShift_pure {N : Submodule ℂ CircleL2} (hNH : N ≤ hardyTwoSpace)
    (hN : N ≠ ⊥) : N.map circleShift.toLinearMap ≠ N := by
  intro he
  apply hN
  apply le_antisymm _ bot_le
  intro g hg
  suffices hzero : hardyEval g = 0 by
    exact (Submodule.mem_bot (R := ℂ)).mpr (hardyEval_injective (hzero.trans (map_zero hardyEval).symm))
  funext z
  let B : ℝ := ((1 - ‖(z : ℂ)‖) ^ 2)⁻¹
  have hz := mem_ball_zero_iff.mp z.property
  have ht : Tendsto (fun n : ℕ ↦ ‖(z : ℂ)‖ ^ n * (B * ‖g‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz).mul_const (B * ‖g‖)
  change hardyEval g z = 0
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro n
  obtain ⟨b, hb, hbn, hbe⟩ := exists_shift_preimage_pow hNH he hg n
  change ‖hardyEval g z‖ ≤ _
  rw [hbe, norm_mul, norm_pow, ← hbn]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (poissonTest_norm_le hz z le_rfl) (norm_nonneg _))

private theorem exists_wandering {N : Submodule ℂ CircleL2} (hNH : N ≤ hardyTwoSpace)
    (hNc : IsClosed (N : Set CircleL2)) (hNs : ∀ g ∈ N, circleShift g ∈ N)
    (hN : N ≠ ⊥) : ∃ g ∈ N, ‖g‖ = 1 ∧ g ∈ (N.map circleShift.toLinearMap)ᗮ := by
  let K := N.map circleShift.toLinearMap
  have hKN : K ≤ N := by rintro _ ⟨b, hb, rfl⟩; exact hNs b hb
  letI : CompleteSpace K := (isClosed_map_isometry N hNc circleShift).completeSpace_coe
  have he := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hKN
  have hne : Kᗮ ⊓ N ≠ ⊥ := by
    intro h
    apply circleShift_pure hNH hN
    simpa [h] using he
  obtain ⟨b, hb, hb₀⟩ := (Submodule.ne_bot_iff _).mp hne
  let c : ℂ := ((‖b‖ : ℝ) : ℂ)⁻¹
  refine ⟨c • b, N.smul_mem _ hb.2, ?_, Kᗮ.smul_mem _ hb.1⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb₀)

private theorem radialTrace_of_continuous_boundary {h : ℂ → ℂ}
    (hh : ∀ᵐ a ∂circleMeasure, ContinuousAt h a) :
    RadialTrace (fun z : UnitDisk ↦ h z) h := by
  filter_upwards [hh, ae_circleMeasure_sphere] with a ha hs
  have hR : Tendsto (fun r : ℝ ↦ (r : ℂ) * a) (𝓝[<] (1 : ℝ)) (𝓝 a) := by
    have h : ContinuousAt (fun r : ℝ ↦ (r : ℂ) * a) 1 := by fun_prop
    simpa only [Complex.ofReal_one, one_mul] using h.tendsto.mono_left nhdsWithin_le_nhds
  apply (ha.tendsto.comp hR).congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact (extendByZero_eq (f := fun z : UnitDisk ↦ h z) (radialPoint_mem hr hs)).symm

private theorem inner_of_unit_boundary (g : CircleL2) (hg : g ∈ hardyTwoSpace)
    (hB : ∀ᵐ a ∂circleMeasure, ‖g a‖ = 1) :
    IsInner (hardyEval g) ∧ ∀ z, ‖hardyEval g z‖ ≤ 1 := by
  have hnorm (z : UnitDisk) : ‖hardyEval g z‖ ≤ 1 := by
    rw [hardyEval_eq]
    apply (poissonComplex_norm_le ((Lp.memLp g).integrable (by norm_num)) z.property).trans_eq
    trans ∫ a, poissonKernel 0 (z : ℂ) a ∂circleMeasure
    · exact integral_congr_ae (hB.mono fun a ha ↦ by simp [ha])
    · exact integral_poissonKernel z.property
  refine ⟨⟨hg, ⟨1, hnorm⟩, ?_⟩, hnorm⟩
  have h : ∀ᵐ a ∂Measure.map (circleMap 0 1) angleMeasure,
      ‖g a‖ = 1 ∧ Tendsto (fun r : ℝ ↦ extendByZero (hardyEval g) ((r : ℂ) * a))
        (𝓝[<] (1 : ℝ)) (𝓝 (g a)) :=
    (Measure.absolutelyContinuous_smul
      (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr two_pi_pos))).ae_le (hB.and (hardyEval_trace g))
  filter_upwards [ae_of_ae_map measurable_circleMap_one.aemeasurable h] with θ hθ
  exact ⟨g (circleMap 0 1 θ), hθ.1, by simpa only [circleMap_zero, Complex.ofReal_one, one_mul]
    using hθ.2⟩


private theorem circleShift_coe (g : CircleL2) :
    circleShift g =ᵐ[circleMeasure] fun a ↦ a * g a :=
  boundaryMul_coe continuous_id.aestronglyMeasurable (sphere_norm_one.mono fun _ h ↦ h.le) g

private theorem poisson_analytic_multiplier (w : UnitDisk) :
    ∃ q : ℂ → ℂ, ∃ B : ℝ, DiskAnalytic (fun z : UnitDisk ↦ q z) ∧
      RadialTrace (fun z : UnitDisk ↦ q z) q ∧ AEStronglyMeasurable q circleMeasure ∧
      (∀ z : UnitDisk, ‖q z‖ ≤ B) ∧
      (∀ a, ‖a‖ = 1 → (1 + a * q a).re = poissonKernel 0 (w : ℂ) a) := by
  let u : ℂ := star (w : ℂ)
  have hw : ‖u‖ < 1 := by simpa [u] using mem_ball_zero_iff.mp w.property
  let q : ℂ → ℂ := fun a ↦ 2 * u / (1 - u * a)
  have hl (a : ℂ) (ha : ‖a‖ ≤ 1) : 1 - ‖u‖ ≤ ‖1 - u * a‖ := by
    have h := norm_add_le (1 - u * a) (u * a)
    rw [sub_add_cancel, norm_one, norm_mul] at h
    nlinarith [mul_le_mul_of_nonneg_left ha (norm_nonneg u)]
  have hne (a : ℂ) (ha : ‖a‖ ≤ 1) : 1 - u * a ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt ((sub_pos.mpr hw).trans_le (hl a ha)))
  have hq : DiskAnalytic (fun z : UnitDisk ↦ q z) := by
    apply analytic_extendByZero_restrict
    apply analyticOnNhd_const.div (analyticOnNhd_const.sub
      (analyticOnNhd_const.mul analyticOnNhd_id))
    intro a ha
    exact hne a (mem_ball_zero_iff.mp ha).le
  have hqt : RadialTrace (fun z : UnitDisk ↦ q z) q := by
    apply radialTrace_of_continuous_boundary
    filter_upwards [sphere_norm_one] with a ha
    exact continuousAt_const.div (by fun_prop) (hne a ha.le)
  have hqm : AEStronglyMeasurable q circleMeasure :=
    (measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable
  have hqb (z : UnitDisk) : ‖q z‖ ≤ ‖2 * u‖ / (1 - ‖u‖) := by
    dsimp only [q]
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hw)
      (hl z (mem_ball_zero_iff.mp z.property).le)
  refine ⟨q, _, hq, hqt, hqm, hqb, fun a ha ↦ ?_⟩
  have hA : 1 + a * q a = (1 + u * a) / (1 - u * a) := by
    dsimp only [q]
    calc
      1 + a * (2 * u / (1 - u * a)) =
          ((1 - u * a) + a * (2 * u)) / (1 - u * a) := by
        rw [add_div, div_self (hne a ha.le)]
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by congr 1 <;> ring
  have haa : a * star a = 1 := by
    rw [show star a = (starRingEnd ℂ) a from rfl, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ha]
    norm_num
  have hB : a - (w : ℂ) ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    have hh := mem_ball_zero_iff.mp w.property
    rw [← he', ha] at hh
    exact (lt_irrefl 1) hh
  have hC : (1 + u * a) / (1 - u * a) = star (herglotzRieszKernel 0 (w : ℂ) a) := by
    apply star_injective
    change (starRingEnd ℂ) ((1 + u * a) / (1 - u * a)) = star (star (herglotzRieszKernel 0 (w : ℂ) a))
    rw [star_star, map_div₀, map_add, map_sub, map_mul, map_one, herglotzRieszKernel_def, sub_zero,
      sub_zero, show (starRingEnd ℂ) u = (w : ℂ) by exact star_star _]
    have hD : (1 - (w : ℂ) * (starRingEnd ℂ) a) ≠ 0 := by
      have h : (starRingEnd ℂ) (1 - u * a) ≠ 0 := star_ne_zero.mpr (hne a ha.le)
      rwa [map_sub, map_one, map_mul, show (starRingEnd ℂ) u = (w : ℂ) by exact star_star _] at h
    apply (div_eq_div_iff hD hB).2
    change a * (starRingEnd ℂ) a = 1 at haa
    linear_combination ((w : ℂ) + (w : ℂ)) * haa
  rw [hA, hC, poissonKernel_eq_re_herglotzRieszKernel]
  rfl

private theorem wandering_unit_boundary {N : Submodule ℂ CircleL2} (hNH : N ≤ hardyTwoSpace)
    (hNc : IsClosed (N : Set CircleL2)) (hNs : ∀ g ∈ N, circleShift g ∈ N)
    {g : CircleL2} (hg : g ∈ N) (hgn : ‖g‖ = 1) (hgo : g ∈ (N.map circleShift.toLinearMap)ᗮ) :
    ∀ᵐ a ∂circleMeasure, ‖g a‖ = 1 := by
  let ρ : ℂ → ℝ := fun a ↦ ‖g a‖ ^ (2 : ℕ)
  have hρ : Integrable ρ circleMeasure :=
    (Lp.memLp g).integrable_norm_pow (p := 2) (by norm_num)
  have h1 (w : UnitDisk) : poissonReal ρ w = 1 := by
    obtain ⟨q, B, hq, hqt, hqm, hqb, hkernel⟩ := poisson_analytic_multiplier w
    let v := boundaryMul hqm (radialTrace_norm_le hqt hqb) g
    have hv : v ∈ N := invariant_boundaryMul hNH hNc hNs hg hq hqt hqm hqb
    have hv0 : inner ℂ g (circleShift v) = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hgo _ ⟨v, hv, rfl⟩
    have hinner : inner ℂ g (g + circleShift v) = 1 := by
      rw [inner_add_right, hv0, add_zero, inner_self_eq_norm_sq_to_K, hgn]
      norm_num
    have him := congrArg Complex.re hinner
    rw [L2.inner_def] at him
    change RCLike.re (∫ a, inner ℂ (g a) ((g + circleShift v) a) ∂circleMeasure) = 1 at him
    rw [← integral_re (L2.integrable_inner g (g + circleShift v))] at him
    change (∫ a, (inner ℂ (g a) ((g + circleShift v) a)).re ∂circleMeasure) = 1 at him
    rw [← him]
    apply integral_congr_ae
    filter_upwards [sphere_norm_one, Lp.coeFn_add g (circleShift v),
      circleShift_coe v, boundaryMul_coe hqm (radialTrace_norm_le hqt hqb) g] with a ha h₁ h₂ h₃
    change v a = (q * g) a at h₃
    have hfactor : star (g a) * (g a + a * (q a * g a)) =
        (1 + a * q a) * ((‖g a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      change _ = (1 + a * q a) * (star (g a) * g a)
      ring
    change poissonKernel 0 (w : ℂ) a * ‖g a‖ ^ (2 : ℕ) = _
    rw [h₁, Pi.add_apply, h₂, h₃, Pi.mul_apply]
    change _ = ((g a + a * (q a * g a)) * star (g a)).re
    rw [mul_comm (g a + a * (q a * g a))]
    rw [hfactor, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hkernel a ha]
  filter_upwards [ae_poissonReal_radial hρ, ae_circleMeasure_sphere] with a ha hs
  have hconst : Tendsto (fun r : ℝ ↦ poissonReal ρ ((r : ℂ) * a))
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact (h1 ⟨_, radialPoint_mem hr hs⟩).symm
  have he : ρ a = 1 := tendsto_nhds_unique ha hconst
  dsimp [ρ] at he
  nlinarith [norm_nonneg (g a)]

private theorem hardyTwo_lift {f : DiskFunction} (hf : f ∈ Hardy 2) :
    ∃ b ∈ hardyTwoSpace, hardyEval b = f := by
  obtain ⟨b, hb⟩ := hardy_two_poisson hf
  have he := hardyEval_of_trace hf (hardy_two_ae_boundary hb)
  exact ⟨b, (hardyTwo_mem_iff b).2 (he.symm ▸ hf), he⟩

private theorem boundaryUnitMul_coe {d : ℂ → ℂ}
    (hd : AEStronglyMeasurable d circleMeasure) (hB : ∀ᵐ a ∂circleMeasure, ‖d a‖ = 1)
    (g : CircleL2) : boundaryUnitMul hd hB g =ᵐ[circleMeasure] d * g :=
  boundaryMul_coe hd (hB.mono fun _ h ↦ h.le) g

private theorem innerMultiplier_eval {g : CircleL2} (hg : g ∈ hardyTwoSpace)
    (hgu : ∀ᵐ a ∂circleMeasure, ‖g a‖ = 1) (hB : ∀ z, ‖hardyEval g z‖ ≤ 1)
    {b : CircleL2} (hb : b ∈ hardyTwoSpace) :
    hardyEval (boundaryUnitMul (Lp.aestronglyMeasurable g) hgu b) =
      hardyEval g * hardyEval b :=
  boundaryMul_eval hg (hardyEval_trace g) (Lp.aestronglyMeasurable g) hB hb

private theorem innerMultiplier_range_le {N : Submodule ℂ CircleL2} (hNH : N ≤ hardyTwoSpace)
    (hNc : IsClosed (N : Set CircleL2)) (hNs : ∀ g ∈ N, circleShift g ∈ N)
    {g : CircleL2} (hg : g ∈ N) (hgu : ∀ᵐ a ∂circleMeasure, ‖g a‖ = 1) :
    hardyTwoSpace.map (boundaryUnitMul (Lp.aestronglyMeasurable g) hgu).toLinearMap ≤ N := by
  let T := boundaryUnitMul (Lp.aestronglyMeasurable g) hgu
  rintro _ ⟨b, hb, rfl⟩
  change T b ∈ (N : Set CircleL2)
  rw [← hNc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨c, hc, hcB, ⟨B, hB⟩, hcε⟩ :=
    hardyBounded_approx (by norm_num : 0 < (2 : ℝ)) ((hardyTwo_mem_iff b).1 hb)
      (ε ^ 2 / 2) (by positivity)
  have hbc : hardyEval b * c ∈ Hardy 2 :=
    analytic_of_bounded (by norm_num) (analytic_mul_disk hb hc) hB
  obtain ⟨d, hd, he⟩ := hardyTwo_lift hbc
  have mem : T d ∈ N := by
    have h := invariant_boundaryMul hNH hNc hNs hg hd (hardyEval_trace d)
      (Lp.aestronglyMeasurable d) (show ∀ z, ‖hardyEval d z‖ ≤ B by rw [he]; exact hB)
    have heq : boundaryMul (Lp.aestronglyMeasurable d)
        (radialTrace_norm_le (hardyEval_trace d) (show ∀ z, ‖hardyEval d z‖ ≤ B by rw [he]; exact hB)) g =
        T d := by
      apply Lp.ext
      filter_upwards [boundaryMul_coe (Lp.aestronglyMeasurable d)
        (radialTrace_norm_le (hardyEval_trace d) (show ∀ z, ‖hardyEval d z‖ ≤ B by rw [he]; exact hB)) g,
        boundaryUnitMul_coe (Lp.aestronglyMeasurable g) hgu d] with a h₁ h₂
      rw [h₁, h₂, Pi.mul_apply, Pi.mul_apply, mul_comm]
    rwa [heq] at h
  refine ⟨T d, mem, ?_⟩
  rw [T.isometry.dist_eq, dist_eq_norm]
  have hs : ‖b - d‖ ^ 2 ≤ ε ^ 2 / 2 := by
    apply (hardyTwo_mean (b - d) (hardyTwoSpace.sub_mem hb hd)).2
    rintro _ ⟨r, hr, rfl⟩
    rw [map_sub, he]
    exact (hcε r hr).le
  by_contra! hn
  have hs' := pow_le_pow_left₀ hε.le hn 2
  nlinarith [sq_pos_of_pos hε]

private theorem hp_mul_inner_subset {p : ℝ} (hp : 0 < p)
    {M : Submodule ℂ DiskFunction} (hMH : (M : Set DiskFunction) ⊆ Hardy p)
    (hMc : HardyClosed p M) (hMs : ∀ f ∈ M, shift f ∈ M)
    {φ : DiskFunction} (hφ : φ ∈ M) (hφB : ∀ z, ‖φ z‖ ≤ 1) :
    (fun f : DiskFunction ↦ φ * f) '' Hardy p ⊆ M := by
  rintro _ ⟨f, hf, rfl⟩
  have hφa : DiskAnalytic φ := (hMH hφ).1
  change φ * f ∈ M
  apply hMc _ (by rw [mul_comm]; exact hardy_mul_bounded hp hf hφa hφB)
  intro ε hε
  obtain ⟨c, hc, hcB, ⟨B, hB⟩, hcε⟩ := hardyBounded_approx hp hf ε hε
  have hfa : DiskAnalytic (f * c) := analytic_mul_disk hf.1 hc
  refine ⟨φ * (f * c), bounded_multiplier_mem hp hMH hMc hMs hφ hfa hB, fun r hr ↦ ?_⟩
  rw [← mul_sub, mul_comm φ]
  have h := radialMean_mul_le hp.le (analytic_sub_disk hf.1 hfa) hφa hφB hr
  rw [Real.one_rpow, one_mul] at h
  exact h.trans_lt (hcε r hr)

private theorem bounded_lift {f : DiskFunction} {d : ℂ → ℂ} {B : ℝ}
    (hf : DiskAnalytic f) (hB : ∀ z, ‖f z‖ ≤ B) (ht : RadialTrace f d) :
    ∃ b ∈ hardyTwoSpace, (b : ℂ → ℂ) =ᵐ[circleMeasure] d := by
  obtain ⟨b, hb, he⟩ := hardyTwo_lift (analytic_of_bounded (by norm_num) hf hB)
  exact ⟨b, hb, radialTrace_unique (he ▸ hardyEval_trace b) ht⟩

set_option maxHeartbeats 1000000 in
private theorem innerMultiplier_range_eq {N : Submodule ℂ CircleL2} (hNH : N ≤ hardyTwoSpace)
    (hNc : IsClosed (N : Set CircleL2)) (hNs : ∀ g ∈ N, circleShift g ∈ N)
    {g : CircleL2} (hg : g ∈ N) (hgo : g ∈ (N.map circleShift.toLinearMap)ᗮ)
    (hgu : ∀ᵐ a ∂circleMeasure, ‖g a‖ = 1) :
    hardyTwoSpace.map (boundaryUnitMul (Lp.aestronglyMeasurable g) hgu).toLinearMap = N := by
  let T := boundaryUnitMul (Lp.aestronglyMeasurable g) hgu
  let K := hardyTwoSpace.map T.toLinearMap
  have hT (b : CircleL2) : T b =ᵐ[circleMeasure] fun a ↦ g a * b a :=
    boundaryUnitMul_coe (Lp.aestronglyMeasurable g) hgu b
  have hKN : K ≤ N := innerMultiplier_range_le hNH hNc hNs hg hgu
  letI : CompleteSpace K := (isClosed_map_isometry hardyTwoSpace hardyTwo_closed T).completeSpace_coe
  have hres : Kᗮ ⊓ N = ⊥ := by
    apply le_antisymm _ bot_le
    intro h hh
    have hhN : h ∈ N := hh.2
    have horth : ∀ x ∈ K, inner ℂ x h = 0 :=
      (Submodule.mem_orthogonal _ _).mp hh.1
    have hgK : g ∈ K := by
      have ht : RadialTrace (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) :=
        radialTrace_of_continuous_boundary (.of_forall fun _ ↦ continuousAt_const)
      obtain ⟨b, hb, hbt⟩ := bounded_lift (B := 1) (analytic_const_disk 1)
        (fun _ ↦ le_of_eq norm_one) ht
      refine ⟨b, hb, Lp.ext ?_⟩
      filter_upwards [hT b, hbt] with a h₁ h₂
      change T b a = g a
      rw [h₁, h₂, mul_one]
    let ρ : ℂ → ℂ := fun a ↦ inner ℂ (g a) (h a)
    have hρ : Integrable ρ circleMeasure := L2.integrable_inner g h
    have hzero (w : UnitDisk) : poissonComplex ρ w = 0 := by
      obtain ⟨q, B, hq, hqt, hqm, hqb, hkernel⟩ := poisson_analytic_multiplier w
      let Q := boundaryMul hqm (radialTrace_norm_le hqt hqb)
      have hQ (b : CircleL2) : Q b =ᵐ[circleMeasure] fun a ↦ q a * b a :=
        boundaryMul_coe hqm (radialTrace_norm_le hqt hqb) b
      have hQh : Q h ∈ N := invariant_boundaryMul hNH hNc hNs hhN hq hqt hqm hqb
      have horthShift : inner ℂ g (circleShift (Q h)) = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hgo _ ⟨Q h, hQh, rfl⟩
      have hpair₁ : inner ℂ g (h + circleShift (Q h)) = 0 := by
        rw [inner_add_right, horth g hgK, horthShift, add_zero]
      have hQgK : circleShift (Q g) ∈ K := by
        obtain ⟨b, hb, hbt⟩ := bounded_lift hq hqb hqt
        refine ⟨circleShift b, circleShift_mem_hardyTwo hb, Lp.ext ?_⟩
        filter_upwards [hT (circleShift b), circleShift_coe b, hbt,
          circleShift_coe (Q g), hQ g] with a h₁ h₂ h₃ h₄ h₅
        change T (circleShift b) a = circleShift (Q g) a
        rw [h₁, h₂, h₃, h₄, h₅]
        ring
      have hpair₂ : inner ℂ (g + circleShift (Q g)) h = 0 :=
        horth _ (K.add_mem hgK hQgK)
      have hsum :
          (∫ a, (2 : ℂ) • (poissonKernel 0 (w : ℂ) a • ρ a) ∂circleMeasure) =
          inner ℂ g (h + circleShift (Q h)) + inner ℂ (g + circleShift (Q g)) h := by
        rw [L2.inner_def, L2.inner_def, ← integral_add
          (L2.integrable_inner g (h + circleShift (Q h)))
          (L2.integrable_inner (g + circleShift (Q g)) h)]
        apply integral_congr_ae
        filter_upwards [sphere_norm_one, Lp.coeFn_add h (circleShift (Q h)),
          Lp.coeFn_add g (circleShift (Q g)), circleShift_coe (Q h),
          circleShift_coe (Q g), hQ h, hQ g] with a ha hh₁ hg₁ hh₂ hg₂ hh₃ hg₃
        rw [hh₁, hg₁, Pi.add_apply, Pi.add_apply, hh₂, hg₂, hh₃, hg₃]
        have hA : (1 + a * q a) + star (1 + a * q a) =
            2 * (poissonKernel 0 (w : ℂ) a : ℂ) := by
          rw [← hkernel a ha]
          apply Complex.ext <;>
            simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring
        change (2 : ℂ) * ((poissonKernel 0 (w : ℂ) a : ℂ) * (h a * star (g a))) =
          (h a + a * (q a * h a)) * star (g a) +
            h a * star (g a + a * (q a * g a))
        rw [← mul_assoc, ← hA, show g a + a * (q a * g a) = (1 + a * q a) * g a by ring,
          star_mul]
        ring
      rw [integral_smul, smul_eq_mul, hpair₁, hpair₂, add_zero, ← poissonComplex] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
    have hρ0 : ∀ᵐ a ∂circleMeasure, ρ a = 0 := by
      filter_upwards [ae_poissonComplex_radial hρ, ae_circleMeasure_sphere] with a ha hs
      apply tendsto_nhds_unique ha
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      exact (hzero ⟨_, radialPoint_mem hr hs⟩).symm
    apply (Submodule.mem_bot ℂ).mpr
    apply Lp.ext
    filter_upwards [hρ0, hgu, Lp.coeFn_zero ℂ 2 circleMeasure] with a h₀ ha hz
    change h a * star (g a) = 0 at h₀
    rw [hz, Pi.zero_apply]
    exact (mul_eq_zero.mp h₀).resolve_right (star_ne_zero.mpr (norm_ne_zero_iff.mp (ha ▸ one_ne_zero)))
  simpa only [hres, sup_bot_eq] using Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hKN

private theorem radialMean_le_small_add_two {p : ℝ} (hp : 0 < p) {f : DiskFunction}
    (hf : DiskAnalytic f) (hB : ∀ z, ‖f z‖ ≤ 2) {τ : ℝ} (hτ : 0 < τ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radialMean p f r ≤ τ ^ p + (2 ^ p / τ ^ 2) * radialMean 2 f r := by
  rw [radialMean_eq_integral hp.le hf, radialMean_eq_integral (by norm_num) hf]
  let P : ℂ → ℝ := fun a ↦ ‖extendByZero f ((r : ℂ) * a)‖ ^ (2 : ℝ)
  have hP : Integrable P circleMeasure := radialMean_integrable (by norm_num) hf hr
  have hconst : (∫ _ : ℂ, τ ^ p ∂circleMeasure) = τ ^ p := by simp
  rw [← integral_const_mul, ← hconst, ← integral_add (integrable_const _) (hP.const_mul _)]
  apply integral_mono_ae (radialMean_integrable hp.le hf hr) ((integrable_const _).add (hP.const_mul _))
  filter_upwards [ae_circleMeasure_sphere] with a ha
  let z : UnitDisk := ⟨_, radialPoint_mem hr ha⟩
  change ‖extendByZero f (z : ℂ)‖ ^ p ≤ τ ^ p + (2 ^ p / τ ^ 2) * P a
  dsimp only [P]
  rw [extendByZero_eq z.property, Real.rpow_two]
  rcases le_or_gt ‖f z‖ τ with h | h
  · exact (Real.rpow_le_rpow (norm_nonneg _) h hp.le).trans
      (le_add_of_nonneg_right (by positivity))
  · have hsq : τ ^ 2 ≤ ‖f z‖ ^ 2 := pow_le_pow_left₀ hτ.le h.le _
    have hscaled := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (2 ^ p / τ ^ 2) by positivity)
    have ht : (2 ^ p / τ ^ 2) * τ ^ 2 = 2 ^ p := div_mul_cancel₀ _ (pow_ne_zero _ hτ.ne')
    rw [ht] at hscaled
    exact (Real.rpow_le_rpow (norm_nonneg _) (hB z) hp.le).trans
      (hscaled.trans (le_add_of_nonneg_left (by positivity)))

private theorem hardyTwoClosure_bounded_mem {p : ℝ} (hp : 0 < p)
    {M : Submodule ℂ DiskFunction} (hMH : (M : Set DiskFunction) ⊆ Hardy p)
    (hMc : HardyClosed p M) (hMs : ∀ f ∈ M, shift f ∈ M)
    {g : CircleL2} (hg : g ∈ hardyTwoClosure M) (hB : ∀ z, ‖hardyEval g z‖ ≤ 1) :
    hardyEval g ∈ M := by
  let φ := hardyEval g
  have hφ : DiskAnalytic φ := hardyTwoClosure_le M hg
  apply hMc φ (analytic_of_bounded hp.le hφ hB)
  intro ε hε
  have hlim : Tendsto (fun τ : ℝ ↦ τ ^ p) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using
      ((Real.continuous_rpow_const hp.le).continuousAt (x := (0 : ℝ))).tendsto
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ^ p < ε / 2 :=
    (hlim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
  have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨τ, hτ, ht⟩ := (hpos.and hsmall).exists
  have hτ' : 0 < τ := hτ
  let D : ℝ := 2 ^ p / τ ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  let δ : ℝ := min 1 (ε / (24 * D))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  change g ∈ closure (hardyTwoPart M : Set CircleL2) at hg
  obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp hg δ hδ
  let f := hardyEval b
  have hf : DiskAnalytic f := hb.1
  have hfM : f ∈ M := hb.2
  have herr (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : radialMean 2 (f - φ) r ≤ δ ^ 2 := by
    rw [dist_eq_norm, norm_sub_rev] at hdist
    exact ((hardyTwo_mean (b - g) (hardyTwoSpace.sub_mem hb.1
      (hardyTwoClosure_le M (show g ∈ hardyTwoClosure M from hg)))).1
      ⟨r, hr, by rw [map_sub]⟩).trans (pow_le_pow_left₀ (norm_nonneg _) hdist.le _)
  obtain ⟨G, hG, hRe, hGbound⟩ := hardy_majorant (p := 2) (by norm_num)
    (analytic_sub_disk hf hφ) herr
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Pi.sub_apply] at hRe
  have hφB (z : UnitDisk) : ‖φ z‖ ≤ 1 := hB z
  let c : DiskFunction := fun z ↦ (1 + G z)⁻¹
  have hc : DiskAnalytic c ∧ ∀ z, ‖c z‖ ≤ 1 := by
    simpa only [Complex.ofReal_one, div_one, pow_one, c] using
      analytic_cutoff_pow hG.1 (fun z ↦ (norm_nonneg _).trans (hRe z)) zero_lt_one 1
  have hcne (z : UnitDisk) : 1 + G z ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [hRe z, norm_nonneg (f z - φ z)]
  have hfcB (z : UnitDisk) : ‖(f * c) z‖ ≤ 1 := by
    change ‖f z * (1 + G z)⁻¹‖ ≤ 1
    rw [← div_eq_mul_inv, norm_div, div_le_one (norm_pos_iff.mpr (hcne z))]
    apply (le_trans ?_ (Complex.re_le_norm _))
    have h := norm_sub_le (f z - φ z) (-φ z)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
    simp only [Complex.add_re, Complex.one_re]
    linarith [hφB z, hRe z]
  refine ⟨f * c, bounded_multiplier_mem hp hMH hMc hMs hfM hc.1 hc.2, fun r hr ↦ ?_⟩
  have hfa := analytic_sub_disk hφ (analytic_mul_disk hf hc.1)
  have hall (z : UnitDisk) : ‖(φ - f * c) z‖ ≤ 2 := by
    calc
      _ ≤ ‖φ z‖ + ‖(f * c) z‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hφB z) (hfcB z)
      _ = 2 := by norm_num
  have h2 : radialMean 2 (φ - f * c) r ≤ 6 * δ ^ 2 := by
    rw [radialMean_eq_integral (by norm_num) hfa]
    have hi₁ := radialMean_integrable (p := 2) (by norm_num) (analytic_sub_disk hf hφ) hr
    have hi₂ := radialMean_integrable (p := 2) (by norm_num) hG.1 hr
    have hm := integral_mono_ae (radialMean_integrable (p := 2) (by norm_num) hfa hr)
      ((hi₁.const_mul 2).add (hi₂.const_mul 2)) (by
      filter_upwards [ae_circleMeasure_sphere] with a ha
      have hz := radialPoint_mem hr ha
      let z : UnitDisk := ⟨_, hz⟩
      simp only [Pi.add_apply, extendByZero_eq hz, Real.rpow_two, Pi.sub_apply, Pi.mul_apply]
      have he : φ z - f z * c z = ((φ z - f z) + φ z * G z) * c z := by
        dsimp [c]
        field_simp [hcne z]
        ring
      change ‖φ z - f z * c z‖ ^ 2 ≤ 2 * ‖f z - φ z‖ ^ 2 + 2 * ‖G z‖ ^ 2
      rw [he, norm_mul]
      have hmul : ‖φ z * G z‖ ≤ ‖G z‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφB z)
      have hle : ‖φ z - f z + φ z * G z‖ * ‖c z‖ ≤ ‖f z - φ z‖ + ‖G z‖ := by
        rw [norm_sub_rev (f z) (φ z)]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hc.2 z)).trans
          ((norm_add_le _ _).trans (add_le_add le_rfl hmul))
      have hpw := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hle 2
      nlinarith only [hpw, sq_nonneg (‖f z - φ z‖ - ‖G z‖)])
    simp only [Pi.add_apply] at hm
    rw [integral_add (hi₁.const_mul 2) (hi₂.const_mul 2), integral_const_mul, integral_const_mul,
      ← radialMean_eq_integral (by norm_num) (analytic_sub_disk hf hφ),
      ← radialMean_eq_integral (by norm_num) hG.1] at hm
    linarith [herr r hr, hGbound r hr]
  have hd₁ : δ ≤ 1 := min_le_left _ _
  have hd₂ : δ ≤ ε / (24 * D) := min_le_right _ _
  have hεD := (le_div_iff₀ (show 0 < 24 * D by positivity)).mp hd₂
  have hDδ : D * (6 * δ ^ 2) ≤ ε / 4 := by
    have hδsq := mul_le_mul_of_nonneg_left hd₁ hδ.le
    nlinarith [mul_le_mul_of_nonneg_left hδsq hD.le]
  exact (radialMean_le_small_add_two hp hfa hall hτ' hr).trans_lt
    (by nlinarith [mul_le_mul_of_nonneg_left h2 hD.le])

private theorem analytic_cancel_disk {φ u v : DiskFunction} (hφ : DiskAnalytic φ)
    (hφne : φ ≠ 0) (hu : DiskAnalytic u) (hv : DiskAnalytic v)
    (he : φ * u = φ * v) : u = v := by
  obtain ⟨z, hz⟩ : ∃ z : UnitDisk, φ z ≠ 0 := by
    by_contra! hn
    exact hφne (funext hn)
  have hz₀ : extendByZero φ (z : ℂ) ≠ 0 := by
    rw [extendByZero_eq z.property]
    exact hz
  have hne : ∀ᶠ a in 𝓝 (z : ℂ), extendByZero φ a ≠ 0 :=
    ((hφ _ z.property).continuousAt.tendsto).eventually
      (isOpen_ne.mem_nhds (show extendByZero φ (z : ℂ) ∈ {x | x ≠ 0} from hz₀))
  have hev : extendByZero u =ᶠ[𝓝 (z : ℂ)] extendByZero v := by
    filter_upwards [isOpen_ball.mem_nhds z.property, hne] with a ha hna
    rw [extendByZero_eq (f := φ) ha] at hna
    rw [extendByZero_eq (f := u) ha, extendByZero_eq (f := v) ha]
    exact mul_left_cancel₀ hna (congrFun he ⟨a, ha⟩)
  have heq := hu.eqOn_of_preconnected_of_eventuallyEq hv isPreconnected_ball z.property hev
  funext a
  simpa only [extendByZero_eq a.property] using heq a.property

private theorem factor_bounded_member {p C : ℝ} (hp : 0 < p)
    {M : Submodule ℂ DiskFunction} {g : CircleL2}
    (hg : g ∈ hardyTwoSpace) (hgu : ∀ᵐ a ∂circleMeasure, ‖g a‖ = 1)
    (hK : hardyTwoSpace.map (boundaryUnitMul (Lp.aestronglyMeasurable g) hgu).toLinearMap =
      hardyTwoClosure M)
    (hφB : ∀ z, ‖hardyEval g z‖ ≤ 1)
    {F : DiskFunction} (hFM : F ∈ M) (hFa : DiskAnalytic F) {B : ℝ}
    (hFB : ∀ z, ‖F z‖ ≤ B) (hC : ∀ r ∈ Ioo (0 : ℝ) 1, radialMean p F r ≤ C) :
    ∃ q : DiskFunction, DiskAnalytic q ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, radialMean p q r ≤ C) ∧ F = hardyEval g * q := by
  obtain ⟨b, hb, he⟩ := hardyTwo_lift (analytic_of_bounded (by norm_num) hFa hFB)
  have hbN : b ∈ hardyTwoClosure M := by
    apply (hardyTwoPart M).le_topologicalClosure
    refine ⟨hb, ?_⟩
    change hardyEval b ∈ M
    rwa [he]
  rw [← hK] at hbN
  obtain ⟨d, hd, hdb⟩ := hbN
  have hF : F = hardyEval g * hardyEval d := by
    rw [← he, ← hdb]
    exact innerMultiplier_eval hg hgu hφB hd
  have hFt : RadialTrace F ((g : ℂ → ℂ) * (d : ℂ → ℂ)) :=
    hF.symm ▸ radialTrace_mul (hardyEval_trace g) (hardyEval_trace d)
  have hdt : ∀ᵐ a ∂circleMeasure, ‖d a‖ ≤ B := by
    filter_upwards [radialTrace_norm_le hFt hFB, hgu] with a ha hu
    simpa only [Pi.mul_apply, norm_mul, hu, one_mul] using ha
  have hdB (z : UnitDisk) : ‖hardyEval d z‖ ≤ B := by
    rw [hardyEval_eq]
    apply (poissonComplex_norm_le ((Lp.memLp d).integrable (by norm_num)) z.property).trans
    unfold poissonReal
    have hker : Integrable (poissonKernel 0 (z : ℂ)) circleMeasure := by
      exact (memLp_of_continuousOn_sphere (measurable_poissonKernel _).aestronglyMeasurable
        (by simpa using poissonKernel_continuousOn z.property)).integrable (by norm_num)
    have hid : Integrable (fun a ↦ poissonKernel 0 (z : ℂ) a * ‖d a‖) circleMeasure :=
      hker.mul_bdd (Lp.aestronglyMeasurable d).norm (hdt.mono fun _ hd ↦
        by rwa [Real.norm_of_nonneg (norm_nonneg _)])
    calc
      _ ≤ ∫ a, poissonKernel 0 (z : ℂ) a * B ∂circleMeasure := by
        apply integral_mono_ae hid (hker.mul_const _)
        filter_upwards [ae_circleMeasure_sphere, hdt] with a ha hda
        exact mul_le_mul_of_nonneg_left hda (poissonKernel_nonneg z.property ha)
      _ = B := by rw [integral_mul_const, integral_poissonKernel z.property, one_mul]
  have hdHp : hardyEval d ∈ Hardy p := analytic_of_bounded hp.le hd hdB
  have hI : (∫ a, ‖d a‖ ^ p ∂circleMeasure) ≤ C := by
    calc
      _ = ∫ a, ‖((g : ℂ → ℂ) * (d : ℂ → ℂ)) a‖ ^ p ∂circleMeasure := by
        apply integral_congr_ae
        filter_upwards [hgu] with a ha
        rw [Pi.mul_apply, norm_mul, ha, one_mul]
      _ ≤ C := (hardy_trace_mean hp ⟨hFa, C, hC⟩
        ((Lp.aestronglyMeasurable g).mul (Lp.aestronglyMeasurable d)) hFt).2.2
          (by rintro _ ⟨r, hr, rfl⟩; exact hC r hr)
  exact ⟨hardyEval d, hd, fun r hr ↦
    (hardyTrace_mean_le hp hdHp (Lp.aestronglyMeasurable d) (hardyEval_trace d) hr).trans hI, hF⟩

set_option maxHeartbeats 700000 in
private theorem hp_subset_mul_inner {p : ℝ} (hp : 0 < p)
    {M : Submodule ℂ DiskFunction} (hMH : (M : Set DiskFunction) ⊆ Hardy p)
    (hMc : HardyClosed p M) (hMs : ∀ f ∈ M, shift f ∈ M)
    {g : CircleL2} (hg : g ∈ hardyTwoSpace) (hφne : hardyEval g ≠ 0)
    (hgu : ∀ᵐ a ∂circleMeasure, ‖g a‖ = 1)
    (hK : hardyTwoSpace.map (boundaryUnitMul (Lp.aestronglyMeasurable g) hgu).toLinearMap =
      hardyTwoClosure M)
    (hφB : ∀ z, ‖hardyEval g z‖ ≤ 1) :
    (M : Set DiskFunction) ⊆ (fun f : DiskFunction ↦ hardyEval g * f) '' Hardy p := by
  intro f hf
  obtain ⟨hfa, C, hC⟩ := hMH hf
  obtain ⟨G, hG, hRe, _⟩ := hardy_majorant hp hfa hC
  have hGRe (z : UnitDisk) : 0 ≤ (G z).re := (Real.rpow_nonneg (norm_nonneg _) _).trans (hRe z)
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / p)
  have hk' : 1 ≤ (p / 2) * (k : ℝ) := by nlinarith [(div_le_iff₀ hp).1 hk]
  let D (t : ℝ) : DiskFunction := fun z ↦ (1 + G z / (t : ℂ)) ^ k
  have hDa (t : ℝ) : DiskAnalytic (D t) := by
    apply AnalyticOnNhd.congr isOpen_ball
      (((analyticOnNhd_const (v := (1 : ℂ))).add (hG.1.div_const (c := (t : ℂ)))).pow k)
    intro a ha
    simp [D, extendByZero_eq ha]
  have hfactor (t : ℝ) (ht : 1 ≤ t) :
      ∃ q, DiskAnalytic q ∧ (∀ r ∈ Ioo (0 : ℝ) 1, radialMean p q r ≤ C) ∧
        f = hardyEval g * (q * D t) := by
    have ht₀ := zero_lt_one.trans_le ht
    let c : DiskFunction := fun z ↦ (D t z)⁻¹
    have hc : DiskAnalytic c ∧ ∀ z, ‖c z‖ ≤ 1 := analytic_cutoff_pow hG.1 hGRe ht₀ k
    have hc₀ (z : UnitDisk) : D t z ≠ 0 := by
      apply pow_ne_zero
      intro he
      have h := congrArg Complex.re he
      simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re, Complex.zero_re] at h
      linarith [div_nonneg (hGRe z) ht₀.le]
    have hF := bounded_multiplier_mem hp hMH hMc hMs hf hc.1 hc.2
    have hFa := analytic_mul_disk hfa hc.1
    obtain ⟨q, hqa, hqC, he⟩ := factor_bounded_member hp hg hgu hK hφB hF hFa
      (fun z ↦ cutoff_mul_bound hp hk' (hRe z) ht)
      (fun r hr ↦ by
        have h := radialMean_mul_le hp.le hfa hc.1 hc.2 hr
        rw [Real.one_rpow, one_mul] at h
        exact h.trans (hC r hr))
    refine ⟨q, hqa, hqC, ?_⟩
    have hrecover : (f * c) * D t = f := by
      ext z
      change f z * (D t z)⁻¹ * D t z = f z
      rw [mul_assoc, inv_mul_cancel₀ (hc₀ z), mul_one]
    rw [← hrecover, he, mul_assoc]
  obtain ⟨q, hqa, _, hfq⟩ := hfactor 1 le_rfl
  have hQa : DiskAnalytic (q * D 1) := analytic_mul_disk hqa (hDa 1)
  refine ⟨q * D 1, ⟨hQa, ((2 : ℝ) ^ k) ^ p * C, ?_⟩, hfq.symm⟩
  intro r hr
  have hs : sphere (0 : ℂ) r ⊆ UnitDisk := sphere_subset_ball hr.2
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) r).bddAbove_image (hG.1.continuousOn.norm.mono hs)
  let t := max 1 B
  have ht : 1 ≤ t := le_max_left _ _
  obtain ⟨v, hva, hvC, hfv⟩ := hfactor t ht
  have he : q * D 1 = v * D t :=
    analytic_cancel_disk hg hφne hQa (analytic_mul_disk hva (hDa t)) (hfq.symm.trans hfv)
  rw [he]
  have hDnorm (z : UnitDisk) (hz : ‖(z : ℂ)‖ = r) : ‖D t z‖ ≤ (2 : ℝ) ^ k := by
    have hz' : (z : ℂ) ∈ sphere 0 r := by simpa using hz
    have hGz : ‖G z‖ ≤ t := by
      have hh : ‖extendByZero G (z : ℂ)‖ ≤ B := hB ⟨(z : ℂ), hz', rfl⟩
      rw [extendByZero_eq z.property] at hh
      exact hh.trans (le_max_right _ _)
    have hpos := zero_lt_one.trans_le ht
    change ‖(1 + G z / (t : ℂ)) ^ k‖ ≤ _
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    have h := norm_add_le (1 : ℂ) (G z / (t : ℂ))
    rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at h
    exact h.trans (by linarith [(div_le_one hpos).mpr hGz])
  exact (radialMean_mul_le_on_radius hp.le hva (hDa t) hr hDnorm).trans
    (mul_le_mul_of_nonneg_left (hvC r hr) (Real.rpow_nonneg (by positivity) _))

end OMA.Mo424695

open OMA.Mo424695 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424695.main) := by
  rintro ⟨p, hp, _, _, M, hMne, hMsub, hMclosed, hMshift, hcontra⟩
  apply hcontra
  let N := hardyTwoClosure M
  have hNH : N ≤ hardyTwoSpace := hardyTwoClosure_le M
  have hNc : IsClosed (N : Set CircleL2) := (hardyTwoPart M).isClosed_topologicalClosure
  have hNs : ∀ g ∈ N, circleShift g ∈ N := fun _ hg ↦ hardyTwoClosure_shift hMshift hg
  obtain ⟨g, hg, hgn, hgo⟩ := exists_wandering hNH hNc hNs
    (hardyTwoClosure_nonzero hp hMne hMsub hMclosed hMshift)
  have hgu := wandering_unit_boundary hNH hNc hNs hg hgn hgo
  obtain ⟨hφ, hφB⟩ := inner_of_unit_boundary g (hNH hg) hgu
  have hφM := hardyTwoClosure_bounded_mem hp hMsub hMclosed hMshift hg hφB
  have hφne : hardyEval g ≠ 0 := by
    intro he
    have hzero : g = 0 := hardyEval_injective (he.trans (map_zero hardyEval).symm)
    simp [hzero] at hgn
  have hK := innerMultiplier_range_eq hNH hNc hNs hg hgo hgu
  exact ⟨hardyEval g, hφ, Set.Subset.antisymm
    (hp_subset_mul_inner hp hMsub hMclosed hMshift (hNH hg) hφne hgu hK hφB)
    (hp_mul_inner_subset hp hMsub hMclosed hMshift hφM hφB)⟩
