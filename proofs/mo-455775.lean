import OMAStatements.S_mo_455775

/- Crux: For every N : ℕ with 2 ≤ N, every s : ℝ with 0 < s < 1, and
every φ : Space N → ℝ that is smooth and compactly supported, the function
fractionalLaplacianOnTest s φ is continuous and there exists B : ℝ with
∀ x : Space N, ‖fractionalLaplacianOnTest s φ x‖ ≤ B.
The uniform estimate is obtained from the quadratic second difference
near the singularity and the uniform bound on φ away from it. -/

open OMA.S_mo_455775 Filter MeasureTheory Metric Set
open scoped Topology

private lemma second_difference_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : E, ‖2 * φ x - φ (x + y) - φ (x - y)‖ ≤
      B * ‖y‖ ^ 2 := by
  have hφ' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) :=
    hφ.fderiv_right (by simp)
  have hc₁ : HasCompactSupport (fderiv ℝ φ) := hc.fderiv (𝕜 := ℝ)
  have hc₂ : HasCompactSupport (fderiv ℝ (fderiv ℝ φ)) := hc₁.fderiv (𝕜 := ℝ)
  have hcont₂ : Continuous (fderiv ℝ (fderiv ℝ φ)) := hφ'.continuous_fderiv (by simp)
  have hbdd : ∃ B : ℝ, ∀ z : E, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ B :=
    HasCompactSupport.exists_bound_of_continuous
      (α := E) (E := E →L[ℝ] (E →L[ℝ] ℝ)) (f := fderiv ℝ (fderiv ℝ φ)) hc₂ hcont₂
  obtain ⟨B, hB⟩ := hbdd
  have hB₀ : 0 ≤ B :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ φ) (0 : E))).trans (hB 0)
  have hLip (u v : E) : ‖fderiv ℝ φ v - fderiv ℝ φ u‖ ≤ B * ‖v - u‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fderiv ℝ φ) (C := B)
      (fun z _ => hφ'.differentiable (by simp) z)
      (fun z _ => hB z) (mem_univ u) (mem_univ v)
  refine ⟨2 * B, by positivity, fun x y => ?_⟩
  let g (z : E) := 2 * φ x - φ (x + z) - φ (x - z)
  have hg (z : E) :
      HasFDerivAt g (fderiv ℝ φ (x - z) - fderiv ℝ φ (x + z)) z := by
    have hp : HasFDerivAt (fun w : E => x + w)
        (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).const_add x
    have hm : HasFDerivAt (fun w : E => x - w)
        (-ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).const_sub x
    have h₁ : HasFDerivAt (fun w : E => φ (x + w)) (fderiv ℝ φ (x + z)) z := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        (hφ.differentiable (by simp) (x + z)).hasFDerivAt.comp z hp
    have h₂ : HasFDerivAt (fun w : E => φ (x - w)) (-fderiv ℝ φ (x - z)) z := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] using
        (hφ.differentiable (by simp) (x - z)).hasFDerivAt.comp z hm
    have hd' : -fderiv ℝ φ (x + z) - -fderiv ℝ φ (x - z) =
        fderiv ℝ φ (x - z) - fderiv ℝ φ (x + z) := by abel
    have h₃ := (h₁.const_sub (2 * φ x)).sub h₂
    rw [hd'] at h₃
    exact h₃
  have hd (z : E) (hz : z ∈ closedBall (0 : E) ‖y‖) :
      ‖fderiv ℝ g z‖ ≤ 2 * B * ‖y‖ := by
    have hs : (x - z) - (x + z) = -(2 : ℝ) • z := by rw [neg_smul, two_smul]; abel
    rw [(hg z).fderiv]
    calc
      _ ≤ B * ‖(x - z) - (x + z)‖ := hLip _ _
      _ = 2 * B * ‖z‖ := by rw [hs, norm_smul]; norm_num; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_zero_right] using hz)
        (by positivity)
  have hn := (convex_closedBall (0 : E) ‖y‖).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := g) (C := 2 * B * ‖y‖) (x := (0 : E)) (y := y)
    (fun z _ => (hg z).differentiableAt) hd (by simp) (by simp [mem_closedBall])
  have hg₀ : g 0 = 0 := by simp [g]; ring
  rw [hg₀, sub_zero, sub_zero] at hn
  simpa [g, pow_two, mul_assoc] using hn

private lemma tail_power_bound {a r : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) :
    r ^ (-a) ≤ (2 : ℝ) ^ (a / 2) * (1 + r ^ 2) ^ (-a / 2) := by
  have hr₀ : 0 ≤ r := by linarith
  have h : 1 ≤ r ^ 2 := by nlinarith
  calc
    r ^ (-a) = (r ^ (2 : ℕ)) ^ (-a / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀]
      norm_num
      ring_nf
    _ ≤ ((1 + r ^ 2) / 2) ^ (-a / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
      rw [show -(-a / 2) = a / 2 by ring, mul_comm]

private lemma fractional_test_bounded_continuous {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) {φ : Space N → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Continuous (fractionalLaplacianOnTest s φ) ∧
    ∃ B : ℝ, ∀ x : Space N, ‖fractionalLaplacianOnTest s φ x‖ ≤ B := by
  let a : ℝ := (N : ℝ) + 2 * s
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hdim : Module.finrank ℝ (Space N) = N := by simp [finrank_euclideanSpace]
  have haN : (Module.finrank ℝ (Space N) : ℝ) < a := by rw [hdim]; dsimp [a]; linarith
  obtain ⟨B, hB, hdiff⟩ := second_difference_bound hφ hc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let D (y : Space N) : ℝ :=
    if ‖y‖ < 1 then B * ‖y‖ ^ (2 - a)
    else (4 * M * (2 : ℝ) ^ (a / 2)) * (1 + ‖y‖ ^ 2) ^ (-a / 2)
  have hDm : Measurable D := by
    apply Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
    · exact (continuous_norm.measurable.pow_const _).const_mul _
    · exact ((measurable_const.add (continuous_norm.measurable.pow_const (2 : ℕ))).pow_const _).const_mul _
  have hDi₁ : IntegrableOn D (ball (0 : Space N) 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := B) (α := a - 2) (by omega)
      ?_ ?_ hDm.aestronglyMeasurable
    · rw [hdim]
      dsimp [a]
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hy' : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
      simp [D, hy', Real.norm_eq_abs, abs_of_nonneg hB, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        show -(a - 2) = 2 - a by ring]
  have hDi₂ : IntegrableOn D (ball (0 : Space N) 1)ᶜ := by
    refine ((integrable_rpow_neg_one_add_norm_sq haN).const_mul
      (4 * M * (2 : ℝ) ^ (a / 2))).integrableOn.mono' hDm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hy' : ¬ ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
    simp only [D, if_neg hy']
    exact le_of_eq (Real.norm_of_nonneg (by positivity))
  have hDi : Integrable D := integrableOn_univ.mp (by simpa using hDi₁.union hDi₂)
  let K (x y : Space N) : ℝ :=
    (2 * φ x - φ (x + y) - φ (x - y)) / ‖y‖ ^ a
  have hm (x : Space N) : Measurable (K x) := by
    refine Measurable.div ?_ (continuous_norm.measurable.pow_const _)
    exact (show Continuous (fun y => 2 * φ x - φ (x + y) - φ (x - y)) by fun_prop).measurable
  have hk (x y : Space N) : ‖K x y‖ ≤ D y := by
    rw [show ‖K x y‖ = ‖2 * φ x - φ (x + y) - φ (x - y)‖ / ‖y‖ ^ a by
      simp [K, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]]
    by_cases hy : ‖y‖ < 1
    · simp only [D, if_pos hy]
      by_cases hy₀ : y = 0
      · simp [hy₀, Real.zero_rpow (show a ≠ 0 by dsimp [a]; positivity)]
        positivity
      · calc
          _ ≤ (B * ‖y‖ ^ 2) / ‖y‖ ^ a :=
            div_le_div_of_nonneg_right (hdiff x y) (Real.rpow_nonneg (norm_nonneg _) _)
          _ = _ := by
            rw [mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_sub (norm_pos_iff.mpr hy₀)]
            norm_num
    · simp only [D, if_neg hy]
      have hsum : ‖2 * φ x - φ (x + y) - φ (x - y)‖ ≤ 4 * M := by
        calc
          _ ≤ ‖2 * φ x - φ (x + y)‖ + ‖φ (x - y)‖ := norm_sub_le _ _
          _ ≤ (‖2 * φ x‖ + ‖φ (x + y)‖) + ‖φ (x - y)‖ :=
            add_le_add_left (norm_sub_le _ _) _
          _ ≤ 4 * M := by
            rw [norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num]
            linarith [hM x, hM (x + y), hM (x - y)]
      calc
        _ ≤ (4 * M) / ‖y‖ ^ a :=
          div_le_div_of_nonneg_right hsum (Real.rpow_nonneg (norm_nonneg _) _)
        _ = (4 * M) * ‖y‖ ^ (-a) := by rw [Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
        _ ≤ (4 * M) * ((2 : ℝ) ^ (a / 2) * (1 + ‖y‖ ^ 2) ^ (-a / 2)) :=
          mul_le_mul_of_nonneg_left (tail_power_bound ha (le_of_not_gt hy)) (by positivity)
        _ = _ := by ring
  have hcont : Continuous (fun x => ∫ y, K x y) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    apply tendsto_integral_filter_of_dominated_convergence D
      (Eventually.of_forall fun z => (hm z).aestronglyMeasurable)
      (Eventually.of_forall fun z => Eventually.of_forall (hk z)) hDi
    refine Eventually.of_forall fun y => Continuous.continuousAt ?_
    exact (show Continuous (fun z => (2 * φ z - φ (z + y) - φ (z - y)) / ‖y‖ ^ a) by
      fun_prop)
  refine ⟨continuous_const.mul hcont, ‖fractionalLaplacianConstant N s / 2‖ * ∫ y, D y, fun x => ?_⟩
  rw [fractionalLaplacianOnTest, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le hDi (Eventually.of_forall (hk x))) (norm_nonneg _)

private lemma space_finrank (N : ℕ) : Module.finrank ℝ (Space N) = N := by
  simp [finrank_euclideanSpace]

private lemma solution_integrable {N : ℕ} {s p : ℝ} {U : Space N → ℝ}
    (hs : 0 < s) (hU : IsRadialSolution s p U) (hdecay : HasTwoSidedDecay s U) :
    Integrable U := by
  obtain ⟨c, C, hc, hcC, hdecay⟩ := hdecay
  have hC : 0 ≤ C := by linarith
  let a : ℝ := (N : ℝ) + 2 * s
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have haN : (Module.finrank ℝ (Space N) : ℝ) < a := by
    rw [space_finrank]; dsimp [a]; linarith
  refine ((integrable_rpow_neg_one_add_norm_sq haN).const_mul
    (C * (2 : ℝ) ^ (a / 2))).mono' hU.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hU.positive x).le]
  refine (hdecay x).2.trans ?_
  change C / (1 + ‖x‖ ^ a) ≤ C * (2 : ℝ) ^ (a / 2) * (1 + ‖x‖ ^ 2) ^ (-a / 2)
  rw [mul_assoc]
  by_cases hx : 1 ≤ ‖x‖
  · calc
      _ ≤ C / ‖x‖ ^ a :=
        div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
      _ = C * ‖x‖ ^ (-a) := by rw [Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (tail_power_bound ha hx) hC
  · have hx' : 1 + ‖x‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg x]
    calc
      _ ≤ C / 1 := div_le_div_of_nonneg_left hC zero_lt_one
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
      _ = C * ((2 : ℝ) ^ (a / 2) * (2 : ℝ) ^ (-a / 2)) := by
        rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        simp [show a / 2 + -a / 2 = 0 by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hx' (by linarith)) (by positivity)) hC

private lemma fractional_test_at_zero {N : ℕ} {s : ℝ} {φ : Space N → ℝ} (hφ : φ 0 = 0)
    (hi : Integrable (fun y : Space N => φ y / ‖y‖ ^ ((N : ℝ) + 2 * s))) :
    fractionalLaplacianOnTest s φ 0 =
      -fractionalLaplacianConstant N s * (∫ y : Space N, φ y / ‖y‖ ^ ((N : ℝ) + 2 * s)) := by
  let k (y : Space N) := φ y / ‖y‖ ^ ((N : ℝ) + 2 * s)
  have hik : Integrable k := hi
  have hneg : Integrable (fun y => k (-y)) := by
    exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hik
  have he (y : Space N) :
      (2 * φ 0 - φ (0 + y) - φ (0 - y)) / ‖y‖ ^ ((N : ℝ) + 2 * s) =
        -(k y + k (-y)) := by
    simp [k, hφ, add_div, ← neg_div, sub_eq_add_neg, add_comm]
  calc
    fractionalLaplacianOnTest s φ 0 =
        (fractionalLaplacianConstant N s / 2) * ∫ y : Space N, -(k y + k (-y)) := by
      unfold fractionalLaplacianOnTest
      apply congrArg (fun t : ℝ => (fractionalLaplacianConstant N s / 2) * t)
      exact integral_congr_ae (Eventually.of_forall he)
    _ = _ := by
      rw [integral_neg, integral_add hik hneg, integral_neg_eq_self]
      ring

private lemma fractional_test_scale {N : ℕ} (s : ℝ) (φ : Space N → ℝ)
    {R : ℝ} (hR : 0 < R) (x : Space N) :
    fractionalLaplacianOnTest s (fun z => φ (R⁻¹ • z)) x =
      R ^ (-(2 * s)) * fractionalLaplacianOnTest s φ (R⁻¹ • x) := by
  let a : ℝ := (N : ℝ) + 2 * s
  let F (y : Space N) :=
    (2 * φ (R⁻¹ • x) - φ (R⁻¹ • x + y) - φ (R⁻¹ • x - y)) / ‖y‖ ^ a
  have hRa : 0 < R ^ (-a) := Real.rpow_pos_of_pos hR _
  have he (y : Space N) :
      (2 * φ (R⁻¹ • x) - φ (R⁻¹ • (x + y)) - φ (R⁻¹ • (x - y))) / ‖y‖ ^ a =
        R ^ (-a) * F (R⁻¹ • y) := by
    have hn : ‖R⁻¹ • y‖ ^ a = R ^ (-a) * ‖y‖ ^ a := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg _), ← one_div R,
        Real.div_rpow zero_le_one hR.le, Real.one_rpow, one_div, Real.rpow_neg hR.le]
    simp only [F, hn, smul_add, smul_sub]
    rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hRa.ne']
  simp only [fractionalLaplacianOnTest]
  change (_ * ∫ y : Space N, _ / ‖y‖ ^ a) = R ^ (-(2 * s)) * (_ * ∫ y, F y)
  simp_rw [he, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg _ F _ (hR := inv_nonneg.mpr hR.le),
    space_finrank, inv_pow, inv_inv, smul_eq_mul, ← Real.rpow_natCast]
  have hpow : R ^ (-a) * R ^ (N : ℝ) = R ^ (-(2 * s)) := by
    rw [← Real.rpow_add hR]
    congr 1
    dsimp [a]
    ring
  rw [← hpow]
  ring

set_option maxHeartbeats 1000000 in
private lemma weak_annular_moment {N : ℕ} (hN : 2 ≤ N) {s p : ℝ} (hs : 0 < s)
    (hs₁ : s < 1) {U : Space N → ℝ} (hU : IsRadialSolution s p U) (hUi : Integrable U)
    {φ : Space N → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hφ₀ : φ 0 = 0) (hi : Integrable (fun z : Space N => φ z / ‖z‖ ^ ((N : ℝ) + 2 * s))) :
    Tendsto (fun R : ℝ => R ^ ((N : ℝ) + 2 * s) *
      ∫ z : Space N, (U (R • z) - U (R • z) ^ p) * φ z) atTop
      (𝓝 ((fractionalLaplacianConstant N s * ∫ x : Space N, U x) *
        ∫ z : Space N, φ z / ‖z‖ ^ ((N : ℝ) + 2 * s))) := by
  let a : ℝ := (N : ℝ) + 2 * s
  let A := fractionalLaplacianOnTest s φ
  let W (x : Space N) := U x - U x ^ p
  let D (R : ℝ) (x : Space N) := U x * A (R⁻¹ • x)
  obtain ⟨hA, B, hB⟩ := fractional_test_bounded_continuous hN hs hs₁ hφ hc
  have hDc (R : ℝ) : Continuous (D R) :=
    hU.continuous.mul (hA.comp (show Continuous (fun x : Space N => R⁻¹ • x) by fun_prop))
  have hDb (R : ℝ) (x : Space N) : ‖D R x‖ ≤ B * ‖U x‖ := by
    rw [show D R x = U x * A (R⁻¹ • x) from rfl, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg (U x))).trans_eq (mul_comm _ _)
  have hDint := hUi.norm.const_mul B
  have hDi (R : ℝ) : Integrable (D R) :=
    hDint.mono' (hDc R).aestronglyMeasurable (Eventually.of_forall (hDb R))
  have hDlim : Tendsto (fun R : ℝ => ∫ x, D R x) atTop (𝓝 (∫ x, U x * A 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => B * ‖U x‖)
      (Eventually.of_forall fun R => (hDc R).aestronglyMeasurable)
      (Eventually.of_forall fun R => Eventually.of_forall (hDb R)) hDint
    refine Eventually.of_forall fun x => ?_
    have h₀ : Tendsto (fun R : ℝ => R⁻¹ • x) atTop (𝓝 (0 : Space N)) := by
      simpa using (tendsto_inv_atTop_zero.smul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => x) atTop (𝓝 x)))
    exact tendsto_const_nhds.mul (hA.continuousAt.tendsto.comp h₀)
  have hUp : Continuous (fun x => U x ^ p) :=
    hU.continuous.rpow_const fun x => Or.inl (hU.positive x).ne'
  have hevent :
      (fun R : ℝ => R ^ a * ∫ z : Space N, W (R • z) * φ z) =ᶠ[atTop]
        (fun R : ℝ => -(∫ x, D R x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    let ψ (x : Space N) := φ (R⁻¹ • x)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      hφ.comp (show ContDiff ℝ (⊤ : ℕ∞) (fun x : Space N => R⁻¹ • x) by fun_prop)
    have hψc : HasCompactSupport ψ :=
      hc.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))
    have hi₁ : Integrable (fun x => U x * ψ x) :=
      (hU.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
    have hi₂ : Integrable (fun x => U x ^ p * ψ x) :=
      (hUp.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
    have he := hU.equation ψ hψ hψc
    have he₁ : (fun x => U x * (fractionalLaplacianOnTest s ψ x + ψ x)) =
        (fun x => R ^ (-(2 * s)) * D R x + U x * ψ x) := by
      funext x
      rw [show ψ = (fun z => φ (R⁻¹ • z)) from rfl, fractional_test_scale s φ hR]
      dsimp [D, A]
      ring
    rw [he₁, integral_add ((hDi R).const_mul _) hi₁, integral_const_mul] at he
    change R ^ (-(2 * s)) * (∫ x, D R x) + (∫ x, U x * ψ x) =
      (∫ x, U x ^ p * ψ x) at he
    have hW : (∫ x, W x * ψ x) = -(R ^ (-(2 * s)) * ∫ x, D R x) := by
      calc
        _ = (∫ x, U x * ψ x) - ∫ x, U x ^ p * ψ x := by
          simpa only [W, sub_mul] using integral_sub hi₁ hi₂
        _ = (∫ x, U x * ψ x) - (R ^ (-(2 * s)) * (∫ x, D R x) + ∫ x, U x * ψ x) := by
          rw [he]
        _ = _ := by ring
    have hchange : (∫ z : Space N, W (R • z) * φ z) =
        (R ^ N)⁻¹ * ∫ x, W x * ψ x := by
      simpa [ψ, smul_smul, inv_mul_cancel₀ hR.ne', space_finrank, smul_eq_mul] using
        Measure.integral_comp_smul_of_nonneg volume (fun x => W x * ψ x) R (hR := hR.le)
    have hpow : R ^ a * (R ^ N)⁻¹ = R ^ (2 * s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
      congr 1
      dsimp [a]
      ring
    change R ^ a * (∫ z : Space N, W (R • z) * φ z) = _
    rw [hchange, ← mul_assoc, hpow, hW]
    calc
      _ = -(R ^ (2 * s) * R ^ (-(2 * s))) * ∫ x, D R x := by ring
      _ = _ := by rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]; ring
  have htarget : -(∫ x, U x * A 0) =
      (fractionalLaplacianConstant N s * ∫ x : Space N, U x) *
        ∫ z : Space N, φ z / ‖z‖ ^ a := by
    rw [integral_mul_const, show A 0 = _ from fractional_test_at_zero hφ₀ hi]
    ring
  rw [← htarget]
  exact hDlim.neg.congr' hevent.symm

private lemma annular_test {N : ℕ} {e : Space N} (he : ‖e‖ = 1) {b : ℝ} (hb : 1 < b) :
    ∃ φ : Space N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≠ 0 → 1 < ‖z‖ ∧ ‖z‖ < b) ∧ 0 < ∫ z, φ z := by
  let center : Space N := ((1 + b) / 2) • e
  let φ : ContDiffBump center :=
    { rIn := (b - 1) / 4
      rOut := (b - 1) / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hcenter : ‖center‖ = (1 + b) / 2 := by
    rw [show center = ((1 + b) / 2) • e from rfl, norm_smul, he, mul_one,
      Real.norm_of_nonneg (by linarith)]
  refine ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.nonneg', ?_, φ.integral_pos⟩
  intro z hz
  have hz' : z ∈ Function.support (φ : Space N → ℝ) := hz
  rw [φ.support_eq] at hz'
  have hd : ‖z - center‖ < (b - 1) / 2 := by simpa [dist_eq_norm, φ] using hz'
  have h₁ := norm_sub_norm_le center z
  rw [norm_sub_rev, hcenter] at h₁
  have h₂ := norm_sub_norm_le z center
  rw [hcenter] at h₂
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
private lemma recover_radial_limit {N : ℕ} {e : Space N} (he : ‖e‖ = 1)
    {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) {w : ℝ → ℝ} (hw : Continuous w)
    (hmono : ∃ R₀ : ℝ, ∀ r t : ℝ, R₀ ≤ r → r ≤ t → w t ≤ w r)
    (hmoment : ∀ φ : Space N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      φ 0 = 0 → Integrable (fun z => φ z / ‖z‖ ^ a) →
      Tendsto (fun R : ℝ => R ^ a * ∫ z, w (R * ‖z‖) * φ z) atTop
        (𝓝 (L * ∫ z, φ z / ‖z‖ ^ a))) :
    Tendsto (fun R : ℝ => R ^ a * w R) atTop (𝓝 L) := by
  obtain ⟨R₀, hmono⟩ := hmono
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : ContinuousAt (fun b : ℝ => b ^ a) 1 :=
    continuousAt_id.rpow_const (Or.inl one_ne_zero)
  have hl : Tendsto (fun b : ℝ => L / b ^ a) (𝓝[Set.Ioi 1] 1) (𝓝 L) := by
    have h : ContinuousAt (fun b : ℝ => L / b ^ a) 1 :=
      (continuousAt_const : ContinuousAt (fun _ : ℝ => L) 1).div hp (by simp)
    simpa only [Real.one_rpow, div_one] using
      h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hu : Tendsto (fun b : ℝ => b ^ a * L) (𝓝[Set.Ioi 1] 1) (𝓝 L) := by
    have h : ContinuousAt (fun b : ℝ => b ^ a * L) 1 :=
      hp.mul (continuousAt_const : ContinuousAt (fun _ : ℝ => L) 1)
    simpa only [Real.one_rpow, one_mul] using
      h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hb_mem : ∀ᶠ b : ℝ in 𝓝[Set.Ioi 1] 1, b ∈ Set.Ioi 1 := self_mem_nhdsWithin
  have hb_event : ∀ᶠ b : ℝ in 𝓝[Set.Ioi 1] 1,
      b ∈ Set.Ioi 1 ∧ L - ε < L / b ^ a ∧ b ^ a * L < L + ε :=
    hb_mem.and ((tendsto_order.mp hl).1 _ (by linarith) |>.and
      ((tendsto_order.mp hu).2 _ (by linarith)))
  obtain ⟨b, hb, hbLower, hbUpper⟩ := hb_event.exists
  have hb₁ : 1 < b := hb
  have hb₀ : 0 < b := by linarith
  obtain ⟨φ, hφ, hφc, hφp, hφs, hJ⟩ := annular_test he hb₁
  let J : ℝ := ∫ z, φ z
  let I : ℝ := ∫ z, φ z / ‖z‖ ^ a
  let M (r : ℝ) : ℝ := r ^ a * ∫ z, w (r * ‖z‖) * φ z
  have hφ₀ : φ 0 = 0 := by
    by_contra hn
    exact (not_lt_of_ge (by simp : ‖(0 : Space N)‖ ≤ 1)) (hφs 0 hn).1
  have hJi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hcompare (z : Space N) :
      φ z / b ^ a ≤ φ z / ‖z‖ ^ a ∧ φ z / ‖z‖ ^ a ≤ φ z := by
    by_cases hz : φ z = 0
    · simp [hz]
    · obtain ⟨hz₁, hz₂⟩ := hφs z hz
      have hz₀ : 0 < ‖z‖ := by linarith
      constructor
      · exact div_le_div_of_nonneg_left (hφp z) (Real.rpow_pos_of_pos hz₀ _)
          (Real.rpow_le_rpow (norm_nonneg _) hz₂.le ha)
      · calc
          _ ≤ φ z / (1 : ℝ) := div_le_div_of_nonneg_left (hφp z) zero_lt_one
            (by simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hz₁.le ha)
          _ = _ := div_one _
  have hIi : Integrable (fun z => φ z / ‖z‖ ^ a) := by
    refine hJi.mono' (hφ.continuous.measurable.div
      (continuous_norm.measurable.pow_const a)).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
    simpa only [Real.norm_of_nonneg (div_nonneg (hφp z) (Real.rpow_nonneg (norm_nonneg _) _))]
      using (hcompare z).2
  have hIJ : J / b ^ a ≤ I ∧ I ≤ J := by
    refine ⟨?_, integral_mono hIi hJi (fun z => (hcompare z).2)⟩
    rw [← integral_div]
    exact integral_mono (hJi.div_const _) hIi (fun z => (hcompare z).1)
  have hlim : Tendsto (fun r => M r / J) atTop (𝓝 (L * I / J)) :=
    (hmoment φ hφ hφc hφ₀ hIi).div_const J
  have hlimLo : L / b ^ a ≤ L * I / J := by
    apply (le_div_iff₀ hJ).mpr
    calc
      _ = L * (J / b ^ a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hIJ.1 hL
  have hlimHi : L * I / J ≤ L := by
    apply (div_le_iff₀ hJ).mpr
    exact mul_le_mul_of_nonneg_left hIJ.2 hL
  have hbounds : ∀ᶠ r : ℝ in atTop,
      r ^ a * w (b * r) ≤ M r / J ∧ M r / J ≤ r ^ a * w r := by
    filter_upwards [eventually_ge_atTop R₀, eventually_gt_atTop (0 : ℝ)] with r hr₀ hr
    have hi : Integrable (fun z : Space N => w (r * ‖z‖) * φ z) :=
      ((hw.comp (show Continuous (fun z : Space N => r * ‖z‖) by fun_prop)).mul
        hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have hcomp (z : Space N) :
        w (b * r) * φ z ≤ w (r * ‖z‖) * φ z ∧ w (r * ‖z‖) * φ z ≤ w r * φ z := by
      by_cases hz : φ z = 0
      · simp [hz]
      · obtain ⟨hz₁, hz₂⟩ := hφs z hz
        have h₁ : r ≤ r * ‖z‖ := by
          simpa using mul_le_mul_of_nonneg_left hz₁.le hr.le
        have h₂ : r * ‖z‖ ≤ b * r := by
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hz₂.le hr.le
        exact ⟨mul_le_mul_of_nonneg_right (hmono _ _ (hr₀.trans h₁) h₂) (hφp z),
          mul_le_mul_of_nonneg_right (hmono _ _ hr₀ h₁) (hφp z)⟩
    have h₁ := integral_mono (hJi.const_mul (w (b * r))) hi (fun z => (hcomp z).1)
    have h₂ := integral_mono hi (hJi.const_mul (w r)) (fun z => (hcomp z).2)
    rw [integral_const_mul] at h₁ h₂
    refine ⟨(le_div_iff₀ hJ).mpr ?_, (div_le_iff₀ hJ).mpr ?_⟩
    · simpa only [M, mul_assoc] using mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hr.le a)
    · simpa only [M, mul_assoc] using mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hr.le a)
  have hscale : Tendsto (fun r : ℝ => r / b) atTop atTop := tendsto_id.atTop_div_const hb₀
  have hup : Tendsto (fun r : ℝ => b ^ a * (M (r / b) / J)) atTop
      (𝓝 (b ^ a * (L * I / J))) :=
    tendsto_const_nhds.mul (hlim.comp hscale)
  have hevLower := (tendsto_order.mp hlim).1 (L - ε) (hbLower.trans_le hlimLo)
  have hevUpper := (tendsto_order.mp hup).2 (L + ε)
    ((mul_le_mul_of_nonneg_left hlimHi (Real.rpow_nonneg hb₀.le a)).trans_lt hbUpper)
  filter_upwards [hevLower, hevUpper, hbounds, hscale.eventually hbounds,
    eventually_gt_atTop (0 : ℝ)] with r hlow hupp hbnd hbnd' hr
  have hrb : b * (r / b) = r := by field_simp
  have hpow : r ^ a = b ^ a * (r / b) ^ a := by
    rw [Real.div_rpow hr.le hb₀.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hb₀ a).ne']
  have hhigh : r ^ a * w r < L + ε := by
    calc
      _ = b ^ a * ((r / b) ^ a * w (b * (r / b))) := by rw [hrb, hpow, mul_assoc]
      _ ≤ b ^ a * (M (r / b) / J) :=
        mul_le_mul_of_nonneg_left hbnd'.1 (Real.rpow_nonneg hb₀.le a)
      _ < _ := hupp
  have hlow' := hlow.trans_le hbnd.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hlow', hhigh]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_455775.main := by
  intro N hN s p hs hp U hU _ hdecay
  have hs₀ : 0 < s := hs.1
  let a : ℝ := (N : ℝ) + 2 * s
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let L : ℝ := fractionalLaplacianConstant N s * ∫ x : Space N, U x
  have hc : 0 ≤ fractionalLaplacianConstant N s := by
    unfold fractionalLaplacianConstant
    exact div_nonneg
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hs.1.le)
        (Real.Gamma_pos_of_pos (by positivity)).le)
      (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by linarith [hs.2])).le)
  have hL : 0 ≤ L := mul_nonneg hc (integral_nonneg fun x => (hU.positive x).le)
  have hUi := solution_integrable hs.1 hU hdecay
  let e : Space N := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_single]
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • e‖ = r := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr]
  let u (r : ℝ) : ℝ := U (r • e)
  let g (v : ℝ) : ℝ := v - v ^ p
  let w (r : ℝ) : ℝ := g (u r)
  have hu : Continuous u := hU.continuous.comp (show Continuous (fun r : ℝ => r • e) by fun_prop)
  have hg : Continuous g := continuous_id.sub
    (continuous_id.rpow_const fun _ => Or.inr (by linarith [hp.1]))
  have hw : Continuous w := hg.comp hu
  have hray : Tendsto (fun r : ℝ => r • e) atTop (atRadialInfinity N) := by
    apply tendsto_comap_iff.mpr
    exact tendsto_id.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact (hnorm r hr).symm)
  have huvan : Tendsto u atTop (𝓝 0) := hU.vanishes.comp hray
  have hpu : 0 < p := by linarith [hp.1]
  have hp' : 0 < p - 1 := sub_pos.mpr hp.1
  let δ : ℝ := p⁻¹ ^ (p - 1)⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (inv_pos.mpr hpu) _
  have hδpow : δ ^ (p - 1) = p⁻¹ := by
    change (p⁻¹ ^ (p - 1)⁻¹) ^ (p - 1) = p⁻¹
    rw [← Real.rpow_mul (inv_nonneg.mpr hpu.le), inv_mul_cancel₀ hp'.ne', Real.rpow_one]
  have hgd (v : ℝ) : HasDerivAt g (1 - p * v ^ (p - 1)) v :=
    (hasDerivAt_id v).sub (Real.hasDerivAt_rpow_const (Or.inr hp.1.le))
  have hgm : MonotoneOn g (Ioo 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hg.continuousOn
      (fun v _ => (hgd v).differentiableAt.differentiableWithinAt) ?_
    intro v hv
    rw [interior_Ioo] at hv
    rw [(hgd v).deriv]
    apply sub_nonneg.mpr
    calc
      _ ≤ p * δ ^ (p - 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv.1.le hv.2.le hp'.le) hpu.le
      _ = _ := by rw [hδpow, mul_inv_cancel₀ hpu.ne']
  have hmono : ∃ R₀ : ℝ, ∀ r t : ℝ, R₀ ≤ r → r ≤ t → w t ≤ w r := by
    have hev := (tendsto_order.mp huvan).2 δ hδ
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
    refine ⟨max 0 R₀, fun r t hr hrt => ?_⟩
    have hr₀ : 0 ≤ r := (le_max_left _ _).trans hr
    have hr' : R₀ ≤ r := (le_max_right _ _).trans hr
    have hut : u t ≤ u r := by
      rcases hrt.lt_or_eq with hlt | rfl
      · apply (hU.decreasing (r • e) (t • e) ?_).le
        rwa [hnorm r hr₀, hnorm t (hr₀.trans hrt)]
      · exact le_rfl
    exact hgm ⟨hU.positive _, hR₀ _ (hr'.trans hrt)⟩ ⟨hU.positive _, hR₀ _ hr'⟩ hut
  have hmoment (φ : Space N → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
      (hφ₀ : φ 0 = 0) (hi : Integrable (fun z => φ z / ‖z‖ ^ a)) :
      Tendsto (fun r : ℝ => r ^ a * ∫ z, w (r * ‖z‖) * φ z) atTop
        (𝓝 (L * ∫ z, φ z / ‖z‖ ^ a)) := by
    apply (weak_annular_moment hN hs.1 hs.2 hU hUi hφ hφc hφ₀ hi).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hrad (z : Space N) : u (r * ‖z‖) = U (r • z) := by
      apply hU.radial
      rw [hnorm _ (mul_nonneg hr (norm_nonneg z)), norm_smul, Real.norm_of_nonneg hr]
    apply congrArg (fun t : ℝ => r ^ a * t)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (U (r • z) - U (r • z) ^ p) * φ z =
      (u (r * ‖z‖) - u (r * ‖z‖) ^ p) * φ z
    rw [hrad]
  have hWlim := recover_radial_limit he ha hL hw hmono hmoment
  have hsmall : Tendsto (fun r => u r ^ (p - 1)) atTop (𝓝 0) := by
    have hpow : ContinuousAt (fun t : ℝ => t ^ (p - 1)) 0 :=
      continuousAt_id.rpow_const (Or.inr hp'.le)
    simpa only [Function.comp_def, Real.zero_rpow hp'.ne'] using hpow.tendsto.comp huvan
  have hden : Tendsto (fun r => 1 - u r ^ (p - 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hsmall :
      Tendsto (fun r => 1 - u r ^ (p - 1)) atTop (𝓝 (1 - 0)))
  have hweighted : Tendsto (fun r : ℝ => r ^ a * u r) atTop (𝓝 L) := by
    have hquot := hWlim.div hden (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [div_one] at hquot
    apply hquot.congr'
    filter_upwards [(tendsto_order.mp hden).1 0 zero_lt_one] with r hr
    have hprod : u r ^ p = u r * u r ^ (p - 1) := by
      calc
        _ = u r ^ (1 + (p - 1)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add (hU.positive _), Real.rpow_one]
    change r ^ a * (u r - u r ^ p) / (1 - u r ^ (p - 1)) = r ^ a * u r
    rw [hprod]
    exact (div_eq_iff hr.ne').mpr (by ring)
  have hnormlim : Tendsto (fun x : Space N => ‖x‖) (atRadialInfinity N) atTop := tendsto_comap
  have hlim : Tendsto (fun r : ℝ => u r + r ^ a * u r) atTop (𝓝 L) := by
    simpa using huvan.add hweighted
  refine ⟨L, (hlim.comp hnormlim).congr' (Eventually.of_forall fun x => ?_)⟩
  have hux : u ‖x‖ = U x := hU.radial _ _ (hnorm ‖x‖ (norm_nonneg x))
  change u ‖x‖ + ‖x‖ ^ a * u ‖x‖ = (1 + ‖x‖ ^ a) * U x
  rw [hux, add_mul, one_mul]
