import OMAStatements.S_mo_401914

/-
Crux: ∀ (n : ℕ), 0 < n → ∀ (η : Space n → ℝ),
  ¬ (ContDiff ℝ ⊤ η ∧ HasCompactSupport η ∧
    (∀ x : Space n, 0 ≤ η x ∧ η x ≤ 1) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : Space n, x ∈ Metric.ball (0 : Space n) ρ → η x = 1).

The pinned cutoff requires real analyticity. The identity principle forces η
to be one everywhere, contradicting compact support in positive dimension.
-/

open MeasureTheory Filter
open scoped SchwartzMap FourierTransform ENNReal NNReal Topology ContDiff
open OMA.S_mo_401914

noncomputable section

private theorem no_analytic_cutoff (n : ℕ) (hn : 0 < n) (η : Space n → ℝ) :
    ¬ IsCutoff η := by
  rintro ⟨hη, hc, -, ρ, hρ, h_one⟩
  have he : η =ᶠ[𝓝 (0 : Space n)] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Space n) hρ] with x hx
    exact h_one x hx
  have ha : AnalyticOnNhd ℝ η Set.univ := hη.analyticOnNhd
  have hconst : η = fun _ ↦ (1 : ℝ) :=
    ha.eq_of_eventuallyEq (fun _ _ ↦ analyticAt_const) he
  obtain ⟨C, hC⟩ := hc.isBounded.exists_norm_le
  let x : Space n := EuclideanSpace.single ⟨0, hn⟩ (|C| + 1)
  have hx : x ∈ tsupport η := by
    apply subset_tsupport η
    change η x ≠ 0
    simp [hconst]
  have hbound := hC x hx
  have hxnorm : ‖x‖ = |C| + 1 := by
    simpa [x, EuclideanSpace.single, PiLp.norm_single] using abs_of_nonneg
      (show 0 ≤ |C| + 1 by positivity)
  rw [hxnorm] at hbound
  linarith [le_abs_self C]

private def frequencyBump : ContDiffBump (0 : Space 1) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def lowSymbol (x : Space 1) : ℂ := frequencyBump x

private def highSymbol (x : Space 1) : ℂ :=
  lowSymbol ((2 : ℝ)⁻¹ • x) - lowSymbol x

private theorem lowSymbol_one {x : Space 1} (hx : ‖x‖ ≤ 1) : lowSymbol x = 1 := by
  have hx' : x ∈ Metric.closedBall (0 : Space 1) frequencyBump.rIn := by
    simpa [Metric.mem_closedBall, dist_zero_right, frequencyBump] using hx
  simp [lowSymbol, frequencyBump.one_of_mem_closedBall hx']

private theorem lowSymbol_zero {x : Space 1} (hx : 2 ≤ ‖x‖) : lowSymbol x = 0 := by
  have hx' : frequencyBump.rOut ≤ dist x 0 := by
    simpa [dist_zero_right, frequencyBump] using hx
  simp [lowSymbol, frequencyBump.zero_of_le_dist hx']

private theorem lowSymbol_compact : HasCompactSupport lowSymbol :=
  frequencyBump.hasCompactSupport.comp_left Complex.ofReal_zero

private theorem lowSymbol_smooth : ContDiff ℝ ∞ lowSymbol :=
  Complex.ofRealCLM.contDiff.comp frequencyBump.contDiff

private theorem highSymbol_compact : HasCompactSupport highSymbol :=
  (lowSymbol_compact.comp_smul (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)).sub lowSymbol_compact

private theorem highSymbol_smooth : ContDiff ℝ ∞ highSymbol :=
  (lowSymbol_smooth.comp (by fun_prop)).sub lowSymbol_smooth

private theorem highSymbol_small {x : Space 1} (hx : ‖x‖ ≤ 1) : highSymbol x = 0 := by
  have hx' : ‖(2 : ℝ)⁻¹ • x‖ ≤ 1 := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      using (show (2 : ℝ)⁻¹ * ‖x‖ ≤ 1 by linarith)
  simp [highSymbol, lowSymbol_one hx, lowSymbol_one hx']

private theorem highSymbol_large {x : Space 1} (hx : 4 ≤ ‖x‖) : highSymbol x = 0 := by
  have hx' : 2 ≤ ‖(2 : ℝ)⁻¹ • x‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      using (show 2 ≤ (2 : ℝ)⁻¹ * ‖x‖ by linarith)
  simp [highSymbol, lowSymbol_zero hx', lowSymbol_zero (show 2 ≤ ‖x‖ by linarith)]

private theorem dyadicScale_succ (x : Space 1) (j : ℕ) :
    (2 : ℝ)⁻¹ • ((2 : ℝ) ^ (-(j : ℤ)) • x) =
      (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • x := by
  rw [smul_smul, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num),
    zpow_neg_one, mul_comm]

private theorem dyadic_partition (x : Space 1) :
    lowSymbol x + (∑' j : ℕ, highSymbol ((2 : ℝ) ^ (-(j : ℤ)) • x)) = 1 := by
  let scaled : ℕ → Space 1 := fun j ↦ (2 : ℝ) ^ (-(j : ℤ)) • x
  have ht : Tendsto scaled atTop (𝓝 0) := by
    have hp : Tendsto (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hx : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
    simpa only [scaled, zpow_neg, zpow_natCast, inv_pow, zero_smul] using hp.smul hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (Metric.ball_mem_nhds (0 : Space 1)
    (by norm_num : (0 : ℝ) < 1)))
  have hsmall (j : ℕ) (hj : N ≤ j) : ‖scaled j‖ ≤ 1 := by
    have h := hN j hj
    simp only [Metric.mem_ball, dist_zero_right] at h
    exact h.le
  have htel (m : ℕ) :
      (∑ j ∈ Finset.range m, highSymbol (scaled j)) = lowSymbol (scaled m) - lowSymbol x := by
    induction m with
    | zero => simp [scaled]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep : highSymbol (scaled m) = lowSymbol (scaled (m + 1)) - lowSymbol (scaled m) := by
        unfold highSymbol
        rw [dyadicScale_succ x m]
      rw [hstep]
      ring
  change lowSymbol x + (∑' j : ℕ, highSymbol (scaled j)) = 1
  rw [tsum_eq_sum (s := Finset.range N), htel, lowSymbol_one (hsmall N le_rfl)]
  · ring
  · intro j hj
    exact highSymbol_small (hsmall j (by simpa [Finset.mem_range, not_lt] using hj))

private def exampleLittlewoodPaley : LittlewoodPaley 1 where
  low := lowSymbol_compact.toSchwartzMap lowSymbol_smooth
  high := highSymbol_compact.toSchwartzMap highSymbol_smooth
  low_support := by
    refine ⟨2, by norm_num, ?_⟩
    change tsupport lowSymbol ⊆ Metric.closedBall 0 2
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    change lowSymbol x ≠ 0 at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge (fun h ↦ hx (lowSymbol_zero h))
  high_support := by
    refine ⟨1, 4, by norm_num, by norm_num, ?_⟩
    change tsupport highSymbol ⊆ {x : Space 1 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4}
    apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    intro x hx
    change highSymbol x ≠ 0 at hx
    exact ⟨le_of_not_ge (fun h ↦ hx (highSymbol_small h)),
      le_of_not_ge (fun h ↦ hx (highSymbol_large h))⟩
  partition := dyadic_partition

private theorem zero_mem_besov (L : LittlewoodPaley 1) : MemBesov L 1 1 1 0 := by
  have hlo (k : ℕ) : lowBlock L k (0 : Distribution 1) = 0 := by
    funext x
    rfl
  have hhi (j : ℤ) : dyadicBlock L j (0 : Distribution 1) = 0 := by
    funext x
    rfl
  constructor
  · simpa only [hlo, eLpNorm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 0))
  · simp [besovNorm, hhi]

private theorem zero_has_smooth_rep : HasSmoothRepresentative (0 : Distribution 1) := by
  refine ⟨fun _ ↦ 0, contDiff_const, ?_⟩
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401914.main) := by
  intro h
  obtain ⟨η, hη, -⟩ :=
    h 1 (by norm_num) exampleLittlewoodPaley 1 (by norm_num) 1 1 le_rfl le_rfl 0
      (zero_mem_besov exampleLittlewoodPaley) zero_has_smooth_rep
  exact no_analytic_cutoff 1 (by norm_num) η hη
