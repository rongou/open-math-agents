import OMAStatements.S_mo_461433

section

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_461433.main := by
  intro X _ _ _ _ A hA μ _
  let S : Set ℝ :=
    {r : ℝ | ∃ f : C(X, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ A, f x = 1) ∧ r = ∫ x, f x ∂μ}
  have hS_ne : S.Nonempty := by
    refine ⟨∫ _x : X, (1 : ℝ) ∂μ, ContinuousMap.const X (1 : ℝ), ?_, ?_, rfl⟩
    · intro _; exact ⟨zero_le_one, le_rfl⟩
    · intro _ _; rfl
  have hS_lb : ∀ r ∈ S, (μ A).toReal ≤ r := by
    rintro r ⟨f, hf01, hfA, rfl⟩
    have h_ind_eq : ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂μ = (μ A).toReal := by
      simpa [Pi.one_def, Measure.real_def] using integral_indicator_one (μ := μ) hA.measurableSet
    rw [← h_ind_eq]
    refine integral_mono ?_ ?_ ?_
    · exact (integrable_const (1 : ℝ)).indicator hA.measurableSet
    · exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    · intro x
      by_cases hx : x ∈ A
      · simp [Set.indicator_of_mem hx, hfA x hx]
      · simp [Set.indicator_of_notMem hx, (hf01 x).1]
  have hS_bdd : BddBelow S := ⟨(μ A).toReal, hS_lb⟩
  refine le_antisymm (le_csInf hS_ne hS_lb) ?_
  by_cases hAne : A.Nonempty
  · let fn : ℕ → C(X, ℝ) := fun n =>
      ⟨fun x => max 0 (1 - (n : ℝ) * Metric.infDist x A),
        continuous_const.max
          (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt A)))⟩
    have hfn_mem : ∀ n, (∫ x, fn n x ∂μ) ∈ S := by
      intro n
      refine ⟨fn n, ?_, ?_, rfl⟩
      · intro x
        constructor
        · exact le_max_left _ _
        · exact max_le zero_le_one (sub_le_self 1 (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))
      · intro x hx
        simp [fn, Metric.infDist_zero_of_mem hx]
    have h_le : ∀ n, sInf S ≤ ∫ x, fn n x ∂μ := fun n => csInf_le hS_bdd (hfn_mem n)
    have h_tendsto_pt : ∀ x : X,
        Tendsto (fun n : ℕ => fn n x) atTop (nhds (A.indicator (fun _ => (1 : ℝ)) x)) := by
      intro x
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx]
        have hconst : (fun n : ℕ => fn n x) = fun _ => (1 : ℝ) := by
          ext n
          simp [fn, Metric.infDist_zero_of_mem hx]
        rw [hconst]
        exact tendsto_const_nhds
      · simp only [Set.indicator_of_notMem hx]
        have hpos : 0 < Metric.infDist x A := by
          refine lt_of_le_of_ne Metric.infDist_nonneg fun h0 => hx ?_
          rw [← hA.closure_eq]
          exact (Metric.mem_closure_iff_infDist_zero hAne).mpr h0.symm
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (1 / Metric.infDist x A))] with n hn
        have h1 : 1 / Metric.infDist x A ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
        have h2 : 1 ≤ (n : ℝ) * Metric.infDist x A := by
          rwa [div_le_iff₀ hpos] at h1
        have h3 : 1 - (n : ℝ) * Metric.infDist x A ≤ 0 := sub_nonpos.mpr h2
        simp [fn, max_eq_left h3]
    have h_tendsto_int :
        Tendsto (fun n : ℕ => ∫ x, fn n x ∂μ) atTop
          (nhds (∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
      · intro n
        exact (fn n).continuous.aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun x => ?_
        have h0 : 0 ≤ fn n x := le_max_left _ _
        have h1 : fn n x ≤ 1 :=
          max_le zero_le_one (sub_le_self 1 (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact h1
      · exact Eventually.of_forall h_tendsto_pt
    have h_ind_eq : ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂μ = (μ A).toReal := by
      simpa [Pi.one_def, Measure.real_def] using integral_indicator_one (μ := μ) hA.measurableSet
    rw [h_ind_eq] at h_tendsto_int
    exact ge_of_tendsto' h_tendsto_int h_le
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    have h0 : (0 : ℝ) ∈ S := by
      refine ⟨ContinuousMap.const X (0 : ℝ), ?_, ?_, ?_⟩
      · intro _; exact ⟨le_rfl, zero_le_one⟩
      · intro _ hx; exact False.elim hx
      · simp
    have h_le0 : sInf S ≤ 0 := csInf_le hS_bdd h0
    simpa [S] using h_le0

end
