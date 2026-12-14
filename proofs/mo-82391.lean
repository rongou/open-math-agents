import OMAStatements.S_mo_82391

-- Counterexample: the constant function 1 is completely monotonic (it is the Laplace
-- transform of the point mass at 0). For any integrable g, dominated convergence gives
-- ∫_0^∞ e^{-xt} g(t) dt → 0 as x → ∞, so this integral cannot be identically 1.

open MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82391.main) := by
  intro h
  obtain ⟨g, hg, hfg⟩ := h (fun _ => 1) contDiffOn_const (by
    intro n x _
    rw [iteratedDeriv_const]
    split_ifs with hn <;> simp [hn])
  have hlim : Tendsto (fun x : ℝ => ∫ t in Set.Ioi 0, Real.exp (-(x * t)) * g t) atTop
      (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi (0 : ℝ))) (l := atTop)
      (F := fun x t => Real.exp (-(x * t)) * g t) (f := fun _ => 0) (fun t => ‖g t‖)
      (Eventually.of_forall fun x =>
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable).mul
          hg.1)
      (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have : Real.exp (-(x * t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hx ht.le))
        nlinarith [norm_nonneg (g t)])
      hg.norm
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have h1 : Tendsto (fun x : ℝ => -(x * t)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const ht)
        simpa using (Real.tendsto_exp_atBot.comp h1).mul_const (g t))
    simpa using this
  have hone : Tendsto (fun x : ℝ => ∫ t in Set.Ioi 0, Real.exp (-(x * t)) * g t) atTop
      (𝓝 1) := tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono hfg)
  have := tendsto_nhds_unique hone hlim
  simp at this
