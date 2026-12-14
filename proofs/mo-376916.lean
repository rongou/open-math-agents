import OMAStatements.S_mo_376916

open OMA.S_mo_376916

open MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_mo_376916.main := by
  intro E _ _ _ _ _
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hmeas : Measurable (fun t : ℝ => t • v) := (continuous_id.smul continuous_const).measurable
    refine ⟨Measure.map (fun t : ℝ => t • v) (volume.restrict (Set.Icc (0:ℝ) 1)), ?_, ?_⟩
    · constructor
      rw [Measure.map_apply hmeas MeasurableSet.univ]
      simp [Real.volume_Icc]
    · intro x
      rw [Measure.map_apply hmeas (measurableSet_singleton x)]
      refine nonpos_iff_eq_zero.mp ?_
      have hs : ((fun t : ℝ => t • v) ⁻¹' {x}).Subsingleton := by
        intro a ha b hb
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
        exact smul_left_injective ℝ hv (ha.trans hb.symm)
      calc volume.restrict (Set.Icc (0:ℝ) 1) ((fun t : ℝ => t • v) ⁻¹' {x})
          ≤ volume ((fun t : ℝ => t • v) ⁻¹' {x}) := Measure.restrict_apply_le _ _
        _ = 0 := hs.measure_zero _
  · intro hinf μ g hg h
    obtain ⟨R, f, hR, hfR, hfsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hinf
    have hdisj : Pairwise (Function.onFun Disjoint fun n => ball (f n) (1/2)) := by
      intro m n hmn
      apply ball_disjoint_ball
      rw [dist_eq_norm]
      have := hfsep hmn
      linarith
    have hsub : (⋃ n, ball (f n) (1/2)) ⊆ ball (0:E) (R+1) := by
      intro y hy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      rw [mem_ball, dist_eq_norm] at hn
      rw [mem_ball, dist_zero_right]
      have h1 : ‖y‖ ≤ ‖y - f n‖ + ‖f n‖ := by
        calc ‖y‖ = ‖(y - f n) + f n‖ := by rw [sub_add_cancel]
          _ ≤ ‖y - f n‖ + ‖f n‖ := norm_add_le _ _
      linarith [hfR n]
    have key : (∑' _ : ℕ, g (1/2)) ≤ g (R+1) := by
      calc (∑' _ : ℕ, g (1/2)) = ∑' n, μ (ball (f n) (1/2)) := by
            congr 1; funext n; rw [h (f n) (1/2) (by norm_num)]
        _ ≤ μ (⋃ n, ball (f n) (1/2)) :=
            tsum_meas_le_meas_iUnion_of_disjoint μ (fun n => measurableSet_ball) hdisj
        _ ≤ μ (ball (0:E) (R+1)) := measure_mono hsub
        _ = g (R+1) := h 0 (R+1) (by linarith)
    rw [ENNReal.tsum_const_eq_top_of_ne_zero (hg (1/2) (by norm_num)).1.ne'] at key
    exact (hg (R+1) (by linarith)).2.ne (top_le_iff.mp key)
