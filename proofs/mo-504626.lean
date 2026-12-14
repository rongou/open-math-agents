import OMAStatements.S_mo_504626
import Mathlib.Analysis.Complex.Basic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504626.main) := by
  intro h
  have hc : Continuous (fun v : Fin 1 → ℂ => v 0) := continuous_apply 0
  obtain ⟨η, hη, hH⟩ :=
    h 1 le_rfl (fun v => v 0) {0} 0 hc isClosed_singleton rfl rfl 1 one_pos
  have hm : 0 < min η 1 := lt_min hη one_pos
  have hr0 : 0 < min η 1 / 2 := half_pos hm
  have hrη : min η 1 / 2 < η := lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
  have hr1 : min η 1 / 2 < 1 := lt_of_lt_of_le (half_lt_self hm) (min_le_right _ _)
  have hn : ‖((min η 1 / 2 : ℝ) : ℂ)‖ = min η 1 / 2 := Complex.norm_of_nonneg hr0.le
  have hL : (Metric.ball (0 : Fin 1 → ℂ) 1 ∩
      (fun v : Fin 1 → ℂ => v 0) ⁻¹' {((min η 1 / 2 : ℝ) : ℂ)}).Nonempty := by
    refine ⟨fun _ => ((min η 1 / 2 : ℝ) : ℂ), ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_const, hn]
    exact hr1
  obtain ⟨y, ⟨_, hy0⟩, hy⟩ := (hH _ (by rw [hn]; exact hr0) (by rw [hn]; exact hrη)).mp hL
  have hy0' : y = 0 := hy0
  have hy' : y 0 = ((min η 1 / 2 : ℝ) : ℂ) := hy
  rw [hy0'] at hy'
  have h0 : ((min η 1 / 2 : ℝ) : ℂ) = 0 := hy'.symm
  rw [Complex.ofReal_eq_zero] at h0
  exact (ne_of_gt hr0) h0
