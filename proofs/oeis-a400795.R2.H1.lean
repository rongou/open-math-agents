import OMAReductions.R_oeis_a400795_R2

open Filter

theorem OMA.solution :
    OMA.R_oeis_a400795_R2.H1 := by
  rintro ⟨hinf, hcore⟩
  refine ⟨hinf, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / ε)
  set M : ℕ := max M0 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨N₀, hN₀⟩ := hcore M
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbound : (M : ℝ) * (OMA.S_oeis_a400795.initialCount N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hN₀ N hNN0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hle : (OMA.S_oeis_a400795.initialCount N : ℝ) / (N : ℝ) ≤ 1 / (M : ℝ) := by
    rw [div_le_div_iff₀ hN_pos hM_pos]
    linarith
  have hlt : 1 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hM_pos]
    have hM0' : 1 / ε < (M : ℝ) := lt_of_lt_of_le hM0 (by exact_mod_cast le_max_left M0 1)
    have := (div_lt_iff₀ hε).mp hM0'
    linarith
  exact lt_of_le_of_lt hle hlt
