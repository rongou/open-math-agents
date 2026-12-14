import OMAStatements.S_mo_451607

open OMA.S_mo_451607

theorem OMA.solution : type_of% @OMA.S_mo_451607.main := by
  refine ⟨fun y => min 2 (2 * Real.sqrt |y|), ?_, ?_, fun t => t ^ 2, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro y
    refine ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩
  · simp
  · norm_num
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    have hb : min (2 : ℝ) (2 * Real.sqrt |t ^ 2|) = 2 * t := by
      rw [abs_of_nonneg (by positivity), Real.sqrt_sq h0]
      exact min_eq_right (by linarith)
    show HasDerivAt (fun t : ℝ => t ^ 2) (min 2 (2 * Real.sqrt |t ^ 2|)) t
    rw [hb]
    exact (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
  · intro t _
    simpa using hasDerivAt_const t (0 : ℝ)
