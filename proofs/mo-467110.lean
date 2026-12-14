import OMAStatements.S_mo_467110

theorem OMA.solution : type_of% @OMA.S_mo_467110.main := by
  have key : ∀ t > 0, ¬ ∃ d : ℝ, (fun x => (fun t x => if 0 ≤ x then x * Real.exp t else x * Real.exp (-t) : ℝ → ℝ → ℝ) t x - (fun t x => if 0 ≤ x then x * Real.exp t else x * Real.exp (-t) : ℝ → ℝ → ℝ) t 0 - (x - 0) * d) =o[nhds 0] (fun x : ℝ => x - 0) := by
    rintro t ht ⟨d, hd⟩
    have h1 : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
    have hc : 0 < (Real.exp t - Real.exp (-t)) / 4 := div_pos (by linarith) (by norm_num)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (hd.bound hc)
    have hp := h (y := ε/2) (by rw [Real.dist_eq, abs_of_pos] <;> linarith)
    have hm := h (y := -(ε/2)) (by rw [Real.dist_eq, abs_of_neg] <;> linarith)
    simp only at hp hm
    rw [if_pos (by linarith), if_pos le_rfl, Real.norm_eq_abs, Real.norm_eq_abs] at hp
    rw [if_neg (by linarith), if_pos le_rfl, Real.norm_eq_abs, Real.norm_eq_abs] at hm
    have e1 : ε/2 * Real.exp t - 0 * Real.exp t - (ε/2 - 0) * d = ε/2 * (Real.exp t - d) := by ring
    have e2 : -(ε/2) * Real.exp (-t) - 0 * Real.exp t - (-(ε/2) - 0) * d = ε/2 * (d - Real.exp (-t)) := by ring
    rw [e1, abs_le, sub_zero, abs_of_pos (by linarith)] at hp
    rw [e2, abs_le, sub_zero, abs_of_neg (by linarith)] at hm
    nlinarith [hp.2, hm.2]
  refine ⟨fun y => |y|, fun t x => if 0 ≤ x then x * Real.exp t else x * Real.exp (-t), ?_, ?_, ?_, key⟩
  · exact LipschitzWith.of_dist_le_mul fun a b => by
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]; exact abs_abs_sub_abs_le_abs_sub a b
  · intro t x
    by_cases hx : 0 ≤ x
    · have : ∀ s, |x * Real.exp s| = x * Real.exp s := fun s => abs_of_nonneg (by positivity)
      simp only [if_pos hx, this, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
      ring
    · have : ∀ s, |x * Real.exp (-s)| = (-x) * Real.exp (-s) := fun s =>
        (abs_of_neg (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _))).trans (neg_mul _ _).symm
      simp only [if_neg hx, this, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_comp_neg (fun s => Real.exp s)]
      simp [integral_exp]
      ring
  · intro t ht hdiff
    exact key t ht ⟨deriv (fun x : ℝ => if 0 ≤ x then x * Real.exp t else x * Real.exp (-t)) 0, by
      have := hdiff.hasDerivAt
      rw [hasDerivAt_iff_isLittleO] at this
      simpa [smul_eq_mul, mul_comm] using this⟩
