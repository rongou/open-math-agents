import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_R1

-- Credit: @longvvy

theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1.H2 := by
  intro k T h P hP Q hQ
  obtain ⟨p, hp, hp0, hp1⟩ := hP
  obtain ⟨q, hq, hq0, hq1⟩ := hQ
  obtain ⟨c, a, b, h₀, h₁⟩ := h p hp q hq
  have hleft : (p.1 : ℝ) - (q.1 : ℝ) =
      (c : ℝ) * ((a : ℝ) ^ 2 - (k : ℝ) * (b : ℝ) ^ 2) := by
    exact_mod_cast h₀
  have hright : (p.2 : ℝ) - (q.2 : ℝ) = 2 * (c : ℝ) * (a : ℝ) * (b : ℝ) := by
    exact_mod_cast h₁
  have hsqrt : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
  let r : ℚ := c * (a ^ 2 + (k : ℚ) * b ^ 2)
  refine ⟨|r|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  congr 1
  rw [hp0, hq0, hp1, hq1, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    ← sub_mul, hleft, hright, mul_pow _ (Real.sqrt (k : ℝ)), hsqrt]
  dsimp [r]
  push_cast
  ring
