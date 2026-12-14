import OMAStatements.S_mo_466934

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by
  intro s r
  have hs := Real.sin_sq_add_cos_sq s
  have hr := Real.sin_sq_add_cos_sq r
  refine ⟨?_, ?_, ?_, by ring, ?_, (Real.hasDerivAt_sin s).const_mul _, ?_, ?_, Real.hasDerivAt_sin r⟩
  · nlinarith only [congrArg (fun x : ℝ => Real.cos r ^ 2 * x) hs, hr]
  · nlinarith only [congrArg (fun x : ℝ => Real.cos r ^ 2 * x) hs]
  · nlinarith only [congrArg (fun x : ℝ => Real.sin r ^ 2 * x) hs, hr]
  · simpa using (Real.hasDerivAt_cos s).const_mul (Real.cos r)
  · exact (Real.hasDerivAt_cos r).mul_const _
  · exact (Real.hasDerivAt_cos r).mul_const _
