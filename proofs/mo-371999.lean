import OMAStatements.S_mo_371999

theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  have h (t : ℝ) := ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
  have he : deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t) =
      fun t => a * -Real.sin t + b * Real.cos t := funext fun t => (h t).deriv
  rw [he]
  refine ⟨fun t => ?_, by simp, by simp⟩
  have h₂ : HasDerivAt (fun t : ℝ => a * -Real.sin t + b * Real.cos t) _ t :=
    ((Real.hasDerivAt_sin t).neg.const_mul a).add ((Real.hasDerivAt_cos t).const_mul b)
  rw [h₂.deriv]
  ring
