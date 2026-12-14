import OMAStatements.S_mo_103275

open OMA.S_mo_103275

theorem OMA.solution : type_of% @OMA.S_mo_103275.main := by
  intro w hw
  refine ⟨?_, ?_⟩
  · simp [OMA.S_mo_103275.solution]
  · intro t ht
    unfold OMA.S_mo_103275.solution
    apply mul_pos (Real.exp_pos _)
    apply intervalIntegral.intervalIntegral_pos_of_pos
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · intro x
      exact Real.exp_pos _
    · exact ht
