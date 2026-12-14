import OMAStatements.S_mo_76136

theorem OMA.solution : type_of% @OMA.S_mo_76136.main := by
  intro ω
  exact fourierIntegral_gaussian (by simp) (ω : ℂ)
