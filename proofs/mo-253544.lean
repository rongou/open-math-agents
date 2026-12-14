import OMAStatements.S_mo_253544

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_253544.main := by
  intro a
  simpa using fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (a : ℂ)
