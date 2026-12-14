import OMAStatements.S_oeis_a213340

theorem OMA.solution : type_of% @OMA.S_oeis_a213340.main := by
  intro k t
  refine ⟨by unfold OMA.S_oeis_a213340.esValue; omega,
    by unfold OMA.S_oeis_a213340.middleFactor; omega, ?_⟩
  simp only [OMA.S_oeis_a213340.esValue, OMA.S_oeis_a213340.middleFactor]
  push_cast
  field_simp (disch := positivity)
  ring

