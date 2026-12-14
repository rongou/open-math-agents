import OMAStatements.S_oeis_a181312

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a181312.main := by
  intro k _
  exact lt_or_ge _ _
