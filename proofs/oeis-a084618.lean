import OMAStatements.S_oeis_a084618

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a084618.main := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | decide | simp [OMA.S_oeis_a084618.a, OMA.S_oeis_a084618.tbl]
