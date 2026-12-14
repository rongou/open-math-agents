import OMAStatements.S_oeis_a147672

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a147672.main :=
  ⟨rfl, rfl, rfl, rfl, fun | _ + 4, _ => rfl⟩
