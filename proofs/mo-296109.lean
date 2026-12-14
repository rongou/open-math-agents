import OMAStatements.S_mo_296109
open OMA.S_mo_296109

-- v is the bottom field; simp with act (map_bot) and Face closes every clause.
theorem OMA.solution : type_of% @OMA.S_mo_296109.main := fun _ _ _ _ _ _ =>
  ⟨⟨_, inferInstance⟩, rfl, by simp [act], by simp_all [Face, act]⟩
