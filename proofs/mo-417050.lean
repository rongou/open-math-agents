import OMAStatements.S_mo_417050

theorem OMA.solution : type_of% @OMA.S_mo_417050.main := by
  intro d n v j k l _ _ _
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iInter]
  constructor
  · intro h m hm
    exact h m (by simp [hm.2.1,hm.2.2]) hm.1
  · intro h m hm hj
    have hn : m ≠ k ∧ m ≠ l := by simpa using hm
    exact h m ⟨hj,hn⟩
