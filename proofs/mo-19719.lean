import OMAStatements.S_mo_19719

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_19719.main := by
  intro C _ _ _
  exact ⟨(coyoneda (C := CommMon C)).toEssImage.asEquivalence⟩
