import OMAStatements.S_mo_498332

open OMA.S_mo_498332
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_498332.main := by
  intro C D hC hD skC skD L
  refine ⟨isLeftAdjoint_iff_hasTerminal_costructuredArrow, ?_⟩
  intro R S adjR adjS Y
  exact skC ⟨(adjR.rightAdjointUniq adjS).app Y⟩
