import OMAStatements.S_mo_86859

open OMA.S_mo_86859

theorem OMA.solution : type_of% @OMA.S_mo_86859.main := by
  intro V G
  exact SimpleGraph.two_colorable_iff_forall_loop_even
