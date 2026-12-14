import OMAStatements.S_mo_408961

theorem OMA.solution : type_of% @OMA.S_mo_408961.main := by
  intro x c a δ A hx hc ha hδ hA hcard hsum
  refine le_trans hsum (Finset.sum_le_sum fun n _ => ?_)
  exact Real.rpow_le_rpow (by positivity) (le_max_left _ _) ha.le
