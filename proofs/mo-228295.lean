import OMAStatements.S_mo_228295

theorem OMA.solution : type_of% @OMA.S_mo_228295.main := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring
