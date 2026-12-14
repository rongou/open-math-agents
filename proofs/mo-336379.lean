import OMAStatements.S_mo_336379

-- Take R i j := i.val < j.val (inferred from the acyclicity witness id); its skeleton has the 4-cycle 0-1-3-2.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336379.main) := fun h =>
  h _ (fun _ _ => id) (by simp [OMA.S_mo_336379.underlying])
