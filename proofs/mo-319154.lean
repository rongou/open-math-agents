import OMAStatements.S_mo_319154

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  let e := Real.sqrt (B / (C*A + 1))
  have he : 0 < e := Real.sqrt_pos.2 (by positivity)
  have he2 : e^2 = B / (C*A + 1) := Real.sq_sqrt (by positivity)
  have heB : e^2 * (C*A + 1) = B := (eq_div_iff (by positivity)).1 he2
  exact ⟨e, he, by nlinarith [congrArg (fun x : ℝ => x * e^2) heB, pow_pos he 4]⟩
