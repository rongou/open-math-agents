import OMAStatements.S_mo_372983

open OMA.S_mo_372983

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372983.main) := by
  intro h
  have hw := h [((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true)] (by decide)
  have h01 := congrFun (congrFun hw 0) 1
  simp [lieWord, lieStep, unitMat, Matrix.mul_apply, Fin.sum_univ_three] at h01
