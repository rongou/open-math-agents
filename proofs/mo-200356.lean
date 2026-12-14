import OMAStatements.S_mo_200356

open OMA.S_mo_200356 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200356.main) := by
  rintro ⟨φ, h⟩
  have h1 := h 2 2 ![1 / 2, 1 / 2] ![3 / 5, 2 / 5]
    (by norm_num [IsDist, Fin.forall_fin_two, Fin.sum_univ_two])
    (by norm_num [IsDist, Fin.forall_fin_two, Fin.sum_univ_two])
  have h2 := h 2 2 ![1 / 10, 9 / 10] ![1 / 5, 4 / 5]
    (by norm_num [IsDist, Fin.forall_fin_two, Fin.sum_univ_two])
    (by norm_num [IsDist, Fin.forall_fin_two, Fin.sum_univ_two])
  norm_num [tv, Fin.sum_univ_two] at h1 h2
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type] at h1 h2
  norm_num [prodDist, Fin.sum_univ_two, Fin.prod_univ_two] at h1 h2
  linarith
