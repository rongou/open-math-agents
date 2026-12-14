import OMAStatements.S_mo_214476

open OMA.S_mo_214476

theorem OMA.solution : type_of% @OMA.S_mo_214476.main := by
  intro n i j χ V _ _ D K L H E C B R hK hH hE hL hR
  have hS : ∑ k, R k k = (n : ℂ) * (if i = j then 1 else 0) + (if i = j then 1 else 0)
      - ∑ k, ∑ m, C k m * B k m := by
    simp only [hR, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    congr 1
    · simp
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
  rw [map_smul, hE, map_add, map_sub, map_smul, hK, hH, hL, hS]
  simp only [smul_eq_mul]
  ring
