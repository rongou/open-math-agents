import OMAStatements.S_mo_201554

open OMA.S_mo_201554

theorem OMA.solution : type_of% @OMA.S_mo_201554.main := by
  intro n hn
  fin_cases hn <;> norm_num [D, R, Z, Finset.sum_range_succ, Nat.choose] <;> ring

