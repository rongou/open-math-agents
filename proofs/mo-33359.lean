import OMAStatements.S_mo_33359

open OMA.S_mo_33359

theorem OMA.solution : type_of% @OMA.S_mo_33359.main := by
  intro n K h
  have he := geom_sum_mul_neg (1 - K) n
  rw [sub_sub_cancel, h, sub_zero] at he
  exact he
