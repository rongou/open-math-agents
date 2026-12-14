import OMAStatements.S_mo_458299
open Finset
open OMA.S_mo_458299

theorem OMA.solution : type_of% @OMA.S_mo_458299.main := by
  intro M N P _ _ _ T
  unfold cube
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro d _
  simp only [pow_two, dot, sum_mul, mul_sum]
  repeat' (apply sum_congr rfl; intro _ _)
  ring
