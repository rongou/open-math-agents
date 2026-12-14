import OMAStatements.S_mo_282319
import Mathlib

open OMA.S_mo_282319


theorem OMA.solution : type_of% @OMA.S_mo_282319.main := by
  intro N
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have e : ((N:ℝ) + 2) ^ 2 - 1 = ((N:ℝ) + 1) * ((N:ℝ) + 3) := by ring
    rw [e]
    push_cast
    field_simp
    ring
