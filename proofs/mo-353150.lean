import OMAStatements.S_mo_353150
import Mathlib

lemma row_t3 : OMA.S_mo_353150.tableaux [3] OMA.S_mo_353150.row = 1 := by decide
lemma row_t12 : OMA.S_mo_353150.tableaux [1,2] OMA.S_mo_353150.row = 1 := by decide
lemma row_t111 : OMA.S_mo_353150.tableaux [1,1,1] OMA.S_mo_353150.row = 1 := by decide
lemma hook_t3 : OMA.S_mo_353150.tableaux [3] OMA.S_mo_353150.hook = 1 := by decide
lemma hook_t12 : OMA.S_mo_353150.tableaux [1,2] OMA.S_mo_353150.hook = 2 := by decide
lemma hook_t111 : OMA.S_mo_353150.tableaux [1,1,1] OMA.S_mo_353150.hook = 2 := by decide
lemma col_t3 : OMA.S_mo_353150.tableaux [3] OMA.S_mo_353150.column = 1 := by decide
lemma col_t12 : OMA.S_mo_353150.tableaux [1,2] OMA.S_mo_353150.column = 1 := by decide
lemma col_t111 : OMA.S_mo_353150.tableaux [1,1,1] OMA.S_mo_353150.column = 1 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  intro x y z
  constructor
  · rw [OMA.S_mo_353150.expand, row_t3, row_t12, row_t111]
    simp [OMA.S_mo_353150.schur3, OMA.S_mo_353150.schur21]
    ring
  constructor
  · rw [OMA.S_mo_353150.expand, hook_t3, hook_t12, hook_t111]
    simp [OMA.S_mo_353150.schur3, OMA.S_mo_353150.schur21]
    ring
  · rw [OMA.S_mo_353150.expand, col_t3, col_t12, col_t111]
    simp [OMA.S_mo_353150.schur3, OMA.S_mo_353150.schur21]
    ring
