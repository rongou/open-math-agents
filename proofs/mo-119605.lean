import OMAStatements.S_mo_119605
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_119605.main := by
  intro C G w p
  rcases w with ⟨g, b⟩
  rcases p with ⟨x, y⟩
  cases b <;> simp [OMA.S_mo_119605.symSquareAction, eq_comm]
