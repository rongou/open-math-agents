import OMAStatements.S_mo_423906
import Mathlib

open OMA.S_mo_423906


theorem OMA.solution : type_of% @OMA.S_mo_423906.main := by
  intro n d X
  have e : (X.transpose * X).trace = ∑ j, ∑ i, (X i j)^2 := by
    simp [Matrix.trace, Matrix.mul_apply, sq]
  exact ⟨e, by rw [e]; positivity⟩
