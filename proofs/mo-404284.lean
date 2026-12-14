import OMAStatements.S_mo_404284
import Mathlib

open OMA.S_mo_404284

private lemma ne_of_exists {n : ℕ} {f : Equiv.Perm (Fin n) → ℤ} (h : ∃ x, f x ≠ 0) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := h
  exact fun hf => hx (by rw [hf]; rfl)

set_option maxRecDepth 100000 in
private lemma z3 : conv (barr 3) (conv (barr 3 - delta 2) (barr 3 - delta 6)) = 0 := by
  funext x; revert x; decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_404284.main := by
  refine ⟨z3, ne_of_exists ?_, ne_of_exists ?_, ne_of_exists ?_⟩ <;> decide +kernel
