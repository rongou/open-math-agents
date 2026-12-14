import OMAStatements.S_mo_448610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448610.main := by
  refine ⟨?_, ?_, ?_⟩ <;> intro ε h <;> have h0 := h.geom_sum_eq_zero (by norm_num) <;>
    rw [Finset.sum_congr rfl fun k _ => (pow_mod_orderOf ε (2 * k ^ 2)).symm, ← h.eq_orderOf] <;>
    simp [Finset.sum_range_succ] at h0 ⊢
  · linear_combination (4 - 4 * ε + 4 * ε ^ 2) * h0
  · linear_combination (-4 + 4 * ε + 4 * ε ^ 2) * h0
  · linear_combination (8 - 4 * ε + 4 * ε ^ 2) * h0
