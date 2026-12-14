import OMAStatements.S_mo_328337
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_328337.main := by
  intro R _ σ a x y
  refine ⟨?_, ?_, ?_⟩ <;> simp only [OMA.S_mo_328337.D, map_add, map_mul, map_one] <;> noncomm_ring
