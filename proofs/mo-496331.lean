import OMAStatements.S_mo_496331
open OMA.S_mo_496331
-- Rewrite the section map to J once in the goal, then one simp pass closes the algebraic parts.
theorem OMA.solution : type_of% @OMA.S_mo_496331.main := by
  rw [show (fun x => alpha x (u x)) = J by ext <;> simp [alpha, u, J]]; delta u
  refine ⟨?_, J.contDiff, fun _ => J.hasFDerivAt, ?_⟩ <;> simp [dot, J, alpha]; intros; ring
