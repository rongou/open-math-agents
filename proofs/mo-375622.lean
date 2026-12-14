import OMAStatements.S_mo_375622
import Mathlib

-- Counterexample in S₃: x₁ = (1 2), x = (0 1), y = (1 2).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375622.main) := by
  intro h
  have := (h (Equiv.Perm (Fin 3)) (Equiv.swap 1 2) (Equiv.swap 0 1) (Equiv.swap 1 2) 1).1
  revert this
  decide
