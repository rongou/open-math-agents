import OMAStatements.S_mo_438524
import Mathlib

-- Credit: @Oceanswave

/-!
Primitive roots modulo every prime: for any prime `p`, `ZMod p` is a field (hence an integral
domain) with a finite unit group `(ZMod p)ˣ`, so `(ZMod p)ˣ` is cyclic and has a generator.
-/

theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  exact IsCyclic.exists_generator
