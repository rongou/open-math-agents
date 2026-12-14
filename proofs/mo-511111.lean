-- Upstream: statements/mo-511111.lean (declaration OMA.S_mo_511111.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_511111
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_511111.main :=
  fun m => ⟨fun _ => IsKernelPair.id_of_mono m, fun h => IsKernelPair.mono_of_isIso_fst h⟩
