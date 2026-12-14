-- Upstream: statements/mo-395560.lean (declaration OMA.S_mo_395560.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_395560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395560.main := by
  rintro ⟨nabla, h⟩
  have h1 := h Polynomial.X 1
  have h2 := h 0 1
  simp at h1 h2
