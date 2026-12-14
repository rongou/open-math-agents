-- Upstream: statements/mo-397290.lean (declaration OMA.S_mo_397290.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_397290
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397290.main := by
  refine ⟨fun X I U s t ht hs => ?_, fun X I J _ U V r hr s hs => ?_⟩
  · obtain ⟨x, hx⟩ := hs
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter] at hx ⊢
    exact fun i hi => hx i (ht hi)
  · obtain ⟨x, hx⟩ := hs
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_image] at hx ⊢
    rintro _ ⟨j, hj, rfl⟩
    exact hr j (hx j hj)
