import OMAStatements.S_mo_251971
import Mathlib

open OMA.S_mo_251971

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251971.main) := by
  intro h
  obtain ⟨σ, G, -⟩ := h 0 (fun i => i.elim0)
    ⟨fun i => i.elim0, fun j => j.elim0⟩
    ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by
      simp [tableDet]; rfl⟩
  exact (@One.one _ G.toOne).elim0
