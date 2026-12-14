import OMAStatements.S_mo_437300
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437300.main := by
  refine ⟨fun b => ⟨![b 0, b 1, b 2, 0, b 3, 0], ?_⟩, fun a => ⟨fun h => ?_, ?_⟩⟩
  · funext i; fin_cases i <;> simp [OMA.S_mo_437300.classCoord]
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [OMA.S_mo_437300.classCoord] at h0 h1 h2 h3
    refine ⟨(a 0, a 2), ?_⟩
    funext i; fin_cases i <;> simp [OMA.S_mo_437300.divOf, OMA.S_mo_437300.ray] <;> omega
  · rintro ⟨m, rfl⟩
    funext i; fin_cases i <;>
      simp [OMA.S_mo_437300.classCoord, OMA.S_mo_437300.divOf, OMA.S_mo_437300.ray]
