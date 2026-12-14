import OMAStatements.S_mo_250330

open OMA.S_mo_250330

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩ <;> (simp [Q₁, Q₂, Q₃]; try ring)
  · intro t₁ t₂ h
    have h1 := congrFun h 1
    simpa using h1
  · intro a b c h
    have ha := h ![0, 1, 0, 0]
    have hb := h ![1, 0, 0, 1]
    have hc := h ![0, 0, 1, 0]
    simp [Q₁, Q₂, Q₃] at ha hb hc
    exact ⟨ha, hb, hc⟩
