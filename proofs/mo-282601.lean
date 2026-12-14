import OMAStatements.S_mo_282601

open OMA.S_mo_282601

-- Unfold the definitions once; simp evaluates the sine integral, and r = 1 vs r = 2 give different values.
theorem OMA.solution : type_of% @OMA.S_mo_282601.main := by
  unfold roundIntegral sphereK sphereH sphereAreaDensity
  exact ⟨fun r h => by simp; field_simp; ring, fun ⟨c, hc⟩ => by absurd hc 1 one_pos ▸ hc 2 two_pos; norm_num⟩
