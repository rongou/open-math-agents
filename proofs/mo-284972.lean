import OMAStatements.S_mo_284972

open OMA.S_mo_284972

theorem OMA.solution : type_of% @OMA.S_mo_284972.main := by
  intro h
  have hmem : (1 : Polynomial ℂ) ∈ exactDegree 0 := by
    refine ⟨one_ne_zero, ?_⟩
    simp
  obtain ⟨_, h2⟩ := h (show (0 : ℤ) ≤ 1 by norm_num) hmem
  simp at h2
