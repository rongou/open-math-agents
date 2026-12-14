import OMAStatements.S_mo_378279

theorem OMA.solution : type_of% @OMA.S_mo_378279.main := by
  intro x hx
  refine ⟨?_, Nat.le_sqrt.mpr (by omega), ?_⟩
  · simp [OMA.S_mo_378279.E]
  · intro q
    unfold OMA.S_mo_378279.E
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro a _
    split_ifs
    · apply Finset.sum_nonneg
      intro b _
      split_ifs <;> positivity
    · rfl
