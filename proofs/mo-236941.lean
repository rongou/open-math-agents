import OMAStatements.S_mo_236941
theorem OMA.solution : type_of% @OMA.S_mo_236941.main := by
  intro G _ S H K h _ _ p
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact Quotient.inductionOn x fun g => ⟨QuotientGroup.mk g, rfl⟩
  · rintro r a b ⟨w, hl, hs, hw⟩
    refine ⟨w, hl, hs, ?_⟩
    rw [← hw]
    exact Quotient.inductionOn a fun g => Quotient.inductionOn b fun g' => rfl
  · constructor
    · rintro ⟨A, B, _, hAB⟩
      refine ⟨B, fun a b hab => ?_⟩
      have := hAB 0 a b ⟨[], by simp, by simp, by simp [hab]⟩
      simpa using this
    · rintro ⟨D, hD⟩
      refine ⟨1, D, le_rfl, ?_⟩
      rintro r a b ⟨w, hl, hs, hw⟩
      have hp : p (w.prod • a) = p b := by
        rw [← hw]
        exact Quotient.inductionOn a fun g => rfl
      obtain ⟨u, hul, hus, hu⟩ := hD _ _ hp
      refine ⟨u ++ w, ?_, ?_, ?_⟩
      · simp; omega
      · intro s hs'
        rcases List.mem_append.1 hs' with h1 | h1
        · exact hus s h1
        · exact hs s h1
      · rw [List.prod_append, mul_smul, hu]
