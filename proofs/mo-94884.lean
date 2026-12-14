import OMAStatements.S_mo_94884

open OMA.S_mo_94884

theorem OMA.solution : type_of% @OMA.S_mo_94884.main := by
  intro U x z f hU hf
  obtain ⟨φ, hφs, -, hφc, -, hφx⟩ := exists_contDiff_tsupport_subset (n := 1) hU
  refine ⟨fun y => f y + ((φ y : ℝ) : ℂ) * (z - f x), ?_, ?_, ?_⟩
  · exact hf.add ((Complex.ofRealCLM.contDiff.comp hφc).mul contDiff_const)
  · intro y hy
    have h0 : φ y = 0 := by
      by_contra h
      exact hφs (subset_tsupport φ h) hy
    simp [h0]
  · simp [hφx]
