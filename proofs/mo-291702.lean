import OMAStatements.S_mo_291702

open OMA.S_mo_291702

theorem OMA.solution : type_of% @OMA.S_mo_291702.main := by
  intro k _ AM AR _ _ _ _ Ext1 Ext2 _ _ _ _ _ _ TM TR OM OR _ _ _ _ _ _ _ _ _ _ _ _ D
  obtain ⟨eTM⟩ := D.tangentM_eq
  obtain ⟨eTR⟩ := D.tangentR_eq
  obtain ⟨eOM⟩ := D.obstructionM_eq
  obtain ⟨eOR⟩ := D.obstructionR_eq
  refine ⟨?_, ?_, ?_⟩
  · exact ringKrullDim_eq_of_ringEquiv D.localIso.toRingEquiv
  · unfold expectedDimM expectedDimR
    rw [eTM.finrank_eq, eOM.finrank_eq, eTR.finrank_eq, eOR.finrank_eq]
  · unfold expectedDimM
    rw [eTM.finrank_eq, eOM.finrank_eq]
