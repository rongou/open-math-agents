import OMAReductions.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R1

-- Original proof and first-solve credit: @LordMike, PR #94462.
-- https://github.com/lefttosolve2/open-math-agents/pull/94462
-- Shortening: inline the original metrization argument into the separable case.
theorem OMA.solution :
    OMA.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R1.H1 := by
  intro X t _ _ _ _ _
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense X
  letI := Homogeneous.CountablyMonolithicSpace.metrizable_of_closure_of_countable hsc
  let e : X ≃ₜ closure s :=
    (Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr hsd.closure_eq.symm)
  letI := e.isEmbedding.metrizableSpace
  letI := TopologicalSpace.metrizableSpaceMetric X
  infer_instance
