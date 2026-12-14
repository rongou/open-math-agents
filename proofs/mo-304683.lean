import OMAStatements.S_mo_304683

-- The forecast in Sarem Seitz's MathOverflow question 304683 is the composition
-- of state recovery from a delay vector, one step of the dynamics, and observation.
theorem OMA.solution : type_of% @OMA.S_mo_304683.main := by
  intro M V W _ _ _ f φ Φ hf hφ hΦ
  refine ⟨fun y => φ (f (hΦ.toHomeomorph.symm y)),
    hφ.comp (hf.comp hΦ.toHomeomorph.symm.continuous), ?_⟩
  intro x
  exact congrArg (fun z => φ (f z)) (hΦ.toHomeomorph_symm_apply x)
