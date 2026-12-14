import OMAStatements.S_mo_63910

theorem OMA.flat_dual_aux (R N : Type*) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Flat R N] :
    Module.Flat R (Module.Dual R N) := by
  haveI : Module.FinitePresentation R N := Module.finitePresentation_of_finite R N
  haveI : Module.Projective R N := Module.Flat.projective_of_finitePresentation
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_63910.main := by
  intro R M _ _ _ _ _
  haveI : Module.Finite R (Module.Dual R M) := inferInstance
  haveI : Module.Finite R (Module.Dual R (Module.Dual R M)) := inferInstance
  constructor
  · intro h
    exact OMA.flat_dual_aux R (Module.Dual R M)
  · intro h
    haveI := OMA.flat_dual_aux R (Module.Dual R (Module.Dual R M))
    refine Module.Flat.of_retract (Module.Dual.eval R (Module.Dual R M))
      (Module.Dual.eval R M).dualMap ?_
    ext f m
    rfl
