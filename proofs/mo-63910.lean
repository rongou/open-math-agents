import OMAStatements.S_mo_63910
import Mathlib

theorem OMA.dual_fin (R N : Type*) [CommRing R] [IsNoetherianRing R] [AddCommGroup N]
    [Module R N] [Module.Finite R N] : Module.Finite R (Module.Dual R N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R N
  exact Module.Finite.of_injective f.dualMap (LinearMap.dualMap_injective_of_surjective hf)

theorem OMA.proj_of_flat (R N : Type*) [CommRing R] [IsNoetherianRing R] [AddCommGroup N]
    [Module R N] [Module.Finite R N] [Module.Flat R N] : Module.Projective R N := by
  haveI := Module.finitePresentation_of_finite R N
  exact Module.Flat.projective_of_finitePresentation

theorem OMA.solution : type_of% @OMA.S_mo_63910.main := by
  intro R M _ _ _ _ _
  haveI h1 : Module.Finite R (Module.Dual R M) := OMA.dual_fin R M
  haveI h2 : Module.Finite R (Module.Dual R (Module.Dual R M)) := OMA.dual_fin R _
  constructor
  · intro hfl
    haveI : Module.Projective R (Module.Dual R M) := OMA.proj_of_flat R _
    infer_instance
  · intro hfl
    haveI : Module.Projective R (Module.Dual R (Module.Dual R M)) := OMA.proj_of_flat R _
    haveI : Module.Flat R (Module.Dual R (Module.Dual R (Module.Dual R M))) := inferInstance
    refine Module.Flat.of_retract (Module.Dual.eval R (Module.Dual R M))
      (Module.Dual.eval R M).dualMap ?_
    ext φ x
    simp
