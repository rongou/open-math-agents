import OMAStatements.S_mo_256923
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_256923.main := by
  intro R S M _ _ _ _ _ _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, Module.Flat.of_flat_tensorProduct (R := R) (M := M) (S := S)⟩
    have : Module.Finite R M := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
    have hsurj : Function.Surjective (AlgebraTensorModule.lTensor S S f) := by
      simpa using LinearMap.lTensor_surjective S hf
    have hfg := Module.FinitePresentation.fg_ker (AlgebraTensorModule.lTensor S S f) hsurj
    have : Module.Finite S (LinearMap.ker (AlgebraTensorModule.lTensor S S f)) :=
      Module.Finite.iff_fg.2 hfg
    have : Module.Finite S (S ⊗[R] LinearMap.ker f) :=
      Module.Finite.equiv (LinearMap.tensorKerEquiv S S f).symm
    have : Module.Finite R (LinearMap.ker f) :=
      Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
    exact (Module.FinitePresentation.fg_ker_iff f hf).1 (Module.Finite.iff_fg.1 inferInstance)
