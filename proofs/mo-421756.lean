import OMAStatements.S_mo_421756
import Mathlib

/-!
The functor `B ↦ Hom_A(M, B)` is represented by the symmetric algebra `Sym M`.
If `M` is projective it is a retract of a free module `F`, so `Sym M` is a retract
of the free module `Sym F`, hence flat.  Conversely, if a flat algebra `R` represents
the functor, the universal element `u : M → R` and the algebra map `R → A ⊕ M`
(trivial square-zero extension) classifying the inclusion of `M` exhibit `M` as a
retract of `R`; so `M` is flat, and finitely presented flat modules are projective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421756.main := by
  intro A _ _ M _ _ _
  constructor
  · intro hP
    obtain ⟨s, hs⟩ := Module.projective_def'.1 hP
    have hcomp : (SymmetricAlgebra.lift
          (SymmetricAlgebra.ι A M ∘ₗ Finsupp.linearCombination A id)).comp
        (SymmetricAlgebra.lift (SymmetricAlgebra.ι A (M →₀ A) ∘ₗ s)) =
          AlgHom.id A (SymmetricAlgebra A M) := by
      refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun m => ?_)
      have h1 : Finsupp.linearCombination A id (s m) = m := LinearMap.congr_fun hs m
      simp [h1]
    have hflat : Module.Flat A (SymmetricAlgebra A M) := by
      refine Module.Flat.of_retract (M := SymmetricAlgebra A (M →₀ A))
        (SymmetricAlgebra.lift (SymmetricAlgebra.ι A (M →₀ A) ∘ₗ s)).toLinearMap
        (SymmetricAlgebra.lift
          (SymmetricAlgebra.ι A M ∘ₗ Finsupp.linearCombination A id)).toLinearMap ?_
      exact LinearMap.ext fun x => DFunLike.congr_fun hcomp x
    refine ⟨SymmetricAlgebra A M, inferInstance, inferInstance, hflat,
      fun B _ _ => SymmetricAlgebra.lift, ?_⟩
    intro B C _ _ _ _ g f
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun m => ?_)
    simp
  · rintro ⟨R, _, _, hflat, φ, hφ⟩
    let _ : Module Aᵐᵒᵖ M :=
      Module.compHom M (RingHom.fromOpposite (RingHom.id A) (fun a b => mul_comm a b))
    have hcs : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
    have key : (φ (TrivSqZeroExt A M) inferInstance inferInstance
          (TrivSqZeroExt.inrHom A M)).toLinearMap ∘ₗ
        ((φ R inferInstance inferInstance).symm (AlgHom.id A R)) = TrivSqZeroExt.inrHom A M := by
      apply (φ (TrivSqZeroExt A M) inferInstance inferInstance).injective
      rw [hφ, Equiv.apply_symm_apply]
      exact AlgHom.comp_id _
    have hretr : (TrivSqZeroExt.sndHom A M ∘ₗ (φ (TrivSqZeroExt A M) inferInstance inferInstance
          (TrivSqZeroExt.inrHom A M)).toLinearMap).comp
        ((φ R inferInstance inferInstance).symm (AlgHom.id A R)) = LinearMap.id := by
      rw [LinearMap.comp_assoc, key]
      exact LinearMap.ext fun m => rfl
    have hfl : Module.Flat A M := Module.Flat.of_retract _ _ hretr
    have hfp : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
    exact Module.Flat.projective_of_finitePresentation
