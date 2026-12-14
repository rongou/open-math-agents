import OMAStatements.S_mo_313707

open OMA.S_mo_313707

namespace OMA.P_mo_313707
open CategoryTheory CategoryTheory.Limits TensorProduct

noncomputable def toCyc (N : Type) [AddCommGroup N] [Module S N] :
    ((LinearMap.ker t →₀ S) ⊗[S] N) →ₗ[S] (tensorBoundary (N := N)).ker :=
  (freeBoundary.rTensor N).codRestrict _ (fun w => (tensorComplex N).moduleCat_zero_apply w)

theorem range_eq (N : Type) [AddCommGroup N] [Module S N] (p : S →ₗ[S] N)
    (hp : Function.Surjective p) :
    LinearMap.range (cycleComparison p) = LinearMap.range (toCyc N) := by
  apply le_antisymm
  · rintro x ⟨z, rfl⟩
    refine ⟨Finsupp.single z 1 ⊗ₜ p 1, ?_⟩
    apply Subtype.ext
    show freeBoundary (Finsupp.single z 1) ⊗ₜ[S] p 1 = (z : P) ⊗ₜ[S] p 1
    congr 1
    simp [freeBoundary]
  · rintro x ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul f n =>
      obtain ⟨s, rfl⟩ := hp n
      refine ⟨s • Finsupp.linearCombination S id f, ?_⟩
      apply Subtype.ext
      have hs : p s = s • p 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      show ((s • Finsupp.linearCombination S id f : t.ker) : P) ⊗ₜ[S] p 1 =
        freeBoundary f ⊗ₜ[S] p s
      rw [hs, Submodule.coe_smul, TensorProduct.smul_tmul]
      rfl
    | add a b ha hb =>
      rw [map_add]; exact Submodule.add_mem _ ha hb

end OMA.P_mo_313707

theorem OMA.solution : type_of% @OMA.S_mo_313707.main := by
  intro N _ _ p hp
  have h : LinearMap.range (cycleComparison p) =
      LinearMap.range (tensorComplex N).moduleCatToCycles :=
    OMA.P_mo_313707.range_eq N p hp
  exact ⟨ModuleCat.cokernelIsoRangeQuotient _ ≪≫
    (Submodule.quotEquivOfEq _ _ h).toModuleIso ≪≫
    (tensorComplex N).moduleCatHomologyIso.symm⟩
