import OMAStatements.S_mo_506239
import Mathlib

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_506239.main := by
  intro A B M _ _ _ _ _ _
  set f : M →ₗ[A] M ⊗[A] B := (TensorProduct.mk A M B).flip 1
  set g := (Algebra.TensorProduct.includeLeftSubRight A B).lTensor M
  let h : B ⊗[A] (M ⊗[A] B) →ₗ[A] B ⊗[A] M :=
    (LinearMap.mul' A B).rTensor M ∘ₗ (TensorProduct.assoc A B B M).symm.toLinearMap ∘ₗ
      (TensorProduct.comm A M B).toLinearMap.lTensor B
  let h2 : B ⊗[A] (M ⊗[A] (B ⊗[A] B)) →ₗ[A] B ⊗[A] (M ⊗[A] B) :=
    (LinearMap.mul' A B).rTensor (M ⊗[A] B) ∘ₗ
      (TensorProduct.assoc A B B (M ⊗[A] B)).symm.toLinearMap ∘ₗ
      ((TensorProduct.assoc A B M B).toLinearMap ∘ₗ
        (TensorProduct.comm A M B).toLinearMap.rTensor B ∘ₗ
        (TensorProduct.assoc A M B B).symm.toLinearMap).lTensor B
  have H1 : h ∘ₗ f.lTensor B = LinearMap.id := by
    ext b m; simp [h, f]
  have H2 : h2 ∘ₗ g.lTensor B = (f.lTensor B ∘ₗ h) - LinearMap.id := by
    ext b m c; simp [h, h2, f, g, TensorProduct.tmul_sub]
  have hfg : g ∘ₗ f = 0 := by
    ext m; simp [f, g]
  have hinj : Function.Injective f := by
    rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective A B]
    intro x y hxy
    have := congrArg h hxy
    simpa [← LinearMap.comp_apply, H1] using this
  refine ⟨hinj, ?_⟩
  apply Module.FaithfullyFlat.lTensor_reflects_exact A B
  intro y
  constructor
  · intro hy
    refine ⟨h y, ?_⟩
    have := congrArg h2 hy
    rw [map_zero, ← LinearMap.comp_apply, H2] at this
    simpa [sub_eq_zero] using this
  · rintro ⟨x, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hfg]; simp
