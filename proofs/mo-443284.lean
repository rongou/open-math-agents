import OMAStatements.S_mo_443284
import Mathlib

/-!
Tensor congruence respects composition. Evaluating at tensors with one unit factor recovers each automorphism by injectivity of the canonical inclusions.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_443284.main := by
  intro k A B _ _ _ _ _ _ _
  let F : ((A ≃ₐ[k] A) × (B ≃ₐ[k] B)) →* ((A ⊗[k] B) ≃ₐ[k] (A ⊗[k] B)) :=
    { toFun := fun p => Algebra.TensorProduct.congr p.1 p.2
      map_one' := Algebra.TensorProduct.congr_refl
      map_mul' := fun p q => Algebra.TensorProduct.congr_trans q.1 p.1 q.2 p.2 }
  refine ⟨F, ?_, fun _ _ => rfl⟩
  rintro ⟨f, g⟩ ⟨u, v⟩ h
  change Algebra.TensorProduct.congr f g = Algebra.TensorProduct.congr u v at h
  apply Prod.ext
  · apply AlgEquiv.ext
    intro x
    apply Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k B).injective
    have e := DFunLike.congr_fun h (x ⊗ₜ[k] (1 : B))
    simpa using e
  · apply AlgEquiv.ext
    intro y
    apply Algebra.TensorProduct.includeRight_injective (algebraMap k A).injective
    have e := DFunLike.congr_fun h ((1 : A) ⊗ₜ[k] y)
    simpa using e
