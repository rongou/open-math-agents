import OMAStatements.S_mo_80031
import Mathlib

open scoped TensorProduct
open LinearMap TensorProduct Submodule

theorem OMA.solution : type_of% @OMA.S_mo_80031.main := by
  intro A B _ _ _ h
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro l f x hfx
  have hb : ∀ (M : Type _) [AddCommGroup M] [Module A M] [Module.Projective A M] [Module.Finite A M],
      Function.Bijective (OMA.S_mo_80031.alpha A B M A) := by
    intro M _ _ _ _
    have := (rTensorHomEquivHomRTensor A M A B).bijective
    convert this using 1
    funext t
    exact (rTensorHomEquivHomRTensor_apply t).symm
  let g : A →ₗ[A] (Fin l → A) := toSpanSingleton A _ f
  have h3 := h A A (Fin l → A) g (hb A) (hb (Fin l → A))
  let φ0 : (Fin l → A) →ₗ[A] A ⊗[A] B := ∑ i, (proj i).smulRight ((1:A) ⊗ₜ[A] x i)
  have hφ0 : ∀ v : Fin l → A, φ0 v = (1:A) ⊗ₜ[A] (∑ i, v i • x i) := by
    intro v
    simp [φ0, tmul_sum, tmul_smul]
  have hker : range g ≤ ker φ0 := by
    rintro _ ⟨c, rfl⟩
    simp only [mem_ker, hφ0, g, toSpanSingleton_apply, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hfx, smul_zero, TensorProduct.tmul_zero]
  let φ := (range g).liftQ φ0 hker
  obtain ⟨t, ht⟩ := h3.2 φ
  obtain ⟨S, hS⟩ := exists_finset t
  have key : ∀ v : Fin l → A, (1:A) ⊗ₜ[A] (∑ i, v i • x i) = ∑ s ∈ S, s.1 (mkQ _ v) ⊗ₜ[A] s.2 := by
    intro v
    rw [← hφ0]
    have : φ (mkQ _ v) = φ0 v := rfl
    rw [← this, ← ht, hS, map_sum, LinearMap.sum_apply]
    rfl
  let e := S.equivFin
  refine ⟨S.card, fun i j => (e.symm j).1.1 (mkQ _ (Pi.single i 1)), fun j => (e.symm j).1.2, ?_, ?_⟩
  · intro i
    have := congrArg (TensorProduct.lid A B) (key (Pi.single i 1))
    simp only [lid_tmul, map_sum, one_smul, Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [this, ← Finset.sum_coe_sort S]
    exact (Equiv.sum_comp e.symm (fun s : S => s.1.1 (mkQ _ (Pi.single i 1)) • s.1.2)).symm
  · intro j
    have hf : mkQ (range g) f = 0 := by
      rw [mkQ_apply, Quotient.mk_eq_zero]
      exact ⟨1, by simp [g]⟩
    have hsum : f = ∑ i, f i • (Pi.single i (1:A) : Fin l → A) := by
      ext m; simp [Pi.single_apply]
    have := congrArg (e.symm j).1.1 hf
    rw [hsum, map_sum, map_sum, map_zero] at this
    simpa [map_smul, smul_eq_mul] using this
