import OMAStatements.S_mo_307625
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Finite

open scoped TensorProduct

private lemma ker_neg_id_sub_id {M : Type*} [AddCommGroup M] [Module ℂ M] :
    LinearMap.ker ((-LinearMap.id : M →ₗ[ℂ] M) - LinearMap.id) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.id_apply] at hx
  have h2 : (-2 : ℂ) • x = 0 := by
    have : (-2 : ℂ) • x = -x - x := by
      rw [neg_smul, two_smul, neg_add, sub_eq_add_neg]
    rw [this, hx]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma tmap_id_id {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] :
    TensorProduct.map (LinearMap.id : M →ₗ[ℂ] M) (LinearMap.id : N →ₗ[ℂ] N) = LinearMap.id := by
  ext m n
  rfl

private lemma tmap_neg_neg {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] :
    TensorProduct.map (-LinearMap.id : M →ₗ[ℂ] M) (-LinearMap.id : N →ₗ[ℂ] N) = LinearMap.id := by
  ext m n
  simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]

private lemma tmap_id_neg {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] :
    TensorProduct.map (LinearMap.id : M →ₗ[ℂ] M) (-LinearMap.id : N →ₗ[ℂ] N) = -LinearMap.id := by
  ext m n
  simp [TensorProduct.tmul_neg]

private lemma tmap_neg_id {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] :
    TensorProduct.map (-LinearMap.id : M →ₗ[ℂ] M) (LinearMap.id : N →ₗ[ℂ] N) = -LinearMap.id := by
  ext m n
  simp [TensorProduct.neg_tmul]

theorem OMA.solution : type_of% @OMA.S_mo_307625.main := by
  constructor
  · intro K3 E i j hi_inv hi_free hj_inv τ
    refine ⟨fun ⟨b, e⟩ => Prod.ext (hi_inv b) (hj_inv e), ?_⟩
    intro ⟨b, e⟩ h
    exact hi_free b (congr_arg Prod.fst h)
  · intro H_B _ _ _ H_E _ _ _ hB0 hB1 hB2 hE0 hE1 ι_B ι_E hιB0 hιB2 hιE0 hιE1 invDim
    have h00 : invDim 0 0 = 1 := by
      dsimp only [invDim]
      rw [hιB0, hιE0, tmap_id_id, sub_self, LinearMap.ker_zero, finrank_top,
        Module.finrank_tensorProduct, hB0, hE0, mul_one]
    have h01 : invDim 0 1 = 0 := by
      dsimp only [invDim]
      rw [hιB0, hιE1, tmap_id_neg, ker_neg_id_sub_id, finrank_bot]
    have h20 : invDim 2 0 = 0 := by
      dsimp only [invDim]
      rw [hιB2, hιE0, tmap_neg_id, ker_neg_id_sub_id, finrank_bot]
    have h21 : invDim 2 1 = 1 := by
      dsimp only [invDim]
      rw [hιB2, hιE1, tmap_neg_neg, sub_self, LinearMap.ker_zero, finrank_top,
        Module.finrank_tensorProduct, hB2, hE1, mul_one]
    have h1q : ∀ q : Fin 2, invDim 1 q = 0 := by
      intro q
      dsimp only [invDim]
      have hfin0 : Module.finrank ℂ (H_B 1 ⊗[ℂ] H_E q) = 0 := by
        rw [Module.finrank_tensorProduct, hB1, zero_mul]
      exact Nat.eq_zero_of_le_zero (hfin0 ▸ Submodule.finrank_le _)
    exact ⟨h00, by rw [h1q 0, h01], by rw [h20, h1q 1], h21⟩
