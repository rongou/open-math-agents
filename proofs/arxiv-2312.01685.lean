import OMAStatements.S_arxiv_2312_01685

open OMA.S_arxiv_2312_01685

namespace OMA.P_arxiv_2312_01685

theorem key {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (hA : (A : H →ₗ[ℝ] H).IsSymmetric) (μ : ℝ) (hμ : μ ≠ 0)
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] (hK : ∀ y ∈ K, A y = μ⁻¹ • y) :
    K.starProjection = μ • K.starProjection.comp A := by
  ext x
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_left,
    Submodule.inner_starProjection_left_eq_right, Submodule.inner_starProjection_left_eq_right,
    hA.apply_clm, hK _ (K.starProjection_apply_mem v), real_inner_smul_right, ← mul_assoc,
    mul_inv_cancel₀ hμ, one_mul]

end OMA.P_arxiv_2312_01685

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_01685.main := by
  intro H _ _ _ A μ hA hμ
  unfold eigenspaceProjection
  apply OMA.P_arxiv_2312_01685.key A hA μ hμ.ne'
  intro y hy
  have h := LinearMap.mem_ker.mp hy
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero] at h
  exact h
