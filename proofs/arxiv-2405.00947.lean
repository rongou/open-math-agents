import OMAStatements.S_arxiv_2405_00947
import Mathlib
open Matrix OMA.S_arxiv_2405_00947 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00947.main := by
  intro m n L B₁ B₂ β demand current hL
  have key : ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ), M.IsHermitian →
      ∀ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
        (f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt f f' z →
      HasFDerivAt (fun ε => inner ℝ (f ε) (M.toEuclideanLin (f ε)))
        ((2 : ℝ) • (innerSL ℝ (M.toEuclideanLin (f z))).comp f') z := by
    intro k M hM f f' z hf
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.2 hM
    have hg : HasFDerivAt (fun ε => M.toEuclideanLin (f ε))
        ((LinearMap.toContinuousLinearMap M.toEuclideanLin).comp f') z :=
      (LinearMap.toContinuousLinearMap M.toEuclideanLin).hasFDerivAt.comp z hf
    have hi := HasFDerivAt.inner (𝕜 := ℝ) hf hg
    refine hi.congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [← hsym, real_inner_comm (f' h)]
    ring
  have hLh : L.IsHermitian := hL.1
  have hDh : (Matrix.diagonal β).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  constructor
  · have hf : HasFDerivAt (fun ε => B₁ + B₂.toEuclideanLin ε)
        (LinearMap.toContinuousLinearMap B₂.toEuclideanLin) 0 :=
      (LinearMap.toContinuousLinearMap B₂.toEuclideanLin).hasFDerivAt.const_add B₁
    have h := key m L hLh _ _ 0 hf
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h.congr_fderiv ?_
    ext w
    have e1 : ∀ v, inner ℝ (B₂ᵀ.toEuclideanLin v) w = inner ℝ v (B₂.toEuclideanLin w) := by
      intro v
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, map_zero, add_zero, e1]
  · have hf : HasFDerivAt (fun c : EuclideanSpace ℝ (Fin n) => c - demand)
        (ContinuousLinearMap.id ℝ _) current := (hasFDerivAt_id current).sub_const demand
    have h := key n (Matrix.diagonal β) hDh _ _ current hf
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
