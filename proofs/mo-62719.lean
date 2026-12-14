import OMAStatements.S_mo_62719

open OMA.S_mo_62719

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_62719.main := by
  intro n g J hg hJ _ c
  have hgT : gᵀ = g := by
    have h := hg.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hherm : (g + c • (g * J - J * g)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, hgT, hJ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub]
  have key : ∀ v : Fin (2 * n) → ℝ,
      ((1 + c • J) *ᵥ v) ⬝ᵥ (g *ᵥ ((1 + c • J) *ᵥ v)) -
        ((c • J) *ᵥ v) ⬝ᵥ (g *ᵥ ((c • J) *ᵥ v)) =
      star v ⬝ᵥ ((g + c • (g * J - J * g)) *ᵥ v) := by
    intro v
    have h1 : (J *ᵥ v) ⬝ᵥ (g *ᵥ v) = -(v ⬝ᵥ (J *ᵥ (g *ᵥ v))) := by
      have e : (J *ᵥ v) ⬝ᵥ (g *ᵥ v) = v ⬝ᵥ (Jᵀ *ᵥ (g *ᵥ v)) := by
        rw [dotProduct_mulVec v Jᵀ, vecMul_transpose]
      rw [e, hJ, neg_mulVec, dotProduct_neg]
    have h2 : (J *ᵥ v) ⬝ᵥ (g *ᵥ v) = v ⬝ᵥ (g *ᵥ (J *ᵥ v)) - v ⬝ᵥ (g *ᵥ (J *ᵥ v))
        + (J *ᵥ v) ⬝ᵥ (g *ᵥ v) := by ring
    simp only [star_trivial, add_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_smul,
      sub_mulVec, ← mulVec_mulVec, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_sub, smul_eq_mul, smul_sub]
    rw [h1]
    ring
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩ v hv
    have := h hv
    rw [← key] at this
    linarith
  · intro h
    refine ⟨hherm, fun v hv => ?_⟩
    rw [← key]
    have := h v hv
    linarith
