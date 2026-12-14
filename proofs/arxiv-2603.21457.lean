import OMAStatements.S_arxiv_2603_21457

open OMA.S_arxiv_2603_21457

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_21457.main := by
  intro N H Dp Dm a b E L hH hE hdiss H₂ C P Q
  have hHt : Hᵀ = H := by
    have h1 := hH.1.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hdet : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hH₂t : H₂ᵀ = H₂ := by
    show (fromBlocks H 0 0 H)ᵀ = fromBlocks H 0 0 H
    rw [fromBlocks_transpose, hHt, transpose_zero]
  have hdet₂ : IsUnit H₂.det := by
    show IsUnit (fromBlocks H 0 0 H).det
    rw [det_fromBlocks_zero₂₁]
    exact hdet.mul hdet
  have hEt : Eᵀ = E := by
    show (endpoint b b - endpoint a a)ᵀ = endpoint b b - endpoint a a
    simp [endpoint, transpose_sub]
  have hLt : Lᵀ = -L := by
    show (endpoint b a - endpoint a b)ᵀ = -(endpoint b a - endpoint a b)
    simp [endpoint, transpose_sub]
  have hD : (twoBlocks Dp)ᵀ * H₂ + H₂ * twoBlocks Dm = fromBlocks E 0 0 E := by
    show (fromBlocks Dp 0 0 Dp)ᵀ * fromBlocks H 0 0 H + fromBlocks H 0 0 H * fromBlocks Dm 0 0 Dm
      = fromBlocks E 0 0 E
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
    simp [hE]
  set M : Matrix (Fin (N + 1) ⊕ Fin (N + 1)) (Fin (N + 1) ⊕ Fin (N + 1)) ℝ :=
    fromBlocks (-E) L L (-E) with hM
  have hMsum : fromBlocks E 0 0 E + (1 / 2 : ℝ) • (Mᵀ + M) = 0 := by
    rw [hM, fromBlocks_transpose, transpose_neg, hEt, hLt, fromBlocks_add, fromBlocks_smul,
      fromBlocks_add]
    rw [← fromBlocks_zero]
    congr 1 <;> ext i j <;> simp <;> ring
  have key : Pᵀ * H₂ + H₂ * Q = 0 := by
    have hC : C = (1 / 2 : ℝ) • (H₂⁻¹ * M) := rfl
    have hP : P = twoBlocks Dp + C := rfl
    have hQ : Q = twoBlocks Dm + C := rfl
    rw [hP, hQ, hC, transpose_add, transpose_smul, transpose_mul, transpose_nonsing_inv, hH₂t,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc, nonsing_inv_mul _ hdet₂,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hdet₂, Matrix.mul_one, Matrix.one_mul]
    rw [← hMsum, ← hD]
    rw [smul_add]
    abel
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · rw [← vecMul_transpose P u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      ← dotProduct_add, ← add_mulVec, key, zero_mulVec, dotProduct_zero]
  · have hPQ : P - Q = twoBlocks Dp - twoBlocks Dm := by
      show twoBlocks Dp + C - (twoBlocks Dm + C) = twoBlocks Dp - twoBlocks Dm
      abel
    refine ⟨by rw [hPQ], ?_⟩
    show u ⬝ᵥ (fromBlocks H 0 0 H *ᵥ ((fromBlocks Dp 0 0 Dp - fromBlocks Dm 0 0 Dm) *ᵥ u)) ≤ 0
    rw [mulVec_mulVec]
    have hsub : fromBlocks Dp 0 0 Dp - fromBlocks Dm 0 0 Dm
        = fromBlocks (Dp - Dm) (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) 0 (Dp - Dm) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp
    rw [hsub, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add]
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 := hdiss (u ∘ Sum.inl)
    have h2 := hdiss (u ∘ Sum.inr)
    simp only [dotProduct, Function.comp_apply] at h1 h2
    linarith
