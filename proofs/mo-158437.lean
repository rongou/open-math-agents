import OMAStatements.S_mo_158437

-- Credit: @Aranduil. The block-inverse strategy is also described in desk note 922135.
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_158437.main := by
  classical
  intro K U V W _ _ _ _ _ _ A B C D E F G H I hA hS
  let : Invertible A := invertibleOfIsUnitDet A hA
  have hs : IsUnit (I - G * ⅟A * C).det := by simpa only [invOf_eq_nonsing_inv] using hS
  let : Invertible (I - G * ⅟A * C) := invertibleOfIsUnitDet _ hs
  have hm : IsUnit (fromBlocks A C G I).det := by
    rw [det_fromBlocks₁₁]
    exact hA.mul hs
  refine ⟨hm, ?_⟩
  let : Invertible (fromBlocks A C G I) := invertibleOfIsUnitDet _ hm
  have hinv := invOf_fromBlocks₁₁_eq A C G I
  simp only [invOf_eq_nonsing_inv] at hinv
  rw [hinv, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]
  abel
