import OMAStatements.S_mo_16655

open OMA.S_mo_16655

theorem OMA.solution : type_of% @OMA.S_mo_16655.main := by
  refine ⟨?_, ?_⟩
  · intro n _ _ A B
    unfold gramVolume
    have h : Matrix.det ((A * B).transpose * (A * B))
        = Matrix.det A ^ 2 * Matrix.det (B.transpose * B) := by
      simp only [Matrix.transpose_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  · intro n _ _ s f f' g hs hf' hf
    exact MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      MeasureTheory.volume hs hf' hf g
