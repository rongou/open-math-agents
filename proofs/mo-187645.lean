import OMAStatements.S_mo_187645

section

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_187645.main := by
  intro n M f hM
  have hMT : M.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hM
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := M.transpose⁻¹.mulVec
      invFun := M.transpose.mulVec
      map_add' := Matrix.mulVec_add _
      map_smul' := fun r v => Matrix.mulVec_smul _ r v
      left_inv := fun v => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMT),
          Matrix.one_mulVec]
      right_inv := fun v => by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMT),
          Matrix.one_mulVec] }
  have hdet : LinearMap.det e.symm.toLinearMap = M.det := by
    have hlin : e.symm.toLinearMap = Matrix.toLin' M.transpose := by
      ext v i
      rfl
    rw [hlin, LinearMap.det_toLin', Matrix.det_transpose]
  let ec : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := e.toContinuousLinearEquiv
  let em : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := ec.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map em volume = ENNReal.ofReal |M.det| • volume := by
    ext s hs
    rw [Measure.map_apply em.measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure (Fin n → ℝ))) e s
    change volume (e ⁻¹' s) = ENNReal.ofReal |M.det| * volume s
    rw [hpre, hdet]
  have hint := integral_map_equiv em f (μ := (volume : Measure (Fin n → ℝ)))
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at hint
  exact hint.symm

end
