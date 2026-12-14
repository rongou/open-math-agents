import OMAStatements.S_mo_267858

open Matrix OMA.S_mo_267858

theorem OMA.solution : type_of% @OMA.S_mo_267858.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [mass, damping]
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · show stiffness.conjTranspose = stiffness
      ext i j
      fin_cases i <;> fin_cases j <;> simp [stiffness]
    · intro v
      simp [stiffness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 0 - v 1)]
  · intro i
    fin_cases i <;> norm_num [stiffness, Fin.sum_univ_two]
  · rintro ⟨P, ⟨TM, hTM, hM⟩, _, ⟨TJ, hTJ, hJ⟩⟩
    let p : ComplexMatrix := ↑P
    have hm₀ : p 0 0 = p 0 0 * TM 0 0 := by
      simpa [p, mass, mul_apply, Fin.sum_univ_two, hTM] using
        congrArg (· 0 0) hM
    have hm₁ : 2 * p 1 0 = p 1 0 * TM 0 0 := by
      simpa [p, mass, mul_apply, Fin.sum_univ_two, hTM] using
        congrArg (fun Z : ComplexMatrix => Z 1 0) hM
    have hj₀ : p 0 0 - p 1 0 = p 0 0 * TJ 0 0 := by
      simpa [p, stiffness, mul_apply, Fin.sum_univ_two, hTJ, sub_eq_add_neg] using
        congrArg (· 0 0) hJ
    have hj₁ : -p 0 0 + p 1 0 = p 1 0 * TJ 0 0 := by
      simpa [p, stiffness, mul_apply, Fin.sum_univ_two, hTJ] using
        congrArg (fun Z : ComplexMatrix => Z 1 0) hJ
    have hcol : ¬ (p 0 0 = 0 ∧ p 1 0 = 0) := by
      rintro ⟨h₀, h₁⟩
      have hP : (↑P⁻¹ : ComplexMatrix) * p = 1 := P.inv_mul
      have h := congrArg (· 0 0) hP
      simp [mul_apply, Fin.sum_univ_two, h₀, h₁] at h
    have hp₀ : p 0 0 ≠ 0 := fun h₀ =>
      hcol ⟨h₀, by simpa [h₀] using hj₀⟩
    have hp₁ : p 1 0 ≠ 0 := fun h₁ =>
      hcol ⟨by simpa [h₁] using hj₁, h₁⟩
    have ht₀ : (1 : ℂ) = TM 0 0 := mul_left_cancel₀ hp₀ (by simpa using hm₀)
    have ht₁ : (2 : ℂ) = TM 0 0 :=
      mul_left_cancel₀ hp₁ (by simpa only [mul_comm (p 1 0) (2 : ℂ)] using hm₁)
    exact (by norm_num : (1 : ℂ) ≠ 2) (ht₀.trans ht₁.symm)
