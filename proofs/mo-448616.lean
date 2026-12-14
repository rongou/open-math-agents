import OMAStatements.S_mo_448616

theorem OMA.solution : type_of% @OMA.S_mo_448616.main := by
  intro R _ _ M
  by_cases hd : M.1 1 1 = 0
  · let M₁ : Matrix.SpecialLinearGroup (Fin 2) R :=
      ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    let M₁_inv : Matrix.SpecialLinearGroup (Fin 2) R :=
      ⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two]⟩
    have hmul : M₁ * M₁_inv = 1 := by
      ext i j
      change (M₁.1 * M₁_inv.1) i j = (1 : Matrix (Fin 2) (Fin 2) R) i j
      fin_cases i <;> fin_cases j <;>
        simp [M₁, M₁_inv, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨M₁, M₁_inv * M, ?_, by simp [M₁], ?_⟩
    · rw [← mul_assoc, hmul, one_mul]
    · have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
        have h := M.2
        rw [Matrix.det_fin_two] at h
        exact h
      rw [hd, mul_zero, zero_sub] at hdet
      have hb : M.1 0 1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul, neg_zero] at hdet
        exact zero_ne_one hdet
      have hEntry : (M₁_inv * M).1 0 1 = M.1 0 1 := by
        change (M₁_inv.1 * M.1) 0 1 = M.1 0 1
        simp [M₁_inv, Matrix.mul_apply, Fin.sum_univ_two, hd]
      rw [hEntry]
      exact hb
  · let M₁ : Matrix.SpecialLinearGroup (Fin 2) R :=
      ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
    let M₁_inv : Matrix.SpecialLinearGroup (Fin 2) R :=
      ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    have hmul : M₁ * M₁_inv = 1 := by
      ext i j
      change (M₁.1 * M₁_inv.1) i j = (1 : Matrix (Fin 2) (Fin 2) R) i j
      fin_cases i <;> fin_cases j <;>
        simp [M₁, M₁_inv, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨M₁, M₁_inv * M, ?_, by simp [M₁], ?_⟩
    · rw [← mul_assoc, hmul, one_mul]
    · have hEntry : (M₁_inv * M).1 0 1 = -M.1 1 1 := by
        change (M₁_inv.1 * M.1) 0 1 = -M.1 1 1
        simp [M₁_inv, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hEntry]
      exact neg_ne_zero.mpr hd
