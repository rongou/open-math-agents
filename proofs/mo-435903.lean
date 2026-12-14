import OMAStatements.S_mo_435903

open OMA.S_mo_435903 in
theorem OMA.solution : type_of% @OMA.S_mo_435903.main := by
  refine ⟨2, 3, 2, 2,
    ![Matrix.diagonal ![1, 0, 1], Matrix.diagonal ![0, 1, 1]],
    ![!![1, 0; 0, 1], !![2, 0; 0, 2]], ?_, ?_⟩
  · intro i j k hjk
    fin_cases i <;> simp [Matrix.diagonal_apply_ne _ hjk]
  · rintro ⟨X, Y, hmin⟩
    have hL : ∀ X Y, loss (m := 2) (r := 3) (s := 2) (n := 2)
        ![Matrix.diagonal ![1, 0, 1], Matrix.diagonal ![0, 1, 1]]
        ![!![1, 0; 0, 1], !![2, 0; 0, 2]] X Y =
        (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1)^2 + (X 0 0 * Y 0 1 + X 0 2 * Y 2 1)^2 +
        (X 1 0 * Y 0 0 + X 1 2 * Y 2 0)^2 + (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1)^2 +
        ((X 0 1 * Y 1 0 + X 0 2 * Y 2 0 - 2)^2 + (X 0 1 * Y 1 1 + X 0 2 * Y 2 1)^2 +
        (X 1 1 * Y 1 0 + X 1 2 * Y 2 0)^2 + (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 - 2)^2) := by
      intro X Y
      simp [loss, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply]
      ring
    set L := loss (m := 2) (r := 3) (s := 2) (n := 2)
        ![Matrix.diagonal ![1, 0, 1], Matrix.diagonal ![0, 1, 1]]
        ![!![1, 0; 0, 1], !![2, 0; 0, 2]] X Y with hLdef
    have hpos : 0 < L := by
      rw [hLdef, hL]
      by_contra hcon
      push_neg at hcon
      have h1 := sq_nonneg (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1)
      have h2 := sq_nonneg (X 0 0 * Y 0 1 + X 0 2 * Y 2 1)
      have h3 := sq_nonneg (X 1 0 * Y 0 0 + X 1 2 * Y 2 0)
      have h4 := sq_nonneg (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1)
      have h5 := sq_nonneg (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 - 2)
      have h6 := sq_nonneg (X 0 1 * Y 1 1 + X 0 2 * Y 2 1)
      have h7 := sq_nonneg (X 1 1 * Y 1 0 + X 1 2 * Y 2 0)
      have h8 := sq_nonneg (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 - 2)
      have e1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith : (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 1)^2 = 0)
      have e2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith : (X 0 0 * Y 0 1 + X 0 2 * Y 2 1)^2 = 0)
      have e3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith : (X 1 0 * Y 0 0 + X 1 2 * Y 2 0)^2 = 0)
      have e4 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith : (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 1)^2 = 0)
      have e5 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith : (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 - 2)^2 = 0)
      have e6 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith : (X 0 1 * Y 1 1 + X 0 2 * Y 2 1)^2 = 0)
      have e7 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith : (X 1 1 * Y 1 0 + X 1 2 * Y 2 0)^2 = 0)
      have e8 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith : (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 - 2)^2 = 0)
      have k1 : 1 - X 0 2 * Y 2 0 - X 1 2 * Y 2 1 = 0 := by
        linear_combination -(X 1 0 * Y 0 1) * e1 + (X 1 0 * Y 0 0) * e2
          - (X 0 2 * Y 2 1) * e3 - (1 - X 0 2 * Y 2 0) * e4
      have k2 : 4 - 2 * X 0 2 * Y 2 0 - 2 * X 1 2 * Y 2 1 = 0 := by
        linear_combination -(X 1 1 * Y 1 1) * e5 + (X 1 1 * Y 1 0) * e6
          - (X 0 2 * Y 2 1) * e7 - (2 - X 0 2 * Y 2 0) * e8
      linarith
    set δ : ℝ := L / (L + 1) with hδ
    have hδpos : 0 < δ := by positivity
    have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by linarith)]; linarith
    have hδL : δ < L := by
      rw [hδ, div_lt_iff₀ (by linarith)]; nlinarith
    have := hmin !![1, δ, 0; 2/δ, 1, 1] !![1, 0; 2/δ, 1; -2/δ, 1]
    rw [hL] at this
    simp at this
    field_simp at this
    norm_num at this
    nlinarith [mul_pos hδpos hδpos, mul_lt_mul_of_pos_left hδ1 hδpos]
