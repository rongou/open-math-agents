import OMAStatements.S_mo_256504

open OMA.S_mo_256504

theorem OMA.solution : type_of% @OMA.S_mo_256504.main := by
  constructor
  · intro M t A ht ⟨hM, _hA, hEq⟩
    have hM_unit : IsUnit M.det := by rw [hM]; exact isUnit_one
    have hmul : M⁻¹ * (flowMat t * M) = A.map (Int.cast : ℤ → ℝ) := by
      rw [hEq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mul]
    have htr : (A.map (Int.cast : ℤ → ℝ)).trace = (flowMat t).trace := by
      rw [← hmul, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_unit,
        Matrix.mul_one]
    have htr_cast : (A.map (Int.cast : ℤ → ℝ)).trace = (A.trace : ℝ) := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have htr_flow : (flowMat t).trace = Real.exp t + Real.exp (-t) := by
      simp [flowMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hgt2 : (2 : ℝ) < Real.exp t + Real.exp (-t) := by
      rw [Real.exp_neg]
      have hsq : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hdiv : 0 < (Real.exp t - 1) ^ 2 / Real.exp t := div_pos hsq hexp_pos
      have hrew : (Real.exp t - 1) ^ 2 / Real.exp t = Real.exp t + (Real.exp t)⁻¹ - 2 := by
        field_simp
        ring
      linarith
    have hcast_gt : (2 : ℝ) < (A.trace : ℝ) := by
      rw [← htr_cast, htr, htr_flow]
      exact hgt2
    exact_mod_cast hcast_gt
  · intro A hdet htr
    set a : ℤ := A 0 0
    set b : ℤ := A 0 1
    set c : ℤ := A 1 0
    set d : ℤ := A 1 1
    have hdet' : a * d - b * c = 1 := by
      simpa [a, b, c, d, Matrix.det_fin_two] using hdet
    have htr' : 2 < a + d := by
      simpa [a, d, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
    have hc_ne : c ≠ 0 := by
      intro hc
      have had : a * d = 1 := by rw [hc, mul_zero, sub_zero] at hdet'; exact hdet'
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;> omega
    have hc_neR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
    have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet'
    set T : ℝ := (a : ℝ) + (d : ℝ)
    have hT : (3 : ℝ) ≤ T := by
      dsimp [T]
      have : (3 : ℤ) ≤ a + d := by omega
      exact_mod_cast this
    have hdisc_pos : 0 < T ^ 2 - 4 := by nlinarith
    set s : ℝ := Real.sqrt (T ^ 2 - 4)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
    have hs_sq : s ^ 2 = T ^ 2 - 4 := Real.sq_sqrt (le_of_lt hdisc_pos)
    set lam : ℝ := (T + s) / 2
    set mu : ℝ := (T - s) / 2
    have hlam_gt1 : 1 < lam := by
      dsimp [lam]
      linarith
    have hlam_pos : 0 < lam := by linarith
    have hlam_mul_mu : lam * mu = 1 := by
      dsimp [lam, mu]
      nlinarith [hs_sq]
    have hlam_sq : lam ^ 2 = T * lam - 1 := by
      dsimp [lam]
      nlinarith [hs_sq]
    have hmu_sq : mu ^ 2 = T * mu - 1 := by
      dsimp [mu]
      nlinarith [hs_sq]
    set t : ℝ := Real.log lam
    have ht_pos : 0 < t := Real.log_pos hlam_gt1
    have hexp_t : Real.exp t = lam := Real.exp_log hlam_pos
    have hexp_neg_t : Real.exp (-t) = mu := by
      rw [Real.exp_neg, hexp_t]
      have hne : lam ≠ 0 := ne_of_gt hlam_pos
      field_simp
      linarith [hlam_mul_mu]
    set D : ℝ := (c : ℝ) * (mu - lam)
    have hmu_sub_lam : mu - lam = -s := by dsimp [lam, mu]; ring
    have hD_ne : D ≠ 0 := by
      dsimp [D]
      rw [hmu_sub_lam]
      exact mul_ne_zero hc_neR (neg_ne_zero.mpr (ne_of_gt hs_pos))
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(c : ℝ) / D, (lam - (a : ℝ)) / D; (c : ℝ), mu - (a : ℝ)]
    refine ⟨M, t, ht_pos, ?_, hdet, ?_⟩
    · simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp [hD_ne]
      dsimp [D]
      ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [flowMat, M, Matrix.mul_apply, Fin.sum_univ_two, hexp_t, hexp_neg_t]
      · field_simp [hD_ne]; change lam * (c : ℝ) = (c : ℝ) * (a : ℝ) + (lam - (a : ℝ)) * (c : ℝ); ring
      · field_simp [hD_ne]
        change lam * (lam - (a : ℝ)) = (c : ℝ) * (b : ℝ) + (lam - (a : ℝ)) * (d : ℝ)
        nlinarith [hlam_sq, hdetR]
      · change mu * (c : ℝ) = (c : ℝ) * (a : ℝ) + (mu - (a : ℝ)) * (c : ℝ); ring
      · change mu * (mu - (a : ℝ)) = (c : ℝ) * (b : ℝ) + (mu - (a : ℝ)) * (d : ℝ)
        nlinarith [hmu_sq, hdetR]
