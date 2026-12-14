import OMAStatements.S_mo_416182

open OMA.S_mo_416182

private theorem detReal (u : Mat ℤ) : (toReal u).det = (u.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det u).symm

theorem OMA.solution : type_of% @OMA.S_mo_416182.main := by
  intro N hN
  constructor
  · intro a b ha hb
    constructor
    · rintro ⟨u, hu, hc, rfl⟩
      exact ⟨1, u, one_ne_zero, Or.inl hu, hc, by simp⟩
    · rintro ⟨t, u, ht, hu, hc, heq⟩
      have hd := congrArg Matrix.det heq
      rw [hb, Matrix.det_smul, Matrix.det_mul, detReal, ha] at hd
      norm_num at hd
      have hu' : u.det = 1 := by
        rcases hu with h | h
        · exact h
        · rw [h] at hd
          norm_num at hd
          nlinarith [sq_nonneg t]
      rw [hu'] at hd
      norm_num at hd
      rcases sq_eq_one_iff.mp hd.symm with rfl | rfl
      · exact ⟨u, hu', hc, by simpa using heq⟩
      · refine ⟨-u, ?_, ?_, ?_⟩
        · simpa [Matrix.det_neg] using hu'
        · simpa using dvd_neg.mpr hc
        · have hm : toReal (-u) = -toReal u := by
            ext i j
            simp [toReal]
          rw [hm, Matrix.neg_mul]
          simpa using heq
  · intro b hb
    have ex : ∃ u : Mat ℤ, (u.det = 1 ∨ u.det = -1) ∧
        (N : ℤ) ∣ u 1 0 ∧ toReal u * toReal u = 1 ∧
        0 < (toReal u * b).det := by
      rcases lt_or_gt_of_ne hb with hn | hp
      · let u : Mat ℤ := !![-1, 0; 0, 1]
        have hu : u.det = -1 := by norm_num [u, Matrix.det_fin_two]
        refine ⟨u, Or.inr hu, ?_, ?_, ?_⟩
        · simp [u]
        · ext i j
          fin_cases i <;> fin_cases j <;>
            norm_num [u, toReal, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.one_apply]
        · rw [Matrix.det_mul, detReal, hu]
          simpa using hn
      · let u : Mat ℤ := 1
        have hm : toReal u = 1 := by
          ext i j
          simp [u, toReal, Matrix.one_apply]
        exact ⟨u, Or.inl (by simp [u]), by simp [u, Matrix.one_apply],
          by simp [hm], by simpa [hm] using hp⟩
    obtain ⟨u, hu, hc, huu, hpos⟩ := ex
    let t := Real.sqrt (toReal u * b).det
    have ht : t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
    have hsq : t ^ 2 = (toReal u * b).det := Real.sq_sqrt hpos.le
    refine ⟨t⁻¹ • (toReal u * b), ?_, t, u, ht, hu, hc, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, ← hsq]
      field_simp
    · rw [Matrix.mul_smul, ← Matrix.mul_assoc, huu, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ ht, one_smul]
