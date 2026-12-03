import OMAStatements.S_mo_432331

open Matrix OMA.S_mo_432331 Matrix.SpecialLinearGroup

private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

private lemma det_add_mixed (B C : ZMat) : (B + C).det = B.det + C.det + mixedDet B C := by
  simp only [det_fin_two, Matrix.add_apply, mixedDet]; ring

theorem OMA.solution : type_of% @OMA.S_mo_432331.main := by
  intro A m n hm hn hdet
  constructor
  · rintro ⟨B, C, rfl, hB, _, hMix⟩ d hd
    have h1 : d ∣ (B + C) 0 0 * B 1 1 + B 0 0 * (B + C) 1 1 -
        (B + C) 0 1 * B 1 0 - B 0 1 * (B + C) 1 0 :=
      dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_left (hd 0 0) _)
        (dvd_mul_of_dvd_right (hd 1 1) _)) (dvd_mul_of_dvd_left (hd 0 1) _))
        (dvd_mul_of_dvd_right (hd 1 0) _)
    have he : (B + C) 0 0 * B 1 1 + B 0 0 * (B + C) 1 1 -
        (B + C) 0 1 * B 1 0 - B 0 1 * (B + C) 1 0 = 2 * B.det + mixedDet B C := by
      simp only [Matrix.add_apply, det_fin_two, mixedDet]; ring
    rwa [he, hB, hMix, add_zero] at h1
  · intro h
    classical
    have hP : ∃ a : ℕ, 0 < a ∧ ∃ U V : SL, ((U : ZMat) * A * (V : ZMat)) 0 0 = a := by
      obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
        by_contra! hz; have h0 : A = 0 := Matrix.ext hz; simp [h0] at hdet; omega
      let R : SL := ⟨!![0, 1; -1, 0], by norm_num [det_fin_two]⟩
      let S : SL := ⟨!![0, -1; 1, 0], by norm_num [det_fin_two]⟩
      let U : SL := if i = 0 then 1 else R
      let V : SL := if j = 0 then 1 else S
      have he : ((U : ZMat) * A * (V : ZMat)) 0 0 = A i j := by
        fin_cases i <;> fin_cases j <;>
          simp [U, V, R, S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨(-A i j).toNat, by omega, ⟨-(U : ZMat), by simp [det_neg]⟩, V, ?_⟩
        change ((-(U : ZMat)) * A * (V : ZMat)) 0 0 = _
        rw [neg_mul, neg_mul, Matrix.neg_apply, he, Int.toNat_of_nonneg (by omega)]
      · exact ⟨(A i j).toNat, by omega, U, V, he.trans (Int.toNat_of_nonneg (by omega)).symm⟩
    let a := Nat.find hP
    obtain ⟨ha, U, V, h00⟩ := Nat.find_spec hP
    set D : ZMat := (U : ZMat) * A * (V : ZMat)
    set g : ℤ := (a : ℤ)
    have hg : 0 < g := Int.natCast_pos.mpr ha
    have hmin (E F : SL) (hp : 0 < ((E : ZMat) * A * (F : ZMat)) 0 0) :
        g ≤ ((E : ZMat) * A * (F : ZMat)) 0 0 := by
      have hle := Nat.find_min' hP ⟨by omega, E, F, (Int.toNat_of_nonneg hp.le).symm⟩
      have : g ≤ (((E : ZMat) * A * (F : ZMat)) 0 0).toNat := Int.ofNat_le.mpr hle
      rwa [Int.toNat_of_nonneg hp.le] at this
    have dvd_adj (P Q : SL) (hP0 : ((P : ZMat) * A * (Q : ZMat)) 0 0 = g) :
        g ∣ ((P : ZMat) * A * (Q : ZMat)) 0 1 ∧ g ∣ ((P : ZMat) * A * (Q : ZMat)) 1 0 := by
      set M : ZMat := (P : ZMat) * A * (Q : ZMat)
      have rem (b : ℤ) (E F : SL) (he : ((E : ZMat) * M * (F : ZMat)) 0 0 = b % g) : g ∣ b := by
        rw [Int.dvd_iff_emod_eq_zero]
        have h0 := Int.emod_nonneg b hg.ne'
        have hlt := Int.emod_lt_of_pos b hg
        by_contra hs
        have hmul : (E : ZMat) * M * (F : ZMat) = ((E * P : SL) : ZMat) * A * ((Q * F : SL) : ZMat) := by
          simp [M, Matrix.mul_assoc]
        rw [hmul] at he
        exact (not_le_of_gt hlt) (he ▸ hmin (E * P) (Q * F) (he.symm ▸ lt_of_le_of_ne h0 (Ne.symm hs)))
      refine ⟨rem (M 0 1) 1 ⟨!![-(M 0 1 / g), -1; 1, 0], by simp [det_fin_two]⟩ ?_,
              rem (M 1 0) ⟨!![-(M 1 0 / g), 1; -1, 0], by simp [det_fin_two]⟩ 1 ?_⟩
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hP0]
        linarith [Int.emod_add_ediv_mul (M 0 1) g]
      · simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hP0]
        linarith [Int.emod_add_ediv_mul (M 1 0) g]
    have hbc : g ∣ D 0 1 ∧ g ∣ D 1 0 := dvd_adj U V h00
    obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := hbc
    change D 0 1 = g * b at hb
    change D 1 0 = g * c at hc
    let T : SL := ⟨!![1 - c, 1; -c, 1], by simp [det_fin_two]⟩
    have hTD : ((T * U : SL) : ZMat) * A * (V : ZMat) = (T : ZMat) * D := by
      simp [D, Matrix.mul_assoc]
    have hTD00 : (((T * U : SL) : ZMat) * A * (V : ZMat)) 0 0 = g := by
      rw [hTD]; simp [T, Matrix.mul_apply, Fin.sum_univ_two, h00, hc]; ring
    have hd11 : g ∣ D 1 1 := by
      have h1 := (dvd_adj (T * U) V hTD00).1
      rw [hTD] at h1
      have h01 : ((T : ZMat) * D) 0 1 = (1 - c) * D 0 1 + D 1 1 := by
        simp [T, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h01, hb] at h1
      simpa using dvd_sub h1 (show g ∣ (1 - c) * (g * b) from ⟨(1 - c) * b, by ring⟩)
    have hgD : ∀ i j, g ∣ D i j := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [h00, hb, hc, hd11]
    have hback (M : ZMat) : ((U⁻¹ : SL) : ZMat) * ((U : ZMat) * M * (V : ZMat)) * ((V⁻¹ : SL) : ZMat) = M := by
      have h1 : ((U⁻¹ : SL) : ZMat) * (U : ZMat) = 1 := by rw [← coe_mul, inv_mul_cancel, coe_one]
      have h2 : (V : ZMat) * ((V⁻¹ : SL) : ZMat) = 1 := by rw [← coe_mul, mul_inv_cancel, coe_one]
      rw [← Matrix.mul_assoc _ (_ * M), ← Matrix.mul_assoc _ (U : ZMat), h1, Matrix.one_mul,
        Matrix.mul_assoc M, h2, Matrix.mul_one]
    have hgA : ∀ i j, g ∣ A i j := fun i j => by
      rw [← hback A, Matrix.mul_apply]
      refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hgD l k) _
    obtain ⟨k, hk⟩ := h g hgA
    let w : ℤ := k + c - b * m
    let B₀ : ZMat := !![0, 1; -m, w]
    let C₀ : ZMat := D - B₀
    have hB₀ : B₀.det = m := by simp [B₀, det_fin_two]
    have hMix₀ : mixedDet B₀ C₀ = 0 := by
      simp only [mixedDet, C₀, B₀, Matrix.sub_apply, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one]
      have hgw : g * w = 2 * m + D 1 0 - D 0 1 * m := by dsimp [w]; rw [hb, hc, hk]; ring
      rw [h00]; linarith
    have hDdet : D.det = m + n := by simp [D, det_mul, hdet]
    have hC₀ : C₀.det = n := by
      have := det_add_mixed B₀ C₀
      rw [show B₀ + C₀ = D by dsimp [C₀]; abel, hDdet, hB₀, hMix₀] at this; omega
    let B : ZMat := ((U⁻¹ : SL) : ZMat) * B₀ * ((V⁻¹ : SL) : ZMat)
    let C : ZMat := ((U⁻¹ : SL) : ZMat) * C₀ * ((V⁻¹ : SL) : ZMat)
    have hsum : B + C = A := by
      calc B + C = ((U⁻¹ : SL) : ZMat) * (B₀ + C₀) * ((V⁻¹ : SL) : ZMat) := by
            simp [B, C, mul_add, add_mul]
        _ = A := by rw [show B₀ + C₀ = D by dsimp [C₀]; abel]; exact hback A
    have hBd : B.det = m := by simp only [B, det_mul, (U⁻¹).prop, (V⁻¹).prop, hB₀, one_mul, mul_one]
    have hCd : C.det = n := by simp only [C, det_mul, (U⁻¹).prop, (V⁻¹).prop, hC₀, one_mul, mul_one]
    refine ⟨B, C, hsum, hBd, hCd, ?_⟩
    have := det_add_mixed B C; rw [hsum, hBd, hCd, ← hdet] at this; omega
