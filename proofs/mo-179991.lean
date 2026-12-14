import OMAStatements.S_mo_179991

open OMA.S_mo_179991

lemma OMA.ps_pos (q t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < powerSum q t := by
  unfold powerSum
  rcases h1.lt_or_eq with h | h
  · have := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < 1 - t) q
    have := Real.rpow_nonneg h0 q
    linarith
  · subst h
    simp only [Real.one_rpow, sub_self]
    have := Real.rpow_nonneg (le_refl (0:ℝ)) q
    linarith

lemma OMA.key (q x y : ℝ) (_hx : 0 ≤ x) (hx1 : x < 1) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    (1 - x) ^ q * powerSum q (y / (1 - x)) = y ^ q + (1 - x - y) ^ q := by
  unfold powerSum
  have hpos : (0:ℝ) < 1 - x := by linarith
  have e : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by field_simp
  rw [e, Real.div_rpow hy hpos.le, Real.div_rpow (by linarith) hpos.le]
  have := Real.rpow_pos_of_pos hpos q
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_179991.main := by
  intro q hq
  have hq' : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  refine ⟨?_, ?_, ?_⟩
  · intro p r hp hr
    unfold qInformation
    rw [Real.mul_rpow hp.le hr.le]
    field_simp
    ring
  · intro x hx hx1
    unfold tsallis qInformation powerSum
    have h1 : x * x ^ (q - 1) = x ^ q := by
      rw [Real.rpow_sub hx, Real.rpow_one]; field_simp
    have h2 : (1 - x) * (1 - x) ^ (q - 1) = (1 - x) ^ q := by
      rw [Real.rpow_sub (by linarith), Real.rpow_one]
      have : (0:ℝ) < 1 - x := by linarith
      field_simp
    field_simp
    linear_combination (-(1:ℝ)) * h1 - h2
  · intro x y hx hx1 hy hy1 hxy _
    have kx := OMA.key q x y hx hx1 hy hxy
    have ky := OMA.key q y x hy hy1 hx (by linarith)
    have e : 1 - y - x = 1 - x - y := by ring
    rw [e] at ky
    have px := OMA.ps_pos q x hx hx1.le
    have py := OMA.ps_pos q y hy hy1.le
    have hpx : (0:ℝ) < 1 - x := by linarith
    have hpy : (0:ℝ) < 1 - y := by linarith
    have p1 := OMA.ps_pos q (y / (1 - x)) (div_nonneg hy hpx.le)
      ((div_le_one hpx).mpr (by linarith))
    have p2 := OMA.ps_pos q (x / (1 - y)) (div_nonneg hx hpy.le)
      ((div_le_one hpy).mpr (by linarith))
    constructor
    · unfold tsallis
      have hx' : powerSum q x = x ^ q + (1 - x) ^ q := rfl
      have hy' : powerSum q y = y ^ q + (1 - y) ^ q := rfl
      field_simp
      linear_combination kx - ky + hx' - hy'
    · unfold renyi
      have c : ∀ t, 0 < powerSum q t → Real.exp ((1 - q) * (Real.log (powerSum q t) / (1 - q))) = powerSum q t := by
        intro t ht
        rw [mul_div_cancel₀ _ hq', Real.exp_log ht]
      rw [c _ px, c _ py, c _ p1, c _ p2]
      have hx' : powerSum q x = x ^ q + (1 - x) ^ q := rfl
      have hy' : powerSum q y = y ^ q + (1 - y) ^ q := rfl
      linear_combination kx - ky + hx' - hy'
