import OMAStatements.S_mo_509165

open OMA.S_mo_509165

theorem OMA.solution : type_of% @OMA.S_mo_509165.main := by
  intro r hr
  have hr1 : 17 / 2 < r := by
    by_contra hcon
    push_neg at hcon
    nlinarith [sq_nonneg (r - 1 / 4), sq_nonneg r, mul_nonneg (sub_nonneg.mpr hcon) (sq_nonneg (r - 1 / 4))]
  have hs2 : Real.sqrt (1 + 8 * r) ^ 2 = 1 + 8 * r := Real.sq_sqrt (by linarith)
  have hs0 : (83 : ℝ) / 10 < Real.sqrt (1 + 8 * r) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith
  generalize Real.sqrt (1 + 8 * r) = s at hs2 hs0 ⊢
  have hspos : 0 < s := by linarith
  have hq : (58 / s) * s = 58 := div_mul_cancel₀ _ hspos.ne'
  generalize 58 / s = q at hq ⊢
  have hqpos : 0 < q := by nlinarith
  have hA : 0 < 74 - 8 * r + q := by
    have hr2 : r < 9 := by nlinarith [sq_nonneg r]
    linarith
  have ht2 : Real.sqrt (74 - 8 * r + q) ^ 2 = 74 - 8 * r + q := Real.sq_sqrt hA.le
  have ht0 : 0 < Real.sqrt (74 - 8 * r + q) := Real.sqrt_pos.mpr hA
  generalize Real.sqrt (74 - 8 * r + q) = t at ht2 ht0 ⊢
  have hP : s ^ 6 - 75 * s ^ 4 + 403 * s ^ 2 - 841 = 0 := by
    linear_combination 512 * hr +
      (64 * r ^ 2 + 8 * r * s ^ 2 - 584 * r + s ^ 4 - 74 * s ^ 2 + 329) * hs2
  have ht2' : t ^ 2 = 75 - s ^ 2 + q := by linear_combination ht2 + hs2
  have key2 : -2 * ((5 + s) / 4 * (-((2 * s ^ 2 + 10 * s - 50 - q) / 64)
      - (5 + s) / 4 * ((5 - s) / 4)) + (5 - s) / 4 * ((2 * s ^ 2 + 10 * s - 50 - q) / 64)) = 3 := by
    linear_combination (-1 / 64 : ℝ) * hq
  have key1s : s ^ 2 * (2 * ((2 * s ^ 2 + 10 * s - 50 - q) / 64) * (-((2 * s ^ 2 + 10 * s - 50 - q) / 64)
      - (5 + s) / 4 * ((5 - s) / 4)) - 1) = 0 := by
    linear_combination (-q * s / 2048 + 5 * s ^ 2 / 512 - 29 / 1024) * hq + (1 / 512 : ℝ) * hP
  have key1 : 2 * ((2 * s ^ 2 + 10 * s - 50 - q) / 64) * (-((2 * s ^ 2 + 10 * s - 50 - q) / 64)
      - (5 + s) / 4 * ((5 - s) / 4)) = 1 := by
    have h := (mul_eq_zero.mp key1s).resolve_left (pow_ne_zero 2 hspos.ne')
    linarith
  have hpos : 0 < s ^ 2 - 75 + q := by
    have h1 : 0 < s * (s ^ 2 - 75 + q) := by
      nlinarith [mul_pos (sub_pos.mpr hs0) (show (0 : ℝ) < s ^ 2 + 83 / 10 * s - 611 / 100 by nlinarith)]
    exact pos_of_mul_pos_right h1 hspos.le
  refine ⟨by intro h; linarith, fun x => ?_⟩
  have hfac : 2 * x ^ 4 - 5 * x ^ 3 + 3 * x + 1 =
      2 * ((x - (5 + s - t) / 8) * (x - (5 + s + t) / 8)) *
        (x ^ 2 - (5 - s) / 4 * x + (-((2 * s ^ 2 + 10 * s - 50 - q) / 64)
          - (5 + s) / 4 * ((5 - s) / 4))) := by
    linear_combination (-x) * key2 - key1 +
      (1 / 32 : ℝ) * (x ^ 2 - (5 - s) / 4 * x + (-((2 * s ^ 2 + 10 * s - 50 - q) / 64)
          - (5 + s) / 4 * ((5 - s) / 4))) * ht2'
  have hQ : 0 < x ^ 2 - (5 - s) / 4 * x + (-((2 * s ^ 2 + 10 * s - 50 - q) / 64)
          - (5 + s) / 4 * ((5 - s) / 4)) := by
    nlinarith [sq_nonneg (x - (5 - s) / 8)]
  rw [hfac]
  constructor
  · intro h
    have h' : (x - (5 + s - t) / 8) * (x - (5 + s + t) / 8) = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · linarith
      · linarith
    rcases mul_eq_zero.mp h' with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> ring
