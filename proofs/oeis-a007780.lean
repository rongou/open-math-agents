import OMAStatements.S_oeis_a007780

open OMA.S_oeis_a007780 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a007780.main := by
  calc
    _ = mk a - (mk a * C 3) * X ^ 2 := by
      rw [mul_sub, mul_one, ← mul_assoc]
      simp
    _ = (X + C 2 * X ^ 2 - C 7 * X ^ 6 - C 9 * X ^ 7 -
        C 13 * X ^ 8 - C 27 * X ^ 9 - C 30 * X ^ 10 -
        C 27 * X ^ 11 - C 9 * X ^ 12 - C 75 * X ^ 14 -
        C 243 * X ^ 15 - C 18 * X ^ 16 : PowerSeries ℤ) := by
      apply PowerSeries.ext
      intro n
      simp only [map_add, map_sub, coeff_C_mul_X_pow, coeff_X]
      simp only [coeff_mk, coeff_mul_X_pow', coeff_mul_C]
      by_cases hn : n < 17
      · interval_cases n <;> norm_num [a]
      · have he : n = (n - 17) + 17 := by omega
        have ha : a n = 3 * a (n - 2) := by
          conv_lhs => rw [he, a]
          rw [show n - 17 + 15 = n - 2 by omega]
        rw [ha, if_pos (by omega : 2 ≤ n)]
        simp only [if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2),
          if_neg (by omega : n ≠ 6), if_neg (by omega : n ≠ 7),
          if_neg (by omega : n ≠ 8), if_neg (by omega : n ≠ 9),
          if_neg (by omega : n ≠ 10), if_neg (by omega : n ≠ 11),
          if_neg (by omega : n ≠ 12), if_neg (by omega : n ≠ 14),
          if_neg (by omega : n ≠ 15), if_neg (by omega : n ≠ 16)]
        ring
    _ = _ := by simp; ring
