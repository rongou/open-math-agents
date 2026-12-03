import OMAReductions.R_oeis_a065713_R1

open OMA.S_oeis_a065713

theorem OMA.solution : OMA.R_oeis_a065713_R1.H1 := by
  rintro ⟨h1, h2⟩
  refine ⟨fun n hn => ?_, h2⟩
  have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hc : (2 * (n:ℝ)) < (4:ℝ) ^ (a n) := by exact_mod_cast h1 n hn
  have hlt : Real.logb 4 (2 * (n:ℝ)) < (a n : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact hc
  rw [Real.logb_mul two_ne_zero hn'.ne'] at hlt
  have hpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h42 : Real.logb 4 2 = 1 / 2 := by
    rw [Real.logb, hl, div_eq_iff (mul_pos two_pos hpos).ne']
    ring
  rw [h42] at hlt
  linarith
