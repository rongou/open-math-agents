import OMAReductions.R_oeis_a344845_R1

-- Step oeis-a344845.R1.H1: 3 m^2 < 4 a^2 gives (sqrt(3/4) m)^2 < a^2, hence sqrt(3/4) m < a.
-- Credit: @58trgrgy2s-oss

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a344845_R1.H1 := by
  intro h n hn
  have h1 : (3 : ℝ) * (OMA.S_oeis_a344845.m n : ℝ) ^ 2 < 4 * (OMA.S_oeis_a344845.a n : ℝ) ^ 2 := by
    exact_mod_cast h n hn
  apply lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith
