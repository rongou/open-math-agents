import OMAReductions.R_OeisA113213_conjecture_R1_H2_R1

-- Credit: @eltociear
-- An eventual bound a n ≤ C * n ^ 3 over ℕ, cast to ℝ (both sides nonnegative), is exactly the
-- bound required by `IsBigO.of_bound` with constant C.

open Filter Asymptotics OeisA113213 in
theorem OMA.solution : OMA.R_OeisA113213_conjecture_R1_H2_R1.H1 := by
  rintro ⟨C, N, h⟩
  refine IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast h n hn
