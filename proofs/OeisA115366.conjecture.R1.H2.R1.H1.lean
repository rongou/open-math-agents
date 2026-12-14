import OMAReductions.R_OeisA115366_conjecture_R1_H2_R1

-- Credit: @eltociear
-- Take α = 1.77, β = 1.78. For n ≥ max N₀ 1, π'(10^n) ≥ π'(3) = 1 > 0, and dividing
-- 177 π'(10^n) ≤ 100 a n ≤ 178 π'(10^n) by 100 π'(10^n) gives the two bounds.

open Filter OeisA115366 in
theorem OMA.solution : OMA.R_OeisA115366_conjecture_R1_H2_R1.H1 := by
  rintro ⟨N0, h⟩
  refine ⟨1.77, 1.78, le_refl _, le_refl _, ?_⟩
  filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
  obtain ⟨h1, h2⟩ := h n (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hge : 3 ≤ 10 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn1)
  have hcnt : 1 ≤ Nat.primeCounting' (10 ^ n) :=
    le_trans (by decide) (Nat.monotone_primeCounting' hge)
  have hpos : (0 : ℝ) < Nat.primeCounting' (10 ^ n) := by exact_mod_cast hcnt
  have h1' : (177 : ℝ) * Nat.primeCounting' (10 ^ n) ≤ 100 * (a n : ℝ) := by exact_mod_cast h1
  have h2' : (100 : ℝ) * (a n : ℝ) ≤ 178 * Nat.primeCounting' (10 ^ n) := by exact_mod_cast h2
  have e1 : (1.77 : ℝ) = 177 / 100 := by norm_num
  have e2 : (1.78 : ℝ) = 178 / 100 := by norm_num
  rw [e1, e2]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith
