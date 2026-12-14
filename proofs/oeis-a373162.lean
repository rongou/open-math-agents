import OMAStatements.S_oeis_a373162

open OMA.S_oeis_a373162
lemma Z (n : ℕ) (hn : 2 ≤ n) : x n = 1 - (n + 2) / (2 * ((n : ℝ) ^ 2 + n + 1)) := by
  have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < n := by linarith
  have hsum : Summable (fun k : ℕ => Real.cos (2 * (k : ℝ) * Real.pi / 3) / (n : ℝ) ^ k) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / (n : ℝ)) ^ k)
      (summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one hr0]; linarith)) fun k => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hr0 k), one_div_pow]
    gcongr
    exact Real.abs_cos_le_one _
  have h3 := hsum.sum_add_tsum_nat_add 3
  have hshift : ∀ k : ℕ, Real.cos (2 * ((k + 3 : ℕ) : ℝ) * Real.pi / 3) / (n : ℝ) ^ (k + 3) =
      Real.cos (2 * (k : ℝ) * Real.pi / 3) / (n : ℝ) ^ k / (n : ℝ) ^ 3 := fun k => by
    rw [show 2 * ((k + 3 : ℕ) : ℝ) * Real.pi / 3 = 2 * k * Real.pi / 3 + 2 * Real.pi by push_cast; ring,
      Real.cos_add_two_pi, pow_add, div_div]
  have c0 : Real.cos (2 * ((0 : ℕ) : ℝ) * Real.pi / 3) = 1 := by simp
  have c1 : Real.cos (2 * ((1 : ℕ) : ℝ) * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * ((1 : ℕ) : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have c2 : Real.cos (2 * ((2 : ℕ) : ℝ) * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * ((2 : ℕ) : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, c0, c1, c2,
    tsum_congr hshift, tsum_div_const, ← x] at h3
  have := hr0.ne'
  have := (by linarith : (0 : ℝ) < n - 1).ne'
  have : (n : ℝ) ^ 2 + n + 1 ≠ 0 := by positivity
  linear_combination (norm := skip) (-(n : ℝ) ^ 3 / ((n - 1) * (n ^ 2 + n + 1))) * h3
  field_simp
  ring
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373162.main) := by
  rintro (h | h)
  · have h1 : (0 : ℝ) ≤ (-1) ^ 1 * (x 3 - x 2) := h 1 2 le_rfl
    norm_num [Z] at h1
  · have h40 := h 40 2 le_rfl
    rw [fwdDiff_iter_eq_sum_shift] at h40
    norm_num [Finset.sum_range_succ, Nat.choose_eq_factorial_div_factorial, Z] at h40
