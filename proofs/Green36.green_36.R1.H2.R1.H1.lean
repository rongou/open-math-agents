import OMAReductions.R_Green36_green_36_R1_H2_R1

-- Step Green36.green_36.R1.H2.R1.H1: hypothesis H1 of reduction Green36.green_36.R1.H2.R1
-- Credit: @ryanchard

/-- `((n : ℝ) ^ r) ^ d = n ^ m` when `r * d = m`. -/
lemma OMA_green36_rpow_pow (n d m : ℕ) (r : ℝ) (h : r * d = m) :
    ((n : ℝ) ^ r) ^ d = (n : ℝ) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), h, Real.rpow_natCast]

theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1.H1 := by
  intro H d N hd
  obtain ⟨n, hNn, hn, G, _, _, A, B, h1, h2, hP⟩ := H d N hd
  have hd0 : d ≠ 0 := by omega
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  refine ⟨n, hNn, hn, G, inferInstance, inferInstance, A, B, ?_, ?_, hP⟩
  · rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) hd0,
      OMA_green36_rpow_pow n d (2 * d + 1) _ (by push_cast; field_simp)]
    exact_mod_cast h1
  · intro i
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hd0,
      OMA_green36_rpow_pow n d (2 * d - 1) _ (by
        rw [Nat.cast_sub (by omega)]; push_cast; field_simp)]
    exact_mod_cast h2 i
