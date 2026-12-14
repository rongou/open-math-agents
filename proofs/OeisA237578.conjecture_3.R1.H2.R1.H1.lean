import OMAReductions.R_OeisA237578_conjecture_3_R1_H2_R1

-- Credit: @eltociear
-- Keep the same k. If k ≤ 3 then k ≤ 3 < 3√n + 3. Otherwise (k - 3)² < 9 n = (3√n)² over ℝ,
-- so k - 3 < 3√n.

theorem OMA.solution : OMA.R_OeisA237578_conjecture_3_R1_H2_R1.H1 := by
  intro h n hn
  obtain ⟨k, hk0, hk, hp⟩ := h n hn
  refine ⟨k, hk0, ?_, hp⟩
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  rcases le_or_gt k 3 with hk3 | hk3
  · have : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
    linarith
  · have h1 : (((k - 3) ^ 2 : ℕ) : ℝ) < ((9 * n : ℕ) : ℝ) := by exact_mod_cast hk
    rw [Nat.cast_pow, Nat.cast_sub hk3.le, Nat.cast_mul] at h1
    push_cast at h1
    have hsq : (3 * Real.sqrt (n : ℝ)) ^ 2 = 9 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have h2 : (k : ℝ) - 3 < 3 * Real.sqrt (n : ℝ) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [hsq]; exact h1)
    linarith
