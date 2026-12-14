import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R1

-- Step Green69.green_69.variants.elekes_szabo.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Green69.green_69.variants.elekes_szabo.R1.H1.R1.H1.R1
-- Credit: @absane

/-!
Given `d` and `c > 0`, pick a natural `k > 1 / c`, so `1 ≤ k` and `1 ≤ k * c`, and apply the
hypothesis at degree `max d 1 ≥ 1`. A curve of degree at most `d` has degree at most `max d 1`,
and `c * #B ^ 2 ≤ T` gives `#B ^ 2 ≤ k * c * #B ^ 2 ≤ k * T`.
-/

open scoped Finset

theorem OMA.solution : OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R1.H1 := by
  intro h d c hc
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hkc : 1 ≤ (k : ℝ) * c := by
    rw [div_lt_iff₀ hc] at hk
    linarith
  obtain ⟨n₀, hn₀⟩ := h (max d 1) k (le_max_right _ _) hk1
  refine ⟨n₀, fun B hB hline hG hT => hn₀ B hB hline ?_ ?_⟩
  · obtain ⟨G, hirr, hdeg, hzero⟩ := hG
    exact ⟨G, hirr, hdeg.trans (le_max_left _ _), hzero⟩
  · have hsq : (0 : ℝ) ≤ (#B : ℝ) ^ 2 := sq_nonneg _
    have h1 : ((#B : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) * ((Green69.tripleLines B).ncard : ℝ) := by
      nlinarith
    exact_mod_cast h1
