import OMAReductions.R_oeis_a087666_R1_H3_R1

-- Step oeis-a087666.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a087666.R1.H3.R1
-- Credit: @sonyafarmer54-art
-- H1 := (∃ C : ℕ, ∀ n : ℕ, 6 ≤ n →     ((∑ m ∈ Finset.Icc 6 n, (a m : ℤ)) - 2 * (n : ℤ)) ^ 2 ≤ (C : ℤ) * (n : ℤ)) →   (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 6 ≤ n →     |(∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ))

theorem OMA.a087666_bridge (a : ℕ → ℕ)
    (h : ∃ C : ℕ, ∀ n : ℕ, 6 ≤ n →
      ((∑ m ∈ Finset.Icc 6 n, (a m : ℤ)) - 2 * (n : ℤ)) ^ 2 ≤ (C : ℤ) * (n : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 6 ≤ n →
      |(∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨Real.sqrt C + 1, by positivity, ?_⟩
  intro n hn
  have h1 := hC n hn
  have h2 : ((∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)) ^ 2 ≤ (C : ℝ) * (n : ℝ) := by
    have h' := (Int.cast_le (R := ℝ)).mpr h1
    push_cast at h'
    exact h'
  have h3 := Real.abs_le_sqrt h2
  rw [Real.sqrt_mul (Nat.cast_nonneg C)] at h3
  have h4 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  nlinarith

theorem OMA.solution : OMA.R_oeis_a087666_R1_H3_R1.H1 := by
  intro h
  exact OMA.a087666_bridge OMA.S_oeis_a087666.a h
