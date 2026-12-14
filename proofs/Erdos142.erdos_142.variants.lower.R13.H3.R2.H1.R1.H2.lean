import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1

/-! Summability of reciprocal mass from dyadic counting bounds. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1.H2 := by
  intro A inst C h
  let f := A.indicator (fun x : ℕ => (x : ℝ)⁻¹)
  let g := fun j : ℕ => C / ((j : ℝ) + 1) ^ 2
  have hf (n : ℕ) : 0 ≤ f n := by
    by_cases hn : n ∈ A <;> simp [f, hn] <;> positivity
  have hC : 0 ≤ C := by
    have hzero := h 0
    simp only [pow_zero, Nat.cast_zero, zero_add, one_pow, mul_one, div_one] at hzero
    exact le_trans (by positivity) hzero
  have hg : Summable g := by
    have hs := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
    simpa [g, Real.rpow_two, div_eq_mul_inv] using hs.mul_left C
  have block (j : ℕ) : ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j+1)), f n ≤ g j := by
    dsimp only [f]
    rw [Finset.sum_indicator_eq_sum_filter]
    let s := (Finset.Ico (2 ^ j) (2 ^ (j+1))).filter (· ∈ A)
    change ∑ n ∈ s, (n : ℝ)⁻¹ ≤ g j
    calc
      _ ≤ ∑ n ∈ s, ((2 : ℝ)^j)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        apply inv_anti₀ (by positivity)
        exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
      _ = (s.card : ℝ) * ((2 : ℝ)^j)⁻¹ := by simp
      _ ≤ _ := by
        calc
          _ ≤ (C * (2 : ℝ)^j / ((j : ℝ)+1)^2) * ((2 : ℝ)^j)⁻¹ :=
            mul_le_mul_of_nonneg_right (h j) (by positivity)
          _ = g j := by dsimp [g]; field_simp
  have bound (j : ℕ) : ∑ n ∈ Finset.range (2^j), f n ≤ ∑ i ∈ Finset.range j, g i := by
    induction j with
    | zero => by_cases hz : 0 ∈ A <;> simp [f, Set.indicator, hz]
    | succ j ih =>
      rw [← Finset.sum_range_add_sum_Ico f (show 2^j ≤ 2^(j+1) by simp [pow_succ]),
        Finset.sum_range_succ]
      exact add_le_add ih (block j)
  apply summable_of_sum_range_le hf (c := ∑' j, g j)
  intro n
  calc
    _ ≤ ∑ i ∈ Finset.range (2^n), f i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.lt_two_pow_self.le)) (fun i _ _ => hf i)
    _ ≤ _ := bound n
    _ ≤ _ := hg.sum_le_tsum _ (fun i _ => by dsimp [g]; positivity)
