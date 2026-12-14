import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1.H2 := by
  classical
  intro A b hcount hs
  let f := A.indicator (fun n : ℕ => (n : ℝ)⁻¹)
  let d := fun j : ℕ => (b j : ℝ) / (2 : ℝ) ^ j
  have hf (n : ℕ) : 0 ≤ f n := Set.indicator_nonneg (fun _ _ => by positivity) _
  have block (j : ℕ) :
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j+1)), f n ≤ 2 * d (j+1) := by
    let S := (Finset.Ico (2 ^ j) (2 ^ (j+1))).filter (fun n : ℕ => n ∈ A)
    have bounds {n : ℕ} (hn : n ∈ S) := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    have hc := hcount (j+1) S (fun n hn => Finset.mem_Icc.mpr
      ⟨(Nat.one_le_two_pow).trans (bounds hn).1, (bounds hn).2.le⟩)
      (fun n hn => (Finset.mem_filter.mp hn).2)
    dsimp only [f]
    rw [Finset.sum_indicator_eq_sum_filter]
    calc
      ∑ n ∈ S, (n : ℝ)⁻¹ ≤ ∑ _n ∈ S, ((2 : ℝ)^j)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        apply inv_anti₀ (by positivity)
        exact_mod_cast (bounds hn).1
      _ = S.card * ((2 : ℝ)^j)⁻¹ := by simp
      _ ≤ (b (j+1) : ℝ) * ((2 : ℝ)^j)⁻¹ := by gcongr <;> exact_mod_cast hc
      _ = 2 * d (j+1) := by simp [d, pow_succ, div_eq_mul_inv] <;> ring
  have dyadic (k : ℕ) : ∑ n ∈ Finset.range (2^k), f n ≤
      2 * ∑ j ∈ Finset.range (k+1), d j := by
    induction k with
    | zero =>
      have hz : f 0 = 0 := by by_cases h : 0 ∈ A <;> simp [f, h]
      simp [hz, d]
    | succ k ih =>
      rw [← Finset.sum_range_add_sum_Ico f (show 2^k ≤ 2^(k+1) by
        rw [pow_succ]; omega), Finset.sum_range_succ _ (k+1)]
      linarith [block k]
  apply summable_of_sum_range_le hf (c := 2 * ∑' j, d j)
  intro n
  calc
    _ ≤ ∑ i ∈ Finset.range (2^n), f i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono Nat.lt_two_pow_self.le) (fun i _ _ => hf i)
    _ ≤ _ := (dyadic n).trans (mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ (fun i _ => by positivity)) (by norm_num))
