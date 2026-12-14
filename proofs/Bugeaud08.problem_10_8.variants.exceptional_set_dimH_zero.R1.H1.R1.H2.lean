import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1

-- Step Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero.R1.H1.R1.H2: hypothesis H2 of reduction Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero.R1.H1.R1
-- Credit: @AscentSB
-- H2 := ∀ A : Set ℝ, (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, ∃ J : Finset ℤ,       (J.card : ℝ) ≤ C * (2 : ℝ) ^ (ε * n) ∧       ∀ ξ ∈ A, ∃ m ∈ J, (m : ℝ) / 2 ^ n ≤ ξ ∧ ξ ≤ ((m : ℝ) + 1) / 2 ^ n) →     dimH A = 0

theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1.H2 := by
  intro A hA
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) bot_le
  rw [zero_add]
  apply dimH_le_of_hausdorffMeasure_ne_top
  obtain ⟨C, hC⟩ := hA δ (by exact_mod_cast hδ)
  choose J hJc hJcov using hC
  have hr : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 / 2 ^ n)) Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    simp only [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdiam : ∀ (n : ℕ) (m : ℤ),
      Metric.ediam (Set.Icc ((m : ℝ) / 2 ^ n) (((m : ℝ) + 1) / 2 ^ n)) = ENNReal.ofReal (1 / 2 ^ n) := by
    intro n m
    rw [Real.ediam_Icc]
    congr 1
    ring
  have hbound : ∀ n : ℕ, ∑ i : J n,
      Metric.ediam (Set.Icc (((i : ℤ) : ℝ) / 2 ^ n) ((((i : ℤ) : ℝ) + 1) / 2 ^ n)) ^ (δ : ℝ)
        ≤ ENNReal.ofReal C := by
    intro n
    simp only [hdiam, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have h2 : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg h2 δ.coe_nonneg, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hk : (1 / (2 : ℝ) ^ n) ^ (δ : ℝ) * (2 : ℝ) ^ ((δ : ℝ) * n) = 1 := by
      rw [mul_comm (δ : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast,
        ← Real.mul_rpow h2 (by positivity)]
      rw [one_div, inv_mul_cancel₀ (by positivity), Real.one_rpow]
    have hpos : 0 ≤ (1 / (2 : ℝ) ^ n) ^ (δ : ℝ) := Real.rpow_nonneg h2 _
    calc ((J n).card : ℝ) * (1 / 2 ^ n) ^ (δ : ℝ)
        ≤ C * (2 : ℝ) ^ ((δ : ℝ) * n) * (1 / 2 ^ n) ^ (δ : ℝ) :=
          mul_le_mul_of_nonneg_right (hJc n) hpos
      _ = C := by rw [mul_assoc, mul_comm ((2 : ℝ) ^ _), hk, mul_one]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
  calc MeasureTheory.Measure.hausdorffMeasure (δ : ℝ) A
      ≤ Filter.liminf (fun n : ℕ => ∑ i : J n,
          Metric.ediam (Set.Icc (((i : ℤ) : ℝ) / 2 ^ n) ((((i : ℤ) : ℝ) + 1) / 2 ^ n)) ^ (δ : ℝ))
          Filter.atTop :=
        MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (δ : ℝ) A _ hr
          (fun n (i : J n) => Set.Icc (((i : ℤ) : ℝ) / 2 ^ n) ((((i : ℤ) : ℝ) + 1) / 2 ^ n))
          (Filter.Eventually.of_forall fun n i => (hdiam n i).le)
          (Filter.Eventually.of_forall fun n ξ hξ => by
            obtain ⟨m, hm, h1, h2⟩ := hJcov n ξ hξ
            exact Set.mem_iUnion.2 ⟨⟨m, hm⟩, h1, h2⟩)
    _ ≤ Filter.liminf (fun _ : ℕ => ENNReal.ofReal C) Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall hbound)
    _ = ENNReal.ofReal C := Filter.liminf_const _
