import OMAStatements.S_mo_96544

theorem OMA.solution : type_of% @OMA.S_mo_96544.main := by
  intro x y e he hb
  refine squeeze_zero_norm (fun n => ?_) he
  have hpos : 0 < (n + 1 : ℝ) := by positivity
  simp only [Real.norm_eq_abs]
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    |∑ t ∈ Finset.range (n + 1), (x t n - y t)| ≤
        ∑ t ∈ Finset.range (n + 1), |x t n - y t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range (n + 1), e n :=
      Finset.sum_le_sum fun t ht => hb n t (Finset.mem_range.mp ht)
    _ = e n * (n + 1 : ℝ) := by
      simp [nsmul_eq_mul, mul_comm]
