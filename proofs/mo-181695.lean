import OMAStatements.S_mo_181695

theorem OMA.solution : type_of% @OMA.S_mo_181695.main := by
  intro E ι _ _ _ R S hs b eig he v μ δ hv hS t hd hg
  set w := (R - S) v with hw
  have hwn : ‖w‖ ≤ ‖R - S‖ := by
    have := (R - S).le_opNorm v
    rw [hv, mul_one] at this
    exact this
  have hc : ∀ i, inner ℝ (b i) w = (eig i - μ) * inner ℝ (b i) v := by
    intro i
    rw [hw, ContinuousLinearMap.sub_apply, inner_sub_right, hS, inner_smul_right]
    have : inner ℝ (b i) (R v) = inner ℝ (R (b i)) v := (hs (b i) v).symm
    rw [this, he, inner_smul_left]
    simp
    ring
  have hB := b.orthonormal.sum_inner_products_le (s := t) w
  have h1 : δ ^ 2 * ∑ i ∈ t, (inner ℝ (b i) v) ^ 2 ≤ ‖R - S‖ ^ 2 := by
    calc δ ^ 2 * ∑ i ∈ t, (inner ℝ (b i) v) ^ 2
        ≤ ∑ i ∈ t, ‖inner ℝ (b i) w‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i hi
          rw [Real.norm_eq_abs, sq_abs, hc, mul_pow]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have := hg i hi
          rw [← sq_abs (eig i - μ)]
          exact pow_le_pow_left₀ hd.le this 2
      _ ≤ ‖w‖ ^ 2 := hB
      _ ≤ ‖R - S‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
  rw [Real.sqrt_le_iff]
  refine ⟨div_nonneg (norm_nonneg _) hd.le, ?_⟩
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith
