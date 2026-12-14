import OMAStatements.S_oeis_a398812

open Filter Finset OMA.S_oeis_a398812 in
theorem OMA.solution : type_of% @OMA.S_oeis_a398812.main := by
  refine (sub_zero (1 : ℝ) ▸ ((tendsto_const_div_atTop_nhds_zero_nat 2).comp
    (tendsto_atTop_atTop.2 fun b => ⟨b * b, fun n => Nat.le_sqrt.2⟩)).const_sub 1).squeeze' tendsto_const_nhds ?_
    (.of_forall fun n => div_le_one_of_le₀ (mod_cast Nat.sub_le _ _) (by positivity))
  filter_upwards [eventually_gt_atTop 0] with n _
  have h : B n ≤ 2 * n * n.sqrt := by
    refine (card_le_card ?_).trans ((card_union_le (Icc 1 n.sqrt ×ˢ Icc 1 n) (Icc 1 n ×ˢ Icc 1 n.sqrt)).trans
      (by simp; linarith))
    rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product, mem_Icc, mem_union, Nat.le_sqrt] at h ⊢
    obtain ⟨⟨hx, hy⟩, p, -, h1, h2⟩ := h
    exact (le_total x y).imp (fun h => ⟨⟨hx.1, by nlinarith [Nat.mul_div_le n p]⟩, hy⟩)
      fun h => ⟨hx, hy.1, by nlinarith [Nat.mul_div_le n p]⟩
  have : n ^ 2 ≤ a n + B n := le_tsub_add
  dsimp
  rw [sub_le_iff_le_add, div_add_div _ _ (by positivity) (by positivity), one_le_div (by positivity)]
  norm_cast
  nlinarith [Nat.sqrt_le n]
