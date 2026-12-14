import OMAStatements.S_mo_182967

open OMA.S_mo_182967 Real Finset

theorem OMA.solution : type_of% @OMA.S_mo_182967.main := by
  intro a b c ha hb hc
  classical
  let f (n : ℕ) := ((n : ℝ) + (c + 1)) ^ b
  have hpos (n : ℕ) : 0 < (n : ℝ) + (c+1) := by positivity
  have hf : Summable f := by
    have h := (summable_one_div_nat_add_rpow (c+1) (-b)).2 (by linarith)
    simpa [f, abs_of_pos (hpos _), rpow_neg (hpos _).le] using h
  have hn : Summable fun n => ‖a * f n‖ := by
    simpa [f, norm_eq_abs, abs_of_pos ha, abs_of_nonneg (rpow_nonneg (hpos _).le b)] using hf.mul_left a
  have hs := summable_finsetProd_of_summable_norm hn
  refine ⟨_, hasProd_one_add_of_hasSum_prod hs.hasSum, ?_⟩
  have h := hs.hasSum.tsum_fiberwise card
  apply h.congr_fun
  intro k
  symm
  change (∑' s : {s // s.card = k}, ∏ n ∈ s.val, (a * f n)) = a^k * coefficient b c k
  unfold coefficient
  rw [← tsum_mul_left]
  apply tsum_congr
  intro s
  rw [prod_mul_distrib, prod_const, s.property]

