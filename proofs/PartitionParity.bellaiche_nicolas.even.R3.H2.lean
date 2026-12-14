import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R3

open Filter Asymptotics

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_even_R3.H2 := by
  unfold OMA.R_PartitionParity_bellaiche_nicolas_even_R3.H2
  have h1 : (fun X : ℝ => Real.log (Real.log X)) =O[atTop] fun X : ℝ => Real.log X := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX
    have a : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hX
    have b : Real.log (Real.log X) ≤ Real.log X := Real.log_le_self (by linarith)
    rw [Real.norm_of_nonneg a, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log X), one_mul]
    exact b
  have h2 : (fun X : ℝ => Real.log (Real.log X)) =O[atTop] fun X : ℝ => X ^ (1 / 8 : ℝ) :=
    h1.trans (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).isBigO
  refine ((isBigO_refl (fun X : ℝ => Real.sqrt X) atTop).mul h2).trans ?_
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  have e : Real.sqrt X * X ^ (1 / 8 : ℝ) = X ^ (5 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX]
    norm_num
  rw [e, one_mul]
