import OMAStatements.S_mo_372353

theorem OMA.solution : type_of% @OMA.S_mo_372353.main := by
  intro n hn
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)
  refine Finset.sum_neg (fun j _ => ?_) hne
  rw [sub_neg]
  apply Real.exp_lt_exp.mpr
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  nlinarith
