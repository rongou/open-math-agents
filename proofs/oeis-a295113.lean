import OMAStatements.S_oeis_a295113

/-! At the odd prime 3, the defining sum is 17 and the Jacobi expression is 14.
Their difference is 3, which is not divisible by 9. -/

open OMA.S_oeis_a295113 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a295113.main) := by
  intro h
  obtain ⟨z, hz, hc⟩ := h.2 3 (by decide) (by decide)
  have he : z = 17 := by exact_mod_cast hz.symm.trans (show a 3 = 17 by
    norm_num [a, A295112, Finset.sum_range_succ, Nat.choose])
  subst z
  norm_num [Int.ModEq] at hc
