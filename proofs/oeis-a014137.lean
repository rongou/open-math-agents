import OMAStatements.S_oeis_a014137

theorem OMA.solution : type_of% @OMA.S_oeis_a014137.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r (j : ℕ) : ((j:ℤ)+2) * catalan (j+1) = 2*(2*j+1) * catalan j := by
    have h := j.succ_mul_centralBinom_succ
    simp [← succ_mul_catalan_eq_centralBinom] at h
    nlinarith
  have := r (k+1)
  simp [OMA.S_oeis_a014137.a, Finset.sum_range_succ, add_assoc] at *
  linear_combination this
