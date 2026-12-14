import OMAStatements.S_oeis_a220902

-- Shorter proof: @midnitefox.
theorem OMA.solution : type_of% @OMA.S_oeis_a220902.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r (j : ℕ) : ((j : ℤ) + 2) * catalan (j + 1) = 2 * (2 * j + 1) * catalan j := by
    have h := j.succ_mul_centralBinom_succ
    simp [← succ_mul_catalan_eq_centralBinom] at h
    nlinarith
  simp [OMA.S_oeis_a220902.a, add_assoc]
  grind
