import OMAStatements.S_oeis_a200312

open OMA.S_oeis_a200312 in
theorem OMA.solution : type_of% @OMA.S_oeis_a200312.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r (j : ℕ) : ((j:ℤ)+2) * catalan (j+1) = 2*(2*j+1) * catalan j := by
    have h := j.succ_mul_centralBinom_succ
    simp [← succ_mul_catalan_eq_centralBinom] at h
    nlinarith
  have r1 := r (k+1)
  simp [a, b, add_assoc] at r1 ⊢
  linear_combination (k+2)*(b (k+1)+3*b k)*r1 + 6*(2*k+3)*b k*r k

