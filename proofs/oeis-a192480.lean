import OMAStatements.S_oeis_a192480

-- Shorter proof: @midnitefox.
open OMA.S_oeis_a192480 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192480.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r (j : ℕ) : ((j:ℤ)+2) * catalan (j+1) = 2*(2*j+1) * catalan j := by
    have h := j.succ_mul_centralBinom_succ
    simp [← succ_mul_catalan_eq_centralBinom] at h
    nlinarith
  have r1 := r (k+1)
  have r2 := r (k+2)
  simp [a, add_assoc] at r1 r2 ⊢
  grind
