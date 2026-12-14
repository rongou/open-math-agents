import OMAReductions.R_oeis_a070931_R1

open OMA.S_oeis_a070931

theorem OMA.solution : OMA.R_oeis_a070931_R1.H2 := by
  intro t ht
  refine ⟨Nat.one_le_pow _ _ ht, ?_⟩
  have h1 : minCube (t ^ 6) = 0 := by
    unfold minCube
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    refine ⟨(t : ℤ) ^ 4, ?_⟩
    push_cast
    ring
  have h2 : minSquare (t ^ 6) = 0 := by
    unfold minSquare
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    refine ⟨(t : ℤ) ^ 9, ?_⟩
    push_cast
    ring
  rw [h1, h2]
