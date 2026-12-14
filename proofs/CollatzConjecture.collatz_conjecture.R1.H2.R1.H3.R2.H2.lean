import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2

-- Credit: @Raimo33
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2.H2 := by
  intro o e ho hob h
  have cert : ∀ o < 199,
      30001 ^ (o + 1) < 2 ^ ((3 ^ (o + 1)).log2 + 1) * 10000 ^ (o + 1) := by
    decide +kernel
  cases o with
  | zero => omega
  | succ o =>
    exact (cert o (by omega)).trans_le (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ((Nat.log2_lt (by positivity)).2 h)))
