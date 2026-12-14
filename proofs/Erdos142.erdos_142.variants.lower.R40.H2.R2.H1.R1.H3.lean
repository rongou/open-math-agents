import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1.H3 := by
  have bound (q : ℕ) (hq : 4 ≤ q) : 8 * (q + 1) ≤ 2 ^ (2 * q) := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q hq ih =>
      rw [Nat.mul_succ 2 q, pow_add]
      omega
  apply Filter.eventually_atTop.2
  refine ⟨32, ?_⟩
  intro j hj
  let q := j / 8
  have hq : 4 ≤ q := by dsimp [q]; omega
  have h : j + 1 ≤ 2 ^ (2 * q) := by
    apply le_trans _ (bound q hq)
    dsimp [q]
    omega
  calc
    _ ≤ (4 * (4 * (2 ^ (2 * q)) ^ 2) * (2 ^ q) ^ 3) * (2 * 8 ^ j) := by
      dsimp [q] at *
      gcongr
    _ = 2 ^ (5 + 7 * q + 3 * j) := by
      change (2 ^ 2 * (2 ^ 2 * (2 ^ (2 * q)) ^ 2) * (2 ^ q) ^ 3) * (2 ^ 1 * (2 ^ 3) ^ j) = _
      simp only [← pow_mul, ← pow_add]
      congr 1 <;> omega
    _ ≤ 2 ^ (4 + 4 * j) := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [q]
      omega
    _ = (4 * 4 ^ j) ^ 2 := by
      change _ = (2 ^ 2 * (2 ^ 2) ^ j) ^ 2
      simp only [← pow_mul, ← pow_add]
      congr 1 <;> omega
