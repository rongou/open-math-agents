import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R2

/-!
# The natural-floor criterion for a nonnegative real bound

`n ≤ ⌊x⌋₊` is exactly `(n : ℝ) ≤ x` when `x ≥ 0`.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R2.H1 := by
  intro n x hx
  exact (Nat.le_floor_iff hx).symm
