import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R2

-- Credit: @Oceanswave

/-!
# Integer square root bound implies square bound

If `p ≤ Nat.sqrt x`, then `p ^ 2 ≤ x` by `Nat.le_sqrt'`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1_H1_R2.H1 :=
  fun _ _ => Nat.le_sqrt'.mp
