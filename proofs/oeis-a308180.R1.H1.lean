import OMAReductions.R_oeis_a308180_R1

/-!
The first cell `(0, 0)` has no earlier cell in the scan order
(`x' + y' < 0` and `y' < 0` are impossible), so every value is allowed there and the
greedy rule picks the least natural number, `0`.
-/

theorem OMA.solution : OMA.R_oeis_a308180_R1.H1 := by
  intro T hT
  rw [hT 0 0 le_rfl]
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  intro x' y' _ hp _
  exfalso
  unfold OMA.S_oeis_a308180.Precedes at hp
  omega
