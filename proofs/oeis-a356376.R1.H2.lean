import OMAReductions.R_oeis_a356376_R1

/-!
Each new LORO row reads distinct positions of the previous row. Starting
with row one, the value two stays at position zero, outside the diagonal.
The reduction is by @Ciphore.
-/

namespace LoroMissingTwo

open OMA.S_oeis_a356376

/-- The position in the old row read at position `i` of the new row. -/
private def previousPosition (n i : ℕ) : ℕ :=
  if i < 2 * n then
    if i % 2 = 0 then i / 2 else 2 * n - i / 2
  else i + 1

private theorem previousPosition_injective (n : ℕ) : Function.Injective (previousPosition n) := by
  intro i j same
  unfold previousPosition at same
  split_ifs at same <;> omega

private theorem row_next (n i : ℕ) : row (n + 1) i = row n (previousPosition n i) := by
  rw [row]
  unfold previousPosition
  split_ifs <;> simp [pick]

private theorem row_injective (n : ℕ) : Function.Injective (row n) := by
  induction n with
  | zero =>
    intro i j same
    simpa [row] using same
  | succ n ih =>
    intro i j same
    simp only [row_next] at same
    exact previousPosition_injective n (ih same)

private theorem two_at_zero (n : ℕ) : row (n + 1) 0 = 2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [row_next]
    simpa [previousPosition, show 0 < 2 * (n + 1) by omega] using ih

theorem missing_two (n : ℕ) : d n ≠ 2 := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    intro hit
    have same : row (n + 1) (n + 1) = row (n + 1) 0 := hit.trans (two_at_zero n).symm
    have indexEqual := row_injective (n + 1) same
    omega

end LoroMissingTwo

theorem OMA.solution : OMA.R_oeis_a356376_R1.H2 := LoroMissingTwo.missing_two
