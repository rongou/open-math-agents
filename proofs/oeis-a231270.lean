import OMAStatements.S_oeis_a231270
import Mathlib

open OMA.S_oeis_a231270

private theorem past_last_row (i : Nat) (hi : 11 ≤ i) : lastRow < value [(i, 6)] := by
  have hpow : (1000 : Nat) ^ 11 ≤ 1000 ^ i := by gcongr <;> decide
  have hlast : lastRow < 6 * (1000 : Nat) ^ 11 := by norm_num [lastRow]
  simpa only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using
    hlast.trans_le (Nat.mul_le_mul_left 6 hpow)

/-- Six millinillion and three are letter-disjoint in Conway–Wechsler notation. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a231270.main) := by
  intro h
  have hr : valid [(1001, 6)] := by simp [valid]
  have hx : valid [(0, 3)] := by simp [valid]
  have hrow : inRow [(1001, 6)] [(0, 3)] := by
    unfold inRow
    decide +kernel
  exact h.2 _ _ hr hx (past_last_row 1001 (by decide)) hrow
