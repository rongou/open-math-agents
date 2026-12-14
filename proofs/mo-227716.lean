import OMAStatements.S_mo_227716
open OMA.S_mo_227716
theorem OMA.solution : type_of% @OMA.S_mo_227716.main := by
  have g n (h : 15 ≤ n) : 330 ≤ pent n := by
    have := Nat.mul_le_mul h (by omega : 44 ≤ 3 * n - 1); unfold pent; omega
  refine ⟨by decide +kernel, by decide +kernel, fun N m a b h => ?_⟩
  rcases Nat.lt_or_ge m 15 with c | c; swap; exact g m c
  rcases Nat.lt_or_ge N 15 with d | d; swap; linarith [g N d]
  interval_cases N <;> interval_cases m <;> revert h <;> decide
