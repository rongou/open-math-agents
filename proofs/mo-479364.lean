import OMAStatements.S_mo_479364

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_479364.main := by
  rintro p hp ⟨a, b, n, ha, hb, e⟩
  -- On the line Y = 1 - X, the left side vanishes.
  have h := congrArg (eval (1 - X : (ZMod p)[X])) e
  simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, sub_self, zero_mul] at h
  rcases mul_eq_zero.mp h.symm with h | h
  · exact ha (by simp [h])
  · rw [eval_map] at h
    change b.comp (1 - X) = 0 at h
    exact hb (by simpa using congrArg (eval (1 : ZMod p)) h)
