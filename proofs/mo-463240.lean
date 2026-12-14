import OMAStatements.S_mo_463240
import Mathlib
open OMA.S_mo_463240 Complex
theorem OMA.solution : type_of% @OMA.S_mo_463240.main := by
  have key z w (hz : z ≠ 0) : IndependentOfLog z w ↔ ∃ n : ℤ, w = n := ⟨fun h => ?_, fun ⟨n, e⟩ a b ha hb => by rw [e, exp_int_mul, exp_int_mul, ha, hb]⟩
  · refine ⟨key, fun z hz h => ?_⟩
    obtain ⟨n, hn⟩ := (key z _ hz).1 h
    simpa using congrArg im hn
  have := h _ (log z + 2 * Real.pi * I) (exp_log hz) (by rw [exp_add, exp_log hz, exp_two_pi_mul_I, mul_one])
  rw [mul_add, exp_add, eq_comm, mul_eq_left₀ (exp_ne_zero _)] at this
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 this
  exact ⟨n, mul_right_cancel₀ two_pi_I_ne_zero hn⟩
