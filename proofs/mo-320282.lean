import OMAStatements.S_mo_320282
import Mathlib

open OMA.S_mo_320282

theorem OMA.solution : type_of% @OMA.S_mo_320282.main := by
  intro n
  refine ⟨(2 * ·), (· + ·), ?_, ?_, ?_, ?_⟩
  · intro x y h
    simp only at h
    let c : ZMod (2 * n + 1) := n + 1
    have e : c * 2 = 1 := by
      have h0 : ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := ZMod.natCast_self _
      push_cast at h0
      linear_combination h0
    calc x = c * (2 * x) := by linear_combination (-x) * e
      _ = c * (2 * y) := by rw [h]
      _ = y := by linear_combination y * e
  · exact add_comm
  · intro x y z hyz h
    exact hyz (add_left_cancel h)
  · intro x y hxy
    constructor
    · intro h
      apply hxy
      linear_combination -h
    · intro h
      apply hxy
      linear_combination h

