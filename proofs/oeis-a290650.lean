import OMAStatements.S_oeis_a290650
import Mathlib

open OMA.S_oeis_a290650

-- A bounded tail would halve forever, giving a strictly decreasing sequence of naturals.
theorem OMA.solution : type_of% @OMA.S_oeis_a290650.main := by
  intro B
  by_contra! h
  have pos (i : ℕ) : 0 < term i := by
    induction i <;> grind [term, Nat.mul_pos]
  refine not_strictAnti_of_wellFoundedLT (fun i => term (B + i))
    (strictAnti_nat_of_succ_lt fun i => ?_)
  have hp := pos (B + i)
  have hb := h (B + i + 1)
  change term (B + i + 1) < _
  rw [term] at hb
  split at hb
  · rename_i he
    rw [term, if_pos he]
    omega
  · nlinarith
