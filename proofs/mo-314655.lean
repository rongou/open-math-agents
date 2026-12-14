import OMAStatements.S_mo_314655
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314655.main := by
  intro α s Φ Ψ U _ hrec n x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h : x - ((n+1:ℕ):ℝ)*α = x - (n:ℝ)*α - α := by push_cast; ring
    rw [h]
    rw [ih, hrec (x - (n:ℝ)*α)]
    ring
