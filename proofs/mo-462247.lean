import OMAStatements.S_mo_462247
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  have h := Nat.succ_mul_centralBinom_succ n
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  refine ⟨h, ?_⟩
  rw [← mul_pow, h]
  ring
