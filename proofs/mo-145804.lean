import OMAStatements.S_mo_145804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145804.main := by
  intro s hs
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  rw [eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs), mul_comm]
  exact h