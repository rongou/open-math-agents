import OMAStatements.S_mo_348295
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_348295.main := by
  intro s hs
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  convert h using 2
  unfold LSeries
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp [LSeries.term, hn]
