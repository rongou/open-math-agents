import OMAStatements.S_mo_425381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_425381.main := by
  intro f x
  exact SchwartzMap.tsum_eq_tsum_fourier f x
