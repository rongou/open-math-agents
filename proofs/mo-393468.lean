import OMAStatements.S_mo_393468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_393468.main := by
  intro K _ _ d A Q p hp hn
  apply le_trans _ (MvPolynomial.schwartz_zippel_sup_sum hn A)
  gcongr
  exact fun h => h p hp
