import OMAStatements.S_mo_446655
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446655.main := by
  intro E _ _ _ _ _ _ _ K hK hc
  exact closure_convexHull_extremePoints hK hc
