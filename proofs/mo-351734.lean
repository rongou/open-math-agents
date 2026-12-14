import OMAStatements.S_mo_351734
import Mathlib

open OMA.S_mo_351734

theorem OMA.solution : type_of% @OMA.S_mo_351734.main :=
  fun F E _ _ _ _ α => ⟨minpoly.natDegree_le α, minpoly.degree_dvd (IsIntegral.of_finite F α)⟩
