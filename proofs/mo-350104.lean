import OMAStatements.S_mo_350104
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_350104.main := by
  intro T Q _ _ _ _ _ _ _ _ P _ L _ F hF E
  exact ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated hF L E
