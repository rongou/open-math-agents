import OMAStatements.S_mo_510143
import Mathlib

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_510143.main := by
  intro k inst
  constructor
  intro X
  infer_instance
