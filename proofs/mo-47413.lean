import OMAStatements.S_mo_47413
import Mathlib

open OMA.S_mo_47413

theorem OMA.solution : type_of% @OMA.S_mo_47413.main := by
  constructor
  · intro N h1 h2
    interval_cases N <;> decide +kernel
  · intro N h1 h2
    interval_cases N <;> decide +kernel
