import OMAStatements.S_mo_1265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  have h1 : (2 * k + 1) ^ 2 < m ^ 2 := by nlinarith
  have h2 : m ^ 2 < (2 * k + 2) ^ 2 := by nlinarith
  have h3 : 2 * k + 1 < m := by nlinarith
  have h4 : m < 2 * k + 2 := by nlinarith
  omega
