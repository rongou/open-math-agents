import OMAStatements.S_mo_301947
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

open OMA.S_mo_301947

theorem OMA.solution : type_of% @OMA.S_mo_301947.main := by
  have hS : S = ModularGroup.S := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hT : T = ModularGroup.T := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hS, hT]
  exact SpecialLinearGroup.SL2Z_generators
