import OMAStatements.S_mo_295150
import Mathlib

open OMA.S_mo_295150 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  have h2 : ∀ k : Fin 7, pderiv k (2 : MvPolynomial (Fin 7) ℝ) = 0 := fun k => by
    rw [← map_ofNat C 2, pderiv_C]
  intro i j
  fin_cases i <;> fin_cases j <;>
  · simp [act, fields, invariants, Fin.sum_univ_succ, pderiv_X, h2]
    try ring
