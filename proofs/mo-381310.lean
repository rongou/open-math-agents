import OMAStatements.S_mo_381310
import Mathlib

open OMA.S_mo_381310

theorem OMA.solution : type_of% @OMA.S_mo_381310.main := by
  intro f g
  ext x
  change ((↑(Complex.normSq (f x) + Complex.normSq (g x)) : ℂ) = 0) ↔ _
  change _ ↔ f x = 0 ∧ g x = 0
  rw [Complex.ofReal_eq_zero, add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)]
  simp
