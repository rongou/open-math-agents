import OMAStatements.S_mo_133450
import Mathlib


lemma hs (x : ℝ) :
    Real.exp (x ^ 2) =
      (1 / Real.sqrt (4 * Real.pi)) * ∫ u : ℝ, Real.exp (-(u ^ 2) / 4 - x * u) := by
  have h : ∀ u : ℝ, Real.exp (-(u ^ 2) / 4 - x * u) =
      Real.exp (x ^ 2) * Real.exp (-(1 / 4 : ℝ) * (u + 2 * x) ^ 2) := by
    intro u
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_add_right_eq_self (fun v : ℝ => Real.exp (-(1 / 4 : ℝ) * v ^ 2))
    (2 * x)]
  rw [integral_gaussian]
  have h4 : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
  rw [h4]
  have hpos : 0 < Real.sqrt (4 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  field_simp


theorem OMA.solution : type_of% @OMA.S_mo_133450.main := hs
