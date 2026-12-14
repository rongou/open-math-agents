import OMAStatements.S_mo_354645
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_354645.main := by
  intro a b c d f x hdf hbc
  have L : ∀ z, (a x * b z) * (∫ y, (c z * d y) * f y) = (a x * (b z * c z)) * ∫ y, d y * f y := by
    intro z
    rw [show (fun y => (c z * d y) * f y) = fun y => c z * (d y * f y) by funext y; ring,
      MeasureTheory.integral_const_mul]
    ring
  have R : ∀ y, (∫ z, (a x * b z) * (c z * d y)) * f y = (a x * (d y * f y)) * ∫ z, b z * c z := by
    intro y
    rw [show (fun z => (a x * b z) * (c z * d y)) = fun z => (a x * d y) * (b z * c z) by funext z; ring,
      MeasureTheory.integral_const_mul]
    ring
  simp only [L, R]
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  ring
