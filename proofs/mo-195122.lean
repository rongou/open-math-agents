import OMAStatements.S_mo_195122
import Mathlib
-- Credit: @pankajarm

namespace OMA.X200w1C

open OMA.S_mo_195122

theorem mat : paramMatrix * paramMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paramMatrix, Matrix.mul_apply, Fin.sum_univ_three]

theorem sol : type_of% @OMA.S_mo_195122.main := by
  refine ⟨fun a c u u' u'' hu hu' => ?_, mat⟩
  refine ⟨fun z => (1 - c) * z ^ (1 - c - 1) * u z + z ^ (1 - c) * u' z,
    fun z => (1 - c) * ((1 - c - 1) * z ^ (1 - c - 1 - 1)) * u z
      + (1 - c) * z ^ (1 - c - 1) * u' z
      + ((1 - c) * z ^ (1 - c - 1) * u' z + z ^ (1 - c) * u'' z), ?_, ?_, ?_⟩
  · intro z hz
    have h1 := Real.hasDerivAt_rpow_const (x := z) (p := 1 - c) (Or.inl hz.ne')
    exact h1.mul (hu z hz)
  · intro z hz
    have h1 := Real.hasDerivAt_rpow_const (x := z) (p := 1 - c) (Or.inl hz.ne')
    have h2 := Real.hasDerivAt_rpow_const (x := z) (p := 1 - c - 1) (Or.inl hz.ne')
    have := ((h2.const_mul (1 - c)).mul (hu z hz)).add (h1.mul (hu' z hz))
    exact this
  · intro z hz
    have e1 : z ^ (1 - c) = z * z ^ (-c) := by
      rw [show (1 : ℝ) - c = 1 + (-c) by ring, Real.rpow_add hz, Real.rpow_one]
    have e2 : z ^ (1 - c - 1) = z ^ (-c) := by
      congr 1; ring
    have e3 : z ^ (1 - c - 1 - 1) = z ^ (-c) / z := by
      rw [Real.rpow_sub_one hz.ne', e2]
    simp only []
    rw [e3, e2, e1]
    field_simp
    ring

end OMA.X200w1C

theorem OMA.solution : type_of% @OMA.S_mo_195122.main := OMA.X200w1C.sol
