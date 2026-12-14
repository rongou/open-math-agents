import OMAStatements.S_mo_410494
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410494.main := by
  intro u
  dsimp only
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have hcs : Real.cosh u ^ 2 = Real.sinh u ^ 2 + 1 := Real.cosh_sq u
  have ha : 0 < 1 / (Real.cosh u) ^ 2 := by positivity
  refine ⟨ha, by positivity, ?_, ?_, ?_⟩
  · field_simp
    nlinarith [hcs]
  · field_simp
  · have h1 : HasDerivAt (fun x : ℝ => x / (1 / (Real.cosh u) ^ 2))
        (1 / (1 / (Real.cosh u) ^ 2)) (1 / (Real.cosh u) ^ 2 * u) :=
      (hasDerivAt_id' (1 / (Real.cosh u) ^ 2 * u)).div_const (1 / (Real.cosh u) ^ 2)
    have h3 := (h1.cosh).const_mul (1 / (Real.cosh u) ^ 2)
    refine h3.congr_deriv ?_
    rw [mul_div_cancel_left₀ u ha.ne']
    field_simp
