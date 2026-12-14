import OMAStatements.S_mo_234490
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH h2 h1
  have hd0 := ((Real.hasDerivAt_rpow_const (p := θ) (Or.inl hv.ne')).const_mul A).mul hH.hasDerivAt
  have hd : A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v = 1 := by rw [← hd0.deriv]; exact h1
  have e' : v ^ (θ - 1) * v = v ^ θ := by rw [Real.rpow_sub_one hv.ne']; field_simp
  linear_combination (H v * v) * hd - (v * deriv H v + θ * H v) * h2 - (θ * A * H v ^ 2) * e'
