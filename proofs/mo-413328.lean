import OMAStatements.S_mo_413328
import Mathlib
open OMA.S_mo_413328
theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨fun t x y => ?_, fun x y => ⟨?_, ?_⟩, ?_, by positivity⟩
  · simp only [flow]
    linear_combination (x^2 + y^2) * Real.sin_sq_add_cos_sq (2*Real.pi*t)
  · simp [flow]
  · simp [flow]
  · have : (fun t => (flow t 1 0).2) = fun t => Real.sin (2*Real.pi*t) := by funext t; simp [flow]
    rw [this]
    exact (((hasDerivAt_id (0:ℝ)).const_mul (2*Real.pi)).sin).congr_deriv (by simp)
