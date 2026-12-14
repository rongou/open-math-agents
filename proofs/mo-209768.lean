import OMAStatements.S_mo_209768
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd : ∀ x, deriv (fun t : ℝ => a * t + b) x = a := by intro x; simp
  have hd' : deriv (fun t : ℝ => a * t + b) = fun _ => a := funext hd
  refine ⟨fun x => by simp [hd'], fun s => ?_⟩
  simp only [hd', intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hp : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨s / Real.sqrt (1 + a ^ 2), by field_simp, fun y hy => ?_⟩
  rw [eq_div_iff hp.ne']
  exact hy
