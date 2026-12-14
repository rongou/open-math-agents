import OMAStatements.S_mo_392950
import Mathlib
open OMA.S_mo_392950 Real
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392950.main) := by
  intro h
  have := h (fun _ x => -x) (fun _ _ => 1) (fun _ x => exp (-x ^ 2) / √π) (fun t => ⟨by fun_prop, by fun_prop, by fun_prop⟩) (fun x => contDiff_const) (fun t x => ⟨one_pos, by positivity⟩) (fun t => by rw [MeasureTheory.integral_div, (by simpa using integral_gaussian 1 : ∫ x, exp (-x ^ 2) = √π), div_self (by positivity)]) (fun t x => by simp (disch := fun_prop) [dt, fp, D]; ring) 0
  unfold D dt at this
  have k : deriv (fun x => rexp (-x ^ 2) / √π) = fun x => -(2 * x * exp (-x ^ 2)) / √π := by ext; simp; ring
  simp (disch := fun_prop) [k] at this
  have := this 0
  norm_num at this
  linarith [inv_pos.2 (sqrt_pos.2 pi_pos), (by ring : (-2:ℝ) / √π = -2 * (√π)⁻¹)]
