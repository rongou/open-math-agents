import OMAStatements.S_mo_468184
import Mathlib
open OMA.S_mo_468184

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468184.main) := by
  intro H
  have := H (fun i x => if i = 0 then Real.exp (x 1 + x 2) else if i = 1 then (Real.exp (x 1 + x 2))⁻¹ else 1)
    (fun i => by fin_cases i <;> simp <;> fun_prop (disch := intro; positivity)) (fun i x => by fin_cases i <;> simp [Real.exp_pos]) (fun x => by simp) 0
  simp [F, A, spin, pd] at this
