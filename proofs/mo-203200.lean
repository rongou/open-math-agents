import OMAStatements.S_mo_203200
import Mathlib
open OMA.S_mo_203200

-- A vertical circuit of constant loops would strictly increase the action.
theorem OMA.solution : type_of% @OMA.S_mo_203200.main := by
  rintro ⟨A, hi, hd⟩
  let v : ℝ → Loop := fun r _ => (0, r)
  have hv r : IsLoop (v r) := ⟨contDiff_const, fun _ => rfl⟩
  have h : StrictMono (fun r => A (v r)) := by
    apply strictMono_of_deriv_pos
    intro r
    rw [(hd v (by unfold v; fun_prop) hv r).deriv]
    simp [v, OMA.S_mo_203200.Field]
  apply (h zero_lt_one).ne'
  simpa [v] using hi _ (hv 0) 0 1
