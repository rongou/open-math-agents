import OMAStatements.S_mo_285933
import Mathlib
open OMA.S_mo_285933

theorem OMA.solution : type_of% @OMA.S_mo_285933.main := by
  intro g hg
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hg)
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨3, Fin.cases s (fun _ => 1), Fin.cases t (fun _ => 1), ?_⟩
  rw [List.ofFn_succ]
  simp [OMA.S_mo_285933.comm, List.ofFn_const]
  decide
