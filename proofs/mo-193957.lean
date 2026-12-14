import OMAStatements.S_mo_193957
import Mathlib

open Equiv
open OMA.S_mo_193957


theorem OMA.solution : type_of% @OMA.S_mo_193957.main := by
  intro g hg h
  have hc : IsCyclic (Equiv.Perm (Fin 3)) :=
    ⟨⟨g, fun x => Subgroup.mem_zpowers_iff.mp (by rw [Subgroup.zpowers_eq_closure, h]; trivial)⟩⟩
  have hcomm := (IsCyclic.commGroup (α := Equiv.Perm (Fin 3))).mul_comm (Equiv.swap 0 1) (Equiv.swap 1 2)
  have hne : Equiv.swap (0:Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  exact hne hcomm
