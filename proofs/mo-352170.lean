-- Upstream: statements/mo-352170.lean (declaration OMA.S_mo_352170.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_352170
import Mathlib

open OMA.S_mo_352170

theorem OMA.solution : type_of% @OMA.S_mo_352170.main := by
  intro T _ hP hN
  have hE : ∀ t : T, False := by
    intro t
    choose g hg using hP
    exact hN ⟨fun n => g^[n] t, strictMono_nat_of_lt_succ fun n => by
      rw [Function.iterate_succ_apply']; exact hg _⟩
  exact ⟨fun U _ hU => (hE hU.some).elim, fun U hU _ => hE (hU.1 0).2.some,
    fun U hU _ => hE (hU.1 0).2.some⟩
