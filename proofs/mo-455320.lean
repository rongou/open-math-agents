import OMAStatements.S_mo_455320
import Mathlib

-- Problem: mo-455320
-- Upstream: https://mathoverflow.net/questions/455320
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux455320

def M : Type → Type := fun _ => Unit

abbrev inst : Monad M where
  pure _ := ()
  bind _ _ := ()

theorem lawful : @LawfulMonad M inst :=
  @LawfulMonad.mk' M inst
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end OMA.Aux455320

theorem OMA.solution : type_of% @OMA.S_mo_455320.main := by
  refine ⟨OMA.Aux455320.M, OMA.Aux455320.inst, OMA.Aux455320.lawful, Empty, Unit,
    fun a => a.elim, ?_, ?_⟩
  · intro C S T _
    funext b
    rfl
  · intro h
    obtain ⟨a, _⟩ := h ()
    exact a.elim
