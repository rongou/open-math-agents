import Mathlib.Computability.RE
import Mathlib.GroupTheory.PresentedGroup

/-!
# The minimum number of relators for an undecidable word problem

Source: https://mathoverflow.net/questions/107357
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

Borisov constructed a 12-relator group with undecidable word problem. The
assertion below says that this number is minimal. A word is a finite list
of signed generators, and the word problem tests whether it represents
the identity in the presented group.
-/

namespace OMA.S_mo_107357

theorem main :
    ∀ m r : ℕ, r < 12 → ∀ relators : Fin r → FreeGroup (Fin m),
      ComputablePred (fun w : List (Fin m × Bool) =>
        PresentedGroup.mk (Set.range relators) (FreeGroup.mk w) = 1) := by
  sorry

end OMA.S_mo_107357
