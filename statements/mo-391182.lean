import Mathlib.Computability.RE
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Decidable membership for a three-generator subgroup of the direct product of two free groups

For each fixed triple of generators, the input to the membership algorithm is a pair
of words in the two generators of the free group and their inverses.

Source: https://mathoverflow.net/questions/391182
Credit: @davidturon
-/

namespace OMA.S_mo_391182

theorem main :
    ∀ g : Fin 3 → FreeGroup (Fin 2) × FreeGroup (Fin 2),
      ComputablePred (fun w : List (Fin 2 × Bool) × List (Fin 2 × Bool) =>
        (FreeGroup.mk w.1, FreeGroup.mk w.2) ∈ Subgroup.closure (Set.range g)) := by
  sorry

end OMA.S_mo_391182
