import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Minimum Simple Burger-Mozes Type Group

Source: https://mathoverflow.net/questions/324409 (question body).
Credit: @yhay81

In the background of the question on small simple Burger-Mozes amalgams of free groups,
the author notes that these constructions rely crucially on the fact that the alternating
group `A₆` is a non-abelian finite simple group whose point stabilizer in its natural
action on `{1, ..., 6}` is isomorphic to another non-abelian finite simple group, namely
`A₅`.

We state this directly in Mathlib using `alternatingGroup (Fin 6)` and
`alternatingGroup (Fin 5)`, `IsSimpleGroup`, `MulAction.stabilizer`, and `MulEquiv` (`≃*`).

Not stated here: the open question on whether `F₅ *_{F₂₅} F₅` (Caprace–Radu) is the
smallest simple Burger-Mozes amalgam.
-/

namespace OMA.S_mo_324409

/-- `A₆` and `A₅` are both non-abelian finite simple groups, and the stabilizer of `0 : Fin 6`
in the natural action of `A₆` on `Fin 6` is isomorphic to `A₅`. -/
theorem main :
    IsSimpleGroup (alternatingGroup (Fin 6)) ∧
    (∃ g h : alternatingGroup (Fin 6), g * h ≠ h * g) ∧
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
    (∃ g h : alternatingGroup (Fin 5), g * h ≠ h * g) ∧
    Nonempty (MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) ≃*
      alternatingGroup (Fin 5)) := by
  sorry

end OMA.S_mo_324409
