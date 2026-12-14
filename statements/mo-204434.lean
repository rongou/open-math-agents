import Mathlib
/-! # A relation on the set of isomorphism classes of finitely generated groups
https://mathoverflow.net/questions/204434

An obstruction for the ND-class of the trivial group: its members have no nontrivial finite images.
-/
namespace OMA.S_mo_204434
theorem main : ∀ (A B : Type) [Group A] [Group B] [Group.FG A] [Group.FG B],
  Nonempty (A ≃* A × B) → ∀ (F : Type) [Group F] [Finite F] (f : B →* F), ∀ b, f b = 1 := by sorry
end OMA.S_mo_204434
