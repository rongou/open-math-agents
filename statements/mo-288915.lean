import Mathlib

namespace OMA.S_mo_288915

universe u

variable (A M : Type u) [Ring A] [AddCommGroup M] [Module A M]

/-- Over a general ring the first dual is a right module, so the second dual
consists of linear maps over the opposite ring. -/
abbrev Bidual := (M →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A

/-- Evaluation sends an element to the functional that evaluates each member
of the first dual at that element. -/
def evaluation : M →ₗ[A] Bidual A M where
  toFun x :=
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' x y := by ext f; exact f.map_add x y
  map_smul' a x := by ext f; exact f.map_smul a x

/-- MathOverflow 288915 asks whether a finitely generated module over any ring
is reflexive exactly when it admits some linear isomorphism to its bidual. -/
theorem main : ∀ (A M : Type u) [Ring A] [AddCommGroup M] [Module A M] [Module.Finite A M],
    Function.Bijective (evaluation A M) ↔ Nonempty (M ≃ₗ[A] Bidual A M) := by
  sorry

end OMA.S_mo_288915
