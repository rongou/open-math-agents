import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Central extension of a hyperlinear group is hyperlinear

Source: https://mathoverflow.net/questions/498663
Credit: @yhay81

The question studies central extensions of discrete groups and their twisted
group von Neumann algebras. We formalize the fundamental commutator invariance
property of central extensions: in any group `E`, multiplying elements by
central elements `z₁, z₂ ∈ Subgroup.center E` leaves their commutator
unchanged (`(z₁ * e₁) * (z₂ * e₂) * (z₁ * e₁)⁻¹ * (z₂ * e₂)⁻¹ = e₁ * e₂ * e₁⁻¹ * e₂⁻¹`),
and consequently the commutator map descends to a well-defined map
`(E ⧸ Subgroup.center E) × (E ⧸ Subgroup.center E) → E`.
-/

namespace OMA.S_mo_498663

theorem main :
    ∀ (E : Type) [Group E],
      (∀ (z₁ z₂ : E), z₁ ∈ Subgroup.center E → z₂ ∈ Subgroup.center E →
        ∀ (e₁ e₂ : E),
          (z₁ * e₁) * (z₂ * e₂) * (z₁ * e₁)⁻¹ * (z₂ * e₂)⁻¹ =
            e₁ * e₂ * e₁⁻¹ * e₂⁻¹) ∧
      (∃ f : (E ⧸ Subgroup.center E) → (E ⧸ Subgroup.center E) → E,
        ∀ e₁ e₂ : E,
          f (QuotientGroup.mk e₁) (QuotientGroup.mk e₂) =
            e₁ * e₂ * e₁⁻¹ * e₂⁻¹) := by
  sorry

end OMA.S_mo_498663
