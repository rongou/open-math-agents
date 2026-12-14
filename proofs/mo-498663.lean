import OMAStatements.S_mo_498663
import Mathlib

namespace OMA.MO498663

open OMA.S_mo_498663

open OMA.S_mo_498663

theorem cz {E : Type} [Group E] (z x : E) (hz : ∀ g : E, g * z = z * g) : z * x * z⁻¹ = x := by
  rw [← hz x, mul_inv_cancel_right]

theorem p1 {E : Type} [Group E] (z₁ z₂ e₁ e₂ : E) (h1 : ∀ g : E, g * z₁ = z₁ * g)
    (h2 : ∀ g : E, g * z₂ = z₂ * g) :
    (z₁ * e₁) * (z₂ * e₂) * (z₁ * e₁)⁻¹ * (z₂ * e₂)⁻¹ = e₁ * e₂ * e₁⁻¹ * e₂⁻¹ := by
  have s1 : (z₁ * e₁) * (z₂ * e₂) * (z₁ * e₁)⁻¹ * (z₂ * e₂)⁻¹
      = (z₁ * (e₁ * (z₂ * e₂) * e₁⁻¹) * z₁⁻¹) * (z₂ * e₂)⁻¹ := by group
  have s2 : e₁ * (z₂ * e₂) * e₁⁻¹ * (z₂ * e₂)⁻¹ = (e₁ * z₂) * e₂ * e₁⁻¹ * e₂⁻¹ * z₂⁻¹ := by group
  have s3 : (z₂ * e₁) * e₂ * e₁⁻¹ * e₂⁻¹ * z₂⁻¹ = z₂ * (e₁ * e₂ * e₁⁻¹ * e₂⁻¹) * z₂⁻¹ := by group
  rw [s1, cz z₁ _ h1, s2, h2 e₁, s3, cz z₂ _ h2]

theorem main' : 
    ∀ (E : Type) [Group E],
      (∀ (z₁ z₂ : E), z₁ ∈ Subgroup.center E → z₂ ∈ Subgroup.center E →
        ∀ (e₁ e₂ : E),
          (z₁ * e₁) * (z₂ * e₂) * (z₁ * e₁)⁻¹ * (z₂ * e₂)⁻¹ =
            e₁ * e₂ * e₁⁻¹ * e₂⁻¹) ∧
      (∃ f : (E ⧸ Subgroup.center E) → (E ⧸ Subgroup.center E) → E,
        ∀ e₁ e₂ : E,
          f (QuotientGroup.mk e₁) (QuotientGroup.mk e₂) =
            e₁ * e₂ * e₁⁻¹ * e₂⁻¹)
    := by
  intro E _
  constructor
  · intro z₁ z₂ hz₁ hz₂ e₁ e₂
    exact p1 z₁ z₂ e₁ e₂ (Subgroup.mem_center_iff.mp hz₁) (Subgroup.mem_center_iff.mp hz₂)
  · refine ⟨fun q₁ q₂ => Quotient.out q₁ * Quotient.out q₂ * (Quotient.out q₁)⁻¹ * (Quotient.out q₂)⁻¹, ?_⟩
    intro e₁ e₂
    obtain ⟨h₁, hh₁⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center E) e₁
    obtain ⟨h₂, hh₂⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center E) e₂
    have c1 := Subgroup.mem_center_iff.mp h₁.2
    have c2 := Subgroup.mem_center_iff.mp h₂.2
    show Quotient.out (QuotientGroup.mk e₁ : E ⧸ Subgroup.center E) *
        Quotient.out (QuotientGroup.mk e₂ : E ⧸ Subgroup.center E) *
        (Quotient.out (QuotientGroup.mk e₁ : E ⧸ Subgroup.center E))⁻¹ *
        (Quotient.out (QuotientGroup.mk e₂ : E ⧸ Subgroup.center E))⁻¹ = e₁ * e₂ * e₁⁻¹ * e₂⁻¹
    rw [hh₁, hh₂, c1 e₁, c2 e₂]
    exact p1 _ _ e₁ e₂ c1 c2

end OMA.MO498663

theorem OMA.solution : type_of% @OMA.S_mo_498663.main := by
  exact OMA.MO498663.main'
