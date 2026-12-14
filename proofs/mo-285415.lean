import OMAStatements.S_mo_285415
import Mathlib.GroupTheory.QuotientGroup.Basic

open OMA.S_mo_285415

theorem OMA.solution : type_of% @OMA.S_mo_285415.main := by
  intro k _ L _ _ M _ _ _ G _ φ hφ hschur hex
  have huniq : ∀ (g : G) (T₁ T₂ : M ≃ₗ[k] M),
      Intertwines φ g T₁ → Intertwines φ g T₂ →
      (QuotientGroup.mk T₁ : (M ≃ₗ[k] M) ⧸ scalarSubgroup k M) = QuotientGroup.mk T₂ := by
    intro g T₁ T₂ h₁ h₂
    rw [QuotientGroup.eq]
    apply hschur
    intro X m
    change T₁.symm (T₂ ⁅X, m⁆) = ⁅X, T₁.symm (T₂ m)⁆
    apply T₁.injective
    rw [T₁.apply_symm_apply]
    have hT₁ := h₁ (φ g X) (T₁.symm (T₂ m))
    rw [LieEquiv.symm_apply_apply, T₁.apply_symm_apply] at hT₁
    rw [hT₁]
    have hT₂ := h₂ (φ g X) m
    rw [LieEquiv.symm_apply_apply] at hT₂
    exact hT₂
  have hmul : ∀ (g h : G) (T₁ T₂ : M ≃ₗ[k] M),
      Intertwines φ g T₁ → Intertwines φ h T₂ → Intertwines φ (g * h) (T₁ * T₂) := by
    intro g h T₁ T₂ h₁ h₂ X m
    have hsymm : (φ (g * h)).symm X = (φ h).symm ((φ g).symm X) := by
      apply (φ (g * h)).injective
      change (φ (g * h)) ((φ (g * h)).symm X) = (φ (g * h)) ((φ h).symm ((φ g).symm X))
      rw [LieEquiv.apply_symm_apply, hφ, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]
    change T₁ (T₂ ⁅(φ (g * h)).symm X, m⁆) = ⁅X, T₁ (T₂ m)⁆
    rw [hsymm, h₂, h₁]
  classical
  choose f hf using hex
  refine ⟨⟨⟨fun g => QuotientGroup.mk (f g), ?_⟩, ?_⟩, fun g T hT => huniq g (f g) T (hf g) hT⟩
  · have hone : Intertwines φ 1 (1 : M ≃ₗ[k] M) := by
      intro X m
      have h1 : (φ 1).symm X = X := by
        apply (φ 1).injective
        change (φ 1) ((φ 1).symm X) = (φ 1) X
        rw [LieEquiv.apply_symm_apply]
        have := hφ 1 1 X
        rw [mul_one] at this
        exact (φ 1).injective this
      rw [h1]
      rfl
    exact huniq 1 (f 1) 1 (hf 1) hone
  · intro g h
    exact (huniq (g * h) (f (g * h)) (f g * f h) (hf (g * h)) (hmul g h (f g) (f h) (hf g) (hf h))).trans
      (QuotientGroup.mk_mul (scalarSubgroup k M) (f g) (f h))
