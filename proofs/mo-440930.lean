import OMAStatements.S_mo_440930
import Mathlib

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable def oma440930_neg : 𝟭 (ModuleCat.{0} ℤ) ≅ 𝟭 (ModuleCat.{0} ℤ) :=
  NatIso.ofComponents (fun X => ⟨-𝟙 X, -𝟙 X, by simp, by simp⟩) (by
    intro X Y f
    simp)

theorem OMA.solution : type_of% @OMA.S_mo_440930.main := by
  refine ⟨ModuleCat.{0} ℤ, inferInstance, inferInstance, ⟨inferInstance⟩, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ?_⟩
  refine ⟨associatorNatIso _, leftUnitorNatIso _ ≪≫ oma440930_neg, 𝟙_ _, 𝟙_ _, ?_⟩
  intro h
  simp [oma440930_neg] at h
  have hc : (α_ (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _) (𝟙_ _)).hom ≫ (λ_ (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _)).hom
      = (ρ_ (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _)).hom := by monoidal
  first
    | rw [Preadditive.neg_comp, hc] at h
    | rw [hc] at h
  have h3 := congrArg (fun g => (ρ_ (𝟙_ (ModuleCat.{0} ℤ) ⊗ 𝟙_ _)).inv ≫ g) h
  simp at h3
  have h4 := congrArg (fun g => (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv ≫ g ≫ (λ_ (𝟙_ _)).hom) h3
  simp at h4
  have h5 := congrArg (fun g => g.hom (1 : ℤ)) h4
  simp at h5
