import OMAStatements.S_mo_475111
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

open OMA.S_mo_475111 CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_475111.main := by
  intro C _ _ M μ η₁ η₂ hL hR
  calc
    η₁ = η₁ ≫ (ρ_ M).inv ≫ (ρ_ M).hom := by simp
    _ = (ρ_ (𝟙_ C)).inv ≫ (η₁ ▷ 𝟙_ C) ≫ (ρ_ M).hom := by
      rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc]
    _ = (ρ_ (𝟙_ C)).inv ≫ (η₁ ▷ 𝟙_ C) ≫ (M ◁ η₂) ≫ μ := by rw [hR]
    _ = (ρ_ (𝟙_ C)).inv ≫ ((η₁ ▷ 𝟙_ C) ≫ (M ◁ η₂)) ≫ μ := by simp only [Category.assoc]
    _ = (λ_ (𝟙_ C)).inv ≫ ((𝟙_ C ◁ η₂) ≫ (η₁ ▷ M)) ≫ μ := by
      rw [← unitors_inv_equal, ← whisker_exchange]
    _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η₂) ≫ (η₁ ▷ M) ≫ μ := by simp only [Category.assoc]
    _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η₂) ≫ (λ_ M).hom := by rw [hL]
    _ = η₂ ≫ (λ_ M).inv ≫ (λ_ M).hom := by
      rw [← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]
    _ = η₂ := by simp
