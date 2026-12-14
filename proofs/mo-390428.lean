import OMAStatements.S_mo_390428
import Mathlib

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_390428.main := by
  rintro C _ _ X Y f ⟨i, hi⟩ a h
  have key : a ≫ (i ≫ f) = i ≫ f := by
    calc a ≫ (i ≫ f)
        = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ a) ≫ (ρ_ (𝟙_ C)).hom ≫ i ≫ f := by
          rw [id_whiskerLeft, unitors_equal, unitors_inv_equal]; simp
      _ = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ a) ≫ (i ▷ 𝟙_ C) ≫ (ρ_ X).hom ≫ f := by
          rw [rightUnitor_naturality_assoc]
      _ = (ρ_ (𝟙_ C)).inv ≫ (i ▷ 𝟙_ C) ≫ (X ◁ a) ≫ (ρ_ X).hom ≫ f := by
          rw [whisker_exchange_assoc]
      _ = i ≫ (ρ_ X).inv ≫ (X ◁ a) ≫ (f ▷ 𝟙_ C) ≫ (ρ_ Y).hom := by
          rw [rightUnitor_naturality, ← rightUnitor_inv_naturality_assoc]
      _ = i ≫ (ρ_ X).inv ≫ (f ⊗ₘ a) ≫ (ρ_ Y).hom := by
          rw [tensorHom_def', Category.assoc]
      _ = i ≫ f := by rw [h]
  exact (cancel_mono (i ≫ f)).mp (by rw [key, Category.id_comp])
