import OMAStatements.S_mo_356848

open CategoryTheory MonoidalCategory BraidedCategory

theorem OMA.solution : type_of% @OMA.S_mo_356848.main := by
  intro C _ _ _ _ _
  constructor
  · intro X _ f g
    simp only [OMA.S_mo_356848.catTrace, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]
  · intro X Y _ _ f g
    unfold OMA.S_mo_356848.catTrace
    simp only [comp_whiskerRight, Category.assoc]
    calc
      _ = η_ Y (Yᘁ) ≫ Y ◁ (fᘁ) ≫ g ▷ (Xᘁ) ≫ (β_ X (Xᘁ)).hom ≫ ε_ X (Xᘁ) := by
        rw [← reassoc_of% (coevaluation_comp_rightAdjointMate f)]
      _ = η_ Y (Yᘁ) ≫ g ▷ (Yᘁ) ≫ X ◁ (fᘁ) ≫ (β_ X (Xᘁ)).hom ≫ ε_ X (Xᘁ) := by
        rw [whisker_exchange_assoc]
      _ = η_ Y (Yᘁ) ≫ g ▷ (Yᘁ) ≫ (β_ X (Yᘁ)).hom ≫ (fᘁ) ▷ X ≫ ε_ X (Xᘁ) := by
        rw [braiding_naturality_right_assoc]
      _ = η_ Y (Yᘁ) ≫ g ▷ (Yᘁ) ≫ (β_ X (Yᘁ)).hom ≫ (Yᘁ) ◁ f ≫ ε_ Y (Yᘁ) := by
        rw [rightAdjointMate_comp_evaluation]
      _ = _ := by
        rw [← braiding_naturality_left_assoc]
