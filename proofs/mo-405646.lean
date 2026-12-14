import OMAStatements.S_mo_405646

open OMA.S_mo_405646

open CategoryTheory MonoidalCategory BraidedCategory

theorem OMA.solution : type_of% @OMA.S_mo_405646.main := by
  intro C _ _ _ X D Y E _ _
  have hb : ∀ A B : C, (β_ B A).inv = (β_ A B).hom := by
    intro A B
    rw [← cancel_epi (β_ B A).hom]
    simp
  refine ⟨BraidedCategory.exactPairing_swap X D, BraidedCategory.exactPairing_swap Y E,
    ?_, rfl, ?_, rfl, ?_⟩
  · show η_ X D ≫ (β_ D X).inv = _
    rw [hb]
  · show η_ Y E ≫ (β_ E Y).inv = _
    rw [hb]
  · intro f g
    show _ ↔ ((𝟙 X ⊗ₘ g) ≫ (β_ X D).hom ≫ ε_ X D = (f ⊗ₘ 𝟙 E) ≫ (β_ Y E).hom ≫ ε_ Y E)
    simp only [id_tensorHom, tensorHom_id]
    rw [braiding_naturality_right_assoc, braiding_naturality_left_assoc, cancel_epi]
