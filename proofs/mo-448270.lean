import OMAStatements.S_mo_448270
open CategoryTheory Bicategory
open scoped Bicategory
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_448270.main := by
  intro B _ M W a b ⟨h⟩ X
  refine ⟨{ unit := { app := fun f => (λ_ f).inv ≫ h.unit ▷ f ≫ (α_ a b f).hom
                      naturality := ?_ }
            counit := { app := fun f => (α_ b a f).inv ≫ h.counit ▷ f ≫ (λ_ f).hom
                        naturality := ?_ }
            left_triangle_components := ?_
            right_triangle_components := ?_ }⟩
  · intro f g k
    dsimp [precomp]
    calc
      _ = (λ_ f).inv ≫ (𝟙 M ◁ k ≫ h.unit ▷ g) ≫ (α_ a b g).hom := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  · intro f g k
    dsimp [precomp]
    calc
      _ = (α_ b a f).inv ≫ ((b ≫ a) ◁ k ≫ h.counit ▷ g) ≫ (λ_ g).hom := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  · intro f
    dsimp [precomp]
    calc
      _ = (ρ_ b).inv ▷ f ≫ rightZigzag h.unit h.counit ▷ f ≫ (λ_ b).hom ▷ f := by bicategory
      _ = _ := by rw [h.right_triangle]; bicategory
  · intro f
    dsimp [precomp]
    calc
      _ = (λ_ a).inv ▷ f ≫ leftZigzag h.unit h.counit ▷ f ≫ (ρ_ a).hom ▷ f := by bicategory
      _ = _ := by rw [h.left_triangle]; bicategory

