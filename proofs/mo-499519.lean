import OMAStatements.S_mo_499519
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem x5_split : ∀ (C D : Type) [SmallCategory C] [SmallCategory D]
      {X Y : C} (e : X ⟶ X) (i : Y ⟶ X) (p : X ⟶ Y)
      (hi : i ≫ p = 𝟙 Y) (hp : p ≫ i = e) (F : C ⥤ D),
      Nonempty (Limits.IsLimit (F.mapCone (Limits.Fork.ofι i
        (show i ≫ e = i ≫ 𝟙 X by rw [← hp, ← Category.assoc, hi, Category.id_comp, Category.comp_id])))) ∧
      Nonempty (Limits.IsColimit (F.mapCocone (Limits.Cofork.ofπ p
        (show e ≫ p = 𝟙 X ≫ p by rw [← hp, Category.assoc, hi, Category.comp_id, Category.id_comp])))) := by
  intro C D _ _ X Y e i p hi hp F
  have hc1 : i ≫ e = i ≫ 𝟙 X := by rw [← hp, ← Category.assoc, hi, Category.id_comp, Category.comp_id]
  have hc2 : e ≫ p = 𝟙 X ≫ p := by rw [← hp, Category.assoc, hi, Category.comp_id, Category.id_comp]
  let s1 : IsSplitEqualizer e (𝟙 X) i :=
    { leftRetraction := p, rightRetraction := 𝟙 X, condition := hc1, ι_leftRetraction := hi,
      bottom_rightRetraction := Category.comp_id _,
      top_rightRetraction := by rw [Category.comp_id, hp] }
  let s2 : IsSplitCoequalizer e (𝟙 X) p :=
    { rightSection := i, leftSection := 𝟙 X, condition := hc2, rightSection_π := hi,
      leftSection_bottom := Category.comp_id _,
      leftSection_top := by rw [Category.id_comp, hp] }
  refine ⟨⟨(Limits.isLimitMapConeForkEquiv F hc1).symm ?_⟩,
    ⟨(Limits.isColimitMapCoconeCoforkEquiv F hc2).symm ?_⟩⟩
  · exact (s1.map F).isEqualizer
  · exact (s2.map F).isCoequalizer

theorem OMA.solution : type_of% @OMA.S_mo_499519.main := x5_split
