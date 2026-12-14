import OMAStatements.S_mo_243228

namespace OMA.S_mo_243228

open CategoryTheory MonoidalCategory BraidedCategory

section CoendHelpers

lemma coendDesc_fac {V : Type*} [Category V] [MonoidalCategory V]
    {X : SimplexCategoryᵒᵖ ⥤ V} {D : SimplexCategory ⥤ V} {W Z : V}
    {c : TensorCowedge X D W} (hc : IsTensorCoend c) (c' : TensorCowedge X D Z)
    (n : SimplexCategory) :
    c.ι n ≫ coendDesc hc c' = c'.ι n :=
  (Classical.choose_spec (hc Z c')).1 n

lemma IsTensorCoend.hom_ext {V : Type*} [Category V] [MonoidalCategory V]
    {X : SimplexCategoryᵒᵖ ⥤ V} {D : SimplexCategory ⥤ V} {W Z : V}
    {c : TensorCowedge X D W} (hc : IsTensorCoend c) {f g : W ⟶ Z}
    (h : ∀ n : SimplexCategory, c.ι n ≫ f = c.ι n ≫ g) : f = g := by
  let c' : TensorCowedge X D Z :=
    { ι := fun n => c.ι n ≫ g
      dinatural := fun {m n} k => by
        simp only [← Category.assoc]
        rw [c.dinatural k] }
  have huniq := (Classical.choose_spec (hc Z c')).2
  exact (huniq f h).trans (huniq g (fun _ => rfl)).symm

lemma comparisonNatTrans_app_fac {V₁ V₂ : Type*} [Category V₁] [Category V₂]
    [MonoidalCategory V₁] [MonoidalCategory V₂]
    {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
    (F : V₁ ⥤ V₂) [F.LaxMonoidal] (φ : D₁ ⋙ F ≅ D₂)
    (R₁ : RealizationData D₁) (R₂ : RealizationData D₂)
    (X : SimplexCategoryᵒᵖ ⥤ V₁) (n : SimplexCategory) :
    (R₂.ι (X ⋙ F)).ι n ≫ (comparisonNatTrans F φ R₁ R₂).app X =
      (F.obj (X.obj (Opposite.op n)) ◁ φ.inv.app n) ≫
      Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (D₁.obj n) ≫
      F.map ((R₁.ι X).ι n) :=
  coendDesc_fac (R₂.isCoend (X ⋙ F)) (comparisonCowedge F φ R₁ X) n

end CoendHelpers

section PositiveCriterion

/-- Coherence of a lax braided monoidal functor `F` with the middle-four interchange `tensorμ`. -/
lemma laxBraided_tensorμ {V₁ V₂ : Type*} [Category V₁] [Category V₂]
    [MonoidalCategory V₁] [MonoidalCategory V₂]
    [BraidedCategory V₁] [BraidedCategory V₂]
    (F : V₁ ⥤ V₂) [F.LaxBraided] (A B C D : V₁) :
    (Functor.LaxMonoidal.μ F A B ⊗ₘ Functor.LaxMonoidal.μ F C D) ≫
      Functor.LaxMonoidal.μ F (A ⊗ B) (C ⊗ D) ≫ F.map (tensorμ A B C D) =
    tensorμ (F.obj A) (F.obj B) (F.obj C) (F.obj D) ≫
      (Functor.LaxMonoidal.μ F A C ⊗ₘ Functor.LaxMonoidal.μ F B D) ≫
      Functor.LaxMonoidal.μ F (A ⊗ C) (B ⊗ D) := by
  have h1 :
      Functor.LaxMonoidal.μ F A B ▷ F.obj (C ⊗ D) ≫ Functor.LaxMonoidal.μ F (A ⊗ B) (C ⊗ D) ≫
        F.map (α_ A B (C ⊗ D)).hom =
      (α_ (F.obj A) (F.obj B) (F.obj (C ⊗ D))).hom ≫
        F.obj A ◁ Functor.LaxMonoidal.μ F B (C ⊗ D) ≫ Functor.LaxMonoidal.μ F A (B ⊗ (C ⊗ D)) := by
    rw [← Functor.LaxMonoidal.associativity F A B (C ⊗ D)]
  have h2 :
      F.obj B ◁ Functor.LaxMonoidal.μ F C D ≫ Functor.LaxMonoidal.μ F B (C ⊗ D) ≫
        F.map (α_ B C D).inv =
      (α_ (F.obj B) (F.obj C) (F.obj D)).inv ≫
        Functor.LaxMonoidal.μ F B C ▷ F.obj D ≫ Functor.LaxMonoidal.μ F (B ⊗ C) D := by
    rw [← Category.assoc, ← Functor.mapIso_inv, Iso.comp_inv_eq, Category.assoc,
        Iso.eq_inv_comp, Functor.mapIso_hom]
    simp [Category.assoc, Functor.LaxMonoidal.associativity]
  have h3' :
      Functor.LaxMonoidal.μ F C B ▷ F.obj D ≫ Functor.LaxMonoidal.μ F (C ⊗ B) D ≫
        F.map (α_ C B D).hom =
      (α_ (F.obj C) (F.obj B) (F.obj D)).hom ≫
        F.obj C ◁ Functor.LaxMonoidal.μ F B D ≫ Functor.LaxMonoidal.μ F C (B ⊗ D) := by
    rw [← Functor.LaxMonoidal.associativity F C B D]
  have h4 :
      F.obj A ◁ Functor.LaxMonoidal.μ F C (B ⊗ D) ≫ Functor.LaxMonoidal.μ F A (C ⊗ (B ⊗ D)) ≫
        F.map (α_ A C (B ⊗ D)).inv =
      (α_ (F.obj A) (F.obj C) (F.obj (B ⊗ D))).inv ≫
        Functor.LaxMonoidal.μ F A C ▷ F.obj (B ⊗ D) ≫ Functor.LaxMonoidal.μ F (A ⊗ C) (B ⊗ D) := by
    rw [← Category.assoc, ← Functor.mapIso_inv, Iso.comp_inv_eq, Category.assoc,
        Iso.eq_inv_comp, Functor.mapIso_hom]
    simp [Category.assoc, Functor.LaxMonoidal.associativity]
  dsimp only [tensorμ]
  rw [F.map_comp, F.map_comp, F.map_comp, F.map_comp]
  -- Rewrite LHS step by step using h1, h2, Functor.LaxBraided.braided, h3', h4
  calc
    (Functor.LaxMonoidal.μ F A B ⊗ₘ Functor.LaxMonoidal.μ F C D) ≫
      Functor.LaxMonoidal.μ F (A ⊗ B) (C ⊗ D) ≫
      F.map (α_ A B (C ⊗ D)).hom ≫ F.map (A ◁ (α_ B C D).inv) ≫
      F.map (A ◁ ((β_ B C).hom ▷ D)) ≫ F.map (A ◁ (α_ C B D).hom) ≫
      F.map (α_ A C (B ⊗ D)).inv
        = ((F.obj A ⊗ F.obj B) ◁ Functor.LaxMonoidal.μ F C D) ≫
            (Functor.LaxMonoidal.μ F A B ▷ F.obj (C ⊗ D) ≫
              Functor.LaxMonoidal.μ F (A ⊗ B) (C ⊗ D) ≫ F.map (α_ A B (C ⊗ D)).hom) ≫
            F.map (A ◁ (α_ B C D).inv) ≫ F.map (A ◁ ((β_ B C).hom ▷ D)) ≫
            F.map (A ◁ (α_ C B D).hom) ≫ F.map (α_ A C (B ⊗ D)).inv := by
            rw [tensorHom_def', Category.assoc, Category.assoc, Category.assoc]
    _ = ((F.obj A ⊗ F.obj B) ◁ Functor.LaxMonoidal.μ F C D) ≫
          (α_ (F.obj A) (F.obj B) (F.obj (C ⊗ D))).hom ≫
          F.obj A ◁ Functor.LaxMonoidal.μ F B (C ⊗ D) ≫
          Functor.LaxMonoidal.μ F A (B ⊗ (C ⊗ D)) ≫
          F.map (A ◁ (α_ B C D).inv) ≫ F.map (A ◁ ((β_ B C).hom ▷ D)) ≫
          F.map (A ◁ (α_ C B D).hom) ≫ F.map (α_ A C (B ⊗ D)).inv := by
          rw [h1]; simp only [Category.assoc]
    _ = (α_ (F.obj A) (F.obj B) (F.obj C ⊗ F.obj D)).hom ≫
          (F.obj A ◁ (F.obj B ◁ Functor.LaxMonoidal.μ F C D ≫
            Functor.LaxMonoidal.μ F B (C ⊗ D) ≫ F.map (α_ B C D).inv)) ≫
          Functor.LaxMonoidal.μ F A ((B ⊗ C) ⊗ D) ≫
          F.map (A ◁ ((β_ B C).hom ▷ D)) ≫ F.map (A ◁ (α_ C B D).hom) ≫
          F.map (α_ A C (B ⊗ D)).inv := by
          rw [associator_naturality_right_assoc,
              ← Functor.LaxMonoidal.μ_natural_right_assoc,
              ← MonoidalCategory.whiskerLeft_comp_assoc,
              ← MonoidalCategory.whiskerLeft_comp_assoc,
              Category.assoc]
    _ = (α_ (F.obj A) (F.obj B) (F.obj C ⊗ F.obj D)).hom ≫
          (F.obj A ◁ (α_ (F.obj B) (F.obj C) (F.obj D)).inv) ≫
          (F.obj A ◁ ((Functor.LaxMonoidal.μ F B C ▷ F.obj D) ≫
            Functor.LaxMonoidal.μ F (B ⊗ C) D ≫ F.map ((β_ B C).hom ▷ D))) ≫
          Functor.LaxMonoidal.μ F A ((C ⊗ B) ⊗ D) ≫
          F.map (A ◁ (α_ C B D).hom) ≫ F.map (α_ A C (B ⊗ D)).inv := by
          rw [h2, ← Functor.LaxMonoidal.μ_natural_right_assoc]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ (F.obj A) (F.obj B) (F.obj C ⊗ F.obj D)).hom ≫
          (F.obj A ◁ (α_ (F.obj B) (F.obj C) (F.obj D)).inv) ≫
          (F.obj A ◁ ((β_ (F.obj B) (F.obj C)).hom ▷ F.obj D)) ≫
          (F.obj A ◁ (Functor.LaxMonoidal.μ F C B ▷ F.obj D ≫
            Functor.LaxMonoidal.μ F (C ⊗ B) D ≫ F.map (α_ C B D).hom)) ≫
          Functor.LaxMonoidal.μ F A (C ⊗ (B ⊗ D)) ≫ F.map (α_ A C (B ⊗ D)).inv := by
          rw [← Functor.LaxMonoidal.μ_natural_left,
              ← comp_whiskerRight_assoc, Functor.LaxBraided.braided,
              comp_whiskerRight_assoc,
              ← Functor.LaxMonoidal.μ_natural_right_assoc]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ (F.obj A) (F.obj B) (F.obj C ⊗ F.obj D)).hom ≫
          (F.obj A ◁ (α_ (F.obj B) (F.obj C) (F.obj D)).inv) ≫
          (F.obj A ◁ ((β_ (F.obj B) (F.obj C)).hom ▷ F.obj D)) ≫
          (F.obj A ◁ (α_ (F.obj C) (F.obj B) (F.obj D)).hom) ≫
          (F.obj A ◁ (F.obj C ◁ Functor.LaxMonoidal.μ F B D)) ≫
          (F.obj A ◁ Functor.LaxMonoidal.μ F C (B ⊗ D) ≫
            Functor.LaxMonoidal.μ F A (C ⊗ (B ⊗ D)) ≫ F.map (α_ A C (B ⊗ D)).inv) := by
          rw [h3']
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ (F.obj A) (F.obj B) (F.obj C ⊗ F.obj D)).hom ≫
          (F.obj A ◁ (α_ (F.obj B) (F.obj C) (F.obj D)).inv) ≫
          (F.obj A ◁ ((β_ (F.obj B) (F.obj C)).hom ▷ F.obj D)) ≫
          (F.obj A ◁ (α_ (F.obj C) (F.obj B) (F.obj D)).hom) ≫
          (α_ (F.obj A) (F.obj C) (F.obj B ⊗ F.obj D)).inv ≫
          (Functor.LaxMonoidal.μ F A C ⊗ₘ Functor.LaxMonoidal.μ F B D) ≫
          Functor.LaxMonoidal.μ F (A ⊗ C) (B ⊗ D) := by
          rw [h4, associator_inv_naturality_right_assoc, tensorHom_def', Category.assoc]
    _ = ((α_ (F.obj A) (F.obj B) (F.obj C ⊗ F.obj D)).hom ≫
          (F.obj A ◁ (α_ (F.obj B) (F.obj C) (F.obj D)).inv) ≫
          (F.obj A ◁ ((β_ (F.obj B) (F.obj C)).hom ▷ F.obj D)) ≫
          (F.obj A ◁ (α_ (F.obj C) (F.obj B) (F.obj D)).hom) ≫
          (α_ (F.obj A) (F.obj C) (F.obj B ⊗ F.obj D)).inv) ≫
          (Functor.LaxMonoidal.μ F A C ⊗ₘ Functor.LaxMonoidal.μ F B D) ≫
          Functor.LaxMonoidal.μ F (A ⊗ C) (B ⊗ D) := by
          simp only [Category.assoc]

/-- Part 1: Under comonoid compatibility `(F, φ)` with cosimplicial comonoids inducing the
oplax structures of strong monoidal realizations `R₁, R₂`, the comparison `τ` is monoidal. -/
lemma comparison_isMonoidal_of_comonoidCompat
    {V₁ V₂ : Type} [Category V₁] [Category V₂]
    [MonoidalCategory V₁] [MonoidalCategory V₂]
    [SymmetricCategory V₁] [SymmetricCategory V₂]
    {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
    (C₁ : CosimplicialComonoid D₁) (C₂ : CosimplicialComonoid D₂)
    (R₁ : RealizationData D₁) (R₂ : RealizationData D₂)
    [R₁.R.Monoidal] [R₂.R.Monoidal]
    (hR₁ : IsInducedOplax C₁ R₁) (hR₂ : IsInducedOplax C₂ R₂)
    (F : V₁ ⥤ V₂) [F.LaxBraided] (φ : D₁ ⋙ F ≅ D₂)
    (hcompat : ComonoidCompat F φ C₁ C₂) :
    NatTrans.IsMonoidal (comparisonNatTrans F φ R₁ R₂) where
  unit := by
    let W := (Functor.whiskeringRight SimplexCategoryᵒᵖ V₁ V₂).obj F
    have hoplax :
        R₂.R.map (Functor.LaxMonoidal.ε W) ≫
          (comparisonNatTrans F φ R₁ R₂).app (𝟙_ (SimplexCategoryᵒᵖ ⥤ V₁)) ≫
          F.map (Functor.OplaxMonoidal.η R₁.R) =
        Functor.OplaxMonoidal.η R₂.R ≫ Functor.LaxMonoidal.ε F := by
      apply (R₂.isCoend (𝟙_ (SimplexCategoryᵒᵖ ⥤ V₂))).hom_ext
      intro n
      rw [← Category.assoc, R₂.map_ι (Functor.LaxMonoidal.ε W) n, Category.assoc]
      dsimp only [W, Functor.whiskeringRight_obj_obj]
      rw [← Category.assoc ((R₂.ι _).ι n), comparisonNatTrans_app_fac F φ R₁ R₂ _ n,
          Category.assoc, Category.assoc, ← F.map_comp, hR₁.eta_spec n, F.map_comp]
      change (Functor.LaxMonoidal.ε W).app (Opposite.op n) ▷ D₂.obj n ≫
          F.obj (𝟙_ V₁) ◁ φ.inv.app n ≫
          Functor.LaxMonoidal.μ F (𝟙_ V₁) (D₁.obj n) ≫
          F.map (𝟙_ V₁ ◁ C₁.counit.app n) ≫ F.map (λ_ (𝟙_ V₁)).hom = _
      rw [← Functor.LaxMonoidal.μ_natural_right_assoc]
      have hεW : (Functor.LaxMonoidal.ε W).app (Opposite.op n) = Functor.LaxMonoidal.ε F := rfl
      rw [hεW]
      refine (whisker_exchange_assoc (Functor.LaxMonoidal.ε F) (φ.inv.app n) _).symm.trans ?_
      change (𝟙_ V₂ ◁ φ.inv.app n) ≫ (Functor.LaxMonoidal.ε F ▷ F.obj (D₁.obj n)) ≫
          (F.obj (𝟙_ V₁) ◁ F.map (C₁.counit.app n)) ≫
          Functor.LaxMonoidal.μ F (𝟙_ V₁) (𝟙_ V₁) ≫ F.map (λ_ (𝟙_ V₁)).hom = _
      have hunit := Functor.LaxMonoidal.left_unitality F (D₁.obj n)
      -- Simplify `(ε F ▷ F(D₁ n)) ≫ μ F (𝟙_ V₁) (D₁ n) ≫ F.map (λ_ (D₁ n)).hom`
      have hleft :
          (Functor.LaxMonoidal.ε F ▷ F.obj (D₁.obj n)) ≫
            Functor.LaxMonoidal.μ F (𝟙_ V₁) (D₁.obj n) ≫
            F.map (𝟙_ V₁ ◁ C₁.counit.app n) ≫ F.map (λ_ (𝟙_ V₁)).hom =
          (λ_ (F.obj (D₁.obj n))).hom ≫ F.map (C₁.counit.app n) := by
        rw [← F.map_comp, leftUnitor_naturality, F.map_comp,
            ← Functor.LaxMonoidal.left_unitality_assoc F (D₁.obj n)]
      calc
        (𝟙_ V₂ ◁ φ.inv.app n) ≫ (Functor.LaxMonoidal.ε F ▷ F.obj (D₁.obj n)) ≫
          (F.obj (𝟙_ V₁) ◁ F.map (C₁.counit.app n)) ≫
          Functor.LaxMonoidal.μ F (𝟙_ V₁) (𝟙_ V₁) ≫ F.map (λ_ (𝟙_ V₁)).hom
            = (𝟙_ V₂ ◁ φ.inv.app n) ≫ (Functor.LaxMonoidal.ε F ▷ F.obj (D₁.obj n)) ≫
                Functor.LaxMonoidal.μ F (𝟙_ V₁) (D₁.obj n) ≫
                F.map (𝟙_ V₁ ◁ C₁.counit.app n) ≫ F.map (λ_ (𝟙_ V₁)).hom := by
                exact congr_arg (_ ≫ _ ≫ ·)
                  (Functor.LaxMonoidal.μ_natural_right_assoc F (𝟙_ V₁) (C₁.counit.app n) _)
        _ = (𝟙_ V₂ ◁ φ.inv.app n) ≫ (λ_ (F.obj (D₁.obj n))).hom ≫ F.map (C₁.counit.app n) := by
              rw [hleft]
        _ = (λ_ (D₂.obj n)).hom ≫ φ.inv.app n ≫ F.map (C₁.counit.app n) := by
              exact leftUnitor_naturality_assoc (φ.inv.app n) _
        _ = (λ_ (D₂.obj n)).hom ≫ C₂.counit.app n ≫ Functor.LaxMonoidal.ε F := by
              rw [hcompat.counit_compat n]
        _ = ((𝟙_ V₂ ◁ C₂.counit.app n) ≫ (λ_ (𝟙_ V₂)).hom) ≫ Functor.LaxMonoidal.ε F := by
              exact (Category.assoc _ _ _).symm.trans
                (congr_arg (· ≫ Functor.LaxMonoidal.ε F) (leftUnitor_naturality (C₂.counit.app n)).symm)
        _ = ((R₂.ι (𝟙_ (SimplexCategoryᵒᵖ ⥤ V₂))).ι n ≫ Functor.OplaxMonoidal.η R₂.R) ≫
              Functor.LaxMonoidal.ε F := by
              rw [hR₂.eta_spec n]
        _ = (R₂.ι (𝟙_ (SimplexCategoryᵒᵖ ⥤ V₂))).ι n ≫
              Functor.OplaxMonoidal.η R₂.R ≫ Functor.LaxMonoidal.ε F := by
              rw [Category.assoc]
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Category.assoc]
    calc
      Functor.LaxMonoidal.ε R₂.R ≫ R₂.R.map (Functor.LaxMonoidal.ε W) ≫
        (comparisonNatTrans F φ R₁ R₂).app (𝟙_ (SimplexCategoryᵒᵖ ⥤ V₁))
          = Functor.LaxMonoidal.ε R₂.R ≫ R₂.R.map (Functor.LaxMonoidal.ε W) ≫
              (comparisonNatTrans F φ R₁ R₂).app (𝟙_ (SimplexCategoryᵒᵖ ⥤ V₁)) ≫
              F.map (Functor.OplaxMonoidal.η R₁.R ≫ Functor.LaxMonoidal.ε R₁.R) := by
              rw [Functor.Monoidal.η_ε, F.map_id]
              exact congr_arg (Functor.LaxMonoidal.ε R₂.R ≫ R₂.R.map (Functor.LaxMonoidal.ε W) ≫ ·)
                (Category.comp_id _).symm
      _ = Functor.LaxMonoidal.ε R₂.R ≫
            (R₂.R.map (Functor.LaxMonoidal.ε W) ≫
              (comparisonNatTrans F φ R₁ R₂).app (𝟙_ (SimplexCategoryᵒᵖ ⥤ V₁)) ≫
              F.map (Functor.OplaxMonoidal.η R₁.R)) ≫
            F.map (Functor.LaxMonoidal.ε R₁.R) := by
            rw [F.map_comp]; simp only [Category.assoc]
      _ = (Functor.LaxMonoidal.ε R₂.R ≫ Functor.OplaxMonoidal.η R₂.R) ≫
            Functor.LaxMonoidal.ε F ≫ F.map (Functor.LaxMonoidal.ε R₁.R) := by
            rw [hoplax]; simp only [Category.assoc]
      _ = Functor.LaxMonoidal.ε F ≫ F.map (Functor.LaxMonoidal.ε R₁.R) := by
            rw [Functor.Monoidal.ε_η, Category.id_comp]
  tensor X Y := by
    let W := (Functor.whiskeringRight SimplexCategoryᵒᵖ V₁ V₂).obj F
    have hoplax :
        R₂.R.map (Functor.LaxMonoidal.μ W X Y) ≫
          (comparisonNatTrans F φ R₁ R₂).app (X ⊗ Y) ≫
          F.map (Functor.OplaxMonoidal.δ R₁.R X Y) =
        Functor.OplaxMonoidal.δ R₂.R (X ⋙ F) (Y ⋙ F) ≫
          ((comparisonNatTrans F φ R₁ R₂).app X ⊗ₘ (comparisonNatTrans F φ R₁ R₂).app Y) ≫
          Functor.LaxMonoidal.μ F (R₁.R.obj X) (R₁.R.obj Y) := by
      apply (R₂.isCoend ((X ⋙ F) ⊗ (Y ⋙ F))).hom_ext
      intro n
      have hμW : (Functor.LaxMonoidal.μ W X Y).app (Opposite.op n) =
          Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) := rfl
      -- Compute LHS
      have hlhs :
          (R₂.ι ((X ⋙ F) ⊗ (Y ⋙ F))).ι n ≫
            R₂.R.map (Functor.LaxMonoidal.μ W X Y) ≫
            (comparisonNatTrans F φ R₁ R₂).app (X ⊗ Y) ≫
            F.map (Functor.OplaxMonoidal.δ R₁.R X Y) =
          ((F.obj (X.obj (Opposite.op n)) ⊗ F.obj (Y.obj (Opposite.op n))) ◁ C₂.comul.app n) ≫
          tensorμ (F.obj (X.obj (Opposite.op n))) (F.obj (Y.obj (Opposite.op n))) (D₂.obj n) (D₂.obj n) ≫
          (((F.obj (X.obj (Opposite.op n)) ◁ φ.inv.app n) ≫
              Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (D₁.obj n) ≫ F.map ((R₁.ι X).ι n)) ⊗ₘ
            ((F.obj (Y.obj (Opposite.op n)) ◁ φ.inv.app n) ≫
              Functor.LaxMonoidal.μ F (Y.obj (Opposite.op n)) (D₁.obj n) ≫ F.map ((R₁.ι Y).ι n))) ≫
          Functor.LaxMonoidal.μ F (R₁.R.obj X) (R₁.R.obj Y) := by
        rw [← Category.assoc]
        have hmap := R₂.map_ι (Functor.LaxMonoidal.μ W X Y) n
        dsimp only [W, Functor.whiskeringRight_obj_obj] at hmap
        rw [hmap, hμW, Category.assoc,
            ← Category.assoc ((R₂.ι _).ι n), comparisonNatTrans_app_fac F φ R₁ R₂ (X ⊗ Y) n,
            Category.assoc, Category.assoc, ← F.map_comp, hR₁.delta_spec X Y n]
        change (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) ▷ D₂.obj n) ≫
            (F.obj (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁ φ.inv.app n) ≫
            Functor.LaxMonoidal.μ F (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) (D₁.obj n) ≫
            F.map ((X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁ C₁.comul.app n ≫
              tensorμ (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) (D₁.obj n) (D₁.obj n) ≫
              ((R₁.ι X).ι n ⊗ₘ (R₁.ι Y).ι n)) = _
        rw [F.map_comp, ← Functor.LaxMonoidal.μ_natural_right_assoc]
        refine Eq.trans (congr_arg (_ ≫ _ ≫ _ ≫ _ ≫ ·) (F.map_comp _ _)) ?_
        calc
          (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) ▷ D₂.obj n) ≫
            (F.obj (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁ φ.inv.app n) ≫
            (F.obj (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁ F.map (C₁.comul.app n)) ≫
            Functor.LaxMonoidal.μ F (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) (D₁.obj n ⊗ D₁.obj n) ≫
            F.map (tensorμ (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) (D₁.obj n) (D₁.obj n)) ≫
            F.map ((R₁.ι X).ι n ⊗ₘ (R₁.ι Y).ι n)
              = (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) ▷ D₂.obj n) ≫
                  (F.obj (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁
                    (φ.inv.app n ≫ F.map (C₁.comul.app n))) ≫
                  Functor.LaxMonoidal.μ F _ _ ≫
                  F.map (tensorμ _ _ _ _) ≫ F.map ((R₁.ι X).ι n ⊗ₘ (R₁.ι Y).ι n) := by
                  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
                  rfl
          _ = ((F.obj (X.obj (Opposite.op n)) ⊗ F.obj (Y.obj (Opposite.op n))) ◁ C₂.comul.app n) ≫
                ((F.obj (X.obj (Opposite.op n)) ⊗ F.obj (Y.obj (Opposite.op n))) ◁
                  (φ.inv.app n ⊗ₘ φ.inv.app n)) ≫
                (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) ⊗ₘ
                  Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n)) ≫
                Functor.LaxMonoidal.μ F _ _ ≫
                F.map (tensorμ _ _ _ _) ≫ F.map ((R₁.ι X).ι n ⊗ₘ (R₁.ι Y).ι n) := by
                rw [hcompat.comul_compat n]
                have hexch :
                    (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) ▷ D₂.obj n) ≫
                      (F.obj (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁
                        (C₂.comul.app n ≫ (φ.inv.app n ⊗ₘ φ.inv.app n) ≫
                          Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n))) =
                    ((F.obj (X.obj (Opposite.op n)) ⊗ F.obj (Y.obj (Opposite.op n))) ◁ C₂.comul.app n) ≫
                      ((F.obj (X.obj (Opposite.op n)) ⊗ F.obj (Y.obj (Opposite.op n))) ◁
                        (φ.inv.app n ⊗ₘ φ.inv.app n)) ≫
                      (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) ⊗ₘ
                        Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n)) := by
                  have h1 := (whisker_exchange
                    (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)))
                    (C₂.comul.app n)).symm
                  have h2 := (whisker_exchange
                    (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)))
                    (φ.inv.app n ⊗ₘ φ.inv.app n)).symm
                  have h3 := (tensorHom_def
                    (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)))
                    (Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n))).symm
                  calc
                    _ = (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) ▷ D₂.obj n ≫
                          F.obj (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁ C₂.comul.app n) ≫
                        F.obj (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁ (φ.inv.app n ⊗ₘ φ.inv.app n) ≫
                        F.obj (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁
                          Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n) := by
                          refine Eq.trans (congr_arg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _)) ?_
                          refine Eq.trans (congr_arg (_ ≫ _ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _)) ?_
                          exact (Category.assoc _ _ _).symm
                    _ = ((F.obj (X.obj (Opposite.op n)) ⊗ F.obj (Y.obj (Opposite.op n))) ◁ C₂.comul.app n) ≫
                        (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) ▷
                          (D₂.obj n ⊗ D₂.obj n) ≫
                          F.obj (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁ (φ.inv.app n ⊗ₘ φ.inv.app n)) ≫
                        F.obj (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁
                          Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n) := by
                          refine Eq.trans (congr_arg (· ≫ _) h1) ?_
                          exact (Category.assoc _ _ _).trans (congr_arg (_ ≫ ·) (Category.assoc _ _ _).symm)
                    _ = ((F.obj (X.obj (Opposite.op n)) ⊗ F.obj (Y.obj (Opposite.op n))) ◁ C₂.comul.app n) ≫
                        ((F.obj (X.obj (Opposite.op n)) ⊗ F.obj (Y.obj (Opposite.op n))) ◁
                          (φ.inv.app n ⊗ₘ φ.inv.app n)) ≫
                        (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) ▷
                          (F.obj (D₁.obj n) ⊗ F.obj (D₁.obj n)) ≫
                          F.obj (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁
                            Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n)) := by
                          exact congr_arg (_ ≫ ·) ((congr_arg (· ≫ _) h2).trans (Category.assoc _ _ _))
                    _ = _ := congr_arg (_ ≫ _ ≫ ·) h3
                calc
                  _ = ((Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) ▷ D₂.obj n) ≫
                        (F.obj (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁
                          (C₂.comul.app n ≫ (φ.inv.app n ⊗ₘ φ.inv.app n) ≫
                            Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n)))) ≫
                      Functor.LaxMonoidal.μ F (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n))
                        (D₁.obj n ⊗ D₁.obj n) ≫
                      F.map (tensorμ _ _ _ _) ≫ F.map ((R₁.ι X).ι n ⊗ₘ (R₁.ι Y).ι n) :=
                        (Category.assoc _ _ _).symm
                  _ = _ := by
                        rw [hexch]
                        exact (Category.assoc _ _ _).trans (congr_arg (_ ≫ ·) (Category.assoc _ _ _))
          _ = ((F.obj (X.obj (Opposite.op n)) ⊗ F.obj (Y.obj (Opposite.op n))) ◁ C₂.comul.app n) ≫
                ((F.obj (X.obj (Opposite.op n)) ⊗ F.obj (Y.obj (Opposite.op n))) ◁
                  (φ.inv.app n ⊗ₘ φ.inv.app n)) ≫
                tensorμ (F.obj (X.obj (Opposite.op n))) (F.obj (Y.obj (Opposite.op n)))
                  (F.obj (D₁.obj n)) (F.obj (D₁.obj n)) ≫
                (Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (D₁.obj n) ⊗ₘ
                  Functor.LaxMonoidal.μ F (Y.obj (Opposite.op n)) (D₁.obj n)) ≫
                Functor.LaxMonoidal.μ F _ _ ≫ F.map ((R₁.ι X).ι n ⊗ₘ (R₁.ι Y).ι n) := by
                refine congr_arg (_ ≫ _ ≫ ·) ?_
                have hμ := laxBraided_tensorμ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n))
                  (D₁.obj n) (D₁.obj n)
                calc
                  _ = ((Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) ⊗ₘ
                          Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n)) ≫
                        Functor.LaxMonoidal.μ F (X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n))
                          (D₁.obj n ⊗ D₁.obj n) ≫
                        F.map (tensorμ (X.obj (Opposite.op n)) (Y.obj (Opposite.op n))
                          (D₁.obj n) (D₁.obj n))) ≫
                      F.map ((R₁.ι X).ι n ⊗ₘ (R₁.ι Y).ι n) := by
                        simp only [Category.assoc]
                  _ = _ := by
                        rw [hμ]; simp only [Category.assoc]
          _ = ((F.obj (X.obj (Opposite.op n)) ⊗ F.obj (Y.obj (Opposite.op n))) ◁ C₂.comul.app n) ≫
                tensorμ (F.obj (X.obj (Opposite.op n))) (F.obj (Y.obj (Opposite.op n)))
                  (D₂.obj n) (D₂.obj n) ≫
                (((F.obj (X.obj (Opposite.op n)) ◁ φ.inv.app n) ≫
                    Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (D₁.obj n) ≫ F.map ((R₁.ι X).ι n)) ⊗ₘ
                  ((F.obj (Y.obj (Opposite.op n)) ◁ φ.inv.app n) ≫
                    Functor.LaxMonoidal.μ F (Y.obj (Opposite.op n)) (D₁.obj n) ≫ F.map ((R₁.ι Y).ι n))) ≫
                Functor.LaxMonoidal.μ F (R₁.R.obj X) (R₁.R.obj Y) := by
                refine congr_arg (_ ≫ ·) ?_
                refine (tensorμ_natural_right_assoc
                  (F.obj (X.obj (Opposite.op n))) (F.obj (Y.obj (Opposite.op n)))
                  (φ.inv.app n) (φ.inv.app n) _).trans (congr_arg (_ ≫ ·) ?_)
                rw [← Functor.LaxMonoidal.μ_natural,
                    ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
      -- Compute RHS
      have hrhs :
          (R₂.ι ((X ⋙ F) ⊗ (Y ⋙ F))).ι n ≫
            Functor.OplaxMonoidal.δ R₂.R (X ⋙ F) (Y ⋙ F) ≫
            ((comparisonNatTrans F φ R₁ R₂).app X ⊗ₘ (comparisonNatTrans F φ R₁ R₂).app Y) ≫
            Functor.LaxMonoidal.μ F (R₁.R.obj X) (R₁.R.obj Y) =
          ((F.obj (X.obj (Opposite.op n)) ⊗ F.obj (Y.obj (Opposite.op n))) ◁ C₂.comul.app n) ≫
            tensorμ (F.obj (X.obj (Opposite.op n))) (F.obj (Y.obj (Opposite.op n))) (D₂.obj n) (D₂.obj n) ≫
            (((R₂.ι (X ⋙ F)).ι n ≫ (comparisonNatTrans F φ R₁ R₂).app X) ⊗ₘ
              ((R₂.ι (Y ⋙ F)).ι n ≫ (comparisonNatTrans F φ R₁ R₂).app Y)) ≫
            Functor.LaxMonoidal.μ F (R₁.R.obj X) (R₁.R.obj Y) := by
        rw [← Category.assoc, hR₂.delta_spec (X ⋙ F) (Y ⋙ F) n]
        refine (Category.assoc _ _ _).trans (congr_arg (_ ≫ ·) ?_)
        refine (Category.assoc _ _ _).trans (congr_arg (_ ≫ ·) ?_)
        exact tensorHom_comp_tensorHom_assoc _ _ _ _ _
      rw [hlhs, hrhs, comparisonNatTrans_app_fac F φ R₁ R₂ X n,
          comparisonNatTrans_app_fac F φ R₁ R₂ Y n]
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc]
    calc
      Functor.LaxMonoidal.μ R₂.R (X ⋙ F) (Y ⋙ F) ≫
        R₂.R.map (Functor.LaxMonoidal.μ W X Y) ≫
        (comparisonNatTrans F φ R₁ R₂).app (X ⊗ Y)
          = Functor.LaxMonoidal.μ R₂.R (X ⋙ F) (Y ⋙ F) ≫
              R₂.R.map (Functor.LaxMonoidal.μ W X Y) ≫
              (comparisonNatTrans F φ R₁ R₂).app (X ⊗ Y) ≫
              F.map (Functor.OplaxMonoidal.δ R₁.R X Y ≫ Functor.LaxMonoidal.μ R₁.R X Y) := by
              rw [Functor.Monoidal.δ_μ, F.map_id]
              exact congr_arg
                (Functor.LaxMonoidal.μ R₂.R (X ⋙ F) (Y ⋙ F) ≫
                  R₂.R.map (Functor.LaxMonoidal.μ W X Y) ≫ ·)
                (Category.comp_id _).symm
      _ = Functor.LaxMonoidal.μ R₂.R (X ⋙ F) (Y ⋙ F) ≫
            (R₂.R.map (Functor.LaxMonoidal.μ W X Y) ≫
              (comparisonNatTrans F φ R₁ R₂).app (X ⊗ Y) ≫
              F.map (Functor.OplaxMonoidal.δ R₁.R X Y)) ≫
            F.map (Functor.LaxMonoidal.μ R₁.R X Y) := by
            rw [F.map_comp]; simp only [Category.assoc]
      _ = (Functor.LaxMonoidal.μ R₂.R (X ⋙ F) (Y ⋙ F) ≫
              Functor.OplaxMonoidal.δ R₂.R (X ⋙ F) (Y ⋙ F)) ≫
            ((comparisonNatTrans F φ R₁ R₂).app X ⊗ₘ (comparisonNatTrans F φ R₁ R₂).app Y) ≫
            Functor.LaxMonoidal.μ F (R₁.R.obj X) (R₁.R.obj Y) ≫
            F.map (Functor.LaxMonoidal.μ R₁.R X Y) := by
            rw [hoplax]; simp only [Category.assoc]
      _ = ((comparisonNatTrans F φ R₁ R₂).app X ⊗ₘ (comparisonNatTrans F φ R₁ R₂).app Y) ≫
            Functor.LaxMonoidal.μ F (R₁.R.obj X) (R₁.R.obj Y) ≫
            F.map (Functor.LaxMonoidal.μ R₁.R X Y) := by
            rw [Functor.Monoidal.μ_δ, Category.id_comp]

end PositiveCriterion

section Counterexample

/-- Cosimplicial set `D^n = Hom_Δ([0], n) × Bool`, whose coend realization is `X_0 × Bool`. -/
def counterD : SimplexCategory ⥤ Type where
  obj n := (SimplexCategory.mk 0 ⟶ n) × Bool
  map f := TypeCat.ofHom fun p => (p.1 ≫ f, p.2)
  map_id _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun p => Prod.ext (Category.comp_id p.1) rfl))
  map_comp _ _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun p => Prod.ext (Category.assoc p.1 _ _) rfl))

/-- The coend realization functor `R(X) = X_0 × Bool` for `counterD`. -/
def counterR : (SimplexCategoryᵒᵖ ⥤ Type) ⥤ Type where
  obj X := X.obj (Opposite.op (SimplexCategory.mk 0)) × Bool
  map α := TypeCat.ofHom fun p => (α.app (Opposite.op (SimplexCategory.mk 0)) p.1, p.2)
  map_id _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ => rfl))
  map_comp _ _ := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ => rfl))

/-- Realization data for `counterD` via the co-Yoneda lemma `∫^n X_n × Hom([0], n) × Bool ≅ X_0 × Bool`. -/
def counterRealizationData : RealizationData counterD where
  R := counterR
  ι X :=
    { ι := fun n => TypeCat.ofHom fun p => (X.map p.2.1.op p.1, p.2.2)
      dinatural := fun {m n} f => by
        ext p
        change (X.map p.2.1.op (X.map f.op p.1), p.2.2) = (X.map (p.2.1 ≫ f).op p.1, p.2.2)
        rw [op_comp, Functor.map_comp]
        rfl }
  isCoend X Z c' := by
    refine ⟨TypeCat.ofHom fun p => c'.ι (SimplexCategory.mk 0) (p.1, (𝟙 (SimplexCategory.mk 0), p.2)),
      fun n => ?_, fun desc hdesc => ?_⟩
    · apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨x, g, b⟩
      change c'.ι (SimplexCategory.mk 0) (X.map g.op x, (𝟙 (SimplexCategory.mk 0), b)) =
        c'.ι n (x, (g, b))
      have hdin := congr_arg (fun h => h (x, (𝟙 (SimplexCategory.mk 0), b))) (c'.dinatural g)
      change c'.ι (SimplexCategory.mk 0) (X.map g.op x, (𝟙 (SimplexCategory.mk 0), b)) =
        c'.ι n (x, (𝟙 (SimplexCategory.mk 0) ≫ g, b)) at hdin
      simpa [Category.id_comp] using hdin
    · apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext ⟨x, b⟩
      change desc (x, b) = c'.ι (SimplexCategory.mk 0) (x, (𝟙 (SimplexCategory.mk 0), b))
      have h0 := congr_arg (fun h => h (x, (𝟙 (SimplexCategory.mk 0), b))) (hdesc (SimplexCategory.mk 0))
      change desc (X.map (𝟙 (SimplexCategory.mk 0)).op x, b) =
        c'.ι (SimplexCategory.mk 0) (x, (𝟙 (SimplexCategory.mk 0), b)) at h0
      simpa [op_id, Functor.map_id] using h0
  map_ι α n := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun p =>
    Prod.ext (congr_arg (fun h => h p.1) (α.naturality p.2.1.op)) rfl))

/-- Lax symmetric monoidal structure on `counterR` using the commutative monoid `(Bool, xor, false)`. -/
local instance counterRLaxMonoidal : counterRealizationData.R.LaxMonoidal where
  ε := TypeCat.ofHom fun _ => (PUnit.unit, false)
  μ _ _ := TypeCat.ofHom fun p => ((p.1.1, p.2.1), xor p.1.2 p.2.2)
  μ_natural_left _ _ := by ext p; rfl
  μ_natural_right _ _ := by ext p; rfl
  associativity _ _ _ := by
    ext p
    rcases p with ⟨⟨⟨x, b₁⟩, ⟨y, b₂⟩⟩, ⟨z, b₃⟩⟩
    change ((x, (y, z)), xor (xor b₁ b₂) b₃) = ((x, (y, z)), xor b₁ (xor b₂ b₃))
    cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
  left_unitality _ := by
    ext p
    rcases p with ⟨⟨⟩, ⟨x, b⟩⟩
    change (x, b) = (x, xor false b)
    cases b <;> rfl
  right_unitality _ := by
    ext p
    rcases p with ⟨⟨x, b⟩, ⟨⟩⟩
    change (x, b) = (x, xor b false)
    cases b <;> rfl

/-- Non-monoidal cosimplicial automorphism `φ : counterD ⋙ 𝟭 Type ≅ counterD` flipping the `Bool` factor. -/
def counterPhi : counterD ⋙ 𝟭 Type ≅ counterD where
  hom :=
    { app := fun _ => TypeCat.ofHom fun p => (p.1, !p.2)
      naturality := fun _ _ _ => by ext p; rfl }
  inv :=
    { app := fun _ => TypeCat.ofHom fun p => (p.1, !p.2)
      naturality := fun _ _ _ => by ext p; rfl }
  hom_inv_id := by ext n p; change (p.1, !(!p.2)) = (p.1, p.2); simp
  inv_hom_id := by ext n p; change (p.1, !(!p.2)) = (p.1, p.2); simp

/-- Part 2: Without compatibility of `φ` with the monoidal structure on `D`, the comparison
transformation `τ` can fail to be monoidal even for `F = 𝟭 Type`. -/
lemma exists_not_isMonoidal_comparison :
    ∃ (D : SimplexCategory ⥤ Type) (R : RealizationData D) (_ : R.R.LaxMonoidal)
      (φ : D ⋙ 𝟭 Type ≅ D),
      ¬ NatTrans.IsMonoidal (comparisonNatTrans (𝟭 Type) φ R R) := by
  refine ⟨counterD, counterRealizationData, counterRLaxMonoidal, counterPhi, fun hmon => ?_⟩
  have hunit := hmon.unit
  rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε] at hunit
  have happ := congr_arg (fun h => h PUnit.unit) hunit
  have htau :
      (comparisonNatTrans (𝟭 Type) counterPhi counterRealizationData counterRealizationData).app
          (𝟙_ (SimplexCategoryᵒᵖ ⥤ Type)) (PUnit.unit, false) =
        (PUnit.unit, true) := by
    have hfac := congr_arg (fun h => h (PUnit.unit, (𝟙 (SimplexCategory.mk 0), false)))
      (comparisonNatTrans_app_fac (𝟭 Type) counterPhi counterRealizationData counterRealizationData
        (𝟙_ (SimplexCategoryᵒᵖ ⥤ Type)) (SimplexCategory.mk 0))
    exact hfac
  have hlhs :
      ((Functor.LaxMonoidal.ε counterRealizationData.R ≫
          counterRealizationData.R.map
            (Functor.LaxMonoidal.ε ((Functor.whiskeringRight SimplexCategoryᵒᵖ Type Type).obj (𝟭 Type)))) ≫
        (comparisonNatTrans (𝟭 Type) counterPhi counterRealizationData counterRealizationData).app
          (𝟙_ (SimplexCategoryᵒᵖ ⥤ Type))) PUnit.unit =
      (PUnit.unit, true) := by
    change (comparisonNatTrans (𝟭 Type) counterPhi counterRealizationData counterRealizationData).app
        (𝟙_ (SimplexCategoryᵒᵖ ⥤ Type)) (PUnit.unit, false) = (PUnit.unit, true)
    exact htau
  have hrhs :
      (Functor.LaxMonoidal.ε (𝟭 Type) ≫
        (𝟭 Type).map (Functor.LaxMonoidal.ε counterRealizationData.R)) PUnit.unit =
      (PUnit.unit, false) :=
    rfl
  rw [hlhs, hrhs] at happ
  exact Bool.noConfusion (congr_arg Prod.snd happ)

end Counterexample

section CartesianCorollary

/-- Part 3: In cartesian monoidal categories, any lax braided functor preserving the terminal
object and binary products automatically satisfies `ComonoidCompat` for every `φ`, so `τ`
is automatically monoidal. -/
lemma comparison_isMonoidal_of_cartesian
    {V₁ V₂ : Type} [Category V₁] [Category V₂]
    [CartesianMonoidalCategory V₁] [CartesianMonoidalCategory V₂]
    [SymmetricCategory V₁] [SymmetricCategory V₂]
    {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
    (R₁ : RealizationData D₁) (R₂ : RealizationData D₂)
    [R₁.R.Monoidal] [R₂.R.Monoidal]
    (hR₁ : IsInducedOplax (cartesianComonoid D₁) R₁)
    (hR₂ : IsInducedOplax (cartesianComonoid D₂) R₂)
    (F : V₁ ⥤ V₂) [F.LaxBraided] (φ : D₁ ⋙ F ≅ D₂)
    (hterm : ∀ Z : V₂, Subsingleton (Z ⟶ F.obj (𝟙_ V₁)))
    (hprod : ∀ (A B : V₁),
      (∀ {Z : V₂} (u v : Z ⟶ F.obj (A ⊗ B)),
        u ≫ F.map (CartesianMonoidalCategory.fst A B) =
          v ≫ F.map (CartesianMonoidalCategory.fst A B) →
        u ≫ F.map (CartesianMonoidalCategory.snd A B) =
          v ≫ F.map (CartesianMonoidalCategory.snd A B) →
        u = v) ∧
      Functor.LaxMonoidal.μ F A B ≫ F.map (CartesianMonoidalCategory.fst A B) =
        CartesianMonoidalCategory.fst (F.obj A) (F.obj B) ∧
      Functor.LaxMonoidal.μ F A B ≫ F.map (CartesianMonoidalCategory.snd A B) =
        CartesianMonoidalCategory.snd (F.obj A) (F.obj B)) :
    NatTrans.IsMonoidal (comparisonNatTrans F φ R₁ R₂) := by
  refine comparison_isMonoidal_of_comonoidCompat
    (cartesianComonoid D₁) (cartesianComonoid D₂) R₁ R₂ hR₁ hR₂ F φ ?_
  refine ⟨fun n => (hterm (D₂.obj n)).elim _ _, fun n => ?_⟩
  rcases hprod (D₁.obj n) (D₁.obj n) with ⟨hinj, hfst, hsnd⟩
  apply hinj
  · change (φ.inv.app n ≫ F.map (CartesianMonoidalCategory.lift (𝟙 (D₁.obj n)) (𝟙 (D₁.obj n)))) ≫
        F.map (CartesianMonoidalCategory.fst (D₁.obj n) (D₁.obj n)) =
      (CartesianMonoidalCategory.lift (𝟙 (D₂.obj n)) (𝟙 (D₂.obj n)) ≫
        (φ.inv.app n ⊗ₘ φ.inv.app n) ≫
        Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n)) ≫
        F.map (CartesianMonoidalCategory.fst (D₁.obj n) (D₁.obj n))
    rw [Category.assoc, ← F.map_comp, Category.assoc, Category.assoc, hfst]
    simp
  · change (φ.inv.app n ≫ F.map (CartesianMonoidalCategory.lift (𝟙 (D₁.obj n)) (𝟙 (D₁.obj n)))) ≫
        F.map (CartesianMonoidalCategory.snd (D₁.obj n) (D₁.obj n)) =
      (CartesianMonoidalCategory.lift (𝟙 (D₂.obj n)) (𝟙 (D₂.obj n)) ≫
        (φ.inv.app n ⊗ₘ φ.inv.app n) ≫
        Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n)) ≫
        F.map (CartesianMonoidalCategory.snd (D₁.obj n) (D₁.obj n))
    rw [Category.assoc, ← F.map_comp, Category.assoc, Category.assoc, hsnd]
    simp

end CartesianCorollary

end OMA.S_mo_243228

theorem OMA.solution : type_of% @OMA.S_mo_243228.main :=
  ⟨fun C₁ C₂ R₁ R₂ _ _ hR₁ hR₂ F _ φ hcompat =>
      OMA.S_mo_243228.comparison_isMonoidal_of_comonoidCompat C₁ C₂ R₁ R₂ hR₁ hR₂ F φ hcompat,
   OMA.S_mo_243228.exists_not_isMonoidal_comparison,
   fun R₁ R₂ _ _ hR₁ hR₂ F _ φ hterm hprod =>
      OMA.S_mo_243228.comparison_isMonoidal_of_cartesian R₁ R₂ hR₁ hR₂ F φ hterm hprod⟩
