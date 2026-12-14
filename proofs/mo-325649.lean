import OMAStatements.S_mo_325649

namespace OMA.P_mo_325649

open CategoryTheory OMA.S_mo_325649

/-! ### Section 1: Part 1 — Vertical Pasting Law for Base Change Morphisms $\theta$ -/

private theorem baseChangeTheta_adjunct {X₁ Y₁ X₂ Y₂ : Type*}
    [Category X₁] [Category Y₁] [Category X₂] [Category Y₂]
    {j₁_shriek : X₁ ⥤ Y₁} {j₁_star : Y₁ ⥤ X₁} (adj₁ : j₁_shriek ⊣ j₁_star)
    {j₂_shriek : X₂ ⥤ Y₂} {j₂_star : Y₂ ⥤ X₂} (adj₂ : j₂_shriek ⊣ j₂_star)
    {Rf : Y₂ ⥤ Y₁} {Rf' : X₂ ⥤ X₁}
    (σ : j₂_star ⋙ Rf' ⟶ Rf ⋙ j₁_star) (A : X₂) :
    adj₁.unit.app (Rf'.obj A) ≫ j₁_star.map ((baseChangeTheta adj₁ adj₂ σ).app A) =
      Rf'.map (adj₂.unit.app A) ≫ σ.app (j₂_shriek.obj A) := by
  dsimp only [baseChangeTheta]
  have h1 : Rf'.map (adj₂.unit.app A) ≫ adj₁.unit.app (Rf'.obj (j₂_star.obj (j₂_shriek.obj A))) =
      adj₁.unit.app (Rf'.obj A) ≫ j₁_star.map (j₁_shriek.map (Rf'.map (adj₂.unit.app A))) := by
    simpa only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] using
      adj₁.unit.naturality (Rf'.map (adj₂.unit.app A))
  have h2 : σ.app (j₂_shriek.obj A) ≫ adj₁.unit.app (j₁_star.obj (Rf.obj (j₂_shriek.obj A))) =
      adj₁.unit.app (Rf'.obj (j₂_star.obj (j₂_shriek.obj A))) ≫
        j₁_star.map (j₁_shriek.map (σ.app (j₂_shriek.obj A))) := by
    simpa only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] using
      adj₁.unit.naturality (σ.app (j₂_shriek.obj A))
  have htri : adj₁.unit.app (j₁_star.obj (Rf.obj (j₂_shriek.obj A))) ≫
      j₁_star.map (adj₁.counit.app (Rf.obj (j₂_shriek.obj A))) =
      𝟙 (j₁_star.obj (Rf.obj (j₂_shriek.obj A))) := by
    simpa only [Functor.id_obj] using adj₁.right_triangle_components (Rf.obj (j₂_shriek.obj A))
  calc adj₁.unit.app (Rf'.obj A) ≫
        j₁_star.map (j₁_shriek.map (Rf'.map (adj₂.unit.app A)) ≫
          j₁_shriek.map (σ.app (j₂_shriek.obj A)) ≫ adj₁.counit.app (Rf.obj (j₂_shriek.obj A)))
      = (adj₁.unit.app (Rf'.obj A) ≫ j₁_star.map (j₁_shriek.map (Rf'.map (adj₂.unit.app A)))) ≫
          j₁_star.map (j₁_shriek.map (σ.app (j₂_shriek.obj A))) ≫
          j₁_star.map (adj₁.counit.app (Rf.obj (j₂_shriek.obj A))) := by
          simp only [j₁_star.map_comp, Category.assoc]
    _ = Rf'.map (adj₂.unit.app A) ≫
          (adj₁.unit.app (Rf'.obj (j₂_star.obj (j₂_shriek.obj A))) ≫
            j₁_star.map (j₁_shriek.map (σ.app (j₂_shriek.obj A)))) ≫
          j₁_star.map (adj₁.counit.app (Rf.obj (j₂_shriek.obj A))) := by
          rw [← h1]; simp only [Category.assoc]
    _ = Rf'.map (adj₂.unit.app A) ≫ σ.app (j₂_shriek.obj A) ≫
          (adj₁.unit.app (j₁_star.obj (Rf.obj (j₂_shriek.obj A))) ≫
            j₁_star.map (adj₁.counit.app (Rf.obj (j₂_shriek.obj A)))) := by
          rw [← h2]; simp only [Category.assoc]
    _ = Rf'.map (adj₂.unit.app A) ≫ σ.app (j₂_shriek.obj A) := by
          rw [htri]; exact congrArg (Rf'.map (adj₂.unit.app A) ≫ ·) (Category.comp_id _)

private theorem part1_pasting {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type}
    [Category X₁] [Category Y₁] [Category X₂] [Category Y₂] [Category X₃] [Category Y₃]
    {j₁_shriek : X₁ ⥤ Y₁} {j₁_star : Y₁ ⥤ X₁} (adj₁ : j₁_shriek ⊣ j₁_star)
    {j₂_shriek : X₂ ⥤ Y₂} {j₂_star : Y₂ ⥤ X₂} (adj₂ : j₂_shriek ⊣ j₂_star)
    {j₃_shriek : X₃ ⥤ Y₃} {j₃_star : Y₃ ⥤ X₃} (adj₃ : j₃_shriek ⊣ j₃_star)
    {Rf : Y₂ ⥤ Y₁} {Rf' : X₂ ⥤ X₁} {Rg : Y₃ ⥤ Y₂} {Rg' : X₃ ⥤ X₂}
    {Rfg : Y₃ ⥤ Y₁} {Rfg' : X₃ ⥤ X₁}
    (μ : Rfg ≅ Rg ⋙ Rf) (μ' : Rfg' ≅ Rg' ⋙ Rf')
    (σ₂₁ : j₂_star ⋙ Rf' ⟶ Rf ⋙ j₁_star)
    (σ₃₂ : j₃_star ⋙ Rg' ⟶ Rg ⋙ j₂_star)
    (A : X₃) :
    (baseChangeTheta adj₁ adj₃ (pasteSigma μ μ' σ₂₁ σ₃₂)).app A =
      j₁_shriek.map (μ'.hom.app A) ≫
      (baseChangeTheta adj₁ adj₂ σ₂₁).app (Rg'.obj A) ≫
      Rf.map ((baseChangeTheta adj₂ adj₃ σ₃₂).app A) ≫
      μ.inv.app (j₃_shriek.obj A) := by
  let θ₃₂ := (baseChangeTheta adj₂ adj₃ σ₃₂).app A
  have hadj : adj₂.unit.app (Rg'.obj A) ≫ j₂_star.map θ₃₂ =
      Rg'.map (adj₃.unit.app A) ≫ σ₃₂.app (j₃_shriek.obj A) :=
    baseChangeTheta_adjunct adj₂ adj₃ σ₃₂ A
  have hμ' : Rfg'.map (adj₃.unit.app A) ≫ μ'.hom.app (j₃_star.obj (j₃_shriek.obj A)) =
      μ'.hom.app A ≫ Rf'.map (Rg'.map (adj₃.unit.app A)) :=
    μ'.hom.naturality (adj₃.unit.app A)
  have hσ₂₁ : Rf'.map (j₂_star.map θ₃₂) ≫ σ₂₁.app (Rg.obj (j₃_shriek.obj A)) =
      σ₂₁.app (j₂_shriek.obj (Rg'.obj A)) ≫ j₁_star.map (Rf.map θ₃₂) :=
    σ₂₁.naturality θ₃₂
  have hcounit₁ : j₁_shriek.map (j₁_star.map (Rf.map θ₃₂)) ≫
      adj₁.counit.app (Rf.obj (Rg.obj (j₃_shriek.obj A))) =
      adj₁.counit.app (Rf.obj (j₂_shriek.obj (Rg'.obj A))) ≫ Rf.map θ₃₂ :=
    adj₁.counit.naturality (Rf.map θ₃₂)
  have hcounit₂ : j₁_shriek.map (j₁_star.map (μ.inv.app (j₃_shriek.obj A))) ≫
      adj₁.counit.app (Rfg.obj (j₃_shriek.obj A)) =
      adj₁.counit.app (Rf.obj (Rg.obj (j₃_shriek.obj A))) ≫ μ.inv.app (j₃_shriek.obj A) :=
    adj₁.counit.naturality (μ.inv.app (j₃_shriek.obj A))
  dsimp only [baseChangeTheta, pasteSigma]
  calc j₁_shriek.map (Rfg'.map (adj₃.unit.app A)) ≫
        j₁_shriek.map (μ'.hom.app (j₃_star.obj (j₃_shriek.obj A)) ≫
          Rf'.map (σ₃₂.app (j₃_shriek.obj A)) ≫
          σ₂₁.app (Rg.obj (j₃_shriek.obj A)) ≫
          j₁_star.map (μ.inv.app (j₃_shriek.obj A))) ≫
        adj₁.counit.app (Rfg.obj (j₃_shriek.obj A))
      = j₁_shriek.map (Rfg'.map (adj₃.unit.app A) ≫ μ'.hom.app (j₃_star.obj (j₃_shriek.obj A))) ≫
          j₁_shriek.map (Rf'.map (σ₃₂.app (j₃_shriek.obj A))) ≫
          j₁_shriek.map (σ₂₁.app (Rg.obj (j₃_shriek.obj A))) ≫
          (j₁_shriek.map (j₁_star.map (μ.inv.app (j₃_shriek.obj A))) ≫
            adj₁.counit.app (Rfg.obj (j₃_shriek.obj A))) := by
          simp only [j₁_shriek.map_comp, Category.assoc]
    _ = j₁_shriek.map (μ'.hom.app A) ≫
          j₁_shriek.map (Rf'.map (Rg'.map (adj₃.unit.app A) ≫ σ₃₂.app (j₃_shriek.obj A))) ≫
          j₁_shriek.map (σ₂₁.app (Rg.obj (j₃_shriek.obj A))) ≫
          adj₁.counit.app (Rf.obj (Rg.obj (j₃_shriek.obj A))) ≫
          μ.inv.app (j₃_shriek.obj A) := by
          rw [hμ', hcounit₂]; simp only [Rf'.map_comp, j₁_shriek.map_comp, Category.assoc]
    _ = j₁_shriek.map (μ'.hom.app A) ≫
          j₁_shriek.map (Rf'.map (adj₂.unit.app (Rg'.obj A))) ≫
          j₁_shriek.map (Rf'.map (j₂_star.map θ₃₂) ≫ σ₂₁.app (Rg.obj (j₃_shriek.obj A))) ≫
          adj₁.counit.app (Rf.obj (Rg.obj (j₃_shriek.obj A))) ≫
          μ.inv.app (j₃_shriek.obj A) := by
          rw [← hadj]; simp only [Rf'.map_comp, j₁_shriek.map_comp, Category.assoc]
    _ = j₁_shriek.map (μ'.hom.app A) ≫
          j₁_shriek.map (Rf'.map (adj₂.unit.app (Rg'.obj A))) ≫
          j₁_shriek.map (σ₂₁.app (j₂_shriek.obj (Rg'.obj A))) ≫
          (j₁_shriek.map (j₁_star.map (Rf.map θ₃₂)) ≫
            adj₁.counit.app (Rf.obj (Rg.obj (j₃_shriek.obj A)))) ≫
          μ.inv.app (j₃_shriek.obj A) := by
          rw [hσ₂₁]; simp only [j₁_shriek.map_comp, Category.assoc]
    _ = j₁_shriek.map (μ'.hom.app A) ≫
          (j₁_shriek.map (Rf'.map (adj₂.unit.app (Rg'.obj A))) ≫
            j₁_shriek.map (σ₂₁.app (j₂_shriek.obj (Rg'.obj A))) ≫
            adj₁.counit.app (Rf.obj (j₂_shriek.obj (Rg'.obj A)))) ≫
          Rf.map θ₃₂ ≫ μ.inv.app (j₃_shriek.obj A) := by
          rw [hcounit₁]; simp only [Category.assoc]

/-! ### Section 2: Part 2 — Pullback-Mate Restriction Pasting & Automatic Inversion Pasting -/

private theorem part2a_restriction_pasting {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type}
    [Category X₁] [Category Y₁] [Category X₂] [Category Y₂] [Category X₃] [Category Y₃]
    {j₁_star : Y₁ ⥤ X₁} {j₂_star : Y₂ ⥤ X₂} {j₃_star : Y₃ ⥤ X₃}
    {f_star : Y₁ ⥤ Y₂} {Rf : Y₂ ⥤ Y₁} (adjF : f_star ⊣ Rf)
    {f'_star : X₁ ⥤ X₂} {Rf' : X₂ ⥤ X₁} (adjF' : f'_star ⊣ Rf')
    {g_star : Y₂ ⥤ Y₃} {Rg : Y₃ ⥤ Y₂} (adjG : g_star ⊣ Rg)
    {g'_star : X₂ ⥤ X₃} {Rg' : X₃ ⥤ X₂} (adjG' : g'_star ⊣ Rg')
    (ψ₂₁ : j₁_star ⋙ f'_star ⟶ f_star ⋙ j₂_star)
    (ψ₃₂ : j₂_star ⋙ g'_star ⟶ g_star ⋙ j₃_star)
    (C : Y₃) :
    (restrictionMate (adjF.comp adjG) (adjF'.comp adjG') (pastePsi ψ₂₁ ψ₃₂)).app C =
      (restrictionMate adjF adjF' ψ₂₁).app (Rg.obj C) ≫
      Rf'.map ((restrictionMate adjG adjG' ψ₃₂).app C) := by
  dsimp only [restrictionMate, pastePsi]
  simp only [Adjunction.comp_unit_app, Adjunction.comp_counit_app,
    Functor.comp_obj, Functor.comp_map]
  have h1 : ψ₂₁.app (Rf.obj (Rg.obj C)) ≫ adjG'.unit.app (j₂_star.obj (f_star.obj (Rf.obj (Rg.obj C)))) =
      adjG'.unit.app (f'_star.obj (j₁_star.obj (Rf.obj (Rg.obj C)))) ≫
        Rg'.map (g'_star.map (ψ₂₁.app (Rf.obj (Rg.obj C)))) := by
    simpa only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] using
      adjG'.unit.naturality (ψ₂₁.app (Rf.obj (Rg.obj C)))
  have h2 : j₂_star.map (adjF.counit.app (Rg.obj C)) ≫ adjG'.unit.app (j₂_star.obj (Rg.obj C)) =
      adjG'.unit.app (j₂_star.obj (f_star.obj (Rf.obj (Rg.obj C)))) ≫
        Rg'.map (g'_star.map (j₂_star.map (adjF.counit.app (Rg.obj C)))) := by
    simpa only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] using
      adjG'.unit.naturality (j₂_star.map (adjF.counit.app (Rg.obj C)))
  have h3 : g'_star.map (j₂_star.map (adjF.counit.app (Rg.obj C))) ≫ ψ₃₂.app (Rg.obj C) =
      ψ₃₂.app (f_star.obj (Rf.obj (Rg.obj C))) ≫ j₃_star.map (g_star.map (adjF.counit.app (Rg.obj C))) :=
    ψ₃₂.naturality (adjF.counit.app (Rg.obj C))
  calc (adjF'.unit.app (j₁_star.obj (Rf.obj (Rg.obj C))) ≫
          Rf'.map (adjG'.unit.app (f'_star.obj (j₁_star.obj (Rf.obj (Rg.obj C)))))) ≫
        Rf'.map (Rg'.map (g'_star.map (ψ₂₁.app (Rf.obj (Rg.obj C))) ≫ ψ₃₂.app (f_star.obj (Rf.obj (Rg.obj C))))) ≫
        Rf'.map (Rg'.map (j₃_star.map (g_star.map (adjF.counit.app (Rg.obj C)) ≫ adjG.counit.app C)))
      = adjF'.unit.app (j₁_star.obj (Rf.obj (Rg.obj C))) ≫
          Rf'.map (adjG'.unit.app (f'_star.obj (j₁_star.obj (Rf.obj (Rg.obj C)))) ≫
            Rg'.map (g'_star.map (ψ₂₁.app (Rf.obj (Rg.obj C))))) ≫
          Rf'.map (Rg'.map (ψ₃₂.app (f_star.obj (Rf.obj (Rg.obj C))) ≫
            j₃_star.map (g_star.map (adjF.counit.app (Rg.obj C))))) ≫
          Rf'.map (Rg'.map (j₃_star.map (adjG.counit.app C))) := by
          simp only [j₃_star.map_comp, Rg'.map_comp, Rf'.map_comp, Category.assoc]
    _ = adjF'.unit.app (j₁_star.obj (Rf.obj (Rg.obj C))) ≫
          Rf'.map (ψ₂₁.app (Rf.obj (Rg.obj C))) ≫
          Rf'.map (adjG'.unit.app (j₂_star.obj (f_star.obj (Rf.obj (Rg.obj C)))) ≫
            Rg'.map (g'_star.map (j₂_star.map (adjF.counit.app (Rg.obj C))))) ≫
          Rf'.map (Rg'.map (ψ₃₂.app (Rg.obj C))) ≫
          Rf'.map (Rg'.map (j₃_star.map (adjG.counit.app C))) := by
          rw [← h1, ← h3]; simp only [Rg'.map_comp, Rf'.map_comp, Category.assoc]
    _ = (adjF'.unit.app (j₁_star.obj (Rf.obj (Rg.obj C))) ≫
          Rf'.map (ψ₂₁.app (Rf.obj (Rg.obj C))) ≫
          Rf'.map (j₂_star.map (adjF.counit.app (Rg.obj C)))) ≫
          Rf'.map (adjG'.unit.app (j₂_star.obj (Rg.obj C)) ≫
            Rg'.map (ψ₃₂.app (Rg.obj C)) ≫ Rg'.map (j₃_star.map (adjG.counit.app C))) := by
          rw [← h2]; simp only [Rf'.map_comp, Category.assoc]

private theorem part2b_iso_pasting {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type}
    [Category X₁] [Category Y₁] [Category X₂] [Category Y₂] [Category X₃] [Category Y₃]
    {j₁_shriek : X₁ ⥤ Y₁} {j₁_star : Y₁ ⥤ X₁} (adj₁ : j₁_shriek ⊣ j₁_star)
    {j₂_shriek : X₂ ⥤ Y₂} {j₂_star : Y₂ ⥤ X₂} (adj₂ : j₂_shriek ⊣ j₂_star)
    {j₃_shriek : X₃ ⥤ Y₃} {j₃_star : Y₃ ⥤ X₃} (adj₃ : j₃_shriek ⊣ j₃_star)
    {f_star : Y₁ ⥤ Y₂} {Rf : Y₂ ⥤ Y₁} (adjF : f_star ⊣ Rf)
    {f'_star : X₁ ⥤ X₂} {Rf' : X₂ ⥤ X₁} (adjF' : f'_star ⊣ Rf')
    {g_star : Y₂ ⥤ Y₃} {Rg : Y₃ ⥤ Y₂} (adjG : g_star ⊣ Rg)
    {g'_star : X₂ ⥤ X₃} {Rg' : X₃ ⥤ X₂} (adjG' : g'_star ⊣ Rg')
    (ψ₂₁ : j₁_star ⋙ f'_star ⟶ f_star ⋙ j₂_star)
    (ψ₃₂ : j₂_star ⋙ g'_star ⟶ g_star ⋙ j₃_star)
    (ρ₂₁ : Rf ⋙ j₁_star ≅ j₂_star ⋙ Rf')
    (ρ₃₂ : Rg ⋙ j₂_star ≅ j₃_star ⋙ Rg')
    (ρ₃₁ : (Rg ⋙ Rf) ⋙ j₁_star ≅ j₃_star ⋙ (Rg' ⋙ Rf'))
    (h₂₁ : ρ₂₁.hom = restrictionMate adjF adjF' ψ₂₁)
    (h₃₂ : ρ₃₂.hom = restrictionMate adjG adjG' ψ₃₂)
    (h₃₁ : ρ₃₁.hom = restrictionMate (adjF.comp adjG) (adjF'.comp adjG') (pastePsi ψ₂₁ ψ₃₂))
    (A : X₃) :
    (baseChangeTheta adj₁ adj₃ ρ₃₁.inv).app A =
      (baseChangeTheta adj₁ adj₂ ρ₂₁.inv).app (Rg'.obj A) ≫
      Rf.map ((baseChangeTheta adj₂ adj₃ ρ₃₂.inv).app A) := by
  have hinv_eq : ρ₃₁.inv = pasteSigma (Iso.refl (Rg ⋙ Rf)) (Iso.refl (Rg' ⋙ Rf')) ρ₂₁.inv ρ₃₂.inv := by
    ext C
    have hcomp : ρ₃₁.hom.app C = ρ₂₁.hom.app (Rg.obj C) ≫ Rf'.map (ρ₃₂.hom.app C) := by
      rw [h₃₁, h₂₁, h₃₂]
      exact part2a_restriction_pasting adjF adjF' adjG adjG' ψ₂₁ ψ₃₂ C
    have hinv21 : ρ₂₁.inv.app (Rg.obj C) ≫ ρ₂₁.hom.app (Rg.obj C) = 𝟙 (Rf'.obj (j₂_star.obj (Rg.obj C))) :=
      ρ₂₁.inv_hom_id_app (Rg.obj C)
    have hinv32 : ρ₃₂.inv.app C ≫ ρ₃₂.hom.app C = 𝟙 (Rg'.obj (j₃_star.obj C)) :=
      ρ₃₂.inv_hom_id_app C
    have hhom31 : ρ₃₁.hom.app C ≫ ρ₃₁.inv.app C = 𝟙 (j₁_star.obj (Rf.obj (Rg.obj C))) :=
      ρ₃₁.hom_inv_id_app C
    have hright : (Rf'.map (ρ₃₂.inv.app C) ≫ ρ₂₁.inv.app (Rg.obj C)) ≫ ρ₃₁.hom.app C =
        𝟙 (Rf'.obj (Rg'.obj (j₃_star.obj C))) := by
      rw [hcomp]
      calc (Rf'.map (ρ₃₂.inv.app C) ≫ ρ₂₁.inv.app (Rg.obj C)) ≫
            (ρ₂₁.hom.app (Rg.obj C) ≫ Rf'.map (ρ₃₂.hom.app C))
          = Rf'.map (ρ₃₂.inv.app C) ≫ (ρ₂₁.inv.app (Rg.obj C) ≫ ρ₂₁.hom.app (Rg.obj C)) ≫
              Rf'.map (ρ₃₂.hom.app C) := by simp only [Category.assoc]
        _ = Rf'.map (ρ₃₂.inv.app C ≫ ρ₃₂.hom.app C) := by
              rw [hinv21, Rf'.map_comp]
              exact congrArg (Rf'.map (ρ₃₂.inv.app C) ≫ ·) (Category.id_comp _)
        _ = 𝟙 (Rf'.obj (Rg'.obj (j₃_star.obj C))) := by
              rw [hinv32]; exact Rf'.map_id _
    have hcancel : ρ₃₁.inv.app C = Rf'.map (ρ₃₂.inv.app C) ≫ ρ₂₁.inv.app (Rg.obj C) := by
      calc ρ₃₁.inv.app C
          = 𝟙 (Rf'.obj (Rg'.obj (j₃_star.obj C))) ≫ ρ₃₁.inv.app C := (Category.id_comp _).symm
        _ = ((Rf'.map (ρ₃₂.inv.app C) ≫ ρ₂₁.inv.app (Rg.obj C)) ≫ ρ₃₁.hom.app C) ≫ ρ₃₁.inv.app C := by
            rw [hright]
        _ = (Rf'.map (ρ₃₂.inv.app C) ≫ ρ₂₁.inv.app (Rg.obj C)) ≫ (ρ₃₁.hom.app C ≫ ρ₃₁.inv.app C) := by
            simp only [Category.assoc]
        _ = Rf'.map (ρ₃₂.inv.app C) ≫ ρ₂₁.inv.app (Rg.obj C) := by
            rw [hhom31]; exact Category.comp_id _
    dsimp only [pasteSigma, Iso.refl, Functor.comp_obj]
    simp only [NatTrans.id_app, Functor.comp_obj, Functor.map_id, Category.id_comp, Category.comp_id]
    exact hcancel
  rw [hinv_eq]
  have hp := part1_pasting adj₁ adj₂ adj₃ (Iso.refl (Rg ⋙ Rf)) (Iso.refl (Rg' ⋙ Rf')) ρ₂₁.inv ρ₃₂.inv A
  simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Functor.comp_obj, Functor.map_id,
      Category.id_comp, Category.comp_id] at hp
  exact hp

/-! ### Section 3: Part 3 — Adjunct Uniqueness and Identity Law -/

private theorem part3a_adjunct_unique {X₁ Y₁ X₂ Y₂ : Type}
    [Category X₁] [Category Y₁] [Category X₂] [Category Y₂]
    {j₁_shriek : X₁ ⥤ Y₁} {j₁_star : Y₁ ⥤ X₁} (adj₁ : j₁_shriek ⊣ j₁_star)
    {j₂_shriek : X₂ ⥤ Y₂} {j₂_star : Y₂ ⥤ X₂} (adj₂ : j₂_shriek ⊣ j₂_star)
    {Rf : Y₂ ⥤ Y₁} {Rf' : X₂ ⥤ X₁}
    (σ : j₂_star ⋙ Rf' ⟶ Rf ⋙ j₁_star)
    (θ : Rf' ⋙ j₁_shriek ⟶ j₂_shriek ⋙ Rf) :
    (∀ A : X₂,
      adj₁.unit.app (Rf'.obj A) ≫ j₁_star.map (θ.app A) =
        Rf'.map (adj₂.unit.app A) ≫ σ.app (j₂_shriek.obj A)) ↔
    θ = baseChangeTheta adj₁ adj₂ σ := by
  constructor
  · intro h
    ext A
    have hA := h A
    dsimp only [baseChangeTheta, Functor.comp_obj]
    have hnat : j₁_shriek.map (j₁_star.map (θ.app A)) ≫ adj₁.counit.app (Rf.obj (j₂_shriek.obj A)) =
        adj₁.counit.app (j₁_shriek.obj (Rf'.obj A)) ≫ θ.app A :=
      adj₁.counit.naturality (θ.app A)
    have htri : j₁_shriek.map (adj₁.unit.app (Rf'.obj A)) ≫
        adj₁.counit.app (j₁_shriek.obj (Rf'.obj A)) = 𝟙 (j₁_shriek.obj (Rf'.obj A)) := by
      simpa only [Functor.id_obj] using adj₁.left_triangle_components (Rf'.obj A)
    calc θ.app A
        = 𝟙 (j₁_shriek.obj (Rf'.obj A)) ≫ θ.app A := (Category.id_comp _).symm
      _ = (j₁_shriek.map (adj₁.unit.app (Rf'.obj A)) ≫
            adj₁.counit.app (j₁_shriek.obj (Rf'.obj A))) ≫ θ.app A := by rw [htri]
      _ = j₁_shriek.map (adj₁.unit.app (Rf'.obj A)) ≫
            (adj₁.counit.app (j₁_shriek.obj (Rf'.obj A)) ≫ θ.app A) := Category.assoc _ _ _
      _ = j₁_shriek.map (adj₁.unit.app (Rf'.obj A) ≫ j₁_star.map (θ.app A)) ≫
            adj₁.counit.app (Rf.obj (j₂_shriek.obj A)) := by
            rw [← hnat, ← Category.assoc, ← j₁_shriek.map_comp]
      _ = j₁_shriek.map (Rf'.map (adj₂.unit.app A)) ≫
            j₁_shriek.map (σ.app (j₂_shriek.obj A)) ≫
            adj₁.counit.app (Rf.obj (j₂_shriek.obj A)) := by
            rw [hA, j₁_shriek.map_comp, Category.assoc]
  · rintro rfl A
    exact baseChangeTheta_adjunct adj₁ adj₂ σ A

private theorem part3b_identity_law {X Y : Type} [Category X] [Category Y]
    {j_shriek : X ⥤ Y} {j_star : Y ⥤ X} (adj : j_shriek ⊣ j_star) (A : X) :
    (baseChangeTheta (Rf := 𝟭 Y) (Rf' := 𝟭 X) adj adj
      (j_star.rightUnitor.hom ≫ j_star.leftUnitor.inv)).app A = 𝟙 (j_shriek.obj A) := by
  dsimp only [baseChangeTheta]
  simp only [Functor.id_obj, Functor.id_map, NatTrans.comp_app, Functor.rightUnitor_hom_app,
      Functor.leftUnitor_inv_app, Category.comp_id]
  have hid : j_shriek.map (𝟙 (j_star.obj (j_shriek.obj A))) = 𝟙 (j_shriek.obj (j_star.obj (j_shriek.obj A))) :=
    j_shriek.map_id _
  rw [hid, show 𝟙 (j_shriek.obj (j_star.obj (j_shriek.obj A))) ≫ adj.counit.app (j_shriek.obj A) =
      adj.counit.app (j_shriek.obj A) from Category.id_comp _]
  exact adj.left_triangle_components A

end OMA.P_mo_325649

open OMA.S_mo_325649 in
theorem OMA.solution : type_of% @OMA.S_mo_325649.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X₁ Y₁ X₂ Y₂ X₃ Y₃ _ _ _ _ _ _ j₁_shriek j₁_star adj₁ j₂_shriek j₂_star adj₂
      j₃_shriek j₃_star adj₃ Rf Rf' Rg Rg' Rfg Rfg' μ μ' σ₂₁ σ₃₂ A
    exact OMA.P_mo_325649.part1_pasting adj₁ adj₂ adj₃ μ μ' σ₂₁ σ₃₂ A
  · intro X₁ Y₁ X₂ Y₂ X₃ Y₃ _ _ _ _ _ _ j₁_shriek j₁_star adj₁ j₂_shriek j₂_star adj₂
      j₃_shriek j₃_star adj₃ f_star Rf adjF f'_star Rf' adjF' g_star Rg adjG g'_star Rg' adjG'
      ψ₂₁ ψ₃₂
    exact ⟨OMA.P_mo_325649.part2a_restriction_pasting adjF adjF' adjG adjG' ψ₂₁ ψ₃₂,
           fun ρ₂₁ ρ₃₂ ρ₃₁ h₂₁ h₃₂ h₃₁ A =>
             OMA.P_mo_325649.part2b_iso_pasting adj₁ adj₂ adj₃ adjF adjF' adjG adjG' ψ₂₁ ψ₃₂
               ρ₂₁ ρ₃₂ ρ₃₁ h₂₁ h₃₂ h₃₁ A⟩
  · intro X₁ Y₁ X₂ Y₂ _ _ _ _ j₁_shriek j₁_star adj₁ j₂_shriek j₂_star adj₂ Rf Rf' σ θ
    exact OMA.P_mo_325649.part3a_adjunct_unique adj₁ adj₂ σ θ
  · intro X Y _ _ j_shriek j_star adj A
    exact OMA.P_mo_325649.part3b_identity_law adj A
