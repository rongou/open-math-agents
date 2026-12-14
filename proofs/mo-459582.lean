import OMAStatements.S_mo_459582

open CategoryTheory CategoryTheory.Limits OMA.S_mo_459582

theorem OMA.solution : type_of% @OMA.S_mo_459582.main := by
  intro T _ _ _ X Y f
  constructor
  · constructor
    · intro hepi
      let Z : FreydObj T := ⟨X.tgt ⊞ Y.src, Y.tgt, biprod.desc f.v Y.hom⟩
      let g₁ : FreydRep Y Z := ⟨biprod.inr, 𝟙 Y.tgt, by simp [Z]⟩
      let g₂ : FreydRep Y Z := ⟨0, 0, by simp [Z]⟩
      have hcomp : FreydRel (f.comp g₁) (f.comp g₂) := by
        refine ⟨biprod.inl, ?_⟩
        simp [FreydRep.comp, g₁, g₂, Z]
      obtain ⟨k, hk⟩ := hepi Z g₁ g₂ hcomp
      refine ⟨k ≫ biprod.fst, k ≫ biprod.snd, ?_⟩
      have hk' : 𝟙 Y.tgt = k ≫ biprod.desc f.v Y.hom := by
        simpa [g₁, g₂, Z] using hk
      rw [hk']
      have hdesc : biprod.desc f.v Y.hom = biprod.fst ≫ f.v + biprod.snd ≫ Y.hom := by
        apply biprod.hom_ext' <;> simp
      rw [hdesc, Preadditive.comp_add, Category.assoc, Category.assoc]
    · rintro ⟨s, t, hst⟩ Z g₁ g₂ ⟨h, hh⟩
      dsimp [FreydRep.comp] at hh
      refine ⟨s ≫ h + t ≫ (g₁.u - g₂.u), ?_⟩
      calc g₁.v - g₂.v
          = 𝟙 Y.tgt ≫ (g₁.v - g₂.v) := (Category.id_comp _).symm
        _ = (s ≫ f.v + t ≫ Y.hom) ≫ (g₁.v - g₂.v) := by rw [hst]
        _ = s ≫ (f.v ≫ g₁.v - f.v ≫ g₂.v) + t ≫ (Y.hom ≫ g₁.v - Y.hom ≫ g₂.v) := by
            simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.assoc]
            abel
        _ = s ≫ (h ≫ Z.hom) + t ≫ (g₁.u ≫ Z.hom - g₂.u ≫ Z.hom) := by
            rw [hh, g₁.comm, g₂.comm]
        _ = (s ≫ h + t ≫ (g₁.u - g₂.u)) ≫ Z.hom := by
            simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc]
  · constructor
    · intro hmono W x ⟨y, hy⟩
      let Z : FreydObj T := ⟨W, W, 0⟩
      let g₁ : FreydRep Z X := ⟨0, x, by simp [Z]⟩
      let g₂ : FreydRep Z X := ⟨0, 0, by simp [Z]⟩
      have hcomp : FreydRel (g₁.comp f) (g₂.comp f) := by
        refine ⟨y, ?_⟩
        simpa [FreydRep.comp, g₁, g₂, Z] using hy
      obtain ⟨z, hz⟩ := hmono Z g₁ g₂ hcomp
      refine ⟨z, ?_⟩
      simpa [g₁, g₂, Z] using hz
    · intro hcond Z g₁ g₂ ⟨h, hh⟩
      have h1 : (g₁.v - g₂.v) ≫ f.v = h ≫ Y.hom := by
        simpa [FreydRep.comp, Preadditive.sub_comp] using hh
      exact hcond Z.tgt (g₁.v - g₂.v) ⟨h, h1⟩
