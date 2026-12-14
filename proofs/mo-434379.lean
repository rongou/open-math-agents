import OMAStatements.S_mo_434379

open OMA.S_mo_434379

namespace OMA.P_mo_434379

open CategoryTheory CategoryTheory.Limits

lemma pushout_of_split {T : Type*} [Category T] [Preadditive T] {A B C D : T}
    [HasBinaryBiproduct C B] (f' : A ⟶ C) (g' : A ⟶ B) (g : C ⟶ D) (f : B ⟶ D)
    (w : f' ≫ g = g' ≫ f) (ρ : C ⊞ B ⟶ A) (σ : D ⟶ C ⊞ B)
    (hepi : Epi (biprod.desc g (-f)))
    (htot : biprod.desc g (-f) ≫ σ + ρ ≫ biprod.lift f' g' = 𝟙 _) :
    IsPushout f' g' g f := by
  have key : ∀ {W : T} (a : C ⟶ W) (b : B ⟶ W), f' ≫ a = g' ≫ b →
      biprod.desc g (-f) ≫ σ ≫ biprod.desc a (-b) = biprod.desc a (-b) := by
    intro W a b hab
    have h0 : biprod.lift f' g' ≫ biprod.desc a (-b) = 0 := by
      rw [biprod.lift_desc, Preadditive.comp_neg, hab, add_neg_cancel]
    calc biprod.desc g (-f) ≫ σ ≫ biprod.desc a (-b)
        = (biprod.desc g (-f) ≫ σ + ρ ≫ biprod.lift f' g') ≫ biprod.desc a (-b) := by
          rw [Preadditive.add_comp, Category.assoc, Category.assoc, h0, comp_zero, add_zero]
      _ = biprod.desc a (-b) := by rw [htot, Category.id_comp]
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w
    (fun s => σ ≫ biprod.desc s.inl (-s.inr)) ?_ ?_ ?_⟩⟩
  · intro s
    have h1 := congrArg (fun x => biprod.inl ≫ x) (key s.inl s.inr s.condition)
    simpa using h1
  · intro s
    have h1 := congrArg (fun x => biprod.inr ≫ x) (key s.inl s.inr s.condition)
    simpa using h1
  · intro s m h1 h2
    rw [← cancel_epi (biprod.desc g (-f)), key s.inl s.inr s.condition]
    ext
    · simp [h1]
    · simp [h2]

lemma split_of_pushout {T : Type*} [Category T] [Preadditive T] {A B C D : T}
    [HasBinaryBiproduct C B] (f' : A ⟶ C) (g' : A ⟶ B) (g : C ⟶ D) (f : B ⟶ D)
    (h : IsPushout f' g' g f) (ρ : C ⊞ B ⟶ A) (hρ : biprod.lift f' g' ≫ ρ = 𝟙 A) :
    Epi (biprod.desc g (-f)) ∧
      ∃ σ : D ⟶ C ⊞ B, biprod.desc g (-f) ≫ σ + ρ ≫ biprod.lift f' g' = 𝟙 _ := by
  constructor
  · rw [Preadditive.epi_iff_cancel_zero]
    intro W x hx
    have h1 : g ≫ x = 0 := by simpa using congrArg (fun y => biprod.inl ≫ y) hx
    have h2 : f ≫ x = 0 := by simpa using congrArg (fun y => biprod.inr ≫ y) hx
    apply h.hom_ext
    · rw [h1, comp_zero]
    · rw [h2, comp_zero]
  · have hq : biprod.lift f' g' ≫ (𝟙 (C ⊞ B) - ρ ≫ biprod.lift f' g') = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hρ, Category.id_comp,
        sub_self]
    have hq' : f' ≫ biprod.inl ≫ (𝟙 (C ⊞ B) - ρ ≫ biprod.lift f' g')
        + g' ≫ biprod.inr ≫ (𝟙 (C ⊞ B) - ρ ≫ biprod.lift f' g') = 0 := by
      rw [← hq, biprod.lift_eq, Preadditive.add_comp, Category.assoc, Category.assoc]
    have hc : f' ≫ (biprod.inl ≫ (𝟙 (C ⊞ B) - ρ ≫ biprod.lift f' g'))
        = g' ≫ (-(biprod.inr ≫ (𝟙 (C ⊞ B) - ρ ≫ biprod.lift f' g'))) := by
      rw [Preadditive.comp_neg]
      exact eq_neg_of_add_eq_zero_left hq'
    refine ⟨h.desc _ _ hc, ?_⟩
    have hπσ : biprod.desc g (-f) ≫ h.desc _ _ hc = 𝟙 (C ⊞ B) - ρ ≫ biprod.lift f' g' := by
      apply biprod.hom_ext'
      · rw [biprod.inl_desc_assoc, h.inl_desc]
      · rw [biprod.inr_desc_assoc, Preadditive.neg_comp, h.inr_desc, neg_neg]
    rw [hπσ, sub_add_cancel]

end OMA.P_mo_434379

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated in
theorem OMA.solution : type_of% @OMA.S_mo_434379.main := by
  intro T _ _ _ _ _ _ _ A B C D f' g' g f w
  constructor
  · intro hT
    obtain ⟨e, he1, he2⟩ : ∃ e : (C ⊞ B) ≅ (A ⊞ D),
        biprod.lift f' g' ≫ e.hom = biprod.inl ∧ biprod.desc g (-f) = e.hom ≫ biprod.snd :=
      exists_iso_binaryBiproduct_of_distTriang _ hT rfl
    have hepi : Epi (biprod.desc g (-f)) := Triangle.epi₂ _ hT rfl
    have hι : biprod.lift f' g' = biprod.inl ≫ e.inv := by
      rw [← he1, Category.assoc, e.hom_inv_id, Category.comp_id]
    have htot : biprod.desc g (-f) ≫ (biprod.inr ≫ e.inv)
        + (e.hom ≫ biprod.fst) ≫ biprod.lift f' g' = 𝟙 _ := by
      calc biprod.desc g (-f) ≫ (biprod.inr ≫ e.inv)
            + (e.hom ≫ biprod.fst) ≫ biprod.lift f' g'
          = e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
            rw [he2, hι]
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
            exact add_comm _ _
        _ = 𝟙 _ := by rw [biprod.total, Category.id_comp, e.hom_inv_id]
    refine ⟨OMA.P_mo_434379.pushout_of_split f' g' g f w _ _ hepi htot,
      biprod.inl ≫ e.hom ≫ biprod.fst, biprod.inr ≫ e.hom ≫ biprod.fst, ?_⟩
    have h1 : biprod.lift f' g' ≫ e.hom ≫ biprod.fst = 𝟙 A := by
      rw [← Category.assoc, he1, biprod.inl_fst]
    rw [biprod.lift_eq, Preadditive.add_comp, Category.assoc, Category.assoc] at h1
    exact h1
  · rintro ⟨hpo, r, s, hrs⟩
    have hρ : biprod.lift f' g' ≫ biprod.desc r s = 𝟙 A := by
      rw [biprod.lift_desc]; exact hrs
    obtain ⟨hepi, σ, htot⟩ :=
      OMA.P_mo_434379.split_of_pushout f' g' g f hpo (biprod.desc r s) hρ
    have hπσ : biprod.desc g (-f) ≫ σ = 𝟙 _ - biprod.desc r s ≫ biprod.lift f' g' :=
      eq_sub_of_add_eq htot
    have hιπ : biprod.lift f' g' ≫ biprod.desc g (-f) = 0 := by
      rw [biprod.lift_desc, Preadditive.comp_neg, w, add_neg_cancel]
    have hσπ : σ ≫ biprod.desc g (-f) = 𝟙 D := by
      rw [← cancel_epi (biprod.desc g (-f)), ← Category.assoc, hπσ, Preadditive.sub_comp,
        Category.assoc, hιπ]
      simp
    have hσρ : σ ≫ biprod.desc r s = 0 := by
      rw [← cancel_epi (biprod.desc g (-f)), ← Category.assoc, hπσ, Preadditive.sub_comp,
        Category.assoc, hρ]
      simp
    have hinv : biprod.desc (biprod.lift f' g') σ
        ≫ biprod.lift (biprod.desc r s) (biprod.desc g (-f)) = 𝟙 (A ⊞ D) := by
      apply biprod.hom_ext'
      · rw [biprod.inl_desc_assoc, Category.comp_id]
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst, hρ, biprod.inl_fst]
        · rw [Category.assoc, biprod.lift_snd, hιπ, biprod.inl_snd]
      · rw [biprod.inr_desc_assoc, Category.comp_id]
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst, hσρ, biprod.inr_fst]
        · rw [Category.assoc, biprod.lift_snd, hσπ, biprod.inr_snd]
    have hhom : biprod.lift (biprod.desc r s) (biprod.desc g (-f))
        ≫ biprod.desc (biprod.lift f' g') σ = 𝟙 (C ⊞ B) := by
      rw [biprod.lift_desc, add_comm]; exact htot
    have h1 : biprod.lift f' g' ≫ biprod.lift (biprod.desc r s) (biprod.desc g (-f))
        = biprod.inl := by
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst, hρ, biprod.inl_fst]
      · rw [Category.assoc, biprod.lift_snd, hιπ, biprod.inl_snd]
    refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished A D) _ ?_
    refine Triangle.isoMk _ _ (Iso.refl _)
      (Iso.mk (biprod.lift (biprod.desc r s) (biprod.desc g (-f)))
        (biprod.desc (biprod.lift f' g') σ) hhom hinv) (Iso.refl _) ?_ ?_ ?_
    · show biprod.lift f' g' ≫ biprod.lift (biprod.desc r s) (biprod.desc g (-f))
        = 𝟙 A ≫ biprod.inl
      rw [h1, Category.id_comp]
    · show biprod.desc g (-f) ≫ 𝟙 D
        = biprod.lift (biprod.desc r s) (biprod.desc g (-f)) ≫ biprod.snd
      rw [biprod.lift_snd, Category.comp_id]
    · exact zero_comp.trans comp_zero.symm
