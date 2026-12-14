import OMAStatements.S_mo_335510

-- Problem: Saturation of a class of morphisms under a functor (MathOverflow 335510)
-- Upstream: statements/mo-335510.lean (declaration OMA.S_mo_335510.main)
-- Credit: @yhay81

open CategoryTheory OMA.S_mo_335510 in
theorem OMA.solution : type_of% @OMA.S_mo_335510.main := by
  intro C D _ _ L
  have hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      IsIso (L.map f) → IsIso (L.map g) → IsIso (L.map (f ≫ g)) := by
    intro X Y Z f g hf hg
    rw [L.map_comp]
    infer_instance
  have h23_right : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      IsIso (L.map (f ≫ g)) → IsIso (L.map f) → IsIso (L.map g) := by
    intro X Y Z f g hfg hf
    have heq : L.map g = inv (L.map f) ≫ L.map (f ≫ g) := by
      rw [L.map_comp, IsIso.inv_hom_id_assoc]
    rw [heq]
    infer_instance
  have h23_left : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      IsIso (L.map (f ≫ g)) → IsIso (L.map g) → IsIso (L.map f) := by
    intro X Y Z f g hfg hg
    have heq : L.map f = L.map (f ≫ g) ≫ inv (L.map g) := by
      rw [L.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [heq]
    infer_instance
  refine ⟨fun f hf => inferInstance, hcomp, h23_right, h23_left, ?_⟩
  intro W X Y Z f g h hfg hgh
  have hl : (inv (L.map (f ≫ g)) ≫ L.map f) ≫ L.map g = 𝟙 (L.obj Y) := by
    rw [Category.assoc, ← L.map_comp, IsIso.inv_hom_id]
  have hr : L.map g ≫ (L.map h ≫ inv (L.map (g ≫ h))) = 𝟙 (L.obj X) := by
    rw [← Category.assoc, ← L.map_comp, IsIso.hom_inv_id]
  have hlr : inv (L.map (f ≫ g)) ≫ L.map f = L.map h ≫ inv (L.map (g ≫ h)) := by
    calc inv (L.map (f ≫ g)) ≫ L.map f
        = (inv (L.map (f ≫ g)) ≫ L.map f) ≫ 𝟙 (L.obj X) := (Category.comp_id _).symm
      _ = (inv (L.map (f ≫ g)) ≫ L.map f) ≫ (L.map g ≫ (L.map h ≫ inv (L.map (g ≫ h)))) := by
          rw [hr]
      _ = ((inv (L.map (f ≫ g)) ≫ L.map f) ≫ L.map g) ≫ (L.map h ≫ inv (L.map (g ≫ h))) := by
          simp only [Category.assoc]
      _ = L.map h ≫ inv (L.map (g ≫ h)) := by
          rw [hl, Category.id_comp]
  have hg : IsIso (L.map g) :=
    ⟨⟨inv (L.map (f ≫ g)) ≫ L.map f, by rw [hlr, hr], hl⟩⟩
  have hf : IsIso (L.map f) := h23_left f g hfg hg
  have hh : IsIso (L.map h) := h23_right g h hgh hg
  have hfgh : IsIso (L.map (f ≫ g ≫ h)) := hcomp f (g ≫ h) hf hgh
  exact ⟨hf, hg, hh, hfgh⟩
