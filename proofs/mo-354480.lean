import OMAStatements.S_mo_354480

open OMA.S_mo_354480

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_354480.main := by
  intro C _ D _ L R a Y
  have key : ∀ {X Z : C} (f : X ⟶ Z), a.homEquiv X (L.obj Z) (L.map f) = f ≫ a.unit.app Z := by
    intro X Z f
    rw [Adjunction.homEquiv_unit, Adjunction.unit_naturality]
  have cond : ∀ {X : C} (g : L.obj X ⟶ L.obj Y),
      (g ≫ L.map (a.unit.app Y) = L.map (a.unit.app X) ≫ L.map (R.map g) ↔
        a.homEquiv _ _ g ≫ a.unit.app (R.obj (L.obj Y)) =
          a.homEquiv _ _ g ≫ R.map (L.map (a.unit.app Y))) := by
    intro X g
    have e1 : a.homEquiv X (L.obj (R.obj (L.obj Y))) (g ≫ L.map (a.unit.app Y)) =
        a.homEquiv X (L.obj Y) g ≫ R.map (L.map (a.unit.app Y)) :=
      Adjunction.homEquiv_naturality_right _ _ _
    have e2 : a.homEquiv X (L.obj (R.obj (L.obj Y)))
        (L.map (a.unit.app X) ≫ L.map (R.map g)) =
        a.homEquiv X (L.obj Y) g ≫ a.unit.app (R.obj (L.obj Y)) := by
      rw [← L.map_comp, key, Adjunction.homEquiv_unit]
    constructor
    · intro h
      rw [← e1, ← e2, h]
    · intro h
      apply (a.homEquiv X (L.obj (R.obj (L.obj Y)))).injective
      rw [e1, e2]
      exact h.symm
  constructor
  · rintro ⟨hl⟩ X g hg
    have hc := (cond g).1 hg
    obtain ⟨l, hlk'⟩ : {l : X ⟶ Y // l ≫ a.unit.app Y = a.homEquiv _ _ g} :=
      Fork.IsLimit.lift' hl (a.homEquiv _ _ g) hc
    refine ⟨l, ?_, ?_⟩
    · apply (a.homEquiv _ _).injective
      rw [key]
      exact hlk'
    · intro f hf
      apply Fork.IsLimit.hom_ext hl
      show f ≫ a.unit.app Y = l ≫ a.unit.app Y
      rw [hlk', ← hf, key]
  · intro H
    refine ⟨Fork.IsLimit.mk' _ fun s => ?_⟩
    have hs : s.ι ≫ a.unit.app (R.obj (L.obj Y)) = s.ι ≫ R.map (L.map (a.unit.app Y)) :=
      s.condition
    have hgs : a.homEquiv _ _ ((a.homEquiv _ _).symm s.ι) = s.ι := by simp
    have hc := (cond ((a.homEquiv _ _).symm s.ι)).2 (by rw [hgs]; exact hs)
    have hE := H s.pt _ hc
    have hf := hE.exists.choose_spec
    refine ⟨hE.exists.choose, ?_, ?_⟩
    · show hE.exists.choose ≫ a.unit.app Y = s.ι
      rw [← key, hf, hgs]
    · intro m hm
      apply hE.unique _ hf
      apply (a.homEquiv _ _).injective
      rw [hgs]
      exact (key (Z := Y) m).trans hm
