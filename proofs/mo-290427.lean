import OMAStatements.S_mo_290427

open CategoryTheory Opposite OMA.S_mo_290427

namespace OMA.S_mo_290427_Proof

private lemma composableArrows0_ext {C : Type} [SmallCategory C]
    {x y : ComposableArrows C 0} (h0 : x.obj ⟨0, by omega⟩ = y.obj ⟨0, by omega⟩) :
    x = y := by
  refine CategoryTheory.Functor.ext (fun i => by fin_cases i; exact h0) (fun i j f => ?_)
  fin_cases i; fin_cases j
  have hf : f = 𝟙 _ := Subsingleton.elim _ _
  subst hf
  simp

private lemma composableArrows1_ext {C : Type} [SmallCategory C]
    {x y : ComposableArrows C 1}
    (h0 : x.obj ⟨0, by omega⟩ = y.obj ⟨0, by omega⟩)
    (h1 : x.obj ⟨1, by omega⟩ = y.obj ⟨1, by omega⟩)
    (hmap : x.map (homOfLE (by decide : (⟨0, by omega⟩ : Fin 2) ≤ ⟨1, by omega⟩)) =
      eqToHom h0 ≫ y.map (homOfLE (by decide : (⟨0, by omega⟩ : Fin 2) ≤ ⟨1, by omega⟩)) ≫ eqToHom h1.symm) :
    x = y := by
  refine CategoryTheory.Functor.ext (fun i => by fin_cases i; exact h0; exact h1) (fun i j f => ?_)
  fin_cases i <;> fin_cases j
  · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
  · have hf : f = homOfLE (by decide : (⟨0, by omega⟩ : Fin 2) ≤ ⟨1, by omega⟩) := Subsingleton.elim _ _
    subst hf; exact hmap
  · exact absurd (leOfHom f) (by decide)
  · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp

private def edgeToHom {C : Type} [SmallCategory C] {x y : SSetQuiver (nerve C)}
    (e : x ⟶ y) : x.obj ⟨0, by omega⟩ ⟶ y.obj ⟨0, by omega⟩ :=
  eqToHom (congrArg (fun a : ComposableArrows C 0 => a.obj ⟨0, by omega⟩) e.2.1.symm) ≫
    e.1.map (homOfLE (by decide : (⟨0, by omega⟩ : Fin 2) ≤ ⟨1, by omega⟩)) ≫
    eqToHom (congrArg (fun a : ComposableArrows C 0 => a.obj ⟨0, by omega⟩) e.2.2)

private def pathsToCat {C : Type} [SmallCategory C] :
    Paths (SSetQuiver (nerve C)) ⥤ C :=
  Paths.lift
    { obj := fun x => x.obj ⟨0, by omega⟩
      map := fun e => edgeToHom e }

private lemma pathsToCat_toPath {C : Type} [SmallCategory C] {x y : SSetQuiver (nerve C)}
    (e : x ⟶ y) :
    (pathsToCat (C := C)).map (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e) = edgeToHom e := by
  simp [pathsToCat, Paths.lift, Quiver.Hom.toPath]

private lemma pathsToCat_respects {C : Type} [SmallCategory C] :
    ∀ {x y : Paths (SSetQuiver (nerve C))} {f g : x ⟶ y},
      SSetHomRel (nerve C) f g →
      (pathsToCat (C := C)).map f = (pathsToCat (C := C)).map g := by
  intro x y f g h
  cases h with
  | deg x =>
    rw [pathsToCat_toPath, CategoryTheory.Functor.map_id]
    change eqToHom _ ≫ x.map (homOfLE (by decide : (⟨0, by omega⟩ : Fin 1) ≤ ⟨0, by omega⟩)) ≫ eqToHom _ = 𝟙 _
    have hf : homOfLE (by decide : (⟨0, by omega⟩ : Fin 1) ≤ ⟨0, by omega⟩) = 𝟙 _ := Subsingleton.elim _ _
    have hmap : x.map (𝟙 (⟨0, by omega⟩ : Fin 1)) = 𝟙 _ := x.map_id _
    rw [hf, hmap, Category.id_comp]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  | comp σ =>
    erw [CategoryTheory.Functor.map_comp, pathsToCat_toPath, pathsToCat_toPath, pathsToCat_toPath]
    simp only [edgeToHom]
    change (eqToHom rfl ≫ σ.map (homOfLE (by decide : (⟨0, by omega⟩ : Fin 3) ≤ ⟨1, by omega⟩)) ≫
      eqToHom rfl) ≫ eqToHom rfl ≫
      σ.map (homOfLE (by decide : (⟨1, by omega⟩ : Fin 3) ≤ ⟨2, by omega⟩)) ≫ eqToHom rfl =
      eqToHom rfl ≫ σ.map (homOfLE (by decide : (⟨0, by omega⟩ : Fin 3) ≤ ⟨2, by omega⟩)) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (σ.map_comp _ _).symm

private def F (C : Type) [SmallCategory C] :
    FundamentalCategory (nerve C) ⥤ C :=
  CategoryTheory.Quotient.lift (SSetHomRel (nerve C)) (pathsToCat (C := C))
    (fun _ _ _ _ h => pathsToCat_respects h)

private lemma q_map_toPath_heq {C : Type} [SmallCategory C]
    {a b a' b' : SSetQuiver (nerve C)} (e1 : a ⟶ b) (e2 : a' ⟶ b')
    (ha : a = a') (hb : b = b') (he : e1.1 = e2.1) :
    HEq
      ((CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e1))
      ((CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e2)) := by
  subst ha; subst hb
  rcases e1 with ⟨e1, h1⟩
  rcases e2 with ⟨e2, h2⟩
  dsimp at he
  subst he
  rfl

private lemma q_comp_toPath_heq {C : Type} [SmallCategory C]
    {a b c a' b' c' : SSetQuiver (nerve C)}
    (e1 : a ⟶ b) (e2 : b ⟶ c) (e1' : a' ⟶ b') (e2' : b' ⟶ c')
    (ha : a = a') (hb : b = b') (hc : c = c')
    (he1 : e1.1 = e1'.1) (he2 : e2.1 = e2'.1) :
    HEq
      ((CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e1) ≫
       (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e2))
      ((CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map
        (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e1' ≫ Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e2')) := by
  subst ha; subst hb; subst hc
  rcases e1 with ⟨e1, h1⟩; rcases e2 with ⟨e2, h2⟩
  rcases e1' with ⟨e1', h1'⟩; rcases e2' with ⟨e2', h2'⟩
  dsimp at he1 he2
  subst he1; subst he2
  exact heq_of_eq (CategoryTheory.Functor.map_comp _ _ _).symm

private def G (C : Type) [SmallCategory C] :
    C ⥤ FundamentalCategory (nerve C) where
  obj c := (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj (ComposableArrows.mk₀ c)
  map {c d} f :=
    (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map
      (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) ⟨ComposableArrows.mk₁ f,
        ⟨composableArrows0_ext rfl, composableArrows0_ext rfl⟩⟩)
  map_id c := by
    have hdeg := CategoryTheory.Quotient.sound (SSetHomRel (nerve C))
      (SSetHomRel.deg (X := nerve C) (ComposableArrows.mk₀ c))
    rw [CategoryTheory.Functor.map_id] at hdeg
    refine Eq.trans ?_ hdeg
    congr 2
    exact Subtype.ext (composableArrows1_ext rfl rfl (by
      change 𝟙 c = eqToHom rfl ≫ 𝟙 c ≫ eqToHom rfl
      simp))
  map_comp {c d e} f g := by
    have hcomp := CategoryTheory.Quotient.sound (SSetHomRel (nerve C))
      (SSetHomRel.comp (X := nerve C) (ComposableArrows.mk₂ f g))
    have hc : ComposableArrows.mk₀ c =
        (nerve C).map (SimplexCategory.δ 1).op ((nerve C).map (SimplexCategory.δ 1).op (ComposableArrows.mk₂ f g)) :=
      composableArrows0_ext rfl
    have hd : ComposableArrows.mk₀ d =
        (nerve C).map (SimplexCategory.δ 0).op ((nerve C).map (SimplexCategory.δ 2).op (ComposableArrows.mk₂ f g)) :=
      composableArrows0_ext rfl
    have he : ComposableArrows.mk₀ e =
        (nerve C).map (SimplexCategory.δ 0).op ((nerve C).map (SimplexCategory.δ 1).op (ComposableArrows.mk₂ f g)) :=
      composableArrows0_ext rfl
    have hfg : ComposableArrows.mk₁ (f ≫ g) = (nerve C).map (SimplexCategory.δ 1).op (ComposableArrows.mk₂ f g) :=
      composableArrows1_ext rfl rfl (by change f ≫ g = eqToHom rfl ≫ (f ≫ g) ≫ eqToHom rfl; simp)
    have hf : ComposableArrows.mk₁ f = (nerve C).map (SimplexCategory.δ 2).op (ComposableArrows.mk₂ f g) :=
      composableArrows1_ext rfl rfl (by change f = eqToHom rfl ≫ f ≫ eqToHom rfl; simp)
    have hg : ComposableArrows.mk₁ g = (nerve C).map (SimplexCategory.δ 0).op (ComposableArrows.mk₂ f g) :=
      composableArrows1_ext rfl rfl (by change g = eqToHom rfl ≫ g ≫ eqToHom rfl; simp)
    have h1 := q_map_toPath_heq (a := ComposableArrows.mk₀ c) (b := ComposableArrows.mk₀ e)
      ⟨ComposableArrows.mk₁ (f ≫ g), ⟨composableArrows0_ext rfl, composableArrows0_ext rfl⟩⟩
      ⟨(nerve C).map (SimplexCategory.δ 1).op (ComposableArrows.mk₂ f g), rfl, rfl⟩
      hc he hfg
    have h2 := q_comp_toPath_heq
      (a := ComposableArrows.mk₀ c) (b := ComposableArrows.mk₀ d) (c := ComposableArrows.mk₀ e)
      (a' := (nerve C).map (SimplexCategory.δ 1).op ((nerve C).map (SimplexCategory.δ 1).op (ComposableArrows.mk₂ f g)))
      (b' := (nerve C).map (SimplexCategory.δ 0).op ((nerve C).map (SimplexCategory.δ 2).op (ComposableArrows.mk₂ f g)))
      (c' := (nerve C).map (SimplexCategory.δ 0).op ((nerve C).map (SimplexCategory.δ 1).op (ComposableArrows.mk₂ f g)))
      ⟨ComposableArrows.mk₁ f, ⟨composableArrows0_ext rfl, composableArrows0_ext rfl⟩⟩
      ⟨ComposableArrows.mk₁ g, ⟨composableArrows0_ext rfl, composableArrows0_ext rfl⟩⟩
      ⟨(nerve C).map (SimplexCategory.δ 2).op (ComposableArrows.mk₂ f g), ⟨composableArrows0_ext rfl, rfl⟩⟩
      ⟨(nerve C).map (SimplexCategory.δ 0).op (ComposableArrows.mk₂ f g), ⟨composableArrows0_ext rfl, composableArrows0_ext rfl⟩⟩
      hc hd he hf hg
    exact eq_of_heq (h1.trans ((heq_of_eq hcomp.symm).trans h2.symm))

private lemma mk0_eq {C : Type} [SmallCategory C] (x : SSetQuiver (nerve C)) :
    ComposableArrows.mk₀ (x.obj ⟨0, by omega⟩) = x :=
  composableArrows0_ext rfl

private lemma eqToHom_comp_of_heq {D : Type} [Category D] {a b a' b' : D}
    {f : a ⟶ b} {g : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : HEq f g) :
    f ≫ eqToHom hb = eqToHom ha ≫ g := by
  subst ha; subst hb; cases eq_of_heq h; simp

private lemma unit_nat_path {C : Type} [SmallCategory C]
    {x y : SSetQuiver (nerve C)} (p : Quiver.Path x y) :
    (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map p ≫
      (eqToIso (by
        change (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj y =
          (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj (ComposableArrows.mk₀ (y.obj ⟨0, by omega⟩))
        rw [mk0_eq y])).hom =
    (eqToIso (by
      change (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj x =
        (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj (ComposableArrows.mk₀ (x.obj ⟨0, by omega⟩))
      rw [mk0_eq x])).hom ≫
      (G C).map ((F C).map ((CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map p)) := by
  induction p with
  | nil =>
    change (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (𝟙 (show Paths (SSetQuiver (nerve C)) from x)) ≫ _ =
      _ ≫ (G C).map ((F C).map ((CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (𝟙 (show Paths (SSetQuiver (nerve C)) from x))))
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  | cons p e ih =>
    rename_i z y'
    have h1 : (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (p.cons e) =
        (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map p ≫
        (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e) :=
      (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map_comp p (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e)
    have hmk1 : ComposableArrows.mk₁ (edgeToHom e) = e.1 :=
      composableArrows1_ext
        (congrArg (fun a : ComposableArrows C 0 => a.obj ⟨0, by omega⟩) e.2.1.symm)
        (congrArg (fun a : ComposableArrows C 0 => a.obj ⟨0, by omega⟩) e.2.2.symm)
        (by dsimp [ComposableArrows.mk₁, edgeToHom]; rfl)
    have hheq : HEq
        ((G C).map ((F C).map ((CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e))))
        ((CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e)) := by
      have hfe : (F C).map ((CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e)) =
          edgeToHom e := pathsToCat_toPath e
      rw [hfe]
      exact q_map_toPath_heq _ e (mk0_eq z) (mk0_eq y') hmk1
    have hstep :
        (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e) ≫
          (eqToIso (by
            change (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj y' =
              (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj (ComposableArrows.mk₀ (y'.obj ⟨0, by omega⟩))
            rw [mk0_eq y'])).hom =
        (eqToIso (by
          change (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj z =
            (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj (ComposableArrows.mk₀ (z.obj ⟨0, by omega⟩))
          rw [mk0_eq z])).hom ≫
          (G C).map ((F C).map ((CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).map (Quiver.Hom.toPath (V := SSetQuiver (nerve C)) e))) :=
      eqToHom_comp_of_heq
        (by
          change (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj z =
            (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj (ComposableArrows.mk₀ (z.obj ⟨0, by omega⟩))
          rw [mk0_eq z])
        (by
          change (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj y' =
            (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj (ComposableArrows.mk₀ (y'.obj ⟨0, by omega⟩))
          rw [mk0_eq y'])
        hheq.symm
    rw [h1, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Category.assoc, hstep, ← Category.assoc, ih, Category.assoc]

end OMA.S_mo_290427_Proof

open OMA.S_mo_290427_Proof

theorem OMA.solution : type_of% @OMA.S_mo_290427.main := by
  intro C _
  refine ⟨CategoryTheory.Equivalence.mk (F C) (G C) ?_ ?_⟩
  · refine NatIso.ofComponents (fun x => eqToIso ?_) ?_
    · cases x with
      | mk x =>
        change (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj x =
          (CategoryTheory.Quotient.functor (SSetHomRel (nerve C))).obj
            (ComposableArrows.mk₀ (x.obj ⟨0, by omega⟩))
        rw [mk0_eq x]
    · intro x y f
      cases x with | mk x =>
      cases y with | mk y =>
      rcases Quot.exists_rep f with ⟨p, rfl⟩
      exact unit_nat_path p
  · refine NatIso.ofComponents (fun c => Iso.refl c) ?_
    intro c d f
    have hfg : (F C).map ((G C).map f) = f := by
      refine (pathsToCat_toPath (C := C)
        (x := ComposableArrows.mk₀ c) (y := ComposableArrows.mk₀ d)
        ⟨ComposableArrows.mk₁ f, ⟨composableArrows0_ext rfl, composableArrows0_ext rfl⟩⟩).trans ?_
      change eqToHom rfl ≫ f ≫ eqToHom rfl = f
      simp
    change (F C).map ((G C).map f) ≫ 𝟙 d = 𝟙 c ≫ f
    rw [hfg]
    exact (Category.comp_id f).trans (Category.id_comp f).symm
