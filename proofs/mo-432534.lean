import OMAStatements.S_mo_432534
import Mathlib.CategoryTheory.Comma.Over.Basic

open CategoryTheory

private lemma comma_eq_of_left_eq {C : Type} [SmallCategory C] {d : C}
    {X Y : Over d} (hl : X.left = Y.left)
    (hh : X.hom = eqToHom hl ≫ Y.hom) : X = Y := by
  cases X with
  | mk xl xr xh =>
    cases Y with
    | mk yl yr yh =>
      change xl = yl at hl
      change xh = eqToHom hl ≫ yh at hh
      subst hl
      have hunit : xr = yr := Subsingleton.elim _ _
      subst hunit
      simp only [eqToHom_refl, Category.id_comp] at hh
      subst hh
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_432534.main := by
  intro C _ c d
  constructor
  · intro f g hfg
    have hobj : Over.mk (𝟙 c ≫ f) = Over.mk (𝟙 c ≫ g) :=
      congrArg (fun p => p.1.obj (Over.mk (𝟙 c))) hfg
    rw [Category.id_comp, Category.id_comp] at hobj
    injection hobj
  · rintro ⟨H, hH⟩
    have hobj : ∀ X : Over c, (H.obj X).left = X.left := fun X =>
      congrArg (fun F : Over c ⥤ C => F.obj X) hH
    have hmap : ∀ {X Y : Over c} (u : X ⟶ Y),
        (H.map u).left = eqToHom (hobj X) ≫ u.left ≫ eqToHom (hobj Y).symm := by
      intro X Y u
      have h := Functor.congr_hom hH u
      simpa [Functor.comp_map, Over.forget_map, Category.assoc] using h
    let t : Over c := Over.mk (𝟙 c)
    let f : c ⟶ d := eqToHom (hobj t).symm ≫ (H.obj t).hom
    refine ⟨f, Subtype.ext ?_⟩
    have hObjEq : ∀ X : Over c, (Over.map f).obj X = H.obj X := by
      intro X
      symm
      refine comma_eq_of_left_eq (hobj X) ?_
      let p : X ⟶ t := Over.homMk X.hom (by simp [t])
      have hw : (H.map p).left ≫ (H.obj t).hom = (H.obj X).hom := Over.w (H.map p)
      rw [← hw, hmap p]
      simp [p, f, Over.map, Category.assoc]
    refine Functor.ext hObjEq ?_
    intro X Y u
    ext
    have h1 := hmap u
    have heq1 : (eqToHom (hObjEq X)).left = eqToHom (hobj X).symm :=
      eqToHom_map (Over.forget d) (hObjEq X)
    have heq2 : (eqToHom (hObjEq Y).symm).left = eqToHom (hobj Y) :=
      eqToHom_map (Over.forget d) (hObjEq Y).symm
    simp only [Over.comp_left, h1, heq1, heq2,
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id, Category.id_comp]
    rfl
