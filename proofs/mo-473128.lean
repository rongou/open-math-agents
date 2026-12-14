import OMAStatements.S_mo_473128
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

-- Problem: Simplicial right Kan extensions and Cartesian transformations (MathOverflow 473128)
-- Credit: @yhay81

open CategoryTheory

namespace OMA.P473128

open OMA.S_mo_473128

private abbrev termObj : AugmentedSimplexCategoryᵒᵖ :=
  Opposite.op WithInitial.star

private def isTerm : Limits.IsTerminal termObj :=
  WithInitial.starInitial.op

private def toTerm (x : AugmentedSimplexCategoryᵒᵖ) : x ⟶ termObj :=
  isTerm.from x

private lemma eq_termObj_of_hom_from_termObj {y : AugmentedSimplexCategoryᵒᵖ}
    (f : termObj ⟶ y) : y = termObj := by
  cases y with
  | op z =>
    cases z with
    | star => rfl
    | of s => exact PEmpty.elim f.unop

private lemma fin2_no_hom_1_0 (h : (1 : Fin 2) ⟶ (0 : Fin 2)) : False := by
  have hle : (1 : Fin 2) ≤ (0 : Fin 2) := leOfHom h
  omega

private lemma prod_hom_ext {p q : Fin 2 × AugmentedSimplexCategoryᵒᵖ}
    {f g : p ⟶ q} (h1 : f.1 = g.1) (h2 : f.2 = g.2) : f = g :=
  Prod.ext h1 h2

private lemma coneAt_π_app {C : Type*} [Category* C]
    (F : (Fin 2 × AugmentedSimplexCategoryᵒᵖ) ⥤ C)
    (p : Fin 2 × AugmentedSimplexCategoryᵒᵖ)
    (a : StructuredArrow p subDiag.ι) :
    ((Functor.RightExtension.mk F (𝟙 (subDiag.ι ⋙ F))).coneAt p).π.app a = F.map a.hom := by
  dsimp [Functor.RightExtension.coneAt, Functor.RightExtension.mk]
  exact Category.comp_id _

private def isLimit_of_mem {C : Type*} [Category* C]
    (F : (Fin 2 × AugmentedSimplexCategoryᵒᵖ) ⥤ C)
    (p : Fin 2 × AugmentedSimplexCategoryᵒᵖ) (hp : subDiag p) :
    (Functor.RightExtension.mk F (𝟙 (subDiag.ι ⋙ F))).IsPointwiseRightKanExtensionAt p := by
  let a0 : StructuredArrow p subDiag.ι :=
    StructuredArrow.mk (Y := (⟨p, hp⟩ : subDiag.FullSubcategory)) (𝟙 p)
  refine Limits.IsLimit.mk (fun s => s.π.app a0) ?_ ?_
  · intro s a
    let m : a0 ⟶ a := StructuredArrow.homMk (ObjectProperty.homMk a.hom) (by simp [a0])
    have hw := s.w m
    rw [coneAt_π_app]
    exact hw
  · intro s m hm
    let m' : s.pt ⟶ F.obj p := m
    have h0 : m' ≫ F.map (𝟙 p) = s.π.app a0 := by
      have := hm a0
      rw [coneAt_π_app] at this
      exact this
    rw [F.map_id, Category.comp_id] at h0
    exact h0

private lemma isPullback_toTerm_of_isLimit {C : Type*} [Category* C]
    (F : (Fin 2 × AugmentedSimplexCategoryᵒᵖ) ⥤ C)
    (x : AugmentedSimplexCategoryᵒᵖ)
    (hl : (Functor.RightExtension.mk F (𝟙 (subDiag.ι ⋙ F))).IsPointwiseRightKanExtensionAt
      ((0 : Fin 2), x)) :
    IsPullback
      (F.map ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x)))
      (F.map ((𝟙 (0 : Fin 2), toTerm x) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), termObj)))
      (F.map ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)))
      (F.map ((arrow01, 𝟙 termObj) : ((0 : Fin 2), termObj) ⟶ ((1 : Fin 2), termObj))) := by
  have hcomm :
      F.map ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x)) ≫
        F.map ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)) =
      F.map ((𝟙 (0 : Fin 2), toTerm x) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), termObj)) ≫
        F.map ((arrow01, 𝟙 termObj) : ((0 : Fin 2), termObj) ⟶ ((1 : Fin 2), termObj)) := by
    rw [← F.map_comp, ← F.map_comp]
    congr 1
  refine IsPullback.of_isLimit (c := Limits.PullbackCone.mk _ _ hcomm) ?_
  let a0 : StructuredArrow ((0 : Fin 2), x) subDiag.ι :=
    StructuredArrow.mk (Y := (⟨((0 : Fin 2), termObj), Or.inl ⟨rfl, rfl⟩⟩ : subDiag.FullSubcategory))
      ((𝟙 (0 : Fin 2), toTerm x) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), termObj))
  let b0 : StructuredArrow ((0 : Fin 2), x) subDiag.ι :=
    StructuredArrow.mk (Y := (⟨((1 : Fin 2), x), Or.inr rfl⟩ : subDiag.FullSubcategory))
      ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x))
  let mkApp :
      (s : Limits.PullbackCone
        (F.map ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)))
        (F.map ((arrow01, 𝟙 termObj) : ((0 : Fin 2), termObj) ⟶ ((1 : Fin 2), termObj)))) →
      (a : StructuredArrow ((0 : Fin 2), x) subDiag.ι) →
      s.pt ⟶ F.obj a.right.obj := fun s a =>
    match h1 : a.right.obj with
    | (0, y) =>
      have hy : y = termObj := by
        rcases a.right.property with ⟨_, hy⟩ | hbad
        · simpa [h1] using hy
        · exfalso; rw [h1] at hbad; simp at hbad
      s.snd ≫ F.map (eqToHom (by rw [hy]))
    | (1, y) =>
      let g : x ⟶ y := a.hom.2 ≫ eqToHom (congrArg Prod.snd h1)
      s.fst ≫ F.map ((𝟙 (1 : Fin 2), g) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), y))
  let mkCone : Limits.PullbackCone
        (F.map ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)))
        (F.map ((arrow01, 𝟙 termObj) : ((0 : Fin 2), termObj) ⟶ ((1 : Fin 2), termObj))) →
      Limits.Cone (StructuredArrow.proj ((0 : Fin 2), x) subDiag.ι ⋙ (subDiag.ι ⋙ F)) := fun s =>
    { pt := s.pt
      π :=
        { app := fun a => mkApp s a
          naturality := by
            intro a b f
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
              Functor.comp_map, StructuredArrow.proj_obj, StructuredArrow.proj_map,
              ObjectProperty.ι_obj, ObjectProperty.ι_map]
            change 𝟙 s.pt ≫ mkApp s b = mkApp s a ≫ F.map f.right.hom
            rw [Category.id_comp]
            rcases a with ⟨⟨⟩, ⟨⟨⟨a1, ha1lt⟩, a2⟩, ha⟩, ahom⟩
            rcases b with ⟨⟨⟩, ⟨⟨⟨b1, hb1lt⟩, b2⟩, hb⟩, bhom⟩
            match a1, ha1lt, b1, hb1lt with
            | 0, _, 0, _ =>
              have ha2 : a2 = termObj := by
                rcases ha with ⟨_, h⟩ | h
                · exact h
                · simp at h
              have hb2 : b2 = termObj := by
                rcases hb with ⟨_, h⟩ | h
                · exact h
                · simp at h
              subst ha2; subst hb2
              dsimp only [mkApp]
              rw [Category.assoc, ← F.map_comp]
              congr 2
            | 0, _, 1, _ =>
              have ha2 : a2 = termObj := by
                rcases ha with ⟨_, h⟩ | h
                · exact h
                · simp at h
              subst ha2
              have hb2 : b2 = termObj := eq_termObj_of_hom_from_termObj f.right.hom.2
              subst hb2
              dsimp only [mkApp]
              have hfin0 : (⟨0, by assumption⟩ : Fin 2) = 0 := rfl
              have hfin1 : (⟨1, by assumption⟩ : Fin 2) = 1 := rfl
              have hmap_id : F.map (eqToHom (by rfl : ((0 : Fin 2), termObj) = ((0 : Fin 2), termObj))) =
                  𝟙 (F.obj ((0 : Fin 2), termObj)) := by
                rw [eqToHom_refl, F.map_id]
              have hf : f.right.hom =
                  ((arrow01, 𝟙 termObj) : ((0 : Fin 2), termObj) ⟶ ((1 : Fin 2), termObj)) :=
                prod_hom_ext (Subsingleton.elim _ _) (isTerm.hom_ext _ _)
              have hbh : ((𝟙 (1 : Fin 2), bhom.2 ≫ eqToHom rfl) :
                    ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)) =
                  ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)) :=
                prod_hom_ext rfl (isTerm.hom_ext _ _)
              change s.fst ≫ F.map ((𝟙 (1 : Fin 2), bhom.2 ≫ eqToHom rfl) :
                    ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)) =
                (s.snd ≫ F.map (eqToHom (by rfl : ((0 : Fin 2), termObj) = ((0 : Fin 2), termObj)))) ≫
                  F.map f.right.hom
              rw [hmap_id, Category.comp_id, hf, hbh]
              exact s.condition
            | 1, _, 0, _ =>
              exact False.elim (fin2_no_hom_1_0 f.right.hom.1)
            | 1, _, 1, _ =>
              dsimp only [mkApp]
              rw [Category.assoc, ← F.map_comp]
              congr 2
              have hw2 : ahom.2 ≫ f.right.hom.2 = bhom.2 := congrArg Prod.snd f.w
              have heq2 : ((𝟙 (1 : Fin 2), ahom.2 ≫ eqToHom rfl) :
                    ((1 : Fin 2), x) ⟶ ((1 : Fin 2), a2)) ≫ f.right.hom =
                  ((𝟙 (1 : Fin 2), bhom.2 ≫ eqToHom rfl) :
                    ((1 : Fin 2), x) ⟶ ((1 : Fin 2), b2)) :=
                prod_hom_ext (Subsingleton.elim _ _) (by simpa using hw2)
              exact heq2.symm } }
  refine Limits.IsLimit.mk (fun s => hl.lift (mkCone s)) ?_ ?_
  · intro s j
    let l : s.pt ⟶ F.obj ((0 : Fin 2), x) := hl.lift (mkCone s)
    cases j with
    | none =>
      have hfac : l ≫ F.map ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x)) =
          Limits.PullbackCone.fst s := by
        have hf := hl.fac (mkCone s) b0
        rw [coneAt_π_app] at hf
        have hmb : (mkCone s).π.app b0 = Limits.PullbackCone.fst s := by
          dsimp [mkCone, mkApp, b0]
          rw [Category.id_comp]
          change Limits.PullbackCone.fst s ≫ F.map (𝟙 ((1 : Fin 2), x)) = Limits.PullbackCone.fst s
          rw [F.map_id, Category.comp_id]
        exact hf.trans hmb
      change l ≫ (F.map ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x)) ≫
            F.map ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj))) =
          s.π.app Limits.WalkingCospan.one
      rw [← Category.assoc, hfac]
      exact s.w Limits.WalkingCospan.Hom.inl
    | some j =>
      cases j with
      | left =>
        have hfac := hl.fac (mkCone s) b0
        rw [coneAt_π_app] at hfac
        have hmb : (mkCone s).π.app b0 = Limits.PullbackCone.fst s := by
          dsimp [mkCone, mkApp, b0]
          rw [Category.id_comp]
          change Limits.PullbackCone.fst s ≫ F.map (𝟙 ((1 : Fin 2), x)) = Limits.PullbackCone.fst s
          rw [F.map_id, Category.comp_id]
        exact hfac.trans hmb
      | right =>
        have hfac := hl.fac (mkCone s) a0
        rw [coneAt_π_app] at hfac
        have hma : (mkCone s).π.app a0 = Limits.PullbackCone.snd s := by
          dsimp [mkCone, mkApp, a0]
          change Limits.PullbackCone.snd s ≫ F.map (𝟙 ((0 : Fin 2), termObj)) =
            Limits.PullbackCone.snd s
          rw [F.map_id, Category.comp_id]
        exact hfac.trans hma
  · intro s m hm
    let m' : s.pt ⟶ F.obj ((0 : Fin 2), x) := m
    refine hl.uniq (mkCone s) m ?_
    intro a
    rw [coneAt_π_app]
    rcases a with ⟨⟨⟩, ⟨⟨⟨a1, ha1lt⟩, a2⟩, ha⟩, ahom⟩
    match a1, ha1lt with
    | 0, _ =>
      have ha2 : a2 = termObj := by
        rcases ha with ⟨_, h⟩ | h
        · exact h
        · simp at h
      subst ha2
      dsimp only [mkCone, mkApp]
      have hmr : m' ≫ F.map ((𝟙 (0 : Fin 2), toTerm x) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), termObj)) =
          Limits.PullbackCone.snd s := hm Limits.WalkingCospan.right
      have hah : ahom = ((𝟙 (0 : Fin 2), toTerm x) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), termObj)) :=
        prod_hom_ext (Subsingleton.elim _ _) (isTerm.hom_ext _ _)
      change m' ≫ F.map ahom = Limits.PullbackCone.snd s ≫ F.map (𝟙 ((0 : Fin 2), termObj))
      rw [hah, F.map_id, Category.comp_id]
      exact hmr
    | 1, _ =>
      dsimp only [mkCone, mkApp]
      have hml : m' ≫ F.map ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x)) =
          Limits.PullbackCone.fst s := hm Limits.WalkingCospan.left
      have hcomp : F.map ahom =
          F.map ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x)) ≫
            F.map ((𝟙 (1 : Fin 2), ahom.2 ≫ eqToHom rfl) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), a2)) := by
        rw [← F.map_comp]
        congr 1
        exact prod_hom_ext (Subsingleton.elim _ _) (by simp)
      change m' ≫ F.map ahom =
        Limits.PullbackCone.fst s ≫
          F.map ((𝟙 (1 : Fin 2), ahom.2 ≫ eqToHom rfl) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), a2))
      rw [hcomp, ← Category.assoc, hml]

private noncomputable def isLimit_of_isPullback_toTerm {C : Type*} [Category* C]
    (F : (Fin 2 × AugmentedSimplexCategoryᵒᵖ) ⥤ C)
    (x : AugmentedSimplexCategoryᵒᵖ)
    (hpb : IsPullback
      (F.map ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x)))
      (F.map ((𝟙 (0 : Fin 2), toTerm x) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), termObj)))
      (F.map ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)))
      (F.map ((arrow01, 𝟙 termObj) : ((0 : Fin 2), termObj) ⟶ ((1 : Fin 2), termObj)))) :
    (Functor.RightExtension.mk F (𝟙 (subDiag.ι ⋙ F))).IsPointwiseRightKanExtensionAt
      ((0 : Fin 2), x) := by
  let a0 : StructuredArrow ((0 : Fin 2), x) subDiag.ι :=
    StructuredArrow.mk (Y := (⟨((0 : Fin 2), termObj), Or.inl ⟨rfl, rfl⟩⟩ : subDiag.FullSubcategory))
      ((𝟙 (0 : Fin 2), toTerm x) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), termObj))
  let b0 : StructuredArrow ((0 : Fin 2), x) subDiag.ι :=
    StructuredArrow.mk (Y := (⟨((1 : Fin 2), x), Or.inr rfl⟩ : subDiag.FullSubcategory))
      ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x))
  let c0 : StructuredArrow ((0 : Fin 2), x) subDiag.ι :=
    StructuredArrow.mk (Y := (⟨((1 : Fin 2), termObj), Or.inr rfl⟩ : subDiag.FullSubcategory))
      ((arrow01, toTerm x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), termObj))
  let mab : b0 ⟶ c0 := StructuredArrow.homMk
    (ObjectProperty.homMk ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)))
    (prod_hom_ext (Subsingleton.elim _ _) (by simp [b0, c0]))
  let mac : a0 ⟶ c0 := StructuredArrow.homMk
    (ObjectProperty.homMk ((arrow01, 𝟙 termObj) : ((0 : Fin 2), termObj) ⟶ ((1 : Fin 2), termObj)))
    (prod_hom_ext (Subsingleton.elim _ _) (by simp [a0, c0]))
  have hcond : ∀ s : Limits.Cone (StructuredArrow.proj ((0 : Fin 2), x) subDiag.ι ⋙ (subDiag.ι ⋙ F)),
      s.π.app b0 ≫ F.map ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)) =
      s.π.app a0 ≫ F.map ((arrow01, 𝟙 termObj) : ((0 : Fin 2), termObj) ⟶ ((1 : Fin 2), termObj)) := by
    intro s
    have h1 : s.π.app b0 ≫
        F.map ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)) =
        s.π.app c0 := s.w mab
    have h2 : s.π.app a0 ≫
        F.map ((arrow01, 𝟙 termObj) : ((0 : Fin 2), termObj) ⟶ ((1 : Fin 2), termObj)) =
        s.π.app c0 := s.w mac
    rw [h1, h2]
  refine Limits.IsLimit.mk (fun s => hpb.lift (s.π.app b0) (s.π.app a0) (hcond s)) ?_ ?_
  · intro s a
    rw [coneAt_π_app]
    rcases a with ⟨⟨⟩, ⟨⟨⟨a1, ha1lt⟩, a2⟩, ha⟩, ahom⟩
    match a1, ha1lt with
    | 0, _ =>
      have ha2 : a2 = termObj := by
        rcases ha with ⟨_, h⟩ | h
        · exact h
        · simp at h
      subst ha2
      have hah : ahom = ((𝟙 (0 : Fin 2), toTerm x) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), termObj)) :=
        prod_hom_ext (Subsingleton.elim _ _) (isTerm.hom_ext _ _)
      subst hah
      exact hpb.lift_snd _ _ _
    | 1, _ =>
      let a' : StructuredArrow ((0 : Fin 2), x) subDiag.ι :=
        ⟨Discrete.mk PUnit.unit, ⟨((1 : Fin 2), a2), ha⟩, ahom⟩
      let mb : b0 ⟶ a' :=
        StructuredArrow.homMk
          (ObjectProperty.homMk ((𝟙 (1 : Fin 2), ahom.2) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), a2)))
          (prod_hom_ext (Subsingleton.elim _ _) (by simp [b0, a']))
      have hwb : (s.π.app b0 : s.pt ⟶ F.obj ((1 : Fin 2), x)) ≫
          F.map ((𝟙 (1 : Fin 2), ahom.2) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), a2)) =
          s.π.app a' := s.w mb
      have hcomp : F.map ahom =
          F.map ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x)) ≫
            F.map ((𝟙 (1 : Fin 2), ahom.2) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), a2)) := by
        rw [← F.map_comp]
        congr 1
        exact prod_hom_ext (Subsingleton.elim _ _) (by simp)
      let sb : s.pt ⟶ F.obj ((1 : Fin 2), x) := s.π.app b0
      let sa : s.pt ⟶ F.obj ((0 : Fin 2), termObj) := s.π.app a0
      have hcs : sb ≫ F.map ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)) =
          sa ≫ F.map ((arrow01, 𝟙 termObj) : ((0 : Fin 2), termObj) ⟶ ((1 : Fin 2), termObj)) :=
        hcond s
      change hpb.lift sb sa hcs ≫ F.map ahom = s.π.app a'
      rw [hcomp, ← Category.assoc, hpb.lift_fst]
      exact hwb
  · intro s m hm
    let m' : s.pt ⟶ F.obj ((0 : Fin 2), x) := m
    let sb : s.pt ⟶ F.obj ((1 : Fin 2), x) := s.π.app b0
    let sa : s.pt ⟶ F.obj ((0 : Fin 2), termObj) := s.π.app a0
    have hcs : sb ≫ F.map ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)) =
        sa ≫ F.map ((arrow01, 𝟙 termObj) : ((0 : Fin 2), termObj) ⟶ ((1 : Fin 2), termObj)) :=
      hcond s
    change m' = hpb.lift sb sa hcs
    refine hpb.hom_ext ?_ ?_
    · have hb : m' ≫ F.map ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x)) = sb := by
        have := hm b0
        rw [coneAt_π_app] at this
        exact this
      exact hb.trans (hpb.lift_fst sb sa hcs).symm
    · have ha : m' ≫ F.map ((𝟙 (0 : Fin 2), toTerm x) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), termObj)) = sa := by
        have := hm a0
        rw [coneAt_π_app] at this
        exact this
      exact ha.trans (hpb.lift_snd sb sa hcs).symm

end OMA.P473128

open OMA.S_mo_473128 OMA.P473128 in
theorem OMA.solution : type_of% @OMA.S_mo_473128.main := by
  intro C _ F
  constructor
  · rintro ⟨hkan⟩ x y f
    have hpb_x := isPullback_toTerm_of_isLimit F x (hkan ((0 : Fin 2), x))
    have hpb_y := isPullback_toTerm_of_isLimit F y (hkan ((0 : Fin 2), y))
    have hcomp_t : f ≫ toTerm y = toTerm x := isTerm.hom_ext _ _
    have htop : CommSq
        (F.map ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x)))
        (F.map ((𝟙 (0 : Fin 2), f) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), y)))
        (F.map ((𝟙 (1 : Fin 2), f) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), y)))
        (F.map ((arrow01, 𝟙 y) : ((0 : Fin 2), y) ⟶ ((1 : Fin 2), y))) := ⟨by
      rw [← F.map_comp, ← F.map_comp]
      congr 1
      exact prod_hom_ext (Subsingleton.elim _ _) (by simp)⟩
    have hpaste :
        IsPullback
          (F.map ((arrow01, 𝟙 x) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x)))
          (F.map ((𝟙 (0 : Fin 2), f) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), y)) ≫
            F.map ((𝟙 (0 : Fin 2), toTerm y) : ((0 : Fin 2), y) ⟶ ((0 : Fin 2), termObj)))
          (F.map ((𝟙 (1 : Fin 2), f) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), y)) ≫
            F.map ((𝟙 (1 : Fin 2), toTerm y) : ((1 : Fin 2), y) ⟶ ((1 : Fin 2), termObj)))
          (F.map ((arrow01, 𝟙 termObj) : ((0 : Fin 2), termObj) ⟶ ((1 : Fin 2), termObj))) := by
      have h0 : F.map ((𝟙 (0 : Fin 2), f) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), y)) ≫
          F.map ((𝟙 (0 : Fin 2), toTerm y) : ((0 : Fin 2), y) ⟶ ((0 : Fin 2), termObj)) =
          F.map ((𝟙 (0 : Fin 2), toTerm x) : ((0 : Fin 2), x) ⟶ ((0 : Fin 2), termObj)) := by
        rw [← F.map_comp]
        congr 1
      have h1 : F.map ((𝟙 (1 : Fin 2), f) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), y)) ≫
          F.map ((𝟙 (1 : Fin 2), toTerm y) : ((1 : Fin 2), y) ⟶ ((1 : Fin 2), termObj)) =
          F.map ((𝟙 (1 : Fin 2), toTerm x) : ((1 : Fin 2), x) ⟶ ((1 : Fin 2), termObj)) := by
        rw [← F.map_comp]
        congr 1
      rw [h0, h1]
      exact hpb_x
    exact IsPullback.of_bot hpaste htop.w hpb_y
  · intro hcart
    refine ⟨fun p => ?_⟩
    rcases p with ⟨i, x⟩
    match i with
    | ⟨0, _⟩ => exact isLimit_of_isPullback_toTerm F x (hcart (toTerm x))
    | ⟨1, _⟩ => exact isLimit_of_mem F ((1 : Fin 2), x) (Or.inr rfl)
