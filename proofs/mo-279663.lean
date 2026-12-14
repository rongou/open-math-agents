import OMAStatements.S_mo_279663

open OMA.S_mo_279663
open CategoryTheory

namespace OMA.P_mo_279663

universe u

abbrev K := SimplicialObject.const CommMonCat.{u}
noncomputable abbrev Q := weakEquivalences.{u}.Q

def oneMap (X Y : SimplicialCommMonoid.{u}) : X ⟶ Y where
  app _ := CommMonCat.ofHom 1
  naturality := by
    intro j k f
    ext x
    simp [CommMonCat.comp_apply, CommMonCat.ofHom_apply]

abbrev Z := K.obj (CommMonCat.of PUnit.{u+1})

lemma map_oneMap [Preadditive Ho.{u}] (X Y : SimplicialCommMonoid.{u}) :
    Q.map (oneMap X Y) = 0 := by
  let T : Ho.{u} ⥤ Ho.{u} := (Functor.const _).obj (Q.obj Z)
  let t : Q ⋙ 𝟭 Ho.{u} ⟶ Q ⋙ T :=
    { app := fun C => Q.map (oneMap C Z)
      naturality := by
        intro C D f
        change Q.map f ≫ Q.map (oneMap D Z) = Q.map (oneMap C Z) ≫ 𝟙 _
        rw [← Functor.map_comp, Category.comp_id]
        congr 1 }
  let s := Localization.Construction.natTransExtension t
  have hz : s.app (Q.obj Z) = 𝟙 _ := by
    change Localization.Construction.NatTransExtension.app t (Q.obj Z) = _
    rw [Localization.Construction.NatTransExtension.app_eq]
    change Q.map (oneMap Z Z) = _
    rw [show oneMap Z Z = 𝟙 Z by
      ext j x
      change (1 : PUnit.{u+1}) = x
      exact Subsingleton.elim _ _, Q.map_id]
    rfl
  have h := s.naturality (0 : Q.obj Z ⟶ Q.obj Z)
  change 0 ≫ s.app (Q.obj Z) = s.app (Q.obj Z) ≫ 𝟙 _ at h
  have hzero : 𝟙 (Q.obj Z) = 0 := by simpa [hz] using h.symm
  have hf : oneMap X Y = oneMap X Z ≫ oneMap Z Y := by ext j x; rfl
  rw [hf, Q.map_comp, ← Category.id_comp (Q.map (oneMap Z Y)), hzero]
  simp

abbrev P : SimplicialCommMonoid.{u} ⥤ Type u := underlying ⋙ SSet.π₀Functor

lemma invP : weakEquivalences.{u}.IsInvertedBy P := by
  intro X Y f hf
  exact (CategoryTheory.isIso_iff_bijective _).2 hf.1

noncomputable abbrev L : Ho.{u} ⥤ Type u := Localization.lift P invP Q

noncomputable def constEquiv (C : CommMonCat.{u}) :
    SSet.π₀ (underlying.obj (K.obj C)) ≃ C where
  toFun := SSet.π₀.lift (fun x => x) (by
    intro x y e
    exact e.src_eq.symm.trans e.tgt_eq)
  invFun x := SSet.π₀.mk x
  left_inv x := by induction x using SSet.π₀.rec; rfl
  right_inv _ := rfl

noncomputable def ev (C : CommMonCat.{u}) : L.obj (Q.obj (K.obj C)) ≃ C :=
  ((Localization.fac P invP Q).app (K.obj C)).toEquiv.trans (constEquiv C)

lemma ev_map {C D : CommMonCat.{u}} (f : C ⟶ D) (x : L.obj (Q.obj (K.obj C))) :
    ev D (L.map (Q.map (K.map f)) x) = f (ev C x) := by
  have h := (Localization.fac P invP Q).hom.naturality_apply (K.map f) x
  change (Localization.fac P invP Q).hom.app (K.obj D) (L.map (Q.map (K.map f)) x) =
    SSet.mapπ₀ (underlying.map (K.map f)) ((Localization.fac P invP Q).hom.app (K.obj C) x) at h
  change constEquiv D ((Localization.fac P invP Q).hom.app (K.obj D) (L.map (Q.map (K.map f)) x)) =
    f (constEquiv C ((Localization.fac P invP Q).hom.app (K.obj C) x))
  rw [h]
  generalize (Localization.fac P invP Q).hom.app (K.obj C) x = y
  induction y using SSet.π₀.rec
  rfl

abbrev M := WithZero PUnit.{u+1}
abbrev A := CommMonCat.of M.{u}
abbrev B := CommMonCat.of (M.{u} × M.{u})
abbrev incl₁ : A.{u} ⟶ B.{u} := CommMonCat.ofHom (MonoidHom.inl _ _)
abbrev incl₂ : A.{u} ⟶ B.{u} := CommMonCat.ofHom (MonoidHom.inr _ _)
abbrev pr : B.{u} ⟶ A.{u} := CommMonCat.ofHom (MonoidHom.fst _ _)
abbrev mult : B.{u} ⟶ A.{u} := CommMonCat.ofHom mulMonoidHom
abbrev unitMap : A.{u} ⟶ A.{u} := CommMonCat.ofHom 1

lemma noAdd [Preadditive Ho.{u}] : False := by
  let F := K ⋙ Q
  have h₁ : F.map incl₁ ≫ F.map pr = 𝟙 _ := by
    rw [← F.map_comp, show incl₁ ≫ pr = 𝟙 A by ext x; rfl, F.map_id]
  have h₂ : F.map incl₂ ≫ F.map pr = 0 := by
    rw [← F.map_comp, show incl₂ ≫ pr = unitMap by ext x; rfl]
    exact map_oneMap _ _
  have h₃ : F.map incl₁ ≫ F.map mult = 𝟙 _ := by
    rw [← F.map_comp, show incl₁ ≫ mult = 𝟙 A by ext x; exact mul_one x, F.map_id]
  have h₄ : F.map incl₂ ≫ F.map mult = 𝟙 _ := by
    rw [← F.map_comp, show incl₂ ≫ mult = 𝟙 A by ext x; exact one_mul x, F.map_id]
  let g : F.obj A ⟶ F.obj B := F.map incl₁ - F.map incl₂
  have hp : g ≫ F.map pr = 𝟙 _ := by simp [g, Preadditive.sub_comp, h₁, h₂]
  have hm : g ≫ F.map mult = F.map unitMap := by
    have h0 : F.map unitMap = 0 := map_oneMap _ _
    simp [g, Preadditive.sub_comp, h₃, h₄, h0]
  let x := (ev A).symm (0 : M)
  have hpr := congrArg (fun f => ev A (L.map f x)) hp
  have hmul := congrArg (fun f => ev A (L.map f x)) hm
  change ev A (L.map (g ≫ Q.map (K.map pr)) x) = ev A (L.map (𝟙 _) x) at hpr
  change ev A (L.map (g ≫ Q.map (K.map mult)) x) = ev A (L.map (Q.map (K.map unitMap)) x) at hmul
  rw [Functor.map_comp_apply, ev_map, Functor.map_id_apply] at hpr
  rw [Functor.map_comp_apply, ev_map, ev_map] at hmul
  have hx : ev A x = 0 := Equiv.apply_symm_apply _ _
  change (ev B (L.map g x)).1 = ev A x at hpr
  change (ev B (L.map g x)).1 * (ev B (L.map g x)).2 = (1 : M) at hmul
  rw [hx] at hpr
  rw [hpr, zero_mul] at hmul
  exact zero_ne_one hmul

end OMA.P_mo_279663

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279663.main) := by
  rintro ⟨T⟩
  letI := T.preadditive
  exact OMA.P_mo_279663.noAdd
