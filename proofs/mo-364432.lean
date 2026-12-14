import OMAStatements.S_mo_364432

open OMA.S_mo_364432
open CategoryTheory

namespace OMA.P_mo_364432

noncomputable abbrev C := ModuleCat.{0} ℚ
noncomputable abbrev A : C := ModuleCat.of ℚ ℚ
noncomputable abbrev B : C := ModuleCat.of ℚ (ℕ → ℚ)
noncomputable abbrev S (k : ℤ) : C ⥤ CochainComplex C ℤ :=
  HomologicalComplex.single C (ComplexShape.up ℤ) k
noncomputable abbrev Q : CochainComplex C ℤ ⥤ H :=
  HomotopyCategory.quotient C (ComplexShape.up ℤ)
noncomputable abbrev F (k : ℤ) : C ⥤ H := S k ⋙ Q

lemma id_ne : 𝟙 ((F 0).obj A) ≠ 0 := by
  intro h
  change 𝟙 (Q.obj ((S 0).obj A)) = 0 at h
  rw [← Q.map_id] at h
  obtain ⟨hh⟩ := (HomotopyCategory.quotient_map_eq_zero_iff _).mp h
  have hz := hh.comm 0
  have he : 𝟙 ((S 0).obj A).X 0 = 0 := by
    simpa [dNext, prevD] using hz
  have hh' : 𝟙 A = 0 := by
    let e : ((S 0).obj A).X 0 ≅ A := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A
    have h := congrArg (fun z : ((S 0).obj A).X 0 ⟶ ((S 0).obj A).X 0 => e.inv ≫ z ≫ e.hom) he
    simpa using h
  have ht := congrArg (fun (f : A ⟶ A) => f.hom (1 : ℚ)) hh'
  simpa using ht

lemma cross_zero (k : ℤ) (hk : k ≠ 0) (g : (F 0).obj A ⟶ (F k).obj A) :
    g = 0 := by
  change Q.obj ((S 0).obj A) ⟶ Q.obj ((S k).obj A) at g
  obtain ⟨u, rfl⟩ := Q.map_surjective g
  have hu : u = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    apply (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) k A 0 (Ne.symm hk)).eq_of_tgt
  rw [hu, Functor.map_zero]

noncomputable def l : B ⟶ B :=
  ModuleCat.ofHom (LinearMap.pi (fun j : ℕ => LinearMap.proj (R := ℚ) (j+1)))
noncomputable def r : B ⟶ B :=
  ModuleCat.ofHom (LinearMap.pi (fun j : ℕ =>
    match j with
    | 0 => 0
    | k+1 => LinearMap.proj (R := ℚ) k))
noncomputable def i : A ⟶ B :=
  ModuleCat.ofHom (LinearMap.pi (fun j : ℕ =>
    match j with
    | 0 => LinearMap.id
    | _+1 => 0))
noncomputable def p : B ⟶ A :=
  ModuleCat.ofHom (LinearMap.proj (R := ℚ) (0 : ℕ))

lemma rl : r ≫ l = 𝟙 B := by
  apply ModuleCat.hom_ext
  ext x j
  rfl

lemma lrip : l ≫ r + p ≫ i = 𝟙 B := by
  apply ModuleCat.hom_ext
  ext x j
  cases j <;> simp [l,r,i,p, ModuleCat.hom_comp, LinearMap.comp_apply]

lemma ip : i ≫ p = 𝟙 A := by
  apply ModuleCat.hom_ext
  ext x
  rfl

lemma scalar (u : A ⟶ A) : u = u.hom 1 • 𝟙 A := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change u.hom x = u.hom 1 * x
  calc
    u.hom x = u.hom (x • (1 : ℚ)) := by simp
    _ = _ := by rw [map_smul]; simp [mul_comm]

end OMA.P_mo_364432

open OMA.P_mo_364432

theorem OMA.solution : type_of% @OMA.S_mo_364432.main := by
  refine ⟨⟨LinearMap.ringLmapEquivSelf ℚ ℚ ℚ⟩, ?_⟩
  intro n
  rintro ⟨tr, cyc, nd⟩
  let X := (F 0).obj A
  obtain ⟨g, hg⟩ := nd X X (𝟙 X) id_ne
  simp only [Category.id_comp] at hg
  by_cases hn : n = 0
  · subst n
    let e := shiftFunctorZero H ℤ
    let t (Z : H) (f : Z ⟶ Z) := tr Z (f ≫ e.inv.app Z)
    have tc (Z W : H) (a : Z ⟶ W) (b : W ⟶ Z) :
        t Z (a ≫ b) = t W (b ≫ a) := by
      dsimp [t]
      rw [Category.assoc, cyc]
      simp only [Category.assoc]
      rw [← e.inv.naturality a]
      rfl
    let Y := (F 0).obj B
    have hrl : (F 0).map r ≫ (F 0).map l = 𝟙 Y := by
      rw [← Functor.map_comp, rl, (F 0).map_id B]
    have hlrip : (F 0).map l ≫ (F 0).map r + (F 0).map p ≫ (F 0).map i = 𝟙 Y := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, lrip, (F 0).map_id B]
    have hip : (F 0).map i ≫ (F 0).map p = 𝟙 X := by
      rw [← Functor.map_comp, ip, (F 0).map_id A]
    have ta (a b : Y ⟶ Y) : t Y (a+b) = t Y a + t Y b := by
      dsimp [t]
      rw [Preadditive.add_comp, map_add]
    have hzero : t X (𝟙 X) = 0 := by
      have h1 := tc Y Y ((F 0).map r) ((F 0).map l)
      rw [hrl] at h1
      have h2 := tc X Y ((F 0).map i) ((F 0).map p)
      rw [hip] at h2
      have h3 := ta ((F 0).map l ≫ (F 0).map r) ((F 0).map p ≫ (F 0).map i)
      rw [hlrip, ← h1, ← h2] at h3
      linarith
    haveI : (F 0).Full := inferInstance
    obtain ⟨u, hu⟩ := (F 0).map_surjective (g ≫ e.hom.app X)
    have htu : t X ((F 0).map u) = 0 := by
      rw [scalar u, Functor.map_smul, (F 0).map_id A]
      change tr X ((u.hom 1 • 𝟙 X) ≫ e.inv.app X) = 0
      change tr X (𝟙 X ≫ e.inv.app X) = 0 at hzero
      rw [Linear.smul_comp, map_smul, hzero, smul_zero]
    rw [hu] at htu
    simp [t] at htu
    exact hg htu
  · let e := (HomotopyCategory.singleFunctors C).shiftIso n (-n) 0 (by simp)
    let e' : (shiftFunctor H n).obj X ≅ (F (-n)).obj A := e.app A
    have he : g ≫ e'.hom = 0 := cross_zero (-n) (by omega) _
    have h : g = 0 := by
      calc
        g = (g ≫ e'.hom) ≫ e'.inv := by simp
        _ = 0 := by rw [he]; simp
    exact hg (by rw [h, map_zero])
