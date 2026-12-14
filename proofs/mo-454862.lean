import OMAStatements.S_mo_454862
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

open OMA.S_mo_454862 CategoryTheory

private def toNat (A : Type) [CommRing A] (a : A) :
    𝟭 (ModuleCat.{0} A) ⟶ 𝟭 (ModuleCat.{0} A) where
  app M := ModuleCat.ofHom (LinearMap.lsmul A M a)
  naturality _ _ f := by
    ext m
    exact (f.hom.map_smul a m).symm

private def fromNat (A : Type) [CommRing A]
    (η : 𝟭 (ModuleCat.{0} A) ⟶ 𝟭 (ModuleCat.{0} A)) : A :=
  (η.app (ModuleCat.of A A)).hom (1 : A)

private lemma fromNat_toNat (A : Type) [CommRing A] (a : A) :
    fromNat A (toNat A a) = a := by
  simp [fromNat, toNat]

private lemma toNat_fromNat (A : Type) [CommRing A]
    (η : 𝟭 (ModuleCat.{0} A) ⟶ 𝟭 (ModuleCat.{0} A)) :
    toNat A (fromNat A η) = η := by
  ext M m
  let g : ModuleCat.of A A ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton A M m)
  have hnat := congrArg (fun k : ModuleCat.of A A ⟶ M => k.hom (1 : A)) (η.naturality g)
  simpa [toNat, fromNat, g, LinearMap.toSpanSingleton_apply] using hnat.symm

private lemma toNat_add (A : Type) [CommRing A] (a b : A) :
    toNat A (a + b) = toNat A a + toNat A b := by
  ext M m
  simp [toNat]

private lemma toNat_mul (A : Type) [CommRing A] (a b : A) :
    toNat A (a * b) = toNat A a ≫ toNat A b := by
  ext M m
  change (a * b) • m = b • (a • m)
  rw [mul_comm, mul_smul]

private def conjE {R S : Type} [CommRing R] [CommRing S]
    (E : ModuleCat.{0} R ≌ ModuleCat.{0} S)
    (η : 𝟭 (ModuleCat.{0} R) ⟶ 𝟭 (ModuleCat.{0} R)) :
    𝟭 (ModuleCat.{0} S) ⟶ 𝟭 (ModuleCat.{0} S) where
  app N := E.counitInv.app N ≫ E.functor.map (η.app (E.inverse.obj N)) ≫ E.counit.app N
  naturality N₁ N₂ f := by
    have h1 := E.counit.naturality f
    have h2 := η.naturality (E.inverse.map f)
    have h3 := E.counitInv.naturality f
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h1 h2 h3 ⊢
    symm
    calc
      (E.counitInv.app N₁ ≫ E.functor.map (η.app (E.inverse.obj N₁)) ≫ E.counit.app N₁) ≫ f
          = E.counitInv.app N₁ ≫ E.functor.map (η.app (E.inverse.obj N₁)) ≫
              (E.counit.app N₁ ≫ f) := by simp only [Category.assoc]
      _ = E.counitInv.app N₁ ≫ (E.functor.map (η.app (E.inverse.obj N₁)) ≫
              E.functor.map (E.inverse.map f)) ≫ E.counit.app N₂ := by
            rw [← h1]; simp only [Category.assoc]
      _ = E.counitInv.app N₁ ≫ E.functor.map (η.app (E.inverse.obj N₁) ≫ E.inverse.map f) ≫
            E.counit.app N₂ := by
            rw [← E.functor.map_comp]
      _ = E.counitInv.app N₁ ≫ E.functor.map (E.inverse.map f ≫ η.app (E.inverse.obj N₂)) ≫
            E.counit.app N₂ := by
            rw [← h2]
      _ = (E.counitInv.app N₁ ≫ E.functor.map (E.inverse.map f)) ≫
            E.functor.map (η.app (E.inverse.obj N₂)) ≫ E.counit.app N₂ := by
            rw [E.functor.map_comp]; simp only [Category.assoc]
      _ = f ≫ E.counitInv.app N₂ ≫ E.functor.map (η.app (E.inverse.obj N₂)) ≫ E.counit.app N₂ := by
            rw [← h3]; simp only [Category.assoc]

private lemma conjE_comp {R S : Type} [CommRing R] [CommRing S]
    (E : ModuleCat.{0} R ≌ ModuleCat.{0} S)
    (η₁ η₂ : 𝟭 (ModuleCat.{0} R) ⟶ 𝟭 (ModuleCat.{0} R)) :
    conjE E (η₁ ≫ η₂) = conjE E η₁ ≫ conjE E η₂ := by
  apply NatTrans.ext
  funext N
  simp only [conjE, NatTrans.comp_app, Functor.id_obj, E.functor.map_comp, Category.assoc]
  rw [← Category.assoc (E.counit.app N), E.counitIso.hom_inv_id_app, Category.id_comp]

private lemma conjE_add {R S : Type} [CommRing R] [CommRing S]
    (E : ModuleCat.{0} R ≌ ModuleCat.{0} S)
    (η₁ η₂ : 𝟭 (ModuleCat.{0} R) ⟶ 𝟭 (ModuleCat.{0} R)) :
    conjE E (η₁ + η₂) = conjE E η₁ + conjE E η₂ := by
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products E.functor
  apply NatTrans.ext
  funext N
  simp only [conjE, NatTrans.app_add, Functor.id_obj, E.functor.map_add,
    Preadditive.comp_add, Preadditive.add_comp]

private lemma conjE_symm_conjE {R S : Type} [CommRing R] [CommRing S]
    (E : ModuleCat.{0} R ≌ ModuleCat.{0} S)
    (η : 𝟭 (ModuleCat.{0} R) ⟶ 𝟭 (ModuleCat.{0} R)) :
    conjE E.symm (conjE E η) = η := by
  apply NatTrans.ext
  funext M
  change E.unit.app M ≫ E.inverse.map (E.counitInv.app (E.functor.obj M) ≫
      E.functor.map (η.app (E.inverse.obj (E.functor.obj M))) ≫
      E.counit.app (E.functor.obj M)) ≫ E.unitInv.app M = η.app M
  have hη : η.app (E.inverse.obj (E.functor.obj M)) =
      E.unitInv.app M ≫ η.app M ≫ E.unit.app M := by
    have hnat := η.naturality (E.unit.app M)
    simp only [Functor.id_obj, Functor.id_map] at hnat
    rw [← hnat, ← Category.assoc, E.unitIso.inv_hom_id_app, Category.id_comp]
    rfl
  have hmid : E.counitInv.app (E.functor.obj M) ≫
      E.functor.map (η.app (E.inverse.obj (E.functor.obj M))) ≫
      E.counit.app (E.functor.obj M) = E.functor.map (η.app M) := by
    rw [hη, E.functor.map_comp, E.functor.map_comp]
    simp [E.counitInv_functor_comp_assoc, E.functor_unit_comp]
  rw [hmid]
  have hnat := E.unit.naturality (η.app M)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
  rw [← Category.assoc, ← hnat, Category.assoc, E.unitIso.hom_inv_id_app]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_454862.main := by
  intro R S _ _
  constructor
  · rintro ⟨E⟩
    refine ⟨{
      toFun := fun r => fromNat S (conjE E (toNat R r))
      invFun := fun s => fromNat R (conjE E.symm (toNat S s))
      left_inv := fun r => by
        dsimp only
        rw [toNat_fromNat, conjE_symm_conjE, fromNat_toNat]
      right_inv := fun s => by
        dsimp only
        rw [toNat_fromNat]
        have h : conjE E (conjE E.symm (toNat S s)) = toNat S s :=
          conjE_symm_conjE E.symm (toNat S s)
        rw [h, fromNat_toNat]
      map_mul' := fun r₁ r₂ => by
        rw [toNat_mul, conjE_comp]
        conv_lhs =>
          rw [← toNat_fromNat S (conjE E (toNat R r₁)),
            ← toNat_fromNat S (conjE E (toNat R r₂)), ← toNat_mul, fromNat_toNat]
      map_add' := fun r₁ r₂ => by
        rw [toNat_add, conjE_add]
        conv_lhs =>
          rw [← toNat_fromNat S (conjE E (toNat R r₁)),
            ← toNat_fromNat S (conjE E (toNat R r₂)), ← toNat_add, fromNat_toNat]
    }⟩
  · rintro ⟨e⟩
    exact ⟨(ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm⟩
