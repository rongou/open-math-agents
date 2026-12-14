import OMAStatements.S_mo_84468
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct nonZeroDivisors

universe u

noncomputable section

namespace OMA_Helpers

private theorem integral_of_retract {X Y : Scheme.{u}} (i : Y ⟶ X) (p : X ⟶ Y)
    (hi : i ≫ p = 𝟙 Y) [AlgebraicGeometry.IsIntegral X] : AlgebraicGeometry.IsIntegral Y := by
  have : IrreducibleSpace Y :=
    Function.Surjective.irreducibleSpace p.continuous (fun y => ⟨i y, by
      simpa using congrArg (fun (f : Y ⟶ Y) => f y) hi⟩)
  have : AlgebraicGeometry.IsReduced Y := ⟨fun U => by
    have hid (f : Y ⟶ Y) (hf : f = 𝟙 Y) :
        f.appLE U U (by rw [hf]; simp) = 𝟙 _ := by
      subst f
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
      change (𝟙 Γ(Y, U)) ≫ Y.presheaf.map ((𝟙 U).op) = 𝟙 _
      simp
    have hc := hid (i ≫ p) hi
    rw [Scheme.Hom.comp_appLE] at hc
    exact isReduced_of_injective (p.app U).hom (fun x y h => by
      simpa only [← CommRingCat.comp_apply, hc, CommRingCat.id_apply] using
        congrArg (fun z => i.appLE (p ⁻¹ᵁ U) U (by
          change U ≤ (i ≫ p) ⁻¹ᵁ U
          rw [hi]
          simp) z) h)⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

private theorem proper_of_over_retract {S : Scheme.{u}} {X Y : Over S}
    (i : Y ⟶ X) (p : X ⟶ Y) (hi : i ≫ p = 𝟙 Y)
    [IsProper X.hom] : IsProper Y.hom := by
  have hip : i.left ≫ p.left = 𝟙 Y.left := congrArg (fun f : Y ⟶ Y => f.left) hi
  have : IsSeparated (p.left ≫ Y.hom) := (Over.w p).symm ▸ inferInstanceAs (IsSeparated X.hom)
  have : IsSeparated p.left := IsSeparated.of_comp p.left Y.hom
  have : IsProper (i.left ≫ p.left) := hip.symm ▸ inferInstanceAs (IsProper (𝟙 Y.left))
  have : IsProper i.left := IsProper.of_comp i.left p.left
  exact (Over.w i) ▸ inferInstanceAs (IsProper (i.left ≫ X.hom))

private theorem geometricallyIntegral_of_over_retract {S : Scheme.{u}} {X Y : Over S}
    (i : Y ⟶ X) (p : X ⟶ Y) (hi : i ≫ p = 𝟙 Y)
    [GeometricallyIntegral X.hom] : GeometricallyIntegral Y.hom := by
  constructor
  intro K _ y Z fst snd h
  let G := Over.pullback y
  have : AlgebraicGeometry.IsIntegral (G.obj X).left :=
    GeometricallyIntegral.geometrically_isIntegral y _ _ (IsPullback.of_hasPullback X.hom y)
  have hmap : G.map i ≫ G.map p = 𝟙 (G.obj Y) := by rw [← G.map_comp, hi, G.map_id]
  have hi' : (G.map i).left ≫ (G.map p).left = 𝟙 ((G.obj Y).left) :=
    congrArg (fun f : G.obj Y ⟶ G.obj Y => f.left) hmap
  have : AlgebraicGeometry.IsIntegral (pullback Y.hom y) :=
    integral_of_retract (G.map i).left (G.map p).left hi'
  exact AlgebraicGeometry.IsIntegral.of_isIso h.isoPullback.inv

private theorem geometricallyIntegral_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [GeometricallyIntegral f] [Flat f] [UniversallyOpen f] [GeometricallyIntegral g]
    [LocallyOfFiniteType g] : GeometricallyIntegral (f ≫ g) := by
  constructor
  intro K _ y Z fst snd h
  have : AlgebraicGeometry.IsIntegral (pullback g y) :=
    GeometricallyIntegral.geometrically_isIntegral y _ _ (IsPullback.of_hasPullback g y)
  have : IsLocallyNoetherian (pullback g y) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g y)
  have : AlgebraicGeometry.IsIntegral (pullback f (pullback.fst g y)) := inferInstance
  have : AlgebraicGeometry.IsIntegral (pullback (f ≫ g) y) := AlgebraicGeometry.IsIntegral.of_isIso
    ((IsPullback.of_hasPullback f (pullback.fst g y)).paste_vert
      (IsPullback.of_hasPullback g y)).isoPullback.hom
  exact AlgebraicGeometry.IsIntegral.of_isIso h.isoPullback.inv

private def power {S : Scheme.{u}} (A : Over S) : ℕ → Over S
  | 0 => Over.mk (𝟙 S)
  | n + 1 => Over.mk (pullback.snd A.hom (power A n).hom ≫ (power A n).hom)

private theorem power_proper {S : Scheme.{u}} (A : Over S) [IsProper A.hom] (n : ℕ) :
    IsProper (power A n).hom := by
  induction n with
  | zero => exact inferInstanceAs (IsProper (𝟙 S))
  | succ n ih =>
    have : IsProper (power A n).hom := ih
    exact inferInstanceAs (IsProper (pullback.snd A.hom (power A n).hom ≫ (power A n).hom))

private theorem power_integral {k : Type u} [Field k]
    (A : Over (Spec (CommRingCat.of k))) [IsProper A.hom] [GeometricallyIntegral A.hom] (n : ℕ) :
    GeometricallyIntegral (power A n).hom := by
  induction n with
  | zero =>
    change GeometricallyIntegral (𝟙 (Spec (CommRingCat.of k)))
    constructor
    intro K _ y Z fst snd h
    have : IsIso snd := h.isIso_snd_of_isIso
    exact AlgebraicGeometry.IsIntegral.of_isIso (inv snd)
  | succ n ih =>
    let f := (power A n).hom
    have : GeometricallyIntegral f := ih
    have : IsProper f := power_proper A n
    have : Flat A.hom := inferInstance
    have : LocallyOfFinitePresentation A.hom := inferInstance
    have : UniversallyOpen A.hom := inferInstance
    exact geometricallyIntegral_comp (pullback.snd A.hom f) f

private def pointPower {C : Type*} [Category.{u} C] (F : Cᵒᵖ ⥤ Type u) (n : ℕ) :
    Cᵒᵖ ⥤ Type u where
  obj T := Fin n → F.obj T
  map f := ↾fun x j => F.map f (x j)
  map_id T := by ext x j; simp
  map_comp f g := by ext x j; simp

private def powerFst {S : Scheme.{u}} (A : Over S) (n : ℕ) : power A (n + 1) ⟶ A :=
  Over.homMk (pullback.fst A.hom (power A n).hom) pullback.condition

private def powerSnd {S : Scheme.{u}} (A : Over S) (n : ℕ) :
    power A (n + 1) ⟶ power A n :=
  Over.homMk (pullback.snd A.hom (power A n).hom) rfl

private def powerPair {S : Scheme.{u}} {A T : Over S} {n : ℕ} :
    (T ⟶ power A (n + 1)) ≃ (T ⟶ A) × (T ⟶ power A n) where
  toFun f := (f ≫ powerFst A n, f ≫ powerSnd A n)
  invFun v := Over.homMk (pullback.lift v.1.left v.2.left (by rw [Over.w, Over.w]))
    (by change pullback.lift _ _ _ ≫ (pullback.snd _ _ ≫ _) = _
        rw [← Category.assoc, pullback.lift_snd, Over.w])
  left_inv f := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  right_inv v := by
    apply Prod.ext
    · apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _
    · apply Over.OverMorphism.ext
      exact pullback.lift_snd _ _ _

private def pointPowerRep {S : Scheme.{u}} {A : Over S} {F : (Over S)ᵒᵖ ⥤ Type u}
    (h : F.RepresentableBy A) (n : ℕ) : (pointPower F n).RepresentableBy (power A n) := by
  induction n with
  | zero =>
    exact ⟨{
      toFun := fun _ j => Fin.elim0 j
      invFun := fun _ => Over.mkIdTerminal.from _
      left_inv := fun _ => Over.mkIdTerminal.hom_ext _ _
      right_inv := fun _ => by funext j; exact j.elim0 },
      fun _ _ => by funext j; exact j.elim0⟩
  | succ n ih =>
    refine ⟨fun {T} => powerPair.trans ((Equiv.prodCongr h.homEquiv ih.homEquiv).trans
      (Fin.consEquiv (fun _ : Fin (n + 1) => F.obj (op T)))), ?_⟩
    intro T T' f g
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · change h.homEquiv ((f ≫ g) ≫ powerFst A n) =
        F.map f.op (h.homEquiv (g ≫ powerFst A n))
      rw [Category.assoc, h.homEquiv_comp]
    · change (ih.homEquiv ((f ≫ g) ≫ powerSnd A n)) j =
        F.map f.op ((ih.homEquiv (g ≫ powerSnd A n)) j)
      rw [Category.assoc, ih.homEquiv_comp]
      rfl

private theorem representable_retract {C : Type*} [Category.{u} C] [HasEqualizers C]
    {H G : Cᵒᵖ ⥤ Type u} {X : C} (a : G.RepresentableBy X)
    (d : H ⟶ G) (q : G ⟶ H) (h : d ≫ q = 𝟙 H) :
    ∃ (Y : C) (i : Y ⟶ X) (p : X ⟶ Y), i ≫ p = 𝟙 Y ∧ Nonempty (H.RepresentableBy Y) := by
  let e := Functor.representableByEquiv a
  let b := e.hom ≫ q
  let c := d ≫ e.inv
  have hc : c ≫ b = 𝟙 H := by simp [b, c, h]
  let m := yoneda.preimage (b ≫ c)
  have hm : yoneda.map m = b ≫ c := yoneda.map_preimage _
  have hmm : m ≫ m = m := by
    apply yoneda.map_injective
    simp [hm, Category.assoc, reassoc_of% hc]
  let Y := equalizer m (𝟙 X)
  let i : Y ⟶ X := equalizer.ι m (𝟙 X)
  let p : X ⟶ Y := equalizer.lift m (by simpa using hmm)
  have hpi : p ≫ i = m := equalizer.lift_ι _ _
  have hip : i ≫ p = 𝟙 Y := by
    apply equalizer.hom_ext
    rw [Category.assoc, hpi, Category.id_comp]
    simpa [i] using equalizer.condition m (𝟙 X)
  have he : yoneda.map p ≫ yoneda.map i = b ≫ c := by rw [← Functor.map_comp, hpi, hm]
  refine ⟨Y, i, p, hip, ⟨Functor.representableByEquiv.symm
    ⟨yoneda.map i ≫ b, c ≫ yoneda.map p, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, reassoc_of% hm.symm, ← Functor.map_comp, ← hpi,
      Category.assoc p i p, hip, Category.comp_id, ← Functor.map_comp, hip]
    exact yoneda.map_id Y
  · simp [Category.assoc, reassoc_of% he, hc]

private theorem ideal_split (L : Type u) [Field L] [NumberField L]
    (P : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers L)) L) :
    let R := NumberField.RingOfIntegers L
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] ↥(P : Submodule R L))
      (g : ↥(P : Submodule R L) →ₗ[R] (Fin n → R)), f.comp g = LinearMap.id := by
  dsimp only
  let R := NumberField.RingOfIntegers L
  by_cases h : P = 0
  · subst P
    refine ⟨0, 0, 0, ?_⟩
    ext x
    exact (show (x : L) = 0 by simpa only [FractionalIdeal.coe_zero, Submodule.mem_bot] using x.property).symm
  · have hu : IsUnit P := isUnit_iff_ne_zero.mpr h
    have hp : IsUnit (P : Submodule R L) :=
      hu.map (FractionalIdeal.coeSubmoduleHom (nonZeroDivisors R) L)
    have : Module.Projective R ↥(P : Submodule R L) := Submodule.projective_of_isUnit hp
    have : Module.Finite R ↥(P : Submodule R L) := Module.Finite.iff_fg.mpr (P.fg_of_isUnit hu)
    obtain ⟨n, f, g, _, _, hfg⟩ :=
      Module.Finite.exists_comp_eq_id_of_projective R ↥(P : Submodule R L)
    exact ⟨n, f, g, hfg⟩

open CategoryTheory.Functor

private abbrev tensorPoints {C : Type*} [Category.{u} C] {R : Type u} [CommRing R]
    (F : Cᵒᵖ ⥤ ModuleCat.{u} R) (M : ModuleCat.{u} R) : Cᵒᵖ ⥤ Type u :=
  (F ⋙ MonoidalCategory.tensorRight M) ⋙ forget (ModuleCat.{u} R)

private def tensorPointMap {C : Type*} [Category.{u} C] {R : Type u} [CommRing R]
    (F : Cᵒᵖ ⥤ ModuleCat.{u} R) {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    tensorPoints F M ⟶ tensorPoints F N :=
  whiskerRight (whiskerLeft F ((MonoidalCategory.tensoringRight (ModuleCat.{u} R)).map f))
    (forget (ModuleCat.{u} R))

private theorem tensorPointMap_comp_id {C : Type*} [Category.{u} C] {R : Type u} [CommRing R]
    (F : Cᵒᵖ ⥤ ModuleCat.{u} R) {M N : ModuleCat.{u} R} (f : M ⟶ N) (g : N ⟶ M)
    (h : f ≫ g = 𝟙 M) :
    tensorPointMap F f ≫ tensorPointMap F g = 𝟙 (tensorPoints F M) := by
  simp only [tensorPointMap, ← whiskerRight_comp, ← whiskerLeft_comp, ← Functor.map_comp, h]
  rw [(MonoidalCategory.tensoringRight (ModuleCat.{u} R)).map_id M, whiskerLeft_id', whiskerRight_id']

private def tensorPowerIso {C : Type*} [Category.{u} C] {R : Type u} [CommRing R]
    (F : Cᵒᵖ ⥤ ModuleCat.{u} R) (n : ℕ) :
    tensorPoints F (ModuleCat.of R (Fin n → R)) ≅
      pointPower (F ⋙ forget (ModuleCat.{u} R)) n := by
  refine NatIso.ofComponents (fun T => (TensorProduct.piScalarRight R R (F.obj T) (Fin n)).toEquiv.toIso) ?_
  intro T T' f
  ext x
  change TensorProduct.piScalarRight R R (F.obj T') (Fin n)
      (TensorProduct.map (F.map f).hom LinearMap.id x) =
    fun j => (F.map f).hom ((TensorProduct.piScalarRight R R (F.obj T) (Fin n) x) j)
  induction x using TensorProduct.induction_on with
  | zero =>
    funext j
    simp
  | tmul x y =>
    simp [TensorProduct.map_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul]
  | add x y hx hy =>
    funext j
    simp only [_root_.map_add, hx, hy, Pi.add_apply]

open scoped CategoryTheory.AddMonObj in
private theorem comm_of_points {C : Type*} [Category.{u} C] [CartesianMonoidalCategory C] [BraidedCategory C]
    {X : C} [AddGrpObj X] (F : Cᵒᵖ ⥤ AddGrpCat.{u}) (e : yonedaAddGrpObj X ≅ F)
    (h : ∀ (T : Cᵒᵖ) (x y : F.obj T), x + y = y + x) : IsCommAddMonObj X := by
  open CartesianMonoidalCategory in
  constructor
  let p := SemiCartesianMonoidalCategory.fst X X
  let q := SemiCartesianMonoidalCategory.snd X X
  let f := (e.hom.app (op (MonoidalCategoryStruct.tensorObj X X))).hom
  have hc : p + q = q + p := by
    apply ((forget AddGrpCat).mapIso (e.app (op (MonoidalCategoryStruct.tensorObj X X)))).toEquiv.injective
    change f (p + q) = f (q + p)
    exact (f.map_add p q).trans ((h _ (f p) (f q)).trans (f.map_add q p).symm)
  rw [Hom.add_def, Hom.add_def, lift_fst_snd, lift_snd_fst, Category.id_comp] at hc
  exact hc.symm

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_84468.main := by
  intro k L _ _ _ S R U A hp hg _ F e t _ P
  have : IsProper A.X.hom := hp
  have : GeometricallyIntegral A.X.hom := hg
  obtain ⟨n, f, g, hfg⟩ := ideal_split L P
  let M := ModuleCat.of R ↥(P : Submodule R L)
  let N := ModuleCat.of R (Fin n → R)
  let d : M ⟶ N := ModuleCat.ofHom g
  let q : N ⟶ M := ModuleCat.ofHom f
  have hdq : d ≫ q = 𝟙 M := by
    change ModuleCat.ofHom (f.comp g) = 𝟙 M
    rw [hfg]
    rfl
  have repA : (F ⋙ forget (ModuleCat R)).RepresentableBy A.X :=
    (yonedaAddGrpObjRepresentableBy A.X).ofIso (Functor.isoWhiskerRight e.symm (forget AddGrpCat))
  have repN : (tensorPoints F N).RepresentableBy (power A.X n) :=
    (pointPowerRep repA n).ofIso (tensorPowerIso F n).symm
  obtain ⟨Y, i, p, hip, ⟨repY⟩⟩ :=
    representable_retract repN (tensorPointMap F d) (tensorPointMap F q)
      (tensorPointMap_comp_id F d q hdq)
  have : IsProper (power A.X n).hom := power_proper A.X n
  have : GeometricallyIntegral (power A.X n).hom := power_integral A.X n
  let H := F ⋙ MonoidalCategory.tensorRight M ⋙ U
  have α : (H ⋙ forget AddGrpCat).RepresentableBy Y := repY
  let : AddGrpObj Y := AddGrpObj.ofRepresentableBy Y H α
  let β := yonedaAddGrpObjIsoOfRepresentableBy Y H α
  refine ⟨AddGrp.mk Y, proper_of_over_retract i p hip, geometricallyIntegral_of_over_retract i p hip,
    comm_of_points H β (fun T => @add_comm ((F ⋙ MonoidalCategory.tensorRight M).obj T) _),
    ⟨β.symm⟩⟩
