import OMAStatements.S_mo_129686

/- Crux: For every pair of log schemes T₀ and T, every strict square-zero
thickening i : LogHom T₀ T, every V : T.scheme.Etale, and every pair e d in
T.monoids.obj (op V) with e * e = e and d * d = d, equality of their
images under i.app at the base change of V to T₀ implies e = d. -/

open CategoryTheory Opposite AlgebraicGeometry Limits OMA.S_mo_129686

universe u v

namespace OMA
namespace LogEtaleCounterexample

noncomputable section


private abbrev Reg (S : Scheme.{u}) := functions S ⋙ forget CommMonCat

private theorem restrict_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    restrictFunctions (f ≫ g) = restrictFunctions g ≫ restrictFunctions f := by
  exact (Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat).map_comp g.op f.op

private theorem restrict_id (A : Scheme.{u}) : restrictFunctions (𝟙 A) = 𝟙 _ := by
  exact (Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat).map_id (op A)

private abbrev arrow {S : Scheme.{u}} {U V : S.Etale}
    (k : U.left ⟶ V.left) (h : k ≫ V.hom = U.hom) : U ⟶ V :=
  MorphismProperty.Over.homMk k h

private theorem over_w {S : Scheme.{u}} {U V : S.Etale} (a : U ⟶ V) :
    neighborhoodMap a ≫ V.hom = U.hom := MorphismProperty.Over.w a

private abbrev topObj (S : Scheme.{u}) : S.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 S) (inferInstanceAs (Etale (𝟙 S)))

private abbrev baseChange {S T : Scheme.{u}} (i : S ⟶ T) (V : T.Etale) : S.Etale :=
  letI : Etale V.hom := V.prop
  MorphismProperty.Over.mk ⊤ (pullback.fst i V.hom)
    (inferInstanceAs (Etale (pullback.fst i V.hom)))

private theorem baseChange_comm {S T : Scheme.{u}} (i : S ⟶ T) (V : T.Etale) :
    pullback.snd i V.hom ≫ V.hom = (baseChange i V).hom ≫ i :=
  (pullback.condition (f := i) (g := V.hom)).symm

private abbrev affineLineRing : CommRingCat.{u} :=
  CommRingCat.of (FreeCommRing (PUnit.{u+1}))

private abbrev affineLineGenerator : affineLineRing.{u} := FreeCommRing.of PUnit.unit

private def affineLineEquiv (X : Scheme.{u}) :
    (X ⟶ Spec affineLineRing) ≃ (Scheme.Γ.obj (op X)) where
  toFun f := ((ΓSpec.adjunction.homEquiv X (op affineLineRing)).symm f).unop.hom affineLineGenerator
  invFun r := ΓSpec.adjunction.homEquiv X (op affineLineRing)
    (CommRingCat.ofHom (FreeCommRing.lift (fun (_ : PUnit.{u+1}) => r))).op
  right_inv r := by
    simp only [Equiv.symm_apply_apply, Quiver.Hom.unop_op, CommRingCat.hom_ofHom]
    exact FreeCommRing.lift_of _ _
  left_inv f := by
    apply (ΓSpec.adjunction.homEquiv X (op affineLineRing)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext
    let g := ((ΓSpec.adjunction.homEquiv X (op affineLineRing)).symm f).unop.hom
    have h : (fun (_ : PUnit.{u+1}) => g affineLineGenerator) = g ∘ FreeCommRing.of := by
      funext j
      cases j
      rfl
    change FreeCommRing.lift (fun (_ : PUnit.{u+1}) => g affineLineGenerator) = g
    rw [h]
    exact FreeCommRing.lift_comp_of g

private theorem regSheaf (S : Scheme.{u}) : Presheaf.IsSheaf S.smallEtaleTopology (Reg S) := by
  let F : S.Etale ⥤ Over S := Scheme.Etale.forget S
  let J := Scheme.etaleTopology
  have hle : J ≤ Scheme.fppfTopology := by
    apply Precoverage.toGrothendieck_mono
    apply Scheme.precoverage_mono
    intro X Y f hf
    letI : Etale f := hf
    exact ⟨inferInstance, inferInstance⟩
  letI : J.Subcanonical := GrothendieckTopology.Subcanonical.of_le hle
  letI : PreservesFiniteLimits F := by
    let P : MorphismProperty Scheme.{u} := @Etale
    exact inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.forget P ⊤ S))
  letI : RepresentablyFlat F := flat_of_preservesFiniteLimits F
  letI : F.Full := (Scheme.Etale.forgetFullyFaithful S).full
  letI : F.Faithful := (Scheme.Etale.forgetFullyFaithful S).faithful
  letI : F.LocallyCoverDense (J.over S) := by
    let P : MorphismProperty Scheme.{u} := @Etale
    exact Scheme.locallyCoverDense_of_le S (P := P) (Q := P) le_rfl
  letI : F.IsContinuous S.smallEtaleTopology (J.over S) := by
    change F.IsContinuous (F.restrictedTopology (J.over S)) (J.over S)
    exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ F)
      (F.coverPreserving_restrictedTopology (J.over S))
  letI : (neighborhoodScheme S).IsContinuous S.smallEtaleTopology J :=
    Functor.isContinuous_comp F (Over.forget S) _ (J.over S) J
  let P := yoneda.obj (Spec affineLineRing.{u})
  have hp : Presheaf.IsSheaf J P :=
    (isSheaf_iff_isSheaf_of_type _ _).mpr
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J) P)
  apply (Presheaf.isSheaf_of_iso_iff (J := S.smallEtaleTopology)
    (P := (neighborhoodScheme S).op ⋙ P) (P' := Reg S) ?_).mp
    ((neighborhoodScheme S).op_comp_isSheaf_of_isSheaf _ J P hp)
  refine NatIso.ofComponents (fun U => (affineLineEquiv U.unop.left).toIso) ?_
  intro U V a
  apply ConcreteCategory.hom_ext
  intro f
  change affineLineEquiv V.unop.left (neighborhoodMap a.unop ≫ f) =
    (Scheme.Γ.map (neighborhoodMap a.unop).op).hom (affineLineEquiv U.unop.left f)
  exact congrArg (fun k : op (Scheme.Γ.obj (op V.unop.left)) ⟶ op affineLineRing =>
    k.unop.hom affineLineGenerator)
    (ΓSpec.adjunction.homEquiv_naturality_left_symm (neighborhoodMap a.unop) f)

private theorem extSec {S : Scheme.{u}} {V : S.Etale} {a b : (Reg S).obj (op V)}
    {R : Sieve V} (hR : R ∈ S.smallEtaleTopology V)
    (h : ∀ ⦃U : S.Etale⦄ (k : U ⟶ V), R k →
      restrictFunctions (neighborhoodMap k) a = restrictFunctions (neighborhoodMap k) b) :
    a = b :=
  ((regSheaf S).isSheafFor R hR).isSeparatedFor.ext (fun _ k hk => h k hk)

private abbrev chartSub (R : Type u) [CommRing R] (two : Bool) : Submonoid (Fin 4 → R) where
  carrier := {a | a 0 * a 1 = 1 ∧ a 2 * a 2 = a 2 ∧ a 3 * a 3 = a 3 ∧
    (two = false → a 3 = 1)}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨a₀, a₂, a₃, ha⟩ ⟨b₀, b₂, b₃, hb⟩
    refine ⟨?_, ?_, ?_, fun h => ?_⟩
    · change (a 0 * b 0) * (a 1 * b 1) = 1
      erw [mul_mul_mul_comm, a₀, b₀, one_mul]
    · change (a 2 * b 2) * (a 2 * b 2) = a 2 * b 2
      erw [mul_mul_mul_comm, a₂, b₂]
    · change (a 3 * b 3) * (a 3 * b 3) = a 3 * b 3
      erw [mul_mul_mul_comm, a₃, b₃]
    · change a 3 * b 3 = 1
      erw [ha h, hb h, one_mul]

private abbrev Chart (R : Type u) [CommRing R] (two : Bool) := chartSub R two

private abbrev chartMk {R : Type u} [CommRing R] {two : Bool}
    (u v a b : R) (hu : u * v = 1) (ha : a * a = a) (hb : b * b = b)
    (h : two = false → b = 1) : Chart R two :=
  ⟨![u, v, a, b], hu, ha, hb, h⟩

private theorem chartExt {R : Type u} [CommRing R] {two : Bool} {a b : Chart R two}
    (h : ∀ i, a.val i = b.val i) : a = b := Subtype.ext (funext h)

private abbrev Rings (S : Scheme.{u}) : S.Etaleᵒᵖ ⥤ CommRingCat.{u} :=
  (neighborhoodScheme S).op ⋙ Scheme.Γ

private abbrev chartMap {R A : Type u} [CommRing R] [CommRing A] {two : Bool}
    (f : R →+* A) : Chart R two →* Chart A two where
  toFun x := ⟨fun i => f (x.val i), by
    obtain ⟨h₀, h₂, h₃, h⟩ := x.property
    exact ⟨by erw [← map_mul, h₀, map_one], by erw [← map_mul, h₂],
      by erw [← map_mul, h₃], fun ht => by change f (x.val 3) = 1; erw [h ht, map_one]⟩⟩
  map_one' := chartExt (fun _ => map_one f)
  map_mul' x y := chartExt (fun _ => map_mul f _ _)

private abbrev charts (S : Scheme.{u}) (two : Bool) : S.Etaleᵒᵖ ⥤ CommMonCat.{u} where
  obj U := CommMonCat.of (Chart ((Rings S).obj U) two)
  map f := CommMonCat.ofHom (chartMap ((Rings S).map f).hom)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    exact chartExt fun i => by change (Rings S).map (𝟙 U) (x.val i) = x.val i; erw [(Rings S).map_id U]; rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact chartExt fun i => by change (Rings S).map (f ≫ g) (x.val i) = _; simp; rfl

private theorem chartsSheaf (S : Scheme.{u}) (two : Bool) :
    Presheaf.IsSheaf S.smallEtaleTopology (charts S two ⋙ forget CommMonCat) := by
  erw [isSheaf_iff_isSheaf_of_type]
  intro V R hR x hx
  let x' (i : Fin 4) : Presieve.FamilyOfElements (Reg S) R.arrows :=
    fun _ k hk => (x k hk).val i
  have hx' (i : Fin 4) : (x' i).Compatible := by
    intro Z Y₁ Y₂ g₁ g₂ f₁ f₂ hf₁ hf₂ e
    exact congrArg (fun a => a.val i) (hx g₁ g₂ hf₁ hf₂ e)
  choose a ha ha' using fun i => (regSheaf S).isSheafFor R hR (x' i) (hx' i)
  have hl {U : S.Etale} (k : U ⟶ V) (hk : R k) (i : Fin 4) :
      (restrictFunctions (neighborhoodMap k)).hom (a i) = (x k hk).val i := ha i k hk
  let m : Chart ((Rings S).obj (op V)) two :=
    ⟨a, by
      refine ⟨extSec (S := S) hR ?_, extSec (S := S) hR ?_,
        extSec (S := S) hR ?_, fun h => extSec (S := S) hR ?_⟩
      · intro U k hk
        change (restrictFunctions (neighborhoodMap k)).hom (a 0 * a 1) = (restrictFunctions (neighborhoodMap k)).hom 1
        let F := (restrictFunctions (neighborhoodMap k)).hom
        have hm := F.map_mul (a 0) (a 1)
        erw [hm, hl k hk 0]
        erw [hl k hk 1, F.map_one]
        exact (x k hk).property.1
      · intro U k hk
        change (restrictFunctions (neighborhoodMap k)).hom (a 2 * a 2) = (restrictFunctions (neighborhoodMap k)).hom (a 2)
        let F := (restrictFunctions (neighborhoodMap k)).hom
        have hm := F.map_mul (a 2) (a 2)
        erw [hm, hl k hk 2]
        
        exact (x k hk).property.2.1
      · intro U k hk
        change (restrictFunctions (neighborhoodMap k)).hom (a 3 * a 3) = (restrictFunctions (neighborhoodMap k)).hom (a 3)
        let F := (restrictFunctions (neighborhoodMap k)).hom
        have hm := F.map_mul (a 3) (a 3)
        erw [hm, hl k hk 3]
        
        exact (x k hk).property.2.2.1
      · intro U k hk
        change (restrictFunctions (neighborhoodMap k)).hom (a 3) = (restrictFunctions (neighborhoodMap k)).hom 1
        simp only [map_one, hl k hk]
        exact (x k hk).property.2.2.2 h⟩
  refine ⟨m, fun U k hk => chartExt (fun i => hl k hk i), ?_⟩
  intro b hb
  exact chartExt fun i => ha' i (b.val i) (fun U k hk =>
    congrArg (fun z => z.val i) (hb k hk))

private abbrev chartAlpha (S : Scheme.{u}) (two : Bool) : charts S two ⟶ functions S where
  app U := CommMonCat.ofHom
    { toFun := fun x => x.val 0 * x.val 2 * x.val 3
      map_one' := by change (1 : (Rings S).obj U) * 1 * 1 = 1; exact (mul_one ((1 : (Rings S).obj U) * 1)).trans (mul_one _)
      map_mul' := by
        intro x y
        change (x.val 0 * y.val 0) * (x.val 2 * y.val 2) * (x.val 3 * y.val 3) = _
        ac_rfl }
  naturality U V k := by
    apply ConcreteCategory.hom_ext
    intro x
    let f := ((Rings S).map k).hom
    change f (x.val 0) * f (x.val 2) * f (x.val 3) = f (x.val 0 * x.val 2 * x.val 3)
    exact ((f.map_mul _ _).trans (congrArg (· * f (x.val 3)) (f.map_mul _ _))).symm

private theorem idem_unit_eq_one {R : Type*} [CommMonoid R] {a : R}
    (ha : a * a = a) (hu : IsUnit a) : a = 1 :=
  (IsUnit.mul_right_cancel hu (ha.trans (one_mul a).symm))

private abbrev chartLog (S : Scheme.{u}) (two : Bool) : LogScheme.{u} where
  scheme := S
  monoids := charts S two
  sheaf := chartsSheaf S two
  alpha := chartAlpha S two
  units U r hr := by
    change ∃ t : ((Rings S).obj (op U))ˣ, (↑t : (Rings S).obj (op U)) = r at hr
    obtain ⟨r, rfl⟩ := hr
    refine ⟨chartMk (r : (Rings S).obj (op U)) (↑r⁻¹) 1 1
      r.mul_inv (one_mul _) (one_mul _) (fun _ => rfl), ?_, ?_⟩
    · change (r : (Rings S).obj (op U)) * 1 * 1 = r
      exact (mul_one ((r : (Rings S).obj (op U)) * 1)).trans (mul_one _)
    · intro (x : Chart ((Rings S).obj (op U)) two) hx
      change x.val 0 * x.val 2 * x.val 3 = (r : (Rings S).obj (op U)) at hx
      have hh : IsUnit (x.val 0 * x.val 2 * x.val 3) := hx.symm ▸ r.isUnit
      have h₂ := idem_unit_eq_one x.property.2.1 (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hh).1).2
      have h₃ := idem_unit_eq_one x.property.2.2.1 (IsUnit.mul_iff.mp hh).2
      have h₀ : x.val 0 = (r : (Rings S).obj (op U)) := by erw [h₂, h₃, mul_one, mul_one] at hx; exact hx
      have h₁ : x.val 1 = (↑r⁻¹ : (Rings S).obj (op U)) := by
        apply IsUnit.mul_left_cancel r.isUnit
        erw [← h₀, x.property.1, h₀, r.mul_inv]
      apply chartExt
      intro i
      fin_cases i <;> assumption

private abbrev Geo {S : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (p : Spec (CommRingCat.of K) ⟶ S) := Scheme.pointSmallEtale p

private abbrev Label := ZMod 2

private abbrev tagSub {S : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (p : Spec (CommRingCat.of K) ⟶ S) (U : S.Etale) :
    Submonoid (((Rings S).obj (op U)) × ((Geo p).fiber.obj U → Label)) where
  carrier := {a | ∀ q, IsUnit ((restrictFunctions q.left).hom a.1) → a.2 q = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb q h
    change IsUnit ((restrictFunctions q.left).hom (a.1 * b.1)) at h
    erw [map_mul, IsUnit.mul_iff] at h
    change a.2 q * b.2 q = 1
    erw [ha q h.1, hb q h.2, one_mul]

private abbrev tagMap {S : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (p : Spec (CommRingCat.of K) ⟶ S) {U V : S.Etale} (a : U ⟶ V) :
    tagSub p V →* tagSub p U where
  toFun x := ⟨⟨(restrictFunctions (neighborhoodMap a)).hom x.val.1,
    fun q => x.val.2 ((Geo p).fiber.map a q)⟩, by
      intro q h
      exact x.property ((Geo p).fiber.map a q) (by
        change IsUnit ((restrictFunctions (q.left ≫ neighborhoodMap a)).hom x.val.1)
        erw [restrict_comp]
        exact h)⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) rfl)

private abbrev tags {S : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (p : Spec (CommRingCat.of K) ⟶ S) : S.Etaleᵒᵖ ⥤ CommMonCat.{u} where
  obj U := CommMonCat.of (tagSub p U.unop)
  map f := CommMonCat.ofHom (tagMap p f.unop)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · change (restrictFunctions (𝟙 U.unop.left)).hom x.val.1 = x.val.1
      erw [restrict_id]
      rfl
    · funext q
      change x.val.2 ((Geo p).fiber.map (𝟙 _) q) = x.val.2 q
      exact congrArg x.val.2 (ConcreteCategory.congr_hom ((Geo p).fiber.map_id _) q)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · change (restrictFunctions (neighborhoodMap g.unop ≫ neighborhoodMap f.unop)).hom x.val.1 = _
      erw [restrict_comp]
      rfl
    · funext q
      change x.val.2 ((Geo p).fiber.map (g.unop ≫ f.unop) q) =
        x.val.2 ((Geo p).fiber.map f.unop ((Geo p).fiber.map g.unop q))
      exact congrArg x.val.2 (ConcreteCategory.congr_hom ((Geo p).fiber.map_comp _ _) q)

private theorem tagsSheaf {S : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (p : Spec (CommRingCat.of K) ⟶ S) :
    Presheaf.IsSheaf S.smallEtaleTopology (tags p ⋙ forget CommMonCat) := by
  erw [isSheaf_iff_isSheaf_of_type]
  intro V R hR x hx
  let Φ := Geo p
  let x' : Presieve.FamilyOfElements (Reg S) R.arrows := fun _ k hk => (x k hk).val.1
  have hx' : x'.Compatible := by
    intro Z Y₁ Y₂ g₁ g₂ f₁ f₂ hf₁ hf₂ e
    exact congrArg (fun a => a.val.1) (hx g₁ g₂ hf₁ hf₂ e)
  obtain ⟨r, hr, hr'⟩ := (regSheaf S).isSheafFor R hR x' hx'
  choose U k hk q hq using fun y => Φ.jointly_surjective R hR y
  let b (y : Φ.fiber.obj V) : Label := (x (k y) (hk y)).val.2 (q y)
  have hb {W : S.Etale} (a : W ⟶ V) (ha : R a) (z : Φ.fiber.obj W) :
      b (Φ.fiber.map a z) = (x a ha).val.2 z := by
    let y := Φ.fiber.map a z
    let l : Φ.fiber.elementsMk _ (q y) ⟶ Φ.fiber.elementsMk V y := ⟨k y, hq y⟩
    let m : Φ.fiber.elementsMk _ z ⟶ Φ.fiber.elementsMk V y := ⟨a, rfl⟩
    obtain ⟨E, l', m', hm⟩ := IsCofiltered.cospan l m
    have e : l'.1 ≫ k y = m'.1 ≫ a := congrArg Subtype.val hm
    have h := congrArg (fun w => w.val.2 E.2) (hx l'.1 m'.1 (hk y) ha e)
    change (x (k y) (hk y)).val.2 (Φ.fiber.map l'.1 E.2) =
      (x a ha).val.2 (Φ.fiber.map m'.1 E.2) at h
    erw [l'.2, m'.2] at h
    exact h
  let m : tagSub p V := ⟨⟨r, b⟩, by
    intro y hu
    have hy : (q y).left ≫ neighborhoodMap (k y) = y.left :=
      congrArg Over.Hom.left (hq y)
    have hrk : (restrictFunctions (neighborhoodMap (k y))).hom r =
        (x (k y) (hk y)).val.1 := hr (k y) (hk y)
    apply (x (k y) (hk y)).property
    erw [← hrk, ← ConcreteCategory.comp_apply, ← restrict_comp, hy]
    exact hu⟩
  refine ⟨m, ?_, ?_⟩
  · intro W a ha
    exact Subtype.ext (Prod.ext (hr a ha) (funext (hb a ha)))
  · intro m' hm'
    apply Subtype.ext
    apply Prod.ext
    · exact hr' m'.val.1 (fun _ a ha => congrArg (fun z => z.val.1) (hm' a ha))
    · funext y
      have h := congrArg (fun z => z.val.2 (q y)) (hm' (k y) (hk y))
      change m'.val.2 (Φ.fiber.map (k y) (q y)) = b y at h
      rwa [hq y] at h

private abbrev tagAlpha {S : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (p : Spec (CommRingCat.of K) ⟶ S) : tags p ⟶ functions S where
  app U := CommMonCat.ofHom
    { toFun := fun x => x.val.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private abbrev tagLog {S : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (p : Spec (CommRingCat.of K) ⟶ S) : LogScheme.{u} where
  scheme := S
  monoids := tags p
  alpha := tagAlpha p
  sheaf := tagsSheaf p
  units U r hr := by
    refine ⟨⟨⟨r, fun _ => 1⟩, fun _ _ => rfl⟩, rfl, ?_⟩
    intro m hm
    apply Subtype.ext
    apply Prod.ext hm
    funext q
    apply m.property
    change m.val.1 = r at hm
    erw [hm]
    exact hr.map (restrictFunctions q.left).hom

private abbrev pointHom {S : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    {p : Spec (CommRingCat.of K) ⟶ S} {U : S.Etale}
    (q : Spec (CommRingCat.of K) ⟶ U.left) (h : q ≫ U.hom = p) :
    (Geo p).fiber.obj U := CategoryTheory.Over.homMk q h

private abbrev stalkDiagram {T : LogScheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (p : Spec (CommRingCat.of K) ⟶ T.scheme) :=
  (CategoryOfElements.π (Geo p).fiber).op ⋙ T.monoids

private instance stalkExists {T : LogScheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (p : Spec (CommRingCat.of K) ⟶ T.scheme) : HasColimit (stalkDiagram (T := T) p) := by
  let F := FinallySmall.fromFilteredFinalModel.{u} (Geo p).fiber.Elementsᵒᵖ
  letI : HasColimit (F ⋙ stalkDiagram (T := T) p) :=
    ⟨⟨_, CommMonCat.FilteredColimits.colimitCoconeIsColimit (F ⋙ stalkDiagram (T := T) p)⟩⟩
  exact Functor.Final.hasColimit_of_comp F

private abbrev stalk {T : LogScheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (p : Spec (CommRingCat.of K) ⟶ T.scheme) := colimit (stalkDiagram (T := T) p)

private abbrev germ {T : LogScheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (p : Spec (CommRingCat.of K) ⟶ T.scheme) (V : T.scheme.Etale) (q : (Geo p).fiber.obj V) :
    T.monoids.obj (op V) ⟶ stalk (T := T) p :=
  colimit.ι (stalkDiagram (T := T) p) (op ⟨V, q⟩)

private theorem germ_w {T : LogScheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    {p : Spec (CommRingCat.of K) ⟶ T.scheme} {U V : T.scheme.Etale} (a : U ⟶ V)
    (q : (Geo p).fiber.obj U) :
    T.monoids.map a.op ≫ germ (T := T) p U q = germ (T := T) p V ((Geo p).fiber.map a q) :=
  colimit.w (stalkDiagram (T := T) p)
    (CategoryOfElements.homMk ⟨U, q⟩ ⟨V, (Geo p).fiber.map a q⟩ a rfl).op

private theorem germ_eq {T : LogScheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    {p : Spec (CommRingCat.of K) ⟶ T.scheme} {V : T.scheme.Etale} {q : (Geo p).fiber.obj V}
    {e d : T.monoids.obj (op V)} (h : (germ (T := T) p V q).hom e = (germ (T := T) p V q).hom d) :
    ∃ (U : T.scheme.Etale) (a : U ⟶ V) (q' : (Geo p).fiber.obj U), (Geo p).fiber.map a q' = q ∧
      (T.monoids.map a.op).hom e = (T.monoids.map a.op).hom d := by
  let F := FinallySmall.fromFilteredFinalModel.{u} (Geo p).fiber.Elementsᵒᵖ
  letI : PreservesColimitsOfShape (Geo p).fiber.Elementsᵒᵖ (forget CommMonCat.{u}) :=
    Functor.Final.preservesColimitsOfShape_of_final F _
  obtain ⟨⟨U, q'⟩, ⟨a, ha⟩, hh⟩ :=
    ((colimit.isColimit (stalkDiagram (T := T) p)).eq_iff' (i := op ⟨V, q⟩) e d).mp h
  exact ⟨U, a, q', ha, hh⟩

private theorem germ_unit {T : LogScheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (p : Spec (CommRingCat.of K) ⟶ T.scheme) (U : T.scheme.Etale)
    (q : (Geo p).fiber.obj U) (x : T.monoids.obj (op U))
    (hx : IsUnit ((restrictFunctions q.left).hom ((T.alpha.app (op U)).hom x))) :
    IsUnit ((germ (T := T) p U q).hom x) := by
  let r : Γ(U.left, ⊤) := (T.alpha.app (op U)).hom x
  let O := U.left.basicOpen r
  let hImm : IsOpenImmersion O.ι := inferInstanceAs (IsOpenImmersion (U.left.basicOpen r).ι)
  have hx' : IsUnit (q.left.appTop.hom r) := hx
  have hO : q.left ⁻¹ᵁ O = ⊤ :=
    (Scheme.preimage_basicOpen_top q.left r).trans (Scheme.basicOpen_of_isUnit _ hx')
  have hrange : Set.range q.left ⊆ Set.range O.ι := by
    erw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change z ∈ q.left ⁻¹ᵁ O
    erw [hO]
    trivial
  let W : T.scheme.Etale := MorphismProperty.Over.mk ⊤ (O.ι ≫ U.hom) (by
    letI : Etale U.hom := U.prop
    infer_instance)
  let a : W ⟶ U := arrow O.ι rfl
  let l : Spec (CommRingCat.of K) ⟶ O.toScheme :=
    @IsOpenImmersion.lift _ _ _ O.ι q.left hImm hrange
  have hl : l ≫ O.ι = q.left :=
    @IsOpenImmersion.lift_fac _ _ _ O.ι q.left hImm hrange
  let q' : (Geo p).fiber.obj W := pointHom (U := W) l
    ((Category.assoc l O.ι U.hom).symm.trans
      ((congrArg (· ≫ U.hom) hl).trans (Over.w q)))
  have hq : (Geo p).fiber.map a q' = q := by
    apply Over.OverMorphism.ext
    exact hl
  let y := (T.monoids.map a.op).hom x
  have hry : IsUnit ((T.alpha.app (op W)).hom y) := by
    have hnat := ConcreteCategory.congr_hom (T.alpha.naturality a.op) x
    change (T.alpha.app (op W)).hom y = O.ι.appTop.hom r at hnat
    erw [hnat, Scheme.Opens.ι_appTop]
    let P (B : U.left.Opens) := IsUnit ((U.left.presheaf.map B.leTop.op).hom r)
    exact (congrArg P O.ι_image_top).mpr (U.left.toRingedSpace.isUnit_res_basicOpen r)
  obtain ⟨u, hu⟩ := hry
  obtain ⟨z, hz, _⟩ := T.units W (↑(u⁻¹)) (u⁻¹).isUnit
  obtain ⟨w, _, hw⟩ := T.units W 1 isUnit_one
  have he : y * z = 1 := by
    apply (hw _ ?_).trans (hw 1 ((T.alpha.app (op W)).hom.map_one)).symm
    erw [(T.alpha.app (op W)).hom.map_mul, hz, ← hu]
    exact u.mul_inv
  have hy : IsUnit y := IsUnit.of_mul_eq_one z he
  have h := ConcreteCategory.congr_hom ((germ_w (T := T) a q').trans
    (congrArg (germ (T := T) p U) hq)) x
  exact h ▸ hy.map (germ (T := T) p W q').hom

private abbrev germLabel {M : Type u} [CommMonoid M] (e : M) (he : e * e = e) :
    M →* Label := by
  classical
  refine
    { toFun := fun m => if m ∣ e then 1 else 0
      map_one' := if_pos (one_dvd e)
      map_mul' := ?_ }
  intro a b
  have h : a * b ∣ e ↔ a ∣ e ∧ b ∣ e := by
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨⟨b * d, by erw [hd, mul_assoc]⟩, ⟨a * d, by erw [hd, mul_comm b, mul_assoc]; ac_rfl⟩⟩
    · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
      exact ⟨c * d, by calc
        e = e * e := he.symm
        _ = (a * c) * (b * d) := congrArg₂ (· * ·) hc hd
        _ = (a * b) * (c * d) := mul_mul_mul_comm _ _ _ _⟩
  change (if a * b ∣ e then 1 else 0) = (if a ∣ e then 1 else 0) * (if b ∣ e then 1 else 0)
  by_cases ha : a ∣ e <;> by_cases hb : b ∣ e <;> simp [h, ha, hb]

private theorem germLabel_unit {M : Type u} [CommMonoid M] (e : M) (he : e * e = e)
    (m : M) (hm : IsUnit m) : germLabel e he m = 1 := by
  classical
  exact if_pos hm.dvd

private abbrev geoComp {S T : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    {p : Spec (CommRingCat.of K) ⟶ S} {U : S.Etale} {V : T.Etale}
    {i : S ⟶ T} (k : U.left ⟶ V.left) (hk : k ≫ V.hom = U.hom ≫ i)
    (q : (Geo p).fiber.obj U) : (Geo (p ≫ i)).fiber.obj V :=
  pointHom (q.left ≫ k) (by erw [Category.assoc, hk, ← Category.assoc, Over.w q]; rfl)

private def tagProbeApp {T : LogScheme.{u}} {S : Scheme.{u}} {K : Type u} [Field K]
    [IsSepClosed K] (p : Spec (CommRingCat.of K) ⟶ S) (i : S ⟶ T.scheme)
    (e : stalk (T := T) (p ≫ i)) (he : e * e = e)
    (U : S.Etale) (V : T.scheme.Etale) (k : U.left ⟶ V.left) (hk : k ≫ V.hom = U.hom ≫ i) :
    T.monoids.obj (op V) ⟶ (tags p).obj (op U) := by
  let r := (restrictFunctions k).hom.comp (T.alpha.app (op V)).hom
  let b (q : (Geo p).fiber.obj U) :=
    (germLabel e he).comp (germ (T := T) (p ≫ i) V (geoComp k hk q)).hom
  exact CommMonCat.ofHom
    { toFun := fun x => ⟨⟨r x, fun q => b q x⟩, by
          intro q h
          change germLabel e he _ = 1
          apply germLabel_unit
          apply germ_unit
          change IsUnit ((restrictFunctions (q.left ≫ k)).hom ((T.alpha.app (op V)).hom x))
          erw [restrict_comp]
          exact h⟩
      map_one' := Subtype.ext (Prod.ext (r.map_one) (funext (fun q => (b q).map_one)))
      map_mul' x y := Subtype.ext (Prod.ext (r.map_mul x y) (funext (fun q => (b q).map_mul x y))) }

set_option maxHeartbeats 800000 in
private def tagProbe {T : LogScheme.{u}} {S : Scheme.{u}} {K : Type u} [Field K]
    [IsSepClosed K] (p : Spec (CommRingCat.of K) ⟶ S) (i : S ⟶ T.scheme)
    (e : stalk (T := T) (p ≫ i)) (he : e * e = e) :
    LogHom (tagLog p) T where
  base := i
  app := tagProbeApp p i e he
  sourceNaturality := by
    intro U' U V a k h h'
    change tagProbeApp p i e he U V k h ≫ (tags p).map a.op = tagProbeApp p i e he U' V _ h'
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact (ConcreteCategory.congr_hom (restrict_comp (neighborhoodMap a) k)
        ((T.alpha.app (op V)).hom x)).symm
    · funext q
      change germLabel e he ((germ (T := T) (p ≫ i) V (geoComp k h ((Geo p).fiber.map a q))).hom x) =
        germLabel e he ((germ (T := T) (p ≫ i) V (geoComp (neighborhoodMap a ≫ k) h' q)).hom x)
      apply congrArg (fun q' => germLabel e he ((germ (T := T) (p ≫ i) V q').hom x))
      apply Over.OverMorphism.ext
      exact Category.assoc _ _ _
  targetNaturality := by
    intro U V V' a k h h'
    change T.monoids.map a.op ≫ tagProbeApp p i e he U V k h = tagProbeApp p i e he U V' _ h'
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · have hh := ConcreteCategory.congr_hom (T.alpha.naturality a.op) x
      exact (congrArg (restrictFunctions k).hom hh).trans
        (ConcreteCategory.congr_hom (restrict_comp k (neighborhoodMap a))
          ((T.alpha.app (op V')).hom x)).symm
    · funext q
      change germLabel e he ((germ (T := T) (p ≫ i) V (geoComp k h q)).hom ((T.monoids.map a.op).hom x)) =
        germLabel e he ((germ (T := T) (p ≫ i) V' (geoComp (k ≫ neighborhoodMap a) h' q)).hom x)
      apply congrArg (germLabel e he)
      have hgeo : (Geo (p ≫ i)).fiber.map a (geoComp k h q) =
          geoComp (k ≫ neighborhoodMap a) h' q := by
        apply Over.OverMorphism.ext
        exact Category.assoc _ _ _
      have hh := (germ_w (T := T) a (geoComp k h q)).trans
        (congrArg (germ (T := T) (p ≫ i) V') hgeo)
      exact ConcreteCategory.congr_hom hh x
  commutes := fun _ _ => by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private theorem thickening_surjective {T₀ T : LogScheme.{u}} (i : LogHom T₀ T)
    (hi : IsSquareZeroThickening i) : Function.Surjective i.base := by
  letI : IsClosedImmersion i.base := hi.2.1
  have h := i.base.support_ker
  erw [i.base.isClosedEmbedding.isClosed_range.closure_eq] at h
  intro x
  erw [← Set.mem_range, ← h]
  obtain ⟨U, hu, hx, _⟩ := exists_isAffineOpen_mem_and_subset (X := T.scheme) (U := ⊤) (x := x)
    (by simp)
  erw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hu⟩) hx, i.base.ker_apply]
  apply (Scheme.mem_zeroLocus_iff _ _ _).2
  intro f hf
  have hz : f * f = 0 := by
    have hp := Ideal.mul_mem_mul hf hf
    erw [← pow_two, hi.2.2 U, Ideal.mem_bot] at hp
    exact hp
  change x ∉ (T.scheme).basicOpen f
  intro hx'
  have hf' := (Scheme.mem_basicOpen _ f x hx).1 hx'
  exact (not_isUnit_zero : ¬ IsUnit (0 : T.scheme.presheaf.stalk x))
    (by simpa only [← map_mul, hz, map_zero] using hf'.mul hf')

private theorem distinguish {T₀ T : LogScheme.{u}} (i : LogHom T₀ T)
    (hi : IsSquareZeroThickening i) (V : T.scheme.Etale)
    (e d : T.monoids.obj (op V)) (he : e * e = e)
    (h : i.app (baseChange i.base V) V (pullback.snd i.base V.hom)
      (baseChange_comm i.base V) e =
      i.app (baseChange i.base V) V (pullback.snd i.base V.hom)
        (baseChange_comm i.base V) d)
    {K : Type u} [Field K] [IsSepClosed K] (p : Spec (CommRingCat.of K) ⟶ T₀.scheme)
    (q : (Geo (p ≫ i.base)).fiber.obj V) :
    (germ (T := T) (p ≫ i.base) V q).hom d ∣
      (germ (T := T) (p ≫ i.base) V q).hom e := by
  let ϕ := (germ (T := T) (p ≫ i.base) V q).hom
  let E := ϕ e
  have hE : E * E = E := by erw [← map_mul, he]
  let f := tagProbe p i.base E hE
  obtain ⟨g, ⟨hg, hc⟩, _⟩ := hi.1 (tagLog p) (𝟙 _) f (Category.id_comp _)
  let V₀ := baseChange i.base V
  let j := pullback.snd i.base V.hom
  let q₀ : (Geo p).fiber.obj V₀ := pointHom
    (pullback.lift p q.left (Over.w q).symm) (pullback.lift_fst _ _ _)
  have hq : geoComp j (baseChange_comm i.base V) q₀ = q := by
    apply Over.OverMorphism.ext
    exact pullback.lift_snd _ _ _
  have hg₀ : 𝟙 V₀.left ≫ V₀.hom = V₀.hom ≫ g.base :=
    (Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg (V₀.hom ≫ ·) hg.symm))
  have hf₀ : (𝟙 V₀.left ≫ j) ≫ V.hom = V₀.hom ≫ f.base :=
    (congrArg (· ≫ V.hom) (Category.id_comp j)).trans (baseChange_comm i.base V)
  have h' := hc.2 V₀ V₀ V (𝟙 _) j hg₀ (baseChange_comm i.base V) hf₀
  have h'' : f.app V₀ V j (baseChange_comm i.base V) e =
      f.app V₀ V j (baseChange_comm i.base V) d := by
    erw [← h']
    exact congrArg (fun y => g.app V₀ V₀ (𝟙 _) hg₀ y) h
  have hl := congrArg (fun z => z.val.2 q₀) h''
  change germLabel E hE ((germ (T := T) (p ≫ i.base) V
    (geoComp j (baseChange_comm i.base V) q₀)).hom e) =
    germLabel E hE ((germ (T := T) (p ≫ i.base) V
    (geoComp j (baseChange_comm i.base V) q₀)).hom d) at hl
  erw [hq] at hl
  change germLabel E hE E = germLabel E hE (ϕ d) at hl
  classical
  by_contra hn
  have hpos : germLabel E hE E = 1 := if_pos (dvd_refl E)
  have hneg : germLabel E hE (ϕ d) = 0 := if_neg hn
  have hh : (1 : Label) = 0 := hpos.symm.trans (hl.trans hneg)
  exact one_ne_zero hh

private theorem idem_eq_of_dvd {M : Type*} [CommMonoid M] {a b : M}
    (ha : a * a = a) (hb : b * b = b) (h₁ : a ∣ b) (h₂ : b ∣ a) : a = b := by
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have h₁ : a * b = b := by erw [hc, ← mul_assoc, ha]
  have h₂ : b * a = a := by erw [hd, ← mul_assoc, hb]
  erw [← h₂, mul_comm, h₁]

private theorem idem_injective {T₀ T : LogScheme.{u}} (i : LogHom T₀ T)
    (hi : IsSquareZeroThickening i) (V : T.scheme.Etale)
    (e d : T.monoids.obj (op V)) (he : e * e = e) (hd : d * d = d)
    (h : i.app (baseChange i.base V) V (pullback.snd i.base V.hom)
      (baseChange_comm i.base V) e =
      i.app (baseChange i.base V) V (pullback.snd i.base V.hom)
        (baseChange_comm i.base V) d) : e = d := by
  let R : Sieve V :=
    { arrows := fun U a => (T.monoids.map a.op).hom e = (T.monoids.map a.op).hom d
      downward_closed := by
        intro U W a ha b
        exact (ConcreteCategory.congr_hom (T.monoids.map_comp a.op b.op) e).trans
          ((congrArg (T.monoids.map b.op).hom ha).trans
            (ConcreteCategory.congr_hom (T.monoids.map_comp a.op b.op) d).symm) }
  have hr (v : V.left) : ∃ (U : T.scheme.Etale) (a : U ⟶ V), R a ∧ v ∈ Set.range a.left := by
    obtain ⟨x, hx⟩ := thickening_surjective i hi (V.hom v)
    let K := SeparableClosure (T₀.scheme.residueField x)
    let p : Spec (CommRingCat.of K) ⟶ T₀.scheme :=
      Spec.map (CommRingCat.ofHom (algebraMap (T₀.scheme.residueField x) K)) ≫
        T₀.scheme.fromSpecResidueField x
    have hp : (p ≫ i.base) default = V.hom v := by
      erw [Scheme.Hom.comp_apply]
      change i.base ((T₀.scheme.fromSpecResidueField x) _) = _
      erw [Scheme.fromSpecResidueField_apply, hx]
    letI : Etale V.hom := V.prop
    obtain ⟨q, hq, hq'⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V.hom (p ≫ i.base) v hp.symm
    let Q := pointHom q hq
    let ϕ := (germ (T := T) (p ≫ i.base) V Q).hom
    have he' : ϕ e * ϕ e = ϕ e := by erw [← map_mul, he]
    have hd' : ϕ d * ϕ d = ϕ d := by erw [← map_mul, hd]
    have h' := idem_eq_of_dvd he' hd' (distinguish i hi V d e hd h.symm p Q)
      (distinguish i hi V e d he h p Q)
    obtain ⟨U, a, Q', hQ', ha⟩ :=
      germ_eq h'
    refine ⟨U, a, ha, Q'.left (default : Spec (CommRingCat.of K)), ?_⟩
    have hleft := congrArg Over.Hom.left hQ'
    change Q'.left ≫ a.left = q at hleft
    calc
      a.left (Q'.left (default : Spec (CommRingCat.of K))) =
          (Q'.left ≫ a.left) (default : Spec (CommRingCat.of K)) := rfl
      _ = q default := congrArg (fun (k : Spec (CommRingCat.of K) ⟶ V.left) => k default) hleft
      _ = v := hq' 
  choose U a ha using hr
  have hcover : Sieve.ofArrows U a ∈ T.scheme.smallEtaleTopology V := by
    erw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    intro v
    exact Set.mem_iUnion.mpr ⟨v, (ha v).2⟩
  have hR := T.scheme.smallEtaleTopology.superset_covering
    ((Sieve.generate_le_iff _ _).mpr (Presieve.ofArrows_le_iff.mpr (fun v => (ha v).1))) hcover
  exact (T.sheaf.isSheafFor R hR).isSeparatedFor.ext (fun _ _ h => h)

private theorem arrow_id {S : Scheme.{u}} (U : S.Etale) :
    arrow (𝟙 U.left) (Category.id_comp _) = 𝟙 U := by
  apply MorphismProperty.Over.Hom.ext
  rfl

private theorem arrow_comp {S : Scheme.{u}} {U V W : S.Etale}
    (a : U ⟶ V) (b : V ⟶ W) (h : (neighborhoodMap a ≫ neighborhoodMap b) ≫ W.hom = U.hom) :
    arrow (neighborhoodMap a ≫ neighborhoodMap b) h = a ≫ b := by
  apply MorphismProperty.Over.Hom.ext
  rfl

private abbrev idChart (S : Scheme.{u}) (b : Bool) : LogHom (chartLog S b) (chartLog S b) where
  base := 𝟙 S
  app V U k h := (charts S b).map (arrow k (h.trans (Category.comp_id _))).op
  sourceNaturality a k h h' := by
    let b' := arrow k (h.trans (Category.comp_id _))
    erw [← Functor.map_comp, ← op_comp]
    exact (charts S b).congr_map (congrArg Quiver.Hom.op (arrow_comp a b' _).symm)
  targetNaturality a k h h' := by
    let b' := arrow k (h.trans (Category.comp_id _))
    erw [← Functor.map_comp, ← op_comp]
    exact (charts S b).congr_map (congrArg Quiver.Hom.op (arrow_comp b' a _).symm)
  commutes k h := (chartAlpha S b).naturality (arrow k (h.trans (Category.comp_id _))).op

private abbrev changeTarget {T : LogScheme.{u}} {S : Scheme.{u}} {b c : Bool}
    (t : LogHom T (chartLog S b)) (τ : charts S c ⟶ charts S b)
    (hτ : τ ≫ chartAlpha S b = chartAlpha S c) : LogHom T (chartLog S c) where
  base := t.base
  app V U k hk := τ.app (op U) ≫ t.app V U k hk
  sourceNaturality a k h h' := by
    erw [Category.assoc, t.sourceNaturality a k h h']
  targetNaturality a k h h' := by
    erw [← Category.assoc, τ.naturality, Category.assoc, t.targetNaturality a k h h']
  commutes k h := by
    erw [Category.assoc, t.commutes k h, ← Category.assoc]
    exact congrArg (fun n => n.app _ ≫ restrictFunctions k) hτ

private abbrev foldHom {R : Type u} [CommRing R] :
    Chart R true →* Chart R false where
  toFun x := chartMk (x.val 0) (x.val 1) (x.val 2 * x.val 3) 1 x.property.1
    (by erw [mul_mul_mul_comm, x.property.2.1, x.property.2.2.1]) (one_mul _)
    (fun _ => rfl)
  map_one' := by apply chartExt; intro i; fin_cases i <;> simp [chartMk] <;> rfl
  map_mul' x y := by
    apply chartExt
    intro i
    fin_cases i
    · rfl
    · rfl
    · exact (mul_mul_mul_comm _ _ _ _).symm
    · exact (one_mul _).symm

private abbrev inclusionHom {R : Type u} [CommRing R] (left : Bool) :
    Chart R false →* Chart R true where
  toFun x := if left then
    chartMk (x.val 0) (x.val 1) (x.val 2) 1 x.property.1 x.property.2.1 (one_mul _)
      (fun h => Bool.noConfusion h)
    else
    chartMk (x.val 0) (x.val 1) 1 (x.val 2) x.property.1 (one_mul _) x.property.2.1
      (fun h => Bool.noConfusion h)
  map_one' := by
    cases left <;> apply chartExt <;> intro i <;> fin_cases i <;> rfl
  map_mul' x y := by
    cases left <;> apply chartExt <;> intro i <;> fin_cases i <;> first | rfl | exact (one_mul _).symm

private abbrev fold (S : Scheme.{u}) : charts S true ⟶ charts S false where
  app U := CommMonCat.ofHom foldHom
  naturality U V a := by
    apply ConcreteCategory.hom_ext
    intro x
    apply chartExt
    intro i
    fin_cases i
    · rfl
    · rfl
    · exact (map_mul ((Rings S).map a).hom _ _).symm
    · exact (map_one ((Rings S).map a).hom).symm

private abbrev inclusion (S : Scheme.{u}) (left : Bool) : charts S false ⟶ charts S true where
  app U := CommMonCat.ofHom (inclusionHom left)
  naturality U V a := by
    apply ConcreteCategory.hom_ext
    intro x
    cases left <;> apply chartExt <;> intro i <;> fin_cases i <;>
      first | rfl | exact (map_one ((Rings S).map a).hom).symm

private theorem fold_alpha (S : Scheme.{u}) :
    fold S ≫ chartAlpha S false = chartAlpha S true := by
  ext U x
  change x.val 0 * (x.val 2 * x.val 3) * 1 = x.val 0 * x.val 2 * x.val 3
  erw [mul_one, mul_assoc]

private theorem inclusion_alpha (S : Scheme.{u}) (left : Bool) :
    inclusion S left ≫ chartAlpha S true = chartAlpha S false := by
  ext U x
  have h := x.property.2.2.2 rfl
  cases left
  · change x.val 0 * 1 * x.val 2 = x.val 0 * x.val 2 * x.val 3
    erw [h, mul_one, mul_one]
  · change x.val 0 * x.val 2 * 1 = x.val 0 * x.val 2 * x.val 3
    erw [h]

private theorem inclusion_fold (S : Scheme.{u}) (left : Bool) :
    inclusion S left ≫ fold S = 𝟙 _ := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  change foldHom (inclusionHom left x) = x
  have h := x.property.2.2.2 rfl
  cases left <;> apply chartExt <;> intro i <;> fin_cases i <;>
    first | rfl | exact one_mul _ | exact mul_one _ | exact h.symm

private abbrev chartHom (S : Scheme.{u}) {b c : Bool} (τ : charts S c ⟶ charts S b)
    (hτ : τ ≫ chartAlpha S b = chartAlpha S c) :
    LogHom (chartLog S b) (chartLog S c) :=
  changeTarget (idChart S b) τ hτ

private abbrev collapse (S : Scheme.{u}) : LogHom (chartLog S false) (chartLog S true) :=
  chartHom S (fold S) (fold_alpha S)

private abbrev split (S : Scheme.{u}) (left : Bool) : LogHom (chartLog S true) (chartLog S false) :=
  chartHom S (inclusion S left) (inclusion_alpha S left)

private theorem chartHom_app_id (S : Scheme.{u}) {b c : Bool}
    (τ : charts S c ⟶ charts S b) (hτ : τ ≫ chartAlpha S b = chartAlpha S c)
    (U : S.Etale) :
    (chartHom S τ hτ).app U U (𝟙 U.left) (by simp [chartHom, changeTarget, idChart]) =
      τ.app (op U) := by
  change τ.app (op U) ≫ (charts S b).map (arrow (𝟙 _) _).op = _
  erw [arrow_id, op_id, (charts S b).map_id, Category.comp_id]

private theorem compChart_iff {T : LogScheme.{u}} {S : Scheme.{u}} {b c : Bool}
    (q : LogHom T (chartLog S b)) (t : LogHom T (chartLog S c))
    (τ : charts S c ⟶ charts S b) (hτ : τ ≫ chartAlpha S b = chartAlpha S c) :
    CompEq q (chartHom S τ hτ) t ↔
    q.base = t.base ∧ ∀ (V : T.scheme.Etale) (U : S.Etale) (k : V.left ⟶ U.left)
      (hk : k ≫ U.hom = V.hom ≫ q.base) (hk' : k ≫ U.hom = V.hom ≫ t.base),
      τ.app (op U) ≫ q.app V U k hk = t.app V U k hk' := by
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨by simpa [chartHom, changeTarget, idChart] using hb, ?_⟩
    intro V U k hk hk'
    have hh := h V U U k (𝟙 _) hk (by simp [chartHom, changeTarget, idChart]) (by simpa using hk')
    erw [chartHom_app_id] at hh
    refine hh.trans ?_
    congr 1
  · rintro ⟨hb, h⟩
    refine ⟨by simpa [chartHom, changeTarget, idChart] using hb, ?_⟩
    intro V U W k l hk hl hkl
    let a : U ⟶ W := arrow l (hl.trans (Category.comp_id _))
    change (τ.app (op W) ≫ (charts S b).map a.op) ≫ q.app V U k hk = _
    have hk₁ : (k ≫ neighborhoodMap a) ≫ W.hom = V.hom ≫ q.base :=
      hkl.trans (congrArg (V.hom ≫ ·) hb.symm)
    erw [Category.assoc, q.targetNaturality a k hk hk₁]
    exact h V W (k ≫ l) hk₁ hkl

private theorem collapse_cancel {T : LogScheme.{u}} {S : Scheme.{u}}
    (a b : LogHom T (chartLog S false)) (c : LogHom T (chartLog S true))
    (ha : CompEq a (collapse S) c) (hb : CompEq b (collapse S) c) : a = b := by
  have h₁ := (compChart_iff a c (fold S) (fold_alpha S)).mp ha
  have h₂ := (compChart_iff b c (fold S) (fold_alpha S)).mp hb
  have he : a.base = b.base := h₁.1.trans h₂.1.symm
  cases a
  cases b
  dsimp at he
  cases he
  congr 1
  funext V U k hk
  have hx := (h₁.2 V U k hk (by erw [← h₁.1]; exact hk)).trans
    (h₂.2 V U k hk (by erw [← h₂.1]; exact hk)).symm
  have hg := congrArg (fun m => (inclusion S true).app (op U) ≫ m) hx
  have hApp := congrArg (fun n => n.app (op U)) (inclusion_fold S true)
  change (inclusion S true).app (op U) ≫ (fold S).app (op U) = 𝟙 _ at hApp
  erw [← Category.assoc, ← Category.assoc, hApp, Category.id_comp, Category.id_comp] at hg
  exact hg

private theorem comp_idChart {T : LogScheme.{u}} {S : Scheme.{u}} {b : Bool}
    (a : LogHom T (chartLog S b)) : CompEq a (idChart S b) a := by
  refine ⟨Category.comp_id _, ?_⟩
  intro V U W k l hk hl hkl
  exact a.targetNaturality (arrow l (hl.trans (Category.comp_id _))) k hk hkl

private theorem split_collapse (S : Scheme.{u}) (left : Bool) :
    CompEq (collapse S) (split S left) (idChart S false) := by
  apply (compChart_iff (collapse S) (idChart S false) (inclusion S left)
    (inclusion_alpha S left)).mpr
  refine ⟨rfl, ?_⟩
  intro V U k hk hk'
  change (inclusion S left).app (op U) ≫
    ((fold S).app (op U) ≫ (idChart S false).app V U k hk') = _
  erw [← Category.assoc, ← NatTrans.comp_app, inclusion_fold, NatTrans.id_app, Category.id_comp]

private abbrev leftIdem {R : Type u} [CommRing R] (a : R) (h : a * a = a) : Chart R true :=
  chartMk 1 1 a 1 (one_mul _) h (one_mul _) (fun h => Bool.noConfusion h)

private abbrev rightIdem {R : Type u} [CommRing R] (a : R) (h : a * a = a) : Chart R true :=
  chartMk 1 1 1 a (one_mul _) (one_mul _) h (fun h => Bool.noConfusion h)

private theorem leftIdem_idem {R : Type u} [CommRing R] (a : R) (h : a * a = a) :
    leftIdem a h * leftIdem a h = leftIdem a h := by
  apply chartExt
  intro i
  fin_cases i <;> first | exact one_mul _ | exact h

private theorem rightIdem_idem {R : Type u} [CommRing R] (a : R) (h : a * a = a) :
    rightIdem a h * rightIdem a h = rightIdem a h := by
  apply chartExt
  intro i
  fin_cases i <;> first | exact one_mul _ | exact h

private theorem fold_idem {R : Type u} [CommRing R] (a : R) (h : a * a = a) :
    foldHom (leftIdem a h) = foldHom (rightIdem a h) := by
  apply chartExt
  intro i
  fin_cases i <;> first | rfl | exact (mul_one a).trans (one_mul a).symm

private theorem fold_invariant {R : Type u} [CommRing R] {M : Type*} [Monoid M]
    (a : Chart R true →* M)
    (h : ∀ (b : R) (hb : b * b = b), a (leftIdem b hb) = a (rightIdem b hb))
    (x : Chart R true) : a (inclusionHom true (foldHom x)) = a x := by
  let y : Chart R true := chartMk (x.val 0) (x.val 1) (x.val 2) 1
    x.property.1 x.property.2.1 (one_mul _) (fun h => Bool.noConfusion h)
  let b := x.val 3
  have hb := x.property.2.2.1
  have h₁ : y * leftIdem b hb = inclusionHom true (foldHom x) := by
    apply chartExt
    intro k
    fin_cases k <;> first | rfl | exact mul_one _
  have h₂ : y * rightIdem b hb = x := by
    apply chartExt
    intro k
    fin_cases k <;> first | exact mul_one _ | exact one_mul _
  erw [← h₁, ← h₂, map_mul, map_mul, h b hb]

private theorem collapse_etale (S : Scheme.{u}) : IsKatoLogEtale (collapse S) := by
  refine ⟨inferInstanceAs (LocallyOfFinitePresentation (𝟙 S)), ?_⟩
  intro T₀ T i s t hi hs
  obtain ⟨d, hd₁, hd₂⟩ := hs
  let g := changeTarget t (inclusion S true) (inclusion_alpha S true)
  have h₁ := (compChart_iff s d (fold S) (fold_alpha S)).mp hd₁
  have hgt : CompEq g (collapse S) t := by
    apply (compChart_iff g t (fold S) (fold_alpha S)).mpr
    refine ⟨rfl, ?_⟩
    intro V U k hk hk'
    apply ConcreteCategory.hom_ext
    intro x
    apply fold_invariant (t.app V U k hk').hom _ x
    intro b hb
    let V₀ := baseChange i.base V
    let p := pullback.snd i.base V.hom
    let hk₀ : p ≫ V.hom = V₀.hom ≫ i.base := baseChange_comm i.base V
    have hdk : (p ≫ k) ≫ U.hom = V₀.hom ≫ d.base := by
      erw [Category.assoc, hk', ← Category.assoc, hk₀, Category.assoc, hd₂.1]
      rfl
    apply idem_injective i hi V
    · change t.app V U k hk' (leftIdem b hb) * t.app V U k hk' (leftIdem b hb) = _
      erw [← map_mul, leftIdem_idem]
    · change t.app V U k hk' (rightIdem b hb) * t.app V U k hk' (rightIdem b hb) = _
      erw [← map_mul, rightIdem_idem]
    · change (t.app V U k hk' ≫ i.app V₀ V p hk₀) (leftIdem b hb) =
        (t.app V U k hk' ≫ i.app V₀ V p hk₀) (rightIdem b hb)
      erw [hd₂.2 V₀ V U p k hk₀ hk' hdk]
      erw [← h₁.2 V₀ U (p ≫ k) (by rwa [h₁.1]) hdk]
      exact congrArg (fun z => s.app V₀ U (p ≫ k) (by rwa [h₁.1]) z) (fold_idem b hb)
  refine ⟨g, ⟨?_, hgt⟩, ?_⟩
  · refine ⟨hd₂.1.trans h₁.1.symm, ?_⟩
    intro V U W k l hk hl hkl
    have hkl' : (k ≫ l) ≫ W.hom = V.hom ≫ d.base := by rwa [← h₁.1]
    change ((inclusion S true).app (op W) ≫ t.app U W l hl) ≫ i.app V U k hk = _
    erw [Category.assoc, hd₂.2 V U W k l hk hl hkl', ← h₁.2 V W (k ≫ l) hkl hkl',
      ← Category.assoc, ← NatTrans.comp_app, inclusion_fold, NatTrans.id_app, Category.id_comp]
  · intro z hz
    exact collapse_cancel z g t hz.2 hgt

private theorem chart_counterexample
    (hm : type_of% @OMA.S_mo_129686.main.{u,v}) : False := by
  let S : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} (ZMod 3)))
  let X := chartLog S false
  let Y := chartLog S true
  let f : ∀ _ : PUnit.{v+1}, LogHom X Y := fun _ => collapse S
  let s : ∀ _ : PUnit.{v+1}, LogHom X X := fun _ => idChart S false
  have hm' : IsMatching f s := by
    intro j k T a b h
    obtain ⟨c, ha, hb⟩ := h
    obtain rfl := collapse_cancel a b c ha hb
    exact ⟨a, comp_idChart a, comp_idChart a⟩
  have hsurj : ∀ y : Y.scheme, ∃ (j : PUnit.{v+1}) (x : X.scheme), (f j).base x = y :=
    fun y => ⟨PUnit.unit, y, rfl⟩
  obtain ⟨g, _, hu⟩ := hm (ι := PUnit.{v+1}) (Y := Y) (Z := X) (X := fun _ => X)
    f (fun _ => collapse_etale S) hsurj s hm' 
  have he : split S true = split S false := (hu _ (fun _ => split_collapse S true)).trans
    (hu _ (fun _ => split_collapse S false)).symm
  let U := topObj S
  have hra := chartHom_app_id S (inclusion S true) (inclusion_alpha S true) U
  have hrb := chartHom_app_id S (inclusion S false) (inclusion_alpha S false) U
  have hh : (inclusion S true).app (op U) = (inclusion S false).app (op U) := by
    erw [← hra, ← hrb]
    congr 1
  let R := (Rings S).obj (op U)
  let z : Chart R false := chartMk 1 1 0 1 (one_mul _) (zero_mul _) (one_mul _) (fun _ => rfl)
  have hc := congrArg (fun m => (m z).val 2) hh
  change (0 : R) = 1 at hc
  haveI : Nontrivial R := (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} (ZMod 3)))).commRingCatIsoToRingEquiv.nontrivial
  exact zero_ne_one hc

end

end LogEtaleCounterexample
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129686.main) :=
  OMA.LogEtaleCounterexample.chart_counterexample
