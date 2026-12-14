import OMAStatements.S_mo_106296

/-
Crux. For every scheme X : Scheme.{u}, every algebraically closed field K : Type u,
every morphism f : Spec K ⟶ X, every group scheme S over Spec K, every homomorphism j
from S to the base change along f of the constant two-element group scheme over X
whose underlying scheme map is a monomorphism, and every natural number r, if for
every scheme Y over Spec K the group Hom(Y, S) is multiplicatively equivalent to
Fin r → Γ(Y, ⊤)ˣ, then r = 0.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open OMA.S_mo_106296
open scoped MonObj

universe u
namespace DiscreteTwo

abbrev Two := ULift.{u} (Multiplicative (ZMod 2))

noncomputable abbrev model (X : Scheme.{u}) : Over X :=
  Over.mk (Sigma.desc (fun _ : Two.{u} ↦ 𝟙 X))

noncomputable def label (X : Scheme.{u}) : LocallyConstant (model X).left Two.{u} where
  toFun x := ((sigmaMk (fun _ : Two.{u} ↦ X)).symm x).1
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro i
    let m := sigmaMk (fun _ : Two.{u} ↦ X)
    have hf : (fun x ↦ (m.symm x).1) ⁻¹' {i} = Set.range (Sigma.ι (fun _ : Two.{u} ↦ X) i) := by
      apply Set.ext
      intro x
      obtain ⟨⟨j, y⟩, rfl⟩ := m.surjective x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Homeomorph.symm_apply_apply,
        Set.mem_range]
      change j = i ↔ ∃ z, Sigma.ι (fun _ : Two.{u} ↦ X) i z = m ⟨j, y⟩
      rw [show m ⟨j, y⟩ = Sigma.ι (fun _ : Two.{u} ↦ X) j y from sigmaMk_mk _ _ _]
      simp only [sigmaι_eq_iff]
      constructor
      · rintro rfl
        exact ⟨y, rfl⟩
      · rintro ⟨z, h⟩
        exact (congrArg Sigma.fst h).symm
    change IsOpen ((fun x ↦ (m.symm x).1) ⁻¹' {i})
    rw [hf]
    exact (Sigma.ι (fun _ : Two.{u} ↦ X) i).isOpenEmbedding.isOpen_range

@[simp] lemma label_ι (X : Scheme.{u}) (i : Two.{u}) (x : X) :
    label X (Sigma.ι (fun _ : Two.{u} ↦ X) i x) = i := by
  change ((sigmaMk (fun _ : Two.{u} ↦ X)).symm (Sigma.ι (fun _ : Two.{u} ↦ X) i x)).1 = i
  rw [← sigmaMk_mk, Homeomorph.symm_apply_apply]

private lemma restrict_to_label {X : Scheme.{u}} {Y : Over X} (p : Y ⟶ model X)
    (V : Y.left.Opens) (i : Two.{u}) (h : ∀ y ∈ V, label X (p.left y) = i) :
    V.ι ≫ p.left = V.ι ≫ Y.hom ≫ Sigma.ι (fun _ : Two.{u} ↦ X) i := by
  have hV : Set.range (V.ι ≫ p.left) ⊆ Set.range (Sigma.ι (fun _ : Two.{u} ↦ X) i) := by
    rintro _ ⟨y, rfl⟩
    have hy := h y.1 y.2
    obtain ⟨⟨j, z⟩, hz⟩ := (sigmaMk (fun _ : Two.{u} ↦ X)).surjective (p.left y.1)
    rw [sigmaMk_mk] at hz
    rw [← hz, label_ι] at hy
    exact ⟨z, by
      change Sigma.ι (fun _ : Two.{u} ↦ X) i z = p.left y.1
      simpa only [hy] using hz⟩
  let m := IsOpenImmersion.lift (Sigma.ι (fun _ : Two.{u} ↦ X) i) (V.ι ≫ p.left) hV
  have hm : m ≫ Sigma.ι (fun _ : Two.{u} ↦ X) i = V.ι ≫ p.left :=
    IsOpenImmersion.lift_fac _ _ _
  have hm' := congrArg (fun g ↦ g ≫ (model X).hom) hm
  have hi : Sigma.ι (fun _ : Two.{u} ↦ X) i ≫ (model X).hom = 𝟙 X :=
    Sigma.ι_desc _ _
  rw [Category.assoc, hi, Category.comp_id, Category.assoc, Over.w] at hm'
  rw [← hm, hm', Category.assoc]

private def fiber {Y : Scheme.{u}} (g : LocallyConstant Y Two.{u}) (i : Two.{u}) : Y.Opens :=
  ⟨{y | g y = i}, g.isLocallyConstant.isOpen_fiber i⟩

private noncomputable def fiberColimit {Y : Scheme.{u}} (g : LocallyConstant Y Two.{u}) :
    IsColimit (Cofan.mk Y (fun i : Two.{u} ↦ (fiber g i).ι)) := by
  apply Nonempty.some
  apply nonempty_isColimit_cofanMk_of
  · simp only [Scheme.Opens.opensRange_ι]
    ext x
    simp only [TopologicalSpace.Opens.mem_iSup, SetLike.mem_coe, Set.mem_univ,
      iff_true]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨g x, rfl⟩⟩
  · intro i j hij
    simp only [Function.onFun_apply, Scheme.Opens.opensRange_ι]
    change Disjoint (fiber g i) (fiber g j)
    rw [disjoint_iff]
    ext x
    change (g x = i ∧ g x = j) ↔ False
    exact ⟨fun ⟨hi, hj⟩ ↦ hij (hi.symm.trans hj), False.elim⟩

noncomputable def labelEquiv (X : Scheme.{u}) (Y : Over X) :
    (Y ⟶ model X) ≃ LocallyConstant Y.left Two.{u} :=
  Equiv.ofBijective (fun p ↦ (label X).comap p.left.base.hom) (by
    constructor
    · intro p q hpq
      apply Over.OverMorphism.ext
      let g := (label X).comap p.left.base.hom
      apply (fiberColimit g).hom_ext
      rintro ⟨i⟩
      have hp := restrict_to_label p (fiber g i) i (fun _ hy ↦ hy)
      have hq := restrict_to_label q (fiber g i) i (fun y hy ↦
        (congrArg (fun h : LocallyConstant Y.left Two.{u} ↦ h y) hpq).symm.trans hy)
      exact hp.trans hq.symm
    · intro g
      let d := fiberColimit g
      let a : ∀ i : Two.{u}, (fiber g i).toScheme ⟶ (model X).left :=
        fun i ↦ (fiber g i).ι ≫ Y.hom ≫ Sigma.ι (fun _ : Two.{u} ↦ X) i
      let p := d.desc (Cofan.mk _ a)
      have hp (i : Two.{u}) : (fiber g i).ι ≫ p = a i := d.fac (Cofan.mk _ a) ⟨i⟩
      have hbase : p ≫ (model X).hom = Y.hom := by
        apply d.hom_ext
        rintro ⟨i⟩
        change (fiber g i).ι ≫ (p ≫ (model X).hom) = (fiber g i).ι ≫ Y.hom
        rw [← Category.assoc, hp]
        simp [a, model]
      refine ⟨Over.homMk p hbase, ?_⟩
      apply LocallyConstant.ext
      intro y
      let z : (fiber g (g y)).toScheme := ⟨y, rfl⟩
      have hz := congrArg (fun k : (fiber g (g y)).toScheme ⟶ (model X).left ↦ k z) (hp (g y))
      change label X (p y) = g y
      rw [show p y = Sigma.ι (fun _ : Two.{u} ↦ X) (g y) (Y.hom y) by
        change ((_ ≫ p) : (fiber g (g y)).toScheme ⟶ _) z = (a (g y)) z at hz
        exact hz]
      apply label_ι)

noncomputable def functor (X : Scheme.{u}) : (Over X)ᵒᵖ ⥤ CommGrpCat where
  obj Y := CommGrpCat.of (LocallyConstant Y.unop.left Two.{u})
  map f := CommGrpCat.ofHom (LocallyConstant.comapMonoidHom f.unop.left.base.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def repr (X : Scheme.{u}) :
    (functor X ⋙ CategoryTheory.forget _).RepresentableBy (model X) where
  homEquiv := labelEquiv X _
  homEquiv_comp f g := rfl

noncomputable def groupObj (X : Scheme.{u}) : CommGrpObj (model X) :=
  CommGrpObj.ofRepresentableBy _ (functor X) (repr X)

noncomputable def group (X : Scheme.{u}) : OMA.S_mo_106296.GroupScheme X :=
  letI := (groupObj X).toGrpObj
  Grp.mk (model X)

instance (X : Scheme.{u}) : IsCommMonObj (group X).X :=
  (groupObj X).toIsCommMonObj

noncomputable def points (X : Scheme.{u}) (Y : Over X) :
    (Y ⟶ (group X).X) ≃* LocallyConstant Y.left Two.{u} :=
  Iso.groupIsoToMulEquiv ((yonedaGrpObjIsoOfRepresentableBy (model X)
    (functor X ⋙ forget₂ CommGrpCat GrpCat) (repr X)).app (op Y))

lemma smooth (X : Scheme.{u}) : Smooth (group X).X.hom := by
  let d : (∐ fun _ : Two.{u} ↦ X) ⟶ X := Sigma.desc (fun _ ↦ 𝟙 X)
  change Smooth d
  letI : IsZariskiLocalAtSource (@Smooth.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ RingHom.Smooth inferInstance
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth.{u})
    (f := d) (sigmaOpenCover (fun _ : Two.{u} ↦ X))
  intro i
  change Smooth (Sigma.ι (fun _ : Two.{u} ↦ X) i ≫ d)
  rw [show Sigma.ι (fun _ : Two.{u} ↦ X) i ≫ d = 𝟙 X from Sigma.ι_desc _ _]
  infer_instance

lemma quasiCompact (X : Scheme.{u}) : QuasiCompact (group X).X.hom := by
  let d : (∐ fun _ : Two.{u} ↦ X) ⟶ X := Sigma.desc (fun _ ↦ 𝟙 X)
  change QuasiCompact d
  constructor
  intro U _ hU
  have h : d ⁻¹' U = ⋃ i : Two.{u}, (Sigma.ι (fun _ : Two.{u} ↦ X) i) '' U := by
    have hι (i : Two.{u}) : Sigma.ι (fun _ : Two.{u} ↦ X) i ≫ d = 𝟙 X :=
      Sigma.ι_desc _ _
    apply Set.ext
    intro z
    obtain ⟨⟨i, x⟩, rfl⟩ := (sigmaMk (fun _ : Two.{u} ↦ X)).surjective z
    rw [sigmaMk_mk]
    constructor
    · intro hx
      refine Set.mem_iUnion.mpr ⟨i, x, ?_, rfl⟩
      change (Sigma.ι (fun _ : Two.{u} ↦ X) i ≫ d) x ∈ U at hx
      rwa [hι] at hx
    · intro hz
      obtain ⟨j, y, hy, he⟩ := Set.mem_iUnion.mp hz
      rw [← he]
      change (Sigma.ι (fun _ : Two.{u} ↦ X) j ≫ d) y ∈ U
      rwa [hι]
  rw [h]
  exact isCompact_iUnion fun i ↦ hU.image (Sigma.ι (fun _ : Two.{u} ↦ X) i).continuous

lemma two_mul_self (x : Two.{u}) : x * x = 1 := by
  apply ULift.ext
  change x.down.toAdd + x.down.toAdd = (0 : ZMod 2)
  exact (show ∀ a : ZMod 2, a + a = 0 by decide) x.down.toAdd

lemma points_mul_self {X : Scheme.{u}} {Y : Over X} (x : Y ⟶ (group X).X) : x * x = 1 := by
  apply (points X Y).injective
  rw [map_mul, map_one]
  exact LocallyConstant.ext fun y ↦ two_mul_self ((points X Y) x y)

noncomputable def basePoints {X B : Scheme.{u}} (f : B ⟶ X) (G : GroupScheme X) (Y : Over B) :
    ((Over.map f).obj Y ⟶ G.X) ≃* (Y ⟶ ((baseChange f).obj G).X) where
  toEquiv := (Over.mapPullbackAdj f).homEquiv Y G.X
  map_mul' p q := by
    letI : GrpObj ((Over.pullback f).obj G.X) := ((baseChange f).obj G).grp
    change (Over.mapPullbackAdj f).homEquiv Y G.X (p * q) =
      (Over.mapPullbackAdj f).homEquiv Y G.X p * (Over.mapPullbackAdj f).homEquiv Y G.X q
    simp only [Adjunction.homEquiv_unit, Functor.map_mul]
    exact ((yonedaMonObj _).map ((Over.mapPullbackAdj f).unit.app Y).op).hom.map_mul _ _

lemma terminal_points {X : Scheme.{u}} {A Y : Over X} [IsIso A.hom] :
    Subsingleton (Y ⟶ A) := by
  constructor
  intro p q
  apply Over.OverMorphism.ext
  apply (cancel_mono A.hom).mp
  rw [Over.w p, Over.w q]

lemma trivial_base_iso {X B : Scheme.{u}} (f : B ⟶ X) :
    IsIso (((baseChange f).obj (Grp.trivial (Over X))).X.hom) := by
  change IsIso (pullback.snd (𝟙 X) f)
  infer_instance

lemma trivial_torus (X : Scheme.{u}) : IsTorus (Grp.trivial (Over X)) := by
  refine ⟨⊤, Scheme.fpqcTopology.top_mem _, ?_⟩
  intro B f _
  haveI := trivial_base_iso f
  refine ⟨0, fun Y ↦ ?_, ?_⟩
  · haveI : Subsingleton (Y ⟶ ((baseChange f).obj (Grp.trivial (Over X))).X) := terminal_points
    exact
      { toFun := fun _ _ ↦ 1
        invFun := fun _ ↦ 1
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }
  · intro Y Z g p j
    exact Fin.elim0 j

lemma kernel_points {X : Scheme.{u}} {A B Q : GroupScheme X} (i : A ⟶ B) (q : B ⟶ Q)
    (h : IsQuotient i q) (Y : Over X) (b : Y ⟶ B.X)
    (hb : b ≫ q.hom.hom = 1) :
    ∃ a : Y ⟶ A.X, a ≫ i.hom.hom = b := by
  have hpb := h.2.2.2
  have w : b.left ≫ schemeHom q = Y.hom ≫ η[Q.X].left := by
    exact congrArg Over.Hom.left hb
  let a : Y ⟶ A.X := Over.homMk (hpb.lift b.left Y.hom w) (hpb.lift_snd _ _ _)
  exact ⟨a, Over.OverMorphism.ext (hpb.lift_fst _ _ _)⟩

noncomputable def specRingEquiv (K : Type u) [CommRing K] :
    Γ(Spec (.of K), ⊤) ≃+* K :=
  (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv

lemma series_no_two_torsion {X : Scheme.{u}} {G : GroupScheme X} (h : HasAdditiveSeries G)
    {K : Type u} [Field K] [CharZero K] (f : Spec (.of K) ⟶ X)
    (p : Over.mk f ⟶ G.X) (hp : p * p = 1) : p = 1 := by
  induction h with
  | @trivial G h =>
    obtain ⟨e⟩ := h
    haveI : IsIso G.X.hom := by
      let e' : G.X.left ≅ X := (Grp.forget (Over X) ⋙ Over.forget X).mapIso e
      have he : e'.hom ≫ (𝟙 X) = G.X.hom := Over.w e.hom.hom.hom
      rw [Category.comp_id] at he
      exact he ▸ ⟨⟨e'.inv, e'.hom_inv_id, e'.inv_hom_id⟩⟩
    exact (terminal_points (Y := Over.mk f) (A := G.X)).elim _ _
  | @step A B Q i q hA hq hadd ih =>
    let qPt := IsMonHom.monoidHom q.hom.hom (Over.mk f)
    have hpq : qPt p * qPt p = 1 := by rw [← map_mul, hp, map_one]
    obtain ⟨e, _⟩ := hadd
    have hh : e (Over.mk f) (qPt p) * e (Over.mk f) (qPt p) = 1 := by
      rw [← map_mul, hpq, map_one]
    let x := (e (Over.mk f) (qPt p)).toAdd
    have hsum : specRingEquiv K (x + x) = specRingEquiv K 0 :=
      congrArg (fun a ↦ specRingEquiv K a.toAdd) hh
    rw [map_add, map_zero] at hsum
    have hzero : specRingEquiv K x = 0 := add_self_eq_zero.mp hsum
    have hq1 : qPt p = 1 := by
      apply (e (Over.mk f)).injective
      rw [map_one]
      change x = 0
      exact (specRingEquiv K).injective (by rw [map_zero]; exact hzero)
    obtain ⟨a, ha⟩ := kernel_points i q hq (Over.mk f) p hq1
    let iPt := IsMonHom.monoidHom i.hom.hom (Over.mk f)
    have hinj : Function.Injective iPt := by
      intro x y hxy
      apply Over.OverMorphism.ext
      haveI : Mono (schemeHom i) := hq.2.2.2.mono_fst_of_mono
      apply (cancel_mono (schemeHom i)).mp
      exact congrArg Over.Hom.left hxy
    change iPt a = p at ha
    have ha2 : a * a = 1 := hinj (by rw [map_mul, ha, hp, map_one])
    rw [← ha, ih a ha2, map_one]

lemma base_points_mul_self {X B : Scheme.{u}} (f : B ⟶ X) (Y : Over B)
    (p : Y ⟶ ((baseChange f).obj (group X)).X) : p * p = 1 := by
  let e := basePoints f (group X) Y
  apply e.symm.injective
  rw [map_mul, map_one]
  exact points_mul_self (e.symm p)

lemma units_square {K : Type u} [Field K] [IsAlgClosed K] (x : Γ(Spec (.of K), ⊤)ˣ) :
    ∃ y : Γ(Spec (.of K), ⊤)ˣ, y * y = x := by
  let e := Units.mapEquiv (specRingEquiv K).toMulEquiv
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e x : K) (n := 2) zero_lt_two
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0)] at hz
    exact (e x).ne_zero hz.symm
  refine ⟨e.symm (Units.mk0 z hz0), e.injective ?_⟩
  rw [map_mul, e.apply_symm_apply]
  apply Units.ext
  exact (pow_two z).symm.trans hz

lemma units_nontrivial (K : Type u) [Field K] [IsAlgClosed K] :
    ∃ v : Γ(Spec (.of K), ⊤)ˣ, v ≠ 1 := by
  classical
  obtain ⟨z, hz⟩ := ({0, 1} : Finset K).exists_notMem
  have hz' : z ≠ 0 ∧ z ≠ 1 := by simpa using hz
  let e := Units.mapEquiv (specRingEquiv K).toMulEquiv
  refine ⟨e.symm (Units.mk0 z hz'.1), ?_⟩
  intro he
  have h' : Units.mk0 z hz'.1 = 1 := e.symm.injective (by rwa [map_one])
  exact hz'.2 (congrArg (fun a : Kˣ ↦ (a : K)) h')

lemma split_mono_rank_zero {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]
    (f : Spec (.of K) ⟶ X) (S : GroupScheme (Spec (.of K)))
    (j : S ⟶ (baseChange f).obj (group X)) (hmono : Mono (schemeHom j))
    (r : ℕ)
    (e : ∀ Y : Over (Spec (.of K)), (Y ⟶ S.X) ≃* (Fin r → (Γ(Y.left, ⊤))ˣ)) :
    r = 0 := by
  classical
  let Y : Over (Spec (.of K)) := Over.mk (𝟙 _)
  let jPt := IsMonHom.monoidHom j.hom.hom Y
  have hj (p : Y ⟶ S.X) : jPt p = 1 := by
    have hs (a : Fin r) : ∃ b, b * b = e Y p a := units_square (e Y p a)
    choose b hb using hs
    let w := (e Y).symm b
    have hw : w * w = p := by
      apply (e Y).injective
      rw [map_mul, (e Y).apply_symm_apply]
      exact funext hb
    rw [← hw, map_mul]
    exact base_points_mul_self f Y (jPt w)
  have hsub : ∀ p : Y ⟶ S.X, p = 1 := by
    intro p
    have hEq : jPt p = jPt 1 := (hj p).trans (map_one jPt).symm
    apply Over.OverMorphism.ext
    apply (cancel_mono (schemeHom j)).mp
    exact congrArg Over.Hom.left hEq
  by_contra h
  let a : Fin r := ⟨0, Nat.pos_of_ne_zero h⟩
  obtain ⟨v, hv⟩ := units_nontrivial K
  let p := (e Y).symm (fun _ ↦ v)
  apply hv
  have hEq := congrArg (fun p ↦ e Y p a) (hsub p)
  simpa [p] using hEq

lemma maximal (X : Scheme.{u}) :
    IsMaximalTorus (default : Grp.trivial (Over X) ⟶ group X) := by
  let i : Grp.trivial (Over X) ⟶ group X := default
  refine ⟨?_, trivial_torus X, ?_⟩
  · let m : X ⟶ (group X).X.left := schemeHom i
    have hi : m ≫ (group X).X.hom = 𝟙 X := Over.w i.hom.hom
    change Mono m
    constructor
    intro W p q h
    calc
      p = (p ≫ m) ≫ (group X).X.hom := by rw [Category.assoc, hi, Category.comp_id]
      _ = (q ≫ m) ≫ (group X).X.hom := by rw [h]
      _ = q := by rw [Category.assoc, hi, Category.comp_id]
  · intro x
    dsimp only
    intro S j k hsplit hmono _
    obtain ⟨r, e, _⟩ := hsplit
    obtain rfl := split_mono_rank_zero (geometricPoint x) S j hmono r e
    have hS (Y : Over _) : Subsingleton (Y ⟶ S.X) :=
      (e Y).injective.subsingleton
    let A := (baseChange (geometricPoint x)).obj (Grp.trivial (Over X))
    haveI : IsIso A.X.hom := trivial_base_iso (geometricPoint x)
    let invk : S ⟶ ((baseChange (geometricPoint x)).obj (Grp.trivial (Over X))) :=
      (default : S ⟶ Grp.trivial _) ≫ default
    refine ⟨⟨invk, ?_, ?_⟩⟩
    · apply (Grp.forget _).map_injective
      exact (terminal_points (Y := A.X) (A := A.X)).elim _ _
    · apply (Grp.forget _).map_injective
      exact (hS S.X).elim _ _

end DiscreteTwo

open DiscreteTwo

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106296.main) := by
  intro h
  let K := ULift ℂ
  haveI : CharZero K := (ULift.ringEquiv : K ≃+* ℂ).toRingHom.charZero
  let X := Spec (.of K)
  let G := group X
  let T := Grp.trivial (Over X)
  let i : T ⟶ G := default
  haveI : Smooth G.X.hom := smooth X
  haveI : QuasiCompact G.X.hom := quasiCompact X
  obtain ⟨U, hU, Q, q, hq, hs⟩ := h X (𝟙 X) G T i (maximal X)
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).mp hU
  have hUt : U = ⊤ := top_unique (fun y _ ↦ by rwa [Subsingleton.elim y x])
  haveI : IsIso U.ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (U.opensRange_ι.trans hUt)
  let f : X ⟶ U.toScheme := inv U.ι
  let Y := Over.mk f
  let e := (basePoints U.ι G Y).symm.trans (points X ((Over.map U.ι).obj Y))
  let p := e.symm (LocallyConstant.const _ ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩)
  have hp : p ≠ 1 := by
    intro h1
    have hh := congrArg (fun t ↦ (e t x).down.toAdd) h1
    change ((e (e.symm _)) x).down.toAdd = ((e 1) x).down.toAdd at hh
    rw [e.apply_symm_apply, e.map_one] at hh
    change (1 : ZMod 2) = 0 at hh
    exact one_ne_zero hh
  let qPt := IsMonHom.monoidHom q.hom.hom Y
  have hp2 : p * p = 1 := base_points_mul_self U.ι Y p
  have hq2 : qPt p * qPt p = 1 := by rw [← map_mul, hp2, map_one]
  have hq1 : qPt p = 1 := series_no_two_torsion hs f (qPt p) hq2
  obtain ⟨a, ha⟩ := kernel_points ((baseChange U.ι).map i) q hq Y p hq1
  let A := (baseChange U.ι).obj T
  haveI : IsIso A.X.hom := trivial_base_iso U.ι
  have ha1 : a = 1 := (terminal_points (Y := Y) (A := A.X)).elim _ _
  apply hp
  rw [← ha, ha1]
  exact map_one (IsMonHom.monoidHom ((baseChange U.ι).map i).hom.hom Y)
