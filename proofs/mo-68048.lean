import OMAStatements.S_mo_68048

/- Crux (Lang surjectivity). For every finite field k of universe u, and every
group scheme G over Spec k whose structure morphism is locally of finite type
and whose underlying topological space is preconnected, for every scheme point
y of G there is a scheme point x with L(x) = y. Here L is the scheme morphism
defined on every k-scheme T and every T-point g of G by
L(g) = g * F(g)⁻¹, where F is the Frobenius that raises sections to the power
card k. -/

open OMA.S_mo_68048 AlgebraicGeometry CategoryTheory Limits Opposite
open TopologicalSpace
open scoped AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Polynomial

noncomputable section

universe u
variable {k : Type u} [Field k] [Fintype k]

private def sectionsAlgebra (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) :
    Algebra k Γ(X.left, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop ≫
    X.left.presheaf.map (homOfLE le_top).op).hom.toAlgebra

private def sectionsFrobenius (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) :
    Γ(X.left, U) ⟶ Γ(X.left, U) :=
  letI := sectionsAlgebra X U
  CommRingCat.ofHom (FiniteField.frobeniusAlgHom k Γ(X.left, U)).toRingHom

private lemma sectionsFrobenius_apply (X : Over (Spec (CommRingCat.of k)))
    (U : X.left.Opens) (a : Γ(X.left, U)) :
    sectionsFrobenius X U a = a ^ Fintype.card k := rfl

private def absoluteFrobenius (X : Over (Spec (CommRingCat.of k))) : X.left ⟶ X.left :=
  ⟨{
    toHom := {
      base := 𝟙 _
      c := {
        app := fun U => sectionsFrobenius X U.unop
        naturality := fun U V f => by
          ext a
          change (X.left.presheaf.map f a) ^ Fintype.card k =
            X.left.presheaf.map f (a ^ Fintype.card k)
          exact (map_pow (X.left.presheaf.map f).hom a _).symm
      }
    }
    prop := fun x => by
      constructor
      intro a ha
      obtain ⟨U, hx, b, rfl⟩ := X.left.presheaf.exists_germ_eq a
      rw [PresheafedSpace.stalkMap_germ_apply] at ha
      change IsUnit (X.left.presheaf.germ U x hx (b ^ Fintype.card k)) at ha
      rw [map_pow, isUnit_pow_iff Fintype.card_ne_zero] at ha
      exact ha
  }⟩

private lemma absoluteFrobenius_app (X : Over (Spec (CommRingCat.of k))) (U : X.left.Opens) :
    (absoluteFrobenius X).app U = sectionsFrobenius X U := rfl

private lemma absoluteFrobenius_natural {X Y : Over (Spec (CommRingCat.of k))}
    (f : X.left ⟶ Y.left) :
    f ≫ absoluteFrobenius Y = absoluteFrobenius X ≫ f := by
  refine Scheme.Hom.ext (by change f.base ≫ 𝟙 _ = 𝟙 _ ≫ f.base; simp) ?_
  intro U
  change (sectionsFrobenius Y U ≫ f.app U) ≫
    X.left.presheaf.map (eqToHom rfl).op =
      f.app U ≫ sectionsFrobenius X (f ⁻¹ᵁ U)
  simp only [eqToHom_refl, op_id]
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  ext a
  change f.app U (a ^ Fintype.card k) = (f.app U a) ^ Fintype.card k
  exact map_pow (f.app U).hom a _

private lemma absoluteFrobenius_spec {R : Type u} [CommRing R] [Algebra k R]
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k)) :
    absoluteFrobenius (Over.mk t) =
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k R).toRingHom) := by
  haveI : IsAffine (Over.mk t).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  apply ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of R)).hom, Scheme.ΓSpecIso_naturality]
  ext a
  change (Scheme.ΓSpecIso (CommRingCat.of R)).hom (a ^ Fintype.card k) =
    ((Scheme.ΓSpecIso (CommRingCat.of R)).hom a) ^ Fintype.card k
  exact map_pow (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom a _

private abbrev baseObject (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) :=
  𝟙_ (Over (Spec (CommRingCat.of k)))

private lemma absoluteFrobenius_base (k : Type u) [Field k] [Fintype k] :
    absoluteFrobenius (baseObject k) = 𝟙 _ := by
  haveI : IsAffine (baseObject k).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of k)))
  apply ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of k)).hom]
  ext a
  change (Scheme.ΓSpecIso (CommRingCat.of k)).hom (a ^ Fintype.card k) =
    (Scheme.ΓSpecIso (CommRingCat.of k)).hom a
  rw [map_pow, FiniteField.pow_card]

private def frob (X : Over (Spec (CommRingCat.of k))) : X ⟶ X :=
  Over.homMk (absoluteFrobenius X) (by
    simpa only [absoluteFrobenius_base, Category.comp_id] using
      (absoluteFrobenius_natural (X := X) (Y := baseObject k) X.hom).symm)

private lemma frob_natural {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    f ≫ frob Y = frob X ≫ f := by
  apply Over.OverMorphism.ext
  exact absoluteFrobenius_natural f.left

private abbrev nilImm {B : Type u} [CommRing B] (I : Ideal B) :
    Spec (CommRingCat.of (B ⧸ I)) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

private lemma nilImm_surjective {B : Type u} [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥) :
    Function.Surjective (nilImm I) := by
  change Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.mk I))
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker]
  apply Set.eq_univ_of_forall
  intro p
  exact Ideal.IsPrime.le_of_pow_le (n := 2) (hI.le.trans bot_le)

-- Transfer the square-zero lifting criterion to affine charts.
set_option maxHeartbeats 1500000 in
private lemma etale_of_squareZero_lifts {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f]
    (hlift : ∀ {B : Type u} [CommRing B] (I : Ideal B), I ^ 2 = ⊥ →
      ∀ (a : Spec (CommRingCat.of (B ⧸ I)) ⟶ X) (b : Spec (CommRingCat.of B) ⟶ Y),
      a ≫ f = nilImm I ≫ b →
        ∃! c : Spec (CommRingCat.of B) ⟶ X, nilImm I ≫ c = a ∧ c ≫ f = b) :
    Etale f := by
  constructor
  intro U hU V hV e
  let r := f.appLE U V e
  letI : Algebra Γ(Y, U) Γ(X, V) := r.hom.toAlgebra
  change Algebra.Etale Γ(Y, U) Γ(X, V)
  have hfp : Algebra.FinitePresentation Γ(Y, U) Γ(X, V) :=
    f.finitePresentation_appLE hU hV e
  have het : Algebra.FormallyEtale Γ(Y, U) Γ(X, V) := by
    rw [Algebra.FormallyEtale.iff_comp_bijective]
    intro B _ _ I hI
    rw [Function.bijective_iff_existsUnique]
    intro a
    let a' := Spec.map (CommRingCat.ofHom a.toRingHom) ≫ hV.fromSpec
    let b := Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) B)) ≫ hU.fromSpec
    have comm : hV.fromSpec ≫ f = Spec.map r ≫ hU.fromSpec :=
      (hU.SpecMap_appLE_fromSpec f hV e).symm
    have ha : a' ≫ f = nilImm I ≫ b := by
      dsimp [a', b]
      rw [Category.assoc, comm, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
        ← Spec.map_comp]
      congr 2
      ext x
      exact a.commutes x
    obtain ⟨c, ⟨hc0, hcf⟩, huniq⟩ := hlift I hI a' b ha
    have hcRange : Set.range c ⊆ Set.range hV.fromSpec := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := nilImm_surjective I hI x
      rw [← Scheme.Hom.comp_apply, hc0]
      exact ⟨_, rfl⟩
    let c' := IsOpenImmersion.lift hV.fromSpec c hcRange
    let g := Spec.preimage c'
    have hg : Spec.map g ≫ hV.fromSpec = c := by
      simp [g, c']
    have hgR : r ≫ g = CommRingCat.ofHom (algebraMap Γ(Y, U) B) := by
      apply Spec.map_injective
      rw [← cancel_mono hU.fromSpec, Spec.map_comp, Category.assoc, ← comm,
        ← Category.assoc, hg, hcf]
    let z : Γ(X, V) →ₐ[Γ(Y, U)] B :=
      { g.hom with
        commutes' := fun x => congrArg (fun h : Γ(Y, U) ⟶ CommRingCat.of B => h x) hgR }
    have hz : (Ideal.Quotient.mkₐ Γ(Y, U) I).comp z = a := by
      have he : g ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) =
          CommRingCat.ofHom a.toRingHom := by
        apply Spec.map_injective
        rw [← cancel_mono hV.fromSpec, Spec.map_comp, Category.assoc, hg, hc0]
      ext x
      exact congrArg (fun m : Γ(X, V) ⟶ CommRingCat.of (B ⧸ I) => m x) he
    refine ⟨z, hz, fun z' hz' => ?_⟩
    let d := Spec.map (CommRingCat.ofHom z'.toRingHom) ≫ hV.fromSpec
    have hd₀ : nilImm I ≫ d = a' := by
      dsimp [d, a']
      rw [← Category.assoc, ← Spec.map_comp]
      have hh : CommRingCat.ofHom z'.toRingHom ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) =
          CommRingCat.ofHom a.toRingHom := by
        ext x
        exact DFunLike.congr_fun hz' x
      exact congrArg (fun m : Γ(X, V) ⟶ CommRingCat.of (B ⧸ I) =>
        Spec.map m ≫ hV.fromSpec) hh
    have hdf : d ≫ f = b := by
      dsimp [d, b]
      rw [Category.assoc, comm, ← Category.assoc, ← Spec.map_comp]
      congr 2
      ext x
      exact z'.commutes x
    have hd' : d = c := huniq d ⟨hd₀, hdf⟩
    have he : CommRingCat.ofHom z'.toRingHom = g :=
      Spec.map_injective ((cancel_mono hV.fromSpec).mp (hd'.trans hg.symm))
    ext x
    exact congrArg (fun m : Γ(X, V) ⟶ CommRingCat.of B => m x) he
  exact ⟨het, hfp⟩

-- Frobenius factors through the quotient by a square-zero ideal.
private def frobRingLift {B : Type u} [CommRing B] [Algebra k B]
    (I : Ideal B) (hI : I ^ 2 = ⊥) : B ⧸ I →+* B :=
  Ideal.Quotient.lift I (FiniteField.frobeniusAlgHom k B).toRingHom (by
    intro b hb
    change b ^ Fintype.card k = 0
    have h : b ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hb _
    have hz : b ^ 2 = 0 := by simpa [hI] using h
    have he : Fintype.card k = 2 + (Fintype.card k - 2) := by
      have := Fintype.one_lt_card (α := k)
      omega
    rw [he, pow_add, hz, zero_mul])

private lemma frobRingLift_apply {B : Type u} [CommRing B] [Algebra k B]
    (I : Ideal B) (hI : I ^ 2 = ⊥) (b : B) :
    frobRingLift (k := k) I hI (Ideal.Quotient.mk I b) = b ^ Fintype.card k := rfl

private def twist {E : Over (Spec (CommRingCat.of k))}
    (G : GroupScheme (Spec (CommRingCat.of k))) (a : E ⟶ G.X) :
    (G.X ⊗ E) ⟶ (G.X ⊗ E) :=
  let x := fst G.X E
  let e := snd G.X E
  lift (x * (e ≫ a) * (x ≫ frob G.X)⁻¹) e

private lemma twist_fst {E : Over (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} (a : E ⟶ G.X) :
    twist G a ≫ fst _ _ = fst _ _ * (snd _ _ ≫ a) * (fst _ _ ≫ frob G.X)⁻¹ := by
  simp [twist]

private lemma twist_snd {E : Over (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} (a : E ⟶ G.X) :
    twist G a ≫ snd _ _ = snd _ _ := by
  simp [twist]

private lemma twist_comp_fst {E T : Over (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} (a : E ⟶ G.X) (z : T ⟶ G.X ⊗ E) :
    (z ≫ twist G a) ≫ fst _ _ =
      (z ≫ fst _ _) * ((z ≫ snd _ _) ≫ a) * ((z ≫ fst _ _) ≫ frob G.X)⁻¹ := by
  simp only [Category.assoc, twist_fst, MonObj.comp_mul, GrpObj.comp_inv]

-- The factorization fixes the Frobenius coordinate of any prospective lift.
private lemma twist_unique_lift
    {E T T₀ : Over (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} (a : E ⟶ G.X)
    (d : T₀ ⟶ T) (τ : T ⟶ T₀) (hτ : τ ≫ d = frob T) (hd : d ≫ τ = frob T₀)
    (x₀ : T₀ ⟶ G.X ⊗ E) (b : T ⟶ G.X ⊗ E)
    (h : d ≫ b = x₀ ≫ twist G a) :
    ∃! x : T ⟶ G.X ⊗ E, d ≫ x = x₀ ∧ x ≫ twist G a = b := by
  let w := τ ≫ x₀ ≫ fst G.X E
  let x := lift ((b ≫ fst _ _) * w * ((b ≫ snd _ _) ≫ a)⁻¹) (b ≫ snd _ _)
  have hs : (d ≫ b) ≫ snd _ _ = x₀ ≫ snd _ _ := by
    rw [h, Category.assoc, twist_snd]
  have hw : d ≫ w = (x₀ ≫ fst _ _) ≫ frob G.X := by
    rw [← Category.assoc, hd, ← frob_natural]
  have hx₀ : d ≫ x = x₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · have hfst := congrArg (fun v => v ≫ fst G.X E) h
      rw [twist_comp_fst] at hfst
      rw [Category.assoc] at hfst
      simp only [Category.assoc, lift_fst, MonObj.comp_mul, GrpObj.comp_inv, x]
      rw [hfst, hw]
      have hs' := congrArg (fun m => m ≫ a) hs
      simp only [Category.assoc] at hs'
      rw [hs']
      simp only [Category.assoc]
      group
    · simpa only [Category.assoc, lift_snd, x] using hs
  have hw' (c : T ⟶ G.X ⊗ E) (hc : d ≫ c = x₀) :
      (c ≫ fst _ _) ≫ frob G.X = w := by
    rw [frob_natural, ← hτ, Category.assoc, ← Category.assoc d c, hc]
  refine ⟨x, ⟨hx₀, ?_⟩, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [twist_comp_fst, hw' x hx₀]
      simp [x, mul_assoc]
    · simp [x, twist_snd]
  · rintro c ⟨hc₀, hcb⟩
    apply CartesianMonoidalCategory.hom_ext
    · have eq₁ := congrArg (fun v => v ≫ snd G.X E) hcb
      have eq₂ := congrArg (fun v => v ≫ fst G.X E) hcb
      simp only [Category.assoc, twist_snd] at eq₁
      rw [twist_comp_fst, hw' c hc₀, eq₁] at eq₂
      simp only [x, lift_fst]
      rw [← eq₂]
      group
    · simpa only [Category.assoc, twist_snd, x, lift_snd] using
        congrArg (fun v => v ≫ snd G.X E) hcb

private lemma twist_etale {E : Over (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [LocallyOfFiniteType G.X.hom]
    [IsLocallyNoetherian E.left] (a : E ⟶ G.X) :
    Etale (twist G a).left := by
  haveI : LocallyOfFiniteType (snd G.X E).left :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom E.hom))
  haveI : IsLocallyNoetherian (G.X ⊗ E).left :=
    LocallyOfFiniteType.isLocallyNoetherian (snd G.X E).left
  haveI : LocallyOfFiniteType ((twist G a).left ≫ (snd G.X E).left) := by
    rw [← Over.comp_left, twist_snd]
    infer_instance
  haveI : LocallyOfFiniteType (twist G a).left :=
    locallyOfFiniteType_of_comp _ (snd G.X E).left
  apply etale_of_squareZero_lifts
  intro B _ I hI x₀ b hx₀
  let T := Over.mk (b ≫ (G.X ⊗ E).hom)
  let T₀ := Over.mk (nilImm I ≫ T.hom)
  let d : T₀ ⟶ T := Over.homMk (nilImm I) rfl
  letI : Algebra k B := (Spec.preimage T.hom).hom.toAlgebra
  let t := Spec.map (CommRingCat.ofHom (frobRingLift (k := k) I hI))
  have ht : t ≫ d.left = (frob T).left := by
    change t ≫ nilImm I = absoluteFrobenius T
    have hF := absoluteFrobenius_spec (k := k) T.hom
    change absoluteFrobenius T = _ at hF
    rw [hF, ← Spec.map_comp, Spec.map_inj]
    ext z
    exact frobRingLift_apply I hI z
  let τ : T ⟶ T₀ := Over.homMk t (by
    change t ≫ d.left ≫ T.hom = _
    rw [← Category.assoc, ht, Over.w])
  have hτ : τ ≫ d = frob T := Over.OverMorphism.ext ht
  have hd : d ≫ τ = frob T₀ := by
    apply Over.OverMorphism.ext
    change nilImm I ≫ t = absoluteFrobenius T₀
    have hF := absoluteFrobenius_spec (k := k) T₀.hom
    change absoluteFrobenius T₀ = _ at hF
    rw [hF, ← Spec.map_comp, Spec.map_inj]
    ext z
    change Ideal.Quotient.mk I (frobRingLift (k := k) I hI (Ideal.Quotient.mk I z)) =
      (Ideal.Quotient.mk I z) ^ Fintype.card k
    rw [frobRingLift_apply, map_pow]
  let x₀' : T₀ ⟶ G.X ⊗ E := Over.homMk x₀ (by
    change x₀ ≫ (G.X ⊗ E).hom = (nilImm I ≫ b) ≫ (G.X ⊗ E).hom
    rw [← hx₀, Category.assoc, Over.w])
  let b' : T ⟶ G.X ⊗ E := Over.homMk b rfl
  have hb' : d ≫ b' = x₀' ≫ twist G a := Over.OverMorphism.ext hx₀.symm
  obtain ⟨x, ⟨hx, hxb⟩, hu⟩ := twist_unique_lift a d τ hτ hd x₀' b' hb'
  refine ⟨x.left, ⟨congrArg Over.Hom.left hx, congrArg Over.Hom.left hxb⟩, ?_⟩
  rintro z ⟨hz, hzb⟩
  let z' : T ⟶ G.X ⊗ E := Over.homMk z (by
    change z ≫ (G.X ⊗ E).hom = b ≫ (G.X ⊗ E).hom
    rw [← hzb, Category.assoc, Over.w])
  exact congrArg Over.Hom.left
    (hu z' ⟨Over.OverMorphism.ext hz, Over.OverMorphism.ext hzb⟩)

private lemma matchPoints {S : Scheme.{u}} {X Y Z : Over S} (f : X ⟶ Z) (g : Y ⟶ Z)
    (x : X.left) (y : Y.left) (h : f.left x = g.left y) :
    ∃ (P : Over S) (p : P.left) (a : P ⟶ X) (b : P ⟶ Y),
      a ≫ f = b ≫ g ∧ a.left p = x ∧ b.left p = y := by
  obtain ⟨p, hp₁, hp₂⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  let P := Over.mk (pullback.fst f.left g.left ≫ X.hom)
  let a : P ⟶ X := Over.homMk (pullback.fst f.left g.left) rfl
  let b : P ⟶ Y := Over.homMk (pullback.snd f.left g.left) (by
    change pullback.snd f.left g.left ≫ Y.hom = pullback.fst f.left g.left ≫ X.hom
    rw [← Over.w g, ← Over.w f, ← Category.assoc, ← Category.assoc, pullback.condition])
  exact ⟨P, p, a, b, Over.OverMorphism.ext pullback.condition, hp₁, hp₂⟩

private def lang (G : GroupScheme (Spec (CommRingCat.of k))) : G.X ⟶ G.X :=
  (𝟙 G.X) * (frob G.X)⁻¹

private lemma lang_map {G : GroupScheme (Spec (CommRingCat.of k))}
    {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ G.X) :
    x ≫ lang G = x * (x ≫ frob G.X)⁻¹ := by
  simp only [lang, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id]

private def frobOnHom (T : Over (Spec (CommRingCat.of k)))
    (G : GroupScheme (Spec (CommRingCat.of k))) : (T ⟶ G.X) →* (T ⟶ G.X) where
  toFun x := x ≫ frob G.X
  map_one' := by rw [frob_natural, MonObj.comp_one]
  map_mul' x y := by simp only [frob_natural, MonObj.comp_mul]

private lemma orbitOpen {L : Type u} [Field L] {t : Spec (CommRingCat.of L) ⟶
    Spec (CommRingCat.of k)} {G : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType G.X.hom] (a : Over.mk t ⟶ G.X) :
    IsOpenMap (twist G a ≫ fst _ _).left := by
  haveI : IsLocallyNoetherian (Over.mk t).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of L)))
  haveI : Etale (twist G a).left := twist_etale a
  haveI : UniversallyOpen (Over.mk t).hom :=
    inferInstanceAs (UniversallyOpen t)
  haveI : UniversallyOpen (fst G.X (Over.mk t)).left :=
    inferInstanceAs (UniversallyOpen (pullback.fst G.X.hom t))
  exact (fst G.X (Over.mk t)).left.isOpenMap.comp (twist G a).left.isOpenMap

-- The twisted orbits are open. Two orbits meeting at a scheme point can be
-- compared over a common pullback, which shows that the identity orbit is closed.
private lemma lang_surjective (G : GroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] [PreconnectedSpace G.X.left] :
    Function.Surjective (lang G).left := by
  let E := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let a : E ⟶ G.X := 1
  have hEq : twist G a ≫ fst _ _ = fst G.X E ≫ lang G := by
    rw [twist_fst, lang_map]
    simp [a, MonObj.comp_one]
  have hOpen : IsOpen (Set.range (lang G).left) := by
    have h := (orbitOpen a) Set.univ isOpen_univ
    rw [Set.image_univ, hEq, Over.comp_left] at h
    have hs : Function.Surjective (fst G.X E).left := by
      intro x
      let e : G.X ⟶ E := toUnit G.X
      have he : lift (𝟙 G.X) e ≫ fst G.X E = 𝟙 G.X := lift_fst _ _
      exact ⟨(lift (𝟙 G.X) e).left x, congrArg (fun m : G.X ⟶ G.X => m.left x) he⟩
    change IsOpen (Set.range ((lang G).left ∘ (fst G.X E).left)) at h
    simpa only [Set.range_comp, hs.range_eq, Set.image_univ] using h
  have hClosed : IsClosed (Set.range (lang G).left) := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro x hx
    let t := G.X.left.fromSpecResidueField x ≫ G.X.hom
    let a : Over.mk t ⟶ G.X := Over.homMk (G.X.left.fromSpecResidueField x) rfl
    let orb := twist G a ≫ fst G.X (Over.mk t)
    refine Filter.mem_of_superset ((orbitOpen a).isOpen_range.mem_nhds ?_) ?_
    · let e : Over.mk t ⟶ G.X ⊗ Over.mk t := lift (1 : Over.mk t ⟶ G.X) (𝟙 _)
      have he : e ≫ orb = a := by
        rw [← Category.assoc, twist_comp_fst]
        simp [e, MonObj.comp_one, show (1 : Over.mk t ⟶ G.X) ≫ frob G.X = 1 from
          (frobOnHom (Over.mk t) G).map_one]
      refine ⟨e.left (IsLocalRing.closedPoint _), ?_⟩
      change (e ≫ orb).left (IsLocalRing.closedPoint _) = x
      rw [he]
      exact Scheme.fromSpecResidueField_apply x _
    · rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      obtain ⟨T, p, b, c, hbc, hb, _⟩ := matchPoints orb (lang G) u v hv.symm
      let r := b ≫ fst G.X (Over.mk t)
      let s := b ≫ snd G.X (Over.mk t)
      let F := frobOnHom T G
      have h₁ : r * (s ≫ a) * (F r)⁻¹ = c * (F c)⁻¹ := by
        simpa only [orb, ← Category.assoc, twist_comp_fst, lang_map, r, s, F, frobOnHom,
          MonoidHom.coe_mk, OneHom.coe_mk] using hbc
      have h₂ : s ≫ a = (r⁻¹ * c) ≫ lang G := by
        rw [lang_map]
        change s ≫ a = (r⁻¹ * c) * (F (r⁻¹ * c))⁻¹
        rw [map_mul, map_inv]
        calc
          s ≫ a = r⁻¹ * (r * (s ≫ a) * (F r)⁻¹) * F r := by group
          _ = _ := by rw [h₁]; group
      apply hx
      refine ⟨(r⁻¹ * c).left p, ?_⟩
      change ((r⁻¹ * c) ≫ lang G).left p = x
      rw [← h₂]
      exact Scheme.fromSpecResidueField_apply x _
  have hNonempty : (Set.range (lang G).left).Nonempty :=
    ⟨_, (η[G.X]).left (IsLocalRing.closedPoint _), rfl⟩
  exact Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hClosed, hOpen⟩ hNonempty)

private lemma mem_range_of_pow_card {L : Type u} [Field L] [Algebra k L] (a : L)
    (ha : a ^ Fintype.card k = a) :
    a ∈ (algebraMap k L).range := by
  classical
  let P : L[X] := Polynomial.X ^ Fintype.card k - Polynomial.X
  let S := Finset.univ.map ⟨algebraMap k L, (algebraMap k L).injective⟩
  have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L Fintype.one_lt_card
  have hS : P.roots = S.val := by
    apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero _ _ hP
    · intro b hb
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hb
      change P.eval (algebraMap k L b) = 0
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        ← map_pow, FiniteField.pow_card, sub_self]
    · change P.natDegree ≤ S.card
      rw [FiniteField.X_pow_card_sub_X_natDegree_eq L Fintype.one_lt_card]
      simp [S]
  have h : a ∈ P.roots := (Polynomial.mem_roots hP).mpr (by
    simpa [P, Polynomial.IsRoot.def] using sub_eq_zero.mpr ha)
  rw [hS] at h
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp (Finset.mem_def.mpr h)
  exact ⟨b, hb⟩

private lemma fieldSpecEpi {L : Type u} [Field L]
    (t : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) : Epi t := by
  haveI : Flat t := by
    rw [← Spec.map_preimage t, Flat.SpecMap_iff]
    letI : Algebra k L := (Spec.preimage t).hom.toAlgebra
    change Module.Flat k L
    infer_instance
  haveI : Surjective t := ⟨Function.surjective_to_subsingleton _⟩
  exact Flat.epi_of_flat_of_surjective t

-- On a field-valued point, Frobenius invariance forces the residue field
-- embedding to take values in the finite base field.
private lemma fieldPointDescends {L : Type u} [Field L]
    {t : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)}
    {X : Over (Spec (CommRingCat.of k))} (p : Over.mk t ⟶ X)
    (hp : p ≫ frob X = p) :
    ∃ p₀ : baseObject k ⟶ X, t ≫ p₀.left = p.left := by
  letI : Algebra k L := (Spec.preimage t).hom.toAlgebra
  have ht : Spec.map (CommRingCat.ofHom (algebraMap k L)) = t :=
    Spec.map_preimage t
  haveI : Epi t := fieldSpecEpi t
  obtain ⟨⟨x, r⟩, hr⟩ := (Scheme.SpecToEquivOfField L X.left).symm.surjective p.left
  change Spec.map r ≫ X.left.fromSpecResidueField x = p.left at hr
  have hF : absoluteFrobenius (Over.mk t) ≫ p.left = p.left := by
    rw [← absoluteFrobenius_natural (X := Over.mk t) (Y := X)]
    exact congrArg Over.Hom.left hp
  rw [absoluteFrobenius_spec t, ← hr, ← Category.assoc, ← Spec.map_comp,
    cancel_mono, Spec.map_inj] at hF
  have hFixed (b : X.left.residueField x) : r b ^ Fintype.card k = r b :=
    congrArg (fun m : X.left.residueField x ⟶ CommRingCat.of L => m b) hF
  let m := algebraMap k L
  let e : k ≃+* m.range := RingEquiv.ofBijective m.rangeRestrict
    ⟨fun _ _ h => m.injective (congrArg Subtype.val h),
      fun a => by obtain ⟨b, hb⟩ := a.property; exact ⟨b, Subtype.ext hb⟩⟩
  let r₀ : X.left.residueField x →+* k :=
    e.symm.toRingHom.comp (r.hom.codRestrict m.range
      (fun b => mem_range_of_pow_card (r b) (hFixed b)))
  have hr₀ : CommRingCat.ofHom r₀ ≫ CommRingCat.ofHom m = r := by
    ext b
    exact congrArg Subtype.val (e.apply_symm_apply
      ⟨r b, mem_range_of_pow_card (r b) (hFixed b)⟩)
  let z := Spec.map (CommRingCat.ofHom r₀) ≫ X.left.fromSpecResidueField x
  have hz : t ≫ z = p.left := by
    rw [← hr]
    calc
      t ≫ z = Spec.map (CommRingCat.ofHom m) ≫ z :=
        congrArg (fun b => b ≫ z) ht.symm
      _ = _ := by dsimp [z]; rw [← Category.assoc, ← Spec.map_comp, hr₀]
  have hzk : z ≫ X.hom = 𝟙 _ := by
    rw [← cancel_epi t, ← Category.assoc, hz, Category.comp_id]
    exact Over.w p
  exact ⟨Over.homMk z hzk, hz⟩

private lemma frob_base : frob (baseObject k) = 𝟙 _ :=
  Over.OverMorphism.ext (absoluteFrobenius_base k)

private lemma componentPointsSurjective
    {G H Φ : GroupScheme (Spec (CommRingCat.of k))}
    {i : H ⟶ G} {q : G ⟶ Φ}
    (hG : Smooth G.X.hom) (hseq : IsComponentSequence i q) :
    Function.Surjective (pointsMap q) := by
  let f := i.hom.hom
  let g := q.hom.hom
  haveI : Smooth G.X.hom := hG
  haveI : IsOpenImmersion f.left := hseq.openImmersion
  haveI : Smooth H.X.hom := by
    rw [← Over.w f]
    infer_instance
  let o := IsLocalRing.closedPoint k
  haveI : PreconnectedSpace H.X.left := by
    have h := f.left.isOpenEmbedding.isEmbedding.isInducing
    have hh : _root_.IsPreconnected (Set.range f.left) := by
      rw [hseq.identityComponent o]
      exact isPreconnected_connectedComponent
    refine ⟨?_⟩
    apply h.isPreconnected_image.mp
    rwa [Set.image_univ]
  intro x
  obtain ⟨y, hy⟩ := hseq.surjective.surj (x.left o)
  obtain ⟨P, p, a, b, hab, _, _⟩ := matchPoints g x y o hy
  let GP := frobOnHom P G
  let QP := IsMonHom.monoidHom g P
  have ha : QP (GP a) = QP a := by
    change (a ≫ frob G.X) ≫ g = a ≫ g
    rw [Category.assoc, ← frob_natural g, ← Category.assoc, hab, Category.assoc,
      frob_natural x, frob_base, Category.id_comp]
  have hδ : (a⁻¹ * GP a) ≫ g = toUnit P ≫ η[Φ.X] := by
    change QP (a⁻¹ * GP a) = 1
    rw [map_mul, map_inv, ha, inv_mul_cancel]
  obtain ⟨s, hs, _⟩ := hseq.isKernel.exists_lift (a⁻¹ * GP a) (toUnit P) hδ
  obtain ⟨z, hz⟩ := lang_surjective H (s.left p)
  obtain ⟨T, t, c, d, hcd, _, _⟩ := matchPoints (lang H) s z p hz
  let A := d ≫ a
  let C := c ≫ f
  let F := frobOnHom T G
  let I := IsMonHom.monoidHom f T
  have hfix : C * (F C)⁻¹ = A⁻¹ * F A := by
    have hh' : I (c * (c ≫ frob H.X)⁻¹) = d ≫ (a⁻¹ * GP a) := by
      change (c * (c ≫ frob H.X)⁻¹) ≫ f = _
      change s ≫ f = _ at hs
      rw [← lang_map, hcd, Category.assoc, hs]
    rw [map_mul, map_inv, MonObj.comp_mul, GrpObj.comp_inv] at hh'
    change (c ≫ f) * ((c ≫ frob H.X) ≫ f)⁻¹ = A⁻¹ * (d ≫ a ≫ frob G.X) at hh'
    rw [Category.assoc, ← frob_natural f, ← Category.assoc c f] at hh'
    exact hh'
  let j := A * C
  have hj : j ≫ frob G.X = j := by
    change F (A * C) = A * C
    rw [map_mul]
    calc
      F A * F C = A * (A⁻¹ * F A) * F C := by group
      _ = A * C := by rw [← hfix]; group
  have hq : j ≫ g = toUnit T ≫ x := by
    change IsMonHom.monoidHom g T j = _
    rw [show j = A * C from rfl, map_mul]
    change ((d ≫ a) ≫ g) * ((c ≫ f) ≫ g) = _
    have hA : (d ≫ a) ≫ g = toUnit T ≫ x := by
      rw [Category.assoc, hab, ← Category.assoc, toUnit_unique (d ≫ b) (toUnit T)]
    have hC : (c ≫ f) ≫ g = 1 := by
      have hi : f ≫ g = toUnit H.X ≫ η[Φ.X] := hseq.isKernel.w
      rw [Category.assoc, hi, ← Category.assoc, toUnit_unique (c ≫ toUnit H.X) (toUnit T)]
      rfl
    rw [hA, hC, mul_one]
  let t' := T.left.fromSpecResidueField t ≫ T.hom
  let v : Over.mk t' ⟶ T := Over.homMk (T.left.fromSpecResidueField t) rfl
  have hv : (v ≫ j) ≫ frob G.X = v ≫ j :=
    (Category.assoc _ _ _).trans (congrArg (fun m => v ≫ m) hj)
  obtain ⟨j₀, hj₀⟩ := fieldPointDescends (t := t') (v ≫ j) hv
  refine ⟨j₀, ?_⟩
  haveI : Epi t' := fieldSpecEpi t'
  apply Over.OverMorphism.ext
  change j₀.left ≫ g.left = x.left
  apply (cancel_epi t').mp
  calc
    t' ≫ j₀.left ≫ g.left = (t' ≫ j₀.left) ≫ g.left := (Category.assoc _ _ _).symm
    _ = ((v ≫ j) ≫ g).left := congrArg (fun m => m ≫ g.left) hj₀
    _ = ((v ≫ toUnit T) ≫ x).left := congrArg Over.Hom.left
      ((Category.assoc _ _ _).trans ((congrArg (fun m => v ≫ m) hq).trans
        (Category.assoc _ _ _).symm))
    _ = t' ≫ x.left := by
      have he : v ≫ toUnit T = toUnit (Over.mk t') := toUnit_unique _ _
      rw [he]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_68048.main := by
  intro K _ _ A hA N hN v _ H Φ i q hseq
  letI : (pointsMap i).range.Normal :=
    (pointsRange_eq_ker hseq.isKernel).symm ▸ inferInstanceAs (pointsMap q).ker.Normal
  letI : Field (NumberField.RingOfIntegers K ⧸ v) := Ideal.Quotient.field v
  letI : Fintype (NumberField.RingOfIntegers K ⧸ v) := Fintype.ofFinite _
  haveI : Smooth N.X.hom := hN.2.1
  have hG : Smooth (baseChange (residuePoint v) N).X.hom := by
    change Smooth (pullback.snd N.X.hom (residuePoint v))
    infer_instance
  have hsurj := componentPointsSurjective hG hseq
  let e := (QuotientGroup.quotientMulEquivOfEq (pointsRange_eq_ker hseq.isKernel)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (pointsMap q) hsurj)
  refine ⟨e, fun x => ?_⟩
  change (QuotientGroup.quotientKerEquivOfSurjective (pointsMap q) hsurj)
    (QuotientGroup.quotientMulEquivOfEq (pointsRange_eq_ker hseq.isKernel)
      (QuotientGroup.mk x)) = _
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  rfl
