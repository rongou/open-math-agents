import OMAStatements.S_mo_311170

/-
Crux. For every affine scheme S, monoid object G of Over S with affine
underlying scheme, object T of Over S, commutative rings B and D, ring
homomorphisms r : Γ(T, ⊤) → B and q : B → D with (ker q)² = 0, and map
f : T ⟶ G over S with q ∘ r ∘ f* = q ∘ r ∘ 1*, for all m : ℕ and
x : Γ(G, ⊤), the map p induced by f^m satisfies
  r(p(x)) = m * (r(f*(x)) - r(1*(x))) + r(1*(x)).
Here 1 is the identity point of G over T, and a star denotes pullback on
global sections of the underlying schemes.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open OMA.S_mo_311170

universe u
noncomputable section

private def addSubHom {A B : CommRingCat.{u}} (f g e : A ⟶ B)
    (h : ∀ x y, (f x - e x) * (g y - e y) = 0) : A ⟶ B :=
  CommRingCat.ofHom
    { toFun := fun x => f x + g x - e x
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y => by simp only [map_add]; abel
      map_mul' := fun x y => by
        simp only [map_mul]
        linear_combination -(h x y) - (h y x) }

private lemma squareZero_mul {B D : CommRingCat.{u}} (q : B ⟶ D)
    (hq : (RingHom.ker q.hom)^2 ≤ ⊥) {x y : B} (hx : q x = 0) (hy : q y = 0) :
    x * y = 0 := by
  apply Ideal.mem_bot.mp
  apply hq
  rw [pow_two]
  exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hx) (RingHom.mem_ker.mpr hy)

private def overApp {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    Γ(Y.left, ⊤) ⟶ Γ(X.left, ⊤) := f.left.appTop

private lemma overApp_comp {S : Scheme.{u}} {X Y Z : Over S}
    (f : X ⟶ Y) (g : Y ⟶ Z) : overApp (f ≫ g) = overApp g ≫ overApp f := by
  exact Scheme.Hom.comp_appTop f.left g.left

private lemma overApp_mul_firstOrder {S : Scheme.{u}} [IsAffine S]
    {G T : Over S} [MonObj G] [IsAffine G.left]
    {B D : CommRingCat.{u}} (r : Γ(T.left, ⊤) ⟶ B) (q : B ⟶ D)
    (hq : (RingHom.ker q.hom)^2 ≤ ⊥) (f g : T ⟶ G)
    (hf : overApp f ≫ r ≫ q = overApp (1 : T ⟶ G) ≫ r ≫ q)
    (hg : overApp g ≫ r ≫ q = overApp (1 : T ⟶ G) ≫ r ≫ q) (x : Γ(G.left, ⊤)) :
    r (overApp (f * g) x) = r (overApp f x) + r (overApp g x) - r (overApp (1 : T ⟶ G) x) := by
  let i := overApp (fst G G)
  let j := overApp (snd G G)
  have hP : IsPushout G.hom.appTop G.hom.appTop i j :=
    isPushout_appTop_of_isPullback (IsPullback.of_hasPullback G.hom G.hom)
  -- The two lifts with an identity coordinate give the two linear terms.
  let a := overApp (lift f (1 : T ⟶ G)) ≫ r
  let b := overApp (lift (1 : T ⟶ G) g) ≫ r
  let e := overApp (lift (1 : T ⟶ G) (1 : T ⟶ G)) ≫ r
  let d := overApp (lift f g) ≫ r
  have proj₁ (f' g' : T ⟶ G) :
      i ≫ overApp (lift f' g') ≫ r = overApp f' ≫ r := by
    rw [← Category.assoc]
    change (overApp (fst G G) ≫ overApp (lift f' g')) ≫ r = _
    rw [← overApp_comp, lift_fst]
  have proj₂ (f' g' : T ⟶ G) :
      j ≫ overApp (lift f' g') ≫ r = overApp g' ≫ r := by
    rw [← Category.assoc]
    change (overApp (snd G G) ≫ overApp (lift f' g')) ≫ r = _
    rw [← overApp_comp, lift_snd]
  have proj₁q (s t : T ⟶ G) :
      i ≫ (overApp (lift s t) ≫ r) ≫ q = overApp s ≫ r ≫ q := by
    rw [← Category.assoc i, proj₁, Category.assoc]
  have proj₂q (s t : T ⟶ G) :
      j ≫ (overApp (lift s t) ≫ r) ≫ q = overApp t ≫ r ≫ q := by
    rw [← Category.assoc j, proj₂, Category.assoc]
  have ha : a ≫ q = e ≫ q := by
    apply hP.hom_ext
    · simpa only [a, e, proj₁q] using hf
    · simp only [a, e, proj₂q]
  have hb : b ≫ q = e ≫ q := by
    apply hP.hom_ext
    · simp only [b, e, proj₁q]
    · simpa only [b, e, proj₂q] using hg
  let c := addSubHom a b e (fun x y =>
    squareZero_mul q hq
      (by simpa only [map_sub, sub_eq_zero, CommRingCat.comp_apply] using
        congrArg (fun h : Γ((G ⊗ G).left, ⊤) ⟶ D => h x) ha)
      (by simpa only [map_sub, sub_eq_zero, CommRingCat.comp_apply] using
        congrArg (fun h : Γ((G ⊗ G).left, ⊤) ⟶ D => h y) hb))
  have hc : d = c := by
    apply hP.hom_ext
    · ext z
      change (i ≫ d) z = (i ≫ a) z + (i ≫ b) z - (i ≫ e) z
      simp only [d, a, b, e, proj₁, add_sub_cancel_right]
    · ext z
      change (j ≫ d) z = (j ≫ a) z + (j ≫ b) z - (j ≫ e) z
      simp only [d, a, b, e, proj₂]
      abel
  have ev (s t : T ⟶ G) :
      (overApp (lift s t) ≫ r) (overApp (MonObj.mul (X := G)) x) =
        r (overApp (s * t) x) := by
    rw [Hom.mul_def, overApp_comp]
    rfl
  have h := congrArg (fun t : Γ((G ⊗ G).left, ⊤) ⟶ B =>
    t (overApp (MonObj.mul (X := G)) x)) hc
  change d _ = a _ + b _ - e _ at h
  simpa only [d, a, b, e, ev, _root_.mul_one, _root_.one_mul] using h

private lemma overApp_pow_firstOrder {S : Scheme.{u}} [IsAffine S]
    {G T : Over S} [MonObj G] [IsAffine G.left]
    {B D : CommRingCat.{u}} (r : Γ(T.left, ⊤) ⟶ B) (q : B ⟶ D)
    (hq : (RingHom.ker q.hom)^2 ≤ ⊥) (f : T ⟶ G)
    (hf : overApp f ≫ r ≫ q = overApp (1 : T ⟶ G) ≫ r ≫ q)
    (m : ℕ) (x : Γ(G.left, ⊤)) :
    r (overApp (f ^ m) x) =
      (m : B) * (r (overApp f x) - r (overApp (1 : T ⟶ G) x)) +
        r (overApp (1 : T ⟶ G) x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hm : overApp (f ^ m) ≫ r ≫ q = overApp (1 : T ⟶ G) ≫ r ≫ q := by
      ext y
      simp only [CommRingCat.comp_apply]
      have hfy := congrArg (fun h : Γ(G.left, ⊤) ⟶ D => h y) hf
      rw [ih y, map_add, map_mul, map_sub]
      change q (r (overApp f y)) = q (r (overApp (1 : T ⟶ G) y)) at hfy
      rw [hfy, sub_self, mul_zero, zero_add]
    rw [pow_succ, overApp_mul_firstOrder r q hq _ _ hm hf, ih x, Nat.cast_succ]
    ring

private abbrev grpHom {S : Scheme.{u}} {G H : CommGrp (Over S)} (f : G ⟶ H) :
    G.X ⟶ H.X := f.hom.hom.hom

private lemma baseMap_eq {S V : Scheme.{u}} (v : V ⟶ S)
    {G H : CommGrp (Over S)} (f : G ⟶ H) :
    ((Over.pullback v).map (grpHom f)).left =
      pullback.map G.X.hom v H.X.hom v (grpHom f).left
        (𝟙 V) (𝟙 S) (by simpa only [Category.comp_id] using (Over.w (grpHom f)).symm)
        (by simp) := by
  simp only [pullback.map, Category.comp_id]
  rfl

private lemma baseUnit_eq {S V : Scheme.{u}} (v : V ⟶ S) (G : CommGrp (Over S)) :
    ((Over.pullback v).map (unitOver G)).left =
      pullback.snd (𝟙 S) v ≫ baseChangeUnit v G := by
  have h : pullback.fst (𝟙 S) v = pullback.snd (𝟙 S) v ≫ v := by
    simpa only [Category.comp_id] using pullback.condition (f := 𝟙 S) (g := v)
  apply pullback.hom_ext
  · simp only [Over.pullback_map_left, baseChangeUnit, Category.assoc, pullback.lift_fst]
    change pullback.fst (𝟙 S) v ≫ (unitOver G).left = _
    rw [h, Category.assoc]
  · simp only [Over.pullback_map_left, baseChangeUnit, Category.assoc, pullback.lift_snd,
      Category.comp_id]
    rfl

private lemma overApp_comp_apply {S : Scheme.{u}} {X Y Z : Over S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z.left, ⊤)) :
    overApp (f ≫ g) x = overApp f (overApp g x) := by rw [overApp_comp]; rfl

private def baseApp {S V : Scheme.{u}} (v : V ⟶ S)
    {G H : CommGrp (Over S)} (f : G ⟶ H) :
    Γ(pullback H.X.hom v, ⊤) ⟶ Γ(pullback G.X.hom v, ⊤) :=
  overApp ((Over.pullback v).map (grpHom f))

private lemma baseUnit_natural {S V : Scheme.{u}} (v : V ⟶ S)
    {G H : CommGrp (Over S)} (f : G ⟶ H) :
    baseChangeUnit v G ≫ ((Over.pullback v).map (grpHom f)).left =
      baseChangeUnit v H := by
  let g : G.X ⟶ H.X := grpHom f
  letI : IsMonHom g := f.hom.hom.isMonHom_hom
  have h : unitOver G ≫ g = unitOver H :=
    MonObj.one_comp (X := Over.mk (𝟙 S)) g
  apply (cancel_epi (pullback.snd (𝟙 S) v)).mp
  rw [← Category.assoc, ← baseUnit_eq, ← baseUnit_eq]
  change ((Over.pullback v).map (unitOver G)).left ≫ ((Over.pullback v).map g).left = _
  rw [← Over.comp_left, ← Functor.map_comp, h]

private lemma augmentation_comap {S V : Scheme.{u}} (v : V ⟶ S)
    {G H : CommGrp (Over S)} (f : G ⟶ H) :
    augmentationIdeal v H = (augmentationIdeal v G).comap (baseApp v f).hom := by
  ext x
  change (baseChangeUnit v H).appTop x = 0 ↔
    ((baseApp v f) ≫ (baseChangeUnit v G).appTop) x = 0
  rw [baseApp, overApp, ← Scheme.Hom.comp_appTop, baseUnit_natural]

private lemma cotangent_bijective {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (I : Ideal A) (J : Ideal B) (f : A →ₐ[R] B)
    (he : I = J.comap f.toRingHom) (hf : Function.Surjective f)
    (hk : RingHom.ker f.toRingHom ≤ I ^ 2) (h : I ≤ J.comap f) :
    Function.Bijective (Ideal.mapCotangent I J f h) := by
  have hm : I.map f.toRingHom = J := by
    rw [he, Ideal.map_comap_of_surjective f.toRingHom hf]
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := I.toCotangent_surjective x
    rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero] at hx
    apply (Ideal.toCotangent_eq_zero I y).mpr
    have hs : (J ^ 2).comap f.toRingHom = I ^ 2 := by
      rw [← hm, ← Ideal.map_pow, Ideal.comap_map_of_surjective' f.toRingHom hf,
        sup_eq_left.mpr hk]
    rw [← hs]
    exact hx
  · intro x
    obtain ⟨y, rfl⟩ := J.toCotangent_surjective x
    obtain ⟨z, hz⟩ := hf y
    have hzI : z ∈ I := by
      rw [he]
      change f z ∈ J
      exact hz ▸ y.property
    refine ⟨I.toCotangent ⟨z, hzI⟩, ?_⟩
    rw [Ideal.mapCotangent_toCotangent]
    exact congrArg J.toCotangent (Subtype.ext hz)

open scoped CategoryTheory.Obj

private lemma adjacent_bijective {S V : Scheme.{u}} (v : V ⟶ S) [IsAffine V]
    {G H : CommGrp (Over S)} (f : G ⟶ H) [IsAffineHom H.X.hom]
    (m : ℕ) (hm : (m : Γ(V, ⊤)) = 0)
    (h : IsPullback (grpHom f).left G.X.hom
      (multiplication H m).left (unitOver H).left) :
    Function.Bijective (cotangentMap v f) := by
  let F := Over.pullback v
  let W := F.obj H.X
  let i := F.map (grpHom f)
  let t := F.map (multiplication H m)
  let e := F.map (unitOver H)
  let se : H.X ⟶ Over.mk (𝟙 S) := Over.homMk H.X.hom (by simp)
  let s := F.map se
  let j := F.map (Over.homMk (U := G.X) (V := Over.mk (𝟙 S)) G.X.hom (by simp))
  let A := Γ(W.left, ⊤)
  let I := augmentationIdeal v H
  let Q := CommRingCat.of (A ⧸ I ^ 2)
  let D := CommRingCat.of (A ⧸ I)
  let r : A ⟶ Q := CommRingCat.ofHom (Ideal.Quotient.mk (I ^ 2))
  let q : Q ⟶ D := CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_self (by decide)))
  have hq : (RingHom.ker q.hom)^2 ≤ ⊥ := by
    rw [pow_two (RingHom.ker q.hom), Ideal.mul_le]
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I ^ 2) x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I ^ 2) y
    change Ideal.Quotient.mk I a = 0 at hx
    change Ideal.Quotient.mk I b = 0 at hy
    rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  haveI : IsAffine W.left := by change IsAffine (pullback H.X.hom v); infer_instance
  haveI : IsAffine (F.obj (Over.mk (𝟙 S))).left := by
    change IsAffine (pullback (𝟙 S) v)
    exact IsAffine.of_isIso (pullback.snd (𝟙 S) v)
  have hOver : IsPullback (grpHom f)
      (Over.homMk (U := G.X) (V := Over.mk (𝟙 S)) G.X.hom (by simp))
      (multiplication H m) (unitOver H) :=
    IsPullback.of_map_of_faithful (Over.forget S) h
  have hV : IsPullback i.left j.left t.left e.left :=
    (hOver.map F).map (Over.forget V)
  have hP : IsPushout (overApp t) (overApp e) (overApp i) (overApp j) :=
    isPushout_appTop_of_isPullback hV
  have hse : s ≫ e = (1 : W ⟶ W) := by
    change F.map se ≫ F.map (unitOver H) = _
    rw [← F.map_comp, unitOver, MonObj.comp_one]
    exact CategoryTheory.Functor.map_one F
  have hes : e ≫ s = 𝟙 _ := by
    change F.map (unitOver H) ≫ F.map se = _
    rw [← F.map_comp, ← F.map_id]
    congr 1
    ext
    exact Over.w (unitOver H)
  have hesurj : Function.Surjective (overApp e) := by
    intro y
    refine ⟨overApp s y, ?_⟩
    rw [← overApp_comp_apply, hes]
    simp [overApp]
  haveI : IsClosedImmersion e.left := IsClosedImmersion.of_surjective_of_isAffine _ hesurj
  haveI : IsClosedImmersion i.left := MorphismProperty.of_isPullback hV.flip inferInstance
  have hisurj : Function.Surjective (overApp i) :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine i.left).2
  have hI : I = RingHom.ker (overApp e).hom := by
    ext x
    change (baseChangeUnit v H).appTop x = 0 ↔ e.left.appTop x = 0
    change _ ↔ ((Over.pullback v).map (unitOver H)).left.appTop x = 0
    rw [baseUnit_eq, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    let iso := asIso (pullback.snd (𝟙 S) v)
    have hinj : Function.Injective (pullback.snd (𝟙 S) v).appTop := by
      apply Function.LeftInverse.injective (g := iso.inv.appTop)
      intro a
      change (iso.hom.appTop ≫ iso.inv.appTop) a = a
      rw [← Scheme.Hom.comp_appTop, iso.inv_hom_id]
      simp
    exact ⟨fun hx => by rw [hx, map_zero], fun hx => hinj (hx.trans (map_zero _).symm)⟩
  have hred : overApp (𝟙 W) ≫ r ≫ q = overApp (1 : W ⟶ W) ≫ r ≫ q := by
    ext x
    have hx : x - overApp (1 : W ⟶ W) x ∈ I := by
      rw [hI, RingHom.mem_ker, map_sub, ← hse, overApp_comp_apply, ← overApp_comp_apply e s, hes]
      simp [overApp]
    change Ideal.Quotient.mk I x = Ideal.Quotient.mk I (overApp (1 : W ⟶ W) x)
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have hmQ : (m : Q) = 0 := by
    let a := (pullback.snd H.X.hom v).appTop ≫ r
    simpa only [map_natCast, map_zero] using congrArg (fun x : Γ(V, ⊤) => a x) hm
  have ht : t = (𝟙 W) ^ m := by
    change F.map ((𝟙 H.X) ^ m) = _
    rw [← F.map_id]
    exact map_pow (CategoryTheory.Functor.homMonoidHom F) (𝟙 H.X) m
  have htr : overApp t ≫ r = overApp e ≫ overApp s ≫ r := by
    ext x
    change r (overApp t x) = r (overApp s (overApp e x))
    rw [ht, overApp_pow_firstOrder r q hq _ hred, hmQ, zero_mul, zero_add,
      ← hse, overApp_comp_apply]
  -- The quotient by the square of the augmentation ideal factors through the kernel.
  let d := hP.desc r (overApp s ≫ r) htr
  have hd : overApp i ≫ d = r := hP.inl_desc r (overApp s ≫ r) htr
  have hker : RingHom.ker (overApp i).hom ≤ I ^ 2 := by
    intro x hx
    have hdx := congrArg (fun a : A ⟶ Q => a x) hd
    change d (overApp i x) = Ideal.Quotient.mk (I ^ 2) x at hdx
    change overApp i x = 0 at hx
    rw [hx, map_zero] at hdx
    exact Ideal.Quotient.eq_zero_iff_mem.mp hdx.symm
  letI := (pullback.snd G.X.hom v).appTop.hom.toAlgebra
  letI := (pullback.snd H.X.hom v).appTop.hom.toAlgebra
  let iV := pullback.map G.X.hom v H.X.hom v (grpHom f).left
    (𝟙 V) (𝟙 S) (by simpa only [Category.comp_id] using (Over.w (grpHom f)).symm)
    (by simp)
  have hiV : i.left = iV := baseMap_eq v f
  unfold cotangentMap
  apply cotangent_bijective
  · change I = (augmentationIdeal v G).comap iV.appTop.hom
    rw [← hiV]
    exact augmentation_comap v f
  · change Function.Surjective iV.appTop
    rw [← hiV]
    exact hisurj
  · change RingHom.ker iV.appTop.hom ≤ I ^ 2
    rw [← hiV]
    exact hker

private lemma cotangent_on_rep {S V : Scheme.{u}} (v : V ⟶ S)
    {G H : CommGrp (Over S)} (f : G ⟶ H) (x : augmentationIdeal v H) :
    ∃ h : baseApp v f x ∈ augmentationIdeal v G,
      cotangentMap v f ((augmentationIdeal v H).toCotangent x) =
        (augmentationIdeal v G).toCotangent ⟨baseApp v f x, h⟩ := by
  have hx : baseApp v f x ∈ augmentationIdeal v G :=
    (augmentation_comap v f).le x.property
  refine ⟨hx, ?_⟩
  letI := (pullback.snd G.X.hom v).appTop.hom.toAlgebra
  letI := (pullback.snd H.X.hom v).appTop.hom.toAlgebra
  unfold cotangentMap
  rw [Ideal.mapCotangent_toCotangent]
  apply congrArg (augmentationIdeal v G).toCotangent
  apply Subtype.ext
  exact (congrArg (fun z : pullback G.X.hom v ⟶ pullback H.X.hom v =>
    z.appTop x.val) (baseMap_eq v f)).symm

private lemma cotangent_id_apply {S V : Scheme.{u}} (v : V ⟶ S)
    (G : CommGrp (Over S)) (x : (augmentationIdeal v G).Cotangent) :
    cotangentMap v (𝟙 G) x = x := by
  obtain ⟨y, rfl⟩ := (augmentationIdeal v G).toCotangent_surjective x
  obtain ⟨_, h⟩ := cotangent_on_rep v (𝟙 G) y
  rw [h]
  apply congrArg (augmentationIdeal v G).toCotangent
  apply Subtype.ext
  change baseApp v (𝟙 G) y = y.val
  change overApp ((Over.pullback v).map (𝟙 G.X)) y.val = y.val
  simp [overApp]

private lemma cotangent_comp_apply {S V : Scheme.{u}} (v : V ⟶ S)
    {G H K : CommGrp (Over S)} (f : G ⟶ H) (g : H ⟶ K)
    (x : (augmentationIdeal v K).Cotangent) :
    cotangentMap v (f ≫ g) x = cotangentMap v f (cotangentMap v g x) := by
  obtain ⟨y, rfl⟩ := (augmentationIdeal v K).toCotangent_surjective x
  obtain ⟨_, hfg⟩ := cotangent_on_rep v (f ≫ g) y
  obtain ⟨hg, hg'⟩ := cotangent_on_rep v g y
  obtain ⟨_, hf'⟩ := cotangent_on_rep v f ⟨baseApp v g y, hg⟩
  rw [hfg, hg', hf']
  apply congrArg (augmentationIdeal v G).toCotangent
  apply Subtype.ext
  change baseApp v (f ≫ g) y = baseApp v f (baseApp v g y)
  change overApp ((Over.pullback v).map (grpHom f ≫ grpHom g)) y.val = _
  simp only [baseApp, Functor.map_comp, overApp_comp_apply]

theorem OMA.solution : type_of% @OMA.S_mo_311170.main := by
  intro p _hp S _hnil X U hU N hN k l hk hkl
  letI : IsAffine U.toScheme := hU
  have hN' : (p : Γ(U, ⊤)) ^ N = 0 := by
    simpa only [map_pow, map_natCast, map_zero] using
      congrArg (fun x : Γ(S, U) => U.topIso.inv x) hN
  have hm (n : ℕ) (hn : N ≤ n) : ((p ^ n : ℕ) : Γ(U, ⊤)) = 0 := by
    rw [Nat.cast_pow, ← Nat.add_sub_of_le hn, pow_add, hN', zero_mul]
  induction l, hkl using Nat.le_induction with
  | base =>
      have hId : X.levels.map (homOfLE (le_refl k)) = 𝟙 (X.levels.obj k) :=
        X.levels.map_id k
      rw [hId]
      have hid : (cotangentMap U.ι (𝟙 (X.levels.obj k)) : _ → _) = id :=
        funext (cotangent_id_apply U.ι _)
      rw [hid]
      exact Function.bijective_id
  | succ n hkn ih =>
      letI := X.finite (n + 1)
      have hnext := adjacent_bijective U.ι (X.levels.map (homOfLE (Nat.le_succ n)))
        (p ^ n) (hm n (hk.trans hkn)) (X.kernel n)
      have hcomp : X.levels.map (homOfLE (hkn.trans (Nat.le_succ n))) =
          X.levels.map (homOfLE hkn) ≫ X.levels.map (homOfLE (Nat.le_succ n)) := by
        rw [← X.levels.map_comp]
        rfl
      rw [hcomp]
      have he : (cotangentMap U.ι (X.levels.map (homOfLE hkn) ≫
          X.levels.map (homOfLE (Nat.le_succ n))) : _ → _) =
          cotangentMap U.ι (X.levels.map (homOfLE hkn)) ∘
            cotangentMap U.ι (X.levels.map (homOfLE (Nat.le_succ n))) :=
        funext (cotangent_comp_apply U.ι _ _)
      rw [he]
      exact ih.comp hnext
