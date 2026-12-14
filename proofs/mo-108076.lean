import OMAStatements.S_mo_108076

/-
Crux. For every universe u and field k : Type u, let U₀ and U₁ be the
affine opens of the triangle X₁(X₁ − X₀)(X₁ − X₂) = 0 where X₂ and X₀
respectively are invertible. There is an additive equivalence e from
Γ(U₀ ∩ U₁, 𝒪) to (Fin 3 × ℤ) →₀ k. For every a : k and b in the
overlap ring, e(a · b) = a • e(b). For every b in the overlap ring,
(∃ a₀ : Γ(U₀, 𝒪), a₀|_{U₀ ∩ U₁} = b) if and only if
∀ p : Fin 3 × ℤ, p.2 < (p.1.val : ℤ) → e(b)(p) = 0. Likewise,
(∃ a₁ : Γ(U₁, 𝒪), a₁|_{U₀ ∩ U₁} = b) if and only if
∀ p : Fin 3 × ℤ, 0 < p.2 → e(b)(p) = 0.
-/



namespace OMA
open CategoryTheory Opposite AlgebraicGeometry
open S_mo_108076

universe u
variable {X : Scheme.{u}}

private def res {V W : X.Opens} (h : V ≤ W) : Γ(X, W) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem res_comp {V W Z : X.Opens} (h : V ≤ W) (h' : W ≤ Z)
    (a : Γ(X, Z)) : res h (res h' a) = res (h.trans h') a := by
  dsimp [res]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem res_self {V : X.Opens} (h : V ≤ V) (a : Γ(X, V)) :
    res h a = a := by
  have hh : (homOfLE h).op = 𝟙 (op V) := Subsingleton.elim _ _
  simp [res, hh]

private noncomputable def twoCochain {U : Fin 2 → X.Opens}
    (b : Γ(X, U 0 ⊓ U 1)) : CechOne U :=
  fun i j =>
    if hij : i = j then 0
    else if hi : i = 0 then
      res (by
        have hj : j = 1 := by omega
        subst i
        subst j
        exact le_rfl) b
    else
      -res (by
        have hi' : i = 1 := by omega
        have hj : j = 0 := by omega
        subst i
        subst j
        exact (inf_comm _ _).le) b

private theorem twoCochain_cocycle {U : Fin 2 → X.Opens} (b : Γ(X, U 0 ⊓ U 1)) :
    IsCocycle (twoCochain b) := by
  intro i j l
  change res _ (twoCochain b i j) + res _ (twoCochain b j l) = res _ (twoCochain b i l)
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [twoCochain, res_comp]

private theorem cocycle_eq_twoCochain {U : Fin 2 → X.Opens} {w : CechOne U}
    (hw : IsCocycle w) : w = twoCochain (w 0 1) := by
  have hdiag (i : Fin 2) : w i i = 0 := by
    have h := hw i i i
    change res _ (w i i) + res _ (w i i) = res _ (w i i) at h
    have he : U i ⊓ U i ⊓ U i = U i ⊓ U i := by simp
    have he' : res (show U i ⊓ U i ⊓ U i ≤ U i ⊓ U i from inf_le_left)
        (w i i) = 0 := by
      linear_combination h
    have hh := congrArg (res he.ge) he'
    simpa only [res_comp, res_self, map_zero] using hh
  have hswap : w 1 0 = -res (inf_comm _ _).le (w 0 1) := by
    have h := hw 0 1 0
    change res _ (w 0 1) + res _ (w 1 0) = res _ (w 0 0) at h
    rw [hdiag, map_zero] at h
    have he : U 0 ⊓ U 1 ⊓ U 0 = U 1 ⊓ U 0 := by ac_rfl
    have hh := congrArg (res he.ge) h
    rw [map_add, res_comp, res_comp, map_zero, res_self] at hh
    exact eq_neg_of_add_eq_zero_right hh
  funext i j
  fin_cases i <;> fin_cases j <;> simp [twoCochain, res_self, hdiag, hswap]

private theorem res_scalar {k : Type u} [Field k] (f : X ⟶ fieldSpec k)
    {V W : X.Opens} (h : V ≤ W) (a : k) :
    res h (scalarSection f W a) = scalarSection f V a := by
  dsimp only [res, scalarSection]
  have hh := Scheme.Hom.appLE_map f (U := ⊤) (V := W) (V' := V)
    (by simp) (homOfLE h).op
  rw [← CommRingCat.comp_apply, Category.assoc]
  exact congrArg (fun g : Γ(fieldSpec k, ⊤) ⟶ Γ(X, V) =>
    (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g).hom) a) hh

private noncomputable def coboundary {U : Fin 2 → X.Opens} (a : ∀ i, Γ(X, U i)) :
    CechOne U := fun i j => res inf_le_right (a j) - res inf_le_left (a i)

private theorem coboundary_isCocycle {U : Fin 2 → X.Opens} (a : ∀ i, Γ(X, U i)) :
    IsCocycle (coboundary a) := by
  intro i j l
  change res _ (coboundary a i j) + res _ (coboundary a j l) = res _ (coboundary a i l)
  simp only [coboundary, map_sub, res_comp]
  ring

private theorem isCoboundary_iff_two {U : Fin 2 → X.Opens} {w : CechOne U} (hw : IsCocycle w) :
    IsCoboundary w ↔ ∃ (a₀ : Γ(X, U 0)) (a₁ : Γ(X, U 1)),
      w 0 1 = res inf_le_right a₁ - res inf_le_left a₀ := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a 0, a 1, ha 0 1⟩
  · rintro ⟨a₀, a₁, h⟩
    let a : ∀ i : Fin 2, Γ(X, U i) :=
      Fin.cases a₀ (fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ a₁)
    have ha : w 0 1 = coboundary a 0 1 := by
      change w 0 1 = res inf_le_right (a 1) - res inf_le_left (a 0)
      have hsucc : a 1 = a₁ := by
        change a (Fin.succ (0 : Fin 1)) = a₁
        dsimp only [a, Fin.cases_succ]
      rwa [hsucc]
    have heq := (cocycle_eq_twoCochain hw).trans
      ((congrArg twoCochain ha).trans (cocycle_eq_twoCochain (coboundary_isCocycle a)).symm)
    exact ⟨a, fun i j => congrFun (congrFun heq i) j⟩

private theorem twoChart_HOne {k : Type u} [Field k] {f : X ⟶ fieldSpec k}
    (U : Fin 2 → X.Opens) (hu : ∀ i, IsAffineOpen (U i)) (hc : (⨆ i, U i) = ⊤)
    (z₀ : Γ(X, U 0 ⊓ U 1))
    (hn : ∀ (a₀ : Γ(X, U 0)) (a₁ : Γ(X, U 1)),
      z₀ ≠ res inf_le_right a₁ - res inf_le_left a₀)
    (hs : ∀ b : Γ(X, U 0 ⊓ U 1), ∃ (a : k) (a₀ : Γ(X, U 0)) (a₁ : Γ(X, U 1)),
      b - scalarSection f (U 0 ⊓ U 1) a * z₀ = res inf_le_right a₁ - res inf_le_left a₀) :
    HOneDimensionOne f := by
  let z := twoCochain z₀
  have hz : IsCocycle z := twoCochain_cocycle _
  have h01 : z 0 1 = z₀ := by simp [z, twoCochain, res_self]
  refine ⟨2, U, hu, hc, z, hz, ?_, ?_⟩
  · intro h
    obtain ⟨a₀, a₁, ha⟩ := (isCoboundary_iff_two hz).mp h
    exact hn a₀ a₁ (h01.symm.trans ha)
  · intro w hw
    obtain ⟨a, a₀, a₁, ha⟩ := hs (w 0 1)
    refine ⟨a, (isCoboundary_iff_two ?_).mpr ⟨a₀, a₁, ?_⟩⟩
    · intro i j l
      change res _ (_ - _ * _) + res _ (_ - _ * _) = res _ (_ - _ * _)
      have h₁ := hw i j l
      have h₂ := hz i j l
      change res _ _ + res _ _ = res _ _ at h₁ h₂
      simp only [map_sub, map_mul, res_scalar]
      rw [← h₁, ← h₂]
      ring
    · change w 0 1 - _ * z 0 1 = _
      rwa [h01]

private theorem twoChart_HOne_of_coordinates {k : Type u} [Field k] {f : X ⟶ fieldSpec k}
    (U : Fin 2 → X.Opens) (hu : ∀ i, IsAffineOpen (U i)) (hc : (⨆ i, U i) = ⊤)
    (e : Γ(X, U 0 ⊓ U 1) ≃+ ((Fin 3 × ℤ) →₀ k))
    (hk : ∀ (a : k) (b : Γ(X, U 0 ⊓ U 1)),
      e (scalarSection f (U 0 ⊓ U 1) a * b) = a • e b)
    (h₀ : ∀ b, (∃ a₀ : Γ(X, U 0), res inf_le_left a₀ = b) ↔
      ∀ p : Fin 3 × ℤ, p.2 < (p.1.val : ℤ) → e b p = 0)
    (h₁ : ∀ b, (∃ a₁ : Γ(X, U 1), res inf_le_right a₁ = b) ↔
      ∀ p : Fin 3 × ℤ, 0 < p.2 → e b p = 0) :
    HOneDimensionOne f := by
  classical
  let p₀ : Fin 3 × ℤ := (2, 1)
  let z := e.symm (Finsupp.single p₀ 1)
  have hz : e z = Finsupp.single p₀ 1 := e.apply_symm_apply _
  apply twoChart_HOne U hu hc z
  · intro a₀ a₁ h
    have ha₀ := (h₀ _).mp ⟨a₀, rfl⟩ p₀ (by decide)
    have ha₁ := (h₁ _).mp ⟨a₁, rfl⟩ p₀ (by decide)
    have h' := congrArg (fun b => e b p₀) h
    simp [hz, ha₀, ha₁] at h'
  · intro b
    let a := e b p₀
    let v := e b - a • Finsupp.single p₀ 1
    let v₀ := v.filter (fun p => (p.1.val : ℤ) ≤ p.2 ∧ 0 < p.2)
    let v₁ := v.filter (fun p => p.2 ≤ 0)
    obtain ⟨a₀, ha₀⟩ := (h₀ (e.symm (-v₀))).mpr (by
      intro p hp
      simp [v₀, Finsupp.filter_apply, not_le.mpr hp])
    obtain ⟨a₁, ha₁⟩ := (h₁ (e.symm v₁)).mpr (by
      intro p hp
      simp [v₁, Finsupp.filter_apply, not_le.mpr hp])
    refine ⟨a, a₀, a₁, e.injective ?_⟩
    rw [map_sub, hk, hz, map_sub, ha₀, ha₁, e.apply_symm_apply, e.apply_symm_apply]
    change v = v₁ - -v₀
    ext p
    by_cases hleft : (p.1.val : ℤ) ≤ p.2
    · by_cases hright : p.2 ≤ 0
      · simp [v₀, v₁, Finsupp.filter_apply, hleft, hright, not_lt.mpr hright]
      · simp [v₀, v₁, Finsupp.filter_apply, hleft, hright, lt_of_not_ge hright]
    · by_cases hright : p.2 ≤ 0
      · simp [v₀, v₁, Finsupp.filter_apply, hleft, hright]
      · have hp : p = p₀ := by
          apply Prod.ext
          · apply Fin.ext
            change p.1.val = 2
            have := p.1.isLt
            omega
          · change p.2 = 1
            have := p.1.isLt
            omega
        subst p
        simp [v, a, v₀, v₁, Finsupp.filter_apply, p₀]

end OMA


namespace OMA
open CategoryTheory Opposite AlgebraicGeometry
open S_mo_108076

universe u

private theorem field_evaluation_injective {k : Type u} [Field k]
    {V : (fieldSpec k).Opens} {p : fieldSpec k} (hp : p ∈ V) :
    Function.Injective ((fieldSpec k).evaluation V p hp).hom := by
  have hV : V = ⊤ := top_unique (fun q _ => (Subsingleton.elim p q) ▸ hp)
  subst V
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  have h := (RingHom.comp ((fieldSpec k).evaluation ⊤ p hp).hom e.symm.toRingHom).injective
  intro x y hxy
  apply e.injective
  apply h
  simpa using hxy

private theorem residueMap_injective {Y X : Scheme.{u}} (f : Y ⟶ X) (p : Y) :
    Function.Injective (f.residueFieldMap p).hom :=
  (f.residueFieldMap p).hom.injective

private theorem cartierPoint_principal {X : Scheme.{u}} (x : X)
    (hc : IsEffectiveCartier (X.fromSpecResidueField x)) :
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).IsPrincipal := by
  let f := X.fromSpecResidueField x
  haveI : IsClosedImmersion f := hc.1
  obtain ⟨U, hx, r, _, hr⟩ := hc.2 x
  let K := X.residueField x
  let p := IsLocalRing.closedPoint K
  have hpx : f p = x := X.fromSpecResidueField_apply x p
  have hp : f p ∈ U.1 := hpx.symm ▸ hx
  have hInjectF := residueMap_injective f p
  have hInjectEval : Function.Injective ((Spec (X.residueField x)).evaluation
      (f ⁻¹ᵁ U.1) p hp).hom := field_evaluation_injective (k := K) hp
  have he :
      RingHom.ker (f.app U.1).hom = RingHom.ker (X.evaluation U.1 x hx).hom := by
    ext a
    simp only [RingHom.mem_ker]
    have h := Scheme.evaluation_naturality_apply f p hp a
    change (f.residueFieldMap p).hom ((X.evaluation U.1 (f p) hp).hom a) =
      ((Spec (X.residueField x)).evaluation (f ⁻¹ᵁ U.1) p hp).hom ((f.app U.1).hom a) at h
    have h' : (X.evaluation U.1 (f p) hp).hom a = 0 ↔
        (X.evaluation U.1 x hx).hom a = 0 := by
      change X.evaluation U.1 (f p) hp a = 0 ↔ X.evaluation U.1 x hx a = 0
      simp only [Scheme.evaluation_eq_zero_iff_notMem_basicOpen, hpx]
    constructor
    · intro ha
      apply h'.mp
      apply hInjectF
      rw [ha, map_zero] at h
      simpa only [map_zero] using h
    · intro ha
      apply hInjectEval
      rw [h'.mpr ha, map_zero] at h
      simpa only [map_zero] using h.symm
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U.1)
  let q := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) q := U.2.isLocalization_stalk ⟨x, hx⟩
  have hq : q = RingHom.ker (X.evaluation U.1 x hx).hom := by
    change (U.2.primeIdealOf ⟨x, hx⟩).asIdeal = _
    rw [U.2.primeIdealOf_eq_map_closedPoint]
    change Ideal.comap _ (IsLocalRing.maximalIdeal _) = _
    rw [← IsLocalRing.ker_residue, RingHom.comap_ker]
    rfl
  have hr' : q = Ideal.span {r} := by
    change f.ker.ideal U = _ at hr
    rwa [f.ker_apply, he, ← hq] at hr
  refine ⟨⟨algebraMap Γ(X, U.1) (X.presheaf.stalk x) r, ?_⟩⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q, hr', Ideal.map_span, Set.image_singleton]

private theorem tangent_not_principal {k R : Type u} [Field k] [CommRing R]
    (I : Ideal R) (f : R →+* TrivSqZeroExt k (k × k))
    (hf : ∀ a ∈ I, (f a).fst = 0)
    (hx : ∃ x ∈ I, f x = TrivSqZeroExt.inr (1, 0))
    (hy : ∃ y ∈ I, f y = TrivSqZeroExt.inr (0, 1)) :
    ¬ I.IsPrincipal := by
  rintro ⟨⟨r, hr⟩⟩
  change I = Ideal.span {r} at hr
  let e₁ : TrivSqZeroExt k (k × k) := TrivSqZeroExt.inr (1, 0)
  let e₂ : TrivSqZeroExt k (k × k) := TrivSqZeroExt.inr (0, 1)
  have hr0 : (f r).fst = 0 := hf r (hr.symm ▸ Ideal.mem_span_singleton_self r)
  obtain ⟨x, hxI, hx⟩ := hx
  obtain ⟨y, hyI, hy⟩ := hy
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hr ▸ hxI)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hr ▸ hyI)
  have ha : f a * f r = e₁ := by rw [← map_mul, ha, hx]
  have hb : f b * f r = e₂ := by rw [← map_mul, hb, hy]
  have ha₁ := congrArg (fun t : TrivSqZeroExt k (k × k) => t.snd.1) ha
  have ha₂ := congrArg (fun t : TrivSqZeroExt k (k × k) => t.snd.2) ha
  have hb₂ := congrArg (fun t : TrivSqZeroExt k (k × k) => t.snd.2) hb
  simp [TrivSqZeroExt.snd_mul, hr0, e₁, e₂] at ha₁ ha₂ hb₂
  rcases ha₂ with ha | hr
  · simp [ha] at ha₁
  · simp [hr] at hb₂

private theorem not_cartier_of_tangents {k : Type u} [Field k] {X : Scheme.{u}}
    {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (f : Γ(X, U) →+* TrivSqZeroExt k (k × k))
    (hf : RingHom.ker ((TrivSqZeroExt.fstHom k k (k × k)).toRingHom.comp f) =
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
    (ha : ∃ a, f a = TrivSqZeroExt.inr (1, 0))
    (hb : ∃ b, f b = TrivSqZeroExt.inr (0, 1)) :
    ¬ IsEffectiveCartier (X.fromSpecResidueField x) := by
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) p := hU.isLocalization_stalk ⟨x, hx⟩
  let g := algebraMap Γ(X, U) (X.presheaf.stalk x)
  letI hunit (s : p.primeCompl) : IsUnit (f s) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    intro hs
    apply s.2
    change (s : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal
    rw [← hf]
    exact hs
  let F : X.presheaf.stalk x →+* TrivSqZeroExt k (k × k) := IsLocalization.lift hunit
  have hF (r : Γ(X, U)) : F (g r) = f r := IsLocalization.lift_eq hunit r
  have hm : p.map g = IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal _ _
  have hle : p.map g ≤ RingHom.ker ((TrivSqZeroExt.fstHom k k (k × k)).toRingHom.comp F) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change (F (g r)).fst = 0
    rw [hF]
    exact show r ∈ RingHom.ker ((TrivSqZeroExt.fstHom k k (k × k)).toRingHom.comp f) from hf.symm ▸ hr
  intro hcartier
  apply tangent_not_principal (IsLocalRing.maximalIdeal _) F
    (fun a ha => hle (hm.symm ▸ ha)) _ _ (cartierPoint_principal x hcartier)
  · obtain ⟨a, ha⟩ := ha
    refine ⟨g a, hm ▸ Ideal.mem_map_of_mem g ?_, (hF a).trans ha⟩
    change a ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal
    rw [← hf]
    exact congrArg TrivSqZeroExt.fst ha
  · obtain ⟨b, hb⟩ := hb
    refine ⟨g b, hm ▸ Ideal.mem_map_of_mem g ?_, (hF b).trans hb⟩
    change b ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal
    rw [← hf]
    exact congrArg TrivSqZeroExt.fst hb

end OMA


namespace OMA
open CategoryTheory Opposite AlgebraicGeometry
open S_mo_108076 MvPolynomial HomogeneousLocalization

universe u
variable (k : Type u) [Field k]

private abbrev grade := polynomialGrading k 2
private abbrev poly := MvPolynomial (Fin 3) k
private abbrev chart (i : Fin 3) := Away (grade k) (X i)
private abbrev chartPoly (i : Fin 3) := MvPolynomial {j : Fin 3 // j ≠ i} k

private noncomputable def coordFraction (i j : Fin 3) : chart k i :=
  Away.mk (grade k) (isHomogeneous_X k i) 1 (X j) (isHomogeneous_X k j)

private noncomputable def chartC (i : Fin 3) : k →+* chart k i :=
  (fromZeroRingHom (grade k) (Submonoid.powers (X i))).comp
    { toFun := fun a => ⟨C a, isHomogeneous_C _ a⟩
      map_one' := Subtype.ext C.map_one
      map_zero' := Subtype.ext C.map_zero
      map_add' := fun a b => Subtype.ext (C.map_add a b)
      map_mul' := fun a b => Subtype.ext (C.map_mul a b) }

private noncomputable def dehomogRaw (i : Fin 3) : poly k →+* chartPoly k i :=
  eval₂Hom C (fun j => if h : j = i then 1 else X ⟨j, h⟩)

private theorem dehomogRaw_X_self (i : Fin 3) :
    dehomogRaw k i (X i) = 1 := by
  simp [dehomogRaw]

private noncomputable def dehomog (i : Fin 3) : chart k i →+* chartPoly k i :=
  (Localization.awayLift (dehomogRaw k i) (X i)
    (isUnit_iff_exists_inv.mpr ⟨1, by rw [dehomogRaw_X_self, mul_one]⟩)).comp
    (algebraMap (chart k i) (Localization.Away (X i : poly k)))

private theorem dehomog_mk (i : Fin 3) (n : ℕ) (p : poly k)
    (hp : p.IsHomogeneous n) :
    dehomog k i (Away.mk (grade k) (isHomogeneous_X k i) n p (by simpa using hp)) =
      dehomogRaw k i p := by
  have h : IsUnit (dehomogRaw k i (X i)) := by
    rw [dehomogRaw_X_self]
    exact isUnit_one
  change Localization.awayLift (dehomogRaw k i) (X i) h
    (Localization.mk p ⟨(X i) ^ n, ⟨n, rfl⟩⟩) = dehomogRaw k i p
  have h' : dehomogRaw k i (X i) * 1 = 1 := by simp [dehomogRaw_X_self]
  simpa only [one_pow, mul_one] using
    Localization.awayLift_mk (dehomogRaw k i) (X i) p 1 h' n

private noncomputable def chartInv (i : Fin 3) : chartPoly k i →+* chart k i :=
  eval₂Hom (chartC k i) (fun j => coordFraction k i j.1)

private theorem chart_dehomogC (i : Fin 3) (a : k) :
    dehomog k i (chartC k i a) = C a := by
  change dehomog k i (Away.mk (grade k) (isHomogeneous_X k i) 0 (C a) _) = _
  rw [dehomog_mk k i 0 (C a) (isHomogeneous_C _ _)]
  simp [dehomogRaw]

private theorem dehomog_chartInv (i : Fin 3) :
    (dehomog k i).comp (chartInv k i) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [chartInv, chart_dehomogC]
  · intro j
    change dehomog k i (chartInv k i (X j)) = X j
    rw [chartInv, eval₂Hom_X', coordFraction, dehomog_mk k i 1 _ (isHomogeneous_X k j.val)]
    simp [dehomogRaw, j.2]

private theorem eval₂Hom_scale {R B σ : Type*} [CommSemiring R] [CommSemiring B]
    (f : R →+* B) (g : σ → B) (c : B) {n : ℕ} (p : MvPolynomial σ R)
    (hp : p.IsHomogeneous n) :
    eval₂Hom f (fun j => c * g j) p = c ^ n * eval₂Hom f g p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => arg 2; rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : d.degree = n := by
    by_contra h
    exact (mem_support_iff.mp hd) (hp.coeff_eq_zero h)
  simp only [eval₂Hom_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hdeg]
  ac_rfl

private theorem chartInv_dehomog (i : Fin 3) (a : chart k i) :
    chartInv k i (dehomog k i a) = a := by
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (grade k) (isHomogeneous_X k i) a
  have hp' : p.IsHomogeneous n := by simpa using hp
  rw [dehomog_mk k i n p hp']
  apply val_injective
  let B := Localization.Away (X i : poly k)
  let g : poly k →+* B := algebraMap _ _
  let h : chart k i →+* B := algebraMap _ _
  let c : B := IsLocalization.Away.invSelf (X i : poly k)
  have hc : g (X i) * c = 1 := IsLocalization.Away.mul_invSelf _
  change h (chartInv k i (dehomogRaw k i p)) = _
  have hf : (h.comp (chartInv k i)).comp (dehomogRaw k i) =
      eval₂Hom (g.comp C) (fun j => c * g (X j)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change h (chartInv k i (dehomogRaw k i (C r))) = _
      simp only [dehomogRaw, chartInv, eval₂Hom_C, RingHom.comp_apply]
      rfl
    · intro j
      change h (chartInv k i (dehomogRaw k i (X j))) = _
      by_cases hj : j = i
      · subst j
        rw [dehomogRaw_X_self, map_one, map_one, eval₂Hom_X', mul_comm, hc]
      · simp only [dehomogRaw, eval₂Hom_X', dif_neg hj, chartInv, coordFraction, h]
        change Localization.mk (X j) _ = c * g (X j)
        rw [mul_comm]
        simp [c, g, IsLocalization.Away.invSelf, Localization.mk_eq_mk',
          IsLocalization.mul_mk'_eq_mk'_of_mul]
        rfl
  change ((h.comp (chartInv k i)).comp (dehomogRaw k i)) p = _
  rw [hf, eval₂Hom_scale _ _ _ _ hp']
  have hg : eval₂Hom (g.comp C) (fun j => g (X j)) = g := by
    apply MvPolynomial.ringHom_ext <;> intro r <;> simp
  rw [hg]
  change c ^ n * g p = Localization.mk p _
  rw [Localization.mk_eq_mk']
  apply (IsLocalization.eq_mk'_iff_mul_eq (M := Submonoid.powers (X i : poly k))).mpr
  change c ^ n * g p * g ((X i) ^ n) = g p
  rw [map_pow, mul_right_comm, ← mul_pow, mul_comm c, hc, one_pow, one_mul]

private noncomputable def chartRingEquiv (i : Fin 3) : chart k i ≃+* chartPoly k i :=
  RingEquiv.ofRingHom (dehomog k i) (chartInv k i)
    (dehomog_chartInv k i) (RingHom.ext (chartInv_dehomog k i))

private noncomputable abbrev plane := Proj (grade k)

private def coordinate_mem_grade (i : Fin 3) : (X i : poly k) ∈ grade k 1 :=
  isHomogeneous_X k i

private noncomputable def planeOpen (i : Fin 3) : (plane k).affineOpens :=
  ⟨Proj.basicOpen (grade k) (X i),
    Proj.isAffineOpen_basicOpen (grade k) _ (coordinate_mem_grade k i) Nat.zero_lt_one⟩

private theorem planeOpen_cover : (⨆ i : Fin 3, (planeOpen k i).1) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, coordinate_mem_grade k i⟩)
  apply top_unique
  suffices h : ∀ p : poly k, p ∈ Algebra.adjoin (grade k 0) (Set.range (X : Fin 3 → poly k)) by
    exact fun p _ => h p
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
      exact Subalgebra.algebraMap_mem (Algebra.adjoin (grade k 0)
        (Set.range (X : Fin 3 → poly k))) (⟨C a, isHomogeneous_C _ a⟩ : grade k 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

private noncomputable def planeOpenRingEquiv (i : Fin 3) :
    Γ(plane k, (planeOpen k i).1) ≃+* chartPoly k i :=
  ((Proj.basicOpenIsoAway (grade k) (X i) (coordinate_mem_grade k i)
    Nat.zero_lt_one).symm.commRingCatIsoToRingEquiv).trans (chartRingEquiv k i)

private theorem plane_smooth : Smooth (projectiveSpaceMap k 2) := by
  letI : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth.{u}) (f := projectiveSpaceMap k 2)
    (fun i => (planeOpen k i).1) (planeOpen_cover k) ?_
  intro i
  let e := Proj.basicOpenIsoSpec (grade k) (X i) (coordinate_mem_grade k i) Nat.zero_lt_one
  let j := Proj.awayι (grade k) (X i) (coordinate_mem_grade k i) Nat.zero_lt_one
  haveI hlocal : Smooth (j ≫ projectiveSpaceMap k 2) := by
    dsimp only [j]
    rw [projectiveSpaceMap, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      HasRingHomProperty.Spec_iff (P := @Smooth)]
    have heq : ((GradedRing.projZeroRingHom' (grade k)).comp (C : k →+* poly k)) =
        { toFun := fun a => ⟨C a, isHomogeneous_C _ a⟩
          map_one' := Subtype.ext C.map_one
          map_zero' := Subtype.ext C.map_zero
          map_add' := fun a b => Subtype.ext (C.map_add a b)
          map_mul' := fun a b => Subtype.ext (C.map_mul a b) } := by
      apply RingHom.ext
      intro a
      exact GradedRing.projZeroRingHom'_apply_coe (grade k) ⟨C a, isHomogeneous_C _ a⟩
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, heq]
    change (chartC k i).Smooth
    have he : (chartRingEquiv k i).toRingHom.comp (chartC k i) = C :=
      RingHom.ext (chart_dehomogC k i)
    have hc : (C : k →+* chartPoly k i).Smooth := by
      rw [show (C : k →+* chartPoly k i) = algebraMap k (chartPoly k i) from rfl,
        RingHom.smooth_algebraMap]
      constructor <;> infer_instance
    rw [← he] at hc
    exact (RingHom.Smooth.respectsIso.cancel_right_isIso (CommRingCat.ofHom (chartC k i))
      (chartRingEquiv k i).toCommRingCatIso.hom).mp hc
  have h : Smooth (e.hom ≫ (j ≫ projectiveSpaceMap k 2)) := inferInstance
  change Smooth (e.hom ≫ (e.inv ≫ (Proj.basicOpen (grade k) (X i)).ι) ≫
    projectiveSpaceMap k 2) at h
  unfold planeOpen
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h

end OMA


namespace OMA
open CategoryTheory Opposite AlgebraicGeometry

universe u
variable {X : Scheme.{u}}

private def restrictIdeal {U V : X.Opens} (h : V ≤ U) (J : Ideal Γ(X, U)) :
    Ideal Γ(X, V) := J.map (X.presheaf.map (homOfLE h).op).hom

private theorem restrictIdeal_comp {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V)
    (J : Ideal Γ(X, U)) : restrictIdeal h' (restrictIdeal h J) =
      restrictIdeal (h'.trans h) J := by
  simp only [restrictIdeal, Ideal.map_map, ← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl

private theorem restrictIdeal_self {U : X.Opens} (J : Ideal Γ(X, U)) :
    restrictIdeal (le_refl U) J = J := by
  simp [restrictIdeal]

private theorem restrictIdeal_comap_congr {U V W W' : X.Opens} (e : W = W')
    (hU : W ≤ U) (hV : W ≤ V) (hU' : W' ≤ U) (hV' : W' ≤ V)
    (J : Ideal Γ(X, U)) :
    (restrictIdeal hU J).comap (X.presheaf.map (homOfLE hV).op).hom =
      (restrictIdeal hU' J).comap (X.presheaf.map (homOfLE hV').op).hom := by
  subst W'
  rfl

private noncomputable def idealOnOpen (U : X.Opens) (J : Ideal Γ(X, U)) :
    U.toScheme.IdealSheafData :=
  .ofIdealTop (restrictIdeal (X := X) (V := U.ι ''ᵁ ⊤) U.ι_image_top.le J)

private theorem idealOnOpen_ideal (U : X.Opens) (J : Ideal Γ(X, U))
    (W : U.toScheme.affineOpens) :
    (idealOnOpen U J).ideal W = restrictIdeal (U.ι_image_le W.1) J := by
  change Ideal.map ((U.toScheme.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom)
    (restrictIdeal (X := X) (V := U.ι ''ᵁ ⊤) U.ι_image_top.le J) = _
  rw [Scheme.Opens.toScheme_presheaf_map, Quiver.Hom.unop_op,
    Scheme.Hom.opensFunctor_map_homOfLE]
  exact restrictIdeal_comp _ _ _

private theorem map_idealOnOpen_ideal {U : X.Opens} [QuasiCompact U.ι]
    (J : Ideal Γ(X, U)) (V : X.affineOpens) (h : IsAffineOpen (U.ι ⁻¹ᵁ V.1)) :
    ((idealOnOpen U J).map U.ι).ideal V =
      (restrictIdeal (inf_le_left : U ⊓ V.1 ≤ U) J).comap
        (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V.1 ≤ V.1)).op).hom := by
  rw [Scheme.IdealSheafData.ideal_map _ _ _ h, idealOnOpen_ideal,
    Scheme.Opens.ι_app]
  have e : U.ι ''ᵁ U.ι ⁻¹ᵁ V.1 = U ⊓ V.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact restrictIdeal_comap_congr e _ _ _ _ J

private noncomputable def gluedIdeals {ι : Type*} (U : ι → X.Opens)
    (J : ∀ i, Ideal Γ(X, U i)) : X.IdealSheafData :=
  ⨅ i, (idealOnOpen (U i) (J i)).map (U i).ι

private theorem gluedIdeals_ideal {ι : Type*} [Finite ι] (U : ι → X.affineOpens)
    [∀ i, QuasiCompact (U i).1.ι] (J : ∀ i, Ideal Γ(X, (U i).1))
    (ha : ∀ i j, IsAffineOpen ((U i).1.ι ⁻¹ᵁ (U j).1))
    (hJ : ∀ i j, restrictIdeal (inf_le_left : (U i).1 ⊓ (U j).1 ≤ _) (J i) =
      restrictIdeal (inf_le_right : (U i).1 ⊓ (U j).1 ≤ _) (J j)) (j : ι) :
    (gluedIdeals (fun i => (U i).1) J).ideal (U j) = J j := by
  rw [gluedIdeals, Scheme.IdealSheafData.ideal_iInf]
  have hEq (i : ι) := (map_idealOnOpen_ideal (J i) (U j) (ha i j)).trans
    (congrArg (fun K => K.comap (X.presheaf.map (homOfLE inf_le_right).op).hom) (hJ i j))
  rw [iInf_apply, iInf_congr hEq]
  apply le_antisymm
  · refine (iInf_le _ j).trans ?_
    let V := (U j).1
    change (restrictIdeal (inf_le_right : V ⊓ V ≤ V) (J j)).comap
      (X.presheaf.map (homOfLE (inf_le_right : V ⊓ V ≤ V)).op).hom ≤ J j
    have he : V ⊓ V = V := inf_idem V
    rw [restrictIdeal_comap_congr he inf_le_right inf_le_right (le_refl V) (le_refl V)]
    simp [restrictIdeal]
  · exact le_iInf fun _ => Ideal.le_comap_map

end OMA


namespace OMA
open CategoryTheory Opposite AlgebraicGeometry MvPolynomial
open S_mo_108076
open scoped Polynomial

universe u
variable (k : Type u) [Field k]

private theorem height_two (P : Ideal k[X][X]) [P.IsMaximal] : P.height = 2 := by
  let Q := P.under k[X]
  haveI : Q.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
  have hp := Polynomial.height_eq_height_add_one Q P
  let R := Q.under k
  have hq := Polynomial.height_eq_height_add_one R Q
  haveI : R.IsPrime := Ideal.IsPrime.comap _
  have hr : R = ⊥ := Ideal.eq_bot_of_prime R
  rw [hr, Ideal.height_bot, zero_add] at hq
  rw [hp, hq]
  norm_num

private noncomputable def twoVarPolyEquiv (i : Fin 3) :
    MvPolynomial {j : Fin 3 // j ≠ i} k ≃+* k[X][X] := by
  let e : {j : Fin 3 // j ≠ i} ≃ Fin 2 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl]
    simp)
  exact ((MvPolynomial.renameEquiv k e).trans (MvPolynomial.finSuccEquiv k 1)).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv)

private theorem closedPoint_dimension {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (e : Γ(X, U) ≃+* k[X][X]) {x : X} (hx : x ∈ U) (hxc : IsClosed ({x} : Set X)) :
    ringKrullDim (X.presheaf.stalk x) = 2 := by
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  let q := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  haveI : q.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨x, hx⟩ hxc
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) q := hU.isLocalization_stalk ⟨x, hx⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q, ← RingEquiv.height_map e q]
  rw [height_two k (q.map e)]
  norm_num

end OMA



namespace OMA
open CategoryTheory Opposite AlgebraicGeometry MvPolynomial HomogeneousLocalization
open S_mo_108076
open scoped nonZeroDivisors

universe u
variable (k : Type u) [Field k]

private noncomputable def formSection (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n)
    (i : Fin 3) : Γ(plane k, (planeOpen k i).1) :=
  Proj.awayToSection (grade k) (X i) (Away.mk (grade k) (coordinate_mem_grade k i) n p
    (by simpa using hp))

private theorem planeOpenRingEquiv_formSection (n : ℕ) (p : poly k)
    (hp : p.IsHomogeneous n) (i : Fin 3) :
    planeOpenRingEquiv k i (formSection k n p hp i) = dehomogRaw k i p := by
  let e := (Proj.basicOpenIsoAway (grade k) (X i) (coordinate_mem_grade k i)
    Nat.zero_lt_one).commRingCatIsoToRingEquiv
  change dehomog k i (e.symm (e (Away.mk (grade k) (coordinate_mem_grade k i) n p _))) = _
  rw [e.symm_apply_apply]
  exact dehomog_mk k i n p hp

private theorem formSection_ne_zero (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n)
    (hne : p ≠ 0) (i : Fin 3) : formSection k n p hp i ≠ 0 := by
  intro he
  let e := (Proj.basicOpenIsoAway (grade k) (X i) (coordinate_mem_grade k i)
    Nat.zero_lt_one).commRingCatIsoToRingEquiv
  change e (Away.mk (grade k) (coordinate_mem_grade k i) n p _) = 0 at he
  rw [← e.map_zero] at he
  have h := congrArg HomogeneousLocalization.val (e.injective he)
  simp only [Away.val_mk, val_zero] at h
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨m, hm⟩ := c.2
  have hcne : (c : poly k) ≠ 0 := hm ▸ pow_ne_zero m (MvPolynomial.X_ne_zero _)
  exact hne ((mul_eq_zero.mp hc).resolve_left hcne)

private theorem transition_fraction (i j : Fin 3) (n : ℕ) (p : poly k)
    (hp : p.IsHomogeneous n) :
    awayMap (grade k) (coordinate_mem_grade k j) (rfl : X i * X j = X i * X j)
        (Away.mk (grade k) (coordinate_mem_grade k i) n p (by simpa using hp)) =
      (Away.mk (grade k) (SetLike.mul_mem_graded (coordinate_mem_grade k i)
        (coordinate_mem_grade k j)) 1 ((X j)^2) (by
          simpa using (isHomogeneous_X k j).pow 2)) ^ n *
      awayMap (grade k) (coordinate_mem_grade k i) (mul_comm (X i) (X j))
        (Away.mk (grade k) (coordinate_mem_grade k j) n p (by simpa using hp)) := by
  apply val_injective
  simp only [awayMap_mk, Away.val_mk, val_mul, val_pow, Localization.mk_pow, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp
  ring

private theorem formRestriction_le (n : ℕ) (p : poly k)
    (hp : p.IsHomogeneous n) (i j : Fin 3) {W : (plane k).Opens}
    (hW : W = (planeOpen k i).1 ⊓ (planeOpen k j).1) :
    restrictIdeal (hW.le.trans inf_le_left) (Ideal.span {formSection k n p hp i}) ≤
      restrictIdeal (hW.le.trans inf_le_right) (Ideal.span {formSection k n p hp j}) := by
  let V := Proj.basicOpen (grade k) (X i * X j)
  have hV : V = (planeOpen k i).1 ⊓ (planeOpen k j).1 :=
    Proj.basicOpen_mul (grade k) _ _
  have e := hW.trans hV.symm
  have hleft := congrArg (fun f : CommRingCat.of (chart k i) ⟶ Γ(plane k, V) =>
    f (Away.mk (grade k) (coordinate_mem_grade k i) n p (by simpa using hp)))
    (Proj.awayMap_awayToSection (grade k) (coordinate_mem_grade k j)
      (rfl : X i * X j = X i * X j))
  have hright := congrArg (fun f : CommRingCat.of (chart k j) ⟶ Γ(plane k, V) =>
    f (Away.mk (grade k) (coordinate_mem_grade k j) n p (by simpa using hp)))
    (Proj.awayMap_awayToSection (grade k) (coordinate_mem_grade k i)
      (mul_comm (X i) (X j)))
  change Proj.awayToSection (grade k) (X i * X j)
      (awayMap (grade k) (coordinate_mem_grade k j)
        (rfl : X i * X j = X i * X j)
        (Away.mk (grade k) (coordinate_mem_grade k i) n p (by simpa using hp))) =
      res (hV.le.trans inf_le_left) (formSection k n p hp i) at hleft
  change Proj.awayToSection (grade k) (X i * X j)
      (awayMap (grade k) (coordinate_mem_grade k i) (mul_comm (X i) (X j))
        (Away.mk (grade k) (coordinate_mem_grade k j) n p (by simpa using hp))) =
      res (hV.le.trans inf_le_right) (formSection k n p hp j) at hright
  rw [transition_fraction k i j n p hp, map_mul, hright] at hleft
  simp only [restrictIdeal, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_le_span_singleton]
  refine ⟨res e.le (Proj.awayToSection (grade k) (X i * X j)
    (Away.mk (grade k) (SetLike.mul_mem_graded (coordinate_mem_grade k i)
      (coordinate_mem_grade k j)) 1 ((X j)^2) (by
        simpa using (isHomogeneous_X k j).pow 2)) ^ n), ?_⟩
  have h := congrArg (res e.le) hleft
  rw [map_mul, res_comp, res_comp, mul_comm] at h
  exact h.symm

private theorem formRestriction_compatible (n : ℕ) (p : poly k)
    (hp : p.IsHomogeneous n) (i j : Fin 3) :
    restrictIdeal (inf_le_left : (planeOpen k i).1 ⊓ (planeOpen k j).1 ≤ _)
        (Ideal.span {formSection k n p hp i}) =
      restrictIdeal (inf_le_right : (planeOpen k i).1 ⊓ (planeOpen k j).1 ≤ _)
        (Ideal.span {formSection k n p hp j}) := by
  exact le_antisymm (formRestriction_le k n p hp i j rfl)
    (formRestriction_le k n p hp j i (inf_comm _ _))

private theorem formIdeal_exists (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n) :
    ∃ I : (plane k).IdealSheafData, ∀ i : Fin 3,
      I.ideal (planeOpen k i) = Ideal.span {formSection k n p hp i} := by
  let J (i : Fin 3) := Ideal.span {formSection k n p hp i}
  have ha (i : Fin 3) (V : (plane k).affineOpens) :
      IsAffineOpen ((planeOpen k i).1.ι ⁻¹ᵁ V.1) := by
    apply ((planeOpen k i).1.ι.isAffineOpen_iff_of_isOpenImmersion).mp
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact (planeOpen k i).2.inf V.2
  letI (i : Fin 3) : QuasiCompact (planeOpen k i).1.ι :=
    quasiCompact_iff_forall_isAffineOpen.mpr (fun V hV => (ha i ⟨V, hV⟩).isCompact)
  exact ⟨gluedIdeals (fun i => (planeOpen k i).1) J,
    gluedIdeals_ideal (planeOpen k) J (fun i j => ha i (planeOpen k j))
      (formRestriction_compatible k n p hp)⟩


private noncomputable def formIdeal (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n) :=
  (formIdeal_exists k n p hp).choose

private theorem formIdeal_ideal (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n) (i : Fin 3) :
    (formIdeal k n p hp).ideal (planeOpen k i) = Ideal.span {formSection k n p hp i} :=
  (formIdeal_exists k n p hp).choose_spec i

private noncomputable def formChart (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n)
    (i : Fin 3) : (formIdeal k n p hp).subscheme.affineOpens :=
  ⟨(formIdeal k n p hp).subschemeι ⁻¹ᵁ (planeOpen k i).1,
    (planeOpen k i).2.preimage _⟩

private noncomputable def formApp (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n)
    (i : Fin 3) : chartPoly k i →+* Γ((formIdeal k n p hp).subscheme,
      (formChart k n p hp i).1) :=
  ((formIdeal k n p hp).subschemeι.app (planeOpen k i).1).hom.comp
    (planeOpenRingEquiv k i).symm.toRingHom

private theorem formApp_surjective (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n)
    (i : Fin 3) : Function.Surjective (formApp k n p hp i) :=
  ((formIdeal k n p hp).subschemeι.app_surjective _ (planeOpen k i).2).comp
    (planeOpenRingEquiv k i).symm.surjective

private theorem formApp_ker (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n)
    (i : Fin 3) : RingHom.ker (formApp k n p hp i) =
      Ideal.span {dehomogRaw k i p} := by
  let f := (formIdeal k n p hp).subschemeι
  let e := planeOpenRingEquiv k i
  have h : RingHom.ker (f.app (planeOpen k i).1).hom =
      Ideal.span {formSection k n p hp i} := by
    rw [← f.ker_apply (planeOpen k i), Scheme.IdealSheafData.ker_subschemeι]
    exact formIdeal_ideal k n p hp i
  ext a
  change e.symm a ∈ RingHom.ker (f.app (planeOpen k i).1).hom ↔ _
  rw [h, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    ← planeOpenRingEquiv_formSection k n p hp i]
  constructor
  · intro ha
    simpa only [RingEquiv.apply_symm_apply] using map_dvd e ha
  · intro ha
    change e (formSection k n p hp i) ∣ a at ha
    simpa only [RingEquiv.symm_apply_apply] using map_dvd e.symm ha

private theorem formChart_cover (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n) :
    (⨆ i, (formChart k n p hp i).1) = ⊤ := by
  change (⨆ i, (formIdeal k n p hp).subschemeι ⁻¹ᵁ (planeOpen k i).1) = ⊤
  rw [← Scheme.Hom.preimage_iSup, planeOpen_cover]
  rfl

private noncomputable def triangleForm : poly k := X 1 * (X 1 - X 0) * (X 1 - X 2)

private theorem triangleForm_homogeneous : (triangleForm k).IsHomogeneous 3 := by
  exact ((isHomogeneous_X k 1).mul ((isHomogeneous_X k 1).sub
    (isHomogeneous_X k 0))).mul ((isHomogeneous_X k 1).sub (isHomogeneous_X k 2))

private noncomputable def triangleIdeal := formIdeal k 3 (triangleForm k) (triangleForm_homogeneous k)

private noncomputable def lineIdeal := formIdeal k 1 (X 1) (isHomogeneous_X k 1)

private theorem triangle_le_line : triangleIdeal k ≤ lineIdeal k := by
  apply Scheme.IdealSheafData.le_of_iSup_eq_top (planeOpen k) (planeOpen_cover k)
  intro i
  unfold triangleIdeal lineIdeal
  rw [formIdeal_ideal, formIdeal_ideal, Ideal.span_singleton_le_span_singleton]
  let q : poly k := (X 1 - X 0) * (X 1 - X 2)
  have hq : q.IsHomogeneous 2 :=
    ((isHomogeneous_X k 1).sub (isHomogeneous_X k 0)).mul
      ((isHomogeneous_X k 1).sub (isHomogeneous_X k 2))
  refine ⟨formSection k 2 q hq i, (planeOpenRingEquiv k i).injective ?_⟩
  rw [map_mul, planeOpenRingEquiv_formSection, planeOpenRingEquiv_formSection,
    planeOpenRingEquiv_formSection, ← map_mul]
  congr 1
  unfold triangleForm q
  exact mul_assoc _ _ _


private noncomputable abbrev triangle := (triangleIdeal k).subscheme
private noncomputable abbrev line := (lineIdeal k).subscheme
private noncomputable abbrev triangleι := (triangleIdeal k).subschemeι
private noncomputable abbrev lineι := (triangleIdeal k).inclusion (triangle_le_line k)

private theorem triangle_cartier : IsEffectiveCartier (triangleι k) := by
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ((planeOpen_cover k).ge (Set.mem_univ x))
  refine ⟨planeOpen k i, hi, formSection k 3 (triangleForm k) (triangleForm_homogeneous k) i, ?_, ?_⟩
  · let e := planeOpenRingEquiv k i
    letI : IsDomain Γ(plane k, (planeOpen k i).1) := e.injective.isDomain e
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    apply formSection_ne_zero
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _)
      (sub_ne_zero.mpr (fun h => (by decide : (1 : Fin 3) ≠ 0) (MvPolynomial.X_injective h))))
      (sub_ne_zero.mpr (fun h => (by decide : (1 : Fin 3) ≠ 2) (MvPolynomial.X_injective h)))
  · rw [Scheme.IdealSheafData.ker_subschemeι]
    exact formIdeal_ideal k 3 (triangleForm k) (triangleForm_homogeneous k) i

private theorem plane_surface (x : plane k) (hx : IsClosed ({x} : Set (plane k))) :
    ringKrullDim ((plane k).presheaf.stalk x) = 2 := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ((planeOpen_cover k).ge (Set.mem_univ x))
  exact closedPoint_dimension k (planeOpen k i).2
    ((planeOpenRingEquiv k i).trans (twoVarPolyEquiv k i)) hi hx

open scoped Polynomial

private abbrev baseIdx (i : Fin 2) : Fin 3 := Fin.cases 2 (fun _ => 0) i

private noncomputable def chartVarEquiv (i : Fin 2) : {j : Fin 3 // j ≠ baseIdx i} ≃ Fin 2 :=
  Equiv.ofBijective (fun j => if j.1 = 1 then 0 else 1) (by
    constructor
    · change ∀ a b : {j : Fin 3 // j ≠ baseIdx i},
        (if a.1 = 1 then (0 : Fin 2) else 1) = (if b.1 = 1 then 0 else 1) → a = b
      fin_cases i <;> decide
    · change ∀ b : Fin 2, ∃ a : {j : Fin 3 // j ≠ baseIdx i},
        (if a.1 = 1 then 0 else 1) = b
      fin_cases i <;> decide)

private noncomputable def formPolyEquiv (i : Fin 2) :
    chartPoly k (baseIdx i) ≃+* k[X][X] :=
  ((MvPolynomial.renameEquiv k (chartVarEquiv i)).trans
    (MvPolynomial.finSuccEquiv k 1)).toRingEquiv.trans
      (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv)

private theorem formPolyEquiv_C (i : Fin 2) (a : k) :
    formPolyEquiv k i (C a) = Polynomial.C (Polynomial.C a) := by
  simp [formPolyEquiv, MvPolynomial.finSuccEquiv_apply]

private theorem formPolyEquiv_X (i : Fin 2) (j : {j : Fin 3 // j ≠ baseIdx i}) :
    formPolyEquiv k i (X j) =
      if j.1 = 1 then Polynomial.X else Polynomial.C Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv k 1 ((MvPolynomial.rename (chartVarEquiv i)) (X j))) = _
  rw [MvPolynomial.rename_X]
  have hj : chartVarEquiv i j = if j.1 = 1 then 0 else 1 := rfl
  rw [hj]
  split
  · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  · rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
      MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
    simp

private theorem formPolyEquiv_dehomog_X (i : Fin 2) (j : Fin 3) :
    formPolyEquiv k i (dehomogRaw k (baseIdx i) (X j)) =
      if j = baseIdx i then 1 else if j = 1 then Polynomial.X else Polynomial.C Polynomial.X := by
  by_cases h : j = baseIdx i
  · subst j
    rw [dehomogRaw_X_self, map_one, if_pos rfl]
  · have hraw : dehomogRaw k (baseIdx i) (X j) = X ⟨j, h⟩ := by
      simp only [dehomogRaw, MvPolynomial.eval₂Hom_X', dif_neg h]
    rw [hraw, formPolyEquiv_X, if_neg h]

private theorem formPolyEquiv_dehomog_triangle (i : Fin 2) :
    formPolyEquiv k i (dehomogRaw k (baseIdx i) (triangleForm k)) =
      Polynomial.X * (Polynomial.X - Polynomial.C Polynomial.X) * (Polynomial.X - 1) := by
  simp only [triangleForm, map_mul, map_sub, formPolyEquiv_dehomog_X]
  fin_cases i
  · rfl
  · change Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C Polynomial.X) = _
    ring

private theorem formPolyEquiv_dehomog_line (i : Fin 2) :
    formPolyEquiv k i (dehomogRaw k (baseIdx i) (X 1)) = Polynomial.X := by
  rw [formPolyEquiv_dehomog_X]
  fin_cases i <;> rfl

private noncomputable def formRingApp (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n)
    (i : Fin 2) : k[X][X] →+* Γ((formIdeal k n p hp).subscheme,
      (formChart k n p hp (baseIdx i)).1) :=
  (formApp k n p hp (baseIdx i)).comp (formPolyEquiv k i).symm.toRingHom

private theorem formRingApp_surjective (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n)
    (i : Fin 2) : Function.Surjective (formRingApp k n p hp i) :=
  (formApp_surjective k n p hp _).comp (formPolyEquiv k i).symm.surjective

private theorem formRingApp_ker (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n)
    (i : Fin 2) : RingHom.ker (formRingApp k n p hp i) =
      Ideal.span {formPolyEquiv k i (dehomogRaw k (baseIdx i) p)} := by
  let e := formPolyEquiv k i
  ext a
  change e.symm a ∈ RingHom.ker (formApp k n p hp (baseIdx i)) ↔ _
  rw [formApp_ker, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · intro ha
    simpa only [RingEquiv.apply_symm_apply] using map_dvd e ha
  · intro ha
    change e (dehomogRaw k (baseIdx i) p) ∣ a at ha
    simpa only [RingEquiv.symm_apply_apply] using map_dvd e.symm ha

private theorem scalarSection_comp {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (g : Z ⟶ fieldSpec k) (V : Z.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ V)
    (a : k) :
    (f.appLE V W h).hom (scalarSection g V a) = scalarSection (f ≫ g) W a := by
  change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appLE ⊤ V _ ≫
    f.appLE V W h).hom a) = _
  have he := Scheme.Hom.appLE_comp_appLE f g ⊤ V W (show V ≤ g ⁻¹ᵁ ⊤ by simp) h
  exact congrArg (fun m : Γ(fieldSpec k, ⊤) ⟶ Γ(Y, W) =>
    m ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)) he

private theorem planeScalar (i : Fin 3) (a : k) :
    scalarSection (projectiveSpaceMap k 2) (planeOpen k i).1 a =
      Proj.awayToSection (grade k) (X i) (chartC k i a) := by
  let V := Proj.basicOpen (grade k) (X i)
  let e := Proj.basicOpenIsoSpec (grade k) (X i) (coordinate_mem_grade k i) Nat.zero_lt_one
  let f := Spec.map (CommRingCat.ofHom (chartC k i))
  have hh : e.inv ≫ V.ι ≫ projectiveSpaceMap k 2 = f := by
    rw [← Category.assoc]
    change Proj.awayι (grade k) (X i) (coordinate_mem_grade k i) Nat.zero_lt_one ≫
      projectiveSpaceMap k 2 = _
    rw [projectiveSpaceMap, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change fromZeroRingHom (grade k) (Submonoid.powers (X i))
      (GradedRing.projZeroRingHom' (grade k) (C a)) =
        fromZeroRingHom (grade k) (Submonoid.powers (X i)) ⟨C a, isHomogeneous_C _ a⟩
    exact congrArg _ (GradedRing.projZeroRingHom'_apply_coe (grade k)
      ⟨C a, isHomogeneous_C _ a⟩)
  have he : V.ι ≫ projectiveSpaceMap k 2 = e.hom ≫ f := by
    rw [← hh, Iso.hom_inv_id_assoc]
  have hl := scalarSection_comp k V.ι (projectiveSpaceMap k 2) V ⊤
    (by simp [V]) a
  have hr := scalarSection_comp k e.hom f ⊤ ⊤ (by simp) a
  rw [he] at hl
  have hsec := hl.trans hr.symm
  have hV : V.ι.appLE V ⊤ (by simp [V]) = V.topIso.inv := by
    erw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  rw [hV] at hsec
  have hf : scalarSection f ⊤ a = (Scheme.ΓSpecIso _).inv (chartC k i a) := by
    change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom a) = _
    have hh := congrArg (fun g : CommRingCat.of k ⟶ Γ(Spec (CommRingCat.of (chart k i)), ⊤) => g.hom a)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (chartC k i)))
    exact hh.symm
  rw [hf] at hsec
  have hE : e.hom.appLE ⊤ ⊤ (by simp) = (Scheme.ΓSpecIso _).hom ≫
      Proj.awayToSection (grade k) (X i) ≫ V.topIso.inv :=
    Proj.basicOpenToSpec_app_top _ _
  rw [hE] at hsec
  apply (V.topIso.symm.commRingCatIsoToRingEquiv).injective
  change V.topIso.inv (scalarSection (projectiveSpaceMap k 2) V a) =
    V.topIso.inv (Proj.awayToSection (grade k) (X i) (chartC k i a))
  change V.topIso.inv (scalarSection (projectiveSpaceMap k 2) V a) =
    V.topIso.inv (Proj.awayToSection (grade k) (X i)
      ((Scheme.ΓSpecIso _).hom ((Scheme.ΓSpecIso _).inv (chartC k i a)))) at hsec
  rw [Iso.inv_hom_id_apply] at hsec
  exact hsec

private theorem formApp_C (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n)
    (i : Fin 3) (a : k) :
    formApp k n p hp i (C a) = scalarSection
      ((formIdeal k n p hp).subschemeι ≫ projectiveSpaceMap k 2)
      (formChart k n p hp i).1 a := by
  have h := scalarSection_comp k (formIdeal k n p hp).subschemeι
    (projectiveSpaceMap k 2) (planeOpen k i).1 (formChart k n p hp i).1 le_rfl a
  erw [Scheme.Hom.appLE_eq_app] at h
  rw [planeScalar] at h
  change (formIdeal k n p hp).subschemeι.app (planeOpen k i).1
    ((planeOpenRingEquiv k i).symm (C a)) = _
  rw [← h]
  congr 1
  apply (planeOpenRingEquiv k i).injective
  rw [RingEquiv.apply_symm_apply]
  let e := (Proj.basicOpenIsoAway (grade k) (X i) (coordinate_mem_grade k i)
    Nat.zero_lt_one).commRingCatIsoToRingEquiv
  change C a = dehomog k i (e.symm (e (chartC k i a)))
  rw [e.symm_apply_apply, chart_dehomogC]

private theorem formRingApp_C (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n)
    (i : Fin 2) (a : k) :
    formRingApp k n p hp i (Polynomial.C (Polynomial.C a)) = scalarSection
      ((formIdeal k n p hp).subschemeι ≫ projectiveSpaceMap k 2)
      (formChart k n p hp (baseIdx i)).1 a := by
  rw [← formPolyEquiv_C k i a]
  change formApp k n p hp (baseIdx i) ((formPolyEquiv k i).symm
    (formPolyEquiv k i (C a))) = _
  rw [RingEquiv.symm_apply_apply, formApp_C]

private noncomputable abbrev triangleMap := triangleι k ≫ projectiveSpaceMap k 2
private noncomputable abbrev lineMap := (lineι k ≫ triangleι k) ≫ projectiveSpaceMap k 2

private noncomputable def triangleChart (i : Fin 2) : (triangle k).Opens :=
  triangleι k ⁻¹ᵁ (planeOpen k (Fin.cases 2 (fun _ => 0) i)).1

private theorem formSection_mem_basicOpen (n : ℕ) (p : poly k)
    (hp : p.IsHomogeneous n) (i : Fin 3) (x : ProjectiveSpectrum (grade k))
    (hx : x ∈ (planeOpen k i).1) :
    x ∈ (plane k).basicOpen (formSection k n p hp i) ↔
      p ∉ x.asHomogeneousIdeal := by
  change x ∈ (plane k).toRingedSpace.basicOpen (formSection k n p hp i) ↔ _
  refine ((plane k).toRingedSpace.mem_basicOpen (formSection k n p hp i) x hx).trans ?_
  let z := Away.mk (grade k) (coordinate_mem_grade k i) n p (by simpa using hp)
  change IsUnit ((Proj.awayToSection (grade k) (X i) ≫
    (ProjectiveSpectrum.Proj.structureSheaf (grade k)).presheaf.germ _ x hx).hom z) ↔ _
  have hg := congrArg
    (fun f : CommRingCat.of (chart k i) ⟶ (plane k).presheaf.stalk x => f.hom z)
    (ProjectiveSpectrum.Proj.awayToSection_germ (grade k) (X i) x hx)
  refine (Iff.of_eq (congrArg (fun r : (plane k).presheaf.stalk x => IsUnit r) hg)).trans ?_
  change IsUnit ((Proj.stalkIso' (grade k) x).symm
    (HomogeneousLocalization.mapId (grade k) (Submonoid.powers_le.mpr hx) z)) ↔ _
  rw [isUnit_map_iff (Proj.stalkIso' (grade k) x).symm]
  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val]
  dsimp only [z, Away.mk, HomogeneousLocalization.mapId]
  erw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

private theorem formIdeal_mem_support (n : ℕ) (p : poly k)
    (hp : p.IsHomogeneous n) (x : ProjectiveSpectrum (grade k)) :
    x ∈ (formIdeal k n p hp).support ↔ p ∈ x.asHomogeneousIdeal := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((planeOpen_cover k).ge (Set.mem_univ x))
  refine (Scheme.IdealSheafData.mem_support_iff_of_mem (I := formIdeal k n p hp) hi).trans ?_
  rw [formIdeal_ideal, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
  change ¬ x ∈ (plane k).basicOpen (formSection k n p hp i) ↔ _
  rw [formSection_mem_basicOpen k n p hp i x hi, not_not]

private theorem triangleChart_cover : (⨆ i, triangleChart k i) = ⊤ := by
  apply top_unique
  intro x _
  apply TopologicalSpace.Opens.mem_iSup.mpr
  let y : ProjectiveSpectrum (grade k) := triangleι k x
  by_contra! h
  have h0 : y ∉ (planeOpen k 0).1 := h 1
  have h2 : y ∉ (planeOpen k 2).1 := h 0
  have h1 : y ∈ (planeOpen k 1).1 := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((planeOpen_cover k).ge (Set.mem_univ y))
    fin_cases i
    · exact (h0 hi).elim
    · exact hi
    · exact (h2 hi).elim
  have hy : y ∈ (triangleIdeal k).support := by
    exact x.2
  have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem h1).mp hy
  rw [triangleIdeal, formIdeal_ideal, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton] at hz
  have hmem : triangleForm k ∈ y.asHomogeneousIdeal := by
    by_contra hn
    exact hz ((formSection_mem_basicOpen k 3 _ _ 1 y h1).mpr hn)
  have h0' : (X 0 : poly k) ∈ y.asHomogeneousIdeal := by
    exact not_not.mp (fun h => h0 ((ProjectiveSpectrum.mem_basicOpen (grade k) (X 0) y).mpr h))
  have h2' : (X 2 : poly k) ∈ y.asHomogeneousIdeal := by
    exact not_not.mp (fun h => h2 ((ProjectiveSpectrum.mem_basicOpen (grade k) (X 2) y).mpr h))
  have h1' : (X 1 : poly k) ∉ y.asHomogeneousIdeal :=
    (ProjectiveSpectrum.mem_basicOpen (grade k) (X 1) y).mp h1
  change (X 1 * (X 1 - X 0) * (X 1 - X 2) : poly k) ∈
    y.asHomogeneousIdeal.toIdeal at hmem
  rcases (Ideal.IsPrime.mem_or_mem y.isPrime hmem) with hL | hR
  · rcases (Ideal.IsPrime.mem_or_mem y.isPrime hL) with hL | hM
    · exact h1' hL
    · apply h1'
      change (X 1 : poly k) ∈ y.asHomogeneousIdeal.toIdeal
      simpa only [sub_add_cancel] using y.asHomogeneousIdeal.toIdeal.add_mem hM h0'
  · apply h1'
    change (X 1 : poly k) ∈ y.asHomogeneousIdeal.toIdeal
    simpa only [sub_add_cancel] using y.asHomogeneousIdeal.toIdeal.add_mem hR h2'

private noncomputable def lineGeneric : ProjectiveSpectrum (grade k) where
  asHomogeneousIdeal :=
    ⟨Ideal.span {(X 1 : poly k)}, Ideal.homogeneous_span (grade k) _ (by
      rintro z (rfl : z = X 1)
      exact ⟨1, coordinate_mem_grade k 1⟩)⟩
  isPrime := Ideal.isPrime_span_singleton_of_prime (MvPolynomial.X_prime (i := (1 : Fin 3)))
  not_irrelevant_le := by
    intro h
    have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem (grade k) Nat.zero_lt_one (coordinate_mem_grade k 0))
    change (X 0 : poly k) ∈ Ideal.span {(X 1 : poly k)} at hm
    rw [Ideal.mem_span_singleton, MvPolynomial.X_dvd_X] at hm
    exact (by decide : (1 : Fin 3) ≠ 0) hm

private theorem lineGeneric_mem (p : poly k) :
    p ∈ (lineGeneric k).asHomogeneousIdeal ↔ (X 1 : poly k) ∣ p :=
  Ideal.mem_span_singleton

private theorem line_subscheme_point_mem (x : ProjectiveSpectrum (grade k)) :
    x ∈ (lineIdeal k).support ↔ (X 1 : poly k) ∈ x.asHomogeneousIdeal :=
  formIdeal_mem_support k 1 _ _ x

private theorem triangle_subscheme_point_mem (x : ProjectiveSpectrum (grade k)) :
    x ∈ (triangleIdeal k).support ↔ triangleForm k ∈ x.asHomogeneousIdeal :=
  formIdeal_mem_support k 3 _ _ x

private theorem line_genericComponent :
    ∃ η : line k, IsGenericPoint (lineι k η) (Set.range (lineι k)) ∧
      Set.range (lineι k) ∈ irreducibleComponents (triangle k) := by
  let η : line k := ⟨lineGeneric k, (line_subscheme_point_mem k _).mpr
    ((lineGeneric_mem k _).mpr (dvd_refl _))⟩
  have hcomp : lineι k ≫ triangleι k = (lineIdeal k).subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι _
  have hη : triangleι k (lineι k η) = lineGeneric k := by
    change (lineι k ≫ triangleι k) η = _
    rw [hcomp]
    rfl
  have hX : ∀ x : triangle k, x ∈ Set.range (lineι k) ↔
      (X 1 : poly k) ∈ (triangleι k x : ProjectiveSpectrum (grade k)).asHomogeneousIdeal := by
    intro x
    have hinj := (IsClosedImmersion.isClosedEmbedding (f := triangleι k)).injective
    have heq : Set.range (lineι k) =
        triangleι k ⁻¹' (lineIdeal k).support := by
      rw [← Scheme.IdealSheafData.range_subschemeι, ← hcomp]
      change Set.range (lineι k) = triangleι k ⁻¹' Set.range (triangleι k ∘ lineι k)
      rw [Set.range_comp, Set.preimage_image_eq _ hinj]
    rw [heq]
    exact line_subscheme_point_mem k _
  have hgen : IsGenericPoint (lineι k η) (Set.range (lineι k)) := by
    change closure {lineι k η} = Set.range (lineι k)
    rw [(IsClosedImmersion.isClosedEmbedding (f := triangleι k)).isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton, hη]
    ext x
    rw [hX]
    let y : ProjectiveSpectrum (grade k) := triangleι k x
    change y ∈ closure {lineGeneric k} ↔ _
    refine (ProjectiveSpectrum.le_iff_mem_closure (grade k) _ _).symm.trans ?_
    change Ideal.span {(X 1 : poly k)} ≤
      (triangleι k x : ProjectiveSpectrum (grade k)).asHomogeneousIdeal.toIdeal ↔ _
    exact Ideal.span_singleton_le_iff_mem y.asHomogeneousIdeal.toIdeal
  refine ⟨η, hgen, hgen.isIrreducible, ?_⟩
  intro Z hZ hsub
  let q : poly k := (X 1 - X 0) * (X 1 - X 2)
  let Q : Set (triangle k) := triangleι k ⁻¹' ProjectiveSpectrum.zeroLocus (grade k) {q}
  have hQ : IsClosed Q := (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage (triangleι k).continuous
  have hq : lineι k η ∉ Q := by
    intro h
    change triangleι k (lineι k η) ∈ ProjectiveSpectrum.zeroLocus (grade k) {q} at h
    rw [hη] at h
    have hs := (ProjectiveSpectrum.mem_zeroLocus (grade k) _ _).mp h
    have hh := (lineGeneric_mem k q).mp (hs (Set.mem_singleton q))
    rcases (MvPolynomial.X_prime (i := (1 : Fin 3))).dvd_or_dvd hh with h0 | h2
    · have h0' := dvd_sub (dvd_refl (X 1 : poly k)) h0
      rw [sub_sub_cancel, MvPolynomial.X_dvd_X] at h0'
      exact (by decide : (1 : Fin 3) ≠ 0) h0'
    · have h2' := dvd_sub (dvd_refl (X 1 : poly k)) h2
      rw [sub_sub_cancel, MvPolynomial.X_dvd_X] at h2'
      exact (by decide : (1 : Fin 3) ≠ 2) h2'
  have hcover : Z ⊆ Set.range (lineι k) ∪ Q := by
    intro x _
    let y : ProjectiveSpectrum (grade k) := triangleι k x
    have ht : triangleForm k ∈ y.asHomogeneousIdeal :=
      (triangle_subscheme_point_mem k y).mp x.2
    change triangleForm k ∈ y.asHomogeneousIdeal.toIdeal at ht
    have ht' : (X 1 * q : poly k) ∈ y.asHomogeneousIdeal.toIdeal := by
      simpa only [triangleForm, q, mul_assoc] using ht
    rcases y.isPrime.mem_or_mem ht' with h | h
    · exact Or.inl ((hX x).mpr h)
    · right
      change y ∈ ProjectiveSpectrum.zeroLocus (grade k) {q}
      exact (ProjectiveSpectrum.mem_zeroLocus (grade k) _ _).mpr (Set.singleton_subset_iff.mpr h)
  rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hZ.2 _ _ hgen.isClosed hQ hcover) with h | h
  · exact h
  · exact (hq (h (hsub ⟨η, rfl⟩))).elim

private theorem reduced_localization {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] [_root_.IsReduced R] :
    _root_.IsReduced S := by
  constructor
  intro z hz
  obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective M z
  obtain ⟨n, hn⟩ := hz
  rw [← IsLocalization.mk'_pow] at hn
  obtain ⟨d, hd⟩ := (IsLocalization.mk'_eq_zero_iff _ _).mp hn
  have hr : IsNilpotent ((d : R) * r) := ⟨n + 1, by
    rw [mul_pow, pow_succ (d : R), pow_succ r]
    calc
      (d : R) ^ n * d * (r ^ n * r) = (d : R) ^ n * (d * r ^ n) * r := by ring
      _ = 0 := by rw [hd, mul_zero, zero_mul]⟩
  exact (IsLocalization.mk'_eq_zero_iff _ _).mpr ⟨d, hr.eq_zero⟩

private theorem reduced_formStalk (n : ℕ) (p : poly k) (hp : p.IsHomogeneous n)
    (i : Fin 2) (x : (formIdeal k n p hp).subscheme)
    (hx : x ∈ (formChart k n p hp (baseIdx i)).1)
    (hr : (RingHom.ker (formRingApp k n p hp i)).IsRadical) :
    _root_.IsReduced ((formIdeal k n p hp).subscheme.presheaf.stalk x) := by
  let U := formChart k n p hp (baseIdx i)
  letI := ((formIdeal k n p hp).subscheme.presheaf.germ U.1 x hx).hom.toAlgebra
  letI := U.2.isLocalization_stalk ⟨x, hx⟩
  letI := (Ideal.isRadical_iff_quotient_reduced _).mp hr
  let e := RingHom.quotientKerEquivOfSurjective (formRingApp_surjective k n p hp i)
  letI : _root_.IsReduced Γ((formIdeal k n p hp).subscheme, U.1) :=
    isReduced_of_injective e.symm e.symm.injective
  exact reduced_localization (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl

private theorem triangle_cubic_radical :
    (Ideal.span {(Polynomial.X * (Polynomial.X - Polynomial.C Polynomial.X) *
      (Polynomial.X - 1) : k[X][X])}).IsRadical := by
  let A : k[X][X] := Polynomial.X
  let B : k[X][X] := Polynomial.X - Polynomial.C Polynomial.X
  let C : k[X][X] := Polynomial.X - 1
  have hA : Prime A := Polynomial.prime_X
  have hB : Prime B := Polynomial.prime_X_sub_C _
  have hC : Prime C := by simpa only [Polynomial.C_1] using
    Polynomial.prime_X_sub_C (1 : k[X])
  have hBA : ¬ B ∣ A := by
    simp [A, B, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  have hCA : ¬ C ∣ A := by
    simpa only [C, A, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
      Polynomial.eval_X] using (one_ne_zero : (1 : k[X]) ≠ 0)
  have hCB : ¬ C ∣ B := by
    change ¬ (Polynomial.X - 1 : k[X][X]) ∣ _
    rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    change Polynomial.eval 1 (Polynomial.X - Polynomial.C (Polynomial.X : k[X])) ≠ 0
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    intro h
    exact Polynomial.X_ne_C (1 : k) (by simpa using h.symm)
  intro r hr
  obtain ⟨n, hn⟩ := hr
  have hd : A * B * C ∣ r ^ n := Ideal.mem_span_singleton.mp hn
  have ha := hA.dvd_of_dvd_pow ((dvd_mul_right A B).trans ((dvd_mul_right _ C).trans hd))
  have hb := hB.dvd_of_dvd_pow ((dvd_mul_left B A).trans ((dvd_mul_right _ C).trans hd))
  have hc := hC.dvd_of_dvd_pow ((dvd_mul_left C (A * B)).trans hd)
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨r, rfl⟩ := (hB.dvd_or_dvd hb).resolve_left hBA
  have hm : C ∣ r := ((hC.dvd_or_dvd hc).resolve_left hCA |> hC.dvd_or_dvd).resolve_left hCB
  apply Ideal.mem_span_singleton.mpr
  rw [← mul_assoc]
  exact mul_dvd_mul_left _ hm

private theorem line_reduced : IsReduced (line k) := by
  haveI (x : line k) : _root_.IsReduced ((line k).presheaf.stalk x) := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((formChart_cover k 1 (X 1) (isHomogeneous_X k 1)).ge (Set.mem_univ x))
    have aux (j : Fin 2) (hj : x ∈ (formChart k 1 (X 1) (isHomogeneous_X k 1) (baseIdx j)).1) :
        _root_.IsReduced ((line k).presheaf.stalk x) := by
      apply reduced_formStalk k 1 (X 1) (isHomogeneous_X k 1) j x hj
      rw [formRingApp_ker, formPolyEquiv_dehomog_line]
      exact (Ideal.isPrime_span_singleton_of_prime (Polynomial.prime_X (R := k[X]))).isRadical
    fin_cases i
    · exact aux 1 hi
    · have hh := (line_subscheme_point_mem k x.1).mp x.2
      exact ((ProjectiveSpectrum.mem_basicOpen (grade k) (X 1) x.1).mp hi hh).elim
    · exact aux 0 hi
  exact isReduced_of_isReduced_stalk (line k)

private theorem triangle_component :
    IsReduced (line k) ∧ Set.range (lineι k) ∈ irreducibleComponents (triangle k) ∧
    ∃ η : line k, IsGenericPoint (lineι k η) (Set.range (lineι k)) ∧
      _root_.IsReduced ((triangle k).presheaf.stalk (lineι k η)) := by
  obtain ⟨η, hη, hcomp⟩ := line_genericComponent k
  refine ⟨line_reduced k, hcomp, η, hη, ?_⟩
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((triangleChart_cover k).ge (Set.mem_univ (lineι k η)))
  apply reduced_formStalk k 3 (triangleForm k) (triangleForm_homogeneous k) i (lineι k η) hi
  rw [formRingApp_ker, formPolyEquiv_dehomog_triangle]
  exact triangle_cubic_radical k

open scoped LaurentPolynomial

private abbrev ambientOverlap := Away (grade k) ((X 2 : poly k) * X 0)

private noncomputable abbrev overlapMap₀ : chart k 2 →+* ambientOverlap k :=
  awayMap (grade k) (coordinate_mem_grade k 0) rfl

private noncomputable abbrev overlapMap₁ : chart k 0 →+* ambientOverlap k :=
  awayMap (grade k) (coordinate_mem_grade k 2) (mul_comm (X 2) (X 0))

private noncomputable def chartCoordinateEquiv (i : Fin 2) :
    chart k (baseIdx i) ≃+* k[X][X] :=
  (chartRingEquiv k (baseIdx i)).trans (formPolyEquiv k i)

private theorem chartCoordinateEquiv_fraction (i : Fin 2) (j : Fin 3) :
    chartCoordinateEquiv k i (coordFraction k (baseIdx i) j) =
      if j = baseIdx i then 1 else if j = 1 then Polynomial.X else Polynomial.C Polynomial.X := by
  change formPolyEquiv k i (dehomog k (baseIdx i) (coordFraction k (baseIdx i) j)) = _
  rw [coordFraction, dehomog_mk k _ 1 _ (isHomogeneous_X k j)]
  exact formPolyEquiv_dehomog_X k i j

private noncomputable def overlapAlg : Algebra k[X][X] (ambientOverlap k) :=
  ((overlapMap₀ k).comp (chartCoordinateEquiv k 0).symm.toRingHom).toAlgebra

private theorem overlap_isLocalization :
    letI := overlapAlg k
    IsLocalization.Away (Polynomial.C (Polynomial.X : k[X])) (ambientOverlap k) := by
  letI : Algebra (chart k 2) (ambientOverlap k) := (overlapMap₀ k).toAlgebra
  letI := Away.isLocalization_mul (𝒜 := grade k) (coordinate_mem_grade k 2)
    (coordinate_mem_grade k 0) (rfl : (X 2 * X 0 : poly k) = X 2 * X 0) (by decide)
  let z := Away.isLocalizationElem (coordinate_mem_grade k 2) (coordinate_mem_grade k 0)
  let e : chart k 2 ≃+* k[X][X] := chartCoordinateEquiv k 0
  have h := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers z) (ambientOverlap k) e
  have hz : e z = Polynomial.C Polynomial.X := by
    have hz' : z = coordFraction k 2 0 := by
      apply HomogeneousLocalization.val_injective
      change (Away.isLocalizationElem (coordinate_mem_grade k 2)
        (coordinate_mem_grade k 0)).val =
        (Away.mk (grade k) (coordinate_mem_grade k 2) 1 (X 0) (by
          simpa using coordinate_mem_grade k 0)).val
      rw [Away.val_mk]
      simp [Away.isLocalizationElem]
    rw [hz']
    exact chartCoordinateEquiv_fraction k 0 0
  letI := overlapAlg k
  change IsLocalization (Submonoid.map e.toMonoidHom (Submonoid.powers z))
    (ambientOverlap k) at h
  have hM : Submonoid.map e.toMonoidHom (Submonoid.powers z) =
      Submonoid.powers (Polynomial.C (Polynomial.X : k[X])) :=
    (Submonoid.map_powers e.toMonoidHom z).trans (congrArg Submonoid.powers hz)
  exact Eq.mp (congrArg (fun M : Submonoid k[X][X] => IsLocalization M (ambientOverlap k)) hM) h

private noncomputable def overlapCoordinateEquiv : ambientOverlap k ≃+* k[T;T⁻¹][X] := by
  letI := overlapAlg k
  letI := overlap_isLocalization k
  letI : Algebra k[X][X] k[T;T⁻¹][X] := Polynomial.algebra _ _
  letI : IsLocalization.Away (Polynomial.C (Polynomial.X : k[X])) k[T;T⁻¹][X] := by
    simpa only [Submonoid.map_powers] using
      (Polynomial.isLocalization (Submonoid.powers (Polynomial.X : k[X])) k[T;T⁻¹])
  exact (IsLocalization.algEquiv (Submonoid.powers (Polynomial.C (Polynomial.X : k[X])))
    (ambientOverlap k) k[T;T⁻¹][X]).toRingEquiv

private theorem overlapCoordinateEquiv_map₀ (a : chart k 2) :
    overlapCoordinateEquiv k (overlapMap₀ k a) =
      Polynomial.map Polynomial.toLaurent (chartCoordinateEquiv k 0 a) := by
  letI := overlapAlg k
  letI : Algebra k[X][X] k[T;T⁻¹][X] := Polynomial.algebra _ _
  letI := overlap_isLocalization k
  letI : IsLocalization.Away (Polynomial.C (Polynomial.X : k[X])) k[T;T⁻¹][X] := by
    simpa only [Submonoid.map_powers] using
      (Polynomial.isLocalization (Submonoid.powers (Polynomial.X : k[X])) k[T;T⁻¹])
  let e := IsLocalization.algEquiv (Submonoid.powers (Polynomial.C (Polynomial.X : k[X])))
    (ambientOverlap k) k[T;T⁻¹][X]
  have h := e.commutes (chartCoordinateEquiv k 0 a)
  change e (overlapMap₀ k ((chartCoordinateEquiv k 0).symm (chartCoordinateEquiv k 0 a))) =
    Polynomial.map Polynomial.toLaurent (chartCoordinateEquiv k 0 a) at h
  have ha : (chartCoordinateEquiv k 0).symm (chartCoordinateEquiv k 0 a) = a :=
    (chartCoordinateEquiv k 0).symm_apply_apply a
  exact (congrArg (fun x : chart k 2 => e (overlapMap₀ k x)) ha).symm.trans h

private noncomputable def overlapOpen : (plane k).affineOpens :=
  ⟨Proj.basicOpen (grade k) (X 2 * X 0),
    Proj.isAffineOpen_basicOpen (grade k) (X 2 * X 0)
      (SetLike.mul_mem_graded (coordinate_mem_grade k 2) (coordinate_mem_grade k 0))
      (show 0 < (1 : ℕ) + 1 by decide)⟩

private theorem overlapOpen_eq :
    (overlapOpen k).1 = (planeOpen k 2).1 ⊓ (planeOpen k 0).1 :=
  Proj.basicOpen_mul (grade k) (X 2) (X 0)

private noncomputable def overlapAwayEquiv : ambientOverlap k ≃+* Γ(plane k, (overlapOpen k).1) :=
  (Proj.basicOpenIsoAway (grade k) (X 2 * X 0)
    (SetLike.mul_mem_graded (coordinate_mem_grade k 2) (coordinate_mem_grade k 0))
      (show 0 < (1 : ℕ) + 1 by decide)).commRingCatIsoToRingEquiv

private noncomputable abbrev triangleOverlap := triangleι k ⁻¹ᵁ (overlapOpen k).1

private theorem triangleOverlap_eq : triangleOverlap k = triangleChart k 0 ⊓ triangleChart k 1 := by
  rw [triangleOverlap, overlapOpen_eq, Scheme.Hom.preimage_inf]
  rfl

private noncomputable abbrev overlapAmbientApp :
    ambientOverlap k →+* Γ(triangle k, triangleOverlap k) :=
  ((triangleι k).app (overlapOpen k).1).hom.comp (overlapAwayEquiv k).toRingHom

private theorem overlapAmbientApp_surjective : Function.Surjective (overlapAmbientApp k) :=
  ((triangleIdeal k).subschemeι_app_surjective (overlapOpen k)).comp
    (overlapAwayEquiv k).surjective

private noncomputable abbrev overlapGenerator : ambientOverlap k :=
  overlapMap₀ k (Away.mk (grade k) (coordinate_mem_grade k 2) 3 (triangleForm k)
    (by simpa using triangleForm_homogeneous k))

private noncomputable abbrev overlapCubic : k[T;T⁻¹][X] :=
  Polynomial.X * (Polynomial.X - Polynomial.C (LaurentPolynomial.T 1)) * (Polynomial.X - 1)

private theorem overlapCoordinateEquiv_generator :
    overlapCoordinateEquiv k (overlapGenerator k) = overlapCubic k := by
  rw [overlapGenerator, overlapCoordinateEquiv_map₀]
  have h := congrArg (formPolyEquiv k 0)
    (dehomog_mk k (baseIdx 0) 3 (triangleForm k) (triangleForm_homogeneous k))
  have h' := h.trans (formPolyEquiv_dehomog_triangle k 0)
  refine (congrArg (Polynomial.map Polynomial.toLaurent) h').trans ?_
  simp [Polynomial.toLaurent_X]

set_option maxHeartbeats 1000000 in
private theorem overlapAmbient_ideal :
    (triangleIdeal k).ideal (overlapOpen k) =
      Ideal.span {overlapAwayEquiv k (overlapGenerator k)} := by
  let W := overlapOpen k
  let V := planeOpen k 2
  let I := triangleIdeal k
  let h : W.1 ≤ V.1 := (overlapOpen_eq k).le.trans inf_le_left
  let g := formSection k 3 (triangleForm k) (triangleForm_homogeneous k) 2
  have hI : (I.ideal V).map (res h) = I.ideal W := I.map_ideal h
  have hbase : I.ideal V = Ideal.span {g} :=
    formIdeal_ideal k 3 (triangleForm k) (triangleForm_homogeneous k) 2
  have hf : overlapAwayEquiv k (overlapGenerator k) = res h g := by
    exact congrArg (fun f : CommRingCat.of (chart k 2) ⟶ Γ(plane k, W.1) =>
      f (Away.mk (grade k) (coordinate_mem_grade k 2) 3 (triangleForm k)
        (by simpa using triangleForm_homogeneous k)))
      (Proj.awayMap_awayToSection (grade k) (f := (X 2 : poly k))
        (x := (X 2 : poly k) * X 0) (coordinate_mem_grade k 0)
        (rfl : (X 2 : poly k) * X 0 = X 2 * X 0))
  change I.ideal W = Ideal.span {overlapAwayEquiv k (overlapGenerator k)}
  rw [← hI, hbase, Ideal.map_span, Set.image_singleton, hf]

private theorem overlapAmbientApp_ker :
    RingHom.ker (overlapAmbientApp k) = Ideal.span {overlapGenerator k} := by
  let I := triangleIdeal k
  let W := overlapOpen k
  let e := overlapAwayEquiv k
  have h : RingHom.ker (I.subschemeι.app W.1).hom = Ideal.span {e (overlapGenerator k)} :=
    (I.ker_subschemeι_app W).trans (overlapAmbient_ideal k)
  ext a
  change e a ∈ RingHom.ker (I.subschemeι.app W.1).hom ↔ a ∈ Ideal.span {overlapGenerator k}
  rw [h, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · intro ha
    simpa only [RingEquiv.symm_apply_apply] using map_dvd e.symm ha
  · exact map_dvd e


private theorem overlapTransition (j : Fin 3) :
    overlapMap₀ k (coordFraction k 2 j) =
      overlapMap₀ k (coordFraction k 2 0) * overlapMap₁ k (coordFraction k 0 j) := by
  have h := transition_fraction k 2 0 1 (X j) (isHomogeneous_X k j)
  rw [pow_one] at h
  change overlapMap₀ k (coordFraction k 2 j) =
      _ * overlapMap₁ k (coordFraction k 0 j) at h
  have hw : overlapMap₀ k (coordFraction k 2 0) =
      Away.mk (grade k) (SetLike.mul_mem_graded (coordinate_mem_grade k 2)
        (coordinate_mem_grade k 0)) 1 ((X 0)^2) (by
          simpa using (isHomogeneous_X k 0).pow 2) := by
    change awayMap (grade k) (coordinate_mem_grade k 0)
      (rfl : (X 2 : poly k) * X 0 = X 2 * X 0)
      (Away.mk (grade k) (coordinate_mem_grade k 2) 1 (X 0) _) = _
    erw [awayMap_mk]
    apply val_injective
    simp only [Away.val_mk, pow_one, pow_two]
  rwa [hw]

set_option maxHeartbeats 600000 in
private theorem overlapMap_C (a : k) :
    overlapMap₁ k (chartC k 0 a) = overlapMap₀ k (chartC k 2 a) := by
  change awayMap (grade k) (coordinate_mem_grade k 2) (mul_comm (X 2) (X 0))
    (Away.mk (grade k) (coordinate_mem_grade k 0) 0 (C a) _) =
      awayMap (grade k) (coordinate_mem_grade k 0) (rfl : (X 2 : poly k) * X 0 = X 2 * X 0)
        (Away.mk (grade k) (coordinate_mem_grade k 2) 0 (C a) _)
  erw [awayMap_mk (grade k) (coordinate_mem_grade k 2)
      (mul_comm (X 2 : poly k) (X 0)) 0 (coordinate_mem_grade k 0) (C a),
    awayMap_mk (grade k) (coordinate_mem_grade k 0) rfl 0 (coordinate_mem_grade k 2) (C a)]
  apply val_injective
  simp only [Away.val_mk, pow_zero, mul_one]

private theorem overlapCoord₀_fraction (j : Fin 3) :
    overlapCoordinateEquiv k (overlapMap₀ k (coordFraction k 2 j)) =
      (if j = 2 then 1 else if j = 1 then Polynomial.X else
        Polynomial.C (LaurentPolynomial.T 1)) := by
  rw [overlapCoordinateEquiv_map₀]
  have h : chartCoordinateEquiv k 0 (coordFraction k 2 j) =
      (if j = 2 then 1 else if j = 1 then Polynomial.X else Polynomial.C Polynomial.X) :=
    chartCoordinateEquiv_fraction k 0 j
  rw [h]
  split_ifs <;> simp [Polynomial.toLaurent_X]

private theorem overlapCoord₁_fraction (j : Fin 3) :
    overlapCoordinateEquiv k (overlapMap₁ k (coordFraction k 0 j)) =
      Polynomial.C (LaurentPolynomial.T (-1)) *
        (if j = 2 then 1 else if j = 1 then Polynomial.X else
          Polynomial.C (LaurentPolynomial.T 1)) := by
  have h := congrArg (overlapCoordinateEquiv k) (overlapTransition k j)
  rw [map_mul, overlapCoord₀_fraction, overlapCoord₀_fraction] at h
  have h₀ : (if (0 : Fin 3) = 2 then (1 : k[T;T⁻¹][X]) else
      if (0 : Fin 3) = 1 then Polynomial.X else Polynomial.C (LaurentPolynomial.T 1)) =
        Polynomial.C (LaurentPolynomial.T 1) := rfl
  rw [h₀] at h
  have hi : (Polynomial.C (LaurentPolynomial.T (-1)) : k[T;T⁻¹][X]) *
      Polynomial.C (LaurentPolynomial.T 1) = 1 := by
    rw [← Polynomial.C_mul, ← LaurentPolynomial.T_add]
    simp
  rw [h, ← mul_assoc, hi, one_mul]

private noncomputable def overlapRightEval : k[X][X] →+* k[T;T⁻¹][X] :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))))
    (Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X)

private theorem chartCoordinateEquiv_C (i : Fin 2) (a : k) :
    chartCoordinateEquiv k i (chartC k (baseIdx i) a) = Polynomial.C (Polynomial.C a) :=
  (congrArg (formPolyEquiv k i) (chart_dehomogC k (baseIdx i) a)).trans (formPolyEquiv_C k i a)

private theorem overlapCoordinateEquiv_map₁ (p : k[X][X]) :
    overlapCoordinateEquiv k (overlapMap₁ k ((chartCoordinateEquiv k 1).symm p)) =
      overlapRightEval k p := by
  let e : chart k 0 ≃+* k[X][X] := chartCoordinateEquiv k 1
  let f := (overlapCoordinateEquiv k).toRingHom.comp ((overlapMap₁ k).comp e.symm.toRingHom)
  suffices hf : f = overlapRightEval k from RingHom.congr_fun hf p
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro a
      change f (Polynomial.C (Polynomial.C a)) = overlapRightEval k (Polynomial.C (Polynomial.C a))
      have h : e (chartC k 0 a) = Polynomial.C (Polynomial.C a) := chartCoordinateEquiv_C k 1 a
      conv_lhs => rw [← h]
      change overlapCoordinateEquiv k (overlapMap₁ k (e.symm (e (chartC k 0 a)))) = _
      rw [e.symm_apply_apply, overlapMap_C, overlapCoordinateEquiv_map₀]
      have hh : chartCoordinateEquiv k 0 (chartC k 2 a) = Polynomial.C (Polynomial.C a) :=
        chartCoordinateEquiv_C k 0 a
      rw [hh]
      simp [overlapRightEval, Polynomial.toLaurent_C]
    · change f (Polynomial.C Polynomial.X) = overlapRightEval k (Polynomial.C Polynomial.X)
      have h : e (coordFraction k 0 2) = Polynomial.C Polynomial.X :=
        chartCoordinateEquiv_fraction k 1 2
      conv_lhs => rw [← h]
      change overlapCoordinateEquiv k (overlapMap₁ k (e.symm (e (coordFraction k 0 2)))) = _
      rw [e.symm_apply_apply, overlapCoord₁_fraction]
      simp [overlapRightEval]
  · change f Polynomial.X = overlapRightEval k Polynomial.X
    have h : e (coordFraction k 0 1) = Polynomial.X := chartCoordinateEquiv_fraction k 1 1
    conv_lhs => rw [← h]
    change overlapCoordinateEquiv k (overlapMap₁ k (e.symm (e (coordFraction k 0 1)))) = _
    rw [e.symm_apply_apply, overlapCoord₁_fraction]
    simp [overlapRightEval]

private theorem ambientApp_naturality {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    {V W : Z.Opens} (h : W ≤ V) (a : Γ(Z, V)) :
    (f.app W).hom (res h a) =
      res (show f ⁻¹ᵁ W ≤ f ⁻¹ᵁ V from (TopologicalSpace.Opens.map f.base).monotone h) ((f.app V).hom a) := by
  exact congrArg (fun g : Γ(Z, V) ⟶ Γ(Y, f ⁻¹ᵁ W) => g a) (f.naturality (homOfLE h).op)

private theorem overlap_le_chart (i : Fin 2) : triangleOverlap k ≤ triangleChart k i := by
  rw [triangleOverlap_eq]
  fin_cases i
  · exact inf_le_left
  · exact inf_le_right

private noncomputable def overlapChartMap (i : Fin 2) : chart k (baseIdx i) →+* ambientOverlap k :=
  Fin.cases (motive := fun i => chart k (baseIdx i) →+* ambientOverlap k)
    (overlapMap₀ k) (fun _ => overlapMap₁ k) i

set_option maxHeartbeats 1000000 in
private theorem overlap_res_compat (i : Fin 2) (p : k[X][X]) :
    res (overlap_le_chart k i) (formRingApp k 3 (triangleForm k) (triangleForm_homogeneous k) i p) =
      overlapAmbientApp k (overlapChartMap k i ((chartCoordinateEquiv k i).symm p)) := by
  fin_cases i
  · let a := (chartCoordinateEquiv k 0).symm p
    have h := congrArg (fun f : CommRingCat.of (chart k 2) ⟶ Γ(plane k, (overlapOpen k).1) => f a)
      (Proj.awayMap_awayToSection (grade k) (f := (X 2 : poly k))
        (x := (X 2 : poly k) * X 0) (coordinate_mem_grade k 0)
        (rfl : (X 2 : poly k) * X 0 = X 2 * X 0))
    have hh := ambientApp_naturality (triangleι k)
      ((overlapOpen_eq k).le.trans inf_le_left) (Proj.awayToSection (grade k) (X 2) a)
    change _ = (triangleι k).app (overlapOpen k).1 (overlapAwayEquiv k (overlapMap₀ k a))
    change overlapAwayEquiv k (overlapMap₀ k a) =
      res ((overlapOpen_eq k).le.trans inf_le_left) (Proj.awayToSection (grade k) (X 2) a) at h
    rw [h, hh]
    rfl
  · let a := (chartCoordinateEquiv k 1).symm p
    have h := congrArg (fun f : CommRingCat.of (chart k 0) ⟶ Γ(plane k, (overlapOpen k).1) => f a)
      (Proj.awayMap_awayToSection (grade k) (f := (X 0 : poly k))
        (x := (X 2 : poly k) * X 0) (coordinate_mem_grade k 2)
        (mul_comm (X 2) (X 0)))
    have hh := ambientApp_naturality (triangleι k)
      ((overlapOpen_eq k).le.trans inf_le_right) (Proj.awayToSection (grade k) (X 0) a)
    change _ = (triangleι k).app (overlapOpen k).1 (overlapAwayEquiv k (overlapMap₁ k a))
    change overlapAwayEquiv k (overlapMap₁ k a) =
      res ((overlapOpen_eq k).le.trans inf_le_right) (Proj.awayToSection (grade k) (X 0) a) at h
    rw [h, hh]
    rfl


section
open Polynomial Module

private noncomputable def cubic {R : Type u} [CommRing R] (t : R) : R[X] :=
  Polynomial.X * (Polynomial.X - Polynomial.C t) * (Polynomial.X - 1)

private theorem cubic_monic {R : Type u} [CommRing R] [Nontrivial R] (t : R) :
    (cubic t).Monic :=
  (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C t)).mul (by simpa only [Polynomial.C_1] using Polynomial.monic_X_sub_C (1 : R))

private theorem cubic_degree {R : Type u} [CommRing R] [Nontrivial R] (t : R) :
    (cubic t).natDegree = 3 := by
  have h : (Polynomial.X - 1 : R[X]).Monic := by simpa only [Polynomial.C_1] using Polynomial.monic_X_sub_C (1 : R)
  rw [cubic, ((Polynomial.monic_X : (Polynomial.X : R[X]).Monic).mul (Polynomial.monic_X_sub_C t)).natDegree_mul h,
    (Polynomial.monic_X : (Polynomial.X : R[X]).Monic).natDegree_mul (Polynomial.monic_X_sub_C t)]
  rw [← Polynomial.C_1, Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]

private noncomputable def cubicBasis {R : Type u} [CommRing R] [Nontrivial R] (t : R) :
    Basis (Fin 3) R (AdjoinRoot (cubic t)) :=
  (AdjoinRoot.powerBasis' (cubic_monic t)).basis.reindex
    (finCongr (cubic_degree t))

private theorem cubicBasis_apply {R : Type u} [CommRing R] [Nontrivial R]
    (t : R) (i : Fin 3) :
    cubicBasis t i = (AdjoinRoot.root (cubic t)) ^ (i : ℕ) := by
  rw [cubicBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private theorem cubicBasis_sum {R : Type u} [CommRing R] [Nontrivial R] (t : R) (v : Fin 3 → R) :
    AdjoinRoot.mk (cubic t) (∑ i, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) = ∑ i, v i • cubicBasis t i := by
  simp only [map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    cubicBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]

private theorem cubicBasis_repr_sum {R : Type u} [CommRing R] [Nontrivial R]
    (t : R) (v : Fin 3 → R) (i : Fin 3) :
    (cubicBasis t).repr (∑ j, v j • cubicBasis t j) i = v i := by
  classical
  simp [map_sum, Basis.repr_self, Finsupp.single_apply, eq_comm]


open scoped BigOperators

private noncomputable abbrev CubicLaurent := AdjoinRoot (cubic (LaurentPolynomial.T 1 : k[T;T⁻¹]))

private noncomputable abbrev laurentRepr := cubicBasis (LaurentPolynomial.T 1 : k[T;T⁻¹])

private noncomputable def laurentEval (m : ℤ) : k[X] →+* k[T;T⁻¹] :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T m)

private noncomputable def cubicChartEval (m d : ℤ) : k[X][X] →+* k[T;T⁻¹][X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (laurentEval k m))
    (Polynomial.C (LaurentPolynomial.T d) * Polynomial.X)

private noncomputable abbrev cubicMk : k[T;T⁻¹][X] →+* CubicLaurent k :=
  AdjoinRoot.mk (cubic (LaurentPolynomial.T 1))

private noncomputable abbrev cubicChartMap (m d : ℤ) :=
  (cubicMk k).comp (cubicChartEval k m d)

private theorem cubicChartMap_sum (m d : ℤ) (v : Fin 3 → k[X]) :
    cubicChartMap k m d (∑ i, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) =
      ∑ i, (laurentEval k m (v i) * LaurentPolynomial.T ((i : ℕ) * d)) • laurentRepr k i := by
  change cubicMk k (cubicChartEval k m d (∑ i, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ))) = _
  have h : cubicChartEval k m d (∑ i, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) =
      ∑ i, Polynomial.C (laurentEval k m (v i) * LaurentPolynomial.T ((i : ℕ) * d)) * Polynomial.X ^ (i : ℕ) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul, map_pow, cubicChartEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      RingHom.comp_apply, Polynomial.eval₂_X, Polynomial.eval₂_pow, mul_pow, ← map_pow, LaurentPolynomial.T_pow, map_mul, mul_assoc]
  rw [h]
  exact cubicBasis_sum _ _

private theorem cubicChartMap_range (m d : ℤ)
    (hzero : cubicChartMap k m d (cubic (Polynomial.X : k[X])) = 0) (b : CubicLaurent k) :
    (∃ p : k[X][X], cubicChartMap k m d p = b) ↔
      ∀ i : Fin 3, ∃ r : k[X],
        laurentEval k m r * LaurentPolynomial.T ((i : ℕ) * d) = (laurentRepr k).repr b i := by
  have hcomp (p q : k[X][X]) (h : AdjoinRoot.mk (cubic (Polynomial.X : k[X])) p =
      AdjoinRoot.mk (cubic (Polynomial.X : k[X])) q) :
      cubicChartMap k m d p = cubicChartMap k m d q := by
    obtain ⟨r, hr⟩ := AdjoinRoot.mk_eq_mk.mp h
    apply sub_eq_zero.mp
    rw [← map_sub, hr, map_mul, hzero, zero_mul]
  constructor
  · rintro ⟨p, rfl⟩
    let t : k[X] := Polynomial.X
    let v : Fin 3 → k[X] := fun i => (cubicBasis t).repr (AdjoinRoot.mk (cubic t) p) i
    have hv : AdjoinRoot.mk (cubic t) (∑ i, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) =
        AdjoinRoot.mk (cubic t) p := by
      rw [cubicBasis_sum]
      exact (cubicBasis t).sum_repr _
    have he := hcomp _ _ hv
    rw [cubicChartMap_sum] at he
    intro i
    refine ⟨v i, ?_⟩
    rw [← he, cubicBasis_repr_sum]
  · intro h
    choose v hv using h
    refine ⟨∑ i, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ), ?_⟩
    simp only [cubicChartMap_sum, hv]
    exact (laurentRepr k).sum_repr b

private theorem laurentEval_one : laurentEval k 1 = Polynomial.toLaurent := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [laurentEval, Polynomial.toLaurent_C]
  · simp [laurentEval, Polynomial.toLaurent_X]

private theorem cubicChartEval_left : cubicChartEval k 1 0 =
    Polynomial.mapRingHom Polynomial.toLaurent := by
  apply Polynomial.ringHom_ext
  · intro r
    simp [cubicChartEval, laurentEval_one]
  · simp [cubicChartEval, LaurentPolynomial.T_zero]

private theorem cubicChartMap_left_zero :
    cubicChartMap k 1 0 (cubic (Polynomial.X : k[X])) = 0 := by
  change cubicMk k (cubicChartEval k 1 0 (cubic (Polynomial.X : k[X]))) = 0
  rw [cubicChartEval_left]
  simp only [cubic, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, Polynomial.toLaurent_X]
  exact AdjoinRoot.mk_self

private theorem cubicChartMap_right_zero :
    cubicChartMap k (-1) (-1) (cubic (Polynomial.X : k[X])) = 0 := by
  let a : k[T;T⁻¹][X] := Polynomial.C (LaurentPolynomial.T (-1))
  let b : k[T;T⁻¹][X] := Polynomial.C (LaurentPolynomial.T 1)
  have hab : a * b = 1 := by
    change Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.C (LaurentPolynomial.T 1) = 1
    rw [← Polynomial.C_mul, ← LaurentPolynomial.T_add]
    norm_num [LaurentPolynomial.T_zero]
  have h₀ : a * Polynomial.X - a = a * (Polynomial.X - 1) := by ring
  have h₁ : a * Polynomial.X - 1 = a * (Polynomial.X - b) := by rw [mul_sub, hab]
  change cubicMk k (cubicChartEval k (-1) (-1) (cubic (Polynomial.X : k[X]))) = 0
  simp only [cubic, map_mul, map_sub, map_one, cubicChartEval, laurentEval, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, RingHom.comp_apply, Polynomial.eval₂_X]
  change cubicMk k (a * Polynomial.X * (a * Polynomial.X - a) * (a * Polynomial.X - 1)) = 0
  rw [h₀, h₁]
  have he : a * Polynomial.X * (a * (Polynomial.X - 1)) * (a * (Polynomial.X - b)) =
      a ^ 3 * cubic (LaurentPolynomial.T 1 : k[T;T⁻¹]) := by
    change _ = a ^ 3 * (Polynomial.X * (Polynomial.X - b) * (Polynomial.X - 1))
    ring
  rw [he, map_mul, AdjoinRoot.mk_self, mul_zero]


private def signedExponent (m d : ℤ) (hm : m = 1 ∨ m = -1) : ℕ ↪ ℤ where
  toFun n := (n : ℤ) * m + d
  inj' := by
    intro x y h
    rcases hm with rfl | rfl <;> simp only [mul_one, mul_neg, add_left_inj] at h <;> omega

private theorem signedExponent_range (m d : ℤ) (hm : m = 1 ∨ m = -1) (l : ℤ) :
    l ∈ Set.range (signedExponent m d hm) ↔ if m = 1 then d ≤ l else l ≤ d := by
  change (∃ n : ℕ, (n : ℤ) * m + d = l) ↔ _
  rcases hm with rfl | rfl
  · norm_num
    constructor
    · rintro ⟨n, hn⟩
      omega
    · intro h
      exact ⟨(l - d).toNat, by omega⟩
  · norm_num
    constructor
    · rintro ⟨n, hn⟩
      omega
    · intro h
      exact ⟨(d - l).toNat, by omega⟩

private theorem laurentEval_finsupp (m d : ℤ) (hm : m = 1 ∨ m = -1) (p : k[X]) :
    (laurentEval k m p * LaurentPolynomial.T d).coeff =
      Finsupp.embDomain (signedExponent m d hm) p.toFinsupp.coeff := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_mul, Polynomial.toFinsupp_add, AddMonoidAlgebra.coeff_add,
      Finsupp.embDomain_add, hp, hq]
  | monomial n a =>
    simp only [laurentEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, LaurentPolynomial.T_pow,
      mul_assoc, ← LaurentPolynomial.T_add, Polynomial.toFinsupp_monomial,
      AddMonoidAlgebra.coeff_single, Finsupp.embDomain_single]
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    rfl

private theorem laurentEval_range (m d : ℤ) (hm : m = 1 ∨ m = -1) (f : k[T;T⁻¹]) :
    (∃ r : k[X], laurentEval k m r * LaurentPolynomial.T d = f) ↔
      ∀ l : ℤ, (if m = 1 then l < d else d < l) → f.coeff l = 0 := by
  let g := signedExponent m d hm
  have hr (l) : l ∉ Set.range g ↔ if m = 1 then l < d else d < l := by
    change ¬ l ∈ Set.range (signedExponent m d hm) ↔ _
    rw [signedExponent_range]
    split_ifs <;> omega
  constructor
  · rintro ⟨r, rfl⟩ l hl
    change (laurentEval k m r * LaurentPolynomial.T d).coeff l = 0
    rw [laurentEval_finsupp k m d hm]
    exact Finsupp.embDomain_notin_range g _ l ((hr l).mpr hl)
  · intro h
    let f' : ℤ →₀ k := f.coeff
    let r := Finsupp.comapDomain g f' g.injective.injOn
    let p := Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff r)
    refine ⟨p, AddMonoidAlgebra.coeff_injective ?_⟩
    change (laurentEval k m p * LaurentPolynomial.T d).coeff = f' 
    rw [laurentEval_finsupp k m d hm]
    change Finsupp.embDomain g r = f'
    ext l
    by_cases hl : l ∈ Set.range g
    · obtain ⟨n, rfl⟩ := hl
      exact (Finsupp.embDomain_apply_self g r n).trans (Finsupp.comapDomain_apply _ _ _ _)
    · exact (Finsupp.embDomain_notin_range g r l hl).trans (h l ((hr l).mp hl)).symm

private def exponentShift : (Fin 3 × ℤ) ≃ Fin 3 × ℤ where
  toFun p := (p.1, p.2 + (p.1.val : ℤ))
  invFun p := (p.1, p.2 - (p.1.val : ℤ))
  left_inv p := Prod.ext rfl (by simp)
  right_inv p := Prod.ext rfl (by simp)

private def laurentCoeffEquiv : k[T;T⁻¹] ≃+ (ℤ →₀ k) where
  toFun := AddMonoidAlgebra.coeff
  invFun := AddMonoidAlgebra.ofCoeff
  left_inv := AddMonoidAlgebra.ofCoeff_coeff
  right_inv := AddMonoidAlgebra.coeff_ofCoeff
  map_add' := AddMonoidAlgebra.coeff_add

private noncomputable def packLaurent : (Fin 3 → k[T;T⁻¹]) ≃+ ((Fin 3 × ℤ) →₀ k) :=
  (AddEquiv.piCongrRight (fun _ => laurentCoeffEquiv k)).trans
    ((Finsupp.linearEquivFunOnFinite k (ℤ →₀ k) (Fin 3)).symm.trans
      (Finsupp.curryLinearEquiv k).symm).toAddEquiv

private noncomputable def cubicRepresentation : CubicLaurent k ≃+ ((Fin 3 × ℤ) →₀ k) :=
  ((laurentRepr k).repr.toAddEquiv.trans
    (Finsupp.linearEquivFunOnFinite k[T;T⁻¹] k[T;T⁻¹] (Fin 3)).toAddEquiv).trans
      ((packLaurent k).trans (Finsupp.domCongr exponentShift))

private theorem cubicRepresentation_apply (b : CubicLaurent k) (p : Fin 3 × ℤ) :
    cubicRepresentation k b p = ((laurentRepr k).repr b p.1).coeff (p.2 - (p.1.val : ℤ)) := by
  change ((Finsupp.domCongr exponentShift) (packLaurent k
    (fun i => (laurentRepr k).repr b i))) p = _
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  change ((Finsupp.curryLinearEquiv k).symm
    ((Finsupp.linearEquivFunOnFinite k (ℤ →₀ k) (Fin 3)).symm
      (fun i => ((laurentRepr k).repr b i).coeff))) (exponentShift.symm p) = _
  rw [Finsupp.curryLinearEquiv_symm_apply_apply]
  have h := congrFun (LinearEquiv.apply_symm_apply
    (Finsupp.linearEquivFunOnFinite k (ℤ →₀ k) (Fin 3))
    (fun i => ((laurentRepr k).repr b i).coeff)) p.1
  exact DFunLike.congr_fun h (p.2 - (p.1.val : ℤ))

private theorem cubicRepresentation_left (b : CubicLaurent k) :
    (∃ p : k[X][X], cubicChartMap k 1 0 p = b) ↔
      ∀ p : Fin 3 × ℤ, p.2 < (p.1.val : ℤ) → cubicRepresentation k b p = 0 := by
  rw [cubicChartMap_range k 1 0 (cubicChartMap_left_zero k)]
  simp only [mul_zero, laurentEval_range k 1 0 (Or.inl rfl), if_true]
  constructor
  · intro h p hp
    rw [cubicRepresentation_apply]
    exact h p.1 _ (by omega)
  · intro h i l hl
    have he := h (i, l + (i.val : ℤ)) (by dsimp; omega)
    rw [cubicRepresentation_apply] at he
    simpa only [add_sub_cancel_right] using he

private theorem cubicRepresentation_right (b : CubicLaurent k) :
    (∃ p : k[X][X], cubicChartMap k (-1) (-1) p = b) ↔
      ∀ p : Fin 3 × ℤ, 0 < p.2 → cubicRepresentation k b p = 0 := by
  rw [cubicChartMap_range k (-1) (-1) (cubicChartMap_right_zero k)]
  simp only [laurentEval_range k (-1) _ (Or.inr rfl), neg_eq_iff_eq_neg,
    Int.reduceNeg, Int.reduceEq, if_false, mul_neg, mul_one]
  constructor
  · intro h p hp
    rw [cubicRepresentation_apply]
    exact h p.1 _ (by omega)
  · intro h i l hl
    have he := h (i, l + (i.val : ℤ)) (by dsimp; omega)
    rw [cubicRepresentation_apply] at he
    simpa only [add_sub_cancel_right] using he

private theorem cubicRepresentation_scalar (a : k) (b : CubicLaurent k) :
    cubicRepresentation k (cubicMk k (Polynomial.C (LaurentPolynomial.C a)) * b) =
      a • cubicRepresentation k b := by
  ext p
  rw [Finsupp.smul_apply, cubicRepresentation_apply, cubicRepresentation_apply]
  change ((laurentRepr k).repr
    (AdjoinRoot.mk (cubic (LaurentPolynomial.T 1 : k[T;T⁻¹])) (Polynomial.C (LaurentPolynomial.C a)) * b) p.1).coeff _ = _
  rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def]
  rw [map_smul, Finsupp.smul_apply]
  change ((LaurentPolynomial.C a * (laurentRepr k).repr b p.1).coeff _) = _
  let q := (laurentRepr k).repr b p.1
  let n := p.2 - (p.1.val : ℤ)
  change (LaurentPolynomial.C a * q).coeff n = a * q.coeff n
  induction q using LaurentPolynomial.induction_on' with
  | add q r hq hr =>
    simpa only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hq, hr]
  | C_mul_T m c =>
    rw [← mul_assoc, ← map_mul]
    simp only [← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single]
    by_cases h : m = n <;> simp [Finsupp.single_apply, h]


end

private noncomputable abbrev overlapModel := (cubicMk k).comp (overlapCoordinateEquiv k).toRingHom

private theorem overlapModel_ker : RingHom.ker (overlapModel k) = RingHom.ker (overlapAmbientApp k) := by
  rw [overlapAmbientApp_ker]
  let e := overlapCoordinateEquiv k
  ext p
  change cubicMk k (e p) = 0 ↔ p ∈ Ideal.span {overlapGenerator k}
  rw [← map_zero (cubicMk k), AdjoinRoot.mk_eq_mk, sub_zero, Ideal.mem_span_singleton]
  have he : e (overlapGenerator k) = cubic (LaurentPolynomial.T 1 : k[T;T⁻¹]) :=
    overlapCoordinateEquiv_generator k
  rw [← he]
  constructor
  · intro hp
    simpa only [RingEquiv.symm_apply_apply] using map_dvd e.symm hp
  · exact map_dvd e

private noncomputable def overlapToCubic : Γ(triangle k, triangleOverlap k) →+* CubicLaurent k :=
  RingHom.liftOfSurjective (overlapAmbientApp k) (overlapAmbientApp_surjective k)
    ⟨overlapModel k, (overlapModel_ker k).ge⟩

private theorem overlapToCubic_app (a : ambientOverlap k) :
    overlapToCubic k (overlapAmbientApp k a) = overlapModel k a :=
  RingHom.liftOfSurjective_comp_apply _ _ _ a

private noncomputable def overlapCubicEquiv : Γ(triangle k, triangleOverlap k) ≃+* CubicLaurent k := by
  refine RingEquiv.ofBijective (overlapToCubic k) ⟨?_, ?_⟩
  · intro a b h
    obtain ⟨x, rfl⟩ := overlapAmbientApp_surjective k a
    obtain ⟨y, rfl⟩ := overlapAmbientApp_surjective k b
    rw [overlapToCubic_app, overlapToCubic_app] at h
    have hx : x - y ∈ RingHom.ker (overlapModel k) := by
      change overlapModel k (x - y) = 0
      exact (map_sub _ _ _).trans (sub_eq_zero.mpr h)
    rw [overlapModel_ker] at hx
    exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans hx)
  · intro b
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective (g := cubic (LaurentPolynomial.T 1 : k[T;T⁻¹])) b
    exact ⟨overlapAmbientApp k ((overlapCoordinateEquiv k).symm p),
      (overlapToCubic_app k _).trans (congrArg (cubicMk k) ((overlapCoordinateEquiv k).apply_symm_apply p))⟩

private theorem overlapCubicEquiv_app (a : ambientOverlap k) :
    overlapCubicEquiv k (overlapAmbientApp k a) = overlapModel k a :=
  overlapToCubic_app k a

private def resRingEquiv {Y : Scheme.{u}} {V W : Y.Opens} (h : V = W) : Γ(Y, V) ≃+* Γ(Y, W) :=
  { res h.ge with
    invFun := res h.le
    left_inv := fun a => (res_comp _ _ a).trans (res_self _ a)
    right_inv := fun a => (res_comp _ _ a).trans (res_self _ a) }

private noncomputable abbrev intersectionCubicEquiv :
    Γ(triangle k, triangleChart k 0 ⊓ triangleChart k 1) ≃+* CubicLaurent k :=
  (resRingEquiv (triangleOverlap_eq k).symm).trans (overlapCubicEquiv k)

private theorem intersectionCubic_left (p : k[X][X]) :
    intersectionCubicEquiv k (res inf_le_left
      (formRingApp k 3 (triangleForm k) (triangleForm_homogeneous k) 0 p)) = cubicChartMap k 1 0 p := by
  change overlapCubicEquiv k (res (triangleOverlap_eq k).le (res inf_le_left _)) = _
  erw [res_comp]
  have h := overlap_res_compat k 0 p
  erw [h, overlapCubicEquiv_app]
  change cubicMk k (overlapCoordinateEquiv k (overlapMap₀ k ((chartCoordinateEquiv k 0).symm p))) = _
  erw [overlapCoordinateEquiv_map₀, RingEquiv.apply_symm_apply]
  change cubicMk k (Polynomial.map Polynomial.toLaurent p) = cubicMk k (cubicChartEval k 1 0 p)
  rw [cubicChartEval_left]
  rfl

private theorem intersectionCubic_right (p : k[X][X]) :
    intersectionCubicEquiv k (res inf_le_right
      (formRingApp k 3 (triangleForm k) (triangleForm_homogeneous k) 1 p)) =
        cubicChartMap k (-1) (-1) p := by
  change overlapCubicEquiv k (res (triangleOverlap_eq k).le (res inf_le_right _)) = _
  erw [res_comp]
  have h := overlap_res_compat k 1 p
  erw [h, overlapCubicEquiv_app]
  change cubicMk k (overlapCoordinateEquiv k (overlapMap₁ k ((chartCoordinateEquiv k 1).symm p))) = _
  rw [overlapCoordinateEquiv_map₁]
  rfl

private theorem intersectionCubic_scalar (a : k) :
    intersectionCubicEquiv k (scalarSection (triangleMap k) (triangleChart k 0 ⊓ triangleChart k 1) a) =
      cubicMk k (Polynomial.C (LaurentPolynomial.C a)) := by
  have h := formRingApp_C k 3 (triangleForm k) (triangleForm_homogeneous k) 0 a
  change _ = scalarSection (triangleMap k) (triangleChart k 0) a at h
  have h' := (congrArg (res (inf_le_left : triangleChart k 0 ⊓ triangleChart k 1 ≤ triangleChart k 0)) h).trans
    (res_scalar (triangleMap k) inf_le_left a)
  rw [← h', intersectionCubic_left]
  change cubicMk k (cubicChartEval k 1 0 (Polynomial.C (Polynomial.C a))) = _
  simp [cubicChartEval, laurentEval]

private theorem triangleChart_coordinates :
    let U := triangleChart k
    ∃ e : Γ(triangle k, U 0 ⊓ U 1) ≃+ ((Fin 3 × ℤ) →₀ k),
      (∀ (a : k) (b : Γ(triangle k, U 0 ⊓ U 1)),
        e (scalarSection (triangleMap k) (U 0 ⊓ U 1) a * b) = a • e b) ∧
      (∀ b, (∃ a₀ : Γ(triangle k, U 0), res inf_le_left a₀ = b) ↔
        ∀ p : Fin 3 × ℤ, p.2 < (p.1.val : ℤ) → e b p = 0) ∧
      (∀ b, (∃ a₁ : Γ(triangle k, U 1), res inf_le_right a₁ = b) ↔
        ∀ p : Fin 3 × ℤ, 0 < p.2 → e b p = 0) := by
  dsimp only
  let E := intersectionCubicEquiv k
  refine ⟨E.toAddEquiv.trans (cubicRepresentation k), ?_, ?_, ?_⟩
  · intro a b
    change cubicRepresentation k (E (_ * b)) = a • cubicRepresentation k (E b)
    rw [map_mul]
    change cubicRepresentation k (intersectionCubicEquiv k _ * E b) = _
    rw [intersectionCubic_scalar, cubicRepresentation_scalar]
  · intro b
    change (∃ a, res inf_le_left a = b) ↔
      ∀ p : Fin 3 × ℤ, p.2 < (p.1.val : ℤ) → cubicRepresentation k (E b) p = 0
    rw [← cubicRepresentation_left]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨p, rfl⟩ := formRingApp_surjective k 3 _ _ 0 a
      exact ⟨p, (intersectionCubic_left k p).symm.trans (congrArg E ha)⟩
    · rintro ⟨p, hp⟩
      exact ⟨_, E.injective ((intersectionCubic_left k p).trans hp)⟩
  · intro b
    change (∃ a, res inf_le_right a = b) ↔
      ∀ p : Fin 3 × ℤ, 0 < p.2 → cubicRepresentation k (E b) p = 0
    rw [← cubicRepresentation_right]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨p, rfl⟩ := formRingApp_surjective k 3 _ _ 1 a
      exact ⟨p, (intersectionCubic_right k p).symm.trans (congrArg E ha)⟩
    · rintro ⟨p, hp⟩
      exact ⟨_, E.injective ((intersectionCubic_right k p).trans hp)⟩

set_option maxHeartbeats 1000000 in
private theorem triangle_HOne : HOneDimensionOne (triangleMap k) := by
  have h_affine (i : Fin 2) : IsAffineOpen (triangleChart k i) := by
    unfold triangleChart
    let V : (plane k).affineOpens := planeOpen k (Fin.cases 2 (fun _ => 0) i)
    haveI : IsAffineHom (triangleι k) := inferInstanceAs (IsAffineHom (triangleIdeal k).subschemeι)
    exact IsAffineOpen.preimage V.2 (triangleι k)
  have hcoords := triangleChart_coordinates k
  dsimp only at hcoords
  obtain ⟨e, hk, h₀, h₁⟩ := hcoords
  exact @twoChart_HOne_of_coordinates (triangle k) k _ (triangleMap k) (triangleChart k)
    h_affine (triangleChart_cover k) e hk h₀ h₁

private noncomputable abbrev lineChart (i : Fin 2) : (line k).affineOpens :=
  formChart k 1 (X 1) (isHomogeneous_X k 1) (baseIdx i)

private noncomputable abbrev lineChartApp (i : Fin 2) :=
  formRingApp k 1 (X 1) (isHomogeneous_X k 1) i

private theorem lineChartApp_ker (i : Fin 2) :
    RingHom.ker (lineChartApp k i) = Ideal.span {(Polynomial.X : k[X][X])} := by
  rw [formRingApp_ker, formPolyEquiv_dehomog_line]

private noncomputable def lineChartIso (i : Fin 2) : Γ(line k, (lineChart k i).1) ≃+* k[X] := by
  let A := lineChartApp k i
  let E := Polynomial.evalRingHom (0 : k[X])
  have hE : RingHom.ker E = Ideal.span {(Polynomial.X : k[X][X])} := by
    ext p
    simp [E, Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  exact (RingHom.quotientKerEquivOfSurjective (formRingApp_surjective k 1 _ _ i)).symm.trans
    ((Ideal.quotEquivOfEq ((lineChartApp_ker k i).trans hE.symm)).trans
      (RingHom.quotientKerEquivOfSurjective (f := E)
        (fun x => ⟨Polynomial.C x, Polynomial.eval_C⟩)))

private theorem lineChartIso_app (i : Fin 2) (p : k[X][X]) :
    lineChartIso k i (lineChartApp k i p) = p.eval 0 := by
  unfold lineChartIso
  erw [RingEquiv.trans_apply, RingHom.quotientKerEquivOfSurjective_symm_apply,
    RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

private noncomputable abbrev tangentRing := TrivSqZeroExt k (k × k)

private noncomputable def tangentEv : k[X][X] →+* tangentRing k :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom k (k × k))
      (TrivSqZeroExt.inr (1, 0))) (TrivSqZeroExt.inr (0, 1))

private theorem tangentEv_cubic :
    tangentEv k (Polynomial.X * (Polynomial.X - Polynomial.C Polynomial.X) *
      (Polynomial.X - 1)) = 0 := by
  simp only [map_mul, map_sub, map_one, tangentEv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
    Polynomial.eval₂_C]
  have hm (a b : k × k) :
      (TrivSqZeroExt.inr a : tangentRing k) * TrivSqZeroExt.inr b = 0 := by simp
  rw [mul_sub (TrivSqZeroExt.inr (0, 1) : tangentRing k), hm, hm, sub_self, zero_mul]

private noncomputable abbrev triangleChartApp (i : Fin 2) :=
  formRingApp k 3 (triangleForm k) (triangleForm_homogeneous k) i

private noncomputable def nodeTangent :
    Γ(triangle k, triangleChart k 0) →+* tangentRing k := by
  let A := triangleChartApp k 0
  refine RingHom.liftOfSurjective (f := A) (formRingApp_surjective k 3 _ _ 0)
    ⟨tangentEv k, ?_⟩
  rw [formRingApp_ker, formPolyEquiv_dehomog_triangle, Ideal.span_singleton_le_iff_mem]
  exact tangentEv_cubic k

private theorem nodeTangent_app (p : k[X][X]) :
    nodeTangent k (triangleChartApp k 0 p) = tangentEv k p :=
  RingHom.liftOfSurjective_comp_apply _ _ _ p

private theorem nodeTangent_generators :
    nodeTangent k (triangleChartApp k 0 (Polynomial.C Polynomial.X)) = TrivSqZeroExt.inr (1, 0) ∧
    nodeTangent k (triangleChartApp k 0 Polynomial.X) = TrivSqZeroExt.inr (0, 1) := by
  exact ⟨(nodeTangent_app k (Polynomial.C Polynomial.X)).trans (by simp [tangentEv]),
    (nodeTangent_app k Polynomial.X).trans (by simp [tangentEv])⟩

private theorem lineMap_eq :
    lineMap k = (lineIdeal k).subschemeι ≫ projectiveSpaceMap k 2 := by
  have he : lineι k ≫ triangleι k = (lineIdeal k).subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι _
  exact congrArg (fun f : line k ⟶ plane k => f ≫ projectiveSpaceMap k 2) he

private noncomputable def linePointEval (r : k) : Γ(line k, (lineChart k 0).1) →+* k :=
  (Polynomial.evalRingHom r).comp (lineChartIso k 0).toRingHom

private noncomputable def linePointMorph (r : k) : fieldSpec k ⟶ line k :=
  Spec.map (CommRingCat.ofHom (linePointEval k r)) ≫ (lineChart k 0).2.fromSpec

private noncomputable def linePointPrime (r : k) : PrimeSpectrum Γ(line k, (lineChart k 0).1) :=
  PrimeSpectrum.comap (linePointEval k r) (IsLocalRing.closedPoint k)

private noncomputable abbrev linePoint (r : k) : line k :=
  (lineChart k 0).2.fromSpec (linePointPrime k r)

private theorem linePoint_mem (r : k) : linePoint k r ∈ (lineChart k 0).1 := by
  have h := (lineChart k 0).2.fromSpec_preimage_self
  change linePointPrime k r ∈ (lineChart k 0).2.fromSpec ⁻¹ᵁ (lineChart k 0).1
  rw [h]
  trivial

private theorem linePoint_closed (r : k) : IsClosed ({linePoint k r} : Set (line k)) := by
  letI : LocallyOfFiniteType (lineMap k) := by
    rw [lineMap_eq]
    haveI : Smooth (projectiveSpaceMap k 2) := plane_smooth k
    infer_instance
  letI : JacobsonSpace (line k) := LocallyOfFiniteType.jacobsonSpace (lineMap k)
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (linePointEval k r))) :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (linePointEval k r))
      (show Function.Surjective (linePointEval k r) from
        (show Function.Surjective (Polynomial.evalRingHom r) from
          fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩).comp (lineChartIso k 0).surjective)
  have hU : IsAffineOpen ((lineChart k 0).1 : (line k).Opens) := (lineChart k 0).2
  letI : IsOpenImmersion hU.fromSpec := inferInstance
  letI : LocallyOfFiniteType (linePointMorph k r) := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (linePointEval k r)) ≫ hU.fromSpec)
    infer_instance
  exact (linePointMorph k r).closePoints_subset_preimage_closedPoints
    (IsLocalRing.isClosed_singleton_closedPoint k)

private theorem lineChartScalar (a : k) :
    lineChartIso k 0 (scalarSection (lineMap k) (lineChart k 0).1 a) = Polynomial.C a := by
  rw [lineMap_eq]
  have h := formRingApp_C k 1 (X 1) (isHomogeneous_X k 1) 0 a
  change lineChartApp k 0 (Polynomial.C (Polynomial.C a)) = _ at h
  have h' : lineChartApp k 0 (Polynomial.C (Polynomial.C a)) =
      scalarSection ((lineIdeal k).subschemeι ≫ projectiveSpaceMap k 2) (lineChart k 0).1 a := h
  rw [← h', lineChartIso_app, Polynomial.eval_C]

set_option maxHeartbeats 500000 in
private theorem linePoint_smooth (r : k) : ((lineMap k).stalkMap (linePoint k r)).hom.FormallySmooth := by
  let U : (line k).affineOpens := lineChart k 0
  let h : U.1 ≤ lineMap k ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]; exact le_top
  let f := ((lineMap k).appLE ⊤ U.1 h).hom
  let g := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  have hf : (lineChartIso k 0).toRingHom.comp f = Polynomial.C.comp g.toRingHom := by
    apply RingHom.ext
    intro b
    have hb := lineChartScalar k (g b)
    have he := g.symm_apply_apply b
    change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (g b)) = b at he
    change (lineChartIso k 0) (f ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (g b))) =
      Polynomial.C (g b) at hb
    rwa [he] at hb
  have hg : (Polynomial.C.comp g.toRingHom : Γ(fieldSpec k, ⊤) →+* k[X]).Smooth := by
    apply RingHom.Smooth.comp _ _
    · exact RingHom.Smooth.of_bijective g.bijective
    · change (algebraMap k k[X]).Smooth
      rw [RingHom.smooth_algebraMap]
      constructor <;> infer_instance
  have hfs : f.Smooth := by
    have hh : ((lineChartIso k 0).toRingHom.comp f).Smooth := hf.symm ▸ hg
    have hh' := RingHom.Smooth.respectsIso.1 _ (lineChartIso k 0).symm hh
    have he : (lineChartIso k 0).symm.toRingHom.comp (lineChartIso k 0).toRingHom =
        RingHom.id _ := RingHom.ext (lineChartIso k 0).symm_apply_apply
    rwa [← RingHom.comp_assoc, he, RingHom.id_comp] at hh' 
  letI := f.toAlgebra
  letI : Algebra.Smooth Γ(fieldSpec k, ⊤) Γ(line k, U.1) := hfs
  apply (formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) U.1 U.2 h
    (linePoint_mem k r)).mpr
  rw [Algebra.smoothLocus_eq_univ]
  trivial

private theorem linePoint_prime (r : k) :
    (lineChart k 0).2.primeIdealOf ⟨linePoint k r, linePoint_mem k r⟩ = linePointPrime k r := by
  have hU : IsAffineOpen ((lineChart k 0).1 : (line k).Opens) := (lineChart k 0).2
  exact hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)

private theorem linePoint_ne : linePoint k 0 ≠ linePoint k 1 := by
  intro h
  have hU : IsAffineOpen ((lineChart k 0).1 : (line k).Opens) := (lineChart k 0).2
  have hp := hU.fromSpec.isOpenEmbedding.injective h
  let a := (lineChartIso k 0).symm Polynomial.X
  have hzero : a ∈ (linePointPrime k 0).asIdeal := by
    change (Polynomial.evalRingHom (0 : k)) ((lineChartIso k 0) a) ∈
      IsLocalRing.maximalIdeal k
    simp [a]
  have hone : a ∈ (linePointPrime k 1).asIdeal := hp ▸ hzero
  change (Polynomial.evalRingHom (1 : k)) ((lineChartIso k 0) a) ∈
    IsLocalRing.maximalIdeal k at hone
  simpa [a] using hone

private theorem lineChart_to_triangle :
    (lineChart k 0).1 ≤ lineι k ⁻¹ᵁ triangleChart k 0 := by
  intro x hx
  change (lineι k ≫ triangleι k) x ∈ (planeOpen k 2).1
  rw [Scheme.IdealSheafData.inclusion_subschemeι]
  exact hx

private noncomputable abbrev lineChartRestriction :
    Γ(triangle k, triangleChart k 0) →+* Γ(line k, (lineChart k 0).1) :=
  ((lineι k).appLE _ _ (lineChart_to_triangle k)).hom

private theorem appLE_eq_app_of_eq {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (e : f = g)
    (V : Z.Opens) (h : g ⁻¹ᵁ V ≤ f ⁻¹ᵁ V) :
    f.appLE V (g ⁻¹ᵁ V) h = g.app V := by
  subst g
  exact Scheme.Hom.appLE_eq_app _

private theorem lineChartRestriction_app (p : k[X][X]) :
    lineChartRestriction k (triangleChartApp k 0 p) = lineChartApp k 0 p := by
  have hcomp : lineι k ≫ triangleι k = (lineIdeal k).subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι _
  have hh : (triangleι k).app (planeOpen k 2).1 ≫
      (lineι k).appLE (triangleChart k 0) (lineChart k 0).1 (lineChart_to_triangle k) =
        (lineIdeal k).subschemeι.app (planeOpen k 2).1 := by
    have h : (lineChart k 0).1 ≤ (lineι k ≫ triangleι k) ⁻¹ᵁ (planeOpen k 2).1 :=
      lineChart_to_triangle k
    have he : (lineι k ≫ triangleι k).appLE (planeOpen k 2).1 (lineChart k 0).1 h =
        (lineIdeal k).subschemeι.app (planeOpen k 2).1 :=
      appLE_eq_app_of_eq hcomp (planeOpen k 2).1 h
    exact (Scheme.Hom.comp_appLE (lineι k) (triangleι k) (planeOpen k 2).1
      (lineChart k 0).1 (lineChart_to_triangle k)).symm.trans he
  exact congrArg (fun g : Γ(plane k, (planeOpen k 2).1) ⟶ Γ(line k, (lineChart k 0).1) =>
    g ((planeOpenRingEquiv k 2).symm ((formPolyEquiv k 0).symm p))) hh

private theorem tangentEv_fst :
    (TrivSqZeroExt.fstHom k k (k × k)).toRingHom.comp (tangentEv k) =
      (Polynomial.evalRingHom (0 : k)).comp (Polynomial.evalRingHom (0 : k[X])) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro a
      simp [tangentEv]
    · simp [tangentEv]
  · simp [tangentEv]

private theorem nodeTangent_fst :
    (TrivSqZeroExt.fstHom k k (k × k)).toRingHom.comp (nodeTangent k) =
      (linePointEval k 0).comp (lineChartRestriction k) := by
  apply RingHom.ext
  intro a
  obtain ⟨p, rfl⟩ := formRingApp_surjective k 3 (triangleForm k) (triangleForm_homogeneous k) 0 a
  change (TrivSqZeroExt.fstHom k k (k × k)) (nodeTangent k (triangleChartApp k 0 p)) =
    linePointEval k 0 (lineChartRestriction k (triangleChartApp k 0 p))
  rw [nodeTangent_app, lineChartRestriction_app]
  have h := RingHom.congr_fun (tangentEv_fst k) p
  change _ = (Polynomial.evalRingHom (0 : k)) (p.eval 0) at h
  change _ = (Polynomial.evalRingHom (0 : k)) (lineChartIso k 0 (lineChartApp k 0 p))
  rwa [lineChartIso_app]

private theorem triangle_node :
    ∃ x x₁ : SmoothClosedPoint (lineMap k), lineι k x.1 ≠ lineι k x₁.1 ∧
      ∃ (U : (triangle k).affineOpens) (hx : lineι k x.1 ∈ U.1)
        (f : Γ(triangle k, U.1) →+* TrivSqZeroExt k (k × k)),
        RingHom.ker ((TrivSqZeroExt.fstHom k k (k × k)).toRingHom.comp f) =
          (U.2.primeIdealOf ⟨lineι k x.1, hx⟩).asIdeal ∧
        (∃ a, f a = TrivSqZeroExt.inr (1, 0)) ∧
        (∃ b, f b = TrivSqZeroExt.inr (0, 1)) := by
  let U : (triangle k).affineOpens := formChart k 3 (triangleForm k) (triangleForm_homogeneous k) 2
  let x : SmoothClosedPoint (lineMap k) := ⟨linePoint k 0, linePoint_closed k 0, linePoint_smooth k 0⟩
  let x₁ : SmoothClosedPoint (lineMap k) := ⟨linePoint k 1, linePoint_closed k 1, linePoint_smooth k 1⟩
  have hx := lineChart_to_triangle k (linePoint_mem k 0)
  have hne : lineι k x.1 ≠ lineι k x₁.1 := fun h =>
    linePoint_ne k ((lineι k).isClosedEmbedding.injective h)
  have hg := nodeTangent_generators k
  refine ⟨x, x₁, hne, U, hx, nodeTangent k, ?_,
    ⟨triangleChartApp k 0 (Polynomial.C Polynomial.X), hg.1⟩,
    ⟨triangleChartApp k 0 Polynomial.X, hg.2⟩⟩
  have hp := IsAffineOpen.comap_primeIdealOf_appLE U.1 U.2 (lineChart k 0).1
    (lineChart k 0).2 (lineChart_to_triangle k) (linePoint_mem k 0)
  rw [linePoint_prime] at hp
  change RingHom.ker ((TrivSqZeroExt.fstHom k k (k × k)).toRingHom.comp (nodeTangent k)) =
    (U.2.primeIdealOf ⟨lineι k (linePoint k 0), hx⟩).asIdeal
  have he : RingHom.ker ((linePointEval k 0).comp (lineChartRestriction k)) =
      (PrimeSpectrum.comap (lineChartRestriction k) (linePointPrime k 0)).asIdeal := by
    ext a
    change linePointEval k 0 (lineChartRestriction k a) = 0 ↔
      linePointEval k 0 (lineChartRestriction k a) ∈ IsLocalRing.maximalIdeal k
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  exact (congrArg RingHom.ker (nodeTangent_fst k)).trans
    (he.trans (congrArg PrimeSpectrum.asIdeal hp))

end OMA

open CategoryTheory AlgebraicGeometry OMA.S_mo_108076

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_108076.main) := by
  intro h
  let K := ULift ℚ
  letI : CharZero K := ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h)⟩
  let k := AlgebraicClosure K
  letI : Smooth (projectiveSpaceMap k 2) := OMA.plane_smooth k
  obtain ⟨hReduced, hComponent, hMultiplicity⟩ := OMA.triangle_component k
  obtain ⟨x, x₁, hne, U, hx, f, hf, ha, hb⟩ := OMA.triangle_node k
  have hProjective : IsProjectiveOver (projectiveSpaceMap k 2) :=
    ⟨2, 𝟙 _, inferInstance, Category.id_comp _⟩
  obtain ⟨a, hassign⟩ := h (projectiveSpaceMap k 2) (OMA.triangleι k) (OMA.lineι k)
    hProjective (OMA.plane_surface k) (OMA.triangle_cartier k) hReduced inferInstance
    hComponent hMultiplicity (OMA.triangle_HOne k) x₁
  obtain ⟨L, _, hL⟩ := hassign x
  exact hL.elim (fun hEq => hne hEq.1) (fun hCartier =>
    OMA.not_cartier_of_tangents U.2 hx f hf ha hb hCartier.2.1)
