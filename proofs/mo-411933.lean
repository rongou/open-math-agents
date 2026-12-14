import OMAStatements.S_mo_411933

/- Crux. For every g : ℕ, let π_g be the projection to Spec ℂ[t] from
 the scheme obtained by gluing two copies of Spec ℂ[t,x,y]/(y² - t² (x^(2*g+1) + x))
 via (u,v) = (x⁻¹,x^(-(g+1)) y) on x invertible. Let Z_g be the pullback of π_g
 along the point t = 0, and p_g its projection to Spec ℂ. There exists an isomorphism
 e_g : Z_g.nilradical.subscheme ≅ projectiveSpace 1 such that
 e_g.hom ≫ projectiveSpaceToComplex 1 = Z_g.nilradical.subschemeι ≫ p_g. -/

namespace OMA

open Finsupp

private def missingExponents (g : ℕ) : Set ℤ :=
  {k | -(g : ℤ) ≤ k ∧ k < 0}

private def missingExponentsEquiv (g : ℕ) : Fin g ≃ missingExponents g where
  toFun i := ⟨-(i.val : ℤ) - 1, by
    have hi := i.isLt
    change -(g : ℤ) ≤ -(i.val : ℤ) - 1 ∧ -(i.val : ℤ) - 1 < 0
    omega⟩
  invFun k := ⟨(-k.val - 1).toNat, by
    have hk := k.property
    change -(g : ℤ) ≤ k.val ∧ k.val < 0 at hk
    omega⟩
  left_inv i := by
    apply Fin.ext
    change (-( -(i.val : ℤ) - 1) - 1).toNat = i.val
    omega
  right_inv k := by
    apply Subtype.ext
    have hk := k.property
    change -(g : ℤ) ≤ k.val ∧ k.val < 0 at hk
    change -(((-k.val - 1).toNat : ℕ) : ℤ) - 1 = k.val
    omega

private theorem cechTwist {K : Type*} [Field K] (g : ℕ) :
    let P := LinearMap.range (lmapDomain K K (fun j : ℕ => (j : ℤ)))
    let Q := LinearMap.range (lmapDomain K K (fun j : ℕ => -(j : ℤ) - g - 1))
    Nonempty (((ℤ →₀ K) ⧸ (P ⊔ Q)) ≃ₗ[K] (Fin g → K)) := by
  classical
  have range_eq (f : ℕ → ℤ) :
      LinearMap.range (lmapDomain K K f) = Finsupp.supported K K (Set.range f) := by
    rw [← Submodule.map_top, ← Finsupp.supported_univ,
      Finsupp.lmapDomain_supported, Set.image_univ]
  have he : Set.range (fun j : ℕ => (j : ℤ)) ∪
      Set.range (fun j : ℕ => -(j : ℤ) - g - 1) = (missingExponents g)ᶜ := by
    ext k
    change ((∃ j : ℕ, (j : ℤ) = k) ∨ (∃ j : ℕ, -(j : ℤ) - g - 1 = k)) ↔
      ¬ (-(g : ℤ) ≤ k ∧ k < 0)
    constructor
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> omega
    · intro hk
      by_cases h : 0 ≤ k
      · exact Or.inl ⟨k.toNat, by omega⟩
      · exact Or.inr ⟨(-k - g - 1).toNat, by omega⟩
  dsimp only
  rw [range_eq, range_eq, ← Finsupp.supported_union, he]
  refine ⟨(Submodule.quotientEquivOfIsCompl _ _ ?_).trans
    ((Finsupp.supportedEquivFinsupp (missingExponents g)).trans
      ((Finsupp.domLCongr (missingExponentsEquiv g).symm).trans
        (Finsupp.linearEquivFunOnFinite K K (Fin g))))⟩
  constructor
  · exact Finsupp.disjoint_supported_supported disjoint_compl_left
  · exact Finsupp.codisjoint_supported_supported
      ((isCompl_compl : IsCompl (missingExponents g) (missingExponents g)ᶜ).symm.codisjoint)

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933

private noncomputable abbrev familyBase : Scheme.{0} :=
  Spec (CommRingCat.of (Polynomial ℂ))

private noncomputable abbrev familyBaseMap : familyBase ⟶ complexPoint :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

private noncomputable abbrev zeroSection : complexPoint ⟶ familyBase :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

private theorem zeroSection_comp : zeroSection ≫ familyBaseMap = 𝟙 complexPoint := by
  change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℂ))) ≫
    Spec.map (CommRingCat.ofHom Polynomial.C) = 𝟙 (Spec (CommRingCat.of ℂ))
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext z
  exact Polynomial.eval_C

private theorem familyBase_dense :
    Dense ((PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℂ)) :
      Set (PrimeSpectrum (Polynomial ℂ))) := by
  apply (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℂ)).isOpen.dense
  exact ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa using Polynomial.X_ne_zero⟩

private theorem projectiveOver_pullback {X B T : Scheme.{0}} {π : X ⟶ B}
    {b : B ⟶ complexPoint} (h : ProjectiveOver π b) (f : T ⟶ B) :
    ProjectiveOver (pullback.snd π f) (f ≫ b) := by
  obtain ⟨n, i, hi, eq⟩ := h
  let q := projectiveSpaceToComplex n
  let p := pullback.fst b q
  have hp : IsPullback (pullback.snd b q) p q b :=
    (IsPullback.of_hasPullback b q).flip
  have hr := ((IsPullback.of_hasPullback (f ≫ b) q).flip).of_right' hp
  have hs : IsPullback (pullback.snd π f) (pullback.fst π f) f (i ≫ p) := by
    rw [show i ≫ p = π from eq]
    exact (IsPullback.of_hasPullback π f).flip
  let ht := hs.of_right' hr.flip
  refine ⟨n, _, MorphismProperty.of_isPullback (P := @IsClosedImmersion) ht.flip hi, ?_⟩
  exact hr.flip.lift_fst _ _ _

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory
open Polynomial

private noncomputable def branch {R : Type*} [CommRing R] (g : ℕ) : Polynomial R :=
  X ^ (2 * g + 1) + X

private noncomputable def doubleCoverEquation {R : Type*} [CommRing R] (g : ℕ) (a : R) :
    Polynomial (Polynomial R) :=
  X ^ 2 - C (C a * branch g)

private abbrev doubleCoverChart {R : Type*} [CommRing R] (g : ℕ) (a : R) :=
  AdjoinRoot (doubleCoverEquation g a)

private theorem doubleCoverEquation_monic {R : Type*} [CommRing R] (g : ℕ) (a : R) :
    (doubleCoverEquation g a).Monic :=
  monic_X_pow_sub_C _ (by decide)

private theorem doubleCoverChart_flat {R : Type} [CommRing R] (g : ℕ) (a : R) :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap R (doubleCoverChart g a)))) := by
  rw [Flat.SpecMap_iff]
  rw [CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  letI : Module.Free (Polynomial R) (doubleCoverChart g a) :=
    (doubleCoverEquation_monic g a).free_adjoinRoot
  exact Module.Flat.trans R (Polynomial R) (doubleCoverChart g a)

private theorem doubleCoverEquation_irreducible {K : Type*} [Field K] [CharZero K]
    (g : ℕ) {a : K} (ha : a ≠ 0) : Irreducible (doubleCoverEquation g a) := by
  let P : Ideal (Polynomial K) := Ideal.span {X}
  have hp : P.IsPrime := (Ideal.span_singleton_prime X_ne_zero).2 irreducible_X.prime
  have hm := doubleCoverEquation_monic g a
  have hd : (doubleCoverEquation g a).natDegree = 2 := natDegree_X_pow_sub_C
  refine Polynomial.IsEisensteinAt.irreducible ?_ hp hm.isPrimitive (by rw [hd]; decide)
  refine ⟨by rw [hm.leadingCoeff]; exact P.ne_top_iff_one.mp hp.ne_top, ?_, ?_⟩
  · intro j hj
    rw [hd] at hj
    interval_cases j
    · change ((X ^ 2 - C (C a * branch g) : Polynomial (Polynomial K)).coeff 0) ∈ P
      rw [coeff_sub, coeff_X_pow, if_neg (by decide), coeff_C_zero, zero_sub, show
        P = Ideal.span {X} from rfl, Ideal.mem_span_singleton, X_dvd_iff, coeff_neg,
        coeff_C_mul, branch, coeff_add, coeff_X_pow, coeff_X_zero]
      simp
    · change ((X ^ 2 - C (C a * branch g) : Polynomial (Polynomial K)).coeff 1) ∈ P
      simp [coeff_X_pow]
  · change ((X ^ 2 - C (C a * branch g) : Polynomial (Polynomial K)).coeff 0) ∉ P ^ 2
    rw [show P = Ideal.span {X} from rfl, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro h
    have hc := h 1 (by decide)
    simp only [coeff_sub, coeff_X_pow, show ¬ (0 : ℕ) = 2 by decide, if_false,
      coeff_C_zero, zero_sub, coeff_neg, coeff_C_mul, branch, coeff_add, coeff_X_one] at hc
    by_cases hg : g = 0
    · subst g
      simp only [Nat.mul_zero, Nat.zero_add, if_true, ← two_mul] at hc
      exact (mul_ne_zero (neg_ne_zero.mpr ha) (by norm_num : (2 : K) ≠ 0)) (by simpa using hc)
    · have hn : ¬ (1 : ℕ) = 2 * g + 1 := by omega
      simp [hn, hg, ha] at hc

private theorem doubleCoverChart_isDomain {K : Type*} [Field K] [CharZero K]
    (g : ℕ) {a : K} (ha : a ≠ 0) : IsDomain (doubleCoverChart g a) :=
  AdjoinRoot.isDomain_of_prime (doubleCoverEquation_irreducible g ha).prime

open CategoryTheory.Limits
open scoped LaurentPolynomial

private noncomputable abbrev adjoinRootMap {R S : Type} [CommRing R] [CommRing S]
    (i : R →+* S) (p : Polynomial R) :
    AdjoinRoot p →+* AdjoinRoot (p.map i) :=
  AdjoinRoot.map i p (p.map i) dvd_rfl

private theorem adjoinRoot_isPushout {R S : Type} [CommRing R] [CommRing S]
    (i : R →+* S) (p : Polynomial R) :
    IsPushout (CommRingCat.ofHom i) (CommRingCat.ofHom (AdjoinRoot.of p))
      (CommRingCat.ofHom (AdjoinRoot.of (p.map i))) (CommRingCat.ofHom (adjoinRootMap i p)) := by
  have hw : CommRingCat.ofHom i ≫ CommRingCat.ofHom (AdjoinRoot.of (p.map i)) =
      CommRingCat.ofHom (AdjoinRoot.of p) ≫ CommRingCat.ofHom (adjoinRootMap i p) := by
    ext x
    exact (AdjoinRoot.map_of i p (p.map i) dvd_rfl x).symm
  refine ⟨⟨hw⟩, ⟨?_⟩⟩
  have hroot (s : PushoutCocone (CommRingCat.ofHom i) (CommRingCat.ofHom (AdjoinRoot.of p))) :
      (p.map i).eval₂ s.inl.hom (s.inr.hom (AdjoinRoot.root p)) = 0 := by
    rw [Polynomial.eval₂_map, show s.inl.hom.comp i = s.inr.hom.comp (AdjoinRoot.of p)
      from congrArg CommRingCat.Hom.hom s.condition, ← Polynomial.hom_eval₂,
      AdjoinRoot.eval₂_root, map_zero]
  let desc (s : PushoutCocone (CommRingCat.ofHom i) (CommRingCat.ofHom (AdjoinRoot.of p))) :
      CommRingCat.of (AdjoinRoot (p.map i)) ⟶ s.pt :=
    CommRingCat.ofHom (AdjoinRoot.lift s.inl.hom (s.inr.hom (AdjoinRoot.root p)) (hroot s))
  refine PushoutCocone.IsColimit.mk hw desc ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    exact AdjoinRoot.lift_comp_of (hroot s)
  · intro s
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · ext x
      simpa [desc, AdjoinRoot.lift_of] using DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom s.condition) x
    · simp [desc, AdjoinRoot.lift_root]
  · intro s m h₁ h₂
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · rw [show m.hom.comp (AdjoinRoot.of _) = s.inl.hom from congrArg CommRingCat.Hom.hom h₁]
      exact (AdjoinRoot.lift_comp_of (hroot s)).symm
    · simpa [desc, AdjoinRoot.lift_root] using DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom h₂) (AdjoinRoot.root p)

private theorem adjoinRoot_isLocalizationAway {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] (x : R) [IsLocalization.Away x S] (p : Polynomial R) :
    letI : Algebra (AdjoinRoot p) (AdjoinRoot (p.map (algebraMap R S))) :=
      (adjoinRootMap (algebraMap R S) p).toAlgebra
    IsLocalization.Away (AdjoinRoot.of p x) (AdjoinRoot (p.map (algebraMap R S))) := by
  let i := algebraMap R S
  let q := p.map i
  let f := adjoinRootMap i p
  letI : Algebra (AdjoinRoot p) (AdjoinRoot q) := f.toAlgebra
  letI : IsScalarTower R S (AdjoinRoot q) := inferInstance
  letI : IsScalarTower R (AdjoinRoot p) (AdjoinRoot q) :=
    IsScalarTower.of_algebraMap_eq fun z => (AdjoinRoot.map_of i p q dvd_rfl z).symm
  have hp : Algebra.IsPushout R S (AdjoinRoot p) (AdjoinRoot q) :=
    CommRingCat.isPushout_iff_isPushout.mp (adjoinRoot_isPushout i p)
  have h := (Algebra.isLocalization_iff_isPushout (Submonoid.powers x) S).mpr hp.symm
  change IsLocalization (Submonoid.powers (AdjoinRoot.of p x)) (AdjoinRoot q)
  simpa only [Algebra.algebraMapSubmonoid, Submonoid.map_powers, AdjoinRoot.algebraMap_eq] using h

private noncomputable def overlapEquation {R : Type*} [CommRing R] (g : ℕ) (a : R) :
    Polynomial (LaurentPolynomial R) :=
  (doubleCoverEquation g a).map Polynomial.toLaurent

private abbrev doubleCoverOverlap {R : Type*} [CommRing R] (g : ℕ) (a : R) :=
  AdjoinRoot (overlapEquation g a)

private noncomputable abbrev overlapMap {R : Type*} [CommRing R] (g : ℕ) (a : R) :
    doubleCoverChart g a →+* doubleCoverOverlap g a :=
  AdjoinRoot.map Polynomial.toLaurent (doubleCoverEquation g a) (overlapEquation g a) (by
    unfold overlapEquation
    exact dvd_rfl)

private noncomputable abbrev overlapBranch {R : Type*} [CommRing R] (g : ℕ) (a : R) :
    LaurentPolynomial R :=
  LaurentPolynomial.C a * (LaurentPolynomial.T (2 * (g : ℤ) + 1) + LaurentPolynomial.T 1)

private theorem overlapEquation_form {R : Type*} [CommRing R] (g : ℕ) (a : R) :
    overlapEquation g a = X ^ 2 - C (overlapBranch g a) := by
  unfold overlapEquation doubleCoverEquation
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 2
  simp only [overlapBranch, branch, map_mul, map_add, toLaurent_X_pow, toLaurent_C,
    toLaurent_X, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]

private theorem overlapRoot_sq {R : Type*} [CommRing R] (g : ℕ) (a : R) :
    AdjoinRoot.root (overlapEquation g a) ^ 2 =
      AdjoinRoot.of (overlapEquation g a) (overlapBranch g a) := by
  have h := AdjoinRoot.eval₂_root (overlapEquation g a)
  conv at h => lhs; arg 3; rw [overlapEquation_form]
  simpa only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] using h

private theorem overlapBranch_invert {R : Type*} [CommRing R] (g : ℕ) (a : R) :
    LaurentPolynomial.T (-(g : ℤ) - 1) ^ 2 * overlapBranch g a =
      LaurentPolynomial.invert (overlapBranch g a) := by
  simp only [overlapBranch, map_mul, map_add, LaurentPolynomial.invert_T,
    LaurentPolynomial.invert_C]
  rw [mul_left_comm, LaurentPolynomial.T_pow, mul_add, ← LaurentPolynomial.T_add,
    ← LaurentPolynomial.T_add]
  push_cast
  rw [show (2 : ℤ) * (-(g : ℤ) - 1) + (2 * (g : ℤ) + 1) = -1 by omega,
    show (2 : ℤ) * (-(g : ℤ) - 1) + 1 = -(2 * (g : ℤ) + 1) by omega, add_comm]

private noncomputable def overlapInvert {R : Type*} [CommRing R] (g : ℕ) (a : R) :
    doubleCoverOverlap g a →+* doubleCoverOverlap g a :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (overlapEquation g a)).comp LaurentPolynomial.invert.toRingHom)
    (AdjoinRoot.of (overlapEquation g a) (LaurentPolynomial.T (-(g : ℤ) - 1)) *
      AdjoinRoot.root (overlapEquation g a)) (by
    conv => lhs; arg 3; rw [overlapEquation_form]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero, mul_pow,
      overlapRoot_sq, ← map_pow, ← map_mul, overlapBranch_invert]
    rfl)

private theorem overlapInvert_of {R : Type*} [CommRing R] (g : ℕ) (a : R)
    (z : LaurentPolynomial R) :
    overlapInvert g a (AdjoinRoot.of (overlapEquation g a) z) =
      AdjoinRoot.of (overlapEquation g a) (LaurentPolynomial.invert z) :=
  by simp [overlapInvert]

private theorem overlapInvert_root {R : Type*} [CommRing R] (g : ℕ) (a : R) :
    overlapInvert g a (AdjoinRoot.root (overlapEquation g a)) =
      AdjoinRoot.of (overlapEquation g a) (LaurentPolynomial.T (-(g : ℤ) - 1)) *
        AdjoinRoot.root (overlapEquation g a) :=
  by simp [overlapInvert]

private theorem overlapInvert_involution {R : Type*} [CommRing R] (g : ℕ) (a : R) :
    (overlapInvert g a).comp (overlapInvert g a) = RingHom.id (doubleCoverOverlap g a) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro z
    change overlapInvert g a (overlapInvert g a (AdjoinRoot.of (overlapEquation g a) z)) = _
    rw [overlapInvert_of, overlapInvert_of, LaurentPolynomial.involutive_invert z]
    rfl
  · change overlapInvert g a (overlapInvert g a (AdjoinRoot.root (overlapEquation g a))) = _
    rw [overlapInvert_root, map_mul, overlapInvert_of, LaurentPolynomial.invert_T,
      overlapInvert_root, ← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add,
      neg_add_cancel, LaurentPolynomial.T_zero, map_one, one_mul, RingHom.id_apply]

private noncomputable def overlapInvertEquiv {R : Type*} [CommRing R] (g : ℕ) (a : R) :
    doubleCoverOverlap g a ≃+* doubleCoverOverlap g a where
  __ := overlapInvert g a
  invFun := overlapInvert g a
  left_inv z := DFunLike.congr_fun (overlapInvert_involution g a) z
  right_inv z := DFunLike.congr_fun (overlapInvert_involution g a) z

private theorem overlapMap_isOpenImmersion {R : Type} [CommRing R] (g : ℕ) (a : R) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (overlapMap g a))) := by
  letI : Algebra (doubleCoverChart g a) (doubleCoverOverlap g a) := (overlapMap g a).toAlgebra
  letI : IsLocalization.Away (AdjoinRoot.of (doubleCoverEquation g a) X)
      (doubleCoverOverlap g a) :=
    adjoinRoot_isLocalizationAway (S := LaurentPolynomial R) X (doubleCoverEquation g a)
  exact IsOpenImmersion.of_isLocalization (AdjoinRoot.of (doubleCoverEquation g a) X)

private noncomputable def coverMap {R : Type} [CommRing R] (g : ℕ) (a : R) (i : Bool) :
    Spec (CommRingCat.of (doubleCoverOverlap g a)) ⟶ Spec (CommRingCat.of (doubleCoverChart g a)) :=
  if i then Spec.map (CommRingCat.ofHom ((overlapInvert g a).comp (overlapMap g a)))
  else Spec.map (CommRingCat.ofHom (overlapMap g a))

private instance coverMap_isOpenImmersion {R : Type} [CommRing R] (g : ℕ) (a : R) (i : Bool) :
    IsOpenImmersion (coverMap g a i) := by
  letI := overlapMap_isOpenImmersion g a
  cases i
  · exact overlapMap_isOpenImmersion g a
  · change IsOpenImmersion (Spec.map ((CommRingCat.ofHom (overlapMap g a)) ≫
      (overlapInvertEquiv g a).toCommRingCatIso.hom))
    rw [Spec.map_comp]
    infer_instance

private noncomputable abbrev doubleCoverDiagram {R : Type} [CommRing R] (g : ℕ) (a : R) :=
  WidePushoutShape.wideSpan _ (fun _ : Bool => Spec (CommRingCat.of (doubleCoverChart g a)))
    (coverMap g a)

private instance doubleCoverDiagram_open {R : Type} [CommRing R] (g : ℕ) (a : R)
    {i j : WidePushoutShape Bool} (f : i ⟶ j) :
    IsOpenImmersion ((doubleCoverDiagram g a).map f) := by
  change WidePushoutShape.Hom i j at f
  cases f
  · exact inferInstanceAs (IsOpenImmersion (𝟙 _))
  · exact inferInstanceAs (IsOpenImmersion (coverMap g a _))

private noncomputable abbrev doubleCover {R : Type} [CommRing R] (g : ℕ) (a : R) : Scheme :=
  colimit (doubleCoverDiagram g a)

private noncomputable abbrev chartProjection {R : Type} [CommRing R] (g : ℕ) (a : R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (doubleCoverChart g a)))

private noncomputable abbrev overlapProjection {R : Type} [CommRing R] (g : ℕ) (a : R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (doubleCoverOverlap g a)))

private theorem coverMap_projection {R : Type} [CommRing R] (g : ℕ) (a : R) (i : Bool) :
    coverMap g a i ≫ chartProjection g a = overlapProjection g a := by
  cases i <;> unfold coverMap <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    rw [← Spec.map_comp] <;> congr 1 <;> apply CommRingCat.hom_ext <;> ext c
  · change overlapMap g a (AdjoinRoot.of (doubleCoverEquation g a) (C c)) =
      AdjoinRoot.of (overlapEquation g a) (LaurentPolynomial.C c)
    rw [AdjoinRoot.map_of, toLaurent_C]
  · change overlapInvert g a (overlapMap g a (AdjoinRoot.of (doubleCoverEquation g a) (C c))) =
      AdjoinRoot.of (overlapEquation g a) (LaurentPolynomial.C c)
    rw [AdjoinRoot.map_of, toLaurent_C, overlapInvert_of, LaurentPolynomial.invert_C]

private noncomputable def doubleCoverProjection {R : Type} [CommRing R] (g : ℕ) (a : R) :
    doubleCover g a ⟶ Spec (CommRingCat.of R) :=
  colimit.desc _ (WidePushoutShape.mkCocone (overlapProjection g a)
    (fun _ => chartProjection g a) (coverMap_projection g a))

private theorem doubleCoverProjection_ι {R : Type} [CommRing R] (g : ℕ) (a : R)
    (i : WidePushoutShape Bool) :
    colimit.ι (doubleCoverDiagram g a) i ≫ doubleCoverProjection g a =
      (WidePushoutShape.mkCocone (overlapProjection g a)
        (fun _ => chartProjection g a) (coverMap_projection g a)).ι.app i :=
  colimit.ι_desc _ i

private theorem doubleCoverProjection_flat {R : Type} [CommRing R] (g : ℕ) (a : R) :
    Flat (doubleCoverProjection g a) := by
  let 𝒰 := Scheme.IsLocallyDirected.openCover (doubleCoverDiagram g a)
  letI (i : 𝒰.I₀) : IsAffine (𝒰.X i) := by
    change Option Bool at i
    cases i
    · exact inferInstanceAs (IsAffine (Spec (CommRingCat.of (doubleCoverOverlap g a))))
    · exact inferInstanceAs (IsAffine (Spec (CommRingCat.of (doubleCoverChart g a))))
  apply HasRingHomProperty.of_source_openCover (P := @AlgebraicGeometry.Flat.{0})
    (Q := RingHom.Flat) 𝒰
  intro i
  have h (i : 𝒰.I₀) : Flat (𝒰.f i ≫ doubleCoverProjection g a) := by
    have e := Scheme.IsLocallyDirected.openCover_f (doubleCoverDiagram g a) i
    change 𝒰.f i = colimit.ι (doubleCoverDiagram g a) i at e
    have he := (congrArg (fun f => f ≫ doubleCoverProjection g a) e).trans
      (doubleCoverProjection_ι g a i)
    apply (congrArg (fun f => Flat f) he).mpr
    change Option Bool at i
    cases i with
    | none =>
      change Flat (overlapProjection g a)
      rw [← coverMap_projection g a false]
      letI : Flat (chartProjection g a) := doubleCoverChart_flat g a
      infer_instance
    | some i => exact doubleCoverChart_flat g a
  exact HasRingHomProperty.appTop (Q := RingHom.Flat) @AlgebraicGeometry.Flat _ (h i)

private theorem doubleCoverEquation_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) :
    (doubleCoverEquation g a).map (Polynomial.mapRingHom f) =
      doubleCoverEquation g (f a) := by
  unfold doubleCoverEquation
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 2
  change Polynomial.map f (C a * branch g) = _
  simp [branch]

private noncomputable abbrev doubleCoverChartMap {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) :
    doubleCoverChart g a →+* doubleCoverChart g (f a) :=
  AdjoinRoot.map (Polynomial.mapRingHom f) (doubleCoverEquation g a)
    (doubleCoverEquation g (f a)) (dvd_of_eq (doubleCoverEquation_map f g a).symm)

private theorem doubleCoverChart_isPullback {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) :
    IsPullback (chartProjection g (f a))
      (Spec.map (CommRingCat.ofHom (doubleCoverChartMap f g a)))
      (Spec.map (CommRingCat.ofHom f)) (chartProjection g a) := by
  algebraize [f, Polynomial.mapRingHom f]
  have h₁ : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (C : R →+* Polynomial R))
      (CommRingCat.ofHom (C : S →+* Polynomial S))
      (CommRingCat.ofHom (Polynomial.mapRingHom f)) :=
    CommRingCat.isPushout_of_isPushout R S (Polynomial R) (Polynomial S)
  have H (q : Polynomial (Polynomial S))
      (hq : (doubleCoverEquation g a).map (Polynomial.mapRingHom f) = q) :
      IsPushout (CommRingCat.ofHom (Polynomial.mapRingHom f))
        (CommRingCat.ofHom (AdjoinRoot.of (doubleCoverEquation g a)))
        (CommRingCat.ofHom (AdjoinRoot.of q))
        (CommRingCat.ofHom (AdjoinRoot.map (Polynomial.mapRingHom f)
          (doubleCoverEquation g a) q (dvd_of_eq hq.symm))) := by
    subst q
    exact adjoinRoot_isPushout _ _
  have h := h₁.paste_vert (H _ (doubleCoverEquation_map f g a))
  exact isPullback_SpecMap_of_isPushout _ _ _ _ h


private abbrev doubleLineRing (R : Type*) [CommRing R] :=
  AdjoinRoot (X ^ 2 : Polynomial (Polynomial R))

private noncomputable def doubleLineReduction {R : Type*} [CommRing R] :
    doubleLineRing R →+* Polynomial R :=
  AdjoinRoot.lift (RingHom.id _) 0 (by simp)

private theorem doubleLineReduction_surjective {R : Type*} [CommRing R] :
    Function.Surjective (doubleLineReduction (R := R)) := by
  intro r
  refine ⟨AdjoinRoot.of _ r, ?_⟩
  simp [doubleLineReduction]

private theorem doubleLineReduction_kernel {R : Type*} [CommRing R] [IsDomain R] :
    RingHom.ker (doubleLineReduction (R := R)) = nilradical (doubleLineRing R) := by
  ext r
  rw [RingHom.mem_ker, mem_nilradical]
  constructor
  · intro hr
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
    have hcoeff : p.coeff 0 = 0 := by simpa [doubleLineReduction] using hr
    obtain ⟨q, eq⟩ := X_dvd_iff.mpr hcoeff
    refine ⟨2, ?_⟩
    rw [← map_pow, AdjoinRoot.mk_eq_zero, eq, mul_pow]
    exact dvd_mul_right _ _
  · intro hr
    exact isNilpotent_iff_eq_zero.mp (hr.map (doubleLineReduction (R := R)))

private noncomputable def doubleLineReductionIso {R : Type*} [CommRing R] [IsDomain R] :
    (doubleLineRing R ⧸ nilradical (doubleLineRing R)) ≃+* Polynomial R :=
  (Ideal.quotEquivOfEq doubleLineReduction_kernel.symm).trans
    (RingHom.quotientKerEquivOfSurjective doubleLineReduction_surjective)


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

section

variable {σ R S : Type} [CommRing R] [CommRing S]

noncomputable local instance : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra

private noncomputable def projectiveChartEval (c : R →+* S) (z : σ → S)
    {f : MvPolynomial σ R} (h : IsUnit (MvPolynomial.eval₂Hom c z f)) :
    Away (MvPolynomial.homogeneousSubmodule σ R) f →+* S :=
  (IsLocalization.Away.lift f h).comp (algebraMap _ (Localization.Away f))

private theorem projectiveChartEval_fraction (c : R →+* S) (z : σ → S)
    {f : MvPolynomial σ R} (h : IsUnit (MvPolynomial.eval₂Hom c z f))
    {d : ℕ} (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R d)
    (n : ℕ) (p : MvPolynomial σ R) (hp : p ∈ MvPolynomial.homogeneousSubmodule σ R (n • d))
    (v : S) :
    projectiveChartEval c z h (Away.mk _ hf n p hp) = v ↔
      MvPolynomial.eval₂Hom c z p = MvPolynomial.eval₂Hom c z f ^ n * v := by
  simp only [projectiveChartEval, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec,
    map_pow]

private theorem evaluations_scale (c : R →+* S) (z : σ → S) (u : S)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    MvPolynomial.eval₂Hom c (fun i => u * z i) p =
      u ^ d * MvPolynomial.eval₂Hom c z p := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq, mul_add]
  | monomial a r ha =>
    classical
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, mul_pow, Finsupp.prod,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i ∈ a.support, a i = d := by
      simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using ha
    rw [hsum, mul_left_comm]

private theorem projectiveChartEval_natural {T : Type} [CommRing T]
    (c : R →+* S) (z : σ → S) (k : S →+* T) {f : MvPolynomial σ R}
    (h : IsUnit (MvPolynomial.eval₂Hom c z f)) {d : ℕ}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R d) :
    k.comp (projectiveChartEval c z h) =
      projectiveChartEval (k.comp c) (k ∘ z) (f := f) (by
        simpa [MvPolynomial.eval₂_comp_left] using h.map k) := by
  apply RingHom.ext
  intro x
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ hf x
  symm
  apply (projectiveChartEval_fraction _ _ _ hf n p hp _).mpr
  have e := (projectiveChartEval_fraction c z h hf n p hp _).mp rfl
  simpa only [map_mul, map_pow, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left,
    RingHom.comp_apply] using congrArg k e

private theorem projectiveChartEval_scale (c : R →+* S) (z : σ → S) (u : S)
    {f : MvPolynomial σ R} {d : ℕ} (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R d)
    (h : IsUnit (MvPolynomial.eval₂Hom c z f))
    (h' : IsUnit (MvPolynomial.eval₂Hom c (fun i => u * z i) f)) :
    projectiveChartEval c z h = projectiveChartEval c (fun i => u * z i) h' := by
  apply RingHom.ext
  intro x
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ hf x
  symm
  apply (projectiveChartEval_fraction _ _ _ hf n p hp _).mpr
  rw [evaluations_scale c z u hp, evaluations_scale c z u hf, mul_pow, ← pow_mul,
    Nat.mul_comm d n, mul_assoc]
  congr 1
  exact (projectiveChartEval_fraction c z h hf n p hp _).mp rfl

private theorem projectiveChartEval_awayMap (c : R →+* S) (z : σ → S)
    {f g : MvPolynomial σ R} {d e : ℕ}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R d)
    (hg : g ∈ MvPolynomial.homogeneousSubmodule σ R e)
    (h : IsUnit (MvPolynomial.eval₂Hom c z f)) (k : IsUnit (MvPolynomial.eval₂Hom c z g)) :
    (projectiveChartEval c z (f := f * g) (by rw [map_mul]; exact h.mul k)).comp
      (awayMap (MvPolynomial.homogeneousSubmodule σ R) hg rfl) = projectiveChartEval c z h := by
  apply RingHom.ext
  intro x
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ hf x
  rw [RingHom.comp_apply, awayMap_mk]
  apply (projectiveChartEval_fraction _ _ _ (SetLike.mul_mem_graded hf hg) _ _ _ _).mpr
  have eq := (projectiveChartEval_fraction c z h hf n p hp _).mp rfl
  rw [map_mul, map_pow, map_mul, mul_pow, eq]
  ring

private noncomputable def projectiveMapOnChart (c : R →+* S) (z : σ → S)
    {f : MvPolynomial σ R} {d : ℕ}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R d) (hd : 0 < d)
    (h : IsUnit (MvPolynomial.eval₂Hom c z f)) :
    Spec (CommRingCat.of S) ⟶ Proj (MvPolynomial.homogeneousSubmodule σ R) :=
  Spec.map (CommRingCat.ofHom (projectiveChartEval c z h)) ≫ Proj.awayι _ f hf hd

private theorem projectiveMapOnChart_changeOpen (c : R →+* S) (z : σ → S)
    {f g : MvPolynomial σ R} {d e : ℕ}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R d)
    (hg : g ∈ MvPolynomial.homogeneousSubmodule σ R e)
    (hd : 0 < d) (he : 0 < e)
    (h : IsUnit (MvPolynomial.eval₂Hom c z f)) (k : IsUnit (MvPolynomial.eval₂Hom c z g)) :
    projectiveMapOnChart c z hf hd h = projectiveMapOnChart c z hg he k := by
  have H {f g : MvPolynomial σ R} {d e : ℕ}
      (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R d)
      (hg : g ∈ MvPolynomial.homogeneousSubmodule σ R e)
      (hd : 0 < d)
      (h : IsUnit (MvPolynomial.eval₂Hom c z f)) (k : IsUnit (MvPolynomial.eval₂Hom c z g)) :
      projectiveMapOnChart c z hf hd h =
      projectiveMapOnChart c z (SetLike.mul_mem_graded hf hg)
        (Nat.add_pos_left hd e) (by rw [map_mul]; exact h.mul k) := by
    unfold projectiveMapOnChart
    conv => lhs; arg 1; arg 1; rw [← projectiveChartEval_awayMap c z hf hg h k]
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      Proj.SpecMap_awayMap_awayι _ hf hd hg rfl]
  rw [H hf hg hd h k, H hg hf he k h]
  have eq {p q : MvPolynomial σ R} {dp dq : ℕ}
      (hp : p ∈ MvPolynomial.homogeneousSubmodule σ R dp)
      (hq : q ∈ MvPolynomial.homogeneousSubmodule σ R dq)
      (hdp : 0 < dp) (hdq : 0 < dq)
      (up : IsUnit (MvPolynomial.eval₂Hom c z p)) (uq : IsUnit (MvPolynomial.eval₂Hom c z q))
      (e₁ : p = q) (e₂ : dp = dq) :
      projectiveMapOnChart c z hp hdp up = projectiveMapOnChart c z hq hdq uq := by
    subst q
    subst dq
    rfl
  exact eq _ _ _ _ _ _ (mul_comm f g) (Nat.add_comm d e)

private theorem projectiveMapOnChart_natural {T : Type} [CommRing T]
    (c : R →+* S) (z : σ → S) (k : S →+* T) {f : MvPolynomial σ R} {d : ℕ}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule σ R d) (hd : 0 < d)
    (h : IsUnit (MvPolynomial.eval₂Hom c z f)) :
    Spec.map (CommRingCat.ofHom k) ≫ projectiveMapOnChart c z hf hd h =
      projectiveMapOnChart (k.comp c) (k ∘ z) hf hd (by
        simpa [MvPolynomial.eval₂_comp_left] using h.map k) := by
  unfold projectiveMapOnChart
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    projectiveChartEval_natural c z k h hf]

private theorem projectiveMapOnChart_rescale (c : R →+* S) (z : σ → S) {u : S}
    (hu : IsUnit u) {i j : σ} (hi : IsUnit (z i)) (hj : IsUnit (u * z j)) :
    projectiveMapOnChart c z (MvPolynomial.isHomogeneous_X R i) Nat.one_pos (by simpa) =
      projectiveMapOnChart c (fun k => u * z k) (MvPolynomial.isHomogeneous_X R j) Nat.one_pos
        (by simpa only [MvPolynomial.eval₂Hom_X'] using hj) := by
  have hi' : IsUnit ((MvPolynomial.eval₂Hom c (fun k => u * z k)) (MvPolynomial.X i)) := by
    simpa using hu.mul hi
  trans projectiveMapOnChart c (fun k => u * z k)
    (MvPolynomial.isHomogeneous_X R i) Nat.one_pos hi'
  · unfold projectiveMapOnChart
    rw [projectiveChartEval_scale c z u (MvPolynomial.isHomogeneous_X R i) _ hi']
  · exact projectiveMapOnChart_changeOpen c _ (MvPolynomial.isHomogeneous_X R i)
      (MvPolynomial.isHomogeneous_X R j) Nat.one_pos Nat.one_pos hi'
      (by simpa only [MvPolynomial.eval₂Hom_X'] using hj)

end


open Polynomial S_mo_411933
open scoped LaurentPolynomial

private noncomputable abbrev familyParameter : Polynomial ℂ := X ^ 2

private def coordinateIndex (g : ℕ) (i : Bool) : Fin (g + 3) :=
  if i then ⟨g + 1, by omega⟩ else 0

private noncomputable def coverCoord (g : ℕ) (i : Bool) (j : Fin (g + 3)) :
    doubleCoverChart g familyParameter :=
  if j.val ≤ g + 1 then
    AdjoinRoot.of _ (X ^ (if i then g + 1 - j.val else j.val))
  else AdjoinRoot.root _

private theorem coverCoord_normalized (g : ℕ) (i : Bool) :
    coverCoord g i (coordinateIndex g i) = 1 := by
  cases i <;> simp [coverCoord, coordinateIndex]

private theorem overlap_coords (g : ℕ) (j : Fin (g + 3)) :
    overlapInvert g familyParameter (overlapMap g familyParameter (coverCoord g true j)) =
      AdjoinRoot.of (overlapEquation g familyParameter) (LaurentPolynomial.T (-(g : ℤ) - 1)) *
        overlapMap g familyParameter (coverCoord g false j) := by
  by_cases h : j.val ≤ g + 1
  · simp only [coverCoord, h, if_true, Bool.false_eq_true, if_false, AdjoinRoot.map_of,
      toLaurent_X_pow, overlapInvert_of, LaurentPolynomial.invert_T,
      ← map_mul, ← LaurentPolynomial.T_add]
    congr 2
    omega
  · simp only [coverCoord, h, if_false, AdjoinRoot.map_root, overlapInvert_root]

private theorem overlapCoord_algebraMap (g : ℕ) :
    ((overlapInvert g familyParameter).comp (overlapMap g familyParameter)).comp
        (algebraMap ℂ (doubleCoverChart g familyParameter)) =
      (overlapMap g familyParameter).comp (algebraMap ℂ (doubleCoverChart g familyParameter)) := by
  ext c
  change overlapInvert g familyParameter (overlapMap g familyParameter
    (AdjoinRoot.of (doubleCoverEquation g familyParameter) (C (C c)))) = _
  rw [AdjoinRoot.map_of, toLaurent_C, overlapInvert_of, LaurentPolynomial.invert_C]
  change _ = overlapMap g familyParameter
    (AdjoinRoot.of (doubleCoverEquation g familyParameter) (C (C c)))
  rw [AdjoinRoot.map_of, toLaurent_C]

noncomputable local instance (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := MvPolynomial.gradedAlgebra

private noncomputable def coverChartToProjective (g : ℕ) (i : Bool) :
    Spec (CommRingCat.of (doubleCoverChart g familyParameter)) ⟶ projectiveSpace (g + 2) :=
  projectiveMapOnChart (algebraMap ℂ _) (coverCoord g i)
    (MvPolynomial.isHomogeneous_X ℂ (coordinateIndex g i)) Nat.one_pos
    (by simpa [coverCoord_normalized])

private theorem coverChartToProjective_agree (g : ℕ) :
    coverMap g familyParameter false ≫ coverChartToProjective g false =
    coverMap g familyParameter true ≫ coverChartToProjective g true := by
  unfold coverChartToProjective coverMap
  simp only [Bool.false_eq_true, if_false, if_true]
  erw [projectiveMapOnChart_natural, projectiveMapOnChart_natural]
  have hz : ((overlapInvert g familyParameter).comp (overlapMap g familyParameter)) ∘
        coverCoord g true = fun j =>
      AdjoinRoot.of (overlapEquation g familyParameter) (LaurentPolynomial.T (-(g : ℤ) - 1)) *
        ((overlapMap g familyParameter) ∘ coverCoord g false) j := funext (overlap_coords g)
  have hu : IsUnit (AdjoinRoot.of (overlapEquation g familyParameter)
      (LaurentPolynomial.T (-(g : ℤ) - 1))) := (LaurentPolynomial.isUnit_T _).map _
  have ha : IsUnit ((overlapMap g familyParameter ∘ coverCoord g false) (coordinateIndex g false)) := by
    simp [Function.comp_def, coverCoord_normalized]
  have hb : IsUnit (AdjoinRoot.of (overlapEquation g familyParameter)
      (LaurentPolynomial.T (-(g : ℤ) - 1)) *
        (overlapMap g familyParameter ∘ coverCoord g false) (coordinateIndex g true)) := by
    have h := overlap_coords g (coordinateIndex g true)
    simp only [coverCoord_normalized, map_one] at h
    change IsUnit (AdjoinRoot.of (overlapEquation g familyParameter)
      (LaurentPolynomial.T (-(g : ℤ) - 1)) * overlapMap g familyParameter
        (coverCoord g false (coordinateIndex g true)))
    rw [← h]
    exact isUnit_one
  refine (projectiveMapOnChart_rescale _ _ hu ha hb).trans ?_
  have eq {c c' : ℂ →+* doubleCoverOverlap g familyParameter}
      {z z' : Fin (g + 3) → doubleCoverOverlap g familyParameter}
      (hc : c = c') (hz : z = z') (j : Fin (g + 3))
      (h : IsUnit (MvPolynomial.eval₂Hom c z (MvPolynomial.X j)))
      (h' : IsUnit (MvPolynomial.eval₂Hom c' z' (MvPolynomial.X j))) :
      projectiveMapOnChart c z (MvPolynomial.isHomogeneous_X ℂ j) Nat.one_pos h =
      projectiveMapOnChart c' z' (MvPolynomial.isHomogeneous_X ℂ j) Nat.one_pos h' := by
    subst c'
    subst z'
    rfl
  exact eq (overlapCoord_algebraMap g).symm hz.symm _ _ _

private noncomputable def coverToProjective (g : ℕ) :
    doubleCover g familyParameter ⟶ projectiveSpace (g + 2) :=
  colimit.desc _ (WidePushoutShape.mkCocone
    (coverMap g familyParameter false ≫ coverChartToProjective g false)
    (coverChartToProjective g) (by
      intro i
      cases i
      · rfl
      · exact (coverChartToProjective_agree g).symm))


private theorem branch_derivative_at_root {K : Type} [Field K] [CharZero K]
    (g : ℕ) (x : K) (h : (branch (R := K) g).eval x = 0) :
    ((branch (R := K) g).derivative).eval x ≠ 0 := by
  simp only [branch, derivative_add, derivative_X, derivative_X_pow, eval_add, eval_mul,
    eval_C, eval_pow, eval_X, eval_one, Nat.add_sub_cancel]
  by_cases hg : g = 0
  · subst g
    norm_num
  by_cases hx : x = 0
  · subst x
    rw [zero_pow (by omega : 2 * g ≠ 0), mul_zero, zero_add]
    exact one_ne_zero
  have hpow : x ^ (2 * g) + 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hx
    simpa only [branch, eval_add, eval_pow, eval_mul, eval_X, pow_succ, add_mul, one_mul] using h
  have hpow' : x ^ (2 * g) = -1 := eq_neg_of_add_eq_zero_left hpow
  rw [hpow', mul_neg_one, neg_add_eq_sub, Nat.cast_add, Nat.cast_one]
  have hn : ((2 * g : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro e
  apply hn
  linear_combination -e

private theorem residueParameter_ne_zero (x : PrimeSpectrum (Polynomial ℂ))
    (hx : x ∈ PrimeSpectrum.basicOpen (X : Polynomial ℂ)) :
    algebraMap (Polynomial ℂ) x.asIdeal.ResidueField (X ^ 2) ≠ 0 := by
  rw [map_pow, ne_eq, sq_eq_zero_iff, x.asIdeal.algebraMap_residueField_eq_zero]
  exact hx


private noncomputable abbrev chartInclusion {R : Type} [CommRing R] (g : ℕ) (a : R) (i : Bool) :
    Spec (CommRingCat.of (doubleCoverChart g a)) ⟶ doubleCover g a :=
  colimit.ι (doubleCoverDiagram g a) (some i)

private noncomputable abbrev overlapInclusion {R : Type} [CommRing R] (g : ℕ) (a : R) :
    Spec (CommRingCat.of (doubleCoverOverlap g a)) ⟶ doubleCover g a :=
  colimit.ι (doubleCoverDiagram g a) none

private theorem coverMap_inclusion {R : Type} [CommRing R] (g : ℕ) (a : R) (i : Bool) :
    coverMap g a i ≫ chartInclusion g a i = overlapInclusion g a :=
  colimit.w (doubleCoverDiagram g a) (WidePushoutShape.Hom.init i)

private noncomputable def doubleCoverOpenCover {R : Type} [CommRing R] (g : ℕ) (a : R) :
    (doubleCover g a).OpenCover where
  I₀ := Bool
  X _ := Spec (CommRingCat.of (doubleCoverChart g a))
  f := chartInclusion g a
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, ?_⟩
    swap
    · intro i
      let 𝒰 := Scheme.IsLocallyDirected.openCover (doubleCoverDiagram g a)
      have h : IsOpenImmersion (𝒰.f (some i)) := 𝒰.map_prop (some i)
      exact (Scheme.IsLocallyDirected.openCover_f (doubleCoverDiagram g a) (some i)) ▸ h
    intro x
    let 𝒰 := Scheme.IsLocallyDirected.openCover (doubleCoverDiagram g a)
    obtain ⟨v, hv⟩ := 𝒰.covers x
    change ∃ i : Bool, x ∈ Set.range (chartInclusion g a i)
    have e := Scheme.IsLocallyDirected.openCover_f (doubleCoverDiagram g a) (𝒰.idx x)
    change 𝒰.f (𝒰.idx x) = colimit.ι (doubleCoverDiagram g a) (𝒰.idx x) at e
    have hv' := (congrArg (fun f : 𝒰.X (𝒰.idx x) ⟶ _ => f v) e).symm.trans hv
    clear e hv
    generalize 𝒰.idx x = j at v hv' ⊢
    change Option Bool at j
    cases j with
    | none =>
      refine ⟨false, coverMap g a false v, ?_⟩
      exact (congrArg (fun f : Spec (CommRingCat.of (doubleCoverOverlap g a)) ⟶ _ => f v)
        (coverMap_inclusion g a false)).trans hv'
    | some j => exact ⟨j, v, hv'⟩

private theorem coverIntersection {R : Type} [CommRing R] (g : ℕ) (a : R) :
    Set.range (chartInclusion g a false) ∩ Set.range (chartInclusion g a true) =
      Set.range (overlapInclusion g a) := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨u, rfl⟩, ⟨v, he⟩⟩
    obtain ⟨k, fi, fj, w, hfi, hfj⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (doubleCoverDiagram g a)).mp he.symm
    change WidePushoutShape.Hom k (some false) at fi
    change WidePushoutShape.Hom k (some true) at fj
    cases fi with
    | id => cases fj
    | init =>
      refine ⟨w, ?_⟩
      change coverMap g a false w = u at hfi
      rw [← hfi]
      exact congrArg (fun f : Spec (CommRingCat.of (doubleCoverOverlap g a)) ⟶ _ => f w)
        (coverMap_inclusion g a false).symm
  · rintro x ⟨w, rfl⟩
    refine ⟨⟨coverMap g a false w, ?_⟩, ⟨coverMap g a true w, ?_⟩⟩
    · exact congrArg (fun f : Spec (CommRingCat.of (doubleCoverOverlap g a)) ⟶ _ => f w)
        (coverMap_inclusion g a false)
    · exact congrArg (fun f : Spec (CommRingCat.of (doubleCoverOverlap g a)) ⟶ _ => f w)
        (coverMap_inclusion g a true)

private noncomputable def projectiveConstants (n : ℕ) :
    ℂ →+* MvPolynomial.homogeneousSubmodule (Fin n) ℂ 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin n) c⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' x y := Subtype.ext (map_mul MvPolynomial.C x y)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' x y := Subtype.ext (map_add MvPolynomial.C x y)

private theorem coverChartToProjective_toComplex (g : ℕ) (i : Bool) :
    coverChartToProjective g i ≫ projectiveSpaceToComplex (g + 2) =
      chartProjection g familyParameter ≫ Spec.map (CommRingCat.ofHom (C : ℂ →+* Polynomial ℂ)) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (g + 3)) ℂ
  let f : MvPolynomial (Fin (g + 3)) ℂ := MvPolynomial.X (coordinateIndex g i)
  let hf : f ∈ A 1 := MvPolynomial.isHomogeneous_X ℂ (coordinateIndex g i)
  let ev := projectiveChartEval (algebraMap ℂ _) (coverCoord g i) (f := f)
    (by simp [f, coverCoord_normalized])
  change (Spec.map (CommRingCat.ofHom ev) ≫ Proj.awayι A f hf Nat.one_pos) ≫
    (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (projectiveConstants (g + 3)))) =
    chartProjection g familyParameter ≫ _
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc A f hf Nat.one_pos,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext c
  change ev (fromZeroRingHom A (Submonoid.powers f) (projectiveConstants (g + 3) c)) =
    algebraMap ℂ (doubleCoverChart g familyParameter) c
  have he : fromZeroRingHom A (Submonoid.powers f) (projectiveConstants (g + 3) c) =
    Away.mk A hf 0 (MvPolynomial.C c) (MvPolynomial.isHomogeneous_C _ c) := by
    rfl
  rw [he]
  apply (projectiveChartEval_fraction (algebraMap ℂ _) (coverCoord g i) (by
    simp [f, coverCoord_normalized]) hf 0 _ _ _).mpr
  simp

set_option maxHeartbeats 700000 in
private theorem coverToProjective_toComplex (g : ℕ) :
    coverToProjective g ≫ projectiveSpaceToComplex (g + 2) =
      doubleCoverProjection g familyParameter ≫
        Spec.map (CommRingCat.ofHom (C : ℂ →+* Polynomial ℂ)) := by
  apply colimit.hom_ext
  intro i
  simp only [← Category.assoc]
  have eqP (j : WidePushoutShape Bool) :
      colimit.ι (doubleCoverDiagram g familyParameter) j ≫ coverToProjective g =
        (WidePushoutShape.mkCocone
          (coverMap g familyParameter false ≫ coverChartToProjective g false)
          (coverChartToProjective g) (by
            intro i
            cases i
            · rfl
            · exact (coverChartToProjective_agree g).symm)).ι.app j := colimit.ι_desc _ j
  have eqB := doubleCoverProjection_ι g familyParameter i
  rw [eqP i]
  have eqB' := congrArg (fun f => f ≫ Spec.map (CommRingCat.ofHom (C : ℂ →+* Polynomial ℂ))) eqB
  simp only [Category.assoc] at eqB'
  refine Eq.trans ?_ eqB'.symm
  change Option Bool at i
  cases i with
  | none =>
    change (coverMap g familyParameter false ≫ coverChartToProjective g false) ≫ _ =
      overlapProjection g familyParameter ≫ _
    let c := Spec.map (CommRingCat.ofHom (C : ℂ →+* Polynomial ℂ))
    exact (Category.assoc _ _ _).trans <|
      (congrArg (fun f => coverMap g familyParameter false ≫ f)
        (coverChartToProjective_toComplex g false)).trans <|
      (Category.assoc _ _ _).symm.trans <|
      congrArg (fun f => f ≫ c) (coverMap_projection g familyParameter false)
  | some j => exact coverChartToProjective_toComplex g j

private noncomputable def coverToRelativeProjective (g : ℕ) :
    doubleCover g familyParameter ⟶
      pullback familyBaseMap (projectiveSpaceToComplex (g + 2)) :=
  pullback.lift (doubleCoverProjection g familyParameter) (coverToProjective g)
    (coverToProjective_toComplex g).symm

private theorem coverChart_ringHom_surjective {R T : Type} [CommRing R] [CommRing T]
    (g : ℕ) (a : R) (f : T →+* doubleCoverChart g a)
    (hC : ∀ r : R, algebraMap R (doubleCoverChart g a) r ∈ f.range)
    (hX : AdjoinRoot.of (doubleCoverEquation g a) X ∈ f.range)
    (hY : AdjoinRoot.root (doubleCoverEquation g a) ∈ f.range) :
    Function.Surjective f := by
  intro w
  change w ∈ f.range
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective w
  have hp (p : Polynomial R) : AdjoinRoot.of (doubleCoverEquation g a) p ∈ f.range := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact f.range.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact f.range.mul_mem (hC c) (f.range.pow_mem hX n)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact f.range.add_mem hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact f.range.mul_mem (hp c) (f.range.pow_mem hY n)

private theorem coverChart_eval_coordinate (g : ℕ) (i : Bool) (j : Fin (g + 3)) :
    projectiveChartEval (algebraMap ℂ _) (coverCoord g i)
      (f := MvPolynomial.X (coordinateIndex g i)) (by simpa [coverCoord_normalized])
      (Away.mk _ (MvPolynomial.isHomogeneous_X ℂ (coordinateIndex g i)) 1
        (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j)) = coverCoord g i j := by
  apply (projectiveChartEval_fraction _ _ _ (MvPolynomial.isHomogeneous_X ℂ (coordinateIndex g i))
    1 (MvPolynomial.X j) _ _).mpr
  simp [coverCoord_normalized]

private theorem coverChart_coordinate_X (g : ℕ) (i : Bool) :
    ∃ j : Fin (g + 3), coverCoord g i j = AdjoinRoot.of (doubleCoverEquation g familyParameter) X := by
  cases i
  · exact ⟨⟨1, by omega⟩, by simp [coverCoord, show 1 ≤ g + 1 by omega]⟩
  · exact ⟨⟨g, by omega⟩, by simp [coverCoord]⟩

private theorem coverChart_coordinate_Y (g : ℕ) (i : Bool) :
    coverCoord g i ⟨g + 2, by omega⟩ = AdjoinRoot.root (doubleCoverEquation g familyParameter) := by
  simp [coverCoord]

private theorem coverCoord_power_relation (g : ℕ) (i : Bool) (j : Fin (g + 3))
    (hj : j.val ≤ g + 1) :
    coverCoord g i j ^ (g + 1) = coverCoord g i (coordinateIndex g false) ^ (g + 1 - j.val) *
      coverCoord g i (coordinateIndex g true) ^ j.val := by
  cases i
  · simp only [coverCoord, coordinateIndex, Bool.false_eq_true, if_false, Fin.val_zero,
      Nat.zero_le, if_true, hj, le_refl, pow_zero, map_one, one_pow, one_mul,
      ← map_pow, ← pow_mul, Nat.mul_comm j.val (g + 1)]
  · simp only [coverCoord, coordinateIndex, Bool.false_eq_true, if_false, if_true, Fin.val_zero, Nat.zero_le, Nat.sub_zero,
      hj, le_refl, Nat.sub_self, pow_zero, map_one, one_pow, mul_one,
      ← map_pow, ← pow_mul, Nat.mul_comm (g + 1 - j.val) (g + 1)]
private theorem doubleCoverEquation_zero {R : Type} [CommRing R] (g : ℕ) :
    doubleCoverEquation g (0 : R) = X ^ 2 := by
  simp [doubleCoverEquation]

private abbrev coordinateGrading (g : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (g + 1)) ℂ

private noncomputable abbrev projectiveAffine (g : ℕ) (j : Fin (g + 1)) :=
  CommRingCat.of (Away (coordinateGrading g) (MvPolynomial.X j))

private noncomputable abbrev projectiveAffineInclusion (g : ℕ) (j : Fin (g + 1)) :
    Spec (projectiveAffine g j) ⟶ projectiveSpace g :=
  Proj.awayι (coordinateGrading g) (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j) Nat.one_pos

private noncomputable abbrev projectiveAffineConstants (g : ℕ) (j : Fin (g + 1)) :
    CommRingCat.of ℂ ⟶ projectiveAffine g j :=
  CommRingCat.ofHom ((fromZeroRingHom (coordinateGrading g) (Submonoid.powers (MvPolynomial.X j))).comp
    (projectiveConstants (g + 1)))

private theorem projectiveAffineInclusion_comp (g : ℕ) (j : Fin (g + 1)) :
    projectiveAffineInclusion g j ≫ projectiveSpaceToComplex g =
    Spec.map (projectiveAffineConstants g j) := by
  let A := coordinateGrading g
  let f : MvPolynomial (Fin (g + 1)) ℂ := MvPolynomial.X j
  let hf : f ∈ A 1 := MvPolynomial.isHomogeneous_X ℂ j
  change Proj.awayι A f hf Nat.one_pos ≫
    (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (projectiveConstants (g + 1)))) = _
  rw [Proj.awayι_toSpecZero_assoc A f hf Nat.one_pos, ← Spec.map_comp]
  rfl

private noncomputable abbrev baseConstants : CommRingCat.of ℂ ⟶ CommRingCat.of (Polynomial ℂ) :=
  CommRingCat.ofHom C

private noncomputable abbrev relativeAffine (g : ℕ) (j : Fin (g + 1)) :=
  pushout baseConstants (projectiveAffineConstants g j)

private noncomputable def relativeAffineInclusion (g : ℕ) (j : Fin (g + 1)) :
    Spec (relativeAffine g j) ⟶ pullback familyBaseMap (projectiveSpaceToComplex g) :=
  pullback.lift (Spec.map (pushout.inl _ _))
    (Spec.map (pushout.inr _ _) ≫ projectiveAffineInclusion g j) (by
      rw [Category.assoc, projectiveAffineInclusion_comp]
      change Spec.map (pushout.inl baseConstants _) ≫ Spec.map baseConstants =
        Spec.map (pushout.inr baseConstants _) ≫ Spec.map (projectiveAffineConstants g j)
      rw [← Spec.map_comp, ← Spec.map_comp, pushout.condition])

private theorem relativeAffineInclusion_isPullback (g : ℕ) (j : Fin (g + 1)) :
    IsPullback (Spec.map (pushout.inr baseConstants (projectiveAffineConstants g j)))
      (relativeAffineInclusion g j) (projectiveAffineInclusion g j)
      (pullback.snd familyBaseMap (projectiveSpaceToComplex g)) := by
  have h := isPullback_SpecMap_pushout baseConstants (projectiveAffineConstants g j)
  rw [← projectiveAffineInclusion_comp] at h
  have e : relativeAffineInclusion g j ≫ pullback.fst familyBaseMap
      (projectiveSpaceToComplex g) =
      Spec.map (pushout.inl baseConstants (projectiveAffineConstants g j)) :=
    pullback.lift_fst _ _ _
  rw [← e] at h
  exact (h.of_right (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback familyBaseMap (projectiveSpaceToComplex g))).flip

private instance projectiveAffineInclusion_isOpenImmersion (g : ℕ) (j : Fin (g + 1)) :
    IsOpenImmersion (projectiveAffineInclusion g j) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (g + 1)) ℂ
  let f : MvPolynomial (Fin (g + 1)) ℂ := MvPolynomial.X j
  let hf : f ∈ A 1 := MvPolynomial.isHomogeneous_X ℂ j
  exact inferInstanceAs (IsOpenImmersion (Proj.awayι A f hf Nat.one_pos))

private instance relativeAffineInclusion_isOpenImmersion (g : ℕ) (j : Fin (g + 1)) :
    IsOpenImmersion (relativeAffineInclusion g j) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (relativeAffineInclusion_isPullback g j) inferInstance

private noncomputable abbrev coverAffineEval (g : ℕ) (i : Bool) :
    projectiveAffine (g + 2) (coordinateIndex g i) ⟶ CommRingCat.of (doubleCoverChart g familyParameter) :=
  CommRingCat.ofHom (projectiveChartEval (algebraMap ℂ _) (coverCoord g i)
    (f := MvPolynomial.X (coordinateIndex g i)) (by simpa [coverCoord_normalized]))

private theorem coverRelativeChart_condition (g : ℕ) (i : Bool) :
    baseConstants ≫ CommRingCat.ofHom (algebraMap (Polynomial ℂ) (doubleCoverChart g familyParameter)) =
      projectiveAffineConstants (g + 2) (coordinateIndex g i) ≫ coverAffineEval g i := by
  have h := coverChartToProjective_toComplex g i
  change (Spec.map (coverAffineEval g i) ≫ projectiveAffineInclusion (g + 2) (coordinateIndex g i)) ≫
    projectiveSpaceToComplex _ = _ at h
  rw [Category.assoc, projectiveAffineInclusion_comp] at h
  change Spec.map (coverAffineEval g i) ≫ Spec.map (projectiveAffineConstants (g + 2) (coordinateIndex g i)) =
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℂ) (doubleCoverChart g familyParameter))) ≫
      Spec.map baseConstants at h
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  exact Spec.map_injective h.symm

private noncomputable def coverRelativeChartRing (g : ℕ) (i : Bool) :
    relativeAffine (g + 2) (coordinateIndex g i) ⟶ CommRingCat.of (doubleCoverChart g familyParameter) :=
  pushout.desc (CommRingCat.ofHom (algebraMap (Polynomial ℂ) (doubleCoverChart g familyParameter)))
    (coverAffineEval g i) (coverRelativeChart_condition g i)

private theorem coverRelativeChart_surjective (g : ℕ) (i : Bool) :
    Function.Surjective (coverRelativeChartRing g i).hom := by
  have he (j : Fin (g + 3)) : coverCoord g i j ∈ (coverRelativeChartRing g i).hom.range := by
    let z : projectiveAffine (g + 2) (coordinateIndex g i) :=
      Away.mk _ (MvPolynomial.isHomogeneous_X ℂ (coordinateIndex g i)) 1
        (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j)
    refine ⟨pushout.inr baseConstants (projectiveAffineConstants (g + 2) (coordinateIndex g i)) z, ?_⟩
    change (pushout.inr _ _ ≫ coverRelativeChartRing g i) z = _
    rw [coverRelativeChartRing, pushout.inr_desc]
    exact coverChart_eval_coordinate g i j
  apply coverChart_ringHom_surjective
  · intro r
    refine ⟨pushout.inl baseConstants (projectiveAffineConstants (g + 2) (coordinateIndex g i)) r, ?_⟩
    change (pushout.inl _ _ ≫ coverRelativeChartRing g i) r = _
    rw [coverRelativeChartRing, pushout.inl_desc]
    rfl
  · obtain ⟨j, hj⟩ := coverChart_coordinate_X g i
    rw [← hj]
    exact he j
  · rw [← coverChart_coordinate_Y g i]
    exact he _

private theorem chartInclusion_coverToProjective (g : ℕ) (i : Bool) :
    chartInclusion g familyParameter i ≫ coverToProjective g = coverChartToProjective g i :=
  colimit.ι_desc _ (show WidePushoutShape Bool from some i)

private theorem chartInclusion_coverToRelativeProjective (g : ℕ) (i : Bool) :
    chartInclusion g familyParameter i ≫ coverToRelativeProjective g =
      Spec.map (coverRelativeChartRing g i) ≫ relativeAffineInclusion (g + 2) (coordinateIndex g i) := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]
    unfold coverToRelativeProjective relativeAffineInclusion
    erw [pullback.lift_fst, pullback.lift_fst, ← Spec.map_comp, coverRelativeChartRing,
      pushout.inl_desc]
    exact doubleCoverProjection_ι g familyParameter (some i)
  · rw [Category.assoc, Category.assoc]
    unfold coverToRelativeProjective relativeAffineInclusion
    erw [pullback.lift_snd, pullback.lift_snd]
    rw [← Category.assoc, ← Spec.map_comp, coverRelativeChartRing, pushout.inr_desc]
    exact chartInclusion_coverToProjective g i

private theorem isPullback_of_openRanges {S U X Y : Scheme.{0}}
    (f : S ⟶ U) (i : S ⟶ X) (j : U ⟶ Y) (p : X ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (h : f ≫ j = i ≫ p) (hr : Set.range i = p ⁻¹' Set.range j) :
    IsPullback f i j p := by
  let k := pullback.snd j p
  have e : Set.range i = Set.range k := hr.trans (Scheme.Pullback.range_snd j p).symm
  let s := IsOpenImmersion.isoOfRangeEq i k e
  have hs : s.hom ≫ k = i := IsOpenImmersion.isoOfRangeEq_hom_fac i k e
  refine IsPullback.of_iso_pullback ⟨h⟩ s ?_ hs
  apply (cancel_mono j).mp
  rw [Category.assoc, pullback.condition, ← Category.assoc, hs, h]

private theorem coverMap_range {R : Type} [CommRing R] (g : ℕ) (a : R) (i : Bool) :
    Set.range (coverMap g a i) =
      (PrimeSpectrum.basicOpen (AdjoinRoot.of (doubleCoverEquation g a) X)).carrier := by
  letI : Algebra (doubleCoverChart g a) (doubleCoverOverlap g a) := (overlapMap g a).toAlgebra
  letI : IsLocalization.Away (AdjoinRoot.of (doubleCoverEquation g a) X)
      (doubleCoverOverlap g a) :=
    adjoinRoot_isLocalizationAway (S := LaurentPolynomial R) X (doubleCoverEquation g a)
  have e : Set.range (Spec.map (CommRingCat.ofHom (overlapMap g a))) = _ :=
    PrimeSpectrum.localization_away_comap_range (doubleCoverOverlap g a)
      (AdjoinRoot.of (doubleCoverEquation g a) X)
  cases i
  · exact e
  · change Set.range (Spec.map ((CommRingCat.ofHom (overlapMap g a)) ≫
      (overlapInvertEquiv g a).toCommRingCatIso.hom)) = _
    rw [Spec.map_comp]
    let f := Spec.map (overlapInvertEquiv g a).toCommRingCatIso.hom
    have hf : Function.Surjective f := by
      intro u
      refine ⟨Spec.map (overlapInvertEquiv g a).toCommRingCatIso.inv u, ?_⟩
      change (Spec.map (overlapInvertEquiv g a).toCommRingCatIso.inv ≫ f) u = u
      let eIso := (overlapInvertEquiv g a).toCommRingCatIso
      have he : Spec.map eIso.inv ≫ Spec.map eIso.hom = 𝟙 _ := by
        rw [← Spec.map_comp, eIso.hom_inv_id, Spec.map_id]
      change (Spec.map eIso.inv ≫ Spec.map eIso.hom) u = u
      rw [he]
      rfl
    change Set.range ((Spec.map (CommRingCat.ofHom (overlapMap g a))) ∘ f) = _
    rw [Set.range_comp, hf.range_eq, Set.image_univ, e]
    rfl

private theorem cover_range_of_otherChart {R : Type} [CommRing R] (g : ℕ) (a : R)
    (i : Bool) (u : Spec (CommRingCat.of (doubleCoverChart g a)))
    (h : u ∈ Set.range (coverMap g a i)) :
    chartInclusion g a i u ∈ Set.range (chartInclusion g a (!i)) := by
  obtain ⟨v, rfl⟩ := h
  refine ⟨coverMap g a (!i) v, ?_⟩
  change (coverMap g a (!i) ≫ chartInclusion g a (!i)) v =
    (coverMap g a i ≫ chartInclusion g a i) v
  rw [coverMap_inclusion, coverMap_inclusion]

private theorem projectiveAffineInclusion_range (n : ℕ) (j : Fin (n + 1)) :
    Set.range (projectiveAffineInclusion n j) =
      (Proj.basicOpen (coordinateGrading n) (MvPolynomial.X j)).carrier := by
  exact congrArg (fun U : (projectiveSpace n).Opens => U.carrier)
    (Proj.opensRange_awayι (coordinateGrading n) (MvPolynomial.X j)
      (MvPolynomial.isHomogeneous_X ℂ j) Nat.one_pos)

private theorem relativeAffineInclusion_range (n : ℕ) (j : Fin (n + 1)) :
    Set.range (relativeAffineInclusion n j) =
      (pullback.snd familyBaseMap (projectiveSpaceToComplex n)) ⁻¹'
        Set.range (projectiveAffineInclusion n j) := by
  let h := relativeAffineInclusion_isPullback n j
  have e : (h.isoPullback.hom ≫ pullback.snd _ _) = relativeAffineInclusion n j :=
    h.isoPullback_hom_snd
  rw [← e]
  change Set.range (⇑(pullback.snd (projectiveAffineInclusion n j)
    (pullback.snd familyBaseMap (projectiveSpaceToComplex n))) ∘ ⇑h.isoPullback.hom) = _
  have hs : Function.Surjective h.isoPullback.hom := fun x =>
    ⟨h.isoPullback.inv x, by
      change (h.isoPullback.inv ≫ h.isoPullback.hom) x = x
      simp⟩
  rw [Set.range_comp, hs.range_eq, Set.image_univ, Scheme.Pullback.range_snd]

private theorem projectiveChartEval_ratio {S : Type} [CommRing S] {n : ℕ}
    (c : ℂ →+* S) (z : Fin (n + 1) → S) (j k : Fin (n + 1)) (u : IsUnit (z j)) :
    z j * projectiveChartEval c z (f := MvPolynomial.X j) (by simpa using u)
      (Away.isLocalizationElem (MvPolynomial.isHomogeneous_X ℂ j)
        (MvPolynomial.isHomogeneous_X ℂ k)) = z k := by
  symm
  have e := (projectiveChartEval_fraction c z (f := MvPolynomial.X j)
    (by simpa using u) (MvPolynomial.isHomogeneous_X ℂ j) 1 (MvPolynomial.X k)
    (MvPolynomial.isHomogeneous_X ℂ k) _).mp rfl
  simpa [Away.isLocalizationElem] using e

private theorem chartToProjective_preimage (g : ℕ) (i : Bool) (j : Fin (g + 3)) :
    coverChartToProjective g i ⁻¹'
      Set.range (projectiveAffineInclusion (g + 2) j) =
      (PrimeSpectrum.basicOpen (coverCoord g i j) : Set (PrimeSpectrum _)) := by
  rw [projectiveAffineInclusion_range]
  let A := coordinateGrading (g + 2)
  let f : MvPolynomial (Fin (g + 3)) ℂ := MvPolynomial.X (coordinateIndex g i)
  let h := Proj.awayι_preimage_basicOpen A (MvPolynomial.isHomogeneous_X ℂ (coordinateIndex g i))
    Nat.one_pos (MvPolynomial.isHomogeneous_X ℂ j) Nat.one_pos
  change (Spec.map (coverAffineEval g i)) ⁻¹'
    (projectiveAffineInclusion (g + 2) (coordinateIndex g i) ⁻¹ᵁ
      Proj.basicOpen A (MvPolynomial.X j)).carrier = _
  rw [show projectiveAffineInclusion (g + 2) (coordinateIndex g i) ⁻¹ᵁ
      Proj.basicOpen A (MvPolynomial.X j) = _ from h]
  ext q
  change (coverAffineEval g i).hom (Away.isLocalizationElem
    (MvPolynomial.isHomogeneous_X ℂ (coordinateIndex g i))
    (MvPolynomial.isHomogeneous_X ℂ j)) ∉ q.asIdeal ↔ coverCoord g i j ∉ q.asIdeal
  exact (congrArg (fun w => w ∉ q.asIdeal) (by
    simpa [coverCoord_normalized] using projectiveChartEval_ratio (algebraMap ℂ _)
      (coverCoord g i) (coordinateIndex g i) j (by rw [coverCoord_normalized]; exact isUnit_one))).to_iff

private theorem coverChart_root_sq {R : Type} [CommRing R] (g : ℕ) (a : R) :
    AdjoinRoot.root (doubleCoverEquation g a) ^ 2 =
      AdjoinRoot.of (doubleCoverEquation g a) (C a * branch g) := by
  have e : AdjoinRoot.mk (doubleCoverEquation g a) (doubleCoverEquation g a) = 0 :=
    AdjoinRoot.mk_self
  change AdjoinRoot.mk (doubleCoverEquation g a) (X ^ 2 - C (C a * branch g)) = 0 at e
  rw [map_sub, map_pow, sub_eq_zero] at e
  exact e

private theorem coverChart_otherCoord_mem {g : ℕ} (i : Bool) (j : Fin (g + 3))
    (hj : j ≠ coordinateIndex g i) (q : PrimeSpectrum (doubleCoverChart g familyParameter))
    (hq : coverCoord g i j ∉ q.asIdeal) :
    AdjoinRoot.of (doubleCoverEquation g familyParameter) X ∉ q.asIdeal := by
  intro hX
  by_cases h : j.val ≤ g + 1
  · have hp : 0 < (if i then g + 1 - j.val else j.val) := by
      cases i
      · change 0 < j.val
        by_contra nh
        exact hj (Fin.ext (by simpa [coordinateIndex] using (show j.val = 0 by omega)))
      · change 0 < g + 1 - j.val
        by_contra nh
        exact hj (Fin.ext (by simpa [coordinateIndex] using (show j.val = g + 1 by omega)))
    apply hq
    rw [coverCoord, if_pos h, map_pow]
    exact Ideal.pow_mem_of_mem q.asIdeal hX _ hp
  · apply hq
    rw [coverCoord, if_neg h]
    apply Ideal.IsPrime.mem_of_pow_mem (inferInstance : q.asIdeal.IsPrime) 2
    rw [coverChart_root_sq]
    simp only [branch, map_mul, map_add, map_pow]
    exact q.asIdeal.mul_mem_left _ (q.asIdeal.add_mem
      (Ideal.pow_mem_of_mem q.asIdeal hX _ (by omega)) hX)

private theorem cover_projectiveRange_preimage (g : ℕ) (j : Fin (g + 3)) (i : Bool)
    (hj : j ≠ coordinateIndex g (!i)) :
    coverToProjective g ⁻¹' Set.range (projectiveAffineInclusion (g + 2) j) =
      chartInclusion g familyParameter i ''
        (PrimeSpectrum.basicOpen (coverCoord g i j) : Set (PrimeSpectrum _)) := by
  ext x
  have hc (k : Bool) (q : Spec (CommRingCat.of (doubleCoverChart g familyParameter))) :
      chartInclusion g familyParameter k q ∈
        coverToProjective g ⁻¹' Set.range (projectiveAffineInclusion (g + 2) j) ↔
        q ∈ PrimeSpectrum.basicOpen (coverCoord g k j) := by
    change (chartInclusion g familyParameter k ≫ coverToProjective g) q ∈
      Set.range (projectiveAffineInclusion (g + 2) j) ↔
        q ∈ PrimeSpectrum.basicOpen (coverCoord g k j)
    rw [chartInclusion_coverToProjective]
    exact Set.ext_iff.mp (chartToProjective_preimage g k j) q
  constructor
  · intro hx
    obtain ⟨k, q, hq⟩ := (doubleCoverOpenCover g familyParameter).exists_eq x
    change chartInclusion g familyParameter k q = x at hq
    by_cases e : k = i
    · subst k
      refine ⟨q, (hc i q).mp ?_, hq⟩
      rwa [hq]
    · have ek : k = !i := by cases k <;> cases i <;> first | rfl | contradiction
      subst k
      have hq' : q ∈ PrimeSpectrum.basicOpen (coverCoord g (!i) j) :=
        (hc (!i) q).mp (by rwa [hq])
      have hm : q ∈ Set.range (coverMap g familyParameter (!i)) := by
        rw [coverMap_range]
        exact coverChart_otherCoord_mem (!i) j hj q hq'
      have he := cover_range_of_otherChart g familyParameter (!i) q hm
      rw [Bool.not_not, hq] at he
      obtain ⟨u, hu⟩ := he
      exact ⟨u, (hc i u).mp (by rwa [hu]), hu⟩
  · rintro ⟨q, hq, rfl⟩
    exact (hc i q).mpr hq

private noncomputable abbrev chartValueRing (g : ℕ) := doubleCoverChart g familyParameter

private noncomputable abbrev localCoverRing (g : ℕ) (j : Fin (g + 3)) :=
  Localization.Away (coverCoord g false j)

private noncomputable abbrev localCoverMap (g : ℕ) (j : Fin (g + 3)) :
    chartValueRing g →+* localCoverRing g j := algebraMap _ _

private noncomputable abbrev localCoverCoords (g : ℕ) (j : Fin (g + 3)) (k : Fin (g + 3)) :=
  localCoverMap g j (coverCoord g false k)

private theorem localCoverCoords_isUnit (g : ℕ) (j : Fin (g + 3)) :
    IsUnit (localCoverCoords g j j) := by
  exact IsLocalization.map_units (M := Submonoid.powers (coverCoord g false j))
    (localCoverRing g j) ⟨_, ⟨1, pow_one _⟩⟩

private noncomputable abbrev localCoverEval (g : ℕ) (j : Fin (g + 3)) :
    projectiveAffine (g + 2) j ⟶ CommRingCat.of (localCoverRing g j) :=
  CommRingCat.ofHom (projectiveChartEval ((localCoverMap g j).comp (algebraMap ℂ _))
    (localCoverCoords g j) (f := MvPolynomial.X j) (by simpa using localCoverCoords_isUnit g j))

private theorem projectiveChartEval_constants {S : Type} [CommRing S] {n : ℕ}
    (c : ℂ →+* S) (z : Fin (n + 1) → S) (j : Fin (n + 1)) (u : IsUnit (z j)) :
    projectiveAffineConstants n j ≫ CommRingCat.ofHom (projectiveChartEval c z
      (f := MvPolynomial.X j) (by simpa using u)) = CommRingCat.ofHom c := by
  apply CommRingCat.hom_ext
  ext x
  let A := coordinateGrading n
  let h := MvPolynomial.isHomogeneous_X ℂ j
  change projectiveChartEval c z (f := MvPolynomial.X j) (by simpa using u)
    (fromZeroRingHom A (Submonoid.powers (MvPolynomial.X j)) (projectiveConstants (n + 1) x)) = c x
  have e : fromZeroRingHom A (Submonoid.powers (MvPolynomial.X j)) (projectiveConstants (n + 1) x) =
    Away.mk A h 0 (MvPolynomial.C x) (MvPolynomial.isHomogeneous_C _ x) := rfl
  rw [e]
  exact (projectiveChartEval_fraction c z _ h 0 _ _ _).mpr (by simp)

private noncomputable def localCoverRelativeRing (g : ℕ) (j : Fin (g + 3)) :
    relativeAffine (g + 2) j ⟶ CommRingCat.of (localCoverRing g j) :=
  pushout.desc (CommRingCat.ofHom ((localCoverMap g j).comp (algebraMap (Polynomial ℂ) _)))
    (localCoverEval g j) (by
      rw [projectiveChartEval_constants _ _ _ (localCoverCoords_isUnit g j)]
      rfl)

private theorem localCoverRelative_factor (g : ℕ) (j : Fin (g + 3)) :
    Spec.map (CommRingCat.ofHom (localCoverMap g j)) ≫
      chartInclusion g familyParameter false ≫ coverToRelativeProjective g =
        Spec.map (localCoverRelativeRing g j) ≫ relativeAffineInclusion (g + 2) j := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    unfold coverToRelativeProjective relativeAffineInclusion
    erw [pullback.lift_fst, pullback.lift_fst]
    rw [show chartInclusion g familyParameter false ≫ doubleCoverProjection g familyParameter =
      chartProjection g familyParameter from doubleCoverProjection_ι g familyParameter (some false)]
    rw [← Spec.map_comp, ← Spec.map_comp, localCoverRelativeRing, pushout.inl_desc]
    rfl
  · simp only [Category.assoc]
    unfold coverToRelativeProjective relativeAffineInclusion
    erw [pullback.lift_snd, pullback.lift_snd, chartInclusion_coverToProjective]
    rw [← Category.assoc (Spec.map (localCoverRelativeRing g j)), ← Spec.map_comp,
      localCoverRelativeRing, pushout.inr_desc]
    change _ = projectiveMapOnChart _ _ (MvPolynomial.isHomogeneous_X ℂ j) Nat.one_pos _
    unfold coverChartToProjective
    erw [projectiveMapOnChart_natural]
    exact projectiveMapOnChart_changeOpen _ _ (MvPolynomial.isHomogeneous_X ℂ (coordinateIndex g false))
      (MvPolynomial.isHomogeneous_X ℂ j) Nat.one_pos Nat.one_pos _ _

private theorem coverCoord_branch (g : ℕ) :
    coverCoord g false ⟨g + 2, by omega⟩ ^ 2 =
      algebraMap (Polynomial ℂ) (chartValueRing g) familyParameter *
        (coverCoord g false (coordinateIndex g false) * coverCoord g false ⟨1, by omega⟩ +
         coverCoord g false ⟨g, by omega⟩ * coverCoord g false (coordinateIndex g true)) := by
  rw [coverChart_coordinate_Y, coverChart_root_sq]
  have hb : branch (R := Polynomial ℂ) g = X + X ^ (g + (g + 1)) := by
    rw [branch, add_comm]
    congr 2 <;> omega
  rw [hb, pow_add, map_mul, map_add, map_mul]
  simp [coverCoord, coordinateIndex, show (1 : ℕ) ≤ g + 1 by omega]
  rfl

private theorem chart_map_mem_subring {R S : Type} [CommRing R] [CommRing S] (g : ℕ) (a : R)
    (q : doubleCoverChart g a →+* S) (P : Subring S)
    (hC : ∀ r : R, q (algebraMap R (doubleCoverChart g a) r) ∈ P)
    (hX : q (AdjoinRoot.of (doubleCoverEquation g a) X) ∈ P)
    (hY : q (AdjoinRoot.root (doubleCoverEquation g a)) ∈ P) :
    ∀ s, q s ∈ P := by
  intro s
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hp (p : Polynomial R) : q (AdjoinRoot.of (doubleCoverEquation g a) p) ∈ P := by
    induction p using Polynomial.induction_on' with
    | add p q' hp hq => rw [map_add, map_add]; exact P.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      exact P.mul_mem (hC c) (P.pow_mem hX n)
  induction p using Polynomial.induction_on' with
  | add p q' hp hq => rw [map_add, map_add]; exact P.add_mem hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    exact P.mul_mem (hp c) (P.pow_mem hY n)

private theorem localCoverRelative_surjective (g : ℕ) (j : Fin (g + 3))
    (hj : j ≠ coordinateIndex g true) :
    Function.Surjective (localCoverRelativeRing g j).hom := by
  let q := localCoverMap g j
  let z := localCoverCoords g j
  let w := z j
  let P := (localCoverRelativeRing g j).hom.range
  let ratio (k : Fin (g + 3)) : projectiveAffine (g + 2) j :=
    Away.isLocalizationElem (MvPolynomial.isHomogeneous_X ℂ j) (MvPolynomial.isHomogeneous_X ℂ k)
  let r (k : Fin (g + 3)) : P :=
    ⟨(localCoverEval g j).hom (ratio k), by
        refine ⟨pushout.inr baseConstants (projectiveAffineConstants (g + 2) j) (ratio k), ?_⟩
        change (pushout.inr _ _ ≫ localCoverRelativeRing g j) _ = _
        rw [localCoverRelativeRing, pushout.inr_desc]⟩
  have hr (k) : w * (r k : localCoverRing g j) = z k :=
    projectiveChartEval_ratio _ _ j k (localCoverCoords_isUnit g j)
  let s := r (coordinateIndex g false)
  have hs : w * (s : localCoverRing g j) = 1 := by
    simpa [s, z, localCoverCoords, coverCoord_normalized] using hr (coordinateIndex g false)
  have hw : IsUnit w := localCoverCoords_isUnit g j
  have hC (a : Polynomial ℂ) : q (algebraMap (Polynomial ℂ) (chartValueRing g) a) ∈ P := by
    refine ⟨pushout.inl baseConstants (projectiveAffineConstants (g + 2) j) a, ?_⟩
    change (pushout.inl _ _ ≫ localCoverRelativeRing g j) a = _
    rw [localCoverRelativeRing, pushout.inl_desc]
    rfl
  have hOne : coverCoord g false ⟨1, by omega⟩ =
      AdjoinRoot.of (doubleCoverEquation g familyParameter) X := by
    simp [coverCoord, show 1 ≤ g + 1 by omega]
  have hwP : w ∈ P := by
    by_cases h : j.val ≤ g + 1
    · have hj' : j.val < g + 1 := lt_of_le_of_ne h (fun e => hj (Fin.ext e))
      let k : Fin (g + 3) := ⟨j.val + 1, by omega⟩
      have e : coverCoord g false k = coverCoord g false j *
          AdjoinRoot.of (doubleCoverEquation g familyParameter) X := by
        simp only [coverCoord, k, h, if_true, Bool.false_eq_true, if_false,
          show j.val + 1 ≤ g + 1 by omega, pow_succ, map_mul]
      have hx : (r k : localCoverRing g j) = q (AdjoinRoot.of (doubleCoverEquation g familyParameter) X) := by
        apply hw.mul_left_cancel
        exact (hr k).trans (by change q (coverCoord g false k) = _; rw [e, map_mul])
      change q (coverCoord g false j) ∈ P
      have e : w = q (AdjoinRoot.of (doubleCoverEquation g familyParameter) X) ^ j.val := by
        change q (coverCoord g false j) = _
        simp [coverCoord, h]
      change w ∈ P
      rw [e, ← hx]
      exact P.pow_mem (r k).property _
    · let y : Fin (g + 3) := ⟨g + 2, by omega⟩
      have ej : j = y := Fin.ext (by dsimp [y]; omega)
      let t : P := ⟨q (algebraMap (Polynomial ℂ) (chartValueRing g) familyParameter), hC _⟩
      let v := r ⟨g, by omega⟩
      let u := r (coordinateIndex g true)
      let a := r ⟨1, by omega⟩
      have eq1 : (1 : P) = t * (s * a + v * u) := by
        apply Subtype.ext
        change (1 : localCoverRing g j) = (t : localCoverRing g j) *
          ((s : localCoverRing g j) * (a : localCoverRing g j) +
           (v : localCoverRing g j) * (u : localCoverRing g j))
        apply (hw.pow 2).mul_left_cancel
        have e := congrArg (fun x => q x) (coverCoord_branch g)
        change q (coverCoord g false ⟨g + 2, by omega⟩ ^ 2) = _ at e
        rw [map_pow q (coverCoord g false ⟨g + 2, by omega⟩), map_mul, map_add,
          map_mul, map_mul] at e
        change z y ^ 2 = (t : localCoverRing g j) *
          (z (coordinateIndex g false) * z ⟨1, by omega⟩ +
           z ⟨g, by omega⟩ * z (coordinateIndex g true)) at e
        rw [← ej, ← hr (coordinateIndex g false), ← hr ⟨1, by omega⟩,
          ← hr ⟨g, by omega⟩, ← hr (coordinateIndex g true)] at e
        change w ^ 2 = (t : localCoverRing g j) *
          ((w * (s : localCoverRing g j)) * (w * (a : localCoverRing g j)) +
            (w * (v : localCoverRing g j)) * (w * (u : localCoverRing g j))) at e
        linear_combination e
      have eq2 : v ^ (g + 1) = s * u ^ g := by
        apply Subtype.ext
        change (v : localCoverRing g j) ^ (g + 1) =
          (s : localCoverRing g j) * (u : localCoverRing g j) ^ g
        apply (hw.pow (g + 1)).mul_left_cancel
        have e := congrArg (fun x => q x)
          (coverCoord_power_relation g false (⟨g, by omega⟩ : Fin (g + 3)) (Nat.le_succ g))
        simp only [map_pow, map_mul] at e
        change z ⟨g, by omega⟩ ^ (g + 1) =
          z (coordinateIndex g false) ^ (g + 1 - g) * z (coordinateIndex g true) ^ g at e
        rw [show g + 1 - g = 1 by omega, pow_one, ← hr ⟨g, by omega⟩,
          ← hr (coordinateIndex g false), ← hr (coordinateIndex g true)] at e
        change (w * (v : localCoverRing g j)) ^ (g + 1) =
          (w * (s : localCoverRing g j)) * (w * (u : localCoverRing g j)) ^ g at e
        rw [mul_pow, mul_pow, pow_succ w g] at e
        rw [pow_succ w g]
        linear_combination e
      let b := t * (v * u)
      have hd : s ∣ (1 : P) - b := by
        refine ⟨t * a, ?_⟩
        linear_combination eq1
      have hd' : s ∣ (1 : P) - b ^ (g + 1) := by
        have hh := dvd_trans hd (sub_dvd_pow_sub_pow (1 : P) b (g + 1))
        simpa using hh
      have he : s ∣ b ^ (g + 1) := by
        refine ⟨t ^ (g + 1) * u ^ g * u ^ (g + 1), ?_⟩
        dsimp [b]
        rw [mul_pow, mul_pow, eq2]
        ring
      have hu : IsUnit s := isUnit_iff_dvd_one.mpr (by simpa using dvd_add hd' he)
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      have hv' : (s : localCoverRing g j) * (v : localCoverRing g j) = 1 :=
        congrArg Subtype.val hv
      have e : (v : localCoverRing g j) = w := by
        calc
          (v : localCoverRing g j) = (w * (s : localCoverRing g j)) * v := by rw [hs, one_mul]
          _ = w := by rw [mul_assoc, hv', mul_one]
      exact e ▸ v.property
  have hX : q (AdjoinRoot.of (doubleCoverEquation g familyParameter) X) ∈ P := by
    rw [← hOne]
    change z ⟨1, by omega⟩ ∈ P
    rw [← hr]
    exact P.mul_mem hwP (r _).property
  have hY : q (AdjoinRoot.root (doubleCoverEquation g familyParameter)) ∈ P := by
    rw [← coverChart_coordinate_Y g false]
    change z ⟨g + 2, by omega⟩ ∈ P
    rw [← hr]
    exact P.mul_mem hwP (r _).property
  have hall := chart_map_mem_subring g familyParameter q P hC hX hY
  intro x
  change x ∈ P
  obtain ⟨⟨p, ⟨_, ⟨k, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (coverCoord g false j)) x
  let d : Submonoid.powers (coverCoord g false j) := ⟨coverCoord g false j ^ k, ⟨k, rfl⟩⟩
  change IsLocalization.mk' (localCoverRing g j) p d ∈ P
  have e : IsLocalization.mk' (localCoverRing g j) p d =
      q p * (s : localCoverRing g j) ^ k := by
    apply (hw.pow k).mul_left_cancel
    rw [show w ^ k = q (coverCoord g false j ^ k) from (map_pow q _ _).symm]
    change q (d : chartValueRing g) * IsLocalization.mk' (localCoverRing g j) p d = _
    rw [mul_comm _ (IsLocalization.mk' _ _ _), IsLocalization.mk'_spec]
    change q p = q (coverCoord g false j ^ k) * _
    rw [map_pow, mul_left_comm, ← mul_pow, hs, one_pow, mul_one]
  rw [e]
  exact P.mul_mem (hall p) (P.pow_mem s.property k)

private theorem projectiveAffine_iSup (n : ℕ) :
    ⨆ j : Fin (n + 1), Proj.basicOpen (coordinateGrading n) (MvPolynomial.X j) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' _ _ (fun j => ⟨1, MvPolynomial.isHomogeneous_X ℂ j⟩)
  apply top_unique
  intro p hp
  clear hp
  let P := Algebra.adjoin (↥(coordinateGrading n 0))
    (Set.range (MvPolynomial.X (σ := Fin (n + 1)) (R := ℂ)))
  change p ∈ P
  induction p using MvPolynomial.induction_on with
  | C c => exact P.algebraMap_mem (projectiveConstants (n + 1) c)
  | add p q hp hq => exact P.add_mem hp hq
  | mul_X p i hp => exact P.mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

private noncomputable def relativeAffineCover (n : ℕ) :
    (pullback familyBaseMap (projectiveSpaceToComplex n)).OpenCover where
  I₀ := Fin (n + 1)
  X j := Spec (relativeAffine n j)
  f := relativeAffineInclusion n
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => inferInstanceAs (IsOpenImmersion (relativeAffineInclusion n i))⟩
    let p := pullback.snd familyBaseMap (projectiveSpaceToComplex n)
    have h : p x ∈ ⨆ j : Fin (n + 1), Proj.basicOpen (coordinateGrading n) (MvPolynomial.X j) := by
      rw [projectiveAffine_iSup]
      trivial
    obtain ⟨j, h⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    refine ⟨j, ?_⟩
    change x ∈ Set.range (relativeAffineInclusion n j)
    rw [relativeAffineInclusion_range, projectiveAffineInclusion_range]
    exact h

private theorem coverRelativeRange_preimage (g : ℕ) (j : Fin (g + 3)) (i : Bool)
    (hj : j ≠ coordinateIndex g (!i)) :
    coverToRelativeProjective g ⁻¹' Set.range (relativeAffineInclusion (g + 2) j) =
      chartInclusion g familyParameter i ''
        (PrimeSpectrum.basicOpen (coverCoord g i j) : Set (PrimeSpectrum _)) := by
  have e : coverToRelativeProjective g ≫
      pullback.snd familyBaseMap (projectiveSpaceToComplex (g + 2)) = coverToProjective g := by
    unfold coverToRelativeProjective
    erw [pullback.lift_snd]
  rw [relativeAffineInclusion_range]
  change (coverToRelativeProjective g ≫
    pullback.snd familyBaseMap (projectiveSpaceToComplex (g + 2))) ⁻¹' _ = _
  rw [e]
  exact cover_projectiveRange_preimage g j i hj

private theorem closedImmersion_on_relativeCover (g : ℕ) (j : Fin (g + 3)) :
    IsClosedImmersion ((relativeAffineCover (g + 2)).pullbackHom (coverToRelativeProjective g) j) := by
  let f := coverToRelativeProjective g
  let U := relativeAffineInclusion (g + 2) j
  have transfer {T : Scheme.{0}} (a : T ⟶ Spec (relativeAffine (g + 2) j))
      (b : T ⟶ doubleCover g familyParameter) [IsOpenImmersion b]
      (ha : a ≫ U = b ≫ f) (hb : Set.range b = f ⁻¹' Set.range U)
      (hc : IsClosedImmersion a) :
      IsClosedImmersion ((relativeAffineCover (g + 2)).pullbackHom f j) := by
    have he := isPullback_of_openRanges a b U f ha hb
    change IsClosedImmersion (pullback.snd f U)
    have e := he.flip.isoPullback_hom_snd
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
      he.flip.isoPullback.hom (pullback.snd f U)).mp (e.symm ▸ hc)
  by_cases hj : j = coordinateIndex g true
  · subst j
    have hn : coordinateIndex g true ≠ coordinateIndex g (!true) := by
      intro h
      have e := congrArg Fin.val h
      simp [coordinateIndex] at e
    letI : IsOpenImmersion (chartInclusion g familyParameter true) :=
      (doubleCoverOpenCover g familyParameter).map_prop true
    refine transfer (Spec.map (coverRelativeChartRing g true)) (chartInclusion g familyParameter true)
      (chartInclusion_coverToRelativeProjective g true).symm ?_
      (IsClosedImmersion.spec_of_surjective _ (coverRelativeChart_surjective g true))
    change Set.range (chartInclusion g familyParameter true) =
      coverToRelativeProjective g ⁻¹' Set.range (relativeAffineInclusion (g + 2) (coordinateIndex g true))
    rw [coverRelativeRange_preimage g _ true hn, coverCoord_normalized, PrimeSpectrum.basicOpen_one]
    exact Set.image_univ.symm
  · let k := Spec.map (CommRingCat.ofHom (localCoverMap g j))
    let b := k ≫ chartInclusion g familyParameter false
    letI : IsOpenImmersion k := IsOpenImmersion.of_isLocalization (coverCoord g false j)
    letI : IsOpenImmersion (chartInclusion g familyParameter false) :=
      (doubleCoverOpenCover g familyParameter).map_prop false
    letI : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (k ≫ chartInclusion g familyParameter false))
    refine transfer (Spec.map (localCoverRelativeRing g j)) b ?_ ?_
      (IsClosedImmersion.spec_of_surjective _ (localCoverRelative_surjective g j hj))
    · exact (localCoverRelative_factor g j).symm.trans (Category.assoc _ _ _).symm
    · change Set.range (chartInclusion g familyParameter false ∘ k) =
        coverToRelativeProjective g ⁻¹' Set.range (relativeAffineInclusion (g + 2) j)
      rw [coverRelativeRange_preimage g j false hj, Set.range_comp,
        show Set.range k = _ from PrimeSpectrum.localization_away_comap_range
          (localCoverRing g j) (coverCoord g false j)]

private theorem coverToRelativeProjective_closedImmersion (g : ℕ) :
    IsClosedImmersion (coverToRelativeProjective g) :=
  (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion)
    (relativeAffineCover (g + 2))).mpr (closedImmersion_on_relativeCover g)

private theorem doubleCover_projectiveOver (g : ℕ) :
    ProjectiveOver (doubleCoverProjection g familyParameter) familyBaseMap := by
  refine ⟨g + 2, coverToRelativeProjective g, coverToRelativeProjective_closedImmersion g, ?_⟩
  unfold coverToRelativeProjective
  erw [pullback.lift_fst]

private noncomputable abbrev laurentSpecialization {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) : LaurentPolynomial R →+* LaurentPolynomial S :=
  AddMonoidAlgebra.mapRingHom ℤ f

private theorem laurentSpecialization_C {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) :
    laurentSpecialization f (LaurentPolynomial.C x) = LaurentPolynomial.C (f x) :=
  AddMonoidAlgebra.mapRingHom_single f 0 x

private theorem laurentSpecialization_T {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (k : ℤ) :
    laurentSpecialization f (LaurentPolynomial.T k) = LaurentPolynomial.T k := by
  simpa only [LaurentPolynomial.T, map_one] using AddMonoidAlgebra.mapRingHom_single f k 1

private theorem laurentSpecialization_toLaurent {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) :
    (laurentSpecialization f).comp Polynomial.toLaurent =
      Polynomial.toLaurent.comp (Polynomial.mapRingHom f) := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [RingHom.comp_apply, toLaurent_C, laurentSpecialization_C]
  · simp [RingHom.comp_apply, toLaurent_X, laurentSpecialization_T]

private theorem laurentSpecialization_invert {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) :
    (laurentSpecialization f).comp LaurentPolynomial.invert.toRingHom =
      LaurentPolynomial.invert.toRingHom.comp (laurentSpecialization f) := by
  apply RingHom.ext
  intro p
  change laurentSpecialization f (LaurentPolynomial.invert p) =
    LaurentPolynomial.invert (laurentSpecialization f p)
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      laurentSpecialization_C, laurentSpecialization_T]

private theorem overlapEquation_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) :
    (overlapEquation g a).map (laurentSpecialization f) = overlapEquation g (f a) := by
  rw [overlapEquation_form, overlapEquation_form, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  simp only [overlapBranch, map_mul, map_add, laurentSpecialization_C, laurentSpecialization_T]

private noncomputable abbrev overlapSpecialization {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) :
    doubleCoverOverlap g a →+* doubleCoverOverlap g (f a) :=
  AdjoinRoot.map (laurentSpecialization f) (overlapEquation g a) (overlapEquation g (f a))
    (dvd_of_eq (overlapEquation_map f g a).symm)

private theorem overlapSpecialization_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) :
    (overlapSpecialization f g a).comp (overlapMap g a) =
      (overlapMap g (f a)).comp (doubleCoverChartMap f g a) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, AdjoinRoot.map_of]
    exact congrArg (AdjoinRoot.of (overlapEquation g (f a)))
      (DFunLike.congr_fun (laurentSpecialization_toLaurent f) x)
  · simp only [RingHom.comp_apply, AdjoinRoot.map_root]

private theorem overlapSpecialization_invert {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) :
    (overlapSpecialization f g a).comp (overlapInvert g a) =
      (overlapInvert g (f a)).comp (overlapSpecialization f g a) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, overlapInvert_of, AdjoinRoot.map_of]
    exact congrArg (AdjoinRoot.of (overlapEquation g (f a)))
      (DFunLike.congr_fun (laurentSpecialization_invert f) x)
  · simp only [RingHom.comp_apply, overlapInvert_root, map_mul, AdjoinRoot.map_of,
      AdjoinRoot.map_root, laurentSpecialization_T]

private noncomputable abbrev chartSpecialization {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) :=
  Spec.map (CommRingCat.ofHom (doubleCoverChartMap f g a))

private noncomputable abbrev overlapSpecializationSpec {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) :=
  Spec.map (CommRingCat.ofHom (overlapSpecialization f g a))

private theorem coverMap_specialization {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) (i : Bool) :
    coverMap g (f a) i ≫ chartSpecialization f g a =
      overlapSpecializationSpec f g a ≫ coverMap g a i := by
  unfold coverMap
  cases i <;> simp only [Bool.false_eq_true, if_false, if_true]
  · rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (overlapSpecialization_map f g a).symm
  · rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    change ((overlapInvert g (f a)).comp (overlapMap g (f a))).comp (doubleCoverChartMap f g a) =
      (overlapSpecialization f g a).comp ((overlapInvert g a).comp (overlapMap g a))
    rw [RingHom.comp_assoc, ← overlapSpecialization_map, ← RingHom.comp_assoc,
      ← overlapSpecialization_invert, RingHom.comp_assoc]

private noncomputable def doubleCoverSpecialization {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) :
    doubleCover g (f a) ⟶ doubleCover g a :=
  colimit.desc _ (WidePushoutShape.mkCocone
    (overlapSpecializationSpec f g a ≫ overlapInclusion g a)
    (fun i => chartSpecialization f g a ≫ chartInclusion g a i) (by
      intro i
      change coverMap g (f a) i ≫ (chartSpecialization f g a ≫ chartInclusion g a i) =
        overlapSpecializationSpec f g a ≫ overlapInclusion g a
      rw [← Category.assoc, coverMap_specialization, Category.assoc, coverMap_inclusion]))

private theorem doubleCoverSpecialization_chart {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) (i : Bool) :
    chartInclusion g (f a) i ≫ doubleCoverSpecialization f g a =
      chartSpecialization f g a ≫ chartInclusion g a i :=
  by
    unfold doubleCoverSpecialization
    erw [colimit.ι_desc] <;> rfl

private theorem chartRange_preimage_specialization {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) (i : Bool) :
    doubleCoverSpecialization f g a ⁻¹' Set.range (chartInclusion g a i) =
      Set.range (chartInclusion g (f a) i) := by
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨k, u, hu⟩ := (doubleCoverOpenCover g (f a)).exists_eq y
    change Bool at k
    change ↥(Spec (CommRingCat.of (doubleCoverChart g (f a)))) at u
    change chartInclusion g (f a) k u = y at hu
    subst y
    by_cases h : k = i
    · exact ⟨u, by subst k; rfl⟩
    have hk : i = !k := by cases i <;> cases k <;> first | rfl | contradiction
    subst i
    change (chartInclusion g (f a) k ≫ doubleCoverSpecialization f g a) u ∈
      Set.range (chartInclusion g a !k) at hy
    rw [doubleCoverSpecialization_chart f g a k] at hy
    have hy' : chartInclusion g a k (chartSpecialization f g a u) ∈
        Set.range (overlapInclusion g a) := by
      rw [← coverIntersection]
      cases k
      · exact ⟨⟨_, rfl⟩, hy⟩
      · exact ⟨hy, ⟨_, rfl⟩⟩
    obtain ⟨v, hv⟩ := hy'
    have e : chartInclusion g a k (coverMap g a k v) =
      chartInclusion g a k (chartSpecialization f g a u) := by
      change (coverMap g a k ≫ chartInclusion g a k) v = _
      rw [coverMap_inclusion]
      exact hv
    letI : IsOpenImmersion (chartInclusion g a k) :=
      (doubleCoverOpenCover g a).map_prop k
    have hm : chartSpecialization f g a u ∈ Set.range (coverMap g a k) :=
      ⟨v, (chartInclusion g a k).isOpenEmbedding.injective e⟩
    rw [coverMap_range] at hm
    apply cover_range_of_otherChart
    rw [coverMap_range]
    change AdjoinRoot.of (doubleCoverEquation g (f a)) X ∉ u.asIdeal
    change doubleCoverChartMap f g a (AdjoinRoot.of (doubleCoverEquation g a) X) ∉ u.asIdeal at hm
    rw [AdjoinRoot.map_of] at hm
    change AdjoinRoot.of (doubleCoverEquation g (f a)) (Polynomial.map f X) ∉ u.asIdeal at hm
    simpa only [Polynomial.map_X] using hm
  · rintro x ⟨u, rfl⟩
    change (chartInclusion g (f a) i ≫ doubleCoverSpecialization f g a) u ∈
      Set.range (chartInclusion g a i)
    rw [doubleCoverSpecialization_chart f g a i]
    exact ⟨chartSpecialization f g a u, rfl⟩

private theorem doubleCover_isPullback {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : ℕ) (a : R) :
    IsPullback (doubleCoverSpecialization f g a) (doubleCoverProjection g (f a))
      (doubleCoverProjection g a) (Spec.map (CommRingCat.ofHom f)) := by
  let 𝒰 := doubleCoverOpenCover g a
  apply Scheme.isPullback_of_openCover _ _ _ _ 𝒰
  intro i
  let u := chartInclusion g (f a) i
  let j := chartInclusion g a i
  letI : IsOpenImmersion u := (doubleCoverOpenCover g (f a)).map_prop i
  letI : IsOpenImmersion j := 𝒰.map_prop i
  let H := isPullback_of_openRanges (chartSpecialization f g a) u j
    (doubleCoverSpecialization f g a) (doubleCoverSpecialization_chart f g a i).symm
    (chartRange_preimage_specialization f g a i).symm
  change IsPullback (pullback.snd (doubleCoverSpecialization f g a) j)
    (pullback.fst (doubleCoverSpecialization f g a) j ≫ doubleCoverProjection g (f a))
    (j ≫ doubleCoverProjection g a) (Spec.map (CommRingCat.ofHom f))
  erw [doubleCoverProjection_ι g a (some i)]
  have hc := (doubleCoverChart_isPullback f g a).flip
  have h1 := H.flip.isoPullback_hom_snd
  have h2 := H.flip.isoPullback_hom_fst
  have hh : H.flip.isoPullback.hom ≫
      (pullback.fst (doubleCoverSpecialization f g a) j ≫ doubleCoverProjection g (f a)) =
      chartProjection g (f a) := by
    rw [← Category.assoc, h2]
    exact doubleCoverProjection_ι g (f a) (some i)
  refine hc.of_iso H.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa using h1
  · simpa using hh.symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem doubleCover_irreducible_of_charts {R : Type} [CommRing R] (g : ℕ) (a : R)
    [IrreducibleSpace (PrimeSpectrum (doubleCoverChart g a))]
    (hX : ¬ IsNilpotent (AdjoinRoot.of (doubleCoverEquation g a) X)) :
    IrreducibleSpace (doubleCover g a) := by
  let D : Set (Spec (CommRingCat.of (doubleCoverChart g a))) :=
    (PrimeSpectrum.basicOpen (AdjoinRoot.of (doubleCoverEquation g a) X)).carrier
  have hD : D.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro e
    apply hX
    apply (PrimeSpectrum.basicOpen_eq_bot_iff _).mp
    apply TopologicalSpace.Opens.ext
    exact e
  have hd : Dense D := (PrimeSpectrum.basicOpen (AdjoinRoot.of (doubleCoverEquation g a) X)).isOpen.dense hD
  let l := chartInclusion g a false
  let r := chartInclusion g a true
  have hrl : r '' D ⊆ Set.range l := by
    rintro _ ⟨q, hq, rfl⟩
    apply cover_range_of_otherChart g a true
    rw [coverMap_range]
    exact hq
  have hr : Set.range r ⊆ closure (Set.range l) := by
    have e : Set.range r = r '' closure D := by
      rw [hd.closure_eq, Set.image_univ]
    rw [e]
    exact (image_closure_subset_closure_image r.continuous).trans (closure_mono hrl)
  have hc : closure (Set.range l) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, q, hq⟩ := (doubleCoverOpenCover g a).exists_eq x
    change chartInclusion g a i q = x at hq
    rw [← hq]
    cases i
    · exact subset_closure ⟨q, rfl⟩
    · exact hr ⟨q, rfl⟩
  rw [irreducibleSpace_def]
  change IsIrreducible (Set.univ : Set (doubleCover g a))
  rw [← hc, ← Set.image_univ]
  letI : IrreducibleSpace (Spec (CommRingCat.of (doubleCoverChart g a))) := inferInstanceAs (IrreducibleSpace (PrimeSpectrum (doubleCoverChart g a)))
  exact ((IrreducibleSpace.isIrreducible_univ _).image l l.continuous.continuousOn).closure

private theorem coverChart_coordinate_not_nilpotent {R : Type} [CommRing R] [IsDomain R]
    (g : ℕ) (a : R) : ¬ IsNilpotent (AdjoinRoot.of (doubleCoverEquation g a) X) := by
  have h : (doubleCoverEquation g a).degree = 2 := by
    unfold doubleCoverEquation
    rw [degree_sub_eq_left_of_degree_lt]
    · simp
    · exact lt_of_le_of_lt degree_C_le (by simp)
  have hi := AdjoinRoot.of.injective_of_degree_ne_zero (f := doubleCoverEquation g a) (by rw [h]; norm_num)
  rintro ⟨n, hn⟩
  apply pow_ne_zero n (Polynomial.X_ne_zero (R := R))
  apply hi
  rw [map_pow, hn, map_zero]

private theorem doubleCover_irreducible {K : Type} [Field K] [CharZero K] (g : ℕ) (a : K)
    (ha : a ≠ 0) : IrreducibleSpace (doubleCover g a) := by
  letI : IsDomain (doubleCoverChart g a) := doubleCoverChart_isDomain g ha
  exact doubleCover_irreducible_of_charts g a (coverChart_coordinate_not_nilpotent g a)

private theorem doubleLine_chart_irreducible {K : Type} [Field K] (g : ℕ) :
    IrreducibleSpace (PrimeSpectrum (doubleCoverChart g (0 : K))) := by
  unfold doubleCoverChart
  rw [doubleCoverEquation_zero]
  change IrreducibleSpace (PrimeSpectrum (doubleLineRing K))
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical, ← doubleLineReduction_kernel]
  exact RingHom.ker_isPrime _

private theorem doubleLine_irreducible {K : Type} [Field K] (g : ℕ) :
    IrreducibleSpace (doubleCover g (0 : K)) := by
  letI := doubleLine_chart_irreducible (K := K) g
  exact doubleCover_irreducible_of_charts g 0 (coverChart_coordinate_not_nilpotent g (0 : K))

private theorem doubleCover_geometricallyIrreducible {K : Type} [Field K] [CharZero K]
    (g : ℕ) (a : K) (ha : a ≠ 0) : GeometricallyIrreducible (doubleCoverProjection g a) := by
  rw [GeometricallyIrreducible.eq_geometrically]
  intro L _ y Z fst snd h
  let m : CommRingCat.of K ⟶ CommRingCat.of L := (Spec.fullyFaithful.preimage y).unop
  have e : Spec.map (CommRingCat.ofHom m.hom) = y := Spec.fullyFaithful.map_preimage _
  rw [← e] at h
  have hm : Function.Injective m.hom := RingHom.injective _
  letI : CharZero L := ⟨fun j k hj => by
    have hh : m.hom (j : K) = m.hom (k : K) := by simpa only [map_natCast] using hj
    exact Nat.cast_injective (hm hh)⟩
  let E := (doubleCover_isPullback m.hom g a).isoPullback ≪≫ h.isoPullback.symm
  letI := doubleCover_irreducible g (m.hom a) (fun hz => ha (hm (hz.trans (map_zero _).symm)))
  exact E.hom.homeomorph.surjective.irreducibleSpace E.hom.continuous

private theorem zeroFiber_isPullback (g : ℕ) :
    ∃ f : doubleCover g (0 : ℂ) ⟶ doubleCover g familyParameter,
      IsPullback f (doubleCoverProjection g (0 : ℂ))
        (doubleCoverProjection g familyParameter) zeroSection := by
  have he : (Polynomial.evalRingHom (0 : ℂ)) familyParameter = 0 := by simp [familyParameter]
  have h : ∃ f : doubleCover g ((Polynomial.evalRingHom (0 : ℂ)) familyParameter) ⟶
      doubleCover g familyParameter, IsPullback f
        (doubleCoverProjection g ((Polynomial.evalRingHom (0 : ℂ)) familyParameter))
        (doubleCoverProjection g familyParameter) zeroSection :=
    ⟨_, doubleCover_isPullback (Polynomial.evalRingHom (0 : ℂ)) g familyParameter⟩
  rwa [he] at h

private theorem zeroFiber_projective (g : ℕ) :
    ProjectiveOver (pullback.snd (doubleCoverProjection g familyParameter) zeroSection)
      (𝟙 complexPoint) := by
  simpa only [zeroSection_comp] using projectiveOver_pullback (doubleCover_projectiveOver g) zeroSection

private theorem zeroFiber_irreducible (g : ℕ) :
    IrreducibleSpace (pullback (doubleCoverProjection g familyParameter) zeroSection : Scheme) := by
  obtain ⟨_, h⟩ := zeroFiber_isPullback g
  letI := doubleLine_irreducible (K := ℂ) g
  let f := h.isoPullback.hom
  exact f.homeomorph.surjective.irreducibleSpace f.continuous

private noncomputable def familyResidueRingHom (x : familyBase) :
    Polynomial ℂ →+* familyBase.residueField x :=
  letI : x.asIdeal.IsPrime := x.isPrime
  ((Scheme.Spec.residueFieldIso (CommRingCat.of (Polynomial ℂ)) x).inv.hom).comp
    (algebraMap (Polynomial ℂ) x.asIdeal.ResidueField)

private theorem familyResidueRingHom_spec (x : familyBase) :
    Spec.map (CommRingCat.ofHom (familyResidueRingHom x)) = familyBase.fromSpecResidueField x := by
  have h := Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField
    (CommRingCat.of (Polynomial ℂ)) x
  rw [← Spec.map_comp] at h
  exact h

private theorem familyResidueRingHom_parameter_ne_zero (x : familyBase)
    (hx : x ∈ PrimeSpectrum.basicOpen (X : Polynomial ℂ)) :
    familyResidueRingHom x familyParameter ≠ 0 := by
  letI : x.asIdeal.IsPrime := x.isPrime
  let r := (Scheme.Spec.residueFieldIso (CommRingCat.of (Polynomial ℂ)) x).inv.hom
  intro h
  apply residueParameter_ne_zero x hx
  apply r.injective
  change r (algebraMap (Polynomial ℂ) x.asIdeal.ResidueField familyParameter) = r 0
  rw [map_zero]
  exact h

private theorem generalFiber_geometricallyIrreducible (g : ℕ) (x : familyBase)
    (hx : x ∈ PrimeSpectrum.basicOpen (X : Polynomial ℂ)) :
    GeometricallyIrreducible ((doubleCoverProjection g familyParameter).fiberToSpecResidueField x) := by
  let f := familyResidueRingHom x
  let m := f.comp (C : ℂ →+* Polynomial ℂ)
  letI : CharZero (familyBase.residueField x) := ⟨fun j k hj => by
    have hh : m (j : ℂ) = m (k : ℂ) := by simpa only [map_natCast] using hj
    exact Nat.cast_injective (m.injective hh)⟩
  have H := doubleCover_isPullback f g familyParameter
  change IsPullback _ _ _ (Spec.map (CommRingCat.ofHom (familyResidueRingHom x))) at H
  rw [familyResidueRingHom_spec] at H
  have hh := H.isoPullback_hom_snd
  change GeometricallyIrreducible (pullback.snd _ _)
  apply MorphismProperty.of_isPullback (P := @GeometricallyIrreducible)
    (IsPullback.of_horiz_isIso (show CommSq H.isoPullback.inv (pullback.snd _ _)
      (doubleCoverProjection g (f familyParameter)) (𝟙 _) from ⟨by
        calc
          H.isoPullback.inv ≫ doubleCoverProjection g (f familyParameter) =
              H.isoPullback.inv ≫ (H.isoPullback.hom ≫ pullback.snd _ _) :=
            congrArg (fun k => H.isoPullback.inv ≫ k) hh.symm
          _ = pullback.snd _ _ ≫ 𝟙 _ := by simp⟩))
  exact doubleCover_geometricallyIrreducible g _ (familyResidueRingHom_parameter_ne_zero x hx)

end OMA



namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933 Polynomial Finsupp
open scoped LaurentPolynomial

private noncomputable def quadraticCoordinates {A : Type} [CommRing A] [Nontrivial A]
    {F : A[X]} (h : F.Monic) (d : F.natDegree = 2) : AdjoinRoot F ≃ₗ[A] A × A :=
  let p := AdjoinRoot.powerBasis' h
  let hd : p.dim = 2 := (AdjoinRoot.powerBasis'_dim h).trans d
  (p.basis.reindex (finCongr hd)).equivFun.trans (LinearEquiv.finTwoArrow A A)

private theorem quadraticCoordinates_symm {A : Type} [CommRing A] [Nontrivial A]
    {F : A[X]} (h : F.Monic) (d : F.natDegree = 2) (u v : A) :
    (quadraticCoordinates h d).symm (u, v) =
      AdjoinRoot.of F u + AdjoinRoot.of F v * AdjoinRoot.root F := by
  rw [quadraticCoordinates, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
  simp [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
    Algebra.smul_def, AdjoinRoot.algebraMap_eq]

private noncomputable def polynomialCoefficients {K : Type} [Field K] :
    K[X] ≃ₗ[K] (ℕ →₀ K) :=
  (({ toAddEquiv := (Polynomial.toFinsuppIso K).toAddEquiv
      map_smul' := Polynomial.toFinsupp_smul } : K[X] ≃ₗ[K] AddMonoidAlgebra K ℕ)).trans
    (AddMonoidAlgebra.coeffLinearEquiv K)

private noncomputable def exponentMap {K : Type} [Field K] (e : ℕ → ℤ) :
    K[X] →ₗ[K] (ℤ →₀ K) :=
  (Finsupp.lmapDomain K K e).comp polynomialCoefficients.toLinearMap

private theorem exponentMap_monomial {K : Type} [Field K] (e : ℕ → ℤ)
    (j : ℕ) (c : K) :
    exponentMap e (monomial j c) = Finsupp.single (e j) c := by
  change Finsupp.mapDomain e ((monomial j c).toFinsupp.coeff) = _
  rw [Polynomial.toFinsupp_monomial]
  change Finsupp.mapDomain e (Finsupp.single j c) = _
  rw [Finsupp.mapDomain_single]

private theorem exponentMap_toLaurent {K : Type} [Field K] (p : K[X]) :
    exponentMap (fun j => (j : ℤ)) p = (toLaurent p).coeff := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    change _ = AddMonoidAlgebra.coeff (toLaurent p) + AddMonoidAlgebra.coeff (toLaurent q)
    rw [hp, hq]
  | monomial j c =>
    rw [exponentMap_monomial]
    conv => rhs; arg 1; rw [← C_mul_X_pow_eq_monomial, map_mul, toLaurent_C, toLaurent_X_pow]
    change _ = (AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single (j : ℤ) 1).coeff
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rfl

private theorem exponentMap_invert {K : Type} [Field K] (k : ℤ) (p : K[X]) :
    exponentMap (fun j => -(j : ℤ) + k) p =
      (LaurentPolynomial.invert (toLaurent p) * LaurentPolynomial.T k).coeff := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, add_mul]
    change _ = AddMonoidAlgebra.coeff _ + AddMonoidAlgebra.coeff _
    rw [hp, hq]
    rfl
  | monomial j c =>
    rw [exponentMap_monomial]
    conv => rhs; arg 1; rw [← C_mul_X_pow_eq_monomial, map_mul, toLaurent_C,
      toLaurent_X_pow, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      mul_assoc, ← LaurentPolynomial.T_add]
    change _ = (AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single (-(j : ℤ) + k) 1).coeff
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rfl

private theorem exponentMap_range {K : Type} [Field K] (e : ℕ → ℤ) :
    LinearMap.range (exponentMap (K := K) e) = LinearMap.range (Finsupp.lmapDomain K K e) := by
  rw [exponentMap, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933 Polynomial Finsupp
open scoped LaurentPolynomial

private noncomputable def coverChartCoordinates {K : Type} [Field K] (g : ℕ) (a : K) :
    doubleCoverChart g a ≃ₗ[Polynomial K] Polynomial K × Polynomial K :=
  quadraticCoordinates (doubleCoverEquation_monic g a) (by
    rw [doubleCoverEquation, natDegree_X_pow_sub_C])

private theorem overlap_monic {K : Type} [Field K] (g : ℕ) (a : K) :
    (overlapEquation g a).Monic := by
  rw [overlapEquation_form]
  exact monic_X_pow_sub_C _ (by decide)

private noncomputable def coverOverlapCoordinates {K : Type} [Field K] (g : ℕ) (a : K) :
    doubleCoverOverlap g a ≃ₗ[LaurentPolynomial K] LaurentPolynomial K × LaurentPolynomial K :=
  quadraticCoordinates (overlap_monic g a) (by
    rw [overlapEquation_form, natDegree_X_pow_sub_C])

private noncomputable def coverOverlapsCoefficients {K : Type} [Field K] (g : ℕ) (a : K) :
    doubleCoverOverlap g a ≃ₗ[K] (ℤ →₀ K) × (ℤ →₀ K) :=
  ((coverOverlapCoordinates g a).restrictScalars K).trans
    (LinearEquiv.prodCongr (AddMonoidAlgebra.coeffLinearEquiv K)
      (AddMonoidAlgebra.coeffLinearEquiv K))

private noncomputable def coverRestriction {K : Type} [Field K] (g : ℕ) (a : K) (i : Bool) :
    doubleCoverChart g a →+* doubleCoverOverlap g a :=
  if i then (overlapInvert g a).comp (overlapMap g a) else overlapMap g a

private theorem coverRestriction_coordinates {K : Type} [Field K] (g : ℕ) (a : K)
    (i : Bool) (u v : Polynomial K) :
    coverOverlapsCoefficients g a
        (coverRestriction g a i ((coverChartCoordinates g a).symm (u, v))) =
      (exponentMap (fun j => if i then -(j : ℤ) else j) u,
       exponentMap (fun j => if i then -(j : ℤ) - g - 1 else j) v) := by
  have hc (p q : LaurentPolynomial K) :
      coverOverlapsCoefficients g a
        (AdjoinRoot.of (overlapEquation g a) p +
          AdjoinRoot.of (overlapEquation g a) q * AdjoinRoot.root (overlapEquation g a)) =
        (p.coeff, q.coeff) := by
    change _ = _
    unfold coverOverlapsCoefficients
    rw [LinearEquiv.trans_apply]
    change (LinearEquiv.prodCongr (AddMonoidAlgebra.coeffLinearEquiv K)
      (AddMonoidAlgebra.coeffLinearEquiv K))
      (coverOverlapCoordinates g a (AdjoinRoot.of _ p + AdjoinRoot.of _ q * AdjoinRoot.root _)) = _
    have he : (coverOverlapCoordinates g a).symm (p, q) =
        AdjoinRoot.of _ p + AdjoinRoot.of _ q * AdjoinRoot.root _ :=
      quadraticCoordinates_symm _ _ _ _
    rw [← he, LinearEquiv.apply_symm_apply]
    rfl
  have hchart : (coverChartCoordinates g a).symm (u, v) =
      AdjoinRoot.of _ u + AdjoinRoot.of _ v * AdjoinRoot.root _ :=
    quadraticCoordinates_symm _ _ _ _
  rw [hchart]
  cases i
  · change coverOverlapsCoefficients g a (overlapMap g a _) = _
    rw [map_add, map_mul, AdjoinRoot.map_of, AdjoinRoot.map_of, AdjoinRoot.map_root, hc]
    simp only [Bool.false_eq_true, if_false, exponentMap_toLaurent]
  · change coverOverlapsCoefficients g a (overlapInvert g a (overlapMap g a _)) = _
    rw [map_add, map_mul, AdjoinRoot.map_of, AdjoinRoot.map_of, AdjoinRoot.map_root,
      map_add, map_mul, overlapInvert_of, overlapInvert_of, overlapInvert_root,
      ← mul_assoc, ← map_mul, hc]
    have h₀ := exponentMap_invert (0 : ℤ) u
    rw [LaurentPolynomial.T_zero, mul_one] at h₀
    have he : (fun j : ℕ => -(j : ℤ) - g - 1) = (fun j : ℕ => -(j : ℤ) + (-(g : ℤ) - 1)) := by
      funext j
      omega
    simp only [↓reduceIte, he, exponentMap_invert, add_zero] at h₀ ⊢
    rw [h₀]

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933

private theorem chart_sections_preimage
    {X : Scheme.{0}} {A : CommRingCat.{0}} (j : Spec A ⟶ X)
    [IsOpenImmersion j] (W : X.Opens) (h : j ''ᵁ ⊤ = W) : j ⁻¹ᵁ W = ⊤ := by
  subst W
  simpa using j.preimage_opensRange

private noncomputable def chartSections
    {X : Scheme.{0}} {A : CommRingCat.{0}} (j : Spec A ⟶ X)
    [IsOpenImmersion j] (W : X.Opens) (h : j ''ᵁ ⊤ = W) : Γ(X, W) ≅ A :=
  h ▸ (j.appIso ⊤ ≪≫ Scheme.ΓSpecIso A)

private theorem chartSections_hom
    {X : Scheme.{0}} {A : CommRingCat.{0}} (j : Spec A ⟶ X)
    [IsOpenImmersion j] (W : X.Opens) (h : j ''ᵁ ⊤ = W) :
    (chartSections j W h).hom =
      j.appLE W ⊤ (le_of_eq (chart_sections_preimage j W h).symm) ≫
      (Scheme.ΓSpecIso A).hom := by
  subst W
  rw [chartSections, Iso.trans_hom, Scheme.Hom.appIso_hom']


private theorem chart_appLE_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (V : Y.Opens) (W : X.Opens) (a : V ≤ g ⁻¹ᵁ U)
    (b : W ≤ f ⁻¹ᵁ V) :
    g.appLE U V a ≫ f.appLE V W b = (f ≫ g).appLE U W
      (by rw [Scheme.Hom.comp_preimage]; exact b.trans ((TopologicalSpace.Opens.map f.base).monotone a)) := by
  rw [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.comp_appLE]

private theorem scheme_spec_appTop_toRing {A L : CommRingCat.{0}} (ρ : A ⟶ L) :
    (Spec.map ρ).appTop ≫ (Scheme.ΓSpecIso L).hom = (Scheme.ΓSpecIso A).hom ≫ ρ := by
  calc
    _ = (Scheme.ΓSpecIso A).hom ≫
        (((Scheme.ΓSpecIso A).inv ≫ (Spec.map ρ).appTop) ≫ (Scheme.ΓSpecIso L).hom) := by
      simp
    _ = _ := by rw [← Scheme.ΓSpecIso_inv_naturality]; simp

private theorem chartSections_restriction
    {X : Scheme.{0}} {A L : CommRingCat.{0}}
    (j : Spec A ⟶ X) (m : Spec L ⟶ X) [IsOpenImmersion j] [IsOpenImmersion m]
    (U W : X.Opens) (hU : j ''ᵁ ⊤ = U) (hW : m ''ᵁ ⊤ = W) (le : W ≤ U)
    (ρ : A ⟶ L) (hm : Spec.map ρ ≫ j = m) :
    X.presheaf.map (homOfLE le).op ≫ (chartSections m W hW).hom =
      (chartSections j U hU).hom ≫ ρ := by
  rw [chartSections_hom, ← Category.assoc, Scheme.Hom.map_appLE, chartSections_hom]
  have hs : m.appLE U ⊤ (by rw [← hm, Scheme.Hom.comp_preimage, chart_sections_preimage j U hU]; simp) =
      j.appLE U ⊤ (le_of_eq (chart_sections_preimage j U hU).symm) ≫
        (Spec.map ρ).appTop := by
    subst m
    symm
    exact chart_appLE_comp (Spec.map ρ) j U ⊤ ⊤ _ (by simp)
  rw [hs, Category.assoc, scheme_spec_appTop_toRing, Category.assoc]

private theorem chartSections_algebra
    {X : Scheme.{0}} {K L : CommRingCat.{0}} [Algebra K L]
    (f : X ⟶ Spec K) (m : Spec L ⟶ X) [IsOpenImmersion m]
    (W : X.Opens) (hW : m ''ᵁ ⊤ = W)
    (hm : m ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    letI := sectionAlgebra f W
    ∀ c : K, (chartSections m W hW).hom.hom (algebraMap K Γ(X, W) c) = algebraMap K L c := by
  have he : f.appLE ⊤ W (by simp) ≫
      m.appLE W ⊤ (le_of_eq (chart_sections_preimage m W hW).symm) =
      (m ≫ f).appTop := by
    exact chart_appLE_comp m f ⊤ W ⊤ _ _
  have hc : ((Scheme.ΓSpecIso K).inv ≫ f.appLE ⊤ W (by simp)) ≫ (chartSections m W hW).hom =
      CommRingCat.ofHom (algebraMap K L) := by
    calc
      _ = (Scheme.ΓSpecIso K).inv ≫ (m ≫ f).appTop ≫ (Scheme.ΓSpecIso L).hom := by
        rw [← he, chartSections_hom]
        simp only [Category.assoc]
      _ = _ := by rw [hm, ← Scheme.ΓSpecIso_inv_naturality_assoc]; simp
  intro c
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) c

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933 Polynomial Finsupp
open scoped LaurentPolynomial

private noncomputable def commRingIsoEquiv {A B : CommRingCat.{0}} (e : A ≅ B) : A ≃+* B where
  __ := e.hom.hom
  invFun := e.inv.hom
  left_inv x := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e.hom_inv_id) x
  right_inv x := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e.inv_hom_id) x

private theorem cech_quotient_of_images {K M A B : Type} [Field K] [AddCommGroup M]
    [Module K M] (g : ℕ) (E : M ≃ₗ[K] (ℤ →₀ K) × (ℤ →₀ K))
    (u : A → M) (v : B → M)
    (hu : Set.range (E ∘ u) = Set.range
      ((exponentMap (fun j => (j : ℤ))).prodMap (exponentMap (fun j => (j : ℤ)))))
    (hv : Set.range (E ∘ v) = Set.range
      ((exponentMap (fun j => -(j : ℤ))).prodMap (exponentMap (fun j => -(j : ℤ) - g - 1)))) :
    Nonempty ((M ⧸ Submodule.span K (Set.range u ∪ Set.range v)) ≃ₗ[K] (Fin g → K)) := by
  let B₀ := Submodule.span K (Set.range u ∪ Set.range v)
  let P := LinearMap.range (Finsupp.lmapDomain K K (fun j : ℕ => (j : ℤ)))
  let Q := LinearMap.range (Finsupp.lmapDomain K K (fun j : ℕ => -(j : ℤ) - g - 1))
  let N := LinearMap.range (Finsupp.lmapDomain K K (fun j : ℕ => -(j : ℤ)))
  have htop : P ⊔ N = ⊤ := by
    have h (e : ℕ → ℤ) :
        LinearMap.range (Finsupp.lmapDomain K K e) = Finsupp.supported K K (Set.range e) := by
      rw [← Submodule.map_top, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported, Set.image_univ]
    have hr : Set.range (fun j : ℕ => (j : ℤ)) ∪ Set.range (fun j : ℕ => -(j : ℤ)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro j
      by_cases hj : 0 ≤ j
      · exact Or.inl ⟨j.toNat, by dsimp; omega⟩
      · exact Or.inr ⟨(-j).toNat, by dsimp; omega⟩
    dsimp only [P, N]
    rw [h, h, ← Finsupp.supported_union, hr, Finsupp.supported_univ]
  have himage : B₀.map E.toLinearMap = (⊤ : Submodule K (ℤ →₀ K)).prod (P ⊔ Q) := by
    unfold B₀
    rw [Submodule.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    change Submodule.span K (Set.range (E ∘ u) ∪ Set.range (E ∘ v)) = _
    rw [hu, hv, Submodule.span_union, ← LinearMap.coe_range, ← LinearMap.coe_range,
      Submodule.span_eq, Submodule.span_eq, LinearMap.range_prodMap, LinearMap.range_prodMap,
      exponentMap_range, exponentMap_range, exponentMap_range,
      Submodule.prod_sup_prod]
    change (P ⊔ N).prod (P ⊔ Q) = _
    rw [htop]
  let φ := (P ⊔ Q).mkQ.comp ((LinearMap.snd K (ℤ →₀ K) (ℤ →₀ K)).comp E.toLinearMap)
  have hker : B₀ = φ.ker := by
    ext x
    change x ∈ B₀ ↔ (P ⊔ Q).mkQ (E x).2 = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have h : E x ∈ B₀.map E.toLinearMap ↔ x ∈ B₀ := by
      constructor
      · rintro ⟨y, hy, he⟩
        exact (E.injective he) ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    rw [himage, Submodule.mem_prod] at h
    simpa only [Submodule.mem_top, true_and] using h.symm
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨y, hy⟩ := (P ⊔ Q).mkQ_surjective x
    exact ⟨E.symm (0, y), by change (P ⊔ Q).mkQ (E (E.symm (0, y))).2 = _; rw [E.apply_symm_apply, hy]⟩
  obtain ⟨J⟩ := cechTwist (K := K) g
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans ((φ.quotKerEquivOfSurjective hsurj).trans J)⟩

private theorem doubleCover_hasGenus {K : Type} [Field K] (g : ℕ) (a : K)
    {X : Scheme.{0}} (e : doubleCover g a ≅ X) (f : X ⟶ Spec (CommRingCat.of K))
    (hf : e.hom ≫ f = doubleCoverProjection g a) : HasGenus f g := by
  let j (i : Bool) := chartInclusion g a i ≫ e.hom
  let m := overlapInclusion g a ≫ e.hom
  letI (i : Bool) : IsOpenImmersion (chartInclusion g a i) := (doubleCoverOpenCover g a).map_prop i
  letI : IsOpenImmersion (overlapInclusion g a) := by
    rw [← coverMap_inclusion g a false]
    infer_instance
  letI (i : Bool) : IsOpenImmersion (j i) := inferInstanceAs (IsOpenImmersion (chartInclusion g a i ≫ e.hom))
  letI : IsOpenImmersion m := inferInstanceAs (IsOpenImmersion (overlapInclusion g a ≫ e.hom))
  let U := (j false).opensRange
  let V := (j true).opensRange
  let W := U ⊓ V
  have hj (i : Bool) : Set.range (j i) = e.hom '' Set.range (chartInclusion g a i) := by
    rw [← Set.range_comp]
    rfl
  have hm : Set.range m = e.hom '' Set.range (overlapInclusion g a) := by
    rw [← Set.range_comp]
    rfl
  have hW : m ''ᵁ ⊤ = W := by
    rw [show m ''ᵁ ⊤ = m.opensRange by simp]
    apply TopologicalSpace.Opens.ext
    change Set.range m = Set.range (j false) ∩ Set.range (j true)
    have hi : Function.Injective (fun x => e.hom x) := e.hom.homeomorph.injective
    rw [hm, hj, hj, ← Set.image_inter hi, coverIntersection]
  have hUV : U ⊔ V = ⊤ := by
    apply TopologicalSpace.Opens.ext
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y, rfl⟩ := e.hom.homeomorph.surjective x
    obtain ⟨i, z, hz⟩ := (doubleCoverOpenCover g a).exists_eq y
    change chartInclusion g a i z = y at hz
    have hy : e.hom y ∈ Set.range (j i) := ⟨z, congrArg (fun w => e.hom w) hz⟩
    change e.hom y ∈ Set.range (j false) ∪ Set.range (j true)
    cases i
    · exact Or.inl hy
    · exact Or.inr hy
  refine ⟨U, V, isAffineOpen_opensRange _, isAffineOpen_opensRange _, hUV, ?_⟩
  letI := sectionAlgebra f W
  have hmf : m ≫ f = overlapProjection g a := by
    change (overlapInclusion g a ≫ e.hom) ≫ f = _
    rw [Category.assoc, hf]
    exact doubleCoverProjection_ι g a none
  let D := AlgEquiv.ofRingEquiv (f := commRingIsoEquiv (chartSections m W hW))
    (chartSections_algebra f m W hW hmf)
  let E := D.toLinearEquiv.trans (coverOverlapsCoefficients g a)
  let rU := (X.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op).hom
  let rV := (X.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op).hom
  have hr (i : Bool) (d : W ≤ (j i).opensRange) :
      Set.range (E ∘ (X.presheaf.map (homOfLE d).op).hom) = Set.range
        ((exponentMap (fun j => if i then -(j : ℤ) else j)).prodMap
          (exponentMap (fun j => if i then -(j : ℤ) - g - 1 else j))) := by
    have hj' : j i ''ᵁ ⊤ = (j i).opensRange := by simp
    have hc : Spec.map (CommRingCat.ofHom (coverRestriction g a i)) ≫ j i = m := by
      have hh : Spec.map (CommRingCat.ofHom (coverRestriction g a i)) = coverMap g a i := by
        cases i <;> rfl
      rw [hh]
      change coverMap g a i ≫ chartInclusion g a i ≫ e.hom = _
      rw [← Category.assoc, coverMap_inclusion]
    have hr' := chartSections_restriction (j i) m _ W hj' hW d _ hc
    let J := commRingIsoEquiv (chartSections (j i) _ hj')
    have hl (x : Γ(X, (j i).opensRange)) :
        E ((X.presheaf.map (homOfLE d).op).hom x) =
          coverOverlapsCoefficients g a (coverRestriction g a i (J x)) := by
      exact congrArg (coverOverlapsCoefficients g a)
        (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr') x)
    have hcalc (p : Polynomial K × Polynomial K) :
        E ((X.presheaf.map (homOfLE d).op).hom (J.symm ((coverChartCoordinates g a).symm p))) =
          ((exponentMap (fun j => if i then -(j : ℤ) else j)).prodMap
            (exponentMap (fun j => if i then -(j : ℤ) - g - 1 else j))) p := by
      rw [hl, J.apply_symm_apply]
      exact coverRestriction_coordinates g a i p.1 p.2
    have hs : Function.Surjective (fun p => J.symm ((coverChartCoordinates g a).symm p)) :=
      J.symm.surjective.comp (coverChartCoordinates g a).symm.surjective
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨p, rfl⟩ := hs z
      exact ⟨p, (hcalc p).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, hcalc p⟩
  obtain ⟨F⟩ := cech_quotient_of_images g E rU rV
    (by simpa only [Bool.false_eq_true, if_false] using hr false inf_le_left)
    (by simpa only [if_true] using hr true inf_le_right)
  exact ⟨Module.Finite.of_surjective F.symm.toLinearMap F.symm.surjective, by
    simpa using F.finrank_eq⟩

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933 Polynomial

private theorem generalFiber_hasGenus (g : ℕ) (x : familyBase) :
    HasGenus ((doubleCoverProjection g familyParameter).fiberToSpecResidueField x) g := by
  let f := familyResidueRingHom x
  have H := doubleCover_isPullback f g familyParameter
  change IsPullback _ _ _ (Spec.map (CommRingCat.ofHom (familyResidueRingHom x))) at H
  rw [familyResidueRingHom_spec] at H
  exact doubleCover_hasGenus g (f familyParameter) H.isoPullback _ H.isoPullback_hom_snd

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933 Polynomial

private theorem doubleLineChart_homeomorph {K : Type} [Field K] :
    IsHomeomorph (PrimeSpectrum.comap (doubleLineReduction (R := K))) := by
  apply PrimeSpectrum.isHomeomorph_comap
  · intro x
    obtain ⟨y, hy⟩ := doubleLineReduction_surjective x
    exact ⟨1, by decide, y, by simpa only [pow_one] using hy⟩
  · exact doubleLineReduction_kernel.le

private theorem schemeKrullDim_eq (Y : Scheme.{0}) :
    topologicalKrullDim Y = Order.krullDim Y := by
  exact Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints

private theorem doubleLineChart_dim {K : Type} [Field K] (g : ℕ) :
    topologicalKrullDim (Spec (CommRingCat.of (doubleCoverChart g (0 : K)))) = 1 := by
  unfold doubleCoverChart
  rw [doubleCoverEquation_zero]
  change topologicalKrullDim (PrimeSpectrum (doubleLineRing K)) = 1
  rw [← (doubleLineChart_homeomorph (K := K)).topologicalKrullDim_eq _,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField K)

private theorem doubleLine_dim {K : Type} [Field K] (g : ℕ) :
    topologicalKrullDim (doubleCover g (0 : K)) = 1 := by
  let U := doubleCoverOpenCover g (0 : K)
  have hU (i : Bool) : topologicalKrullDim (U.X i) = 1 := doubleLineChart_dim g
  apply le_antisymm
  · rw [schemeKrullDim_eq, Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro x
    obtain ⟨y, hy⟩ := U.covers x
    rw [← hy, coheight_eq_of_isOpenImmersion]
    rw [← hU (U.idx x), schemeKrullDim_eq, Order.krullDim_eq_iSup_coheight]
    exact le_iSup (fun z : U.X (U.idx x) => (Order.coheight z : WithBot ℕ∞)) y
  · rw [← hU false]
    letI : IsOpenImmersion (U.f false) := U.map_prop false
    exact (U.f false).isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem zeroFiber_dim (g : ℕ) :
    topologicalKrullDim (pullback (doubleCoverProjection g familyParameter) zeroSection : Scheme) = 1 := by
  obtain ⟨_, h⟩ := zeroFiber_isPullback g
  exact (h.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.trans
    (doubleLine_dim g)

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933 Polynomial

private noncomputable def branchMonic {K : Type} [Field K] (g : ℕ) : K[X] :=
  if g = 0 then X else branch g

private def branchScalar {K : Type} [Field K] (g : ℕ) : K :=
  if g = 0 then 2 else 1

private theorem branchScalar_ne_zero {K : Type} [Field K] [CharZero K] (g : ℕ) :
    branchScalar (K := K) g ≠ 0 := by
  by_cases h : g = 0 <;> simp [branchScalar, h]

private theorem branch_factor {K : Type} [Field K] (g : ℕ) :
    branch (R := K) g = C (branchScalar g) * branchMonic g := by
  by_cases h : g = 0
  · subst g
    simp [branch, branchScalar, branchMonic, map_ofNat, two_mul]
  · simp [branchScalar, branchMonic, h]

private theorem branchMonic_monic {K : Type} [Field K] (g : ℕ) :
    (branchMonic (K := K) g).Monic := by
  by_cases h : g = 0
  · simp [branchMonic, h]
  · rw [branchMonic, if_neg h, branch]
    apply (monic_X_pow _).add_of_left
    rw [degree_X, degree_X_pow]
    exact_mod_cast (show 1 < 2 * g + 1 by omega)

private theorem branchMonic_degree_pos {K : Type} [Field K] (g : ℕ) :
    0 < (branchMonic (K := K) g).natDegree := by
  by_cases h : g = 0
  · simp [branchMonic, h]
  · rw [branchMonic, if_neg h, branch, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · rw [natDegree_X, natDegree_X_pow]
      omega

private noncomputable def swapEquation {K : Type} [Field K] (g : ℕ) (a : K) : K[X][X] :=
  (branchMonic g).map C - C (C ((a * branchScalar g)⁻¹) * X ^ 2)

private theorem swapEquation_monic {K : Type} [Field K] (g : ℕ) (a : K) :
    (swapEquation g a).Monic := by
  have H := (branchMonic_monic (K := K) g).map (C : K →+* K[X])
  apply H.sub_of_left
  apply lt_of_le_of_lt degree_C_le
  rw [degree_eq_natDegree H.ne_zero, natDegree_map_eq_of_injective C_injective]
  exact_mod_cast branchMonic_degree_pos (K := K) g

private theorem swapEquation_relation {K : Type} [Field K] [CharZero K]
    (g : ℕ) {a : K} (ha : a ≠ 0) :
    Polynomial.Bivariate.swap (doubleCoverEquation g a) =
      C (C (-(a * branchScalar g))) * swapEquation g a := by
  let c : K := a * branchScalar g
  let q : K[X][X] := (branchMonic g).map C
  have hc : c ≠ 0 := mul_ne_zero ha (branchScalar_ne_zero g)
  have h : C c * C c⁻¹ = (1 : K[X]) := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have e₁ : Polynomial.Bivariate.swap (doubleCoverEquation g a) =
      C ((X : K[X]) ^ 2) - C (C c) * q := by
    rw [doubleCoverEquation, map_sub, map_pow, Bivariate.swap_Y, Bivariate.swap_C,
      branch_factor g, ← mul_assoc, ← C_mul, Polynomial.map_mul, Polynomial.map_C, map_pow]
  rw [e₁]
  change _ = C (C (-c)) * (q - C (C c⁻¹ * X ^ 2))
  have hh : C (C c) * C (C c⁻¹ * X ^ 2) = (C (X ^ 2) : K[X][X]) := by
    rw [← map_mul, ← mul_assoc, h, one_mul]
  rw [map_neg, map_neg]
  linear_combination -hh

private noncomputable def swapChartEquiv {K : Type} [Field K] [CharZero K]
    (g : ℕ) {a : K} (ha : a ≠ 0) : doubleCoverChart g a ≃+* AdjoinRoot (swapEquation g a) :=
  Ideal.quotientEquiv _ _ Polynomial.Bivariate.swap.toRingEquiv (by
    rw [Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {Polynomial.Bivariate.swap (doubleCoverEquation g a)}
    rw [swapEquation_relation g ha, Ideal.span_singleton_mul_left_unit]
    exact IsUnit.map C (IsUnit.map C (Ne.isUnit (mul_ne_zero ha (branchScalar_ne_zero g))).neg))

private theorem swapChartEquiv_const {K : Type} [Field K] [CharZero K]
    (g : ℕ) {a : K} (ha : a ≠ 0) (k : K) :
    swapChartEquiv g ha (algebraMap K (doubleCoverChart g a) k) =
      algebraMap K (AdjoinRoot (swapEquation g a)) k := by
  change AdjoinRoot.mk _ (Polynomial.Bivariate.swap (C (C k))) = AdjoinRoot.mk _ (C (C k))
  rw [Polynomial.Bivariate.swap_C_C]

private theorem swapChartEquiv_derivative {K : Type} [Field K] [CharZero K]
    (g : ℕ) {a : K} (ha : a ≠ 0) :
    (swapChartEquiv g ha).symm (AdjoinRoot.mk _ (swapEquation g a).derivative) =
      AdjoinRoot.of (doubleCoverEquation g a) (branchMonic g).derivative := by
  change AdjoinRoot.mk _ (Polynomial.Bivariate.swap (swapEquation g a).derivative) = _
  rw [swapEquation, derivative_sub, derivative_C, sub_zero, derivative_map,
    Polynomial.Bivariate.swap_map_C]
  rfl

end OMA

namespace OMA

open Polynomial Algebra


private theorem polynomial_standardSmooth (K : Type) [CommRing K] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 K (Polynomial K) := by
  let G : Algebra.Generators K (MvPolynomial Unit K) Unit := Algebra.Generators.mvPolynomial K Unit
  let Q : Algebra.Presentation K (MvPolynomial Unit K) Unit PEmpty.{1} := {
    toGenerators := G
    relation := PEmpty.elim
    span_range_relation_eq_ker := by
      change _ = G.ker
      simp only [G, Algebra.Generators.ker_eq_ker_aeval_val, Algebra.Generators.mvPolynomial,
        MvPolynomial.aeval_X_left, Set.range_eq_empty, Ideal.span_empty]
      ext x
      change x = 0 ↔ x = 0
      rfl }
  let P : Algebra.SubmersivePresentation K (MvPolynomial Unit K) Unit PEmpty.{1} := {
    toPresentation := Q
    map := PEmpty.elim
    map_inj := Function.injective_of_subsingleton _
    jacobian_isUnit := by
      rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
        map_one]
      exact isUnit_one }
  letI := P.isStandardSmoothOfRelativeDimension (n := 1) (by simp [Algebra.Presentation.dimension])
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv K Unit)

private theorem adjoinRoot_derivative_standardSmooth {K : Type} [CommRing K]
    (F : (Polynomial K)[X]) (hF : F.Monic) :
    RingHom.IsStandardSmoothOfRelativeDimension 1
      ((algebraMap (AdjoinRoot F) (Localization.Away (AdjoinRoot.mk F F.derivative))).comp
        (algebraMap K (AdjoinRoot F))) := by
  let P : StandardEtalePair (Polynomial K) := ⟨F, hF, F.derivative, 1, 0, 1, by simp⟩
  let Q : StandardEtalePresentation (Polynomial K) P.Ring :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  letI : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial K) P.Ring :=
    Q.toSubmersivePresentation.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  letI : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial K)
      (Localization.Away (AdjoinRoot.mk F F.derivative)) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 0 P.equivAwayAdjoinRoot
  letI := polynomial_standardSmooth K
  have H := Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 K (Polynomial K)
    (Localization.Away (AdjoinRoot.mk F F.derivative))
  rw [← IsScalarTower.algebraMap_eq K (AdjoinRoot F) (Localization.Away (AdjoinRoot.mk F F.derivative))]
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr H

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933 Polynomial

private theorem doubleCover_derivative_span {K : Type} [Field K] [CharZero K]
    (g : ℕ) {a : K} (ha : a ≠ 0) :
    Ideal.span {AdjoinRoot.mk (doubleCoverEquation g a) (doubleCoverEquation g a).derivative,
      AdjoinRoot.of (doubleCoverEquation g a) (branchMonic g).derivative} = ⊤ := by
  by_contra h
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ h
  letI : I.IsMaximal := hI
  let P := doubleCoverEquation g a
  let L := I.ResidueField
  let r := algebraMap (AdjoinRoot P) L
  let f : K →+* L := (r.comp (AdjoinRoot.of P)).comp C
  letI : CharZero L := ⟨fun j k hj => by
    apply Nat.cast_injective (R := K)
    apply f.injective
    simpa only [map_natCast] using hj⟩
  have hy : r (AdjoinRoot.mk P P.derivative) = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (hle (Ideal.subset_span (Set.mem_insert _ _)))
  have hd : r (AdjoinRoot.of P (branchMonic g).derivative) = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (hle (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hy' : r (AdjoinRoot.root P) = 0 := by
    have hh : P.derivative = C 2 * X := by
      simp only [P, doubleCoverEquation, derivative_sub, derivative_C, sub_zero, derivative_X_pow,
        Nat.cast_two, show 2 - 1 = 1 by decide, pow_one]
    rw [hh, map_mul, map_mul] at hy
    have h2 : r (AdjoinRoot.mk P (C 2)) = 2 := by
      change r (AdjoinRoot.of P 2) = 2
      exact map_ofNat (r.comp (AdjoinRoot.of P)) 2
    rw [h2] at hy
    exact (mul_eq_zero.mp hy).resolve_left (by norm_num)
  have hbr : (branch (R := K) g).map f = branch (R := L) g := by
    simp [branch]
  let x := r (AdjoinRoot.of P X)
  have ev (p : K[X]) : r (AdjoinRoot.of P p) = (p.map f).eval x := by
    rw [← eval₂_eq_eval_map]
    have eq : r.comp (AdjoinRoot.of P) = eval₂RingHom f x := by
      apply Polynomial.ringHom_ext
      · intro k
        change f k = eval₂ f x (C k)
        exact (eval₂_C _ _).symm
      · change x = eval₂ f x X
        exact (eval₂_X _ _).symm
    exact DFunLike.congr_fun eq p
  have hr : (branch (R := L) g).eval x = 0 := by
    have e : AdjoinRoot.root P ^ 2 - AdjoinRoot.of P (C a * branch g) = 0 := by
      exact sub_eq_zero.mpr (coverChart_root_sq g a)
    have e' := congrArg r e
    rw [map_sub, map_zero, map_pow, hy', zero_pow (by decide : 2 ≠ 0), zero_sub,
      neg_eq_zero, ev, Polynomial.map_mul, Polynomial.map_C, hbr, eval_mul, eval_C] at e'
    exact (mul_eq_zero.mp e').resolve_left (fun hz => ha (f.injective (hz.trans (map_zero _).symm)))
  apply branch_derivative_at_root g x hr
  have e : r (AdjoinRoot.of P (branch (R := K) g).derivative) = 0 := by
    rw [branch_factor g, derivative_C_mul, map_mul, map_mul, hd, mul_zero]
  rwa [ev, ← derivative_map, hbr] at e

private theorem chartProjection_smooth {K : Type} [Field K] [CharZero K]
    (g : ℕ) {a : K} (ha : a ≠ 0) : SmoothOfRelativeDimension 1 (chartProjection g a) := by
  let P := doubleCoverEquation g a
  let Q := swapEquation g a
  let d := AdjoinRoot.mk Q Q.derivative
  let t := AdjoinRoot.of P (branchMonic g).derivative
  let E := swapChartEquiv g ha
  have ht : E t = d := by
    apply E.symm.injective
    simpa only [RingEquiv.symm_apply_apply] using (swapChartEquiv_derivative g ha).symm
  have hp : (Submonoid.powers t).map E.toMonoidHom = Submonoid.powers d := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers ht
  let e := IsLocalization.ringEquivOfRingEquiv (Localization.Away t) (Localization.Away d) E hp
  have he : (e.toRingHom.comp (algebraMap (AdjoinRoot P) (Localization.Away t))).comp
      (algebraMap K (AdjoinRoot P)) =
        (algebraMap (AdjoinRoot Q) (Localization.Away d)).comp (algebraMap K (AdjoinRoot Q)) := by
    ext k
    exact (IsLocalization.ringEquivOfRingEquiv_eq hp _).trans
      (congrArg (algebraMap (AdjoinRoot Q) (Localization.Away d)) (swapChartEquiv_const g ha k))
  change SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap K (AdjoinRoot P))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  refine ⟨_, doubleCover_derivative_span g ha, fun b hb => ?_⟩
  rcases Set.mem_insert_iff.mp hb with h | h
  · subst b
    exact adjoinRoot_derivative_standardSmooth P (doubleCoverEquation_monic g a)
  · have h' := Set.mem_singleton_iff.mp h
    subst b
    have H := adjoinRoot_derivative_standardSmooth Q (swapEquation_monic g a)
    let G := (algebraMap (AdjoinRoot P) (Localization.Away t)).comp (algebraMap K (AdjoinRoot P))
    have hG : e.symm.toRingHom.comp (e.toRingHom.comp G) = G := by
      ext x
      exact e.symm_apply_apply _
    rw [← he, RingHom.comp_assoc] at H
    change RingHom.IsStandardSmoothOfRelativeDimension 1 (e.toRingHom.comp G) at H
    have H' := (RingHom.IsStandardSmoothOfRelativeDimension.equiv e.symm).comp H
    change RingHom.IsStandardSmoothOfRelativeDimension 1 (e.symm.toRingHom.comp (e.toRingHom.comp G)) at H'
    rw [hG] at H'
    exact H'

private theorem doubleCover_smooth {K : Type} [Field K] [CharZero K]
    (g : ℕ) {a : K} (ha : a ≠ 0) : SmoothOfRelativeDimension 1 (doubleCoverProjection g a) := by
  let U := doubleCoverOpenCover g a
  letI (i : U.I₀) : IsAffine (U.X i) := inferInstanceAs (IsAffine (Spec (CommRingCat.of (doubleCoverChart g a))))
  apply HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension 1) U
  intro i
  apply HasRingHomProperty.appTop (P := @SmoothOfRelativeDimension 1)
  change SmoothOfRelativeDimension 1 (chartInclusion g a i ≫ doubleCoverProjection g a)
  exact (doubleCoverProjection_ι g a (some i)) ▸ (chartProjection_smooth g ha)

private theorem generalFiber_smooth (g : ℕ) (x : familyBase)
    (hx : x ∈ PrimeSpectrum.basicOpen (X : Polynomial ℂ)) :
    SmoothOfRelativeDimension 1 ((doubleCoverProjection g familyParameter).fiberToSpecResidueField x) := by
  let f := familyResidueRingHom x
  let m := f.comp (C : ℂ →+* Polynomial ℂ)
  letI : CharZero (familyBase.residueField x) := ⟨fun j k hj => by
    have hh : m (j : ℂ) = m (k : ℂ) := by simpa only [map_natCast] using hj
    exact Nat.cast_injective (m.injective hh)⟩
  have H := doubleCover_isPullback f g familyParameter
  change IsPullback _ _ _ (Spec.map (CommRingCat.ofHom (familyResidueRingHom x))) at H
  rw [familyResidueRingHom_spec] at H
  letI := doubleCover_smooth g (familyResidueRingHom_parameter_ne_zero x hx)
  letI : SmoothOfRelativeDimension 0 H.isoPullback.inv := inferInstance
  let π := doubleCoverProjection g (f familyParameter)
  have he : H.isoPullback.inv ≫ π =
      (doubleCoverProjection g familyParameter).fiberToSpecResidueField x := by
    change H.isoPullback.inv ≫ π = pullback.snd _ _
    rw [← cancel_epi H.isoPullback.hom, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact H.isoPullback_hom_snd.symm
  have hC : SmoothOfRelativeDimension (0 + 1) (H.isoPullback.inv ≫ π) := by
    letI : SmoothOfRelativeDimension 1 π := inferInstanceAs
      (SmoothOfRelativeDimension 1 (doubleCoverProjection g ((familyResidueRingHom x) familyParameter)))
    infer_instance
  exact he ▸ hC

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933 Polynomial HomogeneousLocalization

noncomputable local instance : GradedAlgebra (coordinateGrading 1) := MvPolynomial.gradedAlgebra

private def lineIndex (i : Bool) : Fin (1 + 1) := if i then 1 else 0

private noncomputable def lineCoords {A : Type} [CommRing A] (x : A) (i : Bool) (j : Fin (1 + 1)) : A :=
  if j = lineIndex i then 1 else x

private noncomputable def lineAffineEval (i : Bool) : projectiveAffine 1 (lineIndex i) →+* Polynomial ℂ :=
  projectiveChartEval C (lineCoords X i) (f := MvPolynomial.X (lineIndex i)) (by simp [lineCoords])

private noncomputable def lineRatio (i : Bool) : projectiveAffine 1 (lineIndex i) :=
  Away.isLocalizationElem (MvPolynomial.isHomogeneous_X ℂ (lineIndex i))
    (MvPolynomial.isHomogeneous_X ℂ (lineIndex (!i)))

private theorem lineAffineEval_ratio (i : Bool) : lineAffineEval i (lineRatio i) = X := by
  have h := projectiveChartEval_ratio C (lineCoords (X : Polynomial ℂ) i) (lineIndex i)
    (lineIndex (!i)) (by simp [lineCoords])
  simpa [lineAffineEval, lineRatio, lineCoords, show lineIndex (!i) ≠ lineIndex i by cases i <;> decide] using h

private noncomputable def lineAffineInverse (i : Bool) : Polynomial ℂ →+* projectiveAffine 1 (lineIndex i) :=
  eval₂RingHom (projectiveAffineConstants 1 (lineIndex i)).hom (lineRatio i)

set_option maxHeartbeats 800000 in
private theorem lineAffineEval_inverse (i : Bool) :
    (lineAffineEval i).comp (lineAffineInverse i) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro k
    simp only [lineAffineInverse, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, RingHom.id_apply]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (projectiveChartEval_constants C (lineCoords X i) (lineIndex i) (by simp [lineCoords]))) k
  · change lineAffineEval i (eval₂ _ _ X) = X
    rw [eval₂_X, lineAffineEval_ratio]

set_option maxHeartbeats 1000000 in
private theorem lineAffineInverse_eval (i : Bool) :
    (lineAffineInverse i).comp (lineAffineEval i) = RingHom.id _ := by
  let A := coordinateGrading 1
  let j := lineIndex i
  let s : MvPolynomial (Fin (1 + 1)) ℂ := MvPolynomial.X j
  let S := Localization.Away s
  let m : Away A s →+* S := algebraMap (Away A s) S
  have hm : Function.Injective m := HomogeneousLocalization.val_injective _
  let c : ℂ →+* S := (algebraMap (MvPolynomial (Fin (1 + 1)) ℂ) S).comp MvPolynomial.C
  let z : Fin (1 + 1) → S := fun k => algebraMap (MvPolynomial (Fin (1 + 1)) ℂ) S (MvPolynomial.X k)
  let w := (m.comp (lineAffineInverse i)) ∘ lineCoords (X : Polynomial ℂ) i
  have hc : (m.comp (lineAffineInverse i)).comp C = c := by
    ext k
    change m (lineAffineInverse i (C k)) = c k
    rw [lineAffineInverse, coe_eval₂RingHom, eval₂_C]
    rfl
  have hz : ∀ k, z j * w k = z k := by
    intro k
    by_cases h : k = j
    · subst k
      simp [w, lineCoords, j]
    · have h' : k = lineIndex (!i) := by cases i <;> fin_cases k <;> simp_all [j, lineIndex]
      subst k
      have h'' : lineIndex (!i) ≠ lineIndex i := by cases i <;> decide
      simp only [w, Function.comp_apply, lineCoords, h'', if_false, RingHom.comp_apply,
        lineAffineInverse, coe_eval₂RingHom, eval₂_X, z]
      change algebraMap _ S s * m (lineRatio i) = _
      change algebraMap _ S s * Localization.mk (MvPolynomial.X (lineIndex (!i)) ^ 1)
        (⟨s ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers s) = _
      let d : Submonoid.powers s := ⟨s, ⟨1, pow_one s⟩⟩
      have hd : (⟨s ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers s) = d := Subtype.ext (pow_one s)
      rw [hd, Localization.mk_eq_mk', pow_one]
      exact IsLocalization.mk'_spec' S (MvPolynomial.X (lineIndex (!i))) d
  have hu : IsUnit (z j) := IsLocalization.Away.algebraMap_isUnit (S := S) s
  have heval : MvPolynomial.eval₂Hom c z = algebraMap _ S := by
    apply MvPolynomial.ringHom_ext <;> intro k <;> simp [c, z]
  apply RingHom.ext
  intro x
  apply hm
  change (m.comp (lineAffineInverse i)) (lineAffineEval i x) = m x
  have hnat := DFunLike.congr_fun (projectiveChartEval_natural C (lineCoords X i)
    (m.comp (lineAffineInverse i)) (f := s) (by simp [s, j, lineCoords])
      (MvPolynomial.isHomogeneous_X ℂ j)) x
  change (m.comp (lineAffineInverse i)) (lineAffineEval i x) = _ at hnat
  rw [hnat]
  simp only [hc]
  have hscale := projectiveChartEval_scale c w (z j) (f := s)
    (MvPolynomial.isHomogeneous_X ℂ j)
    (by simp [s, w, j, lineCoords]) (by simpa only [show s = MvPolynomial.X j from rfl,
      MvPolynomial.eval₂Hom_X', hz] using hu)
  rw [hscale]
  simp_rw [hz]
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (coordinateGrading 1) (MvPolynomial.isHomogeneous_X ℂ j) x
  apply (projectiveChartEval_fraction c z _ (MvPolynomial.isHomogeneous_X ℂ j) n p hp _).mpr
  rw [heval]
  change algebraMap _ S p = algebraMap _ S s ^ n * m (Away.mk A _ n p hp)
  change algebraMap _ S p = algebraMap _ S s ^ n *
    Localization.mk p (⟨s ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers s)
  rw [Localization.mk_eq_mk', ← map_pow]
  exact (IsLocalization.mk'_spec' _ _ _).symm

private noncomputable def lineAffineEquiv (i : Bool) : projectiveAffine 1 (lineIndex i) ≃+* Polynomial ℂ where
  __ := lineAffineEval i
  invFun := lineAffineInverse i
  left_inv x := DFunLike.congr_fun (lineAffineInverse_eval i) x
  right_inv x := DFunLike.congr_fun (lineAffineEval_inverse i) x

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933 Polynomial HomogeneousLocalization
open scoped LaurentPolynomial

noncomputable local instance : GradedAlgebra (coordinateGrading 1) := MvPolynomial.gradedAlgebra

private theorem lineOverlap_constants (g : ℕ) :
    ((overlapInvert g 0).comp (overlapMap g 0)).comp
        (algebraMap ℂ (doubleCoverChart g (0 : ℂ))) =
      (overlapMap g 0).comp (algebraMap ℂ (doubleCoverChart g (0 : ℂ))) := by
  ext c
  change overlapInvert g 0 (overlapMap g 0
    (AdjoinRoot.of (doubleCoverEquation g 0) (C c))) = _
  rw [AdjoinRoot.map_of, toLaurent_C, overlapInvert_of, LaurentPolynomial.invert_C]
  change _ = overlapMap g 0 (AdjoinRoot.of (doubleCoverEquation g 0) (C c))
  rw [AdjoinRoot.map_of, toLaurent_C]

private noncomputable abbrev lineChartX (g : ℕ) : doubleCoverChart g (0 : ℂ) :=
  AdjoinRoot.of (doubleCoverEquation g 0) X

private noncomputable abbrev lineOverlapUnit (g : ℕ) : doubleCoverOverlap g (0 : ℂ) :=
  AdjoinRoot.of (overlapEquation g 0) (LaurentPolynomial.T (-1))

private theorem lineOverlap_coordinates (g : ℕ) (j : Fin (1 + 1)) :
    overlapInvert g 0 (overlapMap g 0 (lineCoords (lineChartX g) true j)) =
      lineOverlapUnit g * overlapMap g 0 (lineCoords (lineChartX g) false j) := by
  have hX : toLaurent (X : Polynomial ℂ) = LaurentPolynomial.T 1 := by
    simpa only [pow_one, Nat.cast_one] using (toLaurent_X_pow (R := ℂ) 1)
  fin_cases j
  · change overlapInvert g 0 (overlapMap g 0 (lineChartX g)) = lineOverlapUnit g * overlapMap g 0 1
    rw [map_one, mul_one, AdjoinRoot.map_of, hX, overlapInvert_of, LaurentPolynomial.invert_T]
  · change overlapInvert g 0 (overlapMap g 0 1) = lineOverlapUnit g * overlapMap g 0 (lineChartX g)
    rw [map_one, map_one, AdjoinRoot.map_of, hX, ← map_mul, ← LaurentPolynomial.T_add]
    norm_num

private noncomputable def lineChartToProjective (g : ℕ) (i : Bool) :
    Spec (CommRingCat.of (doubleCoverChart g (0 : ℂ))) ⟶ projectiveSpace 1 :=
  projectiveMapOnChart (algebraMap ℂ _) (lineCoords (lineChartX g) i)
    (MvPolynomial.isHomogeneous_X ℂ (lineIndex i)) Nat.one_pos (by simp [lineCoords])

private theorem lineChartToProjective_agree (g : ℕ) :
    coverMap g (0 : ℂ) false ≫ lineChartToProjective g false =
    coverMap g (0 : ℂ) true ≫ lineChartToProjective g true := by
  unfold lineChartToProjective coverMap
  simp only [Bool.false_eq_true, if_false, if_true]
  erw [projectiveMapOnChart_natural, projectiveMapOnChart_natural]
  have hz : ((overlapInvert g 0).comp (overlapMap g 0)) ∘ lineCoords (lineChartX g) true =
      fun j => lineOverlapUnit g * ((overlapMap g 0) ∘ lineCoords (lineChartX g) false) j :=
    funext (lineOverlap_coordinates g)
  have hu : IsUnit (lineOverlapUnit g) := (LaurentPolynomial.isUnit_T _).map _
  have ha : IsUnit ((overlapMap g 0 ∘ lineCoords (lineChartX g) false) (lineIndex false)) := by
    simp [Function.comp_def, lineCoords]
  have hb : IsUnit (lineOverlapUnit g *
      (overlapMap g 0 ∘ lineCoords (lineChartX g) false) (lineIndex true)) := by
    rw [← congrFun hz (lineIndex true)]
    simp [Function.comp_def, lineCoords]
  refine (projectiveMapOnChart_rescale _ _ hu ha hb).trans ?_
  have eq {c c' : ℂ →+* doubleCoverOverlap g (0 : ℂ)}
      {z z' : Fin (1 + 1) → doubleCoverOverlap g (0 : ℂ)}
      (hc : c = c') (hz : z = z')
      (h : IsUnit (MvPolynomial.eval₂Hom c z (MvPolynomial.X (lineIndex true))))
      (h' : IsUnit (MvPolynomial.eval₂Hom c' z' (MvPolynomial.X (lineIndex true)))) :
      projectiveMapOnChart c z (MvPolynomial.isHomogeneous_X ℂ (lineIndex true)) Nat.one_pos h =
      projectiveMapOnChart c' z' (MvPolynomial.isHomogeneous_X ℂ (lineIndex true)) Nat.one_pos h' := by
    subst c'
    subst z'
    rfl
  exact eq (lineOverlap_constants g).symm hz.symm _ _

private noncomputable def lineToProjective (g : ℕ) :
    doubleCover g (0 : ℂ) ⟶ projectiveSpace 1 :=
  colimit.desc _ (WidePushoutShape.mkCocone
    (coverMap g (0 : ℂ) false ≫ lineChartToProjective g false) (lineChartToProjective g) (by
      intro i
      cases i
      · rfl
      · exact (lineChartToProjective_agree g).symm))

private theorem chartInclusion_lineToProjective (g : ℕ) (i : Bool) :
    chartInclusion g (0 : ℂ) i ≫ lineToProjective g = lineChartToProjective g i :=
  colimit.ι_desc _ (show WidePushoutShape Bool from some i)

private noncomputable def lineChartEval (g : ℕ) (i : Bool) :
    projectiveAffine 1 (lineIndex i) →+* doubleCoverChart g (0 : ℂ) :=
  projectiveChartEval (algebraMap ℂ _) (lineCoords (lineChartX g) i)
    (f := MvPolynomial.X (lineIndex i)) (by simp [lineCoords])

private theorem lineChartToProjective_preimage (g : ℕ) (i k : Bool) :
    lineChartToProjective g k ⁻¹' Set.range (projectiveAffineInclusion 1 (lineIndex i)) =
      (PrimeSpectrum.basicOpen (lineCoords (lineChartX g) k (lineIndex i)) :
        Set (PrimeSpectrum (doubleCoverChart g (0 : ℂ)))) := by
  rw [projectiveAffineInclusion_range]
  let h := Proj.awayι_preimage_basicOpen (coordinateGrading 1) (MvPolynomial.isHomogeneous_X ℂ (lineIndex k))
    Nat.one_pos (MvPolynomial.isHomogeneous_X ℂ (lineIndex i)) Nat.one_pos
  change (Spec.map (CommRingCat.ofHom (lineChartEval g k))) ⁻¹'
    (projectiveAffineInclusion 1 (lineIndex k) ⁻¹ᵁ
      Proj.basicOpen (coordinateGrading 1) (MvPolynomial.X (lineIndex i))).carrier = _
  rw [show projectiveAffineInclusion 1 (lineIndex k) ⁻¹ᵁ
      Proj.basicOpen (coordinateGrading 1) (MvPolynomial.X (lineIndex i)) = _ from h]
  ext q
  change lineChartEval g k (Away.isLocalizationElem (MvPolynomial.isHomogeneous_X ℂ (lineIndex k))
    (MvPolynomial.isHomogeneous_X ℂ (lineIndex i))) ∉ q.asIdeal ↔
    lineCoords (lineChartX g) k (lineIndex i) ∉ q.asIdeal
  exact (congrArg (fun w => w ∉ q.asIdeal) (by
    simpa [lineCoords, lineChartEval] using projectiveChartEval_ratio (algebraMap ℂ _)
      (lineCoords (lineChartX g) k) (lineIndex k) (lineIndex i) (by simp [lineCoords]))).to_iff

private theorem lineToProjective_range (g : ℕ) (i : Bool) :
    Set.range (chartInclusion g (0 : ℂ) i) =
      lineToProjective g ⁻¹' Set.range (projectiveAffineInclusion 1 (lineIndex i)) := by
  have hc (k : Bool) (q : Spec (CommRingCat.of (doubleCoverChart g (0 : ℂ)))) :
      chartInclusion g (0 : ℂ) k q ∈
        lineToProjective g ⁻¹' Set.range (projectiveAffineInclusion 1 (lineIndex i)) ↔
        q ∈ PrimeSpectrum.basicOpen (lineCoords (lineChartX g) k (lineIndex i)) := by
    change (chartInclusion g (0 : ℂ) k ≫ lineToProjective g) q ∈
      Set.range (projectiveAffineInclusion 1 (lineIndex i)) ↔ _
    rw [chartInclusion_lineToProjective]
    exact Set.ext_iff.mp (lineChartToProjective_preimage g i k) q
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    apply (hc i q).mpr
    rw [show lineCoords (lineChartX g) i (lineIndex i) = 1 by simp [lineCoords],
      PrimeSpectrum.basicOpen_one]
    exact TopologicalSpace.Opens.mem_top q
  · intro hx
    obtain ⟨k, q, hq⟩ := (doubleCoverOpenCover g (0 : ℂ)).exists_eq x
    change chartInclusion g (0 : ℂ) k q = x at hq
    subst x
    by_cases e : k = i
    · subst k
      exact ⟨q, rfl⟩
    · have ek : (!k) = i := by cases k <;> cases i <;> first | rfl | contradiction
      have hji : lineIndex i ≠ lineIndex k := by
        cases i <;> cases k <;> first | decide | exact fun _ => e rfl
      have hh := (hc k q).mp hx
      simp only [lineCoords, if_neg hji] at hh
      change q ∈ (PrimeSpectrum.basicOpen (AdjoinRoot.of (doubleCoverEquation g (0 : ℂ)) X)).carrier at hh
      rw [← coverMap_range g (0 : ℂ) k] at hh
      simpa only [ek] using cover_range_of_otherChart g (0 : ℂ) k q hh

private theorem lineToProjective_isPullback (g : ℕ) (i : Bool) :
    IsPullback (Spec.map (CommRingCat.ofHom (lineChartEval g i)))
      (chartInclusion g (0 : ℂ) i) (projectiveAffineInclusion 1 (lineIndex i)) (lineToProjective g) := by
  letI : IsOpenImmersion (chartInclusion g (0 : ℂ) i) := (doubleCoverOpenCover g (0 : ℂ)).map_prop i
  exact isPullback_of_openRanges _ _ _ _ (chartInclusion_lineToProjective g i).symm (lineToProjective_range g i)

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933 Polynomial HomogeneousLocalization

noncomputable local instance : GradedAlgebra (coordinateGrading 1) := MvPolynomial.gradedAlgebra

private theorem specReduction_pullback {R S : CommRingCat.{0}} {Z : Scheme.{0}}
    (j : Spec R ⟶ Z) [IsOpenImmersion j] (r : R ⟶ S)
    (hr : Function.Surjective r) (hk : RingHom.ker r.hom = nilradical R) :
    ∃ v : Spec S ⟶ Z.nilradical.subscheme,
      IsPullback (Spec.map r) v j Z.nilradical.subschemeι := by
  let n := Z.nilradical.subschemeι
  let W : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let T := pullback j n
  let k : T ⟶ Spec R := pullback.fst j n
  let l : T ⟶ Z.nilradical.subscheme := pullback.snd j n
  have H : IsPullback k l j n := IsPullback.of_hasPullback j n
  letI : IsClosedImmersion k := MorphismProperty.of_isPullback H.flip inferInstance
  letI : IsClosedImmersion (Spec.map r) := IsClosedImmersion.spec_of_surjective r hr
  have hkk : k.ker.ideal W = nilradical Γ(Spec R, ⊤) := by
    rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion n k l j H W, Z.nilradical.ker_subschemeι]
    change (Ideal.radical ⊥).comap (j.appIso W).inv.hom = Ideal.radical ⊥
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_radical_iff, Ideal.mem_bot, ← map_pow]
    exact exists_congr (fun i => map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (j.appIso W).inv).1)
  have hrr : (Spec.map r).ker.ideal W = nilradical Γ(Spec R, ⊤) := by
    rw [(Spec.map r).ker_apply W]
    change RingHom.ker (Spec.map r).appTop.hom = Ideal.radical ⊥
    ext x
    have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality r) x
    change (Scheme.ΓSpecIso S).hom ((Spec.map r).appTop x) = r ((Scheme.ΓSpecIso R).hom x) at h
    rw [RingHom.mem_ker, ← map_eq_zero_iff (Scheme.ΓSpecIso S).hom.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).hom).1, h,
      ← RingHom.mem_ker, hk]
    change (Scheme.ΓSpecIso R).hom x ∈ (⊥ : Ideal R).radical ↔ x ∈ (⊥ : Ideal _).radical
    simp only [Ideal.mem_radical_iff, Ideal.mem_bot, ← map_pow]
    exact exists_congr (fun i => map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1)
  have he : k.ker = (Spec.map r).ker :=
    Scheme.IdealSheafData.ext_of_isAffine (hkk.trans hrr.symm)
  let f := IsClosedImmersion.lift k (Spec.map r) he.le
  letI : IsIso f := IsClosedImmersion.isIso_lift k (Spec.map r) he
  refine ⟨f ≫ l, IsPullback.of_iso_pullback ⟨?_⟩ (asIso f) (IsClosedImmersion.lift_fac _ _ _) rfl⟩
  rw [Category.assoc, ← H.w, ← Category.assoc, IsClosedImmersion.lift_fac]

private noncomputable def lineReduce (g : ℕ) : doubleCoverChart g (0 : ℂ) →+* Polynomial ℂ :=
  AdjoinRoot.lift (RingHom.id _) 0 (by rw [doubleCoverEquation_zero]; simp)

private theorem lineReduce_surjective (g : ℕ) : Function.Surjective (lineReduce g) := by
  intro p
  exact ⟨AdjoinRoot.of _ p, by simp [lineReduce, doubleLineReduction]⟩

private theorem lineReduce_kernel (g : ℕ) : RingHom.ker (lineReduce g) = nilradical _ := by
  have h (P : Polynomial (Polynomial ℂ)) (e : P = X ^ 2)
      (hP : eval₂ (RingHom.id (Polynomial ℂ)) 0 P = 0) :
      RingHom.ker (AdjoinRoot.lift (RingHom.id _) 0 hP) = nilradical (AdjoinRoot P) := by
    subst P
    exact doubleLineReduction_kernel
  exact h _ (doubleCoverEquation_zero g) _

private theorem lineReduce_eval (g : ℕ) (i : Bool) :
    (lineReduce g).comp (lineChartEval g i) = lineAffineEval i := by
  have hc : (lineReduce g).comp (algebraMap ℂ (doubleCoverChart g (0 : ℂ))) = C := by
    apply RingHom.ext
    intro c
    change lineReduce g (AdjoinRoot.of (doubleCoverEquation g (0 : ℂ)) (C c)) = C c
    simp [lineReduce, doubleLineReduction]
  have hz : lineReduce g ∘ lineCoords (lineChartX g) i = lineCoords (X : Polynomial ℂ) i := by
    funext j
    by_cases h : j = lineIndex i
    · simp [lineCoords, h]
    · simp [lineCoords, h, lineReduce, doubleLineReduction]
  have eq (c : ℂ →+* Polynomial ℂ) (z : Fin (1 + 1) → Polynomial ℂ)
      (hc : c = C) (hz : z = lineCoords X i)
      (h : IsUnit (MvPolynomial.eval₂Hom c z (MvPolynomial.X (lineIndex i)))) :
      projectiveChartEval c z h = lineAffineEval i := by
    subst c
    subst z
    rfl
  unfold lineChartEval
  erw [projectiveChartEval_natural _ _ _ _ (MvPolynomial.isHomogeneous_X ℂ (lineIndex i))]
  exact eq _ _ hc hz _

end OMA

namespace OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits S_mo_411933 Polynomial HomogeneousLocalization

noncomputable local instance : GradedAlgebra (coordinateGrading 1) := MvPolynomial.gradedAlgebra

private noncomputable def lineProjectiveCover : (projectiveSpace 1).OpenCover where
  I₀ := Bool
  X i := Spec (projectiveAffine 1 (lineIndex i))
  f i := projectiveAffineInclusion 1 (lineIndex i)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => inferInstanceAs (IsOpenImmersion (projectiveAffineInclusion 1 (lineIndex i)))⟩
    have h : x ∈ ⨆ j : Fin (1 + 1), Proj.basicOpen (coordinateGrading 1) (MvPolynomial.X j) := by
      rw [projectiveAffine_iSup]
      exact TopologicalSpace.Opens.mem_top x
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    have hs : Function.Surjective lineIndex := by
      intro j
      fin_cases j
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨i, rfl⟩ := hs j
    refine ⟨i, ?_⟩
    change x ∈ Set.range (projectiveAffineInclusion 1 (lineIndex i))
    rwa [projectiveAffineInclusion_range]

private theorem lineToProjective_over (g : ℕ) :
    lineToProjective g ≫ projectiveSpaceToComplex 1 = doubleCoverProjection g (0 : ℂ) := by
  apply (doubleCoverOpenCover g (0 : ℂ)).hom_ext
  intro i
  change Bool at i
  change chartInclusion g (0 : ℂ) i ≫ _ = chartInclusion g (0 : ℂ) i ≫ _
  rw [← Category.assoc, chartInclusion_lineToProjective]
  let R := CommRingCat.of (doubleCoverChart g (0 : ℂ))
  let a : projectiveAffine 1 (lineIndex i) ⟶ R := CommRingCat.ofHom (lineChartEval g i)
  let c := projectiveAffineConstants 1 (lineIndex i)
  let b : CommRingCat.of ℂ ⟶ R := CommRingCat.ofHom (algebraMap ℂ _)
  have hc : c ≫ a = b := projectiveChartEval_constants _ _ _ (by simp [lineCoords])
  change (Spec.map a ≫ projectiveAffineInclusion 1 (lineIndex i)) ≫ projectiveSpaceToComplex 1 = _
  rw [Category.assoc, projectiveAffineInclusion_comp]
  have hproj : Spec.map b = chartInclusion g (0 : ℂ) i ≫ doubleCoverProjection g (0 : ℂ) :=
    (doubleCoverProjection_ι g (0 : ℂ) (some i)).symm
  exact (Spec.map_comp c a).symm.trans ((congrArg (fun k => Spec.map k) hc).trans hproj)

private theorem zeroFiber_reduction (g : ℕ) :
    ∃ e : (pullback (doubleCoverProjection g familyParameter) zeroSection : Scheme).nilradical.subscheme ≅
      projectiveSpace 1,
      e.hom ≫ projectiveSpaceToComplex 1 =
        (pullback (doubleCoverProjection g familyParameter) zeroSection : Scheme).nilradical.subschemeι ≫
          pullback.snd (doubleCoverProjection g familyParameter) zeroSection := by
  obtain ⟨_, H⟩ := zeroFiber_isPullback g
  let Z : Scheme := pullback (doubleCoverProjection g familyParameter) zeroSection
  let E : doubleCover g (0 : ℂ) ≅ Z := H.isoPullback
  let n := Z.nilradical.subschemeι
  let p : Z ⟶ projectiveSpace 1 := E.inv ≫ lineToProjective g
  let q := n ≫ p
  have hi : IsIso q := by
    apply (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme)
      lineProjectiveCover).mpr
    intro i
    change Bool at i
    let j := chartInclusion g (0 : ℂ) i ≫ E.hom
    let u := projectiveAffineInclusion 1 (lineIndex i)
    let a := Spec.map (CommRingCat.ofHom (lineChartEval g i))
    let r := CommRingCat.ofHom (lineReduce g)
    letI : IsOpenImmersion (chartInclusion g (0 : ℂ) i) := (doubleCoverOpenCover g (0 : ℂ)).map_prop i
    letI : IsOpenImmersion j :=
      inferInstanceAs (IsOpenImmersion (chartInclusion g (0 : ℂ) i ≫ E.hom))
    have H1 : IsPullback a j u p := by
      refine isPullback_of_openRanges a j u p ?_ ?_
      · change a ≫ u = (chartInclusion g (0 : ℂ) i ≫ E.hom) ≫ E.inv ≫ lineToProjective g
        simpa [Category.assoc] using (lineToProjective_isPullback g i).w
      · change Set.range (E.hom ∘ chartInclusion g (0 : ℂ) i) =
          E.inv ⁻¹' (lineToProjective g ⁻¹' Set.range u)
        rw [Set.range_comp, ← lineToProjective_range g i]
        ext x
        constructor
        · rintro ⟨y, hy, hxy⟩
          have h : E.inv x = y := by
            rw [← hxy]
            exact congrArg (fun k : doubleCover g (0 : ℂ) ⟶ doubleCover g (0 : ℂ) => k y) E.hom_inv_id
          rwa [Set.mem_preimage, h]
        · intro hx
          exact ⟨E.inv x, hx, congrArg (fun k : Z ⟶ Z => k x) E.inv_hom_id⟩
    obtain ⟨v, H0⟩ := specReduction_pullback j r (lineReduce_surjective g) (lineReduce_kernel g)
    have HP := H0.flip.paste_vert H1.flip
    change IsPullback v (Spec.map r ≫ a) q u at HP
    have eh : Spec.map r ≫ a = Spec.map (lineAffineEquiv i).toCommRingCatIso.hom := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, lineReduce_eval]
      rfl
    have hIso : IsIso (Spec.map r ≫ a) := eh.symm ▸ inferInstance
    change IsIso (pullback.snd q u)
    exact (MorphismProperty.cancel_left_of_respectsIso (P := MorphismProperty.isomorphisms Scheme)
      HP.isoPullback.hom (pullback.snd q u)).mp (HP.isoPullback_hom_snd.symm ▸ hIso)
  letI := hi
  refine ⟨asIso q, ?_⟩
  let p₀ : Z ⟶ complexPoint := pullback.snd (doubleCoverProjection g familyParameter) zeroSection
  have h₀ : E.hom ≫ p₀ = doubleCoverProjection g (0 : ℂ) := H.isoPullback_hom_snd
  have hcancel : E.inv ≫ E.hom ≫ p₀ = p₀ :=
    (Category.assoc E.inv E.hom p₀).symm.trans
      ((congrArg (fun k : Z ⟶ Z => k ≫ p₀) E.inv_hom_id).trans (Category.id_comp p₀))
  have ho : E.inv ≫ doubleCoverProjection g (0 : ℂ) = p₀ :=
    (congrArg (fun k => E.inv ≫ k) h₀.symm).trans hcancel
  change (n ≫ p) ≫ projectiveSpaceToComplex 1 = n ≫ p₀
  have hp : p ≫ projectiveSpaceToComplex 1 = p₀ :=
    (Category.assoc E.inv (lineToProjective g) (projectiveSpaceToComplex 1)).trans
      ((congrArg (fun k => E.inv ≫ k) (lineToProjective_over g)).trans ho)
  exact (Category.assoc n p (projectiveSpaceToComplex 1)).trans (congrArg (fun k => n ≫ k) hp)

end OMA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_411933

theorem OMA.solution : type_of% @OMA.S_mo_411933.main := by
  intro g
  let a := OMA.familyParameter
  let π := OMA.doubleCoverProjection g a
  let U : OMA.familyBase.Opens := PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℂ)
  refine ⟨OMA.familyBase, OMA.doubleCover g a, OMA.familyBaseMap, π, inferInstance,
    inferInstance, OMA.doubleCoverProjection_flat g a, OMA.doubleCover_projectiveOver g, ?_, ?_⟩
  · refine ⟨U, OMA.familyBase_dense, fun x hx => ?_⟩
    exact ⟨OMA.generalFiber_smooth g x hx, OMA.generalFiber_geometricallyIrreducible g x hx,
      OMA.generalFiber_hasGenus g x⟩
  · exact ⟨OMA.zeroSection, OMA.zeroSection_comp, OMA.zeroFiber_irreducible g,
      OMA.zeroFiber_dim g, OMA.zeroFiber_projective g, OMA.zeroFiber_reduction g⟩
