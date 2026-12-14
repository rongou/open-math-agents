import OMAStatements.S_mo_325871
/-
Crux. For every characteristic-zero field k, every field K, and every ring homomorphism
φ : k[t,t⁻¹][s] → K, let a = s² - t(t - 1)². If φ(a) ≠ 0, then
K[w,w⁻¹,z]/(z² - φ(t) - φ(a)w) is isomorphic to K[z,(z² - φ(t))⁻¹].
If φ(a) = 0, then there exists d ≠ 0 in K with d² = φ(t), and that algebra is
K[w,w⁻¹] × K[w,w⁻¹], with z mapping to (d,-d). For every extension K → K',
the one component in the first case and both components in the second stay connected.
Over t = r² the open D(z+r) therefore picks one component in every geometric fiber,
is the whole fiber where a ≠ 0, and picks one of the two opposite branches where a = 0.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_325871

universe u v

namespace OMA.Mo325871

noncomputable section

private abbrev L (R : Type*) [Semiring R] := LaurentPolynomial R

private def quadPoly {R : Type*} [CommRing R] (b c : R) : Polynomial (L R) :=
  Polynomial.X ^ 2 -
    Polynomial.C (LaurentPolynomial.C b + LaurentPolynomial.C c * LaurentPolynomial.T 1)

private abbrev Quad {R : Type*} [CommRing R] (b c : R) := AdjoinRoot (quadPoly b c)

private def base {R : Type*} [CommRing R] (b c : R) : R →+* Quad b c :=
  (AdjoinRoot.of (quadPoly b c)).comp LaurentPolynomial.C

private def w {R : Type*} [CommRing R] (b c : R) : (Quad b c)ˣ :=
  Units.map (AdjoinRoot.of (quadPoly b c)).toMonoidHom
    (LaurentPolynomial.isUnit_T (R := R) 1).unit

private abbrev z {R : Type*} [CommRing R] (b c : R) : Quad b c :=
  AdjoinRoot.root (quadPoly b c)

private lemma w_val {R : Type*} [CommRing R] (b c : R) :
    (w b c).val = AdjoinRoot.of (quadPoly b c) (LaurentPolynomial.T 1) :=
  congrArg (AdjoinRoot.of (quadPoly b c)) (IsUnit.unit_spec _)

private lemma z_sq {R : Type*} [CommRing R] (b c : R) :
    z b c ^ 2 = base b c b + base b c c * (w b c).val := by
  have h := AdjoinRoot.eval₂_root (quadPoly b c)
  change Polynomial.eval₂ (AdjoinRoot.of (quadPoly b c)) (z b c)
    (Polynomial.X ^ 2 -
      Polynomial.C (LaurentPolynomial.C b + LaurentPolynomial.C c * LaurentPolynomial.T 1)) = 0 at h
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_add, map_mul, ← w_val, sub_eq_zero] at h
  exact h

private def quadLift {R S : Type*} [CommRing R] [CommRing S] {b c : R}
    (f : R →+* S) (w' : Sˣ) (z' : S) (h : z' ^ 2 = f b + f c * w'.val) :
    Quad b c →+* S :=
  AdjoinRoot.lift (LaurentPolynomial.eval₂ f w') z' (by
    simpa [quadPoly, sub_eq_zero] using h)

private lemma quadLift_base {R S : Type*} [CommRing R] [CommRing S] {b c : R}
    (f : R →+* S) (w' : Sˣ) (z' : S) (h : z' ^ 2 = f b + f c * w'.val) (r : R) :
    quadLift f w' z' h (base b c r) = f r := by
  simp [quadLift, base]

private lemma quadLift_w {R S : Type*} [CommRing R] [CommRing S] {b c : R}
    (f : R →+* S) (w' : Sˣ) (z' : S) (h : z' ^ 2 = f b + f c * w'.val) :
    quadLift f w' z' h (w b c).val = w'.val := by
  simp [quadLift, w_val]

private lemma quadLift_z {R S : Type*} [CommRing R] [CommRing S] {b c : R}
    (f : R →+* S) (w' : Sˣ) (z' : S) (h : z' ^ 2 = f b + f c * w'.val) :
    quadLift f w' z' h (z b c) = z' := by
  simp [quadLift]

private lemma laurent_ext {R S : Type*} [CommRing R] [CommRing S] {f g : L R →+* S}
    (hc : ∀ r : R, f (LaurentPolynomial.C r) = g (LaurentPolynomial.C r))
    (hw : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
  apply Polynomial.ringHom_ext
  · intro r
    simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C] using hc r
  · simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X] using hw

private lemma quad_ext {R S : Type*} [CommRing R] [CommRing S] {b c : R}
    {f g : Quad b c →+* S} (hc : ∀ r : R, f (base b c r) = g (base b c r))
    (hw : f (w b c).val = g (w b c).val)
    (hz : f (z b c) = g (z b c)) : f = g := by
  apply AdjoinRoot.ringHom_ext _ hz
  apply laurent_ext
  · exact hc
  · simpa only [RingHom.comp_apply, w_val] using hw

private def quadMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (b c : R) :
    Quad b c →+* Quad (f b) (f c) :=
  quadLift ((base (f b) (f c)).comp f) (w (f b) (f c)) (z (f b) (f c)) (z_sq (f b) (f c))

private lemma quadMap_base {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (b c r : R) :
    quadMap f b c (base b c r) = base (f b) (f c) (f r) := by
  simp only [quadMap, quadLift_base, RingHom.comp_apply]

private lemma quadMap_w {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (b c : R) :
    quadMap f b c (w b c).val = (w (f b) (f c)).val := by
  simp only [quadMap, quadLift_w]

private lemma quadMap_z {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (b c : R) :
    quadMap f b c (z b c) = z (f b) (f c) := by
  simp only [quadMap, quadLift_z]

private lemma quadPushout {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (b c : R) :
    IsPushout (CommRingCat.ofHom (base b c)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (quadMap f b c)) (CommRingCat.ofHom (base (f b) (f c))) := by
  have hcomm : CommRingCat.ofHom (base b c) ≫ CommRingCat.ofHom (quadMap f b c) =
      CommRingCat.ofHom f ≫ CommRingCat.ofHom (base (f b) (f c)) := by
    ext r
    exact quadMap_base f b c r
  refine ⟨⟨hcomm⟩, ⟨PushoutCocone.isColimitAux' (PushoutCocone.mk _ _ hcomm) ?_⟩⟩
  intro s
  have hs (r : R) : s.inl.hom (base b c r) = s.inr.hom (f r) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) r
  let uw := Units.map s.inl.hom.toMonoidHom (w b c)
  have huw : uw.val = s.inl.hom (w b c).val := rfl
  have hz : s.inl.hom (z b c) ^ 2 = s.inr.hom (f b) + s.inr.hom (f c) * uw.val := by
    rw [huw]
    simpa only [map_pow, map_add, map_mul, hs] using congrArg s.inl.hom (z_sq b c)
  let k := quadLift s.inr.hom uw (s.inl.hom (z b c)) hz
  refine ⟨CommRingCat.ofHom k, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply quad_ext
    · intro r
      change k (quadMap f b c (base b c r)) = _
      rw [quadMap_base, hs]
      exact quadLift_base _ _ _ _ _
    · change k (quadMap f b c (w b c).val) = _
      rw [quadMap_w]
      exact quadLift_w _ _ _ _
    · change k (quadMap f b c (z b c)) = _
      rw [quadMap_z]
      exact quadLift_z _ _ _ _
  · ext r
    exact quadLift_base s.inr.hom uw _ hz r
  · intro m hm₀ hm₁
    apply CommRingCat.hom_ext
    apply quad_ext
    · intro r
      change m.hom (base (f b) (f c) r) = k _
      rw [show m.hom (base (f b) (f c) r) = s.inr.hom r from
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm₁) r]
      exact (quadLift_base _ _ _ _ _).symm
    · have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm₀) (w b c).val
      change m.hom (quadMap f b c (w b c).val) = _ at hh
      rw [quadMap_w] at hh
      change _ = k (w (f b) (f c)).val
      exact hh.trans (huw.symm.trans (quadLift_w _ _ _ _).symm)
    · have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm₀) (z b c)
      change m.hom (quadMap f b c (z b c)) = _ at hh
      rw [quadMap_z] at hh
      exact hh.trans (quadLift_z s.inr.hom uw _ hz).symm

private abbrev family {R : Type u} [CommRing R] (b c : R) :
    Spec (CommRingCat.of (Quad b c)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (base b c))

private lemma family_quad {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (b c : R) :
    IsPullback (Spec.map (CommRingCat.ofHom (quadMap f b c))) (family (f b) (f c))
      (family b c) (Spec.map (CommRingCat.ofHom f)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (quadPushout f b c)

private lemma laurent_tower (R : Type*) [CommRing R] : IsScalarTower R (Polynomial R) (L R) :=
  IsScalarTower.of_algebraMap_eq' (by
    ext r
    simp [Polynomial.algebraMap_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      ← LaurentPolynomial.C_eq_algebraMap])

private lemma family_fp {R : Type u} [CommRing R] (b c : R) :
    LocallyOfFinitePresentation (family b c) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
  change (algebraMap R (Quad b c)).FinitePresentation
  rw [RingHom.finitePresentation_algebraMap]
  letI := laurent_tower R
  have h : Algebra.FinitePresentation (Polynomial R) (L R) :=
    IsLocalization.Away.finitePresentation (Polynomial.X : Polynomial R)
  have : Algebra.FinitePresentation R (L R) :=
    Algebra.FinitePresentation.trans R (Polynomial R) (L R)
  infer_instance

private lemma family_flat {R : Type u} [CommRing R] (b c : R) :
    Flat (family b c) := by
  apply Flat.SpecMap_iff.mpr
  change (algebraMap R (Quad b c)).Flat
  rw [RingHom.flat_algebraMap_iff]
  letI := laurent_tower R
  have : Module.Flat (Polynomial R) (L R) :=
    IsLocalization.flat _ (Submonoid.powers (Polynomial.X : Polynomial R))
  have : Module.Flat R (L R) := Module.Flat.trans R (Polynomial R) (L R)
  have hmon : (quadPoly b c).Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have : Module.Free (L R) (Quad b c) := hmon.free_adjoinRoot
  exact Module.Flat.trans R (L R) (Quad b c)


private abbrev R (k : Type*) [CommRing k] := Polynomial (L k)

private abbrev r (k : Type*) [CommRing k] : L k := LaurentPolynomial.T 1

private def ru (k : Type*) [CommRing k] : (L k)ˣ :=
  (LaurentPolynomial.isUnit_T (R := k) 1).unit

private lemma ru_val (k : Type*) [CommRing k] : (ru k).val = r k :=
  IsUnit.unit_spec _

private abbrev bp (k : Type*) [CommRing k] : R k := Polynomial.C (r k)

private abbrev s (k : Type*) [CommRing k] : R k := Polynomial.X

private def cp (k : Type*) [CommRing k] : R k := s k ^ 2 - bp k * (bp k - 1) ^ 2

private def squareR (k : Type*) [CommRing k] : R k →+* R k :=
  Polynomial.mapRingHom (LaurentPolynomial.eval₂ LaurentPolynomial.C ((ru k) ^ 2))

private def negR (k : Type*) [CommRing k] : R k →+* R k :=
  Polynomial.mapRingHom (LaurentPolynomial.eval₂ LaurentPolynomial.C (-(ru k)))

private lemma squareR_bp (k : Type*) [CommRing k] : squareR k (bp k) = bp k ^ 2 := by
  simp [squareR, ru_val, ← map_pow]

private lemma negR_bp (k : Type*) [CommRing k] : negR k (bp k) = -bp k := by
  simp [negR, ru_val]

private lemma squareR_s (k : Type*) [CommRing k] : squareR k (s k) = s k := by
  simp [squareR]

private lemma negR_s (k : Type*) [CommRing k] : negR k (s k) = s k := by
  simp [negR]

private lemma negR_comp_squareR (k : Type*) [CommRing k] :
    (negR k).comp (squareR k) = squareR k := by
  apply Polynomial.ringHom_ext
  · intro a
    have h : (LaurentPolynomial.eval₂ LaurentPolynomial.C (-(ru k))).comp
        (LaurentPolynomial.eval₂ LaurentPolynomial.C ((ru k)^2)) =
      LaurentPolynomial.eval₂ LaurentPolynomial.C ((ru k)^2) := by
      apply laurent_ext
      · intro x
        simp
      · simp [ru_val]
    simpa [squareR, negR] using
      congrArg (Polynomial.C : L k →+* R k) (RingHom.congr_fun h a)
  · simp only [RingHom.comp_apply, squareR_s, negR_s]

private def curve (k : Type*) [CommRing k] : R k →+* L k :=
  Polynomial.evalRingHom (r k * (r k ^ 2 - 1))

private lemma curve_bp (k : Type*) [CommRing k] : curve k (bp k) = r k := by
  simp [curve]

private lemma curve_s (k : Type*) [CommRing k] : curve k (s k) = r k * (r k ^ 2 - 1) := by
  simp [curve]

private lemma curve_squareR_cp (k : Type*) [CommRing k] :
    curve k (squareR k (cp k)) = 0 := by
  simp only [cp, map_sub, map_pow, map_mul, map_one, squareR_s, squareR_bp, curve_s, curve_bp]
  ring

private def valueAt (k : Type*) [CommRing k] (a : kˣ) (b : L k) : R k →+* k :=
  (LaurentPolynomial.eval₂ (RingHom.id k) a).comp (Polynomial.evalRingHom b)

private lemma curve_at_one (k : Type*) [CommRing k] :
    (LaurentPolynomial.eval₂ (RingHom.id k) 1).comp (curve k) = valueAt k 1 0 := by
  apply Polynomial.ringHom_ext <;> simp [curve, valueAt]

private lemma curve_at_neg_one (k : Type*) [CommRing k] :
    (LaurentPolynomial.eval₂ (RingHom.id k) (-1)).comp ((curve k).comp (negR k)) =
      valueAt k 1 0 := by
  apply Polynomial.ringHom_ext
  · intro a
    have h : (LaurentPolynomial.eval₂ (RingHom.id k) (-1)).comp
        (LaurentPolynomial.eval₂ LaurentPolynomial.C (-(ru k))) =
      LaurentPolynomial.eval₂ (RingHom.id k) 1 := by
      apply laurent_ext
      · intro x
        simp
      · simp [ru_val]
    simpa [negR, curve, valueAt] using RingHom.congr_fun h a
  · simp [negR, curve, valueAt]

private lemma sign_square {k K : Type*} [Field k] [Field K] (φ : R k →+* K)
    (hc : φ (cp k) = 0) : ∃ d : K, d ^ 2 = φ (bp k) ∧ d ≠ 0 := by
  have hb : φ (bp k) ≠ 0 :=
    ((LaurentPolynomial.isUnit_T (R := k) 1).map (φ.comp Polynomial.C)).ne_zero
  have heq : φ (s k) ^ 2 = φ (bp k) * (φ (bp k) - 1) ^ 2 := by
    simpa only [cp, map_sub, map_pow, map_mul, map_one, sub_eq_zero] using hc
  by_cases h : φ (bp k) = 1
  · exact ⟨1, by simp [h], one_ne_zero⟩
  · have h' : φ (bp k) - 1 ≠ 0 := sub_ne_zero.mpr h
    have hsq : (φ (s k) / (φ (bp k) - 1)) ^ 2 = φ (bp k) := by
      rw [div_pow, heq, mul_div_cancel_right₀ _ (pow_ne_zero _ h')]
    exact ⟨_, hsq, fun hz => hb (by simpa [hz] using hsq.symm)⟩

private lemma squareR_cp_ne_zero (k : Type*) [Field k] : squareR k (cp k) ≠ 0 := by
  intro h
  have hv := congrArg (valueAt k 1 1) h
  have hbp : valueAt k 1 1 (bp k) = 1 := by simp [valueAt]
  have hs : valueAt k 1 1 (s k) = 1 := by simp [valueAt]
  simp only [cp, map_sub, map_pow, map_mul, map_one, map_zero, squareR_bp, squareR_s,
    hbp, hs, one_pow, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hv
  exact one_ne_zero hv

private lemma field_two_ne_zero {k K : Type*} [Field k] [CharZero k] [Field K]
    (φ : R k →+* K) : (2 : K) ≠ 0 := by
  let ι : k →+* K := φ.comp (Polynomial.C.comp LaurentPolynomial.C)
  have h : ι (2 : k) ≠ 0 :=
    ((isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map ι).ne_zero
  rwa [map_ofNat] at h

private lemma frac_curve_specializes {k : Type u} [Field k]
    (e : Spec (CommRingCat.of (FractionRing (L k)))) :
    Spec.map (CommRingCat.ofHom ((algebraMap (L k) (FractionRing (L k))).comp (curve k))) e ⤳
      Spec.map (CommRingCat.ofHom (valueAt k 1 0)) (default : Spec (CommRingCat.of k)) := by
  let i := algebraMap (L k) (FractionRing (L k))
  let c := Spec.map (CommRingCat.ofHom (curve k))
  let d := Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id k) 1))
  have h : Spec.map (CommRingCat.ofHom i) e = (⊥ : PrimeSpectrum (L k)) := by
    apply PrimeSpectrum.ext
    letI : e.asIdeal.IsPrime := (show PrimeSpectrum (FractionRing (L k)) from e).isPrime
    change Ideal.comap i e.asIdeal = ⊥
    rw [Ideal.eq_bot_of_prime e.asIdeal, Ideal.comap_bot_of_injective i
      (IsFractionRing.injective (L k) (FractionRing (L k)))]
  rw [show CommRingCat.ofHom (i.comp (curve k)) =
    CommRingCat.ofHom (curve k) ≫ CommRingCat.ofHom i from rfl, Spec.map_comp, Scheme.Hom.comp_apply]
  change c (Spec.map (CommRingCat.ofHom i) e) ⤳ _
  rw [h, ← curve_at_one]
  change c (⊥ : PrimeSpectrum (L k)) ⤳ (d ≫ c) default
  rw [Scheme.Hom.comp_apply]
  apply Specializes.map _ c.continuous
  exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le

private lemma frac_curve_neg_specializes {k : Type u} [Field k]
    (e : Spec (CommRingCat.of (FractionRing (L k)))) :
    (Spec.map (CommRingCat.ofHom ((algebraMap (L k) (FractionRing (L k))).comp
      (curve k))) ≫ Spec.map (CommRingCat.ofHom (negR k))) e ⤳
      Spec.map (CommRingCat.ofHom (valueAt k 1 0)) (default : Spec (CommRingCat.of k)) := by
  let i := algebraMap (L k) (FractionRing (L k))
  let c := Spec.map (CommRingCat.ofHom ((curve k).comp (negR k)))
  let d := Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id k) (-1)))
  have h : Spec.map (CommRingCat.ofHom i) e = (⊥ : PrimeSpectrum (L k)) := by
    apply PrimeSpectrum.ext
    letI : e.asIdeal.IsPrime := (show PrimeSpectrum (FractionRing (L k)) from e).isPrime
    change Ideal.comap i e.asIdeal = ⊥
    rw [Ideal.eq_bot_of_prime e.asIdeal, Ideal.comap_bot_of_injective i
      (IsFractionRing.injective (L k) (FractionRing (L k)))]
  rw [← Spec.map_comp]
  change (Spec.map (CommRingCat.ofHom i) ≫ c) e ⤳ _
  rw [Scheme.Hom.comp_apply, h, ← curve_at_neg_one]
  change c (⊥ : PrimeSpectrum (L k)) ⤳ (d ≫ c) default
  rw [Scheme.Hom.comp_apply]
  apply Specializes.map _ c.continuous
  exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le


private def genericPoly {K : Type*} [Field K] (b : K) : Polynomial K :=
  Polynomial.X ^ 2 - Polynomial.C b

private lemma genericPoly_ne_zero {K : Type*} [Field K] (b : K) : genericPoly b ≠ 0 :=
  (Polynomial.monic_X_pow_sub_C b (by decide : 2 ≠ 0)).ne_zero

private def genericEquiv {K : Type*} [Field K] (b c : K) (hc : c ≠ 0) :
    Quad b c ≃+* Localization.Away (genericPoly b) := by
  let S := Localization.Away (genericPoly b)
  let i := algebraMap (Polynomial K) S
  let k := i.comp Polynomial.C
  let u : Sˣ := ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map k).unit *
    (IsLocalization.Away.algebraMap_isUnit (S := S) (genericPoly b)).unit
  have hu : u.val = k c⁻¹ * i (genericPoly b) := by
    change _ = _
    simp only [u, Units.val_mul, IsUnit.unit_spec, i]
  have heq : (i Polynomial.X) ^ 2 = k b + k c * u.val := by
    have hci : k c * k c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    rw [hu, ← mul_assoc, hci, one_mul]
    simp only [genericPoly, map_sub, map_pow, RingHom.comp_apply, k]
    ring
  let F := quadLift k u (i Polynomial.X) heq
  let j := Polynomial.eval₂RingHom (base b c) (z b c)
  have hj : j (genericPoly b) = base b c c * (w b c).val := by
    simp [j, genericPoly, z_sq]
  have hj' : IsUnit (j (genericPoly b)) := by
    rw [hj]
    exact ((isUnit_iff_ne_zero.mpr hc).map (base b c)).mul (w b c).isUnit
  let G : S →+* Quad b c := IsLocalization.Away.lift (g := j) (genericPoly b) hj'
  have hG (p : Polynomial K) : G (i p) = j p := IsLocalization.Away.lift_eq _ _ _
  refine RingEquiv.ofRingHom F G ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers (genericPoly b))
    apply Polynomial.ringHom_ext
    · intro a
      change F (G (i (Polynomial.C a))) = i (Polynomial.C a)
      rw [hG]
      have hja : j (Polynomial.C a) = base b c a := by simp [j]
      rw [hja]
      exact quadLift_base _ _ _ _ _
    · change F (G (i Polynomial.X)) = i Polynomial.X
      rw [hG]
      have hjx : j Polynomial.X = z b c := by simp [j]
      rw [hjx]
      exact quadLift_z _ _ _ _
  · apply quad_ext
    · intro a
      change G (F (base b c a)) = _
      have hf : F (base b c a) = i (Polynomial.C a) := quadLift_base _ _ _ _ _
      rw [hf, hG]
      simp [j]
    · change G (F (w b c).val) = _
      have hf : F (w b c).val = u.val := quadLift_w _ _ _ _
      rw [hf, hu, map_mul, show k c⁻¹ = i (Polynomial.C c⁻¹) from rfl, hG, hG, hj]
      have hjc : j (Polynomial.C c⁻¹) = base b c c⁻¹ := by simp [j]
      rw [hjc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      rfl
    · change G (F (z b c)) = z b c
      have hf : F (z b c) = i Polynomial.X := quadLift_z _ _ _ _
      rw [hf, hG]
      simp [j]

private lemma split_id {K : Type*} [Field K] (d : K) :
    quadPoly (d ^ 2) 0 =
      (Polynomial.X - Polynomial.C (LaurentPolynomial.C d)) *
      (Polynomial.X - Polynomial.C (-LaurentPolynomial.C d)) := by
  simp only [quadPoly, map_zero, zero_mul, add_zero, map_pow, map_neg]
  ring

private def splitCoprime {K : Type*} [Field K] (d : K) (hd : d ≠ 0) (h2 : (2 : K) ≠ 0) :
    IsCoprime (Ideal.span {Polynomial.X - Polynomial.C (LaurentPolynomial.C d)})
      (Ideal.span {Polynomial.X - Polynomial.C (-LaurentPolynomial.C d)}) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  let x : Polynomial (L K) := Polynomial.X - Polynomial.C (LaurentPolynomial.C d)
  let y : Polynomial (L K) := Polynomial.X - Polynomial.C (-LaurentPolynomial.C d)
  change Ideal.span {x} ⊔ Ideal.span {y} = ⊤
  have hx : x ∈ Ideal.span {x} ⊔ Ideal.span {y} :=
    Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hy : y ∈ Ideal.span {x} ⊔ Ideal.span {y} :=
    Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have he : y - x = Polynomial.C (LaurentPolynomial.C (2 * d)) := by
    simp [x, y, map_ofNat]
    ring
  apply Ideal.eq_top_of_isUnit_mem _ (sub_mem hy hx)
  rw [he]
  exact ((isUnit_iff_ne_zero.mpr (mul_ne_zero h2 hd)).map LaurentPolynomial.C).map Polynomial.C

private def splitEquiv {K : Type*} [Field K] (d : K) (hd : d ≠ 0) (h2 : (2 : K) ≠ 0) :
    Quad (d ^ 2) (0 : K) ≃+* L K × L K :=
  let e := Ideal.quotEquivOfEq (show Ideal.span {quadPoly (d ^ 2) (0 : K)} =
      Ideal.span {Polynomial.X - Polynomial.C (LaurentPolynomial.C d)} *
      Ideal.span {Polynomial.X - Polynomial.C (-LaurentPolynomial.C d)} by
    rw [split_id, Ideal.span_singleton_mul_span_singleton])
  e.trans ((Ideal.quotientMulEquivQuotientProd _ _ (splitCoprime d hd h2)).trans
    ((Polynomial.quotientSpanXSubCAlgEquiv (LaurentPolynomial.C d)).toRingEquiv.prodCongr
      (Polynomial.quotientSpanXSubCAlgEquiv (-LaurentPolynomial.C d)).toRingEquiv))

private lemma splitEquiv_mk {K : Type*} [Field K] (d : K) (hd : d ≠ 0) (h2 : (2 : K) ≠ 0)
    (p : Polynomial (L K)) :
    splitEquiv d hd h2 (AdjoinRoot.mk (quadPoly (d ^ 2) 0) p) =
      (p.eval (LaurentPolynomial.C d), p.eval (-LaurentPolynomial.C d)) := by
  rfl

private lemma splitEquiv_z {K : Type*} [Field K] (d : K) (hd : d ≠ 0) (h2 : (2 : K) ≠ 0) :
    splitEquiv d hd h2 (z (d ^ 2) 0) =
      (LaurentPolynomial.C d, -LaurentPolynomial.C d) := by
  change splitEquiv d hd h2 (AdjoinRoot.mk (quadPoly (d ^ 2) 0) Polynomial.X) = _
  rw [splitEquiv_mk]
  simp

private lemma splitEquiv_base {K : Type*} [Field K] (d : K) (hd : d ≠ 0)
    (h2 : (2 : K) ≠ 0) (x : K) :
    splitEquiv d hd h2 (base (d ^ 2) 0 x) = (LaurentPolynomial.C x, LaurentPolynomial.C x) := by
  change splitEquiv d hd h2 (AdjoinRoot.mk _ (Polynomial.C (LaurentPolynomial.C x))) = _
  rw [splitEquiv_mk]
  simp


private noncomputable abbrev changeBase {X Y S T : Scheme.{u}} (f : Y ⟶ X) (q : S ⟶ X) (r : T ⟶ X)
    (a : S ⟶ T) (ha : a ≫ r = q) : pullback f q ⟶ pullback f r :=
  pullback.map f q f r (𝟙 Y) a (𝟙 X) (by simp) (by simpa using ha.symm)

private lemma changeBase_comp {X Y S T B : Scheme.{u}} (f : Y ⟶ X) (q : S ⟶ X)
    (r : T ⟶ X) (p : B ⟶ X) (a : S ⟶ T) (b : T ⟶ B)
    (ha : a ≫ r = q) (hb : b ≫ p = r) :
    changeBase f q r a ha ≫ changeBase f r p b hb =
      changeBase f q p (a ≫ b) (by simp [ha, hb]) := by
  simpa only [Category.id_comp] using
    pullback.map_comp (𝟙 Y) (𝟙 Y) a b (𝟙 X) (𝟙 X)
      (f := f) (g := q) (f' := f) (g' := r) (f'' := f) (g'' := p)
      (by simp) (by simpa using ha.symm) (by simp) (by simpa using hb.symm)

private abbrev represents {X Y Z : Scheme.{u}} (f : Y ⟶ X) (p : Z ⟶ X)
    (U : (pullback f p).Opens) : Prop :=
  ∀ (T : Scheme.{u}) (q : T ⟶ X),
    Set.BijOn (fun g : {g : T ⟶ Z // g ≫ p = q} =>
      changeBase f q p g.val g.property ⁻¹ᵁ U)
      Set.univ {W | IsRelativeComponent (pullback.snd f q) W}

private lemma agree_of_restriction {X Y Z S T : Scheme.{u}} {f : Y ⟶ X} {p : Z ⟶ X}
    {U : (pullback f p).Opens} (rep : represents f p U) {q : T ⟶ X}
    (a : S ⟶ T) (g₀ g₁ : T ⟶ Z) (hg₀ : g₀ ≫ p = q) (hg₁ : g₁ ≫ p = q)
    (h : changeBase f (a ≫ q) q a rfl ⁻¹ᵁ (changeBase f q p g₀ hg₀ ⁻¹ᵁ U) =
         changeBase f (a ≫ q) q a rfl ⁻¹ᵁ (changeBase f q p g₁ hg₁ ⁻¹ᵁ U)) :
    a ≫ g₀ = a ≫ g₁ := by
  have heq := (rep S (a ≫ q)).injOn (Set.mem_univ ⟨a ≫ g₀, by simp [hg₀]⟩)
    (Set.mem_univ ⟨a ≫ g₁, by simp [hg₁]⟩)
  apply congrArg Subtype.val (heq ?_)
  simpa only [← Scheme.Hom.comp_preimage, changeBase_comp] using h

private lemma splitCoverObstruction {X Y B E : Scheme.{u}} (f : Y ⟶ X) (q : B ⟶ X)
    [IsReduced B] (σ : B ⟶ B) (hσ : σ ≫ q = q)
    (W : (pullback f q).Opens) (hW : IsRelativeComponent (pullback.snd f q) W)
    (V : B.Opens) (hV : Dense (V : Set B))
    (hagree : changeBase f (V.ι ≫ q) q V.ι rfl ⁻¹ᵁ W =
      changeBase f (V.ι ≫ q) q (V.ι ≫ σ) (by simp [hσ]) ⁻¹ᵁ W)
    (t : E ⟶ B) (b : B) (hb₀ : ∀ e : E, t e ⤳ b)
    (hb₁ : ∀ e : E, σ (t e) ⤳ b)
    (hdiff : changeBase f (t ≫ q) q t rfl ⁻¹ᵁ W ≠
      changeBase f (t ≫ q) q (t ≫ σ) (by simp [hσ]) ⁻¹ᵁ W)
    {Z : Scheme.{u}} (p : Z ⟶ X) (U : (pullback f p).Opens) :
    ¬ represents f p U := by
  intro rep
  obtain ⟨⟨g, hg⟩, -, hgW⟩ := (rep B q).surjOn hW
  change changeBase f q p g hg ⁻¹ᵁ U = W at hgW
  have hpre {A : Scheme.{u}} (a : A ⟶ B) :
      changeBase f (a ≫ q) q a rfl ⁻¹ᵁ
        (changeBase f q p (σ ≫ g) (by simp [hg, hσ]) ⁻¹ᵁ U) =
      changeBase f (a ≫ q) q (a ≫ σ) (by simp [hσ]) ⁻¹ᵁ W := by
    rw [← hgW]
    simp only [← Scheme.Hom.comp_preimage, changeBase_comp, Category.assoc]
  have hv : V.ι ≫ g = V.ι ≫ σ ≫ g := by
    apply agree_of_restriction rep V.ι g (σ ≫ g) hg (by simp [hg, hσ])
    rw [hgW, hpre]
    exact hagree
  obtain ⟨N, hN, hbN, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Z) (x := g b) (U := ⊤) (by simp)
  let L : B.Opens := (g ⁻¹ᵁ N) ⊓ ((σ ≫ g) ⁻¹ᵁ N)
  have htL : Set.range t ⊆ (L : Set B) := by
    rintro _ ⟨e, rfl⟩
    exact ⟨(hb₀ e).mem_open (g ⁻¹ᵁ N).isOpen hbN,
      (hb₁ e).mem_open (g ⁻¹ᵁ N).isOpen hbN⟩
  let tL : E ⟶ L := IsOpenImmersion.lift L.ι t (by
    rwa [Scheme.Opens.range_ι])
  have htL' : tL ≫ L.ι = t := IsOpenImmersion.lift_fac _ _ _
  let g₀ : (L : Scheme) ⟶ (N : Scheme) := IsOpenImmersion.lift N.ι (L.ι ≫ g) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact x.property.1)
  let g₁ : (L : Scheme) ⟶ (N : Scheme) := IsOpenImmersion.lift N.ι (L.ι ≫ σ ≫ g) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact x.property.2)
  have h₀ : g₀ ≫ N.ι = L.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have h₁ : g₁ ≫ N.ι = L.ι ≫ σ ≫ g := IsOpenImmersion.lift_fac _ _ _
  let D : (L : Scheme).Opens := L.ι ⁻¹ᵁ V
  have hd : IsDominant D.ι := by
    rw [isDominant_iff]
    change Dense (Set.range D.ι)
    rw [Scheme.Opens.range_ι]
    exact hV.preimage L.ι.isOpenMap
  let a : (D : Scheme) ⟶ (V : Scheme) := IsOpenImmersion.lift V.ι (D.ι ≫ L.ι) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact x.property)
  have ha : a ≫ V.ι = D.ι ≫ L.ι := IsOpenImmersion.lift_fac _ _ _
  letI : IsAffine (N : Scheme) := hN
  have heq : g₀ = g₁ := by
    apply ext_of_isDominant_of_isSeparated (terminal.from (N : Scheme)) (by simp) D.ι
    rw [← cancel_mono N.ι]
    simp only [Category.assoc, h₀, h₁, ← Category.assoc D.ι L.ι, ← ha]
    simpa only [Category.assoc] using congrArg (fun m => a ≫ m) hv
  have htg : t ≫ g = t ≫ σ ≫ g := by
    rw [← htL', Category.assoc, Category.assoc, ← h₀, ← h₁, heq]
  have htg' : (⟨t ≫ g, by simp [hg]⟩ : {m : E ⟶ Z // m ≫ p = t ≫ q}) =
      ⟨(t ≫ σ) ≫ g, by simp [hg, hσ]⟩ := Subtype.ext (by simpa only [Category.assoc] using htg)
  apply hdiff
  have h := congrArg (fun m : {m : E ⟶ Z // m ≫ p = t ≫ q} =>
    changeBase f (t ≫ q) p m.val m.property ⁻¹ᵁ U) htg'
  simpa only [← hgW, ← Scheme.Hom.comp_preimage, changeBase_comp] using h


private lemma familyRing_domain {K : Type u} [Field K] (b c : K) (hc : c ≠ 0) :
    IsDomain (Quad b c) := by
  letI : IsDomain (Localization.Away (genericPoly b)) :=
    IsLocalization.Away.isDomain _ (genericPoly_ne_zero b)
  exact Function.Injective.isDomain (genericEquiv b c hc).toRingHom
    (genericEquiv b c hc).injective

private lemma family_reduced {k : Type u} [Field k] [CharZero k] :
    GeometricallyReduced (family (bp k) (cp k)) := by
  rw [GeometricallyReduced.eq_geometrically, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  refine @isReduced_of_isOpenImmersion _ _ (family_quad φ.hom (bp k) (cp k)).isoPullback.inv inferInstance ?_
  change IsReduced (Spec (CommRingCat.of (Quad (φ.hom (bp k)) (φ.hom (cp k)))))
  apply (affine_isReduced_iff _).mpr
  by_cases h : φ.hom (cp k) = 0
  · obtain ⟨d, hd, hd₀⟩ := sign_square φ.hom h
    rw [← hd, h]
    exact isReduced_of_injective (splitEquiv d hd₀ (field_two_ne_zero φ.hom)).toRingHom
      (splitEquiv d hd₀ (field_two_ne_zero φ.hom)).injective
  · letI := familyRing_domain (φ.hom (bp k)) (φ.hom (cp k)) h
    infer_instance

private lemma connected_of_iso {A B : Scheme.{u}} (e : A ≅ B) [ConnectedSpace A] :
    ConnectedSpace B :=
  e.hom.homeomorph.connectedSpace_iff.mp inferInstance

private lemma family_genericConnected {K : Type u} [Field K] (b c : K) (hc : c ≠ 0) :
    GeometricallyConnected (family b c) := by
  rw [GeometricallyConnected.eq_geometrically,
    geometrically_iff_of_isClosedUnderIsomorphisms]
  intro F _ y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  letI := familyRing_domain (φ.hom b) (φ.hom c) (fun h => hc (φ.hom.injective (h.trans (map_zero _).symm)))
  exact connected_of_iso (family_quad φ.hom b c).isoPullback

private abbrev laurentSpec (K : Type u) [CommRing K] :
    Spec (CommRingCat.of (L K)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom LaurentPolynomial.C)

private def laurentMap {K F : Type u} [CommRing K] [CommRing F] (φ : K →+* F) :
    L K →+* L F :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp φ) (ru F)

private lemma laurentPushout {K F : Type u} [CommRing K] [CommRing F] (φ : K →+* F) :
    IsPushout (CommRingCat.ofHom (LaurentPolynomial.C : K →+* L K)) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (laurentMap φ)) (CommRingCat.ofHom LaurentPolynomial.C) := by
  have h : CommRingCat.ofHom (LaurentPolynomial.C : K →+* L K) ≫
      CommRingCat.ofHom (laurentMap φ) =
      CommRingCat.ofHom φ ≫ CommRingCat.ofHom LaurentPolynomial.C := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change laurentMap φ (LaurentPolynomial.C a) = LaurentPolynomial.C (φ a)
    simp [laurentMap]
  refine ⟨⟨h⟩, ⟨PushoutCocone.isColimitAux' (PushoutCocone.mk _ _ h) ?_⟩⟩
  intro s
  let uw := Units.map s.inl.hom.toMonoidHom (ru K)
  let g := LaurentPolynomial.eval₂ s.inr.hom uw
  refine ⟨CommRingCat.ofHom g, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply laurent_ext
    · intro a
      have hs := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) a
      change s.inl.hom (LaurentPolynomial.C a) = s.inr.hom (φ a) at hs
      change g (laurentMap φ (LaurentPolynomial.C a)) = _
      simpa [g, laurentMap] using hs.symm
    · change g (laurentMap φ (r K)) = s.inl.hom (r K)
      simp [g, laurentMap, uw, ru_val]
  · ext a
    change g (LaurentPolynomial.C a) = _
    simp [g]
  · intro m hm₀ hm₁
    apply CommRingCat.hom_ext
    apply laurent_ext
    · intro a
      have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm₁) a
      change m.hom (LaurentPolynomial.C a) = s.inr.hom a at hh
      change m.hom (LaurentPolynomial.C a) = g (LaurentPolynomial.C a)
      simpa [g] using hh
    · have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm₀) (r K)
      change m.hom (laurentMap φ (r K)) = s.inl.hom (r K) at hh
      change m.hom (r F) = g (r F)
      simpa [g, laurentMap, uw, ru_val] using hh

private lemma laurent_connected (K : Type u) [Field K] :
    GeometricallyConnected (laurentSpec K) := by
  rw [GeometricallyConnected.eq_geometrically, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro F _ y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  exact connected_of_iso (isPullback_SpecMap_of_isPushout _ _ _ _
    (laurentPushout φ.hom)).isoPullback



private def splitIso {K : Type u} [Field K] (d : K) (hd : d ≠ 0) (h2 : (2 : K) ≠ 0) :
    Spec (CommRingCat.of (L K)) ⨿ Spec (CommRingCat.of (L K)) ≅
      Spec (CommRingCat.of (Quad (d ^ 2) (0 : K))) :=
  asIso (coprodSpec (L K) (L K)) ≪≫
    Scheme.Spec.mapIso (splitEquiv d hd h2).toCommRingCatIso.op

private lemma split_inl_family {K : Type u} [Field K] (d : K) (hd : d ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    coprod.inl ≫ (splitIso d hd h2).hom ≫ family (d ^ 2) 0 = laurentSpec K := by
  simp only [splitIso, Iso.trans_hom, asIso_hom, Category.assoc, coprodSpec_inl_assoc]
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact congrArg Prod.fst (splitEquiv_base d hd h2 a)

private lemma split_inr_family {K : Type u} [Field K] (d : K) (hd : d ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    coprod.inr ≫ (splitIso d hd h2).hom ≫ family (d ^ 2) 0 = laurentSpec K := by
  simp only [splitIso, Iso.trans_hom, asIso_hom, Category.assoc, coprodSpec_inr_assoc]
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact congrArg Prod.snd (splitEquiv_base d hd h2 a)

private lemma component_range {S T : Scheme.{u}} [ConnectedSpace S] (j : S ⟶ T)
    (hj : IsClopen (Set.range j)) {y : T} (hy : y ∈ Set.range j) :
    Set.range j = connectedComponent y :=
  (isConnected_range j.continuous).2.subset_connectedComponent hy |>.antisymm
    (hj.connectedComponent_subset hy)

private lemma component_opens {S T B : Scheme.{u}} {h : T ⟶ B} {j : S ⟶ T}
    [ConnectedSpace S] [IsOpenImmersion j] (hj : IsClopen (Set.range j))
    (hg : GeometricallyConnected (j ≫ h)) {y : T} (hy : y ∈ Set.range j) :
    ∃ C : T.Opens, (C : Set T) = connectedComponent y ∧ GeometricallyConnected (C.ι ≫ h) := by
  refine ⟨j.opensRange, component_range j hj hy, ?_⟩
  let e := IsOpenImmersion.isoOfRangeEq j j.opensRange.ι (by
    rw [Scheme.Opens.range_ι]
    rfl)
  have he : e.hom ≫ j.opensRange.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  rw [GeometricallyConnected.eq_geometrically] at hg ⊢
  rw [← MorphismProperty.cancel_left_of_respectsIso (geometrically (ConnectedSpace ·)) e.hom,
    ← Category.assoc, he]
  exact hg

private lemma split_ranges {K : Type u} [Field K] (d : K) (hd : d ≠ 0)
    (h2 : (2 : K) ≠ 0) {P : Scheme.{u}}
    (e : (Spec (CommRingCat.of (Quad (d ^ 2) (0 : K)))) ≅ P) :
    IsCompl (Set.range (coprod.inl ≫ (splitIso d hd h2 ≪≫ e).hom))
      (Set.range (coprod.inr ≫ (splitIso d hd h2 ≪≫ e).hom)) := by
  let i := (splitIso d hd h2 ≪≫ e).hom
  let S := Spec (CommRingCat.of (L K))
  have hi : Function.Bijective i := i.homeomorph.bijective
  change IsCompl (Set.range ((coprod.inl : S ⟶ S ⨿ S) ≫ i))
    (Set.range ((coprod.inr : S ⟶ S ⨿ S) ≫ i))
  change IsCompl (Set.range (i ∘ (coprod.inl : S ⟶ S ⨿ S)))
    (Set.range (i ∘ (coprod.inr : S ⟶ S ⨿ S)))
  rw [Set.range_comp, Set.range_comp, ← compl_eq_iff_isCompl,
    ← Set.image_compl_eq hi, (isCompl_range_inl_inr S S).compl_eq]

private lemma fiber_components_of_iso {K : Type u} [Field K] {P : Scheme.{u}}
    (b c : K) (g : P ⟶ Spec (CommRingCat.of K))
    (e : Spec (CommRingCat.of (Quad b c)) ≅ P) (he : e.hom ≫ g = family b c)
    (hs : c = 0 → ∃ d : K, d ^ 2 = b ∧ d ≠ 0) (h₂ : (2 : K) ≠ 0) (y : P) :
    ∃ C : P.Opens, (C : Set P) = connectedComponent y ∧ GeometricallyConnected (C.ι ≫ g) := by
  by_cases hc : c = 0
  · obtain ⟨d, rfl, hd₀⟩ := hs hc
    subst c
    let j₀ := coprod.inl ≫ (splitIso d hd₀ h₂ ≪≫ e).hom
    let j₁ := coprod.inr ≫ (splitIso d hd₀ h₂ ≪≫ e).hom
    have hcompl : IsCompl (Set.range j₀) (Set.range j₁) := split_ranges d hd₀ h₂ e
    have hopen₀ : IsOpen (Set.range j₀) := j₀.isOpenMap.isOpen_range
    have hopen₁ : IsOpen (Set.range j₁) := j₁.isOpenMap.isOpen_range
    have hcov : y ∈ Set.range j₀ ∪ Set.range j₁ := by
      change y ∈ (Set.range j₀ ⊔ Set.range j₁)
      rw [hcompl.sup_eq_top]
      trivial
    rcases hcov with hy | hy
    · apply component_opens (j := j₀) ⟨isOpen_compl_iff.mp (hcompl.compl_eq.symm ▸ hopen₁), hopen₀⟩ _ hy
      have hj : j₀ ≫ g = laurentSpec _ := by
        simpa [j₀, Category.assoc, he] using split_inl_family d hd₀ h₂
      rw [hj]
      exact laurent_connected _
    · apply component_opens (j := j₁) ⟨isOpen_compl_iff.mp (hcompl.symm.compl_eq.symm ▸ hopen₀), hopen₁⟩ _ hy
      have hj : j₁ ≫ g = laurentSpec _ := by
        simpa [j₁, Category.assoc, he] using split_inr_family d hd₀ h₂
      rw [hj]
      exact laurent_connected _
  · letI := familyRing_domain b c hc
    letI : ConnectedSpace (Spec (CommRingCat.of (Quad b c))) :=
      IrreducibleSpace.connectedSpace (PrimeSpectrum (Quad b c))
    apply component_opens (j := e.hom) _ _ (e.hom.homeomorph.surjective y)
    · have hsurj : Function.Surjective e.hom := e.hom.homeomorph.surjective
      rw [Set.range_eq_univ.mpr hsurj]
      exact isClopen_univ
    · rw [he]
      exact family_genericConnected b c hc


private lemma family_components {k : Type u} [Field k] [CharZero k] :
    FiberComponentsGeometricallyConnected (family (bp k) (cp k)) := by
  intro x
  let f := family (bp k) (cp k)
  let K := (Spec (CommRingCat.of (R k))).residueField x
  have hgen (κ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (R k)))
      (y : (pullback f κ : Scheme.{u})) :
      ∃ C : (pullback f κ : Scheme.{u}).Opens, (C : Set _) = connectedComponent y ∧
        GeometricallyConnected (C.ι ≫ pullback.snd f κ) := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective κ
    let h := family_quad φ.hom (bp k) (cp k)
    exact fiber_components_of_iso _ _ _ h.isoPullback h.isoPullback_hom_snd
      (sign_square φ.hom) (field_two_ne_zero φ.hom) y
  exact hgen ((Spec (CommRingCat.of (R k))).fromSpecResidueField x)



private abbrev sm {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom φ)

private lemma sm_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) : sm (ψ.comp φ) = sm ψ ≫ sm φ :=
  Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ)

private abbrev aiso {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (b c : A) :=
  (family_quad φ b c).isoPullback

private def bo {A : Type u} [CommRing A] (a : A) :
    (Spec (CommRingCat.of A)).Opens :=
  PrimeSpectrum.basicOpen a

private lemma sm_basic {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    sm φ ⁻¹ᵁ bo a = bo (φ a) :=
  PrimeSpectrum.comap_basicOpen φ a

private lemma quadMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (b c : A) :
    (quadMap ψ (φ b) (φ c)).comp (quadMap φ b c) = quadMap (ψ.comp φ) b c := by
  apply quad_ext
  · intro a
    simp only [RingHom.comp_apply, quadMap_base]
  · simp only [RingHom.comp_apply, quadMap_w]
  · simp only [RingHom.comp_apply, quadMap_z]

private lemma aiso_natural {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (b c : A) (h : sm ψ ≫ sm φ = sm (ψ.comp φ)) :
    (aiso (ψ.comp φ) b c).hom ≫ changeBase (family b c) (sm (ψ.comp φ)) (sm φ) (sm ψ) h =
      sm (quadMap ψ (φ b) (φ c)) ≫ (aiso φ b c).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, IsPullback.isoPullback_hom_fst]
    rw [← sm_comp, quadMap_comp]
  · simp only [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd]
    rw [← Category.assoc, IsPullback.isoPullback_hom_snd]
    exact (family_quad ψ (φ b) (φ c)).w.symm

private lemma aiso_natural_basic {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (b c : A)
    (a : Quad (φ b) (φ c)) (h : sm ψ ≫ sm φ = sm (ψ.comp φ)) :
    (aiso (ψ.comp φ) b c).hom ⁻¹ᵁ
      (changeBase (family b c) (sm (ψ.comp φ)) (sm φ) (sm ψ) h ⁻¹ᵁ
        ((aiso φ b c).inv ⁻¹ᵁ bo a)) =
      bo (quadMap ψ (φ b) (φ c) a) := by
  rw [← Scheme.Hom.comp_preimage, aiso_natural, ← Scheme.Hom.comp_preimage,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, sm_basic]

private lemma basicOpen_unit {A : Type u} [CommRing A] {a : A} (ha : IsUnit a) :
    bo a = ⊤ := by
  ext x
  exact ⟨fun _ => trivial, fun _ hm =>
    x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm ha)⟩

private def signOpen {k : Type u} [Field k] :
    (pullback (family (bp k) (cp k)) (sm (squareR k))).Opens :=
  (aiso (squareR k) (bp k) (cp k)).inv ⁻¹ᵁ
    bo (z (squareR k (bp k)) (squareR k (cp k)) +
      base (squareR k (bp k)) (squareR k (cp k)) (bp k))

private lemma signOpen_contains {k : Type u} [Field k] :
    (pullback.snd (family (bp k) (cp k)) (sm (squareR k))) ⁻¹ᵁ
      bo (squareR k (cp k)) ≤ signOpen (k := k) := by
  let b := squareR k (bp k)
  let c := squareR k (cp k)
  let e := aiso (squareR k) (bp k) (cp k)
  have h : (z b c + base b c (bp k)) * (z b c - base b c (bp k)) =
      base b c c * (w b c).val := by
    calc
      _ = z b c ^ 2 - (base b c (bp k)) ^ 2 := by ring
      _ = _ := by
        rw [z_sq, ← map_pow, ← squareR_bp]
        ring
  have he := (family_quad (squareR k) (bp k) (cp k)).isoPullback_inv_snd
  change e.inv ≫ family b c = _ at he
  rw [← he, Scheme.Hom.comp_preimage, signOpen]
  apply e.inv.preimage_mono
  change sm (base b c) ⁻¹ᵁ bo c ≤ _
  rw [sm_basic]
  have hu : PrimeSpectrum.basicOpen (w b c).val = ⊤ :=
    basicOpen_unit (w b c).isUnit
  change PrimeSpectrum.basicOpen (base b c c) ≤
    PrimeSpectrum.basicOpen (z b c + base b c (bp k))
  calc
    _ = PrimeSpectrum.basicOpen (base b c c) ⊓ PrimeSpectrum.basicOpen (w b c).val := by
      rw [hu, inf_top_eq]
    _ = PrimeSpectrum.basicOpen ((z b c + base b c (bp k)) *
        (z b c - base b c (bp k))) := by rw [h, PrimeSpectrum.basicOpen_mul]
    _ ≤ _ := PrimeSpectrum.basicOpen_mul_le_left _ _



private lemma split_sign_component {K : Type u} [Field K] (d : K) (hd : d ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    ∃ y : Spec (CommRingCat.of (Quad (d ^ 2) (0 : K))),
      (bo (z (d ^ 2) 0 + base (d ^ 2) 0 d) : Set (Spec (CommRingCat.of (Quad (d ^ 2) (0 : K))))) =
        connectedComponent y := by
  let S := Spec (CommRingCat.of (L K))
  let i := (splitIso d hd h2).hom
  let jl := (coprod.inl : S ⟶ S ⨿ S) ≫ i
  let jr := (coprod.inr : S ⟶ S ⨿ S) ≫ i
  let D : (Spec (CommRingCat.of (Quad (d ^ 2) (0 : K)))).Opens := bo (z (d ^ 2) 0 + base (d ^ 2) 0 d)
  have hcompl : IsCompl (Set.range jl) (Set.range jr) := by
    simpa [jl, jr, i] using split_ranges d hd h2 (Iso.refl _)
  have hsum : splitEquiv d hd h2 (z (d ^ 2) 0 + base (d ^ 2) 0 d) =
      (LaurentPolynomial.C (2 * d), 0) := by
    rw [map_add, splitEquiv_z, splitEquiv_base]
    ext <;> simp [two_mul]
  have hl : jl ⁻¹ᵁ D = ⊤ := by
    change (((coprod.inl : S ⟶ S ⨿ S) ≫ (splitIso d hd h2).hom) ⁻¹ᵁ D) = ⊤
    rw [show (splitIso d hd h2).hom = coprodSpec (L K) (L K) ≫
        (Scheme.Spec.mapIso (splitEquiv d hd h2).toCommRingCatIso.op).hom from rfl,
      ← Category.assoc, coprodSpec_inl (L K) (L K)]
    change (sm (RingHom.fst (L K) (L K)) ≫ sm (splitEquiv d hd h2).toRingHom) ⁻¹ᵁ D = _
    rw [← sm_comp, sm_basic]
    change bo ((splitEquiv d hd h2 (z (d ^ 2) 0 + base (d ^ 2) 0 d)).1) = _
    rw [hsum]
    exact basicOpen_unit
      ((isUnit_iff_ne_zero.mpr (mul_ne_zero h2 hd)).map LaurentPolynomial.C)
  have hr : jr ⁻¹ᵁ D = ⊥ := by
    change (((coprod.inr : S ⟶ S ⨿ S) ≫ (splitIso d hd h2).hom) ⁻¹ᵁ D) = ⊥
    rw [show (splitIso d hd h2).hom = coprodSpec (L K) (L K) ≫
        (Scheme.Spec.mapIso (splitEquiv d hd h2).toCommRingCatIso.op).hom from rfl,
      ← Category.assoc, coprodSpec_inr (L K) (L K)]
    change (sm (RingHom.snd (L K) (L K)) ≫ sm (splitEquiv d hd h2).toRingHom) ⁻¹ᵁ D = _
    rw [← sm_comp, sm_basic]
    change bo ((splitEquiv d hd h2 (z (d ^ 2) 0 + base (d ^ 2) 0 d)).2) = _
    rw [hsum]
    exact PrimeSpectrum.basicOpen_zero
  have hD : (D : Set _) = Set.range jl := by
    ext y
    constructor
    · intro hy
      by_contra hn
      obtain ⟨x, rfl⟩ : y ∈ Set.range jr := hcompl.compl_eq ▸ hn
      change x ∈ jr ⁻¹ᵁ D at hy
      rw [hr] at hy
      exact hy
    · rintro ⟨x, rfl⟩
      change x ∈ jl ⁻¹ᵁ D
      rw [hl]
      trivial
  let x : S := (⊥ : PrimeSpectrum (L K))
  refine ⟨jl x, hD.trans (component_range jl ⟨?_, jl.isOpenMap.isOpen_range⟩ ⟨x, rfl⟩)⟩
  apply isOpen_compl_iff.mp
  rw [hcompl.compl_eq]
  exact jr.isOpenMap.isOpen_range

private lemma sign_component {K : Type u} [Field K] (b c d : K) (hbd : b = d ^ 2) (hd : d ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    ∃ y : Spec (CommRingCat.of (Quad b c)),
      (bo (z b c + base b c d) : Set (Spec (CommRingCat.of (Quad b c)))) = connectedComponent y := by
  by_cases hc : c = 0
  · subst c
    subst b
    exact split_sign_component d hd h2
  · letI := familyRing_domain b c hc
    letI : ConnectedSpace (Spec (CommRingCat.of (Quad b c))) :=
      IrreducibleSpace.connectedSpace (PrimeSpectrum (Quad b c))
    have hu : IsUnit (z b c + base b c d) := by
      apply isUnit_of_mul_isUnit_left (y := z b c - base b c d)
      have h : (z b c + base b c d) * (z b c - base b c d) = base b c c * (w b c).val := by
        calc
          _ = z b c ^ 2 - (base b c d) ^ 2 := by ring
          _ = _ := by rw [z_sq, ← map_pow, ← hbd]; ring
      rw [h]
      exact ((isUnit_iff_ne_zero.mpr hc).map (base b c)).mul (w b c).isUnit
    let y : Spec (CommRingCat.of (Quad b c)) := Classical.choice (inferInstanceAs (Nonempty (Spec (CommRingCat.of (Quad b c)))))
    have htop : bo (z b c + base b c d) = (⊤ : (Spec (CommRingCat.of (Quad b c))).Opens) :=
      basicOpen_unit hu
    exact ⟨y, by rw [htop, PreconnectedSpace.connectedComponent_eq_univ]; rfl⟩

private lemma signOpen_relative {k : Type u} [Field k] [CharZero k] :
    IsRelativeComponent (pullback.snd (family (bp k) (cp k)) (sm (squareR k))) (signOpen (k := k)) := by
  intro K _ _ τ
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective τ
  let b := squareR k (bp k)
  let c := squareR k (cp k)
  let e := aiso (squareR k) (bp k) (cp k)
  have ht : IsPullback e.hom (family b c)
      (pullback.snd (family (bp k) (cp k)) (sm (squareR k))) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp [e]⟩
  have h := (family_quad ψ.hom b c).paste_horiz ht
  simp only [Category.comp_id] at h
  let E := h.isoPullback
  have hpre : E.hom ⁻¹ᵁ (pullback.fst _ (sm ψ.hom) ⁻¹ᵁ signOpen (k := k)) =
      bo (z (ψ.hom b) (ψ.hom c) +
        base (ψ.hom b) (ψ.hom c) (ψ.hom (bp k))) := by
    rw [← Scheme.Hom.comp_preimage]
    change (E.hom ≫ pullback.fst _ _) ⁻¹ᵁ (e.inv ⁻¹ᵁ _) = _
    rw [h.isoPullback_hom_fst, ← Scheme.Hom.comp_preimage, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, sm_basic, map_add, quadMap_z, quadMap_base]
  obtain ⟨y, hy⟩ := sign_component (ψ.hom b) (ψ.hom c) (ψ.hom (bp k))
    (by rw [show b = bp k ^ 2 from squareR_bp k, map_pow])
    (((LaurentPolynomial.isUnit_T (R := k) 1).map (ψ.hom.comp Polynomial.C)).ne_zero)
    (field_two_ne_zero ψ.hom)
  refine ⟨E.hom y, ?_⟩
  apply Set.preimage_injective.mpr E.hom.homeomorph.surjective
  change ((E.hom ⁻¹ᵁ (pullback.fst (pullback.snd (family (bp k) (cp k)) (sm (squareR k)))
      (sm ψ.hom) ⁻¹ᵁ signOpen (k := k))) : Set _) =
    E.hom ⁻¹' connectedComponent (E.hom y)
  rw [hpre, hy]
  exact (E.hom.homeomorph.isQuotientMap.isCoinducing.preimage_connectedComponent
    (fun v => by
      obtain ⟨z, rfl⟩ := E.hom.homeomorph.surjective v
      convert isConnected_singleton (x := z) using 1
      ext t
      exact E.hom.homeomorph.injective.eq_iff) y).symm



private lemma cover_comp {k : Type u} [Field k] :
    sm (negR k) ≫ sm (squareR k) = sm (squareR k) := by
  rw [← sm_comp, negR_comp_squareR]

private abbrev denseOpen (k : Type u) [Field k] :
    (Spec (CommRingCat.of (R k))).Opens :=
  bo (squareR k (cp k))

private lemma denseOpen_dense (k : Type u) [Field k] : Dense ((denseOpen k : (Spec (CommRingCat.of (R k))).Opens) : Set (Spec (CommRingCat.of (R k)))) := by
  change Dense (PrimeSpectrum.basicOpen (squareR k (cp k)) : Set (PrimeSpectrum (R k)))
  apply (PrimeSpectrum.basicOpen (squareR k (cp k))).isOpen.dense
  let x : Spec (CommRingCat.of (R k)) := (⊥ : PrimeSpectrum (R k))
  exact ⟨x, squareR_cp_ne_zero k⟩

private lemma changeBase_snd {X Y S T : Scheme.{u}} (f : Y ⟶ X) (q : S ⟶ X) (p : T ⟶ X)
    (a : S ⟶ T) (ha : a ≫ p = q) :
    changeBase f q p a ha ≫ pullback.snd f p = pullback.snd f q ≫ a :=
  pullback.lift_snd _ _ _

private lemma sign_agree {k : Type u} [Field k] :
    let f := family (bp k) (cp k)
    let q := sm (squareR k)
    let σ := sm (negR k)
    let V := denseOpen k
    changeBase f (V.ι ≫ q) q V.ι rfl ⁻¹ᵁ signOpen (k := k) =
      changeBase f (V.ι ≫ q) q (V.ι ≫ σ) (by rw [Category.assoc]; exact congrArg (fun p => _ ≫ p) cover_comp) ⁻¹ᵁ signOpen (k := k) := by
  dsimp only
  let f := family (bp k) (cp k)
  let q := sm (squareR k)
  let V := denseOpen k
  have h (a : (↑V : Scheme) ⟶ Spec (CommRingCat.of (R k))) (ha : a ≫ q = V.ι ≫ q)
      (hv : a ⁻¹ᵁ V = ⊤) :
      changeBase f (V.ι ≫ q) q a ha ⁻¹ᵁ signOpen (k := k) = ⊤ := by
    rw [eq_top_iff]
    have hm := (changeBase f (V.ι ≫ q) q a ha).preimage_mono (signOpen_contains (k := k))
    change _ ⁻¹ᵁ (pullback.snd f q ⁻¹ᵁ V) ≤ _ at hm
    rw [← Scheme.Hom.comp_preimage, changeBase_snd, Scheme.Hom.comp_preimage,
      hv, Scheme.Hom.preimage_top] at hm
    exact hm
  rw [h V.ι rfl (by ext x; exact ⟨fun _ => trivial, fun _ => x.property⟩)]
  symm
  apply h
  rw [Scheme.Hom.comp_preimage, show sm (negR k) ⁻¹ᵁ V = V by
    change sm (negR k) ⁻¹ᵁ bo (squareR k (cp k)) = _
    rw [sm_basic]
    exact congrArg bo (RingHom.congr_fun (negR_comp_squareR k) (cp k))]
  ext x
  exact ⟨fun _ => trivial, fun _ => x.property⟩

private abbrev curveFrac (k : Type u) [Field k] : R k →+* FractionRing (L k) :=
  (algebraMap (L k) (FractionRing (L k))).comp (curve k)

private lemma aiso_sign_preimage {k K : Type u} [Field k] [Field K]
    (ψ : R k →+* K) (χ : R k →+* K) (hχ : ψ.comp (squareR k) = χ)
    (h : sm ψ ≫ sm (squareR k) = sm χ) :
    (aiso χ (bp k) (cp k)).hom ⁻¹ᵁ
      (changeBase (family (bp k) (cp k)) (sm χ) (sm (squareR k)) (sm ψ) h ⁻¹ᵁ
        signOpen (k := k)) =
      bo (z (χ (bp k)) (χ (cp k)) +
        base (χ (bp k)) (χ (cp k)) (ψ (bp k))) := by
  subst χ
  rw [signOpen, aiso_natural_basic, map_add, quadMap_z, quadMap_base]
  rfl

private lemma sign_diff {k : Type u} [Field k] [CharZero k] :
    let f := family (bp k) (cp k)
    let q := sm (squareR k)
    let σ := sm (negR k)
    let t := sm (curveFrac k)
    changeBase f (t ≫ q) q t rfl ⁻¹ᵁ signOpen (k := k) ≠
      changeBase f (t ≫ q) q (t ≫ σ) (by rw [Category.assoc]; exact congrArg (fun p => _ ≫ p) cover_comp) ⁻¹ᵁ signOpen (k := k) := by
  dsimp only
  let ψ := curveFrac k
  let ψ' := ψ.comp (negR k)
  let χ := ψ.comp (squareR k)
  have hχ : ψ'.comp (squareR k) = χ := by
    dsimp [ψ', χ]
    rw [RingHom.comp_assoc, negR_comp_squareR]
  have hneg : ψ' (bp k) = -ψ (bp k) := by simp [ψ', negR_bp]
  have hbase : sm ψ ≫ sm (squareR k) = sm χ := (sm_comp _ _).symm
  have hnegbase : sm ψ' ≫ sm (squareR k) = sm χ := (sm_comp _ _).symm.trans (congrArg sm hχ)
  have hdiffer (q' : Spec (CommRingCat.of (FractionRing (L k))) ⟶ Spec (CommRingCat.of (R k)))
      (h₁ : sm ψ ≫ sm (squareR k) = q') (h₂ : sm ψ' ≫ sm (squareR k) = q') :
      changeBase (family (bp k) (cp k)) q' (sm (squareR k)) (sm ψ) h₁ ⁻¹ᵁ signOpen ≠
      changeBase (family (bp k) (cp k)) q' (sm (squareR k)) (sm ψ') h₂ ⁻¹ᵁ signOpen := by
    obtain rfl : q' = sm χ := h₁.symm.trans hbase
    intro he
    have he' := congrArg (fun U => (aiso χ (bp k) (cp k)).hom ⁻¹ᵁ U) he
    rw [aiso_sign_preimage ψ χ rfl, aiso_sign_preimage ψ' χ hχ, hneg] at he'
    let d := ψ (bp k)
    have hd : d ≠ 0 :=
      (((LaurentPolynomial.isUnit_T (R := k) 1).map (ψ.comp Polynomial.C))).ne_zero
    have hb : χ (bp k) = d ^ 2 := by
      change ψ (squareR k (bp k)) = _
      rw [squareR_bp, map_pow]
    have hc : χ (cp k) = 0 := by
      change algebraMap _ _ (curve k (squareR k (cp k))) = 0
      rw [curve_squareR_cp, map_zero]
    have hh : d ^ 2 = RingHom.id _ (χ (bp k)) + RingHom.id _ (χ (cp k)) * (1 : _ˣ).val := by
      simp [hb, hc]
    let j := quadLift (RingHom.id (FractionRing (L k))) 1 d hh
    have he'' := congrArg (fun U => sm j ⁻¹ᵁ U) he'
    rw [sm_basic, sm_basic] at he''
    simp only [j, map_add, quadLift_base, quadLift_z, RingHom.id_apply, show ψ (bp k) = d from rfl, add_neg_cancel, ← two_mul] at he''
    have hzero : bo (0 : FractionRing (L k)) = ⊥ := PrimeSpectrum.basicOpen_zero
    rw [hzero, basicOpen_unit (isUnit_iff_ne_zero.mpr (mul_ne_zero (field_two_ne_zero ψ) hd))] at he''
    have hmem := congrArg (fun U : (Spec (CommRingCat.of (FractionRing (L k)))).Opens =>
      (default : Spec (CommRingCat.of (FractionRing (L k)))) ∈ U) he''
    exact Eq.mp hmem trivial
  intro he
  simp only [← sm_comp (negR k) ψ] at he
  exact hdiffer _ rfl _ he



private lemma affineExample (k : Type u) [Field k] [CharZero k] :
    let f := family (bp k) (cp k)
    GeometricallyReduced f ∧ FiberComponentsGeometricallyConnected f ∧
      ∃ (B E : Scheme.{u}) (q : B ⟶ Spec (CommRingCat.of (R k))) (_ : IsReduced B)
        (σ : B ⟶ B) (hσ : σ ≫ q = q)
        (W : (pullback f q).Opens) (_ : IsRelativeComponent (pullback.snd f q) W)
        (V : B.Opens) (_ : Dense (V : Set B))
        (_ : changeBase f (V.ι ≫ q) q V.ι rfl ⁻¹ᵁ W =
          changeBase f (V.ι ≫ q) q (V.ι ≫ σ) (by simp [hσ]) ⁻¹ᵁ W)
        (t : E ⟶ B) (b : B) (_ : ∀ e : E, t e ⤳ b) (_ : ∀ e : E, σ (t e) ⤳ b),
        changeBase f (t ≫ q) q t rfl ⁻¹ᵁ W ≠
          changeBase f (t ≫ q) q (t ≫ σ) (by simp [hσ]) ⁻¹ᵁ W := by
  let B := Spec (CommRingCat.of (R k))
  let E := Spec (CommRingCat.of (FractionRing (L k)))
  let q := sm (squareR k)
  let σ := sm (negR k)
  let t := sm (curveFrac k)
  let b : B := sm (valueAt k 1 0) (default : Spec (CommRingCat.of k))
  exact ⟨family_reduced, family_components, B, E, q, inferInstance, σ, cover_comp,
    signOpen, signOpen_relative, denseOpen k, denseOpen_dense k, sign_agree, t, b,
    frac_curve_specializes, frac_curve_neg_specializes, sign_diff⟩


end
end OMA.Mo325871


open OMA.Mo325871

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325871.main) := by
  intro h
  let k := ULift.{_} ℚ
  letI : CharZero k := charZero_of_injective_ringHom (f := (ULift.ringEquiv.symm : ℚ ≃+* k).toRingHom) ULift.ringEquiv.symm.injective
  let f := family (bp k) (cp k)
  obtain ⟨hred, hconn, B, E, q, hB, σ, hσ, W, hW, V, hV, hagree, t, b, hb₀, hb₁, hdiff⟩ :=
    affineExample k
  letI : IsReduced B := hB
  letI : IsAffineHom f := isAffineHom_of_isAffine f
  have hqc : QuasiCompact f := inferInstance
  have hqs : QuasiSeparated f := inferInstance
  obtain ⟨Z, p, U, -, rep⟩ := h f (family_fp _ _) hqc hqs
    (family_flat _ _) hred hconn
  exact splitCoverObstruction f q σ hσ W hW V hV hagree t b hb₀ hb₁ hdiff p U rep

