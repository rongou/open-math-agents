import OMAStatements.S_mo_338871

open scoped Polynomial LaurentSeries PowerSeries
open Polynomial nonZeroDivisors

namespace MO338871

variable (k : Type*) [Field k]

noncomputable abbrev Omega := AlgebraicClosure (RatFunc k)
noncomputable abbrev Local := AlgebraicClosure k⸨X⸩

noncomputable def base : k[X] →+* Omega k :=
  (algebraMap (RatFunc k) (Omega k)).comp (algebraMap k[X] (RatFunc k))

noncomputable def seriesAt (n : ℕ) : k[X] →+* k⟦X⟧ :=
  (Polynomial.coeToPowerSeries.ringHom (R := k)).comp (Polynomial.algEquivAevalXAddC (n : k)).toRingHom

noncomputable def localize : k⟦X⟧ →+* Local k :=
  (algebraMap k⸨X⸩ (Local k)).comp (HahnSeries.ofPowerSeries ℤ k)

theorem localize_inj : Function.Injective (localize k) :=
  (algebraMap k⸨X⸩ (Local k)).injective.comp HahnSeries.ofPowerSeries_injective

noncomputable def localRat (n : ℕ) : RatFunc k →+* Local k :=
  IsFractionRing.lift (g := (localize k).comp (seriesAt k n)) <|
    (localize_inj k).comp
      ((Polynomial.coe_injective k).comp (Polynomial.algEquivAevalXAddC (n : k)).injective)

noncomputable def embed (n : ℕ) : Omega k →+* Local k :=
  letI : Algebra (RatFunc k) (Local k) := (localRat k n).toAlgebra
  (IsAlgClosed.lift : Omega k →ₐ[RatFunc k] Local k).toRingHom

theorem embed_base (n : ℕ) (p : k[X]) :
    embed k n (base k p) = localize k (seriesAt k n p) := by
  let : Algebra (RatFunc k) (Local k) := (localRat k n).toAlgebra
  change (IsAlgClosed.lift : Omega k →ₐ[RatFunc k] Local k)
    (algebraMap (RatFunc k) (Omega k) (algebraMap k[X] (RatFunc k) p)) = _
  rw [AlgHom.commutes]
  change localRat k n (algebraMap k[X] (RatFunc k) p) = _
  unfold localRat
  exact IsFractionRing.lift_algebraMap _ _

noncomputable def ring : Subring (Omega k) :=
  ⨅ n : ℕ, (localize k).range.comap (embed k n)

theorem mem_ring (x : Omega k) :
    x ∈ ring k ↔ ∀ n, ∃ p : k⟦X⟧, localize k p = embed k n x := by
  simp [ring, RingHom.mem_range]

noncomputable def baseR : k[X] →+* ring k :=
  (base k).codRestrict _ fun p => (mem_ring k _).2 fun n => ⟨_, (embed_base k n p).symm⟩

noncomputable def psEquiv : k⟦X⟧ ≃+* (localize k).range :=
  RingEquiv.ofBijective (localize k).rangeRestrict
    ⟨fun _ _ h => localize_inj k (congrArg Subtype.val h), (localize k).rangeRestrict_surjective⟩

noncomputable def inRange (n : ℕ) : ring k →+* (localize k).range :=
  ((embed k n).comp (ring k).subtype).codRestrict (localize k).range
    fun x => RingHom.mem_range.mpr ((mem_ring k x).mp x.property n)

noncomputable def toPS (n : ℕ) : ring k →+* k⟦X⟧ :=
  (psEquiv k).symm.toRingHom.comp (inRange k n)

theorem toPS_apply (n : ℕ) (x : ring k) :
    localize k (toPS k n x) = embed k n x := by
  exact congrArg (fun y : (localize k).range => (y : Local k))
    ((psEquiv k).apply_symm_apply (inRange k n x))

theorem toPS_inj (n : ℕ) : Function.Injective (toPS k n) := by
  intro a b h
  apply Subtype.ext
  apply (embed k n).injective
  rw [← toPS_apply k n a, ← toPS_apply k n b, h]

theorem toPS_baseR (n : ℕ) (p : k[X]) : toPS k n (baseR k p) = seriesAt k n p := by
  apply localize_inj k
  rw [toPS_apply, show (baseR k p : Omega k) = base k p from rfl, embed_base]

noncomputable def res (n : ℕ) : ring k →+* k :=
  PowerSeries.constantCoeff.comp (toPS k n)

theorem res_baseR (n : ℕ) (p : k[X]) : res k n (baseR k p) = p.eval (n : k) := by
  simp only [res, RingHom.comp_apply, toPS_baseR, seriesAt]
  change PowerSeries.constantCoeff ((p.comp (X + C (n : k)) : k[X]) : k⟦X⟧) = _
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  simp

theorem res_surj (n : ℕ) : Function.Surjective (res k n) :=
  fun a => ⟨baseR k (C a), by rw [res_baseR, eval_C]⟩

noncomputable def uniformizer (n : ℕ) : ring k := baseR k (X - C (n : k))

theorem res_uniformizer (n m : ℕ) : res k n (uniformizer k m) = (n : k) - (m : k) := by
  simp [uniformizer, res_baseR]

theorem toPS_uniformizer (n : ℕ) : toPS k n (uniformizer k n) = PowerSeries.X := by
  rw [uniformizer, toPS_baseR]
  change (((X - C (n : k)).comp (X + C (n : k)) : k[X]) : k⟦X⟧) = _
  simp [Polynomial.sub_comp]

theorem uniformizer_ne_zero (n : ℕ) : uniformizer k n ≠ 0 := by
  intro h
  have h' := toPS_uniformizer k n
  rw [h, map_zero] at h'
  exact PowerSeries.X_ne_zero h'.symm

variable [CharZero k]

theorem uniformizer_dvd (n : ℕ) (x : ring k) : uniformizer k n ∣ x ↔ res k n x = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    simp [res_uniformizer]
  · intro hx
    let p := uniformizer k n
    have hp : (p : Omega k) ≠ 0 := fun h => uniformizer_ne_zero k n (Subtype.ext h)
    let z : Omega k := (x : Omega k) / p
    have hz : z ∈ ring k := by
      apply (mem_ring k z).2
      intro m
      have hd : toPS k m p ∣ toPS k m x := by
        by_cases hm : m = n
        · subst m
          rw [show p = uniformizer k n from rfl, toPS_uniformizer, PowerSeries.X_dvd_iff]
          exact hx
        · apply IsUnit.dvd
          apply PowerSeries.isUnit_iff_constantCoeff.mpr
          change IsUnit (res k m (uniformizer k n))
          rw [res_uniformizer, isUnit_iff_ne_zero, sub_ne_zero]
          exact fun h => hm (Nat.cast_injective h)
      obtain ⟨q, hq⟩ := hd
      refine ⟨q, ?_⟩
      have hq' := congrArg (localize k) hq
      rw [map_mul, toPS_apply, toPS_apply] at hq'
      change localize k q = embed k m ((x : Omega k) / p)
      rw [map_div₀, hq', mul_comm, mul_div_cancel_right₀ _ (by simpa only [map_zero] using (embed k m).injective.ne hp)]
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    change (x : Omega k) = (p : Omega k) * ((x : Omega k) / p)
    rw [mul_comm, div_mul_cancel₀ _ hp]

theorem res_finite (x : ring k) (hx : x ≠ 0) : {n | res k n x = 0}.Finite := by
  classical
  let t : Omega k := x
  let P := minpoly (RatFunc k) t
  let Q := IsLocalization.integerNormalization k[X]⁰ P
  have hP : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero
    (Algebra.IsIntegral.isIntegral t) (fun h => hx (Subtype.ext h))
  have hQ : Q.coeff 0 ≠ 0 := by
    obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec k[X]⁰ P
    intro hz
    have he := congrArg (fun p : (RatFunc k)[X] => p.coeff 0) h
    change (Q.map (algebraMap k[X] (RatFunc k))).coeff 0 = (b • P).coeff 0 at he
    rw [coeff_map, hz, map_zero, coeff_smul, Algebra.smul_def] at he
    exact (mul_ne_zero (by simpa only [map_zero] using (RatFunc.algebraMap_injective (K := k)).ne (nonZeroDivisors.ne_zero hb)) hP) he.symm
  have he : Q.eval₂ (base k) t = 0 :=
    IsLocalization.integerNormalization_eval₂_eq_zero k[X]⁰ _ P
      (minpoly.aeval (RatFunc k) t)
  refine ((Q.coeff 0).finite_setOfPred_isRoot hQ |>.preimage
    (f := fun n : ℕ => (n : k)) Nat.cast_injective.injOn).subset ?_
  intro n hn
  change res k n x = 0 at hn
  have h₁ : Q.eval₂ ((localize k).comp (seriesAt k n)) (localize k (toPS k n x)) = 0 := by
    have hh := congrArg (embed k n) he
    rw [map_zero, hom_eval₂] at hh
    have hc : (embed k n).comp (base k) = (localize k).comp (seriesAt k n) :=
      RingHom.ext (embed_base k n)
    rw [hc, ← toPS_apply k n x] at hh
    exact hh
  have h₂ : Q.eval₂ (seriesAt k n) (toPS k n x) = 0 := by
    apply localize_inj k
    rw [map_zero, hom_eval₂]
    exact h₁
  have hh := congrArg (PowerSeries.constantCoeff (R := k)) h₂
  rw [map_zero, hom_eval₂] at hh
  change Q.eval₂ (PowerSeries.constantCoeff.comp (seriesAt k n)) (res k n x) = 0 at hh
  rw [hn, eval₂_at_zero] at hh
  change (Q.coeff 0).eval (n : k) = 0
  rw [← res_baseR k n (Q.coeff 0)]
  simpa only [res, RingHom.comp_apply, toPS_baseR] using hh


theorem ps_square {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (f : k⟦X⟧) (hf : IsUnit f) : ∃ g : k⟦X⟧, g ^ 2 = f := by
  let I : Ideal k⟦X⟧ := Ideal.span {PowerSeries.X}
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff f) zero_lt_two
  have hc₀ : c ≠ 0 := by
    intro hz
    have h := hf.map PowerSeries.constantCoeff
    simp [← hc, hz] at h
  have hval : (X ^ 2 - C f : k⟦X⟧[X]).eval (PowerSeries.C c) ∈ I := by
    change _ ∈ Ideal.span {PowerSeries.X}
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [hc]
  have hderiv : IsUnit (derivative (X ^ 2 - C f : k⟦X⟧[X]) |>.eval (PowerSeries.C c)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hc₀]
  obtain ⟨g, hg, -⟩ := HenselianRing.is_henselian (I := I) (X ^ 2 - C f)
    (monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)) (PowerSeries.C c) hval (hderiv.map (Ideal.Quotient.mk I))
  exact ⟨g, sub_eq_zero.mp (by simpa only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] using hg)⟩

noncomputable def point (n : ℕ) : PrimeSpectrum (ring k) :=
  ⟨RingHom.ker (res k n), RingHom.ker_isPrime _⟩

theorem point_inj : Function.Injective (point k) := by
  intro m n h
  have hm : uniformizer k m ∈ (point k m).asIdeal := by
    change res k m (uniformizer k m) = 0
    simp [res_uniformizer]
  rw [h] at hm
  change res k n (uniformizer k m) = 0 at hm
  rw [res_uniformizer, sub_eq_zero] at hm
  exact (Nat.cast_injective hm).symm

theorem unit_iff (x : ring k) : IsUnit x ↔ ∀ n, res k n x ≠ 0 := by
  constructor
  · intro h n
    exact isUnit_iff_ne_zero.mp (h.map (res k n))
  · intro h
    have hx : (x : Omega k) ≠ 0 := by
      intro hz
      have h' : x = 0 := Subtype.ext hz
      exact h 0 (by rw [h', map_zero])
    let z : Omega k := (x : Omega k)⁻¹
    have hz : z ∈ ring k := by
      apply (mem_ring k z).2
      intro n
      have hu : IsUnit (toPS k n x) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (h n))
      obtain ⟨u, hu⟩ := hu
      refine ⟨↑u⁻¹, ?_⟩
      change localize k ↑u⁻¹ = embed k n ((x : Omega k)⁻¹)
      rw [map_inv₀, ← toPS_apply, ← hu]
      exact (u.isUnit.map (localize k)).mul_eq_one_iff_eq_inv.mp
        (by rw [← map_mul, Units.inv_mul, map_one])
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    exact mul_inv_cancel₀ hx

theorem spectrum_classify (P : PrimeSpectrum (ring k)) :
    P.asIdeal = ⊥ ∨ ∃ n, P = point k n := by
  classical
  by_cases hP : P.asIdeal = ⊥
  · exact Or.inl hP
  right
  obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff P.asIdeal).mp hP
  let s := (res_finite k x hx₀).toFinset
  have hs : ∀ n, res k n x = 0 → n ∈ s := by
    intro n hn
    simpa [s] using hn
  let ord (y : ring k) (n : ℕ) := (toPS k n y).order.toNat
  let weight (y : ring k) := ∑ n ∈ s, ord y n
  have step (N : ℕ) (y : ring k) (hy : y ∈ P.asIdeal) (hy₀ : y ≠ 0)
      (hcover : ∀ n, res k n y = 0 → n ∈ s) (hN : weight y = N) :
      ∃ n, P = point k n := by
    induction N using Nat.strong_induction_on generalizing y with
    | h N ih =>
      have hyu : ¬IsUnit y := fun hu => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hy hu)
      obtain ⟨n, hn⟩ : ∃ n, res k n y = 0 := by
        simpa [unit_iff] using hyu
      obtain ⟨z, hz⟩ := (uniformizer_dvd k n y).mpr hn
      have hmul : uniformizer k n * z ∈ P.asIdeal := hz ▸ hy
      rcases P.isPrime.mem_or_mem hmul with hp | hp
      · refine ⟨n, PrimeSpectrum.ext_iff.mpr ?_⟩
        have hmax : (point k n).asIdeal.IsMaximal :=
          RingHom.ker_isMaximal_of_surjective (res k n) (res_surj k n)
        apply (hmax.eq_of_le P.isPrime.ne_top ?_).symm
        intro a ha
        change res k n a = 0 at ha
        exact P.asIdeal.mem_of_dvd ((uniformizer_dvd k n a).mpr ha) hp
      · have hz₀ : z ≠ 0 := by
          intro h
          exact hy₀ (by simp [hz, h])
        have ord_mul (m : ℕ) : ord y m = ord (uniformizer k n) m + ord z m := by
          have ht₁ := (toPS_inj k m).ne (uniformizer_ne_zero k n)
          have ht₂ := (toPS_inj k m).ne hz₀
          simp only [map_zero] at ht₁ ht₂
          simp only [ord, hz, map_mul, PowerSeries.order_mul]
          exact ENat.toNat_add (PowerSeries.order_eq_top.not.mpr ht₁)
            (PowerSeries.order_eq_top.not.mpr ht₂)
        have hlt : weight z < N := by
          rw [← hN]
          apply Finset.sum_lt_sum
          · intro m _
            rw [ord_mul]
            omega
          · refine ⟨n, hcover n hn, ?_⟩
            rw [ord_mul]
            have hOne : ord (uniformizer k n) n = 1 := by
              simp [ord, toPS_uniformizer, PowerSeries.order_X]
            omega
        apply ih (weight z) hlt z hp hz₀ _ rfl
        intro m hm
        apply hcover
        rw [hz, map_mul, hm, mul_zero]
  exact step (weight x) x hx hx₀ hs rfl

theorem ring_pid : IsPrincipalIdealRing (ring k) := by
  apply IsPrincipalIdealRing.of_prime_ne_bot
  intro P hP hne
  rcases spectrum_classify k ⟨P, hP⟩ with h | ⟨n, hn⟩
  · exact (hne h).elim
  · have he : P = (point k n).asIdeal := congrArg PrimeSpectrum.asIdeal hn
    rw [he]
    refine ⟨uniformizer k n, Ideal.ext fun x => ?_⟩
    change res k n x = 0 ↔ x ∈ Ideal.span {uniformizer k n}
    rw [Ideal.mem_span_singleton, uniformizer_dvd]

theorem spectrum_countable : Countable (PrimeSpectrum (ring k)) := by
  let f : Option ℕ → PrimeSpectrum (ring k) := fun n =>
    n.elim ⟨⊥, Ideal.isPrime_bot⟩ (point k)
  apply Function.Surjective.countable (f := f)
  intro P
  rcases spectrum_classify k P with h | ⟨n, hn⟩
  · exact ⟨none, PrimeSpectrum.ext_iff.mpr h.symm⟩
  · exact ⟨some n, hn.symm⟩

theorem ring_unit_square [IsAlgClosed k] (x : ring k) (hx : IsUnit x) :
    ∃ y : ring k, y ^ 2 = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : Omega k) zero_lt_two
  have hyr : y ∈ ring k := by
    apply (mem_ring k y).mpr
    intro n
    obtain ⟨b, hb⟩ := ps_square (toPS k n x) (hx.map (toPS k n))
    have hsq : embed k n y ^ 2 = localize k b ^ 2 := by
      rw [← map_pow, hy, ← map_pow, hb, toPS_apply]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
    · exact ⟨b, h.symm⟩
    · exact ⟨-b, by rw [map_neg, h]⟩
  exact ⟨⟨y, hyr⟩, Subtype.ext hy⟩

end MO338871
namespace MO338871

theorem countable_source {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] (S : Submonoid A) (e : Localization S ≃+* R)
    (hsq : ∀ x : R, IsUnit x → ∃ y : R, y ^ 2 = x)
    (hc : Countable (PrimeSpectrum R)) : Countable (PrimeSpectrum A) := by
  let f : A →+* Localization S := algebraMap A _
  have hS : S ≤ A⁰ := by
    intro s hs
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hz
    exact not_isUnit_zero (M₀ := R)
      (by simpa [hz] using (IsLocalization.map_units (Localization S) (⟨s, hs⟩ : S)).map e)
  have hinj : Function.Injective f := IsLocalization.injective _ hS
  have hunit : S ≤ IsUnit.submonoid A := by
    intro s hs
    by_contra hu
    obtain ⟨p, hp', hpd⟩ := WfDvdMonoid.exists_irreducible_factor
      hu (mem_nonZeroDivisors_iff_ne_zero.mp (hS hs))
    have hp : Prime p := irreducible_iff_prime.mp hp'
    have hpu : IsUnit (e (f p)) := isUnit_of_dvd_unit (map_dvd (e.toRingHom.comp f) hpd)
      ((IsLocalization.map_units (Localization S) (⟨s, hs⟩ : S)).map e)
    obtain ⟨b, hb⟩ := hsq _ hpu
    obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj S (e.symm b)
    change e.symm b * f t = f a at ht
    have hb' : (e.symm b) ^ 2 = f p := by
      simpa only [map_pow, RingEquiv.symm_apply_apply] using congrArg e.symm hb
    have heq : a ^ 2 = p * (t : A) ^ 2 := hinj (by
      simp only [map_pow, map_mul, ← ht, mul_pow, hb'])
    have ht₀ : (t : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (hS t.property)
    have ha₀ : a ≠ 0 := by
      intro hz
      simp [hz, hp.ne_zero, ht₀] at heq
    have h := congrArg (multiplicity p) heq
    rw [pow_two, pow_two, multiplicity_mul hp (.of_prime_left hp (mul_ne_zero ha₀ ha₀)),
      multiplicity_mul hp (.of_prime_left hp (mul_ne_zero hp.ne_zero (mul_ne_zero ht₀ ht₀))),
      multiplicity_mul hp (.of_prime_left hp (mul_ne_zero ht₀ ht₀))] at h
    have hone := multiplicity_pow_self_of_prime hp 1
    rw [pow_one] at hone
    omega
  let E : A ≃+* R := (IsLocalization.atUnits A S (S := Localization S) hunit).toRingEquiv.trans e
  exact (PrimeSpectrum.comapEquiv E).injective.countable


end MO338871

theorem OMA.solution : type_of% @OMA.S_mo_338871.main := by
  let K := ULift.{_} ℝ
  let k := AlgebraicClosure K
  let liftReal : ℝ →+* K := ULift.ringEquiv.symm.toRingHom
  let j : ℝ →+* k := (algebraMap K k).comp liftReal
  let : CharZero k := charZero_of_injective_ringHom j.injective
  let : Uncountable k := j.injective.uncountable
  let R : Type _ := MO338871.ring k
  let : IsPrincipalIdealRing R := MO338871.ring_pid k
  let f : k →+* R := (MO338871.baseR k).comp Polynomial.C
  have hf : Function.Injective f := by
    intro a b hab
    have he := congrArg (MO338871.res k 0) hab
    simpa only [f, RingHom.comp_apply, MO338871.res_baseR, Polynomial.eval_C] using he
  let : CharZero R := charZero_of_injective_ringHom hf
  have hR : Uncountable R := hf.uncountable
  have hc : Countable (PrimeSpectrum R) := MO338871.spectrum_countable k
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
    hR.not_countable, hc, Infinite.of_injective _ (MO338871.point_inj k), ?_⟩
  rintro ⟨A, _, _, _, S, hA, ⟨e⟩⟩
  exact hA (MO338871.countable_source S e (MO338871.ring_unit_square k) hc)
