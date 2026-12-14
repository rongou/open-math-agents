import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H2_R1

/-!
# Hecke prime-power recursion for the Hasse-Weil L-function of an elliptic curve over ℚ
-/

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H2.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H2.R1
-- Credit: @geopi1

namespace OMA.HeckeRecurrenceProof

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open WeierstrassCurve
open scoped Classical Polynomial NumberField Topology

private lemma comap_maximalIdeal_adicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K), IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one]
  change Valued.v ((algebraMap (𝓞 K) K x : K) : v.adicCompletion K) ≠ 1 ↔ _
  rw [adicCompletion.valued_coe]
  exact (v.valuation_le_one (K := K) x).lt_iff_ne.symm

private lemma local_card_eq_absNorm {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine Nat.card_congr ((RingEquiv.ofBijective
    (Ideal.quotientMap (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
      (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v).symm))
    ⟨Ideal.quotientMap_injective' (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v)),
      fun y => ?_⟩).symm.toEquiv)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hk_exists : ∃ k : K, Valued.v (algebraMap K (v.adicCompletion K) k - x.1) < 1 := by
    have hU : { z : v.adicCompletion K | Valued.v (z - x.1) < 1 } ∈ 𝓝 x.1 := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun z hz => ?_⟩
      change Valued.v.restrict (z - x.1) < 1 at hz
      rwa [Valuation.restrict_lt_one_iff] at hz
    have hcl : x.1 ∈ closure (Set.range (algebraMap K (v.adicCompletion K))) := by
      rw [(denseRange_algebraMap (R := 𝓞 K) (K := K) v).closure_range]
      trivial
    obtain ⟨z, hzU, k, rfl⟩ := mem_closure_iff_nhds.mp hcl _ hU
    exact ⟨k, hzU⟩
  obtain ⟨k, hk⟩ := hk_exists
  have hk_le : v.valuation K k ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation' (R := 𝓞 K) (v := v) k]
    have hx_le : Valued.v x.1 ≤ 1 := (mem_adicCompletionIntegers (𝓞 K) K v).mp x.2
    have hsum : algebraMap K (v.adicCompletion K) k =
        (algebraMap K (v.adicCompletion K) k - x.1) + x.1 := by ring
    change Valued.v (algebraMap K (v.adicCompletion K) k) ≤ 1
    rw [hsum]
    exact (Valued.v.map_add _ _).trans (max_le hk.le hx_le)
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer v hk_le 1
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have hlt : Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x :
      v.adicCompletionIntegers K) : v.adicCompletion K) < 1 := by
    change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a) - x.1) < 1
    have hsum : algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a) - x.1 =
        algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a - k) +
          (algebraMap K (v.adicCompletion K) k - x.1) := by
      rw [map_sub]
      ring
    rw [hsum]
    refine (Valued.v.map_add _ _).trans_lt (max_lt ?_ hk)
    change Valued.v ((algebraMap (𝓞 K) K a - k : K) : v.adicCompletion K) < 1
    rw [adicCompletion.valued_coe]
    exact ha
  exact hlt.ne

private lemma local_card_northcott (K : Type) [Field K] [NumberField K] :
    Northcott fun v : HeightOneSpectrum (𝓞 K) =>
      Nat.card (ResidueField (v.adicCompletionIntegers K)) := by
  refine ⟨fun n => ?_⟩
  have hfin : { I : Ideal (𝓞 K) | I.absNorm ≤ n }.Finite :=
    Ideal.finite_setOfPred_absNorm_le n
  refine (hfin.preimage fun v₁ _ v₂ _ h => HeightOneSpectrum.ext h).subset ?_
  intro v hv
  change v.asIdeal.absNorm ≤ n
  rw [← local_card_eq_absNorm v]
  exact hv

private lemma ideal_map_absNorm_eq {A B : Type*} [CommRing A] [CommRing B]
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Free ℤ A] [Module.Free ℤ B]
    (e : A ≃+* B) (I : Ideal A) :
    (Ideal.map (e : A →+* B) I).absNorm = I.absNorm := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hcomap : (Ideal.map (e : A →+* B) I).comap (e : A →+* B) = I := by
    ext x
    rw [Ideal.mem_comap]
    exact Ideal.mem_map_iff_of_surjective _ e.surjective |>.trans
      ⟨fun ⟨y, hy, hyx⟩ => by rwa [e.injective hyx] at hy, fun hx => ⟨x, hx, rfl⟩⟩
  refine Nat.card_congr ((RingEquiv.ofBijective
    (Ideal.quotientMap (Ideal.map (e : A →+* B) I) (e : A →+* B) (le_of_eq hcomap.symm))
    ⟨Ideal.quotientMap_injective' (le_of_eq hcomap), fun y => ?_⟩).symm.toEquiv)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mk _ (e.symm z), ?_⟩
  simp only [Ideal.quotientMap_mk, RingHom.coe_coe, e.apply_symm_apply]

private lemma absNorm_prime_and_span (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.absNorm.Prime ∧
      Ideal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) v.asIdeal =
        Ideal.span {(v.asIdeal.absNorm : ℤ)} := by
  let eZ := Rat.ringOfIntegersEquiv
  let J : Ideal ℤ := Ideal.map (eZ : 𝓞 ℚ →+* ℤ) v.asIdeal
  have hJ_abs : J.absNorm = v.asIdeal.absNorm := ideal_map_absNorm_eq eZ v.asIdeal
  have hJ_prime : J.IsPrime := Ideal.map_isPrime_of_equiv eZ
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    rw [eq_bot_iff]
    intro x hx
    have hx' : eZ x ∈ J := Ideal.mem_map_of_mem _ hx
    rw [hbot, Ideal.mem_bot] at hx'
    exact Ideal.mem_bot.mpr (eZ.injective (hx'.trans (map_zero eZ).symm))
  have hspan : Ideal.span {(J.absNorm : ℤ)} = J := Int.ideal_span_absNorm_eq_self J
  have hJ_abs_ne : (J.absNorm : ℤ) ≠ 0 := by
    intro hz
    apply hJ_ne
    rw [← hspan, hz, Ideal.span_singleton_zero]
  have hprimeZ : Prime (J.absNorm : ℤ) := by
    rw [← Ideal.span_singleton_prime hJ_abs_ne, hspan]
    exact hJ_prime
  have hprimeN : J.absNorm.Prime := Int.prime_iff_natAbs_prime.mp hprimeZ
  rw [hJ_abs] at hprimeN hspan
  exact ⟨hprimeN, hspan.symm⟩

private lemma exists_unique_place_of_prime {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal.absNorm = p ∧
      ∀ w : HeightOneSpectrum (𝓞 ℚ), w.asIdeal.absNorm = p → w = v := by
  let eZ := Rat.ringOfIntegersEquiv
  let Jp : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hJp_prime : Jp.IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
  have hJp_ne : Jp ≠ ⊥ := by
    intro hbot
    have hmem : (p : ℤ) ∈ Jp := Ideal.subset_span rfl
    rw [hbot, Ideal.mem_bot] at hmem
    exact hpZ.ne_zero hmem
  let I : Ideal (𝓞 ℚ) := Ideal.map (eZ.symm : ℤ →+* 𝓞 ℚ) Jp
  have hI_prime : I.IsPrime := Ideal.map_isPrime_of_equiv eZ.symm
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    apply hJp_ne
    rw [eq_bot_iff]
    intro x hx
    have hx' : eZ.symm x ∈ I := Ideal.mem_map_of_mem _ hx
    rw [hbot, Ideal.mem_bot] at hx'
    exact Ideal.mem_bot.mpr (eZ.symm.injective (hx'.trans (map_zero eZ.symm).symm))
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨I, hI_prime, hI_ne⟩
  have hv_abs : v.asIdeal.absNorm = p := by
    change I.absNorm = p
    rw [ideal_map_absNorm_eq eZ.symm Jp, Ideal.absNorm_span_singleton]
    simp
  refine ⟨v, hv_abs, fun w hw => ?_⟩
  ext1
  have hv_span := (absNorm_prime_and_span v).2
  have hw_span := (absNorm_prime_and_span w).2
  rw [hv_abs] at hv_span
  rw [hw] at hw_span
  have hmap_eq : Ideal.map (eZ : 𝓞 ℚ →+* ℤ) w.asIdeal = Ideal.map (eZ : 𝓞 ℚ →+* ℤ) v.asIdeal :=
    hw_span.trans hv_span.symm
  have hx := congrArg (Ideal.map (eZ.symm : ℤ →+* 𝓞 ℚ)) hmap_eq
  simpa only [Ideal.map_map, show (eZ.symm : ℤ →+* 𝓞 ℚ).comp (eZ : 𝓞 ℚ →+* ℤ) = RingHom.id _ from
    RingHom.ext eZ.symm_apply_apply, Ideal.map_id] using hx

private lemma localEulerFactor_isMultiplicative (W : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    ((W.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have hconst : ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries
      (v.adicCompletionIntegers ℚ)).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries]
  rw [local_card_eq_absNorm v]
  exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
    (absNorm_prime_and_span v).1.isPrimePow _ hconst

private lemma LFunction_isMultiplicative (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ (localEulerFactor_isMultiplicative W)

private lemma ofPowerSeries_apply_other_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (f : PowerSeries ℤ) {k : ℕ} (hk : 1 ≤ k) :
    ArithmeticFunction.ofPowerSeries q f (p ^ k) = 0 := by
  rw [ArithmeticFunction.ofPowerSeries_apply hq.one_lt, Function.extend_apply']
  · rfl
  · rintro ⟨j, hj⟩
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hj
      have h1 : 1 < p ^ k := one_lt_pow' hp.one_lt (by omega)
      omega
    have hqdvd : q ∣ p ^ k := by
      rw [← hj]
      exact dvd_pow_self q hj0
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd))

private lemma prod_other_places_apply_prime_pow (W : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime)
    (v_p : HeightOneSpectrum (𝓞 ℚ)) (huniq : ∀ w, w.asIdeal.absNorm = p → w = v_p)
    (t : Finset (HeightOneSpectrum (𝓞 ℚ))) (ht : v_p ∉ t) :
    ∀ k : ℕ, (∏ v ∈ t, (W.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)) (p ^ k) = if k = 0 then 1 else 0 := by
  induction t using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty]
    cases k with
    | zero => simp
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hgt : 1 < p ^ (j + 1) := one_lt_pow' hp.one_lt (Nat.succ_ne_zero j)
      exact ArithmeticFunction.one_apply_ne (by omega)
  | @insert v s hvs ih =>
    intro k
    have hvp_ne : v ≠ v_p := fun h => ht (h ▸ Finset.mem_insert_self v s)
    have hvs_not : v_p ∉ s := fun h => ht (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hvs]
    cases k with
    | zero =>
      simp only [pow_zero, ↓reduceIte, ArithmeticFunction.mul_apply_one]
      have hv1 : ((W.baseChange (v.adicCompletion ℚ)).localEulerFactor
          (v.adicCompletionIntegers ℚ)) 1 = 1 :=
        (localEulerFactor_isMultiplicative W v).map_one
      have ih0 : (∏ u ∈ s, (W.baseChange (u.adicCompletion ℚ)).localEulerFactor
          (u.adicCompletionIntegers ℚ)) 1 = 1 := by
        simpa using ih hvs_not 0
      rw [hv1, ih0, mul_one]
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hmul : x.1 * x.2 = p ^ (j + 1) := (Nat.mem_divisorsAntidiagonal.mp hx).1
      by_cases hx1 : x.1 = 1
      · have hx2 : x.2 = p ^ (j + 1) := by simpa [hx1] using hmul
        rw [hx2, ih hvs_not (j + 1)]
        simp
      · have hdvd : x.1 ∣ p ^ (j + 1) := ⟨x.2, hmul.symm⟩
        obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hdvd
        have hi1 : 1 ≤ i := by
          rcases Nat.eq_zero_or_pos i with rfl | hpos
          · simp at hi; exact absurd hi hx1
          · exact hpos
        have hq : v.asIdeal.absNorm.Prime := (absNorm_prime_and_span v).1
        have hqne : v.asIdeal.absNorm ≠ p := fun h => hvp_ne (huniq v h)
        have hloc : ((W.baseChange (v.adicCompletion ℚ)).localEulerFactor
            (v.adicCompletionIntegers ℚ)) x.1 = 0 := by
          unfold WeierstrassCurve.localEulerFactor
          rw [local_card_eq_absNorm v, hi]
          exact ofPowerSeries_apply_other_prime_pow hp hq hqne _ hi1
        rw [hloc, zero_mul]

private lemma LFunction_apply_prime_pow (W : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime)
    (v_p : HeightOneSpectrum (𝓞 ℚ)) (hvp : v_p.asIdeal.absNorm = p)
    (huniq : ∀ w, w.asIdeal.absNorm = p → w = v_p) (k : ℕ) :
    W.LFunction (p ^ k) =
      ((W.baseChange (v_p.adicCompletion ℚ)).localPowerSeries
        (v_p.adicCompletionIntegers ℚ)).coeff k := by
  let qℚ : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun v => Nat.card (ResidueField (v.adicCompletionIntegers ℚ))
  let fℚ : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun v => (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have hNℚ : Northcott qℚ := local_card_northcott ℚ
  have hfℚ : ∀ v, (fℚ v).constantCoeff = 1 := fun v => by
    simp [fℚ, WeierstrassCurve.localPowerSeries]
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
    (ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries qℚ (hq := hNℚ) fℚ hfℚ (p ^ k))
  let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v_p s₀
  have hs_sub : s₀ ⊆ s := Finset.subset_insert v_p s₀
  have hL : W.LFunction (p ^ k) =
      (∏ v ∈ s, ArithmeticFunction.ofPowerSeries (qℚ v) (fℚ v)) (p ^ k) := by
    change (ArithmeticFunction.eulerProduct fun v => ArithmeticFunction.ofPowerSeries (qℚ v) (fℚ v)) (p ^ k) = _
    exact (hs₀ s hs_sub).symm
  have hs_eq : s = insert v_p (s.erase v_p) :=
    (Finset.insert_erase (Finset.mem_insert_self v_p s₀)).symm
  rw [hL, hs_eq, Finset.prod_insert (Finset.notMem_erase v_p s)]
  rw [ArithmeticFunction.mul_apply]
  have hother := prod_other_places_apply_prime_pow W hp v_p huniq (s.erase v_p)
    (Finset.notMem_erase v_p s)
  have hother' : ∀ m : ℕ,
      (∏ v ∈ s.erase v_p, ArithmeticFunction.ofPowerSeries (qℚ v) (fℚ v)) (p ^ m) =
        if m = 0 then 1 else 0 := hother
  have hmem : (p ^ k, 1) ∈ (p ^ k).divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩
  rw [Finset.sum_eq_single (p ^ k, 1)]
  · have h1 : (∏ v ∈ s.erase v_p, ArithmeticFunction.ofPowerSeries (qℚ v) (fℚ v)) 1 = 1 := by
      simpa using hother' 0
    rw [h1, mul_one]
    dsimp only [qℚ, fℚ]
    rw [local_card_eq_absNorm v_p, hvp]
    exact ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt _ k
  · rintro ⟨d₁, d₂⟩ hd hne
    have hmul : d₁ * d₂ = p ^ k := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have hd₂1 : d₂ ≠ 1 := by
      intro hd2
      apply hne
      ext
      · simpa [hd2] using hmul
      · exact hd2
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp ⟨d₁, (mul_comm d₁ d₂ ▸ hmul).symm⟩
    have hj0 : j ≠ 0 := by
      rintro rfl
      simp at hj
      exact hd₂1 hj
    rw [hj, hother' j, if_neg hj0, mul_zero]
  · intro hnot
    exact absurd hmem hnot

private lemma localPolynomial_quad_form {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    ∃ c d : ℤ, W.localPolynomial R =
      1 - Polynomial.C c * Polynomial.X - Polynomial.C d * Polynomial.X ^ 2 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · exact ⟨1 + (Nat.card (ResidueField R) : ℤ) - Nat.card ((W.minimal R).reduction R).toAffine.Point,
      -(Nat.card (ResidueField R) : ℤ), by simp [map_neg, sub_neg_eq_add]; ring⟩
  · exact ⟨1, 0, by simp⟩
  · exact ⟨-1, 0, by simp⟩
  · exact ⟨0, 0, by simp⟩

private lemma invOfUnit_quad_recurrence (c d : ℤ) :
    let P : Polynomial ℤ := 1 - Polynomial.C c * Polynomial.X - Polynomial.C d * Polynomial.X ^ 2
    let φ : PowerSeries ℤ := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
    φ.coeff 0 = 1 ∧ φ.coeff 1 = c ∧
      ∀ j : ℕ, φ.coeff (j + 2) = c * φ.coeff (j + 1) + d * φ.coeff j := by
  intro P φ
  have hP0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = (1 : ℤˣ) := by
    simp [P]
  have hmul : (P : PowerSeries ℤ) * φ = 1 := PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 hP0
  have hPcoe : (P : PowerSeries ℤ) =
      1 - PowerSeries.C c * PowerSeries.X - PowerSeries.C d * PowerSeries.X ^ 2 := by
    dsimp only [P]
    push_cast
    rfl
  rw [hPcoe, sub_mul, sub_mul, one_mul, mul_assoc, mul_assoc] at hmul
  have hc0 : φ.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [φ, PowerSeries.constantCoeff_invOfUnit]
  have hc1 : φ.coeff 1 = c := by
    have h1 := congrArg (PowerSeries.coeff 1) hmul
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
      (by decide : (1 : ℕ) ≠ 0), ↓reduceIte] at h1
    have hx1 : (PowerSeries.X * φ).coeff 1 = φ.coeff 0 := PowerSeries.coeff_succ_X_mul 0 φ
    have hx2 : (PowerSeries.X ^ 2 * φ).coeff 1 = 0 := by
      rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul 0 (PowerSeries.X * φ),
        PowerSeries.coeff_zero_X_mul]
    rw [hx1, hx2, hc0] at h1
    linarith
  refine ⟨hc0, hc1, fun j => ?_⟩
  have hj := congrArg (PowerSeries.coeff (j + 2)) hmul
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
    (Nat.succ_ne_zero (j + 1) : j + 2 ≠ 0), ↓reduceIte] at hj
  have hx1 : (PowerSeries.X * φ).coeff (j + 2) = φ.coeff (j + 1) :=
    PowerSeries.coeff_succ_X_mul (j + 1) φ
  have hx2 : (PowerSeries.X ^ 2 * φ).coeff (j + 2) = φ.coeff j := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul (j + 1) (PowerSeries.X * φ),
      PowerSeries.coeff_succ_X_mul j φ]
  rw [hx1, hx2] at hj
  linarith

end OMA.HeckeRecurrenceProof

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H2_R1.H2 := by
  intro E _ p hp
  obtain ⟨v_p, hvp, huniq⟩ := OMA.HeckeRecurrenceProof.exists_unique_place_of_prime hp
  obtain ⟨c, d, hP⟩ := OMA.HeckeRecurrenceProof.localPolynomial_quad_form
    (R := v_p.adicCompletionIntegers ℚ) (E.baseChange (v_p.adicCompletion ℚ))
  let P : Polynomial ℤ := 1 - Polynomial.C c * Polynomial.X - Polynomial.C d * Polynomial.X ^ 2
  let φ : PowerSeries ℤ := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
  have hps : (E.baseChange (v_p.adicCompletion ℚ)).localPowerSeries (v_p.adicCompletionIntegers ℚ) = φ := by
    unfold WeierstrassCurve.localPowerSeries
    rw [hP]
  have hrec := OMA.HeckeRecurrenceProof.invOfUnit_quad_recurrence c d
  dsimp only at hrec
  have hmult : (E : WeierstrassCurve ℚ).LFunction.IsMultiplicative :=
    OMA.HeckeRecurrenceProof.LFunction_isMultiplicative (E : WeierstrassCurve ℚ)
  have hpow : ∀ k : ℕ, (E : WeierstrassCurve ℚ).LFunction (p ^ k) = φ.coeff k := fun k => by
    rw [← hps]
    exact OMA.HeckeRecurrenceProof.LFunction_apply_prime_pow (E : WeierstrassCurve ℚ) hp v_p hvp huniq k
  refine ⟨(c : ℂ), (d : ℂ), fun n => ?_⟩
  have hint : (E : WeierstrassCurve ℚ).LFunction (p * n) =
      c * (E : WeierstrassCurve ℚ).LFunction n +
        d * (if p ∣ n then (E : WeierstrassCurve ℚ).LFunction (n / p) else 0) := by
    by_cases hn0 : n = 0
    · subst hn0
      have hdvd0 : p ∣ 0 := dvd_zero p
      have hL0 : (E : WeierstrassCurve ℚ).LFunction 0 = 0 := by simp
      simp [hdvd0, hL0]
    · let k := n.factorization p
      let m := n / p ^ k
      have hpk : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hnm : p ^ k * m = n := Nat.mul_div_cancel' hpk
      have hcop : Nat.Coprime p m := Nat.coprime_ordCompl hp hn0
      cases hk : k with
      | zero =>
        have hmn : m = n := by simp [m, hk]
        have hcop_n : Nat.Coprime p n := hmn ▸ hcop
        have hndvd : ¬ p ∣ n := fun hdvd =>
          hp.ne_one (Nat.dvd_one.mp (hcop_n ▸ Nat.dvd_gcd dvd_rfl hdvd))
        rw [if_neg hndvd, mul_zero, add_zero]
        rw [hmult.2 hcop_n, ← pow_one p, hpow 1, hrec.2.1]
      | succ j =>
        have hpk' : p ^ (j + 1) ∣ n := hk ▸ hpk
        have hnm' : p ^ (j + 1) * m = n := hk ▸ hnm
        have hdvd_n : p ∣ n := (dvd_pow_self p (Nat.succ_ne_zero j)).trans hpk'
        rw [if_pos hdvd_n]
        have hmul1 : p * n = p ^ (j + 2) * m := by
          rw [← hnm']
          ring
        have hdiv1 : n / p = p ^ j * m := by
          rw [← hnm', pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
        have hcop_m : ∀ r : ℕ, Nat.Coprime (p ^ r) m := fun r => hcop.pow_left r
        rw [hmul1, hmult.2 (hcop_m (j + 2)), hdiv1, hmult.2 (hcop_m j),
          show n = p ^ (j + 1) * m from hnm'.symm, hmult.2 (hcop_m (j + 1))]
        rw [hpow (j + 2), hpow (j + 1), hpow j, hrec.2.2 j]
        ring
  split_ifs at hint ⊢
  · exact_mod_cast hint
  · exact_mod_cast hint
