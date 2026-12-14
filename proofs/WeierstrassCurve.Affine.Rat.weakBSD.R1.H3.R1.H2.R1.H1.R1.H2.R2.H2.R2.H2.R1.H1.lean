import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H2_R1
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Absolute convergence of the Hasse–Weil L-series on the upper half-plane

For any elliptic curve `E / ℚ` and `y > 0`, we establish the elementary uniform coefficient bound
`|E.LFunction n| ≤ n ^ 2` without invoking Hasse's theorem (using the elementary quadratic
fiber bound `#W'(F) ≤ 2 * #F + 1` over each residue field, the local Euler recurrence, and
multiplicativity of `E.LFunction`). Domination by `n ^ 2 * exp (-2πy) ^ n` then yields
summability of `fun n => ‖(E.LFunction n : ℂ) * (Real.exp (-(2 * Real.pi * n * y)) : ℂ)‖`.
-/

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H2.R1
-- Credit: @geopi1

namespace OMA.LSeriesSummableProof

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

/-- Elementary bound `1 ≤ #W'(F) ≤ 2 * #F + 1` for the affine points of any Weierstrass curve over
a finite field `F` (no Hasse theorem needed). -/
private lemma card_affine_point_bounds {F : Type*} [Field F] [Finite F]
    (W' : WeierstrassCurve.Affine F) :
    1 ≤ Nat.card W'.Point ∧ Nat.card W'.Point ≤ 2 * Nat.card F + 1 := by
  let f : W'.Point → Option (F × F)
    | .zero => none
    | .some x y _ => some (x, y)
  have hf_inj : Function.Injective f := by
    rintro (_ | ⟨x₁, y₁, _⟩) (_ | ⟨x₂, y₂, _⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  have : Finite W'.Point := Finite.of_injective f hf_inj
  have : Nonempty W'.Point := ⟨.zero⟩
  refine ⟨Nat.card_pos, ?_⟩
  let : Fintype F := Fintype.ofFinite F
  let : Fintype W'.Point := Fintype.ofFinite W'.Point
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let poly (x : F) : F[X] :=
    Polynomial.X ^ 2 + Polynomial.C (W'.a₁ * x + W'.a₃) * Polynomial.X -
      Polynomial.C (x ^ 3 + W'.a₂ * x ^ 2 + W'.a₄ * x + W'.a₆)
  have hpoly_deg (x : F) : (poly x).natDegree = 2 := by
    dsimp only [poly]
    have hx2 : (Polynomial.X ^ 2 : F[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
    have hx1 : (Polynomial.C (W'.a₁ * x + W'.a₃) * Polynomial.X : F[X]).natDegree <
        (Polynomial.X ^ 2 : F[X]).natDegree := by
      rw [hx2]
      refine (Polynomial.natDegree_mul_le).trans_lt ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact Polynomial.natDegree_X_le.trans_lt (by decide)
    have hdeg1 : (Polynomial.X ^ 2 + Polynomial.C (W'.a₁ * x + W'.a₃) * Polynomial.X : F[X]).natDegree = 2 :=
      (Polynomial.natDegree_add_eq_left_of_natDegree_lt hx1).trans hx2
    have hc0 : (Polynomial.C (x ^ 3 + W'.a₂ * x ^ 2 + W'.a₄ * x + W'.a₆) : F[X]).natDegree <
        (Polynomial.X ^ 2 + Polynomial.C (W'.a₁ * x + W'.a₃) * Polynomial.X : F[X]).natDegree := by
      rw [hdeg1, Polynomial.natDegree_C]
      decide
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hc0).trans hdeg1
  have hpoly_ne (x : F) : poly x ≠ 0 := by
    intro h0
    have hd := hpoly_deg x
    rw [h0, Polynomial.natDegree_zero] at hd
    omega
  let S : Finset (Option (F × F)) :=
    insert none (Finset.univ.biUnion fun x : F =>
      (poly x).roots.toFinset.map
        ⟨fun y => some (x, y), fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2⟩)
  have hmem (P : W'.Point) : f P ∈ S := by
    cases P with
    | zero => exact Finset.mem_insert_self none _
    | @some x y h =>
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_biUnion]
      refine ⟨x, Finset.mem_univ x, Finset.mem_map.mpr ⟨y, ?_, rfl⟩⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpoly_ne x), Polynomial.IsRoot]
      have heq := (W'.equation_iff x y).mp h.1
      dsimp only [poly]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C]
      linear_combination heq
  have hcard_le : Fintype.card W'.Point ≤ S.card := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hf_inj]
    exact Finset.card_le_card fun z hz => by
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hz
      exact hmem P
  refine hcard_le.trans ?_
  calc
    S.card ≤ 1 + (Finset.univ.biUnion fun x : F =>
        (poly x).roots.toFinset.map
          ⟨fun y => some (x, y), fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2⟩).card :=
      (Finset.card_insert_le _ _).trans_eq (add_comm _ 1)
    _ ≤ 1 + ∑ x : F, ((poly x).roots.toFinset.map
        ⟨fun y => some (x, y), fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2⟩).card := by
      gcongr
      exact Finset.card_biUnion_le
    _ ≤ 1 + ∑ _x : F, 2 := by
      gcongr with x
      rw [Finset.card_map]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' (poly x)).trans (hpoly_deg x).le)
    _ = 2 * Fintype.card F + 1 := by
      simp [Finset.sum_const, Finset.card_univ]
      ring

private lemma localPolynomial_quad_bound {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card (ResidueField R) = p) :
    ∃ c d : ℤ, W.localPolynomial R =
      1 - Polynomial.C c * Polynomial.X - Polynomial.C d * Polynomial.X ^ 2 ∧
      |c| ≤ (p : ℤ) ∧ |d| ≤ (p : ℤ) := by
  have : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · have hb := card_affine_point_bounds (((W.minimal R).reduction R).toAffine)
    rw [hcard] at hb ⊢
    refine ⟨1 + (p : ℤ) - Nat.card ((W.minimal R).reduction R).toAffine.Point, -(p : ℤ),
      by simp [map_neg, sub_neg_eq_add]; ring, ?_, ?_⟩
    · rw [abs_le]
      omega
    · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg p)]
  · refine ⟨1, 0, by simp, ?_, ?_⟩
    · simp only [abs_one]; exact_mod_cast hp.one_lt.le
    · simp
  · refine ⟨-1, 0, by simp, ?_, ?_⟩
    · simp only [abs_neg, abs_one]; exact_mod_cast hp.one_lt.le
    · simp
  · refine ⟨0, 0, by simp, ?_, ?_⟩
    · simp
    · simp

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

private lemma invOfUnit_coeff_abs_le (p : ℕ) (hp : 2 ≤ p) (c d : ℤ)
    (hc : |c| ≤ (p : ℤ)) (hd : |d| ≤ (p : ℤ)) :
    ∀ k : ℕ, |((PowerSeries.invOfUnit
      ((1 - Polynomial.C c * Polynomial.X - Polynomial.C d * Polynomial.X ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ) 1).coeff k)| ≤ (p : ℤ) ^ (2 * k) := by
  let φ : PowerSeries ℤ := PowerSeries.invOfUnit
    ((1 - Polynomial.C c * Polynomial.X - Polynomial.C d * Polynomial.X ^ 2 : Polynomial ℤ) :
      PowerSeries ℤ) 1
  have hrec := invOfUnit_quad_recurrence c d
  dsimp only at hrec
  change ∀ k : ℕ, |φ.coeff k| ≤ (p : ℤ) ^ (2 * k)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | j
    · simp [φ]
    · rw [show φ.coeff 1 = c from hrec.2.1, show 2 * (0 + 1) = 2 by rfl]
      have hp1 : (1 : ℤ) ≤ (p : ℤ) := by omega
      have hsq : (p : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
      exact hc.trans hsq
    · rw [show φ.coeff (j + 2) = c * φ.coeff (j + 1) + d * φ.coeff j from hrec.2.2 j]
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      have hp0 : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
      have hpow0 : (0 : ℤ) ≤ (p : ℤ) ^ (2 * j) := pow_nonneg hp0 _
      have htri : |c * φ.coeff (j + 1) + d * φ.coeff j| ≤
          |c| * |φ.coeff (j + 1)| + |d| * |φ.coeff j| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      refine htri.trans ?_
      have hm1 : |c| * |φ.coeff (j + 1)| ≤ (p : ℤ) * (p : ℤ) ^ (2 * (j + 1)) :=
        mul_le_mul hc ih1 (abs_nonneg _) hp0
      have hm2 : |d| * |φ.coeff j| ≤ (p : ℤ) * (p : ℤ) ^ (2 * j) :=
        mul_le_mul hd ih0 (abs_nonneg _) hp0
      have hp3 : (p : ℤ) ^ 3 + (p : ℤ) ≤ (p : ℤ) ^ 4 := by
        have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
        have h1 : (p : ℤ) ≤ (p : ℤ) ^ 3 := by
          calc (p : ℤ) = (p : ℤ) * 1 := (mul_one _).symm
            _ ≤ (p : ℤ) * (p : ℤ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hp0
            _ = (p : ℤ) ^ 3 := by ring
        have h2 : 2 * (p : ℤ) ^ 3 ≤ (p : ℤ) ^ 4 := by
          calc 2 * (p : ℤ) ^ 3 ≤ (p : ℤ) * (p : ℤ) ^ 3 :=
                mul_le_mul_of_nonneg_right hp2 (by positivity)
            _ = (p : ℤ) ^ 4 := by ring
        linarith
      calc
        |c| * |φ.coeff (j + 1)| + |d| * |φ.coeff j|
            ≤ (p : ℤ) * (p : ℤ) ^ (2 * (j + 1)) + (p : ℤ) * (p : ℤ) ^ (2 * j) := add_le_add hm1 hm2
        _ = ((p : ℤ) ^ 3 + (p : ℤ)) * (p : ℤ) ^ (2 * j) := by
          rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
          ring
        _ ≤ (p : ℤ) ^ 4 * (p : ℤ) ^ (2 * j) := mul_le_mul_of_nonneg_right hp3 hpow0
        _ = (p : ℤ) ^ (2 * (j + 2)) := by
          rw [show 2 * (j + 2) = 4 + 2 * j by omega, pow_add]

private lemma LFunction_abs_le_sq (W : WeierstrassCurve ℚ) :
    ∀ n : ℕ, |W.LFunction n| ≤ (n : ℤ) ^ 2 := by
  have hmult := LFunction_isMultiplicative W
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · by_cases hn1 : n = 1
      · subst hn1
        simp [hmult.1]
      · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hn1
        let k := n.factorization p
        let m := n / p ^ k
        have hpk : p ^ k ∣ n := Nat.ordProj_dvd n p
        have hnm : p ^ k * m = n := Nat.mul_div_cancel' hpk
        have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn0).pow_left k
        have hk1 : 1 ≤ k := hp.dvd_iff_one_le_factorization hn0 |>.mp hdvd
        have h1pk : 1 < p ^ k := one_lt_pow' hp.one_lt (by omega)
        have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) h1pk
        have ihm := ih m hm_lt
        obtain ⟨v_p, hvp, huniq⟩ := exists_unique_place_of_prime hp
        have hres_card : Nat.card (ResidueField (v_p.adicCompletionIntegers ℚ)) = p := by
          rw [local_card_eq_absNorm v_p, hvp]
        obtain ⟨c, d, hP, hc, hd⟩ :=
          localPolynomial_quad_bound (W.baseChange (v_p.adicCompletion ℚ)) hp hres_card
        have hpow_eq : W.LFunction (p ^ k) =
            (PowerSeries.invOfUnit
              ((1 - Polynomial.C c * Polynomial.X - Polynomial.C d * Polynomial.X ^ 2 :
                Polynomial ℤ) : PowerSeries ℤ) 1).coeff k := by
          rw [LFunction_apply_prime_pow W hp v_p hvp huniq k]
          unfold WeierstrassCurve.localPowerSeries
          rw [hP]
        have hpk_bound : |W.LFunction (p ^ k)| ≤ ((p ^ k : ℕ) : ℤ) ^ 2 := by
          rw [hpow_eq, Nat.cast_pow, ← pow_mul, mul_comm k 2]
          exact invOfUnit_coeff_abs_le p hp.two_le c d hc hd k
        rw [← hnm, hmult.2 hcop, abs_mul, Nat.cast_mul, mul_pow]
        exact mul_le_mul hpk_bound ihm (abs_nonneg _) (sq_nonneg _)

end OMA.LSeriesSummableProof

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro E _ y hy
  let r : ℝ := Real.exp (-(2 * Real.pi * y))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith)
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr_pos.le]
    exact hr_lt
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ 2 * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
  rw [norm_mul, Complex.norm_intCast, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-(2 * Real.pi * (n : ℝ) * y)) = r ^ n := by
    dsimp only [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  have hbound : |(E : WeierstrassCurve ℚ).LFunction n| ≤ (n : ℤ) ^ 2 :=
    OMA.LSeriesSummableProof.LFunction_abs_le_sq (E : WeierstrassCurve ℚ) n
  have hboundR : (|(E : WeierstrassCurve ℚ).LFunction n| : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast hbound
  exact mul_le_mul_of_nonneg_right hboundR (pow_nonneg hr_pos.le n)
