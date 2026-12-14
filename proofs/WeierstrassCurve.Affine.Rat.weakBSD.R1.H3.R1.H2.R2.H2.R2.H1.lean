import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R2

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R2.H1`

Establishes the local degree-2 Euler recurrence for `WeierstrassCurve.LFunction` at every prime `p`
over `ℚ`.

For any height-one prime `v` of `𝓞 ℚ`, the completion integer ring `v.adicCompletionIntegers ℚ` is
isomorphic to `ℤ_[q]` where `q = Rat.HeightOneSpectrum.primesEquiv v`, so its residue field has
cardinality `q`. Consequently, the Euler product defining `E.LFunction` stabilizes on every
integer and evaluates at `p ^ m` to the `m`-th coefficient of the single local power series
`localPowerSeries` at the unique height-one prime `v₀` above `p`. Since `localPowerSeries` is the
inverse of `localPolynomial = 1 - a X + c X^2` (with `c = p` at good reduction and `c = 0` at bad
reduction), extracting coefficients at `0`, `1`, and `k + 2` yields the exact degree-2 recurrence.
-/

namespace WeakBsdLocalEulerRecurrence

open scoped Classical

private abbrev HQ := IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)

private lemma residueField_card_eq (v : HQ) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  have : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let e1 := IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e2 := PadicInt.residueField (p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
  rw [Nat.card_congr (e1.trans e2).toEquiv, Nat.card_zmod]

private lemma localPolynomial_coeff_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (WeierstrassCurve.localPolynomial R W).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

private lemma localPowerSeries_mul_cancel {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (WeierstrassCurve.localPolynomial R W : PowerSeries ℤ) *
      WeierstrassCurve.localPowerSeries R W = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have hc0 : PowerSeries.constantCoeff (WeierstrassCurve.localPolynomial R W : PowerSeries ℤ) = (1 : ℤˣ) := by
    simpa [Polynomial.constantCoeff_coe] using localPolynomial_coeff_zero (R := R) W
  exact PowerSeries.mul_invOfUnit _ 1 hc0

private lemma localPowerSeries_coeff_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (WeierstrassCurve.localPowerSeries R W) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (localPowerSeries_mul_cancel (R := R) W)
  simp only [map_mul, map_one, Polynomial.constantCoeff_coe, localPolynomial_coeff_zero, one_mul] at h
  exact h

private lemma localEulerFactor_apply_one {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    WeierstrassCurve.localEulerFactor R W 1 = 1 := by
  unfold WeierstrassCurve.localEulerFactor
  rw [ArithmeticFunction.ofPowerSeries_apply_one]
  exact localPowerSeries_coeff_zero (R := R) W

private lemma localEulerFactor_apply_of_not_pow (W : WeierstrassCurve ℚ) (v : HQ)
    {n : ℕ} (hn : ∀ m : ℕ, (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ m ≠ n) :
    WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers ℚ)
      (W.baseChange (v.adicCompletion ℚ)) n = 0 := by
  unfold WeierstrassCurve.localEulerFactor
  rw [residueField_card_eq v]
  have hq : 1 < (Rat.HeightOneSpectrum.primesEquiv v : ℕ) :=
    (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt
  rw [ArithmeticFunction.ofPowerSeries_apply hq]
  exact Function.extend_apply' _ _ _ (fun ⟨m, hm⟩ => hn m hm)

private lemma localEulerFactor_apply_pow (W : WeierstrassCurve ℚ) (v : HQ) (m : ℕ) :
    WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers ℚ)
      (W.baseChange (v.adicCompletion ℚ)) ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ m) =
      PowerSeries.coeff m (WeierstrassCurve.localPowerSeries (v.adicCompletionIntegers ℚ)
        (W.baseChange (v.adicCompletion ℚ))) := by
  unfold WeierstrassCurve.localEulerFactor
  rw [residueField_card_eq v]
  have hq : 1 < (Rat.HeightOneSpectrum.primesEquiv v : ℕ) :=
    (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt
  exact ArithmeticFunction.ofPowerSeries_apply_pow hq _ m

private lemma mul_apply_of_eq_one_on_dvd {g h : ArithmeticFunction ℤ} {n : ℕ}
    (hh : ∀ d : ℕ, d ∣ n → h d = (1 : ArithmeticFunction ℤ) d) :
    (g * h) n = g n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.mul_apply]
    have hsum : ∑ x ∈ n.divisorsAntidiagonal, g x.1 * h x.2 =
        ∑ x ∈ n.divisorsAntidiagonal, g x.1 * (1 : ArithmeticFunction ℤ) x.2 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hd : x.2 ∣ n := ⟨x.1, by rw [mul_comm]; exact (Nat.mem_divisorsAntidiagonal.mp hx).1.symm⟩
      rw [hh x.2 hd]
    rw [hsum, ← ArithmeticFunction.mul_apply, mul_one]

private lemma finset_prod_eq_one_on_dvd {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (s : Finset ι) (n : ℕ)
    (hf : ∀ i ∈ s, ∀ d : ℕ, d ∣ n → f i d = (1 : ArithmeticFunction ℤ) d) :
    ∀ d : ℕ, d ∣ n → (∏ i ∈ s, f i) d = (1 : ArithmeticFunction ℤ) d := by
  induction s using Finset.induction_on with
  | empty =>
    intro d _; simp
  | @insert a t ha ih =>
    intro d hd
    rw [Finset.prod_insert ha]
    have ht : ∀ d' : ℕ, d' ∣ d → (∏ i ∈ t, f i) d' = (1 : ArithmeticFunction ℤ) d' :=
      fun d' hd' => ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) d' (hd'.trans hd)
    rw [mul_apply_of_eq_one_on_dvd ht]
    exact hf a (Finset.mem_insert_self a t) d hd

private lemma LFunction_apply_prime_pow (W : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    let v₀ : HQ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
    W.LFunction (p ^ m) =
      PowerSeries.coeff m (WeierstrassCurve.localPowerSeries (v₀.adicCompletionIntegers ℚ)
        (W.baseChange (v₀.adicCompletion ℚ))) := by
  intro v₀
  let f : HQ → ArithmeticFunction ℤ := fun v =>
    WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers ℚ)
      (W.baseChange (v.adicCompletion ℚ))
  have hcofin : ∀ n : ℕ, ∀ᶠ v : HQ in Filter.cofinite, f v n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · filter_upwards with v
      simp [f]
    rcases eq_or_ne n 1 with rfl | hn1
    · filter_upwards with v
      simp [f, localEulerFactor_apply_one]
    have hbad_fin : {v : HQ | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ n}.Finite := by
      refine Set.Finite.subset ((n.primeFactors.image
        (fun q => if hq : q.Prime then Rat.HeightOneSpectrum.primesEquiv.symm ⟨q, hq⟩ else v₀)).finite_toSet) ?_
      intro v hv
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Nat.mem_primeFactors]
      refine ⟨(Rat.HeightOneSpectrum.primesEquiv v : ℕ), ⟨(Rat.HeightOneSpectrum.primesEquiv v).2, hv, hn0⟩, ?_⟩
      rw [dif_pos (Rat.HeightOneSpectrum.primesEquiv v).2]
      exact Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply v
    rw [Filter.eventually_cofinite]
    refine hbad_fin.subset ?_
    intro v hv
    change f v n ≠ (1 : ArithmeticFunction ℤ) n at hv
    have h1n : (1 : ArithmeticFunction ℤ) n = 0 := by
      simp [ArithmeticFunction.one_apply_ne hn1]
    rw [h1n] at hv
    by_contra hndvd
    apply hv
    apply localEulerFactor_apply_of_not_pow
    intro k hk
    cases k with
    | zero => exact hn1 (by simpa using hk.symm)
    | succ k' => exact hndvd ⟨(Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ k', by rw [← hk, pow_succ']⟩
  have hev := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f hcofin (p ^ m)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  let s := insert v₀ s₀
  have hs_eq : (∏ v ∈ s, f v) (p ^ m) = W.LFunction (p ^ m) :=
    hs₀ s (Finset.subset_insert v₀ s₀)
  rw [← hs_eq]
  have hs_split : s = insert v₀ (s.erase v₀) := (Finset.insert_erase (Finset.mem_insert_self v₀ s₀)).symm
  rw [hs_split, Finset.prod_insert (Finset.notMem_erase v₀ s)]
  have hqv0 : (Rat.HeightOneSpectrum.primesEquiv v₀ : ℕ) = p :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩)
  have herase : ∀ v ∈ s.erase v₀, ∀ d : ℕ, d ∣ p ^ m → f v d = (1 : ArithmeticFunction ℤ) d := by
    intro v hv d hd
    have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
    have hqne : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ p := by
      intro hqp
      apply hne
      apply Rat.HeightOneSpectrum.primesEquiv.injective
      apply Subtype.ext
      rw [hqv0]
      exact hqp
    rcases eq_or_ne d 1 with rfl | hd1
    · simp [f, localEulerFactor_apply_one]
    · rw [ArithmeticFunction.one_apply_ne hd1]
      apply localEulerFactor_apply_of_not_pow
      intro k hk
      cases k with
      | zero => exact hd1 (by simpa using hk.symm)
      | succ k' =>
        have hqd : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ d :=
          ⟨(Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ k', by rw [← hk, pow_succ']⟩
        have hqdvd : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ p ^ m := dvd_trans hqd hd
        have hqp : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ p :=
          (Rat.HeightOneSpectrum.primesEquiv v).2.dvd_of_dvd_pow hqdvd
        exact hqne ((Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.primesEquiv v).2 hp).mp hqp)
  rw [mul_apply_of_eq_one_on_dvd (finset_prod_eq_one_on_dvd f (s.erase v₀) (p ^ m) herase)]
  have hpow := localEulerFactor_apply_pow W v₀ m
  rw [hqv0] at hpow
  exact hpow

private lemma quadratic_inv_recurrence (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 : Polynomial ℤ) :
      PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 1 S = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) S =
      PowerSeries.coeff 1 S * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have h' : S - PowerSeries.C a * (PowerSeries.X * S) +
      PowerSeries.C c * (PowerSeries.X ^ 2 * S) = 1 := by
    have hpoly : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 : Polynomial ℤ) :
        PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
      rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X,
        Polynomial.coe_pow, Polynomial.coe_X]
    rw [hpoly] at h
    linear_combination h
  have hc0 : PowerSeries.coeff 0 S = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) h'
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_X_pow_mul', Nat.not_le.mpr (by decide : 0 < 2), ↓reduceIte,
      mul_zero, sub_zero, add_zero, PowerSeries.coeff_one] at h0
    exact h0
  have hc1 : PowerSeries.coeff 1 S = a := by
    have h1 := congrArg (PowerSeries.coeff 1) h'
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', Nat.not_le.mpr (by decide : 1 < 2), ↓reduceIte,
      mul_zero, add_zero, hc0, mul_one, PowerSeries.coeff_one, one_ne_zero] at h1
    linarith
  refine ⟨hc1, ?_⟩
  intro k
  have hk := congrArg (PowerSeries.coeff (k + 2)) h'
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
    and_false, ↓reduceIte] at hk
  rw [hc1]
  linarith

private theorem h1_proof :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R2.H1 := by
  intro A B _ _ E p hp c k
  let v₀ : HQ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
  have hqv0_prime : (Rat.HeightOneSpectrum.primesEquiv v₀ : ℕ) = p :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩)
  have hqv0 : Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ)) = p := by
    rw [residueField_card_eq v₀, hqv0_prime]
  have huniq : ∀ v : HQ, Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p → v = v₀ := by
    intro v hv
    rw [residueField_card_eq v] at hv
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    apply Subtype.ext
    rw [hqv0_prime]
    exact hv
  have hgood_iff :
      (∃ v : HQ, Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
        ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
          (v.adicCompletionIntegers ℚ)) ↔
      ((E.baseChange (v₀.adicCompletion ℚ)).minimal (v₀.adicCompletionIntegers ℚ)).HasGoodReduction
        (v₀.adicCompletionIntegers ℚ) := by
    constructor
    · rintro ⟨v, hvcard, hvgood⟩
      have hveq := huniq v hvcard
      subst hveq
      exact hvgood
    · intro h
      exact ⟨v₀, hqv0, h⟩
  let R := v₀.adicCompletionIntegers ℚ
  let W := E.baseChange (v₀.adicCompletion ℚ)
  let S := WeierstrassCurve.localPowerSeries R W
  have hL : ∀ m : ℕ, E.LFunction (p ^ m) = PowerSeries.coeff m S :=
    fun m => LFunction_apply_prime_pow E hp m
  have hLp : E.LFunction p = PowerSeries.coeff 1 S := by
    simpa using hL 1
  change E.LFunction (p ^ (k + 2)) = E.LFunction p * E.LFunction (p ^ (k + 1)) -
    (if ∃ v : HQ, Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
        ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
          (v.adicCompletionIntegers ℚ)
      then (p : ℤ) else 0) * E.LFunction (p ^ k)
  rw [hL (k + 2), hLp, hL (k + 1), hL k, if_congr hgood_iff rfl rfl]
  have hmul := localPowerSeries_mul_cancel (R := R) W
  by_cases hgood : (W.minimal R).HasGoodReduction R
  · rw [if_pos hgood]
    have hpoly : WeierstrassCurve.localPolynomial R W =
        1 - Polynomial.C ((p : ℤ) + 1 -
          (Nat.card (WeierstrassCurve.reduction R (W.minimal R)).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
      unfold WeierstrassCurve.localPolynomial
      rw [if_pos hgood, hqv0]
    rw [hpoly] at hmul
    exact (quadratic_inv_recurrence _ (p : ℤ) S hmul).2 k
  · rw [if_neg hgood]
    by_cases hsplit : (W.minimal R).HasSplitMultiplicativeReduction R
    · have hpoly : WeierstrassCurve.localPolynomial R W =
          1 - Polynomial.C (1 : ℤ) * Polynomial.X + Polynomial.C (0 : ℤ) * Polynomial.X ^ 2 := by
        unfold WeierstrassCurve.localPolynomial
        rw [if_neg hgood, if_pos hsplit]
        simp
      rw [hpoly] at hmul
      exact (quadratic_inv_recurrence 1 0 S hmul).2 k
    · by_cases hmult : (W.minimal R).HasMultiplicativeReduction R
      · have hpoly : WeierstrassCurve.localPolynomial R W =
            1 - Polynomial.C (-1 : ℤ) * Polynomial.X + Polynomial.C (0 : ℤ) * Polynomial.X ^ 2 := by
          unfold WeierstrassCurve.localPolynomial
          rw [if_neg hgood, if_neg hsplit, if_pos hmult]
          simp [sub_eq_add_neg]
        rw [hpoly] at hmul
        exact (quadratic_inv_recurrence (-1) 0 S hmul).2 k
      · have hpoly : WeierstrassCurve.localPolynomial R W =
            1 - Polynomial.C (0 : ℤ) * Polynomial.X + Polynomial.C (0 : ℤ) * Polynomial.X ^ 2 := by
          unfold WeierstrassCurve.localPolynomial
          rw [if_neg hgood, if_neg hsplit, if_neg hmult]
          simp
        rw [hpoly] at hmul
        exact (quadratic_inv_recurrence 0 0 S hmul).2 k

end WeakBsdLocalEulerRecurrence

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R2.H1 :=
  WeakBsdLocalEulerRecurrence.h1_proof
