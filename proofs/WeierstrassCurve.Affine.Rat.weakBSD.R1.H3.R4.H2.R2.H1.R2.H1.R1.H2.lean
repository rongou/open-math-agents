import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H1_R1

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H1.R1.H2`

Establishes absolute convergence at `s = 3` of the Hasse-Weil L-series
`LSeries (fun n => (W.LFunction n : ℂ)) 3` for any rational elliptic curve `W`.

For every prime `p`, the local Euler factor of `W.LFunction` is the reciprocal of a quadratic
polynomial `1 - a_p X + c_p X^2` with `c_p ∈ {0, p}` and `|a_p| ≤ p`: at bad reduction `|a_p| ≤ 1`,
and at good reduction each affine `x`-coordinate over `𝔽_p` yields at most two solutions `y` to the
Weierstrass quadratic, giving `1 ≤ #E(𝔽_p) ≤ 2p + 1` and hence `|p + 1 - #E(𝔽_p)| ≤ p`.
By induction on the prime-power recurrence, `|W.LFunction (p^m)| ≤ (p + 1)^m`, whence
`|W.LFunction (p^m)|^4 ≤ (p^m)^7` since `(p + 1)^4 ≤ p^7` for every prime `p ≥ 2`.
Multiplicativity extends `|W.LFunction n|^4 ≤ n^7` to all `n : ℕ`, giving the majorant
`‖LSeries.term _ 3 n‖ ≤ ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹`, which is summable.
-/

namespace WeakBsdLSeriesSummableThree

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
  have hc0 : PowerSeries.constantCoeff
      (WeierstrassCurve.localPolynomial R W : PowerSeries ℤ) = (1 : ℤˣ) := by
    simpa [Polynomial.constantCoeff_coe] using localPolynomial_coeff_zero (R := R) W
  exact PowerSeries.mul_invOfUnit _ 1 hc0

private lemma localPowerSeries_coeff_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (WeierstrassCurve.localPowerSeries R W) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (localPowerSeries_mul_cancel (R := R) W)
  simp only [map_mul, map_one, Polynomial.constantCoeff_coe, localPolynomial_coeff_zero,
    one_mul] at h
  exact h

private lemma localEulerFactor_apply_one {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    WeierstrassCurve.localEulerFactor R W 1 = 1 := by
  unfold WeierstrassCurve.localEulerFactor
  rw [ArithmeticFunction.ofPowerSeries_apply_one]
  exact localPowerSeries_coeff_zero (R := R) W

private lemma localEulerFactor_isMultiplicative (W : WeierstrassCurve ℚ) (v : HQ) :
    (WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers ℚ)
      (W.baseChange (v.adicCompletion ℚ))).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  rw [residueField_card_eq v]
  exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
    (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow _ (localPowerSeries_coeff_zero _)

private lemma LFunction_isMultiplicative (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ (localEulerFactor_isMultiplicative W)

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
      have hd : x.2 ∣ n :=
        ⟨x.1, by rw [mul_comm]; exact (Nat.mem_divisorsAntidiagonal.mp hx).1.symm⟩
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
    | succ k' =>
      exact hndvd ⟨(Rat.HeightOneSpectrum.primesEquiv v : ℕ) ^ k', by rw [← hk, pow_succ']⟩
  have hev := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f hcofin (p ^ m)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  let s := insert v₀ s₀
  have hs_eq : (∏ v ∈ s, f v) (p ^ m) = W.LFunction (p ^ m) :=
    hs₀ s (Finset.subset_insert v₀ s₀)
  rw [← hs_eq]
  have hs_split : s = insert v₀ (s.erase v₀) :=
    (Finset.insert_erase (Finset.mem_insert_self v₀ s₀)).symm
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
    PowerSeries.coeff 0 S = 1 ∧
    PowerSeries.coeff 1 S = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) S =
      a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have h' : S - PowerSeries.C a * (PowerSeries.X * S) +
      PowerSeries.C c * (PowerSeries.X ^ 2 * S) = 1 := by
    have hpoly :
        ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 : Polynomial ℤ) :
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
  refine ⟨hc0, hc1, ?_⟩
  intro k
  have hk := congrArg (PowerSeries.coeff (k + 2)) h'
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
    and_false, ↓reduceIte] at hk
  linarith

private lemma affine_point_card_bounds {F : Type*} [Field F] [Fintype F]
    (C : WeierstrassCurve.Affine F) :
    1 ≤ Nat.card C.Point ∧ Nat.card C.Point ≤ 2 * Fintype.card F + 1 := by
  let fiber : F → Finset F := fun x => Finset.univ.filter (fun y => C.Equation x y)
  have hfib : ∀ x : F, (fiber x).card ≤ 2 := by
    intro x
    by_contra hgt
    have h3 : 2 < (fiber x).card := by omega
    obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h3
    have e1 := (C.equation_iff x y₁).mp (Finset.mem_filter.mp hy₁).2
    have e2 := (C.equation_iff x y₂).mp (Finset.mem_filter.mp hy₂).2
    have e3 := (C.equation_iff x y₃).mp (Finset.mem_filter.mp hy₃).2
    have hmul12 : (y₁ - y₂) * (y₁ + y₂ + C.a₁ * x + C.a₃) = 0 := by linear_combination e1 - e2
    have hmul13 : (y₁ - y₃) * (y₁ + y₃ + C.a₁ * x + C.a₃) = 0 := by linear_combination e1 - e3
    have hsum12 : y₁ + y₂ + C.a₁ * x + C.a₃ = 0 :=
      (mul_eq_zero.mp hmul12).resolve_left (sub_ne_zero.mpr h12)
    have hsum13 : y₁ + y₃ + C.a₁ * x + C.a₃ = 0 :=
      (mul_eq_zero.mp hmul13).resolve_left (sub_ne_zero.mpr h13)
    exact h23 (by linear_combination hsum12 - hsum13)
  let emb : C.Point → Option (Σ x : F, {y : F // y ∈ fiber x}) := fun P =>
    match P with
    | .zero => none
    | .some (x := x) (y := y) h => some ⟨x, ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩⟩⟩
  have hinj : Function.Injective emb := by
    intro P Q hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some h => simp [emb] at hPQ
    | some hP =>
      cases Q with
      | zero => simp [emb] at hPQ
      | some hQ =>
        simp only [emb, Option.some.injEq, Sigma.mk.injEq] at hPQ
        rcases hPQ with ⟨rfl, hy⟩
        have hy' : _ = _ := congrArg Subtype.val (eq_of_heq hy)
        subst hy'
        rfl
  have hfin : Finite C.Point := Finite.of_injective emb hinj
  have hpos : 1 ≤ Nat.card C.Point := by
    have : 0 < Nat.card C.Point := Nat.card_pos_iff.mpr ⟨⟨WeierstrassCurve.Affine.Point.zero⟩, hfin⟩
    omega
  have hle : Nat.card C.Point ≤ Nat.card (Option (Σ x : F, {y : F // y ∈ fiber x})) :=
    Nat.card_le_card_of_injective emb hinj
  have hopt : Nat.card (Option (Σ x : F, {y : F // y ∈ fiber x})) =
      1 + ∑ x : F, (fiber x).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
    simp only [Fintype.card_coe]
    omega
  have hsum : ∑ x : F, (fiber x).card ≤ 2 * Fintype.card F := by
    calc ∑ x : F, (fiber x).card
        ≤ ∑ _x : F, 2 := Finset.sum_le_sum (fun x _ => hfib x)
      _ = 2 * Fintype.card F := by simp [mul_comm]
  exact ⟨hpos, by omega⟩

private lemma quadratic_recurrence_bound {p : ℕ} {a c : ℤ} {S : PowerSeries ℤ}
    (ha : a.natAbs ≤ p) (hc : c.natAbs ≤ p)
    (h0 : PowerSeries.coeff 0 S = 1)
    (h1 : PowerSeries.coeff 1 S = a)
    (hrec : ∀ k : ℕ, PowerSeries.coeff (k + 2) S =
      a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S) :
    ∀ m : ℕ, (PowerSeries.coeff m S).natAbs ≤ (p + 1) ^ m := by
  have hpair : ∀ m : ℕ,
      (PowerSeries.coeff m S).natAbs ≤ (p + 1) ^ m ∧
      (PowerSeries.coeff (m + 1) S).natAbs ≤ (p + 1) ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by rw [h0]; simp, ?_⟩
      rw [h1, pow_one]
      omega
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec k]
      have hsub : (a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S).natAbs ≤
          a.natAbs * (PowerSeries.coeff (k + 1) S).natAbs +
            c.natAbs * (PowerSeries.coeff k S).natAbs := by
        calc (a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S).natAbs
            ≤ (a * PowerSeries.coeff (k + 1) S).natAbs + (c * PowerSeries.coeff k S).natAbs :=
              Int.natAbs_sub_le _ _
          _ = a.natAbs * (PowerSeries.coeff (k + 1) S).natAbs +
              c.natAbs * (PowerSeries.coeff k S).natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_mul]
      have hm1 : a.natAbs * (PowerSeries.coeff (k + 1) S).natAbs ≤ p * (p + 1) ^ (k + 1) :=
        Nat.mul_le_mul ha ih.2
      have hm2 : c.natAbs * (PowerSeries.coeff k S).natAbs ≤ p * (p + 1) ^ k :=
        Nat.mul_le_mul hc ih.1
      have hcalc : p * (p + 1) ^ (k + 1) + p * (p + 1) ^ k ≤ (p + 1) ^ (k + 2) := by
        have h1' : (p + 1) ^ (k + 1) = (p + 1) * (p + 1) ^ k := by rw [pow_succ']
        have h2' : (p + 1) ^ (k + 2) = (p + 1) * (p + 1) * (p + 1) ^ k := by
          rw [pow_succ', pow_succ', mul_assoc]
        rw [h1', h2']
        nlinarith [Nat.zero_le ((p + 1) ^ k)]
      exact (hsub.trans (Nat.add_le_add hm1 hm2)).trans hcalc
  exact fun m => (hpair m).1

private lemma LFunction_prime_pow_bound (W : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (W.LFunction (p ^ m)).natAbs ≤ (p + 1) ^ m := by
  let v₀ : HQ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
  have hqv0_prime : (Rat.HeightOneSpectrum.primesEquiv v₀ : ℕ) = p :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩)
  have hqv0 : Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ)) = p := by
    rw [residueField_card_eq v₀, hqv0_prime]
  let R := v₀.adicCompletionIntegers ℚ
  let Wv := W.baseChange (v₀.adicCompletion ℚ)
  let S := WeierstrassCurve.localPowerSeries R Wv
  have hL : W.LFunction (p ^ m) = PowerSeries.coeff m S := LFunction_apply_prime_pow W hp m
  rw [hL]
  have hmul := localPowerSeries_mul_cancel (R := R) Wv
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hgood : (Wv.minimal R).HasGoodReduction R
  · have hpoly : WeierstrassCurve.localPolynomial R Wv =
        1 - Polynomial.C ((p : ℤ) + 1 -
          (Nat.card (WeierstrassCurve.reduction R (Wv.minimal R)).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
      unfold WeierstrassCurve.localPolynomial
      rw [if_pos hgood, hqv0]
    rw [hpoly] at hmul
    obtain ⟨h0, h1, hrec⟩ := quadratic_inv_recurrence _ (p : ℤ) S hmul
    have hfinF : Finite (IsLocalRing.ResidueField R) :=
      Nat.finite_of_card_ne_zero (by rw [hqv0]; exact hp.ne_zero)
    let : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hcardF : Fintype.card (IsLocalRing.ResidueField R) = p := by
      rw [← Nat.card_eq_fintype_card, hqv0]
    obtain ⟨hpt1, hpt2⟩ := affine_point_card_bounds (WeierstrassCurve.reduction R (Wv.minimal R)).toAffine
    rw [hcardF] at hpt2
    have ha : ((p : ℤ) + 1 -
        (Nat.card (WeierstrassCurve.reduction R (Wv.minimal R)).toAffine.Point : ℤ)).natAbs ≤ p := by
      omega
    exact quadratic_recurrence_bound ha (by simp) h0 h1 hrec m
  · by_cases hsplit : (Wv.minimal R).HasSplitMultiplicativeReduction R
    · have hpoly : WeierstrassCurve.localPolynomial R Wv =
          1 - Polynomial.C (1 : ℤ) * Polynomial.X + Polynomial.C (0 : ℤ) * Polynomial.X ^ 2 := by
        unfold WeierstrassCurve.localPolynomial
        rw [if_neg hgood, if_pos hsplit]
        simp
      rw [hpoly] at hmul
      obtain ⟨h0, h1, hrec⟩ := quadratic_inv_recurrence 1 0 S hmul
      exact quadratic_recurrence_bound (by omega) (by omega) h0 h1 hrec m
    · by_cases hmult : (Wv.minimal R).HasMultiplicativeReduction R
      · have hpoly : WeierstrassCurve.localPolynomial R Wv =
            1 - Polynomial.C (-1 : ℤ) * Polynomial.X + Polynomial.C (0 : ℤ) * Polynomial.X ^ 2 := by
          unfold WeierstrassCurve.localPolynomial
          rw [if_neg hgood, if_neg hsplit, if_pos hmult]
          simp [sub_eq_add_neg]
        rw [hpoly] at hmul
        obtain ⟨h0, h1, hrec⟩ := quadratic_inv_recurrence (-1) 0 S hmul
        exact quadratic_recurrence_bound (by omega) (by omega) h0 h1 hrec m
      · have hpoly : WeierstrassCurve.localPolynomial R Wv =
            1 - Polynomial.C (0 : ℤ) * Polynomial.X + Polynomial.C (0 : ℤ) * Polynomial.X ^ 2 := by
          unfold WeierstrassCurve.localPolynomial
          rw [if_neg hgood, if_neg hsplit, if_neg hmult]
          simp
        rw [hpoly] at hmul
        obtain ⟨h0, h1, hrec⟩ := quadratic_inv_recurrence 0 0 S hmul
        exact quadratic_recurrence_bound (by omega) (by omega) h0 h1 hrec m

private lemma succ_pow_four_le_pow_seven {p : ℕ} (hp : 2 ≤ p) : (p + 1) ^ 4 ≤ p ^ 7 := by
  by_cases hp2 : p = 2
  · subst hp2; norm_num
  · have hp3 : 3 ≤ p := by omega
    have h1 : p + 1 ≤ 2 * p := by omega
    have h2 : (p + 1) ^ 4 ≤ (2 * p) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : (2 * p) ^ 4 = 16 * p ^ 4 := by ring
    have h4 : 16 ≤ p ^ 3 :=
      (by norm_num : 16 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hp3 3)
    have h5 : 16 * p ^ 4 ≤ p ^ 3 * p ^ 4 := Nat.mul_le_mul_right (p ^ 4) h4
    have h6 : p ^ 3 * p ^ 4 = p ^ 7 := by ring
    omega

private lemma LFunction_natAbs_pow_four_le (W : WeierstrassCurve ℚ) (n : ℕ) :
    (W.LFunction n).natAbs ^ 4 ≤ n ^ 7 := by
  have hmul := LFunction_isMultiplicative W
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [hmul.1]
  | prime_pow p k hp _ =>
    have hb := LFunction_prime_pow_bound W hp k
    calc (W.LFunction (p ^ k)).natAbs ^ 4
        ≤ ((p + 1) ^ k) ^ 4 := Nat.pow_le_pow_left hb 4
      _ = ((p + 1) ^ 4) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (p ^ 7) ^ k := Nat.pow_le_pow_left (succ_pow_four_le_pow_seven hp.two_le) k
      _ = (p ^ k) ^ 7 := by rw [← pow_mul, mul_comm, pow_mul]
  | coprime a b _ _ hcop ha hb =>
    rw [hmul.2 hcop, Int.natAbs_mul, mul_pow, mul_pow]
    exact Nat.mul_le_mul ha hb

private lemma LSeriesSummable_three (W : WeierstrassCurve ℚ) :
    LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) 3 := by
  rw [LSeriesSummable]
  have hdom : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine Summable.of_norm_bounded hdom ?_
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hre : (3 : ℂ).re = 3 := by norm_num
    rw [hre]
    have hcoeff : ‖(W.LFunction n : ℂ)‖ ≤ (n : ℝ) ^ (7 / 4 : ℝ) := by
      have hnat : ((W.LFunction n).natAbs : ℝ) ^ 4 ≤ (n : ℝ) ^ 7 := by
        exact_mod_cast LFunction_natAbs_pow_four_le W n
      have hnorm_eq : ‖(W.LFunction n : ℂ)‖ = ((W.LFunction n).natAbs : ℝ) := by
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hnorm_eq]
      have hpow4 : ((W.LFunction n).natAbs : ℝ) ^ (4 : ℕ) ≤ ((n : ℝ) ^ (7 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (7 / 4 : ℝ)) 4, ← Real.rpow_mul hn_pos.le,
          show (7 / 4 : ℝ) * (4 : ℕ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
        exact hnat
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.rpow_nonneg hn_pos.le _) hpow4
    calc ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ (3 : ℝ)
        ≤ (n : ℝ) ^ (7 / 4 : ℝ) / (n : ℝ) ^ (3 : ℝ) :=
          div_le_div_of_nonneg_right hcoeff (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((7 / 4 : ℝ) - 3) := (Real.rpow_sub hn_pos _ _).symm
      _ = (n : ℝ) ^ (-(5 / 4 : ℝ)) := by norm_num
      _ = ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := Real.rpow_neg hn_pos.le _

end WeakBsdLSeriesSummableThree

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H1_R1.H2 := by
  intro A B _ _ _
  exact WeakBsdLSeriesSummableThree.LSeriesSummable_three _
