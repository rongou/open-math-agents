import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2.R1.H1`

Establishes `Summable (fun n : ℕ ↦ ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 3)` for every elliptic curve
`E` over any number field `K`, without requiring Hasse's bound.

At each height-one prime `v` of `𝓞 K`, the residue field of `v.adicCompletionIntegers K` is
isomorphic to `𝓞 K ⧸ v.asIdeal`, so its cardinality equals `q_v = v.asIdeal.absNorm ≥ 2`.
Over any finite field `F` of size `q`, each affine `x`-coordinate yields at most two solutions `y`
to a Weierstrass equation, giving `1 ≤ #E(F) ≤ 2q + 1` and hence `|a_v| ≤ q_v` at good reduction
(and `|a_v| ≤ 1` at bad reduction). The local quadratic recurrence yields
`|(localEulerFactor v) (q_v^m)| ≤ (q_v + 1)^m`, so every finite partial Euler product satisfies
`∑_{1 ≤ n ≤ M} |(∏_{v ∈ S} f_v) n| / n^3 ≤ ∏_{v ∈ S} (1 - (q_v + 1) / q_v^3)⁻¹ ≤ exp (∑' v, 3 / q_v^2)`.
Convergence of `∑' v, 1 / q_v^2` follows from the pole of the Dedekind zeta function at `s = 1`,
and Euler-product stabilization transfers the uniform partial-sum bound to `E.LFunction`.
-/

namespace WeakBsdNumberFieldSummableThree

open Filter NumberField IsDedekindDomain
open scoped Classical Topology

private lemma comap_maximalIdeal_adicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext a
  rw [Ideal.mem_comap]
  refine (Valuation.mem_maximalIdeal_iff
    (v := (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))))).trans ?_
  change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a)) < 1 ↔ a ∈ v.asIdeal
  rw [show Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a)) =
      v.valuation K (algebraMap (𝓞 K) K a) from v.valuedAdicCompletion_eq_valuation' _,
    v.valuation_of_algebraMap, v.intValuation_lt_one_iff_mem]

private lemma exists_valued_sub_lt_one {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletionIntegers K) :
    ∃ a : 𝓞 K, Valued.v ((x : v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) a) < 1 := by
  have hball : {y : v.adicCompletion K | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨_, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (v.denseRange_algebraMap (K := K) _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  have hz1 : v.valuation K z ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation' z]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v ((algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)) +
            (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap (𝓞 K) (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap (𝓞 K) K a)) =
        v.valuation K (z - algebraMap (𝓞 K) K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z) +
          (algebraMap K (v.adicCompletion K) z - algebraMap (𝓞 K) (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

private noncomputable def residueFieldEquiv {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
    (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := exists_valued_sub_lt_one v x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine Ideal.Quotient.eq.mpr ?_
    refine (Valuation.mem_maximalIdeal_iff
      (v := (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))))).mpr ?_
    change Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a - (x : v.adicCompletion K)) < 1
    rwa [Valuation.map_sub_swap]

private lemma residueField_card_eq_absNorm {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm :=
  Nat.card_congr (residueFieldEquiv v).symm.toEquiv

private lemma two_le_absNorm {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ v.asIdeal.absNorm := by
  have hlt : 1 < v.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v
  omega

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
    have : 0 < Nat.card C.Point :=
      Nat.card_pos_iff.mpr ⟨⟨WeierstrassCurve.Affine.Point.zero⟩, hfin⟩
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

private lemma quadratic_recurrence_bound {q : ℕ} {a c : ℤ} {S : PowerSeries ℤ}
    (ha : a.natAbs ≤ q) (hc : c.natAbs ≤ q)
    (h0 : PowerSeries.coeff 0 S = 1)
    (h1 : PowerSeries.coeff 1 S = a)
    (hrec : ∀ k : ℕ, PowerSeries.coeff (k + 2) S =
      a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S) :
    ∀ m : ℕ, (PowerSeries.coeff m S).natAbs ≤ (q + 1) ^ m := by
  have hpair : ∀ m : ℕ,
      (PowerSeries.coeff m S).natAbs ≤ (q + 1) ^ m ∧
      (PowerSeries.coeff (m + 1) S).natAbs ≤ (q + 1) ^ (m + 1) := by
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
      have hm1 : a.natAbs * (PowerSeries.coeff (k + 1) S).natAbs ≤ q * (q + 1) ^ (k + 1) :=
        Nat.mul_le_mul ha ih.2
      have hm2 : c.natAbs * (PowerSeries.coeff k S).natAbs ≤ q * (q + 1) ^ k :=
        Nat.mul_le_mul hc ih.1
      have hcalc : q * (q + 1) ^ (k + 1) + q * (q + 1) ^ k ≤ (q + 1) ^ (k + 2) := by
        have h1' : (q + 1) ^ (k + 1) = (q + 1) * (q + 1) ^ k := by rw [pow_succ']
        have h2' : (q + 1) ^ (k + 2) = (q + 1) * (q + 1) * (q + 1) ^ k := by
          rw [pow_succ', pow_succ', mul_assoc]
        rw [h1', h2']
        nlinarith [Nat.zero_le ((q + 1) ^ k)]
      exact (hsub.trans (Nat.add_le_add hm1 hm2)).trans hcalc
  exact fun m => (hpair m).1

private lemma localPowerSeries_coeff_bound {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    (PowerSeries.coeff m (WeierstrassCurve.localPowerSeries (v.adicCompletionIntegers K)
      (W.baseChange (v.adicCompletion K)))).natAbs ≤ (v.asIdeal.absNorm + 1) ^ m := by
  let R := v.adicCompletionIntegers K
  let Wv := W.baseChange (v.adicCompletion K)
  let S := WeierstrassCurve.localPowerSeries R Wv
  let q := v.asIdeal.absNorm
  have hqv : Nat.card (IsLocalRing.ResidueField R) = q := residueField_card_eq_absNorm v
  have hq2 : 2 ≤ q := two_le_absNorm v
  have hmul := localPowerSeries_mul_cancel (R := R) Wv
  by_cases hgood : (Wv.minimal R).HasGoodReduction R
  · have hpoly : WeierstrassCurve.localPolynomial R Wv =
        1 - Polynomial.C ((q : ℤ) + 1 -
          (Nat.card (WeierstrassCurve.reduction R (Wv.minimal R)).toAffine.Point : ℤ)) *
          Polynomial.X +
        Polynomial.C (q : ℤ) * Polynomial.X ^ 2 := by
      unfold WeierstrassCurve.localPolynomial
      rw [if_pos hgood, hqv]
    rw [hpoly] at hmul
    obtain ⟨h0, h1, hrec⟩ := quadratic_inv_recurrence _ (q : ℤ) S hmul
    have hfinF : Finite (IsLocalRing.ResidueField R) :=
      Nat.finite_of_card_ne_zero (by rw [hqv]; omega)
    let : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hcardF : Fintype.card (IsLocalRing.ResidueField R) = q := by
      rw [← Nat.card_eq_fintype_card, hqv]
    obtain ⟨hpt1, hpt2⟩ :=
      affine_point_card_bounds (WeierstrassCurve.reduction R (Wv.minimal R)).toAffine
    rw [hcardF] at hpt2
    have ha : ((q : ℤ) + 1 -
        (Nat.card (WeierstrassCurve.reduction R (Wv.minimal R)).toAffine.Point : ℤ)).natAbs ≤ q := by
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

private lemma local_factor_sum_le {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (M : ℕ) :
    let f := WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers K)
      (W.baseChange (v.adicCompletion K))
    let q : ℝ := (v.asIdeal.absNorm : ℝ)
    ∑ a ∈ Finset.Icc 1 M, ((f a).natAbs : ℝ) / (a : ℝ) ^ 3 ≤ (1 - (q + 1) / q ^ 3)⁻¹ := by
  intro f q
  let qn := v.asIdeal.absNorm
  have hq2 : 2 ≤ qn := two_le_absNorm v
  have hq1 : 1 < qn := by omega
  have hq_pos : (0 : ℝ) < q := by positivity
  let r : ℝ := (q + 1) / q ^ 3
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_le : r ≤ 3 / 8 := by
    have hq2r : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq2
    rw [show r = (q + 1) / q ^ 3 from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (q - 2)]
  have hr_lt : r < 1 := by linarith
  let g : ℕ → ℝ := fun a => ((f a).natAbs : ℝ) / (a : ℝ) ^ 3
  have hg_nonneg : ∀ a, 0 ≤ g a := fun a => by dsimp [g]; positivity
  have hsupport : ∀ a ∈ Finset.Icc 1 M, g a ≠ 0 → a ∈ (Finset.range (M + 1)).image (qn ^ ·) := by
    intro a ha hga
    have hfa : f a ≠ 0 := by
      intro h0; apply hga; simp [g, h0]
    have hpow : ∃ m : ℕ, qn ^ m = a := by
      by_contra hno
      push Not at hno
      apply hfa
      unfold f WeierstrassCurve.localEulerFactor
      rw [residueField_card_eq_absNorm v, ArithmeticFunction.ofPowerSeries_apply hq1]
      exact Function.extend_apply' _ _ _ (fun ⟨m, hm⟩ => hno m hm)
    obtain ⟨m, hm⟩ := hpow
    refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, hm⟩
    have haM : a ≤ M := (Finset.mem_Icc.mp ha).2
    have hmlt : m < 2 ^ m := Nat.lt_two_pow_self
    have h2q : 2 ^ m ≤ qn ^ m := Nat.pow_le_pow_left hq2 m
    omega
  have hle1 : ∑ a ∈ Finset.Icc 1 M, g a ≤ ∑ a ∈ (Finset.range (M + 1)).image (qn ^ ·), g a := by
    calc ∑ a ∈ Finset.Icc 1 M, g a
        = ∑ a ∈ (Finset.Icc 1 M).filter (fun a => g a ≠ 0), g a := by
          rw [Finset.sum_filter_ne_zero]
      _ ≤ ∑ a ∈ (Finset.range (M + 1)).image (qn ^ ·), g a :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha => hsupport a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
            (fun a _ _ => hg_nonneg a)
  have hinj : Function.Injective (qn ^ ·) := Nat.pow_right_injective hq1
  rw [Finset.sum_image (fun x _ y _ h => hinj h)] at hle1
  have hterm : ∀ m : ℕ, g (qn ^ m) ≤ r ^ m := by
    intro m
    dsimp [g, r]
    have hval : f (qn ^ m) = PowerSeries.coeff m (WeierstrassCurve.localPowerSeries
        (v.adicCompletionIntegers K) (W.baseChange (v.adicCompletion K))) := by
      unfold f WeierstrassCurve.localEulerFactor
      rw [residueField_card_eq_absNorm v]
      exact ArithmeticFunction.ofPowerSeries_apply_pow hq1 _ m
    rw [hval]
    have hcb : ((PowerSeries.coeff m (WeierstrassCurve.localPowerSeries
        (v.adicCompletionIntegers K) (W.baseChange (v.adicCompletion K)))).natAbs : ℝ) ≤
        (q + 1) ^ m := by
      dsimp [q]
      exact_mod_cast localPowerSeries_coeff_bound W v m
    have hden : ((qn ^ m : ℕ) : ℝ) ^ 3 = (q ^ 3) ^ m := by
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
    rw [hden, div_pow]
    exact div_le_div_of_nonneg_right hcb (by positivity)
  have hle2 : ∑ m ∈ Finset.range (M + 1), g (qn ^ m) ≤ ∑ m ∈ Finset.range (M + 1), r ^ m :=
    Finset.sum_le_sum (fun m _ => hterm m)
  have hgeom : ∑ m ∈ Finset.range (M + 1), r ^ m ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr_lt.ne]
    have h1 : (r ^ (M + 1) - 1) / (r - 1) = (1 - r ^ (M + 1)) / (1 - r) := by
      have hne1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt.ne
      have hne2 : 1 - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
      field_simp [hne1, hne2]
      ring
    rw [h1, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nonneg (M + 1)])
      (sub_pos.mpr hr_lt).le
  exact (hle1.trans hle2).trans hgeom

private lemma finset_prod_sum_le {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) (M : ℕ) :
    let f : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v =>
      WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers K)
        (W.baseChange (v.adicCompletion K))
    ∑ n ∈ Finset.Icc 1 M, (((∏ v ∈ S, f v) n).natAbs : ℝ) / (n : ℝ) ^ 3 ≤
      ∏ v ∈ S, (1 - ((v.asIdeal.absNorm : ℝ) + 1) / (v.asIdeal.absNorm : ℝ) ^ 3)⁻¹ := by
  intro f
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    by_cases hM : 1 ≤ M
    · have h1 : (1 : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
      have hsum : ∑ n ∈ Finset.Icc 1 M, (((1 : ArithmeticFunction ℤ) n).natAbs : ℝ) / (n : ℝ) ^ 3 =
          1 := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro n _ hn1
          simp [ArithmeticFunction.one_apply_ne hn1]
        · intro h; exact absurd h1 h
      rw [hsum]
    · have hemp : Finset.Icc 1 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      norm_num
  | @insert v T hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv]
    set P := ∏ w ∈ T, f w
    have hterm : ∀ n ∈ Finset.Icc 1 M,
        (((f v * P) n).natAbs : ℝ) / (n : ℝ) ^ 3 ≤
          ∑ x ∈ n.divisorsAntidiagonal,
            (((f v x.1).natAbs : ℝ) / (x.1 : ℝ) ^ 3) * (((P x.2).natAbs : ℝ) / (x.2 : ℝ) ^ 3) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have := (Finset.mem_Icc.mp hn).1
        exact_mod_cast (by omega : 0 < n)
      rw [ArithmeticFunction.mul_apply]
      have habs : ((∑ x ∈ n.divisorsAntidiagonal, f v x.1 * P x.2).natAbs : ℝ) ≤
          ∑ x ∈ n.divisorsAntidiagonal, ((f v x.1).natAbs : ℝ) * ((P x.2).natAbs : ℝ) := by
        have hcast : (((∑ x ∈ n.divisorsAntidiagonal, f v x.1 * P x.2 : ℤ) : ℝ)) =
            ∑ x ∈ n.divisorsAntidiagonal, (f v x.1 : ℝ) * (P x.2 : ℝ) := by
          push_cast; rfl
        calc ((∑ x ∈ n.divisorsAntidiagonal, f v x.1 * P x.2).natAbs : ℝ)
            = |(∑ x ∈ n.divisorsAntidiagonal, (f v x.1 : ℝ) * (P x.2 : ℝ))| := by
              rw [← hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          _ ≤ ∑ x ∈ n.divisorsAntidiagonal, |(f v x.1 : ℝ) * (P x.2 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x ∈ n.divisorsAntidiagonal, ((f v x.1).natAbs : ℝ) * ((P x.2).natAbs : ℝ) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [abs_mul, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
              norm_cast
      calc (((∑ x ∈ n.divisorsAntidiagonal, f v x.1 * P x.2).natAbs : ℝ)) / (n : ℝ) ^ 3
          ≤ (∑ x ∈ n.divisorsAntidiagonal, ((f v x.1).natAbs : ℝ) * ((P x.2).natAbs : ℝ)) /
              (n : ℝ) ^ 3 := div_le_div_of_nonneg_right habs (by positivity)
        _ = ∑ x ∈ n.divisorsAntidiagonal,
              (((f v x.1).natAbs : ℝ) * ((P x.2).natAbs : ℝ)) / (n : ℝ) ^ 3 := Finset.sum_div _ _ _
        _ = ∑ x ∈ n.divisorsAntidiagonal,
              (((f v x.1).natAbs : ℝ) / (x.1 : ℝ) ^ 3) * (((P x.2).natAbs : ℝ) / (x.2 : ℝ) ^ 3) := by
            apply Finset.sum_congr rfl
            intro x hx
            have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
            have hmulr : (n : ℝ) ^ 3 = (x.1 : ℝ) ^ 3 * (x.2 : ℝ) ^ 3 := by
              rw [← hmul]; push_cast; ring
            rw [hmulr, div_mul_div_comm]
    let φ : ℕ × ℕ → ℝ := fun x =>
      (((f v x.1).natAbs : ℝ) / (x.1 : ℝ) ^ 3) * (((P x.2).natAbs : ℝ) / (x.2 : ℝ) ^ 3)
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) Nat.divisorsAntidiagonal := by
      intro n₁ _ n₂ _ hne
      change Disjoint n₁.divisorsAntidiagonal n₂.divisorsAntidiagonal
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Nat.mem_divisorsAntidiagonal.mp hx1).1.symm.trans
        (Nat.mem_divisorsAntidiagonal.mp hx2).1)
    have hsub : (Finset.Icc 1 M).biUnion Nat.divisorsAntidiagonal ⊆
        Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
      intro x hx
      obtain ⟨n, hn, hxn⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hxn
      have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
      have h1pos : 1 ≤ x.1 := Nat.pos_of_ne_zero (fun h => hn0 (by rw [← hmul, h, zero_mul]))
      have h2pos : 1 ≤ x.2 := Nat.pos_of_ne_zero (fun h => hn0 (by rw [← hmul, h, mul_zero]))
      have h1le : x.1 ≤ M := by nlinarith
      have h2le : x.2 ≤ M := by nlinarith
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1pos, h1le⟩, Finset.mem_Icc.mpr ⟨h2pos, h2le⟩⟩
    have hsum1 : ∑ n ∈ Finset.Icc 1 M, (((f v * P) n).natAbs : ℝ) / (n : ℝ) ^ 3 ≤
        (∑ a ∈ Finset.Icc 1 M, ((f v a).natAbs : ℝ) / (a : ℝ) ^ 3) *
        (∑ b ∈ Finset.Icc 1 M, ((P b).natAbs : ℝ) / (b : ℝ) ^ 3) := by
      calc ∑ n ∈ Finset.Icc 1 M, (((f v * P) n).natAbs : ℝ) / (n : ℝ) ^ 3
          ≤ ∑ n ∈ Finset.Icc 1 M, ∑ x ∈ n.divisorsAntidiagonal, φ x := Finset.sum_le_sum hterm
        _ = ∑ x ∈ (Finset.Icc 1 M).biUnion Nat.divisorsAntidiagonal, φ x :=
            (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ x ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, φ x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by dsimp [φ]; positivity)
        _ = (∑ a ∈ Finset.Icc 1 M, ((f v a).natAbs : ℝ) / (a : ℝ) ^ 3) *
            (∑ b ∈ Finset.Icc 1 M, ((P b).natAbs : ℝ) / (b : ℝ) ^ 3) := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
    have hfv := local_factor_sum_le W v M
    exact hsum1.trans (mul_le_mul hfv ih
      (Finset.sum_nonneg (fun _ _ => by positivity))
      (inv_nonneg.mpr (by
        have hq2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by exact_mod_cast two_le_absNorm v
        have hqpos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) ^ 3 := by positivity
        rw [sub_nonneg, div_le_one hqpos]
        nlinarith [sq_nonneg ((v.asIdeal.absNorm : ℝ) - 2)])))

private lemma prime_norm_sq_summable (K : Type*) [Field K] [NumberField K] :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ 2)⁻¹) := by
  let A (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
  have hne : ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * dedekindZeta K x ≠ 0 :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  obtain ⟨x, hx, hx2⟩ :=
    (hne.and ((eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds)).exists
  have hxS : LSeriesSummable A x := by
    by_contra h
    exact hx (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable A x h))
  have h2S : LSeriesSummable A 2 := hxS.of_re_le_re (by simpa using hx2.le)
  have hnorm := summable_norm_iff.mpr h2S
  let F : Ideal (𝓞 K) → ℝ := fun I => ((I.absNorm : ℝ) ^ 2)⁻¹
  have hI : Summable F := by
    apply (summable_partition (f := F) (s := fun n : ℕ ↦ {I : Ideal (𝓞 K) | I.absNorm = n})
      (fun I ↦ by dsimp [F]; positivity)
      (fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩)).mpr
    have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) // I.absNorm = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    constructor
    · intro n
      let _ := @Fintype.ofFinite _ (hfin n)
      change Summable (fun i : {I : Ideal (𝓞 K) // I.absNorm = n} ↦ F i.val)
      exact (hasSum_fintype _).summable
    · apply hnorm.congr
      intro n
      let _ := @Fintype.ofFinite _ (hfin n)
      change ‖LSeries.term A (2 : ℂ) n‖ = ∑' (i : {I : Ideal (𝓞 K) // I.absNorm = n}), F i.val
      rw [LSeries.norm_term_eq]
      have he (i : {I : Ideal (𝓞 K) // I.absNorm = n}) : F i.val = ((n : ℝ) ^ 2)⁻¹ :=
        congrArg (fun a : ℕ ↦ ((a : ℝ) ^ 2)⁻¹) i.property
      simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases h : n = 0
      · simp [h]
      · simp [h, A, div_eq_mul_inv]
  exact hI.comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext h)

private lemma euler_product_cofinite_one {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (n : ℕ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers K)
        (W.baseChange (v.adicCompletion K)) n = (1 : ArithmeticFunction ℤ) n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · filter_upwards with v
    simp
  rcases eq_or_ne n 1 with rfl | hn1
  · filter_upwards with v
    simp [localEulerFactor_apply_one]
  rw [Filter.eventually_cofinite]
  have hfin : {v : HeightOneSpectrum (𝓞 K) | v.asIdeal.absNorm ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le n).preimage (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)
  refine hfin.subset ?_
  intro v hv
  change WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers K)
    (W.baseChange (v.adicCompletion K)) n ≠ (1 : ArithmeticFunction ℤ) n at hv
  rw [ArithmeticFunction.one_apply_ne hn1] at hv
  by_contra hgt
  simp only [Set.mem_ofPred_eq, not_le] at hgt
  apply hv
  unfold WeierstrassCurve.localEulerFactor
  have hq1 : 1 < v.asIdeal.absNorm := by have := two_le_absNorm v; omega
  rw [residueField_card_eq_absNorm v, ArithmeticFunction.ofPowerSeries_apply hq1]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨m, hm⟩
  cases m with
  | zero => exact hn1 (by simpa using hm.symm)
  | succ m' =>
    have hle : v.asIdeal.absNorm ≤ v.asIdeal.absNorm ^ (m' + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero m') _
    omega

private theorem summable_three {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) :
    Summable (fun n : ℕ ↦ ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3) := by
  let f : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v =>
    WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers K)
      (W.baseChange (v.adicCompletion K))
  have hsq : Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ 3 * ((v.asIdeal.absNorm : ℝ) ^ 2)⁻¹) :=
    (prime_norm_sq_summable K).mul_left 3
  let C : ℝ := Real.exp (∑' v : HeightOneSpectrum (𝓞 K), 3 * ((v.asIdeal.absNorm : ℝ) ^ 2)⁻¹)
  refine summable_of_sum_range_le (c := C) (fun n => by positivity) ?_
  intro M
  have hev : ∀ n ∈ Finset.Icc 1 M, ∃ S₀ : Finset (HeightOneSpectrum (𝓞 K)),
      ∀ S, S₀ ⊆ S → (∏ v ∈ S, f v) n = W.LFunction n := by
    intro n _
    have h := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f (euler_product_cofinite_one W) n
    rwa [Filter.eventually_atTop] at h
  choose S₀ hS₀ using hev
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    (Finset.Icc 1 M).attach.biUnion (fun x => S₀ x.1 x.2)
  have hS_eq : ∀ n ∈ Finset.Icc 1 M, W.LFunction n = (∏ v ∈ S, f v) n := by
    intro n hn
    exact (hS₀ n hn S (Finset.subset_biUnion_of_mem (fun x : {n // n ∈ Finset.Icc 1 M} => S₀ x.1 x.2)
      (Finset.mem_attach _ ⟨n, hn⟩))).symm
  have hrange_le : ∑ n ∈ Finset.range M, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 ≤
      ∑ n ∈ Finset.Icc 1 M, ((W.LFunction n).natAbs : ℝ) / (n : ℝ) ^ 3 := by
    have hnorm_eq : ∀ n : ℕ, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 =
        ((W.LFunction n).natAbs : ℝ) / (n : ℝ) ^ 3 := by
      intro n
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simp_rw [hnorm_eq]
    calc ∑ n ∈ Finset.range M, ((W.LFunction n).natAbs : ℝ) / (n : ℝ) ^ 3
        = ∑ n ∈ (Finset.range M).erase 0, ((W.LFunction n).natAbs : ℝ) / (n : ℝ) ^ 3 := by
          by_cases h0 : (0 : ℕ) ∈ Finset.range M
          · rw [← Finset.add_sum_erase _ _ h0]; simp
          · rw [Finset.erase_eq_of_notMem h0]
      _ ≤ ∑ n ∈ Finset.Icc 1 M, ((W.LFunction n).natAbs : ℝ) / (n : ℝ) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => by
              rw [Finset.mem_erase, Finset.mem_range] at hn
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ => by positivity)
  have hprod_le : ∏ v ∈ S, (1 - ((v.asIdeal.absNorm : ℝ) + 1) / (v.asIdeal.absNorm : ℝ) ^ 3)⁻¹ ≤
      C := by
    have hfactor : ∀ v : HeightOneSpectrum (𝓞 K),
        (1 - ((v.asIdeal.absNorm : ℝ) + 1) / (v.asIdeal.absNorm : ℝ) ^ 3)⁻¹ ≤
          Real.exp (3 * ((v.asIdeal.absNorm : ℝ) ^ 2)⁻¹) := by
      intro v
      let q : ℝ := (v.asIdeal.absNorm : ℝ)
      have hq2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast two_le_absNorm v
      let r : ℝ := (q + 1) / q ^ 3
      have hr0 : 0 ≤ r := by positivity
      have hr_half : r ≤ 1 / 2 := by
        rw [show r = (q + 1) / q ^ 3 from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg (q - 2)]
      have hinv : (1 - r)⁻¹ ≤ 1 + 2 * r := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        nlinarith
      have hr_bound : 2 * r ≤ 3 * (q ^ 2)⁻¹ := by
        rw [show r = (q + 1) / q ^ 3 from rfl, inv_eq_one_div]
        have hqpos : 0 < q ^ 3 := by positivity
        rw [mul_div_assoc', mul_one_div, div_le_div_iff₀ hqpos (by positivity)]
        nlinarith
      calc (1 - r)⁻¹
          ≤ 1 + 2 * r := hinv
        _ ≤ 1 + 3 * (q ^ 2)⁻¹ := by linarith
        _ = 3 * (q ^ 2)⁻¹ + 1 := by ring
        _ ≤ Real.exp (3 * (q ^ 2)⁻¹) := Real.add_one_le_exp _
    have hnonneg : ∀ v ∈ S,
        0 ≤ (1 - ((v.asIdeal.absNorm : ℝ) + 1) / (v.asIdeal.absNorm : ℝ) ^ 3)⁻¹ := by
      intro v _
      have hq2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by exact_mod_cast two_le_absNorm v
      have hqpos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) ^ 3 := by positivity
      rw [inv_nonneg, sub_nonneg, div_le_one hqpos]
      nlinarith [sq_nonneg ((v.asIdeal.absNorm : ℝ) - 2)]
    calc ∏ v ∈ S, (1 - ((v.asIdeal.absNorm : ℝ) + 1) / (v.asIdeal.absNorm : ℝ) ^ 3)⁻¹
        ≤ ∏ v ∈ S, Real.exp (3 * ((v.asIdeal.absNorm : ℝ) ^ 2)⁻¹) :=
          Finset.prod_le_prod hnonneg (fun v _ => hfactor v)
      _ = Real.exp (∑ v ∈ S, 3 * ((v.asIdeal.absNorm : ℝ) ^ 2)⁻¹) := (Real.exp_sum _ _).symm
      _ ≤ C := Real.exp_le_exp.mpr
          (hsq.sum_le_tsum S (fun _ _ => by positivity))
  calc ∑ n ∈ Finset.range M, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3
      ≤ ∑ n ∈ Finset.Icc 1 M, ((W.LFunction n).natAbs : ℝ) / (n : ℝ) ^ 3 := hrange_le
    _ = ∑ n ∈ Finset.Icc 1 M, (((∏ v ∈ S, f v) n).natAbs : ℝ) / (n : ℝ) ^ 3 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hS_eq n hn]
    _ ≤ ∏ v ∈ S, (1 - ((v.asIdeal.absNorm : ℝ) + 1) / (v.asIdeal.absNorm : ℝ) ^ 3)⁻¹ :=
        finset_prod_sum_le W S M
    _ ≤ C := hprod_le

end WeakBsdNumberFieldSummableThree

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro K _ _ _ E _
  exact WeakBsdNumberFieldSummableThree.summable_three E
