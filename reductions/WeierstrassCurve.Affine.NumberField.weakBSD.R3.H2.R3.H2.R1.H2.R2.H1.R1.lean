import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R2
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Real.Sqrt

/-! Local bounds and polynomial identities for the quadratic descent Euler product. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R2_H1_R1

open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R2
open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain ArithmeticFunction Filter
open scoped Classical WeierstrassCurve.Affine

private lemma summable_zeta_pow (D : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (((zeta ^ D : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) : ℕ → ℂ) s := by
  induction D with
  | zero =>
    have h : LSeriesSummable (↑(1 : ArithmeticFunction ℂ)) s := by
      apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
      intro n hn
      by_cases h1 : n = 1
      · simp [h1]
      · simp [ArithmeticFunction.one_apply_ne h1]
    simpa using h
  | succ D ih =>
    rw [pow_succ, natCoe_mul]
    exact LSeriesSummable_mul ih (LSeriesSummable_zeta_iff.mpr hs)

/-- A bound by a fixed ordered divisor count times the square root, at all prime powers,
gives absolute convergence of a multiplicative Dirichlet series to the right of 3/2. -/
theorem abscissa_le (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) (D : ℕ)
    (hprime : ∀ (p k : ℕ), p.Prime →
      ‖f (p ^ k)‖ ≤ ((zeta ^ D) (p ^ k) : ℝ) * Real.sqrt (p ^ k : ℕ)) :
    LSeries.abscissaOfAbsConv f ≤ ((3 / 2 : ℝ) : EReal) := by
  have hz : IsMultiplicative (zeta ^ D) := isMultiplicative_zeta.pow
  have hbound (n : ℕ) : ‖f n‖ ≤ ((zeta ^ D) n : ℝ) * Real.sqrt n := by
    induction n using Nat.recOnPrimeCoprime with
    | zero => simp
    | prime_pow p k hp => exact hprime p k hp
    | coprime a b ha hb hab hA hB =>
      rw [hf.2 hab, hz.2 hab, norm_mul, Nat.cast_mul, Nat.cast_mul,
        Real.sqrt_mul (Nat.cast_nonneg a)]
      have h := mul_le_mul hA hB (norm_nonneg _) (by positivity)
      exact h.trans_eq (by ring)
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs ↦ ?_
  have hshift : 1 < ((s - 1 / 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  have hsum := summable_norm_iff.mpr (summable_zeta_pow D hshift)
  apply Summable.of_norm
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  simp only [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · simp [hn]
  rw [if_neg hn, if_neg hn, Complex.ofReal_re, Complex.ofReal_re,
    natCoe_apply, Complex.norm_natCast]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  calc
    _ ≤ ((zeta ^ D) n : ℝ) * Real.sqrt n / (n : ℝ) ^ s :=
      div_le_div_of_nonneg_right (hbound n) (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hn']
      conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg hn'.le]
      apply congrArg (((zeta ^ D) n : ℝ) * ·)
      apply congrArg ((n : ℝ) ^ ·)
      ring

/-- The height-one places above a fixed rational prime form a finite set. -/
theorem finite_places_above {K : Type*} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.Finite := by
  refine ((Ring.HasFiniteQuotients.finite_setOfPred_mem (p : 𝓞 K)
    (by exact_mod_cast hp.ne_zero)).preimage
      (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)).subset ?_
  exact fun _ hv ↦ hv

/-- At powers of p, the Euler product is the product of the local Euler factors above p. -/
theorem prime_power_local_product {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    W.LFunction (p ^ k) =
      (∏ v ∈ (finite_places_above (K := K) hp).toFinset,
        (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K))
          (p ^ k) := by
  classical
  let V := HeightOneSpectrum (𝓞 K)
  let S := (finite_places_above (K := K) hp).toFinset
  let q (v : V) := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  let G (v : V) :=
    (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let f (v : V) := ArithmeticFunction.ofPowerSeries (q v) (G v)
  change W.LFunction (p ^ k) = (∏ v ∈ S, f v) (p ^ k)
  have hconstant (v : V) : (G v).constantCoeff = 1 := by
    simp [G, WeierstrassCurve.localPowerSeries]
  have : Northcott q := local_card_northcott
  have hevent : ∀ᶠ s : Finset V in atTop,
      (∏ v ∈ s, f v) (p ^ k) = W.LFunction (p ^ k) :=
    tendsTo_eulerProduct_ofPowerSeries q G hconstant _
  obtain ⟨s, hs, hsub⟩ := (hevent.and (Filter.eventually_ge_atTop S)).exists
  rw [← hs, ← Finset.prod_sdiff hsub, mul_comm]
  apply mul_apply_prime_pow_of_trivial _ _ hp
  apply prod_apply_prime_pow_of_trivial _ hp
  intro v hv i
  obtain ⟨r, e, he, hrmem, hr, hq⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hrp : r ≠ p := by
    rintro rfl
    exact (Finset.mem_sdiff.mp hv).2 ((Set.Finite.mem_toFinset _).2 hrmem)
  have hcard : q v = r ^ e := (local_card_eq_norm v).trans hq
  simpa only [f, hcard] using
    factor_trivial_other_prime p r e hp hr he hrp (G v) (hconstant v) i

/-- The local polynomial and its reciprocal Euler series cancel in the convolution ring. -/
theorem local_polynomial_mul_factor {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    ArithmeticFunction.ofPowerSeries
        (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
        ((W.baseChange (v.adicCompletion K)).localPolynomial
          (v.adicCompletionIntegers K) : PowerSeries ℤ) *
      (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) = 1 := by
  rw [WeierstrassCurve.localEulerFactor, ← map_mul]
  change ofPowerSeries _ (_ * PowerSeries.invOfUnit _ 1) = 1
  rw [PowerSeries.mul_invOfUnit _ 1 (local_poly_constant _ _), map_one]

/-- Matching finite products of local denominators suffices to match the global coefficients
at every power of a fixed rational prime. -/
theorem prime_powers_of_denominator_products {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] (A D : WeierstrassCurve K) (U : WeierstrassCurve F)
    {p : ℕ} (hp : p.Prime)
    (h :
      (∏ w ∈ (finite_places_above (K := F) hp).toFinset,
        ofPowerSeries (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers F)))
          ((U.baseChange (w.adicCompletion F)).localPolynomial
            (w.adicCompletionIntegers F) : PowerSeries ℤ)) =
      (∏ v ∈ (finite_places_above (K := K) hp).toFinset,
        ofPowerSeries (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
          ((A.baseChange (v.adicCompletion K)).localPolynomial
            (v.adicCompletionIntegers K) : PowerSeries ℤ)) *
      (∏ v ∈ (finite_places_above (K := K) hp).toFinset,
        ofPowerSeries (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
          ((D.baseChange (v.adicCompletion K)).localPolynomial
            (v.adicCompletionIntegers K) : PowerSeries ℤ))) (k : ℕ) :
    U.LFunction (p ^ k) = (A.LFunction * D.LFunction) (p ^ k) := by
  let C {X : Type} [Field X] [NumberField X] (W : WeierstrassCurve X) :=
    ∏ v ∈ (finite_places_above (K := X) hp).toFinset,
      ofPowerSeries (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers X)))
        ((W.baseChange (v.adicCompletion X)).localPolynomial (v.adicCompletionIntegers X) :
          PowerSeries ℤ)
  let T {X : Type} [Field X] [NumberField X] (W : WeierstrassCurve X) :=
    ∏ v ∈ (finite_places_above (K := X) hp).toFinset,
      (W.baseChange (v.adicCompletion X)).localEulerFactor (v.adicCompletionIntegers X)
  have hinverse {X : Type} [Field X] [NumberField X] (W : WeierstrassCurve X) :
      C W * T W = 1 := by
    dsimp only [C, T]
    rw [← Finset.prod_mul_distrib]
    simp only [local_polynomial_mul_factor, Finset.prod_const_one]
  have hsame : T U = T A * T D := by
    calc
      T U = (C A * C D) * (T A * T D) * T U := by
        rw [show (C A * C D) * (T A * T D) = (C A * T A) * (C D * T D) by ac_rfl,
          hinverse, hinverse, mul_one, one_mul]
      _ = (C U * T U) * (T A * T D) := by
        rw [← show C U = C A * C D from h]
        ac_rfl
      _ = T A * T D := by rw [hinverse, one_mul]
  rw [prime_power_local_product U hp k]
  change T U (p ^ k) = _
  rw [hsame]
  exact prime_power_congr_mul p hp (T A) (T D) A.LFunction D.LFunction k
    (fun i _ ↦ (prime_power_local_product A hp i).symm)
    (fun i _ ↦ (prime_power_local_product D hp i).symm)

/-- Two rational primes that are both contained in a proper ideal of the integers of a
number field coincide. -/
theorem prime_eq_of_mem {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpv : (p : 𝓞 K) ∈ v.asIdeal) (hrv : (r : 𝓞 K) ∈ v.asIdeal) : r = p := by
  by_contra! hne
  have hc : Nat.Coprime r p := (hr.coprime_iff_not_dvd).2 fun hd ↦
    hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd)
  have hcop : IsCoprime (r : ℤ) (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hc
  obtain ⟨a, b, hab⟩ := hcop.map (algebraMap ℤ (𝓞 K))
  have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
    rw [← hab]
    exact v.asIdeal.add_mem
      (v.asIdeal.mul_mem_left _ (by simpa using hrv))
      (v.asIdeal.mul_mem_left _ (by simpa using hpv))
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- Above p, all residue cardinalities are positive powers of p. -/
theorem norm_power_of_mem {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} {p : ℕ} (hp : p.Prime)
    (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    ∃ e : ℕ, 0 < e ∧ v.asIdeal.absNorm = p ^ e := by
  obtain ⟨r, e, he, hrmem, hr, heq⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  exact ⟨e, he, (prime_eq_of_mem hp hr hv hrmem) ▸ heq⟩

/-- A rational prime has at most the integral rank many places above it.
This is the norm-of-ideal-products argument from HasseWeilR2H1.card_places_minFac_eq_le. -/
theorem card_places_le {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {p : ℕ} (hp : p.Prime)
    (hS : ∀ v ∈ S, (p : 𝓞 K) ∈ v.asIdeal) :
    S.card ≤ Module.finrank ℤ (𝓞 K) := by
  let I : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hdvd (v) (hv : v ∈ S) : v.asIdeal ∣ I := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hS v hv
  have hcop : Set.Pairwise (S : Set (HeightOneSpectrum (𝓞 K)))
      (fun v w ↦ IsCoprime v.asIdeal w.asIdeal) := by
    intro v _ w _ hne
    have hv := v.isMaximal
    have hw := w.isMaximal
    rw [Ideal.isCoprime_iff_sup_eq]
    exact hv.coprime_of_ne hw (fun h ↦ hne (HeightOneSpectrum.ext h))
  have hdiv := map_dvd Ideal.absNorm (Finset.prod_dvd_of_coprime hcop hdvd)
  rw [map_prod] at hdiv
  have hnorm : I.absNorm = p ^ Module.finrank ℤ (𝓞 K) := by
    dsimp [I]
    rw [Ideal.absNorm_span_singleton,
      show (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) by simp,
      Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast]
  rw [hnorm] at hdiv
  apply (Nat.pow_le_pow_iff_right hp.one_lt).1
  refine le_trans ?_ (Nat.le_of_dvd (pow_pos hp.pos _) hdiv)
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod' fun v hv ↦ ?_
  obtain ⟨e, he, hq⟩ := norm_power_of_mem hp (hS v hv)
  rw [hq]
  conv_lhs => rw [← pow_one p]
  exact Nat.pow_le_pow_right hp.pos he

private lemma zeta_sq_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (zeta ^ 2) (p ^ k) = k + 1 := by
  simp [pow_two, mul_apply_prime_pow _ _ hp, hp.ne_zero]

private lemma prime_power_mul_bound {p : ℕ} (hp : p.Prime)
    (a b : ArithmeticFunction ℤ) (A B : ArithmeticFunction ℕ) (k : ℕ)
    (ha : ∀ i, ‖(a (p ^ i) : ℂ)‖ ≤ (A (p ^ i) : ℝ) * Real.sqrt (p ^ i : ℕ))
    (hb : ∀ i, ‖(b (p ^ i) : ℂ)‖ ≤ (B (p ^ i) : ℝ) * Real.sqrt (p ^ i : ℕ)) :
    ‖((a * b) (p ^ k) : ℂ)‖ ≤ ((A * B) (p ^ k) : ℝ) * Real.sqrt (p ^ k : ℕ) := by
  rw [mul_apply_prime_pow _ _ hp, mul_apply_prime_pow _ _ hp]
  push_cast
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul]
  have ih := mul_le_mul (ha i) (hb (k - i)) (norm_nonneg _) (by positivity)
  apply ih.trans_eq
  have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hexp : i + (k - i) = k := Nat.add_sub_of_le hik
  simp only [Nat.cast_pow]
  rw [show Real.sqrt ((p : ℝ) ^ k) =
      Real.sqrt ((p : ℝ) ^ i) * Real.sqrt ((p : ℝ) ^ (k - i)) by
      rw [← Real.sqrt_mul (by positivity), ← pow_add, hexp]]
  ring

/-- A product of local factors, each bounded by (k+1) times the square root at p^k,
is bounded by the ordered divisor count with two factors per local factor. -/
theorem prime_power_prod_bound {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ArithmeticFunction ℤ)
    (h : ∀ i ∈ s, ∀ k : ℕ, ‖(f i (p ^ k) : ℂ)‖ ≤ (k + 1 : ℝ) * Real.sqrt (p ^ k : ℕ))
    (k : ℕ) :
    ‖((∏ i ∈ s, f i) (p ^ k) : ℂ)‖ ≤
      ((zeta ^ (2 * s.card)) (p ^ k) : ℝ) * Real.sqrt (p ^ k : ℕ) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, mul_zero, pow_zero, one_apply_prime_pow hp]
      split <;> simp_all
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ,
        pow_add, mul_comm (zeta ^ (2 * s.card))]
      apply prime_power_mul_bound hp
      · intro k
        rw [zeta_sq_prime_power hp, Nat.cast_add, Nat.cast_one]
        exact h i (Finset.mem_insert_self i s) k
      · exact fun k ↦ ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) k

private lemma zeta_pow_one (D : ℕ) : (zeta ^ D) 1 = 1 :=
  (isMultiplicative_zeta.pow (k := D)).1

/-- More zeta factors increase its Dirichlet coefficients on all prime powers. -/
theorem zeta_pow_le_prime_power {p d D : ℕ} (hp : p.Prime) (hle : d ≤ D) (k : ℕ) :
    (zeta ^ d) (p ^ k) ≤ (zeta ^ D) (p ^ k) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, mul_apply_prime_pow _ _ hp]
  have hk : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  simpa [zeta_pow_one] using
    (Finset.single_le_sum (f := fun i ↦ (zeta ^ d) (p ^ i) * (zeta ^ e) (p ^ (k - i)))
      (fun i hi ↦ Nat.zero_le _) hk)

/-- The local square-root coefficient bound transfers to all prime powers in the global series. -/
theorem global_abscissa_of_local_bound {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K)
    (hlocal : ∀ (v : HeightOneSpectrum (𝓞 K)) (k : ℕ),
      ‖(((W.baseChange (v.adicCompletion K)).localPowerSeries
        (v.adicCompletionIntegers K)).coeff k : ℂ)‖ ≤
        (k + 1 : ℝ) * Real.sqrt ((v.asIdeal.absNorm ^ k : ℕ) : ℝ)) :
    LSeries.abscissaOfAbsConv (W.LFunction : ArithmeticFunction ℂ) ≤ ((3 / 2 : ℝ) : EReal) := by
  classical
  refine abscissa_le _ (curve_multiplicative W).intCast (2 * Module.finrank ℤ (𝓞 K)) ?_
  intro p k hp
  let S := (finite_places_above (K := K) hp).toFinset
  let f (v : HeightOneSpectrum (𝓞 K)) :=
    (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
  have hmem (v) (hv : v ∈ S) : (p : 𝓞 K) ∈ v.asIdeal :=
    (Set.Finite.mem_toFinset (finite_places_above (K := K) hp) (a := v)).1 hv
  have hdeg := card_places_le S hp hmem
  have hlo (v) (hv : v ∈ S) (i : ℕ) :
      ‖(f v (p ^ i) : ℂ)‖ ≤ (i + 1 : ℝ) * Real.sqrt ((p ^ i : ℕ) : ℝ) := by
    obtain ⟨e, he, heq⟩ := norm_power_of_mem hp (hmem v hv)
    let G := (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
    have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = p ^ e :=
      (local_card_eq_norm v).trans heq
    have hq : 1 < p ^ e := Nat.one_lt_pow he.ne' hp.one_lt
    change ‖(ofPowerSeries _ G (p ^ i) : ℂ)‖ ≤ _
    rw [hcard]
    by_cases hpow : ∃ j : ℕ, (p ^ e) ^ j = p ^ i
    · obtain ⟨j, hj⟩ := hpow
      have hij : e * j = i := Nat.pow_right_injective hp.one_lt (by
        change p ^ (e * j) = p ^ i
        rwa [pow_mul])
      have hjle : j ≤ i := by
        rw [← hij]
        exact Nat.le_mul_of_pos_left j he
      rw [← hj, ofPowerSeries_apply_pow hq]
      refine (hlocal v j).trans ?_
      rw [heq]
      gcongr
    · rw [ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hpow, Pi.zero_apply]
      simpa using (show 0 ≤ (i + 1 : ℝ) * Real.sqrt ((p ^ i : ℕ) : ℝ) by positivity)
  rw [intCoe_apply, prime_power_local_product W hp k]
  refine (prime_power_prod_bound hp S f hlo k).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact_mod_cast zeta_pow_le_prime_power hp (Nat.mul_le_mul_left 2 hdeg) k

/-- Polynomials above p use X^(log_p q) to account for a local residue cardinality q. -/
theorem local_polynomial_at_p {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
    {p : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    ofPowerSeries (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
        ((W.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) :
          PowerSeries ℤ) =
      (ofPowerSeries (R := ℤ) p).toRingHom.comp Polynomial.coeToPowerSeries.ringHom
        (((W.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)).comp
          (Polynomial.X ^ Nat.log p v.asIdeal.absNorm)) := by
  obtain ⟨e, he, heq⟩ := norm_power_of_mem hp hv
  rw [local_card_eq_norm, heq, Nat.log_pow hp.one_lt, ofPowerSeries_pow p he.ne']
  change ofPowerSeries p
    ((_ : PowerSeries ℤ).subst (PowerSeries.X ^ e)) =
    ofPowerSeries p ((_ : Polynomial ℤ) : PowerSeries ℤ)
  congr 1
  rw [PowerSeries.subst_coe (PowerSeries.HasSubst.X_pow he.ne')]
  have hC : Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C =
      (PowerSeries.C : ℤ →+* PowerSeries ℤ) := by
    ext n
    simp
  simp only [Polynomial.aeval_def]
  conv_rhs =>
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.hom_eval₂, hC]
  simp

/-- A finite identity of integral Euler polynomials implies the required coefficient identity. -/
theorem prime_powers_of_polynomial_products {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] (A D : WeierstrassCurve K) (U : WeierstrassCurve F)
    {p : ℕ} (hp : p.Prime)
    (h :
      (∏ w ∈ (finite_places_above (K := F) hp).toFinset,
        ((U.baseChange (w.adicCompletion F)).localPolynomial
          (w.adicCompletionIntegers F)).comp (Polynomial.X ^ Nat.log p w.asIdeal.absNorm)) =
      (∏ v ∈ (finite_places_above (K := K) hp).toFinset,
        ((A.baseChange (v.adicCompletion K)).localPolynomial
          (v.adicCompletionIntegers K)).comp (Polynomial.X ^ Nat.log p v.asIdeal.absNorm)) *
      (∏ v ∈ (finite_places_above (K := K) hp).toFinset,
        ((D.baseChange (v.adicCompletion K)).localPolynomial
          (v.adicCompletionIntegers K)).comp (Polynomial.X ^ Nat.log p v.asIdeal.absNorm)))
    (k : ℕ) : U.LFunction (p ^ k) = (A.LFunction * D.LFunction) (p ^ k) := by
  apply prime_powers_of_denominator_products A D U hp _ k
  let M := (ofPowerSeries (R := ℤ) p).toRingHom.comp Polynomial.coeToPowerSeries.ringHom
  have map_product {X : Type} [Field X] [NumberField X] (W : WeierstrassCurve X) :
      (∏ v ∈ (finite_places_above (K := X) hp).toFinset,
        ofPowerSeries (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers X)))
          ((W.baseChange (v.adicCompletion X)).localPolynomial (v.adicCompletionIntegers X) :
            PowerSeries ℤ)) =
        M (∏ v ∈ (finite_places_above (K := X) hp).toFinset,
          ((W.baseChange (v.adicCompletion X)).localPolynomial
            (v.adicCompletionIntegers X)).comp (Polynomial.X ^ Nat.log p v.asIdeal.absNorm)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun v hv ↦
      local_polynomial_at_p W hp v ((Set.Finite.mem_toFinset (finite_places_above (K := X) hp) (a := v)).mp hv)
  rw [map_product, map_product, map_product, ← map_mul, h]

/-- The reciprocal local Euler polynomial has its usual Hasse square-root coefficient bound. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K), W.IsElliptic →
    ∀ (v : HeightOneSpectrum (𝓞 K)) (k : ℕ),
      ‖(((W.baseChange (v.adicCompletion K)).localPowerSeries
        (v.adicCompletionIntegers K)).coeff k : ℂ)‖ ≤
        (k + 1 : ℝ) * Real.sqrt ((v.asIdeal.absNorm ^ k : ℕ) : ℝ)

/-- At almost all rational primes, compare only the finite products of integral local
Euler polynomials, with exponents determined by the residue degrees. -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
      [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
      [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
      (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t ^ 2 = algebraMap K F d →
    let A : Affine K := ⟨0, 0, 0, a, b⟩
    let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
    A.IsElliptic → D.IsElliptic →
    ∃ B : Finset ℕ, ∀ (p : ℕ) (hp : p.Prime), p ∉ B →
      (∏ w ∈ (finite_places_above (K := F) hp).toFinset,
        (((A⁄F).baseChange (w.adicCompletion F)).localPolynomial
          (w.adicCompletionIntegers F)).comp (Polynomial.X ^ Nat.log p w.asIdeal.absNorm)) =
      (∏ v ∈ (finite_places_above (K := K) hp).toFinset,
        ((A.baseChange (v.adicCompletion K)).localPolynomial
          (v.adicCompletionIntegers K)).comp (Polynomial.X ^ Nat.log p v.asIdeal.absNorm)) *
      (∏ v ∈ (finite_places_above (K := K) hp).toFinset,
        ((D.baseChange (v.adicCompletion K)).localPolynomial
          (v.adicCompletionIntegers K)).comp (Polynomial.X ^ Nat.log p v.asIdeal.absNorm))

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R2.H1 := by
  intro hbound hpoly K F _ _ _ _ _ _ _ _ _ _ a b d t hdeg hd ht ht2
  dsimp only
  intro hA hD
  let A : Affine K := ⟨0, 0, 0, a, b⟩
  let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
  obtain ⟨S, hS⟩ := hpoly K F a b d t hdeg hd ht ht2 hA hD
  let : A.IsElliptic := hA
  have hAF : (A⁄F).IsElliptic := by
    change (A.map (algebraMap K F)).IsElliptic
    infer_instance
  exact ⟨global_abscissa_of_local_bound A (hbound K A hA),
    global_abscissa_of_local_bound D (hbound K D hD),
    global_abscissa_of_local_bound (A⁄F) (hbound F (A⁄F) hAF), S,
    fun p hp hbad k ↦ prime_powers_of_polynomial_products A D (A⁄F) hp (hS p hp hbad) k⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R2_H1_R1
