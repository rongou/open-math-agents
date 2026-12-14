import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
A nonzero Gaussian certificate gives a nonzero central L-value and the affine-point Euler product.
The Mellin comparison specializes the congruent-number curve to the two CM base twists. The prime-power
recurrence and finite-field point count use the shared Tunnell-even reductions, PRs 1145 and 1578.
Authors of the underlying project sources include @rorcores, @minimumnz, @nijv, and the BSD team.
Source module names are retained below. The explicit Gaussian period test is due to @minimumnz.
-/

/- BSDCongruentContinuation -/
section
namespace OMAHecke

open IsDedekindDomain NumberField ArithmeticFunction

theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p ↦ isMultiplicative_localEulerFactor _ _

end OMAHecke

namespace OMABridge

section PrimePowers

open IsDedekindDomain NumberField ArithmeticFunction

theorem mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hp.pos]

theorem one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ArithmeticFunction.one_apply_ne (Nat.one_lt_pow hj.ne' hp.one_lt).ne', if_neg hj.ne']

theorem mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

theorem prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

theorem ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hF]
  · rw [if_neg hj.ne', ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      have ht' : q ^ t = p ^ j := ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ht'
        exact (Nat.one_lt_pow hj.ne' hp.one_lt).ne ht'
      have hdvd : q ∣ p ^ j := ht' ▸ dvd_pow_self q ht0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

theorem card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

theorem northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

theorem coeff_of_quadratic_mul_eq_one (a c : ℤ) (S : PowerSeries ℤ)
    (h : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * S = 1) :
    PowerSeries.coeff 0 S = 1 ∧ PowerSeries.coeff 1 S = a ∧
      ∀ k, PowerSeries.coeff (k + 2) S =
        a * PowerSeries.coeff (k + 1) S - c * PowerSeries.coeff k S := by
  have hcoe : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
  have h'' : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) * S
      = 1 := by
    rw [← hcoe]
    exact h
  have hS : S = 1 + PowerSeries.X *
      (PowerSeries.C a * S - PowerSeries.C c * (PowerSeries.X * S)) := by
    linear_combination h''
  have hsucc : ∀ n, PowerSeries.coeff (n + 1) S =
      a * PowerSeries.coeff n S - c * PowerSeries.coeff n (PowerSeries.X * S) := by
    intro n
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
  have h0 : PowerSeries.coeff 0 S = 1 := by
    conv_lhs => rw [hS]
    rw [map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, if_pos rfl, add_zero]
  refine ⟨h0, ?_, fun k ↦ ?_⟩
  · rw [hsucc 0, h0, PowerSeries.coeff_zero_X_mul]
    ring
  · rw [show k + 2 = (k + 1) + 1 from rfl, hsucc (k + 1), PowerSeries.coeff_succ_X_mul]

theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, mul_apply_prime_pow_of_trivial _ _ p.2
    (prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h

end PrimePowers

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

section MinimalInvariance

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma val_le_one_iff_mem_range (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 ↔ ∃ r : R, algebraMap R K r = x := by
  constructor
  · intro hx
    have hmem : ∀ v : IsDedekindDomain.HeightOneSpectrum R, v.valuation K x ≤ 1 := by
      intro v
      have hv : v = IsDiscreteValuationRing.maximalIdeal R := by
        ext1
        exact IsLocalRing.eq_maximalIdeal v.isMaximal
      rw [hv]
      exact hx
    exact IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x hmem
  · rintro ⟨r, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) r

lemma val_eq_one_iff_exists_unit (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x = 1 ↔
      ∃ u : Rˣ, algebraMap R K (u : R) = x := by
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact zero_ne_one hx
    obtain ⟨a, ha⟩ := (val_le_one_iff_mem_range (R := R) x).mp hx.le
    obtain ⟨b, hb⟩ := (val_le_one_iff_mem_range (R := R) x⁻¹).mp (by rw [map_inv₀, hx, inv_one])
    have hab : a * b = 1 :=
      IsFractionRing.injective R K (by rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hx0])
    exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩
  · rintro ⟨u, rfl⟩
    set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
    have h1 : v (algebraMap R K (u : R)) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u : R)
    have h2 : v (algebraMap R K (u⁻¹ : Rˣ).1) ≤ 1 :=
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (u⁻¹ : Rˣ).1
    have hmul : v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = v (algebraMap R K (u : R)) * v (algebraMap R K (u⁻¹ : Rˣ).1) := hmul.symm
      _ ≤ v (algebraMap R K (u : R)) * 1 := by gcongr
      _ = v (algebraMap R K (u : R)) := mul_one _

lemma val_add_eq_left {v : Valuation K (WithZero (Multiplicative ℤ))} {a b : K} (h : v a < v b) :
    v (b + a) = v b :=
  v.map_add_eq_of_lt_left h

lemma val_rst_le_one_of_isIntegral {W : WeierstrassCurve K} {C : VariableChange K}
    [hW : IsIntegral R W] [hCW : IsIntegral R (C • W)]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) C.r ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.s ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.t ≤ 1 := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have ha₁ : v W.a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R W⟩
  have ha₂ : v W.a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R W⟩
  have ha₃ : v W.a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R W⟩
  have ha₄ : v W.a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R W⟩
  have ha₆ : v W.a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R W⟩
  have h1 : v (W.a₁ + 2 * C.s) ≤ 1 := by
    have h : v (C • W).a₁ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₁_eq R (C • W)⟩
    simp only [variableChange_a₁, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hu, inv_one,
      one_mul] at h
    exact h
  have h2 : v (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ≤ 1 := by
    have h : v (C • W).a₂ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₂_eq R (C • W)⟩
    simp only [variableChange_a₂, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h3 : v (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h : v (C • W).a₃ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₃_eq R (C • W)⟩
    simp only [variableChange_a₃, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h4 : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
      2 * C.s * C.t) ≤ 1 := by
    have h : v (C • W).a₄ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₄_eq R (C • W)⟩
    simp only [variableChange_a₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have h6 : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
      C.r * C.t * W.a₁) ≤ 1 := by
    have h : v (C • W).a₆ ≤ 1 := (val_le_one_iff_mem_range _).mpr ⟨_, integralModel_a₆_eq R (C • W)⟩
    simp only [variableChange_a₆, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu,
      inv_one, one_pow, one_mul] at h
    exact h
  have hv2_le : v 2 ≤ 1 := by
    simpa only [map_ofNat] using
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 2
  have hv3_le : v 3 ≤ 1 := by
    simpa only [map_ofNat] using
      valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) (K := K) 3
  have ht_of_hr : v C.r ≤ 1 → v C.t ≤ 1 := by
    intro hr
    by_contra ht
    push Not at ht
    have ht1 : (1 : WithZero (Multiplicative ℤ)) < v C.t := ht
    have ht2 : v C.t < v C.t ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans ht1) ht1
    have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) < v (C.t ^ 2) := by
      rw [map_pow]
      have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
          C.r * C.t * W.a₁) ≤ v C.t := by
        refine (v.map_sub _ _).trans (max_le ?_ ?_)
        · refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_add _ _).trans (max_le ?_ ?_)
            · refine (v.map_add _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le (ha₆.trans ht1.le) ?_)
                rw [map_mul]
                exact (mul_le_one₀ hr zero_le ha₄).trans ht1.le
              · rw [map_mul, map_pow]
                exact (mul_le_one₀ (pow_le_one₀ zero_le hr) zero_le ha₂).trans ht1.le
            · rw [map_pow]
              exact (pow_le_one₀ zero_le hr).trans ht1.le
          · rw [map_mul]
            exact mul_le_of_le_one_right zero_le ha₃
        · rw [map_mul, map_mul]
          calc v C.r * v C.t * v W.a₁ ≤ 1 * v C.t * 1 := by gcongr
            _ = v C.t := by simp
      exact hle.trans_lt ht2
    have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2 := by ring
    rw [h6'] at h6
    have heq : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
      rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
    rw [heq, map_pow] at h6
    exact not_lt_of_ge h6 (ht1.trans ht2)
  by_cases hv2 : v 2 = 1
  · have hs : v C.s ≤ 1 := by
      have h2s : v (2 * C.s) ≤ 1 := by
        have : 2 * C.s = (W.a₁ + 2 * C.s) - W.a₁ := by ring
        rw [this]
        exact (v.map_sub _ _).trans (max_le h1 ha₁)
      rwa [map_mul, hv2, one_mul] at h2s
    have hr : v C.r ≤ 1 := by
      by_contra hr
      push Not at hr
      have ht_le_r : v C.t ≤ v C.r := by
        have h2t : v (2 * C.t) ≤ v C.r := by
          have : 2 * C.t = (W.a₃ + C.r * W.a₁ + 2 * C.t) - W.a₃ - C.r * W.a₁ := by ring
          rw [this]
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le (h3.trans hr.le) (ha₃.trans hr.le))
          · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
        rwa [map_mul, hv2, one_mul] at h2t
      have hr0 : (0 : WithZero (Multiplicative ℤ)) < v C.r := zero_lt_one.trans hr
      have hr2 : v C.r < v C.r ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hr0 hr
      have hr3 : v C.r ^ 2 < v C.r ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hr0 2) hr
      have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁) < v (C.r ^ 3) := by
        rw [map_pow]
        have hle : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
            C.r * C.t * W.a₁) ≤ v C.r ^ 2 := by
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_sub _ _).trans (max_le ?_ ?_)
            · refine (v.map_sub _ _).trans (max_le ?_ ?_)
              · refine (v.map_add _ _).trans (max_le ?_ ?_)
                · refine (v.map_add _ _).trans (max_le (ha₆.trans (hr.trans hr2).le) ?_)
                  rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₄).trans hr2.le
                · rw [map_mul, map_pow]
                  exact mul_le_of_le_one_right zero_le ha₂
              · rw [map_mul]
                exact ((mul_le_of_le_one_right zero_le ha₃).trans ht_le_r).trans hr2.le
            · rw [map_pow]; gcongr
          · rw [map_mul, map_mul]
            calc v C.r * v C.t * v W.a₁ ≤ v C.r * v C.r * 1 := by gcongr
              _ = v C.r ^ 2 := by rw [mul_one, sq]
        exact hle.trans_lt hr3
      have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
          C.t ^ 2 - C.r * C.t * W.a₁) := by ring
      rw [h6', val_add_eq_left hrest, map_pow] at h6
      exact not_lt_of_ge h6 ((hr.trans hr2).trans hr3)
    exact ⟨hr, hs, ht_of_hr hr⟩
  · have hv2_lt : v 2 < 1 := lt_of_le_of_ne hv2_le hv2
    have hv3 : v 3 = 1 := by
      have h32 : (3 : K) = 1 + 2 := by norm_num
      rw [h32, v.map_add_eq_of_lt_left (by simpa using hv2_lt), map_one]
    have hs : v C.s ≤ 1 := by
      by_contra hs
      push Not at hs
      have hs0 : (0 : WithZero (Multiplicative ℤ)) < v C.s := zero_lt_one.trans hs
      have hs2 : v C.s < v C.s ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hs0 hs
      have hr : v C.r = v C.s ^ 2 := by
        have h3r : (3 : K) * C.r = C.s ^ 2 + ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) -
            W.a₂ + C.s * W.a₁) := by ring
        have hrest : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) <
            v (C.s ^ 2) := by
          rw [map_pow]
          have hle : v ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁) ≤ v C.s := by
            refine (v.map_add _ _).trans (max_le ?_ ?_)
            · exact (v.map_sub _ _).trans (max_le (h2.trans hs.le) (ha₂.trans hs.le))
            · rw [map_mul]; exact mul_le_of_le_one_right zero_le ha₁
          exact hle.trans_lt hs2
        have := congrArg v h3r
        rw [map_mul, hv3, one_mul, val_add_eq_left hrest, map_pow] at this
        exact this
      have hs3 : v C.s ^ 2 < v C.s ^ 3 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 2) hs
      have hs4 : v C.s ^ 3 < v C.s ^ 4 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 3) hs
      have hs5 : v C.s ^ 4 < v C.s ^ 5 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 4) hs
      have hs6 : v C.s ^ 5 < v C.s ^ 6 := by
        simpa only [pow_succ] using lt_mul_of_one_lt_right (pow_pos hs0 5) hs
      have ht : v C.t = v C.s ^ 3 := by
        rcases lt_trichotomy (v C.t) (v C.s ^ 3) with hlt | heq | hgt
        · exfalso
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁) < v (C.r ^ 3) := by
            rw [map_pow, hr, ← pow_mul]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt
                        (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt
                        (hs3.trans (hs4.trans (hs5.trans hs6)))
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt (hs5.trans hs6)
                · rw [map_mul]
                  exact (mul_le_of_le_one_right zero_le ha₃).trans_lt
                    (hlt.trans (hs4.trans (hs5.trans hs6)))
              · rw [map_pow]
                have : v C.t ^ 2 < (v C.s ^ 3) ^ 2 := by
                  rw [sq, sq]; exact mul_lt_mul'' hlt hlt zero_le zero_le
                rwa [← pow_mul] at this
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.s ^ 2 * v C.s ^ 3 := mul_lt_mul_of_pos_left hlt (pow_pos hs0 2)
                _ = v C.s ^ 5 := by rw [← pow_add]
                _ < v C.s ^ 6 := hs6
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = C.r ^ 3 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ -
              C.t ^ 2 - C.r * C.t * W.a₁) := by ring
          rw [h6', val_add_eq_left hrest, map_pow, hr, ← pow_mul] at h6
          exact not_lt_of_ge h6 (hs.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans hs6)))))
        · exact heq
        · exfalso
          have ht0 : (0 : WithZero (Multiplicative ℤ)) < v C.t := (pow_pos hs0 3).trans hgt
          have hs2_lt_t : v C.s ^ 2 < v C.t := hs3.trans hgt
          have h1_lt_t : (1 : WithZero (Multiplicative ℤ)) < v C.t := (hs.trans hs2).trans hs2_lt_t
          have ht2 : v C.t < v C.t ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right ht0 h1_lt_t
          have h6_lt_t2 : v C.s ^ 6 < v C.t ^ 2 := by
            have : (v C.s ^ 3) ^ 2 < v C.t ^ 2 := by
              rw [sq, sq]; exact mul_lt_mul'' hgt hgt zero_le zero_le
            rwa [← pow_mul] at this
          have hrest : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) < v (C.t ^ 2) := by
            rw [map_pow]
            refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                  · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
                    · exact ha₆.trans_lt (h1_lt_t.trans ht2)
                    · rw [map_mul, hr]
                      exact (mul_le_of_le_one_right zero_le ha₄).trans_lt (hs2_lt_t.trans ht2)
                  · rw [map_mul, map_pow, hr, ← pow_mul]
                    exact (mul_le_of_le_one_right zero_le ha₂).trans_lt
                      ((hs5.trans hs6).trans h6_lt_t2)
                · rw [map_pow, hr, ← pow_mul]; exact h6_lt_t2
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt ht2
            · rw [map_mul, map_mul, hr]
              calc v C.s ^ 2 * v C.t * v W.a₁ ≤ v C.s ^ 2 * v C.t * 1 := by gcongr
                _ = v C.s ^ 2 * v C.t := mul_one _
                _ < v C.t * v C.t := mul_lt_mul_of_pos_right hs2_lt_t ht0
                _ = v C.t ^ 2 := (sq _).symm
          have h6' : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
              C.r * C.t * W.a₁ = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2 := by ring
          rw [h6'] at h6
          have heq' : v ((W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.r * C.t * W.a₁) - C.t ^ 2) = v (C.t ^ 2) := by
            rw [sub_eq_add_neg, v.map_add_eq_of_lt_right (by simpa using hrest), Valuation.map_neg]
          rw [heq', map_pow] at h6
          exact not_lt_of_ge h6 (h1_lt_t.trans ht2)
      have hrest : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ -
          2 * C.s * C.t) < v (3 * C.r ^ 2) := by
        rw [map_mul, hv3, one_mul, map_pow, hr, ← pow_mul]
        refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
          · refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
            · refine (v.map_sub _ _).trans_lt (max_lt ?_ ?_)
              · exact ha₄.trans_lt (hs.trans (hs2.trans (hs3.trans hs4)))
              · rw [map_mul]
                exact (mul_le_of_le_one_right zero_le ha₃).trans_lt (hs2.trans (hs3.trans hs4))
            · rw [map_mul, map_mul, hr]
              calc v 2 * v C.s ^ 2 * v W.a₂ ≤ 1 * v C.s ^ 2 * 1 := by gcongr
                _ = v C.s ^ 2 := by simp
                _ < v C.s ^ 4 := hs3.trans hs4
          · rw [map_mul]
            refine (mul_le_of_le_one_right zero_le ha₁).trans_lt ?_
            refine (v.map_add _ _).trans_lt (max_lt (ht.symm ▸ hs4) ?_)
            rw [map_mul, hr, ← pow_succ]
            exact hs4
        · rw [map_mul, map_mul, ht]
          calc v 2 * v C.s * v C.s ^ 3 = v 2 * v C.s ^ 4 := by rw [mul_assoc, ← pow_succ']
            _ < 1 * v C.s ^ 4 := mul_lt_mul_of_pos_right hv2_lt (pow_pos hs0 4)
            _ = v C.s ^ 4 := one_mul _
      have h4' : W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
          2 * C.s * C.t = 3 * C.r ^ 2 + (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
          (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t) := by ring
      rw [h4', val_add_eq_left hrest, map_mul, hv3, one_mul, map_pow, hr, ← pow_mul] at h4
      exact not_lt_of_ge h4 (hs.trans (hs2.trans (hs3.trans hs4)))
    have hr : v C.r ≤ 1 := by
      have h3r : v (3 * C.r) ≤ 1 := by
        have : 3 * C.r = (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - W.a₂ + C.s * W.a₁ + C.s ^ 2 := by
          ring
        rw [this]
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · refine (v.map_add _ _).trans (max_le ?_ ?_)
          · exact (v.map_sub _ _).trans (max_le h2 ha₂)
          · rw [map_mul]; exact mul_le_one₀ hs zero_le ha₁
        · rw [map_pow]; exact pow_le_one₀ zero_le hs
      rwa [map_mul, hv3, one_mul] at h3r
    exact ⟨hr, hs, ht_of_hr hr⟩

lemma exists_integral_variableChange_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    ∃ CR : VariableChange R, CR.map (algebraMap R K) = C := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have h1 : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    by_contra hlt
    push Not at hlt
    have hle := hW.val_Δ_maximal.2 (inferInstance : IsIntegral R (C • W))
      (by simpa [one_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul] using hle) hlt
  have h2 : valuation_Δ_aux R W ≤ valuation_Δ_aux R (C • W) := by
    by_contra hlt
    push Not at hlt
    have hinv : IsIntegral R (C⁻¹ • (C • W)) := by
      simpa [inv_smul_smul] using (inferInstance : IsIntegral R W)
    have hle := hCW.val_Δ_maximal.2 hinv (by simpa [one_smul, inv_smul_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul, inv_smul_smul] using hle) hlt
  have hΔ : v (C • W).Δ = v W.Δ := by
    have heq : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm h1 h2)
    simpa [valuation_Δ_aux_eq_of_isIntegral] using heq
  have hu : v (C.u : K) = 1 := by
    have hΔ0 : v W.Δ ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (W.isElliptic_iff.mp hE).ne_zero
    have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
      rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at hΔ
      exact mul_right_cancel₀ hΔ0 (by rw [hΔ, one_mul])
    have hpow' : v (C.u : K) ^ 12 = 1 := inv_eq_one.mp (by rw [← inv_pow]; exact hpow)
    rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
    · exfalso
      have : v (C.u : K) ^ 12 < 1 ^ 12 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have : (1 : WithZero (Multiplicative ℤ)) ^ 12 < v (C.u : K) ^ 12 :=
        pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [hpow', one_pow] at this
      exact lt_irrefl _ this
  obtain ⟨uR, huR⟩ := (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mp hu
  obtain ⟨hr, hs, ht⟩ := val_rst_le_one_of_isIntegral (R := R) (W := W) (C := C) hu
  obtain ⟨rR, hrR⟩ := (val_le_one_iff_mem_range (R := R) C.r).mp hr
  obtain ⟨sR, hsR⟩ := (val_le_one_iff_mem_range (R := R) C.s).mp hs
  obtain ⟨tR, htR⟩ := (val_le_one_iff_mem_range (R := R) C.t).mp ht
  refine ⟨⟨uR, rR, sR, tR⟩, ?_⟩
  ext
  · exact huR
  · exact hrR
  · exact hsR
  · exact htR

lemma card_point_variableChange_eq {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hns : ∀ (C : VariableChange F) (W : WeierstrassCurve F) (x y : F),
      (C • W).toAffine.Nonsingular x y →
        W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
    intro C W x y h
    rw [WeierstrassCurve.Affine.nonsingular_iff_variableChange] at h ⊢
    set W0 := VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) • W
    set D : VariableChange F := ⟨C.u, 0, C.s, 0⟩
    have hcomp : VariableChange.mk 1 x 0 y * C = D *
        VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
      ext <;> simp [D, VariableChange.mul_def] <;> ring
    have hsmul : VariableChange.mk 1 x 0 y • (C • W) = D • W0 := by
      rw [← mul_smul, hcomp, mul_smul]
    rw [hsmul] at h
    rw [WeierstrassCurve.Affine.nonsingular_zero] at h ⊢
    simp only [D, variableChange_a₆, variableChange_a₃, variableChange_a₄, zero_mul, mul_zero,
      add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] at h
    have hu0 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := C.u⁻¹.ne_zero
    have ha6 : W0.a₆ = 0 := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero 6 hu0)
    refine ⟨ha6, ?_⟩
    rcases h.2 with ha3 | ha4
    · left
      intro h0
      exact ha3 (by rw [h0, mul_zero])
    · by_cases h3 : W0.a₃ = 0
      · right
        intro h4
        exact ha4 (by rw [h3, h4]; ring)
      · exact Or.inl h3
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (hns C W x y h)
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (by
            have h' := hns C⁻¹ (C • W) x y (by simpa [inv_smul_smul] using h)
            exact h')
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring }

lemma goodReduction_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    (W.HasGoodReduction R ↔ (C • W).HasGoodReduction R) ∧
      Nat.card ((C • W).reduction R).toAffine.Point =
        Nat.card (W.reduction R).toAffine.Point := by
  obtain ⟨CR, hCR⟩ := exists_integral_variableChange_of_isMinimal (R := R) (W := W) (C := C)
  have hIM : integralModel R (C • W) = CR • integralModel R W := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (integralModel R (C • W)).baseChange K =
      (CR • integralModel R W).map (algebraMap R K)
    rw [baseChange_integralModel_eq, ← WeierstrassCurve.map_variableChange, hCR]
    exact congrArg (C • ·) (baseChange_integralModel_eq R W).symm
  set Cκ : VariableChange (ResidueField R) := CR.map (residue R)
  have hred : (C • W).reduction R = Cκ • W.reduction R := by
    simp only [reduction, hIM, ← WeierstrassCurve.map_variableChange, Cκ]
  have hcard : Nat.card ((C • W).reduction R).toAffine.Point =
      Nat.card (W.reduction R).toAffine.Point := by
    rw [hred]
    exact card_point_variableChange_eq (W.reduction R) Cκ
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 :=
    (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mpr
      ⟨CR.u, congrArg (fun D => (D.u : K)) hCR⟩
  have hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hgood : W.HasGoodReduction R ↔ (C • W).HasGoodReduction R := by
    simp only [hasGoodReduction_iff, hW, hCW, true_and, hΔ]
  exact ⟨hgood, hcard⟩

lemma isMinimal_of_isUnit_disc (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    IsMinimal R (W₀.map (algebraMap R K)) ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (W₀.map (algebraMap R K)).Δ = 1 := by
  have hint : IsIntegral R (W₀.map (algebraMap R K)) := ⟨⟨W₀, rfl⟩⟩
  have hval : valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (W₀.map (algebraMap R K)).Δ = 1 := by
    rw [WeierstrassCurve.map_Δ]
    exact (val_eq_one_iff_exists_unit (R := R) _).mpr ⟨hΔ.unit, rfl⟩
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀.map (algebraMap R K)) := by
    rw [one_smul]
    exact hint
  have h1 : ((valuation_Δ_aux R ((1 : VariableChange K) • W₀.map (algebraMap R K))) :
      WithZero (Multiplicative ℤ)) = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, one_smul, hval]
  refine ⟨⟨⟨hint1, fun D _ _ => ?_⟩⟩, hval⟩
  show valuation_Δ_aux R (D • W₀.map (algebraMap R K)) ≤
    valuation_Δ_aux R ((1 : VariableChange K) • W₀.map (algebraMap R K))
  refine Subtype.coe_le_coe.mp ?_
  rw [h1]
  exact (valuation_Δ_aux R (D • W₀.map (algebraMap R K))).2

lemma reduction_map_eq (W₀ : WeierstrassCurve R) [IsMinimal R (W₀.map (algebraMap R K))] :
    (W₀.map (algebraMap R K)).reduction R = W₀.map (residue R) := by
  have hIM : integralModel R (W₀.map (algebraMap R K)) = W₀ := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    exact baseChange_integralModel_eq R (W₀.map (algebraMap R K))
  unfold reduction
  rw [hIM]

theorem localPolynomial_of_isUnit_disc (V : WeierstrassCurve K) [V.IsElliptic]
    (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) (D : VariableChange K)
    (h : D • V = W₀.map (algebraMap R K)) :
    V.localPolynomial R =
      1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₀.map (residue R)).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2 := by
  obtain ⟨hmin, hval⟩ := isMinimal_of_isUnit_disc (K := K) W₀ hΔ
  have hgood : (W₀.map (algebraMap R K)).HasGoodReduction R := ⟨hval⟩
  have hell : (W₀.map (algebraMap R K)).IsElliptic := by
    rw [← h]
    infer_instance
  have hEq : V.minimal R =
      ((V.exists_isMinimal R).choose * D⁻¹) • W₀.map (algebraMap R K) := by
    rw [← h, mul_smul, inv_smul_smul]
    rfl
  have key : ∀ (W₂ : WeierstrassCurve K) [IsMinimal R W₂],
      W₂ = ((V.exists_isMinimal R).choose * D⁻¹) • W₀.map (algebraMap R K) →
      W₂.HasGoodReduction R ∧ Nat.card (W₂.reduction R).toAffine.Point =
        Nat.card ((W₀.map (algebraMap R K)).reduction R).toAffine.Point := by
    intro W₂ _ hW₂
    subst hW₂
    obtain ⟨h1, h2⟩ := goodReduction_of_isMinimal (R := R) (W := W₀.map (algebraMap R K))
      (C := (V.exists_isMinimal R).choose * D⁻¹)
    exact ⟨h1.mp hgood, h2⟩
  obtain ⟨hg, hc⟩ := key (V.minimal R) hEq
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos hg, hc, reduction_map_eq]

end MinimalInvariance

section Rationals

open IsDedekindDomain NumberField

lemma nonempty_residueField_equiv (P : Nat.Primes) :
    Nonempty (IsLocalRing.ResidueField
      ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) ≃+* ZMod (P : ℕ)) := by
  have key : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Nonempty (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+*
        ZMod ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) := by
    intro v
    have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    exact ⟨(IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
        PadicInt.residueField⟩
  have h := key (Rat.HeightOneSpectrum.primesEquiv.symm P)
  rwa [Equiv.apply_symm_apply] at h

lemma map_intCast_map {A B : Type*} [CommRing A] [CommRing B] (W : WeierstrassCurve ℤ)
    (f : A →+* B) : (W.map (Int.castRingHom A)).map f = W.map (Int.castRingHom B) := by
  rw [WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext_int _ _

lemma card_point_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (V : WeierstrassCurve A) :
    Nat.card (V.map (e : A →+* B)).toAffine.Point = Nat.card V.toAffine.Point := by
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) <| by
            have hx : (e : A →+* B) (e.symm x) = x := e.apply_symm_apply x
            have hy : (e : A →+* B) (e.symm y) = y := e.apply_symm_apply y
            rw [← hx, ← hy] at h
            exact (WeierstrassCurve.Affine.map_nonsingular (W := V.toAffine)
              e.injective (e.symm x) (e.symm y)).mp h
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (e x) (e y) <|
            (WeierstrassCurve.Affine.map_nonsingular (W := V.toAffine)
              e.injective x y).mpr h
      left_inv := fun P => by cases P <;> simp
      right_inv := fun P => by cases P <;> simp }

theorem localPolynomial_at_prime (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (W : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ)
    (h : D • E = W.map (Int.castRingHom ℚ)) (P : Nat.Primes)
    (hgood : ¬ ((P : ℕ) : ℤ) ∣ W.Δ) :
    (E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm P :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) =
      1 - Polynomial.C (((P : ℕ) : ℤ) + 1 -
          (Nat.card (W.map (Int.castRingHom (ZMod (P : ℕ)))).toAffine.Point : ℤ)) *
            Polynomial.X +
        Polynomial.C ((P : ℕ) : ℤ) * Polynomial.X ^ 2 := by
  set v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm P
  obtain ⟨e⟩ := nonempty_residueField_equiv P
  have hP : Fact (Nat.Prime (P : ℕ)) := ⟨P.2⟩
  have hunit : IsUnit (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).Δ := by
    rw [WeierstrassCurve.map_Δ, ← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro h0
    apply hgood
    have h1 : e (IsLocalRing.residue _
        (Int.castRingHom (v.adicCompletionIntegers ℚ) W.Δ)) = 0 := by
      rw [h0, map_zero]
    rw [eq_intCast, map_intCast, map_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  have hE : (D.map (algebraMap ℚ (v.adicCompletion ℚ))) •
      E.baseChange (v.adicCompletion ℚ) =
        (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
          (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) := by
    change (D.map (algebraMap ℚ (v.adicCompletion ℚ))) •
      E.map (algebraMap ℚ (v.adicCompletion ℚ)) = _
    rw [WeierstrassCurve.map_variableChange, h, map_intCast_map, map_intCast_map]
  have hell : (E.baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  rw [localPolynomial_of_isUnit_disc _ _ hunit _ hE]
  have hq : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (P : ℕ) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  have hpts : Nat.card ((W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
      (IsLocalRing.residue (v.adicCompletionIntegers ℚ))).toAffine.Point =
        Nat.card (W.map (Int.castRingHom (ZMod (P : ℕ)))).toAffine.Point := by
    rw [map_intCast_map, ← card_point_map_ringEquiv e, map_intCast_map]
  rw [hq, hpts]

theorem LFunction_of_not_dvd_disc (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (D : WeierstrassCurve.VariableChange ℚ) (h : D • E = W.map (Int.castRingHom ℚ))
    (p : ℕ) (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ W.Δ) :
    E.LFunction p = (p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k) := by
  have hpoly := localPolynomial_at_prime E W D h ⟨p, hp⟩ hgood
  have hpow : ∀ k, E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) :=
    fun k ↦ LFunction_prime_pow E ⟨p, hp⟩ k
  have hmul : ((1 - Polynomial.C ((p : ℤ) + 1 -
      (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
      (E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
    unfold WeierstrassCurve.localPowerSeries
    rw [hpoly]
    refine PowerSeries.mul_invOfUnit _ 1 ?_
    simp
  obtain ⟨-, h1, hrec⟩ := coeff_of_quadratic_mul_eq_one _ _ _ hmul
  have hp1 : E.LFunction p = (p : ℤ) + 1 -
      (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := by
    have h2 := hpow 1
    rw [pow_one] at h2
    rw [h2, h1]
  refine ⟨hp1, fun k ↦ ?_⟩
  rw [hpow (k + 2), hpow (k + 1), hpow k, hp1]
  exact hrec k

end Rationals

end OMABridge

namespace OMAAE

theorem bridge (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (C : WeierstrassCurve.VariableChange ℚ) (h : C • E = W.map (Int.castRingHom ℚ))
    (p : ℕ) (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ W.Δ) :
    E.LFunction p = (p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - (p : ℤ) * E.LFunction (p ^ k) :=
  OMABridge.LFunction_of_not_dvd_disc E W C h p hp hgood

end OMAAE

namespace OMACM

abbrev E4 : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -4, 0⟩

abbrev W4 : WeierstrassCurve ℤ := ⟨0, 0, 0, -4, 0⟩

noncomputable def cmCoeff (n : ℕ) : ℤ :=
  ∑ v ∈ ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0), v.1

end OMACM

section cmA_piece

namespace OMACM

lemma cmA_discr_E4 : E4.Δ = 4096 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

theorem isElliptic_E4 : E4.IsElliptic :=
  ⟨by rw [cmA_discr_E4]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

end OMACM

end cmA_piece

section cmB_piece

namespace OMACM

theorem cmB_ringChar_ne_two (p : ℕ) (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

theorem cmB_nonsingular_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y : ZMod p) :
    (W4.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - 4 * x := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cmB_ringChar_ne_two p hp2)
  have e1 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₁ = 0 := by simp [WeierstrassCurve.map]
  have e2 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₂ = 0 := by simp [WeierstrassCurve.map]
  have e3 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₃ = 0 := by simp [WeierstrassCurve.map]
  have e4 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₄ = -4 := by simp [WeierstrassCurve.map]
  have e6 : (W4.map (Int.castRingHom (ZMod p))).toAffine.a₆ = 0 := by simp [WeierstrassCurve.map]
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff, e1, e2, e3,
    e4, e6]
  constructor
  · rintro ⟨h, -⟩
    linear_combination h
  · intro h
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨h1, h3⟩ := hcon
    have hy : y = 0 := by
      have : (2 : ZMod p) * y = 0 := by linear_combination h3
      exact (mul_eq_zero.mp this).resolve_left h2
    have hx : x = 0 := by
      have : (2 : ZMod p) ^ 3 * x = 0 := by
        rw [hy] at h
        linear_combination (3 : ZMod p) * h - x * h1
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 h2)
    have : (2 : ZMod p) ^ 2 = 0 := by
      rw [hx] at h1
      linear_combination h1
    exact pow_ne_zero 2 h2 this

section CharSum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem cmB_sum_ite_sq_eq (hF : ringChar F ≠ 2) (a : F) :
    ∑ y : F, (if y ^ 2 = a then (1 : ℤ) else 0) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a, Finset.sum_boole]
  congr 2
  ext y
  simp

theorem cmB_sum_char_odd (hneg : quadraticChar F (-1) = -1) (f : F → F)
    (hf : ∀ x, f (-x) = -f x) : ∑ x : F, quadraticChar F (f x) = 0 := by
  have h : ∑ x : F, quadraticChar F (f x) = -∑ x : F, quadraticChar F (f x) := by
    calc ∑ x : F, quadraticChar F (f x) = ∑ x : F, quadraticChar F (f (-x)) :=
          (Equiv.sum_comp (Equiv.neg F) (fun x => quadraticChar F (f x))).symm
      _ = ∑ x : F, -quadraticChar F (f x) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hf, ← neg_one_mul, map_mul, hneg, neg_one_mul]
      _ = -∑ x : F, quadraticChar F (f x) := Finset.sum_neg_distrib _
  omega

theorem cmB_quadraticChar_sq_eq (a : F) :
    quadraticChar F a ^ 2 = 1 - (if a = 0 then 1 else 0) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [quadraticChar_sq_one ha, if_neg ha, sub_zero]

theorem cmB_sum_quadraticChar_sq :
    ∑ a : F, quadraticChar F a ^ 2 = (Fintype.card F : ℤ) - 1 := by
  simp only [cmB_quadraticChar_sq_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul, mul_one]

theorem cmB_sum_char_mul_add (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ k : F, quadraticChar F (k * (k + c)) = -1 := by
  have h1 : ∀ k : F, quadraticChar F (k * (k + c)) =
      quadraticChar F (1 + c * k⁻¹) - (if k = 0 then 1 else 0) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg hk, sub_zero]
      have : k * (k + c) = k ^ 2 * (1 + c * k⁻¹) := by field_simp
      rw [this, map_mul, quadraticChar_sq_one' hk, one_mul]
  have h2 : ∑ k : F, quadraticChar F (1 + c * k⁻¹) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Equiv.sum_comp ((Equiv.inv F).trans ((Equiv.mulLeft₀ c hc).trans (Equiv.addLeft 1)))
      (fun k => quadraticChar F k)
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib, h2, Finset.sum_ite_eq']
  simp

theorem cmB_sum_char_add_mul_add (hF : ringChar F ≠ 2) (a b : F) :
    ∑ k : F, quadraticChar F ((k + a) * (k + b)) =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  split_ifs with hab
  · subst hab
    rw [← cmB_sum_quadraticChar_sq,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F k ^ 2)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, sq]
    rfl
  · have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    rw [← cmB_sum_char_mul_add hF hc,
      ← Equiv.sum_comp (Equiv.addRight a) (fun k => quadraticChar F (k * (k + (b - a))))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : (k + a) * (k + b) = (Equiv.addRight a) k * ((Equiv.addRight a) k + (b - a)) := by
      simp only [Equiv.coe_addRight]
      ring
    rw [this]

theorem cmB_jac_scale (k : F) {t : F} (ht : t ≠ 0) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + k * t ^ 2)) =
      quadraticChar F t * ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) := by
  rw [Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => quadraticChar F (x * (x ^ 2 + k * t ^ 2)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have : (Equiv.mulLeft₀ t ht) z * ((Equiv.mulLeft₀ t ht) z ^ 2 + k * t ^ 2) =
      t ^ 2 * (t * (z * (z ^ 2 + k))) := by
    simp only [Equiv.mulLeft₀_apply]
    ring
  rw [this, map_mul, map_mul, quadraticChar_sq_one' ht, one_mul]

theorem cmB_jac_zero (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + 0)) = 0 := by
  rw [← quadraticChar_sum_zero hF]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x = 0
  · simp [hx]
  · have : x * (x ^ 2 + 0) = x ^ 2 * x := by ring
    rw [this, map_mul, quadraticChar_sq_one' hx, one_mul]

theorem cmB_ne_zero_of_char {k : F} {ε : ℤ} (hε : ε ≠ 0) (hk : quadraticChar F k = ε) :
    k ≠ 0 := by
  rintro rfl
  rw [quadraticChar_zero] at hk
  exact hε hk.symm

theorem cmB_jac_sq_of_one {k : F} (hk : quadraticChar F k = 1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 := by
  have hk0 : k ≠ 0 := cmB_ne_zero_of_char one_ne_zero hk
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare hk0).mp hk
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hk0 (by simpa using ht)
  have hkt : k = 1 * t ^ 2 := by rw [ht]; ring
  rw [hkt, cmB_jac_scale 1 ht0, mul_pow, quadraticChar_sq_one ht0, one_mul]

theorem cmB_jac_sq_of_neg_one {g k : F} (hg : quadraticChar F g = -1)
    (hk : quadraticChar F k = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
  have hg0 : g ≠ 0 := cmB_ne_zero_of_char (by norm_num) hg
  have hk0 : k ≠ 0 := cmB_ne_zero_of_char (by norm_num) hk
  have h1 : quadraticChar F (k * g) = 1 := by
    rw [map_mul, hg, hk]
    norm_num
  obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hk0 hg0)).mp h1
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hk0 hg0) (by simpa using ht)
  have hu : t * g⁻¹ ≠ 0 := mul_ne_zero ht0 (inv_ne_zero hg0)
  have hkt : k = g * (t * g⁻¹) ^ 2 := by
    field_simp
    rw [ht]
    ring
  rw [hkt, cmB_jac_scale g hu, mul_pow, quadraticChar_sq_one hu, one_mul]

theorem cmB_sum_jac_sq (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  have h1 : ∀ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [add_comm k, add_comm k]
    simp only [map_mul]
    ring
  have h2 : ∀ x : F, ∑ k : F, ∑ y : F,
      quadraticChar F x * quadraticChar F y * quadraticChar F ((k + x ^ 2) * (k + y ^ 2)) =
      ∑ y : F, quadraticChar F x * quadraticChar F y *
        (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, cmB_sum_char_add_mul_add hF]
  have h3 : ∀ x y : F, quadraticChar F x * quadraticChar F y *
      (if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) - 1 else -1) =
      (Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    · have hxx : -x ≠ x := fun h => hx ((Ring.eq_self_iff_eq_zero_of_char_ne_two hF).mp h)
      by_cases hy1 : y = x
      · subst hy1
        rw [if_pos rfl, if_pos rfl, if_neg hxx.symm]
        ring
      · by_cases hy2 : y = -x
        · subst hy2
          rw [if_pos (by ring), if_neg hy1, if_pos rfl]
          ring
        · have hne : ¬ x ^ 2 = y ^ 2 := by
            intro h
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
            · exact hy1 h.symm
            · exact hy2 (by rw [h, neg_neg])
          rw [if_neg hne, if_neg hy1, if_neg hy2]
          ring
  have h4 : ∀ x : F, ∑ y : F, ((Fintype.card F : ℤ) * (quadraticChar F x *
        (((if y = x then 1 else 0) + (if y = -x then 1 else 0)) * quadraticChar F y)) -
      quadraticChar F x * quadraticChar F y) =
      2 * (Fintype.card F : ℤ) * quadraticChar F x ^ 2 -
        quadraticChar F x * ∑ y : F, quadraticChar F y := by
    intro x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 : ∑ y : F, ((if y = x then (1 : ℤ) else 0) + (if y = -x then 1 else 0)) *
        quadraticChar F y = 2 * quadraticChar F x := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [← neg_one_mul x, map_mul, hneg]
      ring
    rw [h5]
    ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm,
    Finset.sum_congr rfl (fun x _ => h2 x),
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h3 x y)),
    Finset.sum_congr rfl (fun x _ => h4 x), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, cmB_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
  ring

theorem cmB_jac_main (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {g : F}
    (hg : quadraticChar F g = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 = 4 * (Fintype.card F : ℤ) := by
  have key : ∀ k : F, 2 * (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (quadraticChar F k ^ 2 + quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (quadraticChar F k ^ 2 - quadraticChar F k) *
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [cmB_jac_zero hF, quadraticChar_zero]
      ring
    · rcases quadraticChar_dichotomy hk with h | h
      · rw [h, cmB_jac_sq_of_one h]
        ring
      · rw [h, cmB_jac_sq_of_neg_one hg h]
        ring
  have hsum : 2 * ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => key k), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      cmB_sum_quadraticChar_sq, quadraticChar_sum_zero hF]
    ring
  rw [cmB_sum_jac_sq hF hneg] at hsum
  have hq : ((Fintype.card F : ℤ) - 1) ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  have h : ((Fintype.card F : ℤ) - 1) * ((∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
        (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2) =
      ((Fintype.card F : ℤ) - 1) * (4 * (Fintype.card F : ℤ)) := by
    linarith
  exact mul_left_cancel₀ hq h

end CharSum

theorem cmB_even_of_sq_add_sq {a b n : ℤ} (h : a ^ 2 + b ^ 2 = 4 * n) : 2 ∣ a ∧ 2 ∣ b := by
  obtain ⟨c, hc⟩ : ∃ c, a = 2 * c + a % 2 := ⟨a / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, b = 2 * d + b % 2 := ⟨b / 2, by omega⟩
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨by omega, by omega⟩
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + d ^ 2 + d - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 - n) = -1 := by linear_combination h
    omega
  · exfalso
    rw [hc, hd, ha, hb] at h
    have h' : 4 * (c ^ 2 + c + d ^ 2 + d - n) = -2 := by linear_combination h
    omega

theorem cmB_exists_sq_add_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = (Fintype.card F : ℤ) ∧
      ∑ x : F, quadraticChar F (x ^ 3 - 4 * x) = -(2 * A) := by
  obtain ⟨g, hg⟩ := quadraticChar_exists_neg_one hF
  have hmain := cmB_jac_main hF hneg hg
  have h4 : quadraticChar F (-4) = 1 := by
    have : (-4 : F) = -1 * 2 ^ 2 := by ring
    rw [this, map_mul, hneg, quadraticChar_sq_one' (Ring.two_ne_zero hF), mul_one]
  have hS : ∑ x : F, quadraticChar F (x ^ 3 - 4 * x) =
      ∑ x : F, quadraticChar F (x * (x ^ 2 + -4)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    ring
  rw [← cmB_jac_sq_of_one h4, ← hS] at hmain
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := cmB_even_of_sq_add_sq hmain
  refine ⟨-A, B, ?_, ?_⟩
  · rw [hA, hB] at hmain
    linarith
  · rw [hA]
    ring

theorem cmB_card_point_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 4 * x) := by
  have hF : ringChar (ZMod p) ≠ 2 := cmB_ringChar_ne_two p hp2
  have e : (W4.map (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - 4 * xy.1} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight (fun xy => cmB_nonsingular_iff p hp2 xy.1 xy.2)))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype]
  push_cast
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ x : ZMod p, ∑ y : ZMod p, (if y ^ 2 = x ^ 3 - 4 * x then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x ^ 3 - 4 * x) + 1 := fun x => cmB_sum_ite_sq_eq hF _
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

theorem card_point_mod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p % 4 = 3 → Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point = p + 1) ∧
    (p % 4 = 1 → ∃ A B : ℤ, A ^ 2 + B ^ 2 = p ∧
      (Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1 - 2 * A) := by
  have hF : ringChar (ZMod p) ≠ 2 := cmB_ringChar_ne_two p hp2
  have hcard := cmB_card_point_eq p hp2
  have hχ : quadraticChar (ZMod p) (-1) = ZMod.χ₄ p := by
    rw [quadraticChar_neg_one hF, ZMod.card]
  constructor
  ·
    intro h3
    have hneg : quadraticChar (ZMod p) (-1) = -1 := by
      rw [hχ, ZMod.χ₄_nat_three_mod_four h3]
    have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 4 * x) = 0 :=
      cmB_sum_char_odd hneg (fun x => x ^ 3 - 4 * x) (fun x => by ring)
    rw [hS, add_zero] at hcard
    exact_mod_cast hcard
  ·
    intro h1
    have hneg : quadraticChar (ZMod p) (-1) = 1 := by
      rw [hχ, ZMod.χ₄_nat_one_mod_four h1]
    obtain ⟨A, B, hAB, hS⟩ := cmB_exists_sq_add_sq hF hneg
    rw [ZMod.card] at hAB
    refine ⟨A, B, hAB, ?_⟩
    rw [hcard, hS]
    ring

end OMACM

end cmB_piece

section cmC_piece

namespace OMACM

section Generic

variable {α : Type*} [DecidableEq α]

theorem cmC_dvd_card_of_blocks (s : Finset α) (orb : α → Finset α) (k : ℕ)
    (hmem : ∀ x ∈ s, x ∈ orb x)
    (hsub : ∀ x ∈ s, orb x ⊆ s)
    (heq : ∀ x ∈ s, ∀ y ∈ orb x, orb y = orb x)
    (hcard : ∀ x ∈ s, k ∣ (orb x).card) : k ∣ s.card := by
  rw [Finset.card_eq_sum_card_image orb s]
  apply Finset.dvd_sum
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  have key : s.filter (fun a => orb a = orb x) = orb x := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hyx⟩
      rw [← hyx]
      exact hmem y hy
    · intro hy
      exact ⟨hsub x hx hy, heq x hx y hy⟩
  rw [key]
  exact hcard x hx

theorem cmC_four_dvd_card_filter (s : Finset α) (n t : α → α)
    (hn : ∀ x, n (n x) = x) (ht : ∀ x, t (t x) = x) (hnt : ∀ x, t (n x) = n (t x))
    (hns : ∀ x ∈ s, n x ∈ s) (hts : ∀ x ∈ s, t x ∈ s)
    (h1 : ∀ x ∈ s, n x ≠ x) (h3 : ∀ x ∈ s, n (t x) ≠ x) :
    4 ∣ (s.filter (fun x => ¬ t x = x)).card := by
  apply cmC_dvd_card_of_blocks _ (fun x => {x, n x, t x, n (t x)})
  · intro x _
    exact Finset.mem_insert_self _ _
  · intro x hx y hy
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨hxs, hxt⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨hxs, hxt⟩
    · refine ⟨hns _ hxs, ?_⟩
      rw [hnt]
      intro h
      apply hxt
      have h' := congrArg n h
      rwa [hn, hn] at h'
    · refine ⟨hts _ hxs, ?_⟩
      rw [ht]
      exact fun h => hxt h.symm
    · refine ⟨hns _ (hts _ hxs), ?_⟩
      rw [hnt, ht]
      intro h
      apply hxt
      have h' := congrArg n h
      rw [hn, hn] at h'
      exact h'.symm
  · intro x _ y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rfl
    · ext z
      simp only [hn, hnt, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext z
      simp only [ht, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext z
      simp only [hn, hnt, ht, Finset.mem_insert, Finset.mem_singleton]
      tauto
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxs, hxt⟩ := hx
    have e : ({x, n x, t x, n (t x)} : Finset α).card = 4 := by
      rw [Finset.card_eq_four]
      refine ⟨x, n x, t x, n (t x), ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · exact fun h => h1 x hxs h.symm
      · exact fun h => hxt h.symm
      · exact fun h => h3 x hxs h.symm
      · intro h
        apply h3 x hxs
        rw [← h, hn]
      · intro h
        apply hxt
        have h' := congrArg n h
        rw [hn, hn] at h'
        exact h'.symm
      · exact fun h => h1 (t x) (hts x hxs) h.symm
    rw [e]

theorem cmC_isSquare_of_sq_mul_eq_sq {F : Type*} [Field F] {a c r : F} (hc : c ≠ 0)
    (h : c ^ 2 * a = r ^ 2) : IsSquare a := by
  refine ⟨r / c, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hc hc)]
  linear_combination h

end Generic

section Field

variable (p : ℕ) [Fact p.Prime]

theorem cmC_two_ne_zero (hp : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h3 := Nat.le_of_dvd (by norm_num) h2
  have h4 := (Fact.out : p.Prime).two_le
  omega

theorem cmC_four_ne_zero (hp : p % 4 = 1) : (4 : ZMod p) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have h : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

theorem cmC_exists_sq_eq_neg_one (hp : p % 4 = 1) : ∃ i : ZMod p, i ^ 2 = -1 ∧ i ≠ 0 := by
  have h := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  obtain ⟨r, hr⟩ := h
  have hr2 : r ^ 2 = -1 := by rw [hr]; ring
  refine ⟨r, hr2, ?_⟩
  rintro rfl
  have h1 : (1 : ZMod p) = 0 := by linear_combination hr2
  exact one_ne_zero h1

theorem cmC_nonsingular_iff (hp : p % 4 = 1) (x y : ZMod p) :
    (W4.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - 4 * x := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.map_a₁, eq_intCast, Int.cast_zero, zero_mul, add_zero,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄, Int.reduceNeg,
    Int.cast_neg, Int.cast_ofNat, neg_mul, WeierstrassCurve.map_a₆, mul_zero, ne_eq, sub_zero]
  constructor
  · rintro ⟨h, _⟩
    rw [h]
    ring
  · intro h
    refine ⟨by rw [h]; ring, ?_⟩
    by_cases hy : y = 0
    · left
      intro h0
      subst hy
      have h32 : (2 : ZMod p) ^ 5 = 0 := by
        linear_combination 9 * x * h - (3 * x ^ 2 - 8) * h0
      exact pow_ne_zero 5 h2 h32
    · right
      intro h'
      apply hy
      have h2y : 2 * y = 0 := by linear_combination h'
      exact (mul_eq_zero.mp h2y).resolve_left h2

theorem cmC_card_point_eq (hp : p % 4 = 1) :
    Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point =
      (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).card + 1 := by
  have e : (W4.map (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {v : ZMod p × ZMod p // v.2 ^ 2 = v.1 ^ 3 - 4 * v.1} :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x, y), (cmC_nonsingular_iff p hp x y).mp h⟩
      invFun := fun o => match o with
        | none => .zero
        | some v => .some v.1.1 v.1.2 ((cmC_nonsingular_iff p hp v.1.1 v.1.2).mpr v.2)
      left_inv := by
        rintro (_ | _) <;> rfl
      right_inv := by
        rintro (_ | _) <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]

theorem cmC_ne_zero_of_sq_eq {x y : ZMod p} (hy : y ^ 2 = x ^ 3 - 4 * x) (hy0 : y ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  apply hy0
  have h : y ^ 2 = 0 := by rw [hy]; ring
  exact (pow_eq_zero_iff two_ne_zero).mp h

theorem cmC_card_filter_zero (hp : p % 4 = 1) :
    ((Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).filter
      (fun v => v.2 = 0)).card = 3 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have key : (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).filter
      (fun v => v.2 = 0) = {((0 : ZMod p), (0 : ZMod p)), (2, 0), (-2, 0)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      have h3 : x * ((x - 2) * (x + 2)) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left
        exact ⟨h4, rfl⟩
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · right
          left
          exact ⟨sub_eq_zero.mp h5, rfl⟩
        · right
          right
          exact ⟨eq_neg_of_add_eq_zero_left h5, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨?_, rfl⟩ <;> ring
  rw [key, Finset.card_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · intro h
    exact h2 (Prod.mk.inj h).1.symm
  · intro h
    have h5 : (0 : ZMod p) = -2 := (Prod.mk.inj h).1
    exact h2 (neg_eq_zero.mp h5.symm)
  · intro h
    have h5 : (2 : ZMod p) = -2 := (Prod.mk.inj h).1
    have h6 : (2 : ZMod p) * 2 = 0 := by linear_combination h5
    exact h2 (mul_self_eq_zero.mp h6)

theorem cmC_card_sol_eq (hp : p % 4 = 1) (S : Finset (ZMod p × ZMod p))
    (hS : ∀ v : ZMod p × ZMod p, v ∈ S ↔ v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0) :
    (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).card =
      3 + S.card := by
  have hSeq : (Finset.univ.filter (fun v : ZMod p × ZMod p => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1)).filter
      (fun v => ¬ v.2 = 0) = S := by
    ext v
    rw [hS, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ne_eq]
  rw [← Finset.card_filter_add_card_filter_not (fun v : ZMod p × ZMod p => v.2 = 0),
    cmC_card_filter_zero p hp, hSeq]

theorem cmC_card_solS_eq (hp : p % 4 = 1) (S : Finset (ZMod p × ZMod p)) (X : Finset (ZMod p))
    (hS : ∀ v : ZMod p × ZMod p, v ∈ S ↔ v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0)
    (hX : ∀ x : ZMod p, x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0) :
    S.card = 2 * X.card := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have hXeq : X = S.image Prod.fst := by
    ext x
    rw [hX, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hy0⟩
      exact ⟨(x, y), (hS (x, y)).mpr ⟨hy, hy0⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, (hS v).mp hv⟩
  rw [hXeq, Finset.card_eq_sum_card_image Prod.fst S, mul_comm]
  apply Finset.sum_const_nat
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  rw [hS] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have key : S.filter (fun a => a.1 = v.1) = {v, (v.1, -v.2)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, hS, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      subst h3
      have h3 : (b - v.2) * (b + v.2) = 0 := by linear_combination h1 - hv1
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left
        exact Prod.ext rfl (sub_eq_zero.mp h4)
      · right
        exact Prod.ext rfl (eq_neg_of_add_eq_zero_left h4)
    · rintro (rfl | h)
      · exact ⟨⟨hv1, hv2⟩, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨⟨?_, neg_ne_zero.mpr hv2⟩, rfl⟩
        rw [← hv1]
        ring
  rw [key]
  apply Finset.card_pair
  intro h
  have h5 : v.2 = -v.2 := congrArg Prod.snd h
  have h6 : 2 * v.2 = 0 := by linear_combination h5
  exact hv2 ((mul_eq_zero.mp h6).resolve_left h2)

theorem cmC_isSquare_iff_mod_eight (hp : p % 4 = 1) (i : ZMod p) (hi : i ^ 2 = -1)
    (hi0 : i ≠ 0) : IsSquare i ↔ p % 8 = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  rw [ZMod.euler_criterion p hi0]
  have hk : p / 2 = 2 * (p / 4) := by omega
  rw [hk, pow_mul, hi]
  constructor
  · intro h
    by_contra hne
    have hodd : Odd (p / 4) := by
      rw [Nat.odd_iff]
      omega
    rw [hodd.neg_one_pow] at h
    apply h2
    linear_combination -h
  · intro h
    have heven : Even (p / 4) := by
      rw [Nat.even_iff]
      omega
    exact heven.neg_one_pow

theorem cmC_card_fixed (hp : p % 4 = 1) (X : Finset (ZMod p))
    (hX : ∀ x : ZMod p, x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0) :
    (X.filter (fun x => -4 / x = x)).card = if p % 8 = 1 then 2 else 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have h4 : (4 : ZMod p) ≠ 0 := cmC_four_ne_zero p hp
  obtain ⟨i, hi, hi0⟩ := cmC_exists_sq_eq_neg_one p hp
  have hsq := cmC_isSquare_iff_mod_eight p hp i hi hi0
  have hmem : ∀ x : ZMod p, x ∈ X.filter (fun x => -4 / x = x) ↔
      (x = 2 * i ∨ x = -(2 * i)) ∧ IsSquare i := by
    intro x
    rw [Finset.mem_filter, hX]
    constructor
    · rintro ⟨⟨y, hy, hy0⟩, hx⟩
      have hx0 : x ≠ 0 := cmC_ne_zero_of_sq_eq p hy hy0
      have hx2 : x ^ 2 = -4 := by
        rw [div_eq_iff hx0] at hx
        linear_combination -hx
      have h3 : (x - 2 * i) * (x + 2 * i) = 0 := by linear_combination hx2 - 4 * hi
      rcases mul_eq_zero.mp h3 with h5 | h5
      · have hx' : x = 2 * i := sub_eq_zero.mp h5
        refine ⟨Or.inl hx', ?_⟩
        subst hx'
        apply cmC_isSquare_of_sq_mul_eq_sq (c := 4) (r := y * i) h4
        linear_combination (-(i ^ 2)) * hy - 8 * i * (i ^ 2 - 2) * hi
      · have hx' : x = -(2 * i) := eq_neg_of_add_eq_zero_left h5
        refine ⟨Or.inr hx', ?_⟩
        subst hx'
        apply cmC_isSquare_of_sq_mul_eq_sq (c := 4) (r := y) h4
        linear_combination -hy + 8 * i * hi
    · rintro ⟨hx, r, hr⟩
      have hr0 : r ≠ 0 := by
        rintro rfl
        apply hi0
        rw [hr]
        ring
      rcases hx with rfl | rfl
      · refine ⟨⟨4 * i * r, ?_, mul_ne_zero (mul_ne_zero h4 hi0) hr0⟩, ?_⟩
        · linear_combination (-16 * i ^ 2) * hr + 8 * i * hi
        · rw [div_eq_iff (mul_ne_zero h2 hi0)]
          linear_combination -4 * hi
      · refine ⟨⟨4 * r, ?_, mul_ne_zero h4 hr0⟩, ?_⟩
        · linear_combination (-16) * hr + 8 * i * hi
        · rw [div_eq_iff (neg_ne_zero.mpr (mul_ne_zero h2 hi0))]
          linear_combination -4 * hi
  by_cases h8 : p % 8 = 1
  · rw [if_pos h8]
    have hs : IsSquare i := hsq.mpr h8
    have key : X.filter (fun x => -4 / x = x) = {2 * i, -(2 * i)} := by
      ext x
      rw [hmem]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
    rw [key]
    apply Finset.card_pair
    intro h
    have h5 : 2 * (2 * i) = 0 := by linear_combination h
    exact hi0 ((mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left h2)).resolve_left h2)
  · rw [if_neg h8]
    have hs : ¬ IsSquare i := fun h => h8 (hsq.mp h)
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact hs ((hmem x).mp hx).2

theorem cmC_four_dvd_card_not_fixed (hp : p % 4 = 1) (X : Finset (ZMod p))
    (hX : ∀ x : ZMod p, x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0) :
    4 ∣ (X.filter (fun x => ¬ -4 / x = x)).card := by
  have h2 : (2 : ZMod p) ≠ 0 := cmC_two_ne_zero p hp
  have h4 : (4 : ZMod p) ≠ 0 := cmC_four_ne_zero p hp
  obtain ⟨i, hi, hi0⟩ := cmC_exists_sq_eq_neg_one p hp
  apply cmC_four_dvd_card_filter X (fun x => -x) (fun x => -4 / x)
  · intro x
    exact neg_neg x
  · intro x
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (neg_ne_zero.mpr h4)]
  · intro x
    ring
  · intro x hx
    rw [hX] at hx ⊢
    obtain ⟨y, hy, hy0⟩ := hx
    refine ⟨i * y, ?_, mul_ne_zero hi0 hy0⟩
    linear_combination y ^ 2 * hi - hy
  · intro x hx
    rw [hX] at hx ⊢
    obtain ⟨y, hy, hy0⟩ := hx
    have hx0 : x ≠ 0 := cmC_ne_zero_of_sq_eq p hy hy0
    have hxu : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    refine ⟨4 * y * x⁻¹ ^ 2, ?_,
      mul_ne_zero (mul_ne_zero h4 hy0) (pow_ne_zero 2 (inv_ne_zero hx0))⟩
    linear_combination 16 * x⁻¹ ^ 4 * hy +
      (16 * x⁻¹ * (x ^ 2 * x⁻¹ ^ 2 + x * x⁻¹ + 1) - 64 * x⁻¹ ^ 3) * hxu
  · intro x hx h
    rw [hX] at hx
    obtain ⟨y, hy, hy0⟩ := hx
    apply cmC_ne_zero_of_sq_eq p hy hy0
    have h5 : 2 * x = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h5).resolve_left h2
  · intro x hx h
    rw [hX] at hx
    obtain ⟨y, hy, hy0⟩ := hx
    have hx0 : x ≠ 0 := cmC_ne_zero_of_sq_eq p hy hy0
    apply hy0
    have hx2 : x ^ 2 = 4 := by
      rw [neg_eq_iff_eq_neg, div_eq_iff hx0] at h
      linear_combination h
    have h5 : y ^ 2 = 0 := by
      rw [hy]
      linear_combination x * hx2
    exact (pow_eq_zero_iff two_ne_zero).mp h5

end Field

theorem card_point_mod_eight (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ((Nat.card (W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) - ((p : ℤ) - 1)) % 8 = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (ZMod p × ZMod p), ∀ v : ZMod p × ZMod p,
      v ∈ S ↔ v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0 :=
    ⟨Finset.univ.filter (fun v => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ∧ v.2 ≠ 0), fun v => by
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ v)⟩
  obtain ⟨X, hX⟩ : ∃ X : Finset (ZMod p), ∀ x : ZMod p,
      x ∈ X ↔ ∃ y : ZMod p, y ^ 2 = x ^ 3 - 4 * x ∧ y ≠ 0 :=
    ⟨S.image Prod.fst, fun x => by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.2, (hS v).mp hv⟩
      · rintro ⟨y, hy⟩
        exact ⟨(x, y), (hS (x, y)).mpr hy, rfl⟩⟩
  have h1 := cmC_card_point_eq p hp
  have h2 := cmC_card_sol_eq p hp S hS
  have h3 := cmC_card_solS_eq p hp S X hS hX
  have h4 := cmC_four_dvd_card_not_fixed p hp X hX
  have h5 := cmC_card_fixed p hp X hX
  have h6 := Finset.card_filter_add_card_filter_not (s := X) (fun x => -4 / x = x)
  obtain ⟨m, hm⟩ := h4
  split_ifs at h5 with h8 <;> omega

end OMACM

end cmC_piece

section cmD_piece

namespace OMACM

lemma cmD_mod_mul {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) (hc : c % 4 = 1)
    (hd : d % 2 = 0) : (a * c + -1 * b * d) % 4 = 1 ∧ (a * d + b * c) % 2 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ k, c = 4 * k + 1 := ⟨c / 4, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have h1 : (4 * a' + 1) * (4 * c' + 1) + -1 * (2 * b') * (2 * d')
      = 4 * (4 * (a' * c') + a' + c' - b' * d') + 1 := by ring
  have h2 : (4 * a' + 1) * (2 * d') + 2 * b' * (4 * c' + 1)
      = 2 * (4 * (a' * d') + d' + 4 * (b' * c') + b') := by ring
  rw [h1, h2]
  constructor <;> omega

lemma cmD_mod_cancel {a b c d : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0)
    (h1 : (a * c + -1 * b * d) % 4 = 1) (h2 : (a * d + b * c) % 2 = 0) :
    c % 4 = 1 ∧ d % 2 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  have e2 : (4 * a' + 1) * d + 2 * b' * c = 2 * (2 * (a' * d) + b' * c) + d := by ring
  rw [e2] at h2
  have hd : d % 2 = 0 := by omega
  obtain ⟨d', rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
  have e1 : (4 * a' + 1) * c + -1 * (2 * b') * (2 * d') = 4 * (a' * c - b' * d') + c := by ring
  rw [e1] at h1
  exact ⟨by omega, hd⟩

lemma cmD_mod_norm {a b : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) :
    (a * a - -1 * b * b) % 4 = 1 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
  have e : (4 * a' + 1) * (4 * a' + 1) - -1 * (2 * b') * (2 * b')
      = 4 * (4 * (a' * a') + 2 * a' + b' * b') + 1 := by ring
  rw [e]
  omega

lemma cmD_mod_parity {a b : ℤ} (h : (a * a - -1 * b * b) % 2 = 1) :
    (a % 2 = 1 ∧ b % 2 = 0) ∨ (a % 2 = 0 ∧ b % 2 = 1) := by
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · exfalso
    obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
    have e : (2 * a') * (2 * a') - -1 * (2 * b') * (2 * b')
        = 2 * (2 * (a' * a') + 2 * (b' * b')) := by ring
    rw [e] at h
    omega
  · exact Or.inr ⟨ha, hb⟩
  · exact Or.inl ⟨ha, hb⟩
  · exfalso
    obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    have e : (2 * a' + 1) * (2 * a' + 1) - -1 * (2 * b' + 1) * (2 * b' + 1)
        = 2 * (2 * (a' * a') + 2 * a' + 2 * (b' * b') + 2 * b' + 1) := by ring
    rw [e] at h
    omega

noncomputable def cmDSet (n : ℕ) : Finset GaussianInt :=
  (((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0)).image
    (fun v : ℤ × ℤ ↦ (⟨v.1, v.2⟩ : GaussianInt))

lemma cmD_mem_set {n : ℕ} {α : GaussianInt} :
    α ∈ cmDSet n ↔ α.norm = n ∧ α.re % 4 = 1 ∧ α.im % 2 = 0 := by
  unfold cmDSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, h1, h2, h3⟩, rfl⟩
    refine ⟨?_, h2, h3⟩
    rw [Zsqrtd.norm_def]
    simp only
    linarith
  · rintro ⟨h1, h2, h3⟩
    rw [Zsqrtd.norm_def] at h1
    have ha : α.re ≤ α.re ^ 2 := Int.le_self_sq _
    have ha' : -α.re ≤ α.re ^ 2 := by
      have h := Int.le_self_sq (-α.re)
      rwa [neg_sq] at h
    have hb : α.im ≤ α.im ^ 2 := Int.le_self_sq _
    have hb' : -α.im ≤ α.im ^ 2 := by
      have h := Int.le_self_sq (-α.im)
      rwa [neg_sq] at h
    have hra : 0 ≤ α.re ^ 2 := sq_nonneg _
    have hrb : 0 ≤ α.im ^ 2 := sq_nonneg _
    have hn : α.re ^ 2 + α.im ^ 2 = n := by linarith
    refine ⟨α.re, α.im, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hn, h2, h3⟩, rfl⟩ <;> linarith

lemma cmD_coeff_eq_sum (n : ℕ) : cmCoeff n = ∑ α ∈ cmDSet n, α.re := by
  unfold cmCoeff cmDSet
  rw [Finset.sum_image]
  intro x _ y _ h
  exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)

noncomputable def cmDSum (n : ℕ) : GaussianInt := ∑ α ∈ cmDSet n, α

lemma cmD_re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Zsqrtd.re_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

lemma cmD_im_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Zsqrtd.im_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]

lemma cmD_sum_re (n : ℕ) : (cmDSum n).re = cmCoeff n := by
  rw [cmD_coeff_eq_sum, cmDSum, cmD_re_sum]

lemma cmD_star_mem {n : ℕ} {α : GaussianInt} (h : α ∈ cmDSet n) : star α ∈ cmDSet n := by
  rw [cmD_mem_set] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [Zsqrtd.norm_conj]; exact h1, h2, ?_⟩
  rw [Zsqrtd.im_star]
  omega

lemma cmD_sum_im (n : ℕ) : (cmDSum n).im = 0 := by
  rw [cmDSum, cmD_im_sum]
  have h : ∑ α ∈ cmDSet n, (star α).im = ∑ α ∈ cmDSet n, α.im := by
    refine Finset.sum_nbij' (fun α => star α) (fun α => star α) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact cmD_star_mem ha
    · intro a ha
      exact cmD_star_mem ha
    · intro a _
      exact star_star a
    · intro a _
      exact star_star a
    · intro a _
      rfl
  simp only [Zsqrtd.im_star, Finset.sum_neg_distrib] at h
  omega

lemma cmD_set_eq_empty {n : ℕ} (h : n % 4 ≠ 1) : cmDSet n = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro α hα
  rw [cmD_mem_set] at hα
  obtain ⟨h1, h2, h3⟩ := hα
  have h4 := cmD_mod_norm h2 h3
  rw [← Zsqrtd.norm_def, h1] at h4
  omega

lemma cmD_coeff_eq_zero {n : ℕ} (h : n % 4 ≠ 1) : cmCoeff n = 0 := by
  rw [cmD_coeff_eq_sum, cmD_set_eq_empty h, Finset.sum_empty]

lemma cmD_norm_eq_one_iff (u : GaussianInt) : u.norm = 1 ↔ IsUnit u :=
  Zsqrtd.norm_eq_one_iff' (by norm_num) u

lemma cmD_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h := (cmD_norm_eq_one_iff u).mpr hu
  rw [Zsqrtd.norm_def] at h
  obtain ⟨a, b⟩ := u
  simp only at h
  have ha1 : a * a ≤ 1 := by nlinarith [mul_self_nonneg b]
  have hb1 : b * b ≤ 1 := by nlinarith [mul_self_nonneg a]
  have ha2 : -1 ≤ a := by nlinarith
  have ha3 : a ≤ 1 := by nlinarith
  have hb2 : -1 ≤ b := by nlinarith
  have hb3 : b ≤ 1 := by nlinarith
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inl rfl)
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd h (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd h (by norm_num)
  · exact Or.inl rfl
  · exact absurd h (by norm_num)

lemma cmD_eq_of_associated {α β : GaussianInt} (h : Associated α β) (ha1 : α.re % 4 = 1)
    (ha2 : α.im % 2 = 0) (hb1 : β.re % 4 = 1) (hb2 : β.im % 2 = 0) : α = β := by
  obtain ⟨u, rfl⟩ := h
  rcases cmD_unit_cases u.isUnit with hu | hu | hu | hu
  · rw [hu, mul_one]
  · exfalso
    rw [hu] at hb1
    simp only [mul_neg, mul_one, Zsqrtd.re_neg] at hb1
    omega
  · exfalso
    rw [hu] at hb1
    simp only [Zsqrtd.re_mul] at hb1
    omega
  · exfalso
    rw [hu] at hb1
    simp only [Zsqrtd.re_mul] at hb1
    omega

lemma cmD_exists_unit {α : GaussianInt} (h : α.norm % 2 = 1) :
    ∃ u : GaussianInt, IsUnit u ∧ (u * α).re % 4 = 1 ∧ (u * α).im % 2 = 0 := by
  rw [Zsqrtd.norm_def] at h
  have hI : IsUnit (⟨0, 1⟩ : GaussianInt) := (cmD_norm_eq_one_iff _).mp rfl
  have hI' : IsUnit (⟨0, -1⟩ : GaussianInt) := (cmD_norm_eq_one_iff _).mp rfl
  rcases cmD_mod_parity h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases (by omega : α.re % 4 = 1 ∨ α.re % 4 = 3) with h4 | h4
    · refine ⟨1, isUnit_one, ?_, ?_⟩
      · rw [one_mul]
        exact h4
      · rw [one_mul]
        exact hb
    · refine ⟨-1, isUnit_one.neg, ?_, ?_⟩
      · simp only [neg_mul, one_mul, Zsqrtd.re_neg]
        omega
      · simp only [neg_mul, one_mul, Zsqrtd.im_neg]
        omega
  · rcases (by omega : α.im % 4 = 1 ∨ α.im % 4 = 3) with h4 | h4
    · refine ⟨⟨0, -1⟩, hI', ?_, ?_⟩
      · simp only [Zsqrtd.re_mul]
        omega
      · simp only [Zsqrtd.im_mul]
        omega
    · refine ⟨⟨0, 1⟩, hI, ?_, ?_⟩
      · simp only [Zsqrtd.re_mul]
        omega
      · simp only [Zsqrtd.im_mul]
        omega

lemma cmD_set_one : cmDSet 1 = {1} := by
  ext α
  rw [cmD_mem_set, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : IsUnit α := (cmD_norm_eq_one_iff α).mp (by rw [h1, Nat.cast_one])
    exact cmD_eq_of_associated (α := α) (β := 1) (associated_one_iff_isUnit.mpr hu) h2 h3
      rfl rfl
  · rintro rfl
    exact ⟨by rw [Zsqrtd.norm_one, Nat.cast_one], rfl, rfl⟩

lemma cmD_sum_one : cmDSum 1 = 1 := by
  rw [cmDSum, cmD_set_one, Finset.sum_singleton]

lemma cmD_mul_mem {m n : ℕ} {β γ : GaussianInt} (hβ : β ∈ cmDSet m) (hγ : γ ∈ cmDSet n) :
    β * γ ∈ cmDSet (m * n) := by
  rw [cmD_mem_set] at hβ hγ ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := hγ
  have h4 := cmD_mod_mul h2 h3 k2 k3
  refine ⟨?_, ?_, ?_⟩
  · rw [Zsqrtd.norm_mul, h1, k1, Nat.cast_mul]
  · rw [Zsqrtd.re_mul]
    exact h4.1
  · rw [Zsqrtd.im_mul]
    exact h4.2

lemma cmD_mem_of_mul_mem {k m : ℕ} {β γ : GaussianInt} (hβ : β ∈ cmDSet k)
    (h : β * γ ∈ cmDSet (k * m)) : γ ∈ cmDSet m := by
  rw [cmD_mem_set] at hβ h ⊢
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨k1, k2, k3⟩ := h
  have hk4 : (k : ℤ) % 4 = 1 := by
    rw [← h1, Zsqrtd.norm_def]
    exact cmD_mod_norm h2 h3
  have hk0 : (k : ℤ) ≠ 0 := by omega
  rw [Zsqrtd.re_mul] at k2
  rw [Zsqrtd.im_mul] at k3
  have hM := cmD_mod_cancel h2 h3 k2 k3
  refine ⟨?_, hM.1, hM.2⟩
  rw [Zsqrtd.norm_mul, h1, Nat.cast_mul] at k1
  exact mul_left_cancel₀ hk0 k1

lemma cmD_pow_mem {n : ℕ} {β : GaussianInt} (hβ : β ∈ cmDSet n) (k : ℕ) :
    β ^ k ∈ cmDSet (n ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, cmD_set_one]
    exact Finset.mem_singleton_self 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact cmD_mul_mem ih hβ

lemma cmD_norm_gcd {m n : ℕ} (h : m.Coprime n) {α : GaussianInt}
    (hα : α.norm = (m : ℤ) * n) : (EuclideanDomain.gcd α (m : GaussianInt)).norm = m := by
  have h1 : EuclideanDomain.gcd α (m : GaussianInt) ∣ α := EuclideanDomain.gcd_dvd_left _ _
  have h2 : EuclideanDomain.gcd α (m : GaussianInt) ∣ (m : GaussianInt) :=
    EuclideanDomain.gcd_dvd_right _ _
  have hgxy := EuclideanDomain.gcd_eq_gcd_ab α (m : GaussianInt)
  generalize EuclideanDomain.gcdA α (m : GaussianInt) = x at hgxy
  generalize EuclideanDomain.gcdB α (m : GaussianInt) = y at hgxy
  generalize EuclideanDomain.gcd α (m : GaussianInt) = g at h1 h2 hgxy ⊢
  have h3 : g.norm ∣ (m : ℤ) * n := by
    obtain ⟨c, hc⟩ := h1
    rw [← hα, hc, Zsqrtd.norm_mul]
    exact Dvd.intro _ rfl
  have h4 : g.norm ∣ (m : ℤ) * m := by
    obtain ⟨c, hc⟩ := h2
    have hm : ((m : GaussianInt)).norm = (m : ℤ) * m := Zsqrtd.norm_natCast m
    rw [← hm, hc, Zsqrtd.norm_mul]
    exact Dvd.intro _ rfl
  have h5 : g.norm ∣ (m : ℤ) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
    have e : (m : ℤ) = u * ((m : ℤ) * m) + v * ((m : ℤ) * n) := by
      linear_combination (-(m : ℤ)) * huv
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left h4 u) (Dvd.dvd.mul_left h3 v)
  have h6 : (m : ℤ) ∣ g.norm := by
    rw [← Zsqrtd.intCast_dvd_intCast (d := -1), Zsqrtd.norm_eq_mul_conj]
    have hαα : α * star α = (m : GaussianInt) * n := by
      rw [← Zsqrtd.norm_eq_mul_conj, hα]
      push_cast
      ring
    refine ⟨(n : GaussianInt) * (x * star x) + α * x * star y + y * star α * star x
      + m * (y * star y), ?_⟩
    rw [hgxy, star_add, star_mul, star_mul, star_natCast]
    push_cast
    linear_combination (x * star x) * hαα
  exact Int.dvd_antisymm (GaussianInt.norm_nonneg g) (Int.natCast_nonneg m) h5 h6

lemma cmD_exists_factor {m n : ℕ} (h : m.Coprime n) {α : GaussianInt}
    (hα : α ∈ cmDSet (m * n)) : ∃ β ∈ cmDSet m, ∃ γ ∈ cmDSet n, β * γ = α := by
  have hα' := cmD_mem_set.mp hα
  obtain ⟨h1, h2, h3⟩ := hα'
  have h1' : α.norm = (m : ℤ) * n := by rw [h1, Nat.cast_mul]
  have hnorm4 : α.norm % 4 = 1 := by
    rw [Zsqrtd.norm_def]
    exact cmD_mod_norm h2 h3
  have hg := cmD_norm_gcd h h1'
  have hgdvd : EuclideanDomain.gcd α (m : GaussianInt) ∣ α :=
    EuclideanDomain.gcd_dvd_left _ _
  generalize EuclideanDomain.gcd α (m : GaussianInt) = g at hg hgdvd
  have hmn : ((m : ℤ) * n) % 4 = 1 := by
    rw [← h1']
    exact hnorm4
  have hm2 : (m : ℤ) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (m : ℤ) with hm | hm
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, (m : ℤ) = 2 * k := ⟨m / 2, by omega⟩
      rw [hk] at hmn
      have e : 2 * k * n = 2 * (k * n) := by ring
      rw [e] at hmn
      omega
    · exact hm
  obtain ⟨u, hu, hu1, hu2⟩ := cmD_exists_unit (α := g) (by rw [hg]; exact hm2)
  have hβ : u * g ∈ cmDSet m := by
    rw [cmD_mem_set]
    refine ⟨?_, hu1, hu2⟩
    rw [Zsqrtd.norm_mul, hg, (cmD_norm_eq_one_iff u).mpr hu, one_mul]
  obtain ⟨γ, hγ⟩ := (hu.mul_left_dvd).mpr hgdvd
  rw [hγ] at hα
  exact ⟨u * g, hβ, γ, cmD_mem_of_mul_mem hβ hα, hγ.symm⟩

lemma cmD_isCoprime {m n : ℕ} (h : m.Coprime n) {β γ : GaussianInt} (hβ : β.norm = m)
    (hγ : γ.norm = n) : IsCoprime β γ := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  refine ⟨(u : GaussianInt) * star β, (v : GaussianInt) * star γ, ?_⟩
  have h1 : β * star β = ((m : ℤ) : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hβ]
  have h2 : γ * star γ = ((n : ℤ) : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hγ]
  have h3 : ((u * m + v * n : ℤ) : GaussianInt) = 1 := by rw [huv, Int.cast_one]
  push_cast at h1 h2 h3
  linear_combination (u : GaussianInt) * h1 + (v : GaussianInt) * h2 + h3

lemma cmD_factor_unique {m n : ℕ} (h : m.Coprime n) {β β' γ γ' : GaussianInt}
    (hβ : β ∈ cmDSet m) (hβ' : β' ∈ cmDSet m) (hγ : γ ∈ cmDSet n) (hγ' : γ' ∈ cmDSet n)
    (he : β * γ = β' * γ') : β = β' ∧ γ = γ' := by
  rw [cmD_mem_set] at hβ hβ' hγ hγ'
  have h1 : β ∣ β' := (cmD_isCoprime h hβ.1 hγ'.1).dvd_of_dvd_mul_right ⟨γ, he.symm⟩
  have h2 : β' ∣ β := (cmD_isCoprime h hβ'.1 hγ.1).dvd_of_dvd_mul_right ⟨γ', he⟩
  have h3 : β = β' :=
    cmD_eq_of_associated (associated_of_dvd_dvd h1 h2) hβ.2.1 hβ.2.2 hβ'.2.1 hβ'.2.2
  refine ⟨h3, ?_⟩
  subst h3
  have hβ0 : β ≠ 0 := by
    rintro rfl
    have h4 := hβ.2.1
    rw [Zsqrtd.re_zero] at h4
    omega
  exact mul_left_cancel₀ hβ0 he

lemma cmD_sum_mul {m n : ℕ} (h : m.Coprime n) : cmDSum (m * n) = cmDSum m * cmDSum n := by
  have himg : cmDSet (m * n) = (cmDSet m ×ˢ cmDSet n).image
      (fun q : GaussianInt × GaussianInt => q.1 * q.2) := by
    ext α
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hα
      obtain ⟨β, hβ, γ, hγ, e⟩ := cmD_exists_factor h hα
      exact ⟨β, γ, ⟨hβ, hγ⟩, e⟩
    · rintro ⟨β, γ, ⟨hβ, hγ⟩, rfl⟩
      exact cmD_mul_mem hβ hγ
  unfold cmDSum
  rw [himg, Finset.sum_image, Finset.sum_product, Finset.sum_mul_sum]
  rintro ⟨β, γ⟩ hq ⟨β', γ'⟩ hq' he
  rw [Finset.mem_coe, Finset.mem_product] at hq hq'
  obtain ⟨e1, e2⟩ := cmD_factor_unique h hq.1 hq'.1 hq.2 hq'.2 he
  exact Prod.ext e1 e2

lemma cmD_sum_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (j : ℕ) :
    cmDSum (p ^ (j + 2)) = -(p : GaussianInt) * cmDSum (p ^ j) := by
  have hfact : Fact p.Prime := Fact.mk hp
  have hprime : Prime (p : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
  have hpp : -(p : GaussianInt) ∈ cmDSet (p * p) := by
    rw [cmD_mem_set]
    refine ⟨?_, ?_, ?_⟩
    · rw [Zsqrtd.norm_neg, Zsqrtd.norm_natCast, Nat.cast_mul]
    · rw [Zsqrtd.re_neg, Zsqrtd.re_natCast]
      omega
    · rw [Zsqrtd.im_neg, Zsqrtd.im_natCast]
      omega
  have hpow : p ^ (j + 2) = p * p * p ^ j := by ring
  have himg : cmDSet (p ^ (j + 2)) =
      (cmDSet (p ^ j)).image (fun β => -(p : GaussianInt) * β) := by
    ext α
    rw [Finset.mem_image]
    constructor
    · intro hα
      have hα' := cmD_mem_set.mp hα
      have hdvd : (p : GaussianInt) ∣ α * star α := by
        rw [← Zsqrtd.norm_eq_mul_conj, hα'.1]
        push_cast
        exact Dvd.intro (p ^ (j + 1) : GaussianInt) (by ring)
      have hdvd' : (p : GaussianInt) ∣ α := by
        rcases hprime.dvd_or_dvd hdvd with hd | hd
        · exact hd
        · have e : ((p : ℤ) : GaussianInt) = (p : GaussianInt) := Int.cast_natCast p
          rw [← e, Zsqrtd.intCast_dvd] at hd ⊢
          rw [Zsqrtd.re_star, Zsqrtd.im_star, dvd_neg] at hd
          exact hd
      obtain ⟨β, hβ⟩ := hdvd'
      refine ⟨-β, ?_, by rw [hβ]; ring⟩
      have e : α = -(p : GaussianInt) * -β := by rw [hβ]; ring
      rw [e, hpow] at hα
      exact cmD_mem_of_mul_mem hpp hα
    · rintro ⟨β, hβ, rfl⟩
      rw [hpow]
      exact cmD_mul_mem hpp hβ
  unfold cmDSum
  rw [himg, Finset.sum_image, Finset.mul_sum]
  intro x _ y _ hxy
  exact mul_left_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hxy

lemma cmD_prime_of_norm {p : ℕ} (hp : p.Prime) {w : GaussianInt} (h : w.norm = p) :
    Prime w := by
  apply Irreducible.prime
  rw [irreducible_iff]
  constructor
  · intro hu
    have h1 := (cmD_norm_eq_one_iff w).mpr hu
    rw [h] at h1
    exact hp.ne_one (by exact_mod_cast h1)
  · intro a b hab
    have hn : a.norm * b.norm = p := by rw [← Zsqrtd.norm_mul, ← hab, h]
    have hn' : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← Int.natAbs_mul, hn, Int.natAbs_natCast]
    rcases Nat.Prime.eq_one_or_self_of_dvd hp _ (Dvd.intro _ hn') with h1 | h1
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h1)
    · right
      rw [h1] at hn'
      have h2 : b.norm.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hn', mul_one])
      exact Zsqrtd.norm_eq_one_iff.mp h2

lemma cmD_not_star_dvd {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) :
    ¬ star w ∣ w := by
  intro hdvd
  have hw' := cmD_star_mem hw
  rw [cmD_mem_set] at hw hw'
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn : (star w).norm * c.norm = (p : ℤ) * 1 := by
    rw [← Zsqrtd.norm_mul, ← hc, hw.1, mul_one]
  rw [hw'.1] at hn
  have hc1 : c.norm = 1 := mul_left_cancel₀ hp0 hn
  have hu : IsUnit c := (cmD_norm_eq_one_iff c).mp hc1
  have hassoc : Associated (star w) w := ⟨hu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  have heq := cmD_eq_of_associated hassoc hw'.2.1 hw'.2.2 hw.2.1 hw.2.2
  have him : w.im = 0 := by
    have e := congrArg Zsqrtd.im heq
    rw [Zsqrtd.im_star] at e
    omega
  have hnorm := hw.1
  rw [Zsqrtd.norm_def, him] at hnorm
  have hsq : IsSquare (p : ℤ) := ⟨w.re, by linarith⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare hsq

lemma cmD_set_succ {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) (k : ℕ) :
    cmDSet (p ^ (k + 1)) =
      insert (w ^ (k + 1)) ((cmDSet (p ^ k)).image (fun β => star w * β)) := by
  have hs : star w ∈ cmDSet p := cmD_star_mem hw
  have hsprime : Prime (star w) := cmD_prime_of_norm hp (cmD_mem_set.mp hs).1
  have hwpow : w ^ (k + 1) ∈ cmDSet (p ^ (k + 1)) := cmD_pow_mem hw (k + 1)
  have hws : w * star w = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, (cmD_mem_set.mp hw).1]
    exact Int.cast_natCast p
  ext α
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hα
    by_cases hdvd : star w ∣ α
    · right
      obtain ⟨β, rfl⟩ := hdvd
      rw [pow_succ'] at hα
      exact ⟨β, cmD_mem_of_mul_mem hs hα, rfl⟩
    · left
      have hα' := cmD_mem_set.mp hα
      have hpow : star w ^ (k + 1) ∣ α * star α := by
        rw [← Zsqrtd.norm_eq_mul_conj, hα'.1]
        push_cast
        rw [← hws, mul_pow]
        exact Dvd.intro_left _ rfl
      have h1 : star w ^ (k + 1) ∣ star α := hsprime.pow_dvd_of_dvd_mul_left _ hdvd hpow
      obtain ⟨c, hc⟩ := h1
      have h2 : α = w ^ (k + 1) * star c := by
        have e := congrArg star hc
        rw [star_star, star_mul', star_pow, star_star] at e
        exact e
      have hpk : ((p : ℤ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hwpow' := cmD_mem_set.mp hwpow
      have hn : (w ^ (k + 1)).norm * (star c).norm = (p : ℤ) ^ (k + 1) * 1 := by
        rw [← Zsqrtd.norm_mul, ← h2, hα'.1]
        push_cast
        ring
      rw [hwpow'.1] at hn
      push_cast at hn
      have hc1 : (star c).norm = 1 := mul_left_cancel₀ hpk hn
      have hu : IsUnit (star c) := (cmD_norm_eq_one_iff _).mp hc1
      have hassoc : Associated (w ^ (k + 1)) α :=
        ⟨hu.unit, by rw [IsUnit.unit_spec]; exact h2.symm⟩
      exact (cmD_eq_of_associated hassoc hwpow'.2.1 hwpow'.2.2 hα'.2.1 hα'.2.2).symm
  · rintro (rfl | ⟨β, hβ, rfl⟩)
    · exact hwpow
    · rw [pow_succ']
      exact cmD_mul_mem hs hβ

lemma cmD_sum_succ {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) (k : ℕ) :
    cmDSum (p ^ (k + 1)) = w ^ (k + 1) + star w * cmDSum (p ^ k) := by
  have hs : star w ∈ cmDSet p := cmD_star_mem hw
  have hsprime : Prime (star w) := cmD_prime_of_norm hp (cmD_mem_set.mp hs).1
  have hnotin : w ^ (k + 1) ∉ (cmDSet (p ^ k)).image (fun β => star w * β) := by
    rw [Finset.mem_image]
    rintro ⟨β, -, hβ⟩
    exact cmD_not_star_dvd hp hw (hsprime.dvd_of_dvd_pow ⟨β, hβ.symm⟩)
  have hinj : Set.InjOn (fun β => star w * β) (cmDSet (p ^ k) : Set GaussianInt) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hsprime.ne_zero hxy
  unfold cmDSum
  rw [cmD_set_succ hp hw k, Finset.sum_insert hnotin, Finset.sum_image hinj, Finset.mul_sum]

lemma cmD_sum_prime {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) :
    cmDSum p = w + star w := by
  have hs := cmD_sum_succ hp hw 0
  rw [zero_add, pow_one, pow_one, pow_zero, cmD_sum_one, mul_one] at hs
  exact hs

lemma cmD_sum_rec {p : ℕ} (hp : p.Prime) {w : GaussianInt} (hw : w ∈ cmDSet p) (k : ℕ) :
    cmDSum (p ^ (k + 2)) =
      (w + star w) * cmDSum (p ^ (k + 1)) - (p : GaussianInt) * cmDSum (p ^ k) := by
  have h1 : cmDSum (p ^ (k + 2)) = w ^ (k + 2) + star w * cmDSum (p ^ (k + 1)) :=
    cmD_sum_succ hp hw (k + 1)
  have h2 := cmD_sum_succ hp hw k
  have h3 : w * star w = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, (cmD_mem_set.mp hw).1]
    exact Int.cast_natCast p
  linear_combination h1 + (-w) * h2 - cmDSum (p ^ k) * h3

lemma cmD_exists_mem_prime {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) : ∃ w, w ∈ cmDSet p := by
  have hfact : Fact p.Prime := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hnorm : (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt).norm = p := by
    rw [Zsqrtd.norm_def]
    simp only
    have e : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = p := by rw [hab]
    push_cast at e
    linarith
  obtain ⟨u, hu, hu1, hu2⟩ :=
    cmD_exists_unit (α := ⟨(a : ℤ), (b : ℤ)⟩) (by rw [hnorm]; omega)
  refine ⟨u * ⟨(a : ℤ), (b : ℤ)⟩, ?_⟩
  rw [cmD_mem_set]
  refine ⟨?_, hu1, hu2⟩
  rw [Zsqrtd.norm_mul, hnorm, (cmD_norm_eq_one_iff u).mpr hu, one_mul]

theorem cmCoeff_one : cmCoeff 1 = 1 := by
  rw [← cmD_sum_re, cmD_sum_one, Zsqrtd.re_one]

theorem cmCoeff_mul {m n : ℕ} (h : m.Coprime n) : cmCoeff (m * n) = cmCoeff m * cmCoeff n := by
  rw [← cmD_sum_re, ← cmD_sum_re, ← cmD_sum_re, cmD_sum_mul h, Zsqrtd.re_mul, cmD_sum_im]
  ring

theorem cmCoeff_two_pow (j : ℕ) : cmCoeff (2 ^ (j + 1)) = 0 := by
  apply cmD_coeff_eq_zero
  rw [pow_succ]
  omega

theorem cmCoeff_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    cmCoeff (p ^ (j + 2)) = cmCoeff p * cmCoeff (p ^ (j + 1)) - (p : ℤ) * cmCoeff (p ^ j) := by
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact absurd h2 hp2
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · obtain ⟨w, hw⟩ := cmD_exists_mem_prime hp h1
    rw [← cmD_sum_re, ← cmD_sum_re, ← cmD_sum_re, ← cmD_sum_re, cmD_sum_rec hp hw j,
      cmD_sum_prime hp hw]
    simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_star,
      Zsqrtd.im_star, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    ring
  · have h0 : cmCoeff p = 0 := cmD_coeff_eq_zero (by omega)
    rw [h0, zero_mul, zero_sub, ← cmD_sum_re, ← cmD_sum_re, cmD_sum_three hp h3 j]
    simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_natCast,
      Zsqrtd.im_natCast]
    ring

theorem cmCoeff_prime_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) : cmCoeff p = 0 := by
  have _ := hp
  apply cmD_coeff_eq_zero
  omega

theorem cmCoeff_prime_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) (A B : ℤ) (hA : A % 4 = 1)
    (hB : B % 2 = 0) (h : A ^ 2 + B ^ 2 = p) : cmCoeff p = 2 * A := by
  have _ := h1
  have hw : (⟨A, B⟩ : GaussianInt) ∈ cmDSet p := by
    rw [cmD_mem_set]
    refine ⟨?_, hA, hB⟩
    rw [Zsqrtd.norm_def]
    simp only
    linarith
  rw [← cmD_sum_re, cmD_sum_prime hp hw]
  simp only [Zsqrtd.re_add, Zsqrtd.re_star]
  ring

end OMACM

end cmD_piece

section cmE_piece

namespace OMACME

section PrimePowers

open IsDedekindDomain NumberField ArithmeticFunction

theorem mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  exact OMABridge.mul_apply_prime_pow f g hp k
theorem one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  exact OMABridge.one_apply_prime_pow hp j
theorem mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  exact OMABridge.mul_apply_prime_pow_of_trivial f g hp hg k
theorem prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  exact OMABridge.prod_apply_prime_pow_of_trivial f hp s h j
theorem ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  exact OMABridge.ofPowerSeries_apply_prime_pow_of_ne hp hq hne F hF j
theorem card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  exact OMABridge.card_residueField v
theorem northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  exact OMABridge.northcott_card
theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  exact OMABridge.LFunction_prime_pow E p k
end PrimePowers

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

section MinimalInvariance

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma val_u_eq_one_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 := by
  set v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have h1 : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    by_contra hlt
    push Not at hlt
    have hle := hW.val_Δ_maximal.2 (inferInstance : IsIntegral R (C • W))
      (by simpa [one_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul] using hle) hlt
  have h2 : valuation_Δ_aux R W ≤ valuation_Δ_aux R (C • W) := by
    by_contra hlt
    push Not at hlt
    have hinv : IsIntegral R (C⁻¹ • (C • W)) := by
      simpa [inv_smul_smul] using (inferInstance : IsIntegral R W)
    have hle := hCW.val_Δ_maximal.2 hinv (by simpa [one_smul, inv_smul_smul] using hlt.le)
    exact not_lt_of_ge (by simpa [one_smul, inv_smul_smul] using hle) hlt
  have hΔ : v (C • W).Δ = v W.Δ := by
    have heq : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm h1 h2)
    simpa [valuation_Δ_aux_eq_of_isIntegral] using heq
  have hΔ0 : v W.Δ ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (W.isElliptic_iff.mp hE).ne_zero
  have hpow : (v (C.u : K))⁻¹ ^ 12 = 1 := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀] at hΔ
    exact mul_right_cancel₀ hΔ0 (by rw [hΔ, one_mul])
  have hpow' : v (C.u : K) ^ 12 = 1 := inv_eq_one.mp (by rw [← inv_pow]; exact hpow)
  rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
  · exfalso
    have : v (C.u : K) ^ 12 < 1 ^ 12 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [hpow', one_pow] at this
    exact lt_irrefl _ this
  · exact heq
  · exfalso
    have : (1 : WithZero (Multiplicative ℤ)) ^ 12 < v (C.u : K) ^ 12 :=
      pow_lt_pow_left₀ hgt zero_le (by norm_num)
    rw [hpow', one_pow] at this
    exact lt_irrefl _ this

theorem localPolynomial_eq_one_of_isMinimal (V : WeierstrassCurve K) [V.IsElliptic]
    (W : WeierstrassCurve K) [IsMinimal R W]
    (hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ < 1)
    (hc₄ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄ < 1)
    (D : VariableChange K) (h : D • V = W) :
    V.localPolynomial R = 1 := by
  have hell : W.IsElliptic := by
    rw [← h]
    infer_instance
  have hEq : V.minimal R = ((V.exists_isMinimal R).choose * D⁻¹) • W := by
    rw [← h, mul_smul, inv_smul_smul]
    rfl
  have key : ∀ (W₂ : WeierstrassCurve K) [IsMinimal R W₂],
      W₂ = ((V.exists_isMinimal R).choose * D⁻¹) • W →
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.Δ < 1 ∧
        valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.c₄ < 1 := by
    intro W₂ _ hW₂
    subst hW₂
    have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((((V.exists_isMinimal R).choose * D⁻¹).u : Kˣ) : K) = 1 :=
      val_u_eq_one_of_isMinimal (R := R) (W := W) (C := (V.exists_isMinimal R).choose * D⁻¹)
    constructor
    · rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
        one_pow, one_mul]
      exact hΔ
    · rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
        one_pow, one_mul]
      exact hc₄
  obtain ⟨h1, h2⟩ := key (V.minimal R) hEq
  unfold WeierstrassCurve.localPolynomial
  rw [if_neg (fun hg => h1.ne hg.goodReduction),
    if_neg (fun hs => h2.ne hs.multiplicativeReduction),
    if_neg (fun hm => h2.ne hm.multiplicativeReduction)]

lemma not_isUnit_iff_two_dvd (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) (x : R) :
    ¬ IsUnit x ↔ (2 : R) ∣ x := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, h2, Ideal.mem_span_singleton]

lemma isUnit_c₄_or_sixteen_dvd_c₄ (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₁ : WeierstrassCurve R) : IsUnit W₁.c₄ ∨ (16 : R) ∣ W₁.c₄ := by
  by_cases ha : IsUnit W₁.a₁
  · left
    by_contra hc
    obtain ⟨d, hd⟩ := (not_isUnit_iff_two_dvd h2 _).mp hc
    have h4 : ¬ IsUnit (W₁.a₁ ^ 4) := by
      rw [not_isUnit_iff_two_dvd h2]
      refine ⟨d - 4 * W₁.a₁ ^ 2 * W₁.a₂ - 8 * W₁.a₂ ^ 2 + 24 * W₁.a₄ + 12 * W₁.a₁ * W₁.a₃, ?_⟩
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hd
      linear_combination hd
    exact h4 (ha.pow 4)
  · right
    obtain ⟨a, ha'⟩ := (not_isUnit_iff_two_dvd h2 _).mp ha
    refine ⟨(a ^ 2 + W₁.a₂) ^ 2 - 3 * (W₁.a₄ + a * W₁.a₃), ?_⟩
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha']
    ring

end MinimalInvariance

section Rationals

open IsDedekindDomain NumberField

lemma maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) : ℕ) :
        v.adicCompletionIntegers ℚ)} := by
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  set e : v.adicCompletionIntegers ℚ ≃+*
      ℤ_[((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton,
    ← MulEquiv.isUnit_map (f := e), ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← map_natCast e, map_dvd_iff]

lemma maximalIdeal_adicCompletionIntegers_symm (P : Nat.Primes) :
    IsLocalRing.maximalIdeal
      ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) =
      Ideal.span {(((P : ℕ) : ℕ) : (Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)} := by
  have h := maximalIdeal_adicCompletionIntegers (Rat.HeightOneSpectrum.primesEquiv.symm P)
  rwa [Equiv.apply_symm_apply] at h

lemma maximalIdeal_two :
    IsLocalRing.maximalIdeal
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = Ideal.span {2} := by
  have h := maximalIdeal_adicCompletionIntegers_symm ⟨2, Nat.prime_two⟩
  rw [h, Nat.cast_ofNat]

end Rationals

end OMACME

end cmE_piece

section cmF_piece

namespace OMACM

noncomputable def cmF_fiber (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0)

lemma cmF_coeff_eq (n : ℕ) : cmCoeff n = ∑ v ∈ cmF_fiber n, v.1 := rfl

lemma cmF_mem_fiber {n : ℕ} {v : ℤ × ℤ} :
    v ∈ cmF_fiber n ↔ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0 := by
  unfold cmF_fiber
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    have h1 : v.1 ^ 2 ≤ n := by nlinarith [sq_nonneg v.2, h.1]
    have h2 : v.2 ^ 2 ≤ n := by nlinarith [sq_nonneg v.1, h.1]
    have h3 : v.1 ≤ v.1 ^ 2 := Int.le_self_sq v.1
    have h4 : -v.1 ≤ v.1 ^ 2 := by
      have := Int.le_self_sq (-v.1)
      rwa [neg_sq] at this
    have h5 : v.2 ≤ v.2 ^ 2 := Int.le_self_sq v.2
    have h6 : -v.2 ≤ v.2 ^ 2 := by
      have := Int.le_self_sq (-v.2)
      rwa [neg_sq] at this
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma cmF_natAbs_fst_mem {n : ℕ} {v : ℤ × ℤ} (hv : v ∈ cmF_fiber n) :
    v.1.natAbs ∈ Finset.Icc 1 (Nat.sqrt n) := by
  rw [cmF_mem_fiber] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  rw [Finset.mem_Icc]
  refine ⟨by omega, ?_⟩
  rw [Nat.le_sqrt]
  have h4 : (v.1.natAbs : ℤ) * v.1.natAbs ≤ n := by
    rw [Int.natAbs_mul_self']
    nlinarith [sq_nonneg v.2]
  exact_mod_cast h4

lemma cmF_card_fiber_le (n : ℕ) : (cmF_fiber n).card ≤ 2 * Nat.sqrt n := by
  have h := Finset.card_le_card_of_injOn (s := cmF_fiber n)
    (t := Finset.Icc 1 (Nat.sqrt n) ×ˢ Finset.range 2)
    (fun v : ℤ × ℤ ↦ (v.1.natAbs, if 0 ≤ v.2 then 0 else 1))
    (fun v hv ↦ by
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      refine ⟨cmF_natAbs_fst_mem hv, ?_⟩
      split_ifs <;> norm_num)
    (by
      intro v hv w hw hvw
      simp only [Finset.mem_coe, cmF_mem_fiber] at hv hw
      simp only [Prod.mk.injEq] at hvw
      obtain ⟨h1, h2⟩ := hvw
      have e1 : v.1 = w.1 := by omega
      have e2 : v.2 ^ 2 = w.2 ^ 2 := by
        have := hv.1
        have := hw.1
        rw [e1] at *
        linarith
      have e3 : v.2 = w.2 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp e2 with h | h
        · exact h
        · split_ifs at h2 <;> omega
      exact Prod.ext e1 e3)
  rw [Finset.card_product, Nat.card_Icc, Finset.card_range] at h
  omega

theorem abs_cmCoeff_le (n : ℕ) : |cmCoeff n| ≤ 3 * n := by
  rw [cmF_coeff_eq]
  have h1 : |∑ v ∈ cmF_fiber n, v.1| ≤ ∑ v ∈ cmF_fiber n, |v.1| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ v ∈ cmF_fiber n, |v.1| ≤ ∑ _v ∈ cmF_fiber n, (Nat.sqrt n : ℤ) := by
    apply Finset.sum_le_sum
    intro v hv
    have := cmF_natAbs_fst_mem hv
    rw [Finset.mem_Icc] at this
    have h3 : (v.1.natAbs : ℤ) ≤ Nat.sqrt n := by exact_mod_cast this.2
    rw [Int.abs_eq_natAbs]
    exact h3
  have h3 : ∑ _v ∈ cmF_fiber n, (Nat.sqrt n : ℤ) = (cmF_fiber n).card * (Nat.sqrt n : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h4 : ((cmF_fiber n).card : ℤ) * (Nat.sqrt n : ℤ) ≤ 2 * n := by
    have h5 := cmF_card_fiber_le n
    have h6 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h7 : (cmF_fiber n).card * Nat.sqrt n ≤ 2 * n := by
      calc (cmF_fiber n).card * Nat.sqrt n ≤ (2 * Nat.sqrt n) * Nat.sqrt n :=
            Nat.mul_le_mul_right _ h5
        _ = 2 * (Nat.sqrt n * Nat.sqrt n) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left _ h6
    exact_mod_cast h7
  have h8 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  linarith

lemma cmF_hasSum_theta1_odd {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℤ ↦ (4 * (k : ℝ) + 1) * Real.exp (-Real.pi * (4 * (k : ℝ) + 1) ^ 2 * x))
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x)) := by
  have h := (HurwitzZeta.hasSum_int_oddKernel (1 / 4) (x := 16 * x) (by positivity)).mul_left 4
  refine h.congr_fun fun k ↦ ?_
  rw [show -Real.pi * ((k : ℝ) + 1 / 4) ^ 2 * (16 * x) =
    -Real.pi * (4 * (k : ℝ) + 1) ^ 2 * x by ring]
  ring

end OMACM

end cmF_piece

section cmG_piece

namespace OMACM

lemma cmG_mellin_entire_of_fe {F : ℝ → ℂ} (hcont : ContinuousOn F (Set.Ioi 0))
    (hfe : ∀ x : ℝ, 0 < x → F (1 / x) = ((x ^ (2 : ℝ) : ℝ) : ℂ) * F x)
    (htop : ∀ r : ℝ, Asymptotics.IsBigO Filter.atTop F (fun x : ℝ => x ^ r)) :
    Differentiable ℂ (mellin F) ∧ ∀ s : ℂ, MellinConvergent F s := by
  let P : WeakFEPair ℂ :=
    { f := F
      g := F
      k := 2
      ε := 1
      f₀ := 0
      g₀ := 0
      hf_int := hcont.locallyIntegrableOn measurableSet_Ioi
      hg_int := hcont.locallyIntegrableOn measurableSet_Ioi
      hk := two_pos
      hε := one_ne_zero
      h_feq := fun x hx => by simpa using hfe x hx
      hf_top := fun r => by simpa using htop r
      hg_top := fun r => by simpa using htop r }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  refine ⟨?_, fun s => ?_⟩
  · have h := hP.differentiable_Λ
    rw [hP.Λ_eq] at h
    exact h
  · exact (hP.hasMellin s).1

end OMACM

end cmG_piece

section cmH_piece

namespace OMACM

lemma cmH_summable_lattice {k : ℝ} (hk : 2 < k) :
    Summable (fun v : ℤ × ℤ ↦ ‖![v.1, v.2]‖ ^ (-k)) :=
  ((finTwoArrowEquiv ℤ).symm.summable_iff).mpr (EisensteinSeries.summable_one_div_norm_rpow hk)

lemma cmH_norm_sq_le (a b : ℤ) : ‖![a, b]‖ ^ 2 ≤ ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  have ha : ((a.natAbs : ℕ) : ℝ) ^ 2 = (a : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hb : ((b.natAbs : ℕ) : ℝ) ^ 2 = (b : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [EisensteinSeries.norm_eq_max_natAbs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow]
  rcases max_choice a.natAbs b.natAbs with h | h
  · rw [h, ha]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [h, hb]
    exact le_add_of_nonneg_left (sq_nonneg _)

lemma cmH_abs_div_le {σ : ℝ} (hσ : 0 ≤ σ) {a b : ℤ} {n : ℕ} (h : a ^ 2 + b ^ 2 = (n : ℤ)) :
    ((|a| : ℤ) : ℝ) / (n : ℝ) ^ σ ≤ ‖![a, b]‖ ^ (-(2 * σ - 1)) := by
  have hM0 : 0 ≤ ‖![a, b]‖ := norm_nonneg _
  have haM : ((|a| : ℤ) : ℝ) ≤ ‖![a, b]‖ := EisensteinSeries.abs_le_left_of_norm b a
  have hM2 : ‖![a, b]‖ ^ 2 ≤ (n : ℝ) := by
    have h2 := cmH_norm_sq_le a b
    rw [h] at h2
    exact_mod_cast h2
  rcases hM0.eq_or_lt with hM | hM
  ·
    have ha0 : ((|a| : ℤ) : ℝ) ≤ 0 := by rw [hM]; exact haM
    exact (div_nonpos_of_nonpos_of_nonneg ha0 (Real.rpow_nonneg (Nat.cast_nonneg n) σ)).trans
      (Real.rpow_nonneg hM0 _)
  ·
    have hpow : ‖![a, b]‖ ^ (2 * σ) ≤ (n : ℝ) ^ σ := by
      rw [Real.rpow_mul hM0, Real.rpow_two]
      exact Real.rpow_le_rpow (sq_nonneg _) hM2 hσ
    have hpos : 0 < ‖![a, b]‖ ^ (2 * σ) := Real.rpow_pos_of_pos hM _
    have hEq : ‖![a, b]‖ ^ (-(2 * σ - 1)) = ‖![a, b]‖ / ‖![a, b]‖ ^ (2 * σ) := by
      rw [show -(2 * σ - 1) = 1 - 2 * σ by ring, Real.rpow_sub hM, Real.rpow_one]
    rw [hEq]
    exact div_le_div₀ hM0 haM hpos hpow

lemma cmH_abs_sum_div_le {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (S : Finset (ℤ × ℤ))
    (hS : ∀ v ∈ S, v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)) :
    ((|∑ v ∈ S, v.1| : ℤ) : ℝ) / (n : ℝ) ^ σ ≤ ∑ v ∈ S, ‖![v.1, v.2]‖ ^ (-(2 * σ - 1)) := by
  have h1 : ((|∑ v ∈ S, v.1| : ℤ) : ℝ) ≤ ∑ v ∈ S, ((|v.1| : ℤ) : ℝ) := by
    rw [← Int.cast_sum, Int.cast_le]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ((|∑ v ∈ S, v.1| : ℤ) : ℝ) / (n : ℝ) ^ σ
      ≤ (∑ v ∈ S, ((|v.1| : ℤ) : ℝ)) / (n : ℝ) ^ σ :=
        div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = ∑ v ∈ S, ((|v.1| : ℤ) : ℝ) / (n : ℝ) ^ σ := Finset.sum_div _ _ _
    _ ≤ ∑ v ∈ S, ‖![v.1, v.2]‖ ^ (-(2 * σ - 1)) :=
        Finset.sum_le_sum (fun v hv ↦ cmH_abs_div_le hσ (hS v hv))

lemma cmH_summable_fiber_sums {k : ℝ} (hk : 2 < k) (S : ℕ → Finset (ℤ × ℤ))
    (hS : ∀ n, ∀ v ∈ S n, v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)) :
    Summable (fun n : ℕ ↦ ∑ v ∈ S n, ‖![v.1, v.2]‖ ^ (-k)) := by
  have hG := cmH_summable_lattice hk
  have hG0 : ∀ v : ℤ × ℤ, 0 ≤ ‖![v.1, v.2]‖ ^ (-k) :=
    fun v ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hdisj : ∀ N : ℕ, Set.PairwiseDisjoint (↑(Finset.range N)) S := by
    intro N i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    exact hij (Nat.cast_injective (R := ℤ) ((hS i v hvi).symm.trans (hS j v hvj)))
  refine summable_of_sum_range_le (c := ∑' v : ℤ × ℤ, ‖![v.1, v.2]‖ ^ (-k))
    (fun n ↦ Finset.sum_nonneg (fun v _ ↦ hG0 v)) (fun N ↦ ?_)
  rw [← Finset.sum_biUnion (hdisj N)]
  exact hG.sum_le_tsum _ (fun v _ ↦ hG0 v)

lemma cmH_mem_filter (n : ℕ) :
    ∀ v ∈ ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
      (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0),
      v.1 ^ 2 + v.2 ^ 2 = (n : ℤ) :=
  fun _ hv ↦ (Finset.mem_filter.mp hv).2.1

theorem lseriesSummable_cmCoeff {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ ((cmCoeff n : ℤ) : ℂ)) s := by
  have hσ : 0 ≤ s.re := by linarith
  have hk : (2 : ℝ) < 2 * s.re - 1 := by linarith
  refine Summable.of_norm_bounded (cmH_summable_fiber_sums hk _ cmH_mem_filter) (fun n ↦ ?_)
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · exact Finset.sum_nonneg (fun v _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  · rw [Complex.norm_intCast, ← Int.cast_abs]
    exact cmH_abs_sum_div_le hσ _ (cmH_mem_filter n)

end OMACM

end cmH_piece

namespace OMACM

theorem cmCoeff_zero : cmCoeff 0 = 0 := by
  unfold cmCoeff
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  obtain ⟨-, h, h4, -⟩ := Finset.mem_filter.mp hv
  have h0 : v.1 = 0 := by
    have h' : v.1 ^ 2 + v.2 ^ 2 = 0 := by exact_mod_cast h
    nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  rw [h0] at h4
  norm_num at h4

theorem W4_map_eq : W4.map (Int.castRingHom ℚ) = E4 := by
  ext <;> simp [W4]

theorem W4_Δ : W4.Δ = 4096 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

theorem not_dvd_W4_Δ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ W4.Δ := by
  rw [W4_Δ]
  intro h
  have h' : p ∣ 2 ^ 12 := by
    have : (p : ℤ) ∣ ((2 ^ 12 : ℕ) : ℤ) := by simpa using h
    exact Int.natCast_dvd_natCast.mp this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))

theorem LFunction_E4_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : E4.LFunction p = cmCoeff p := by
  haveI := isElliptic_E4
  haveI : Fact p.Prime := ⟨hp⟩
  have hb := (OMAAE.bridge E4 W4 1 (by rw [one_smul, W4_map_eq]) p hp (not_dvd_W4_Δ hp hp2)).1
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have h2 := hp.eq_one_or_self_of_dvd 2
    have : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · exact absurd ((h2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm hp2
      · exact h
    omega
  rcases hmod with h1 | h3
  · obtain ⟨A, B, hAB, hN⟩ := (card_point_mod p hp2).2 h1
    have h8 := card_point_mod_eight p h1
    rw [hN] at h8
    have hA4 : A % 4 = 1 := by omega
    have hp1 : (p : ℤ) % 4 = 1 := by omega
    have hB2 : B % 2 = 0 := by
      have hA2 : A % 2 = 1 := by omega
      have hsq : (A ^ 2 + B ^ 2) % 2 = 1 := by rw [hAB]; omega
      rcases Int.emod_two_eq_zero_or_one B with hB | hB
      · exact hB
      · exfalso
        have e1 : A ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hA2]; norm_num
        have e2 : B ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hB]; norm_num
        omega
    rw [hb, hN, cmCoeff_prime_one hp h1 A B hA4 hB2 hAB]
    ring
  · have hN := (card_point_mod p hp2).1 h3
    rw [hb, hN, cmCoeff_prime_three hp h3]
    push_cast
    ring

end OMACM

namespace OMACM2

def cm2Weight (a b : ℤ) : ℤ :=
  if b % 8 = 0 then a else if b % 8 = 4 then -a else if b % 8 = 2 then -b else b

noncomputable def cm2Coeff (n : ℕ) : ℤ :=
  ∑ v ∈ ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = n ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0), cm2Weight v.1 v.2

end OMACM2

section cm2B_piece

namespace OMACM2

section CharSum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem cm2B_sum_char_odd (hneg : quadraticChar F (-1) = -1) (f : F → F)
    (hf : ∀ x, f (-x) = -f x) : ∑ x : F, quadraticChar F (f x) = 0 := by
  exact OMACM.cmB_sum_char_odd hneg f hf
theorem cm2B_quadraticChar_sq_eq (a : F) :
    quadraticChar F a ^ 2 = 1 - (if a = 0 then 1 else 0) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [quadraticChar_sq_one ha, if_neg ha, sub_zero]

theorem cm2B_sum_quadraticChar_sq :
    ∑ a : F, quadraticChar F a ^ 2 = (Fintype.card F : ℤ) - 1 := by
  exact OMACM.cmB_sum_quadraticChar_sq
theorem cm2B_sum_char_mul_add (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ k : F, quadraticChar F (k * (k + c)) = -1 := by
  exact OMACM.cmB_sum_char_mul_add hF hc
theorem cm2B_sum_char_add_mul_add (hF : ringChar F ≠ 2) (a b : F) :
    ∑ k : F, quadraticChar F ((k + a) * (k + b)) =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  exact OMACM.cmB_sum_char_add_mul_add hF a b
theorem cm2B_jac_scale (k : F) {t : F} (ht : t ≠ 0) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + k * t ^ 2)) =
      quadraticChar F t * ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) := by
  exact OMACM.cmB_jac_scale k ht
theorem cm2B_jac_zero (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F (x * (x ^ 2 + 0)) = 0 := by
  exact OMACM.cmB_jac_zero hF
theorem cm2B_ne_zero_of_char {k : F} {ε : ℤ} (hε : ε ≠ 0) (hk : quadraticChar F k = ε) :
    k ≠ 0 := by
  rintro rfl
  rw [quadraticChar_zero] at hk
  exact hε hk.symm

theorem cm2B_jac_sq_of_one {k : F} (hk : quadraticChar F k = 1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 := by
  exact OMACM.cmB_jac_sq_of_one hk
theorem cm2B_jac_sq_of_neg_one {g k : F} (hg : quadraticChar F g = -1)
    (hk : quadraticChar F k = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 := by
  exact OMACM.cmB_jac_sq_of_neg_one hg hk
theorem cm2B_sum_jac_sq (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∑ k : F, (∑ x : F, quadraticChar F (x * (x ^ 2 + k))) ^ 2 =
      2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  exact OMACM.cmB_sum_jac_sq hF hneg
theorem cm2B_jac_main (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {g : F}
    (hg : quadraticChar F g = -1) :
    (∑ x : F, quadraticChar F (x * (x ^ 2 + 1))) ^ 2 +
      (∑ x : F, quadraticChar F (x * (x ^ 2 + g))) ^ 2 = 4 * (Fintype.card F : ℤ) := by
  exact OMACM.cmB_jac_main hF hneg hg
end CharSum

theorem cm2B_even_of_sq_add_sq {a b n : ℤ} (h : a ^ 2 + b ^ 2 = 4 * n) : 2 ∣ a ∧ 2 ∣ b := by
  exact OMACM.cmB_even_of_sq_add_sq h
theorem cm2B_exists_sq_add_sq_jac {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {k : F} (hk : k ≠ 0) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = (Fintype.card F : ℤ) ∧
      ∑ x : F, quadraticChar F (x * (x ^ 2 + k)) = -(2 * A) := by
  rcases quadraticChar_dichotomy hk with h | h
  ·
    obtain ⟨g, hg⟩ := quadraticChar_exists_neg_one hF
    have hmain := cm2B_jac_main hF hneg hg
    rw [← cm2B_jac_sq_of_one h] at hmain
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := cm2B_even_of_sq_add_sq hmain
    refine ⟨-A, B, ?_, ?_⟩
    · rw [hA, hB] at hmain
      linarith
    · rw [hA]
      ring
  ·
    have hmain := cm2B_jac_main hF hneg h
    obtain ⟨⟨B, hB⟩, ⟨A, hA⟩⟩ := cm2B_even_of_sq_add_sq hmain
    refine ⟨-A, B, ?_, ?_⟩
    · rw [hA, hB] at hmain
      linarith
    · rw [hA]
      ring

end OMACM2

end cm2B_piece

section cm2C_piece

namespace OMACM2

theorem cm2C_ringChar_ne_two (p : ℕ) (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

theorem cm2C_nonsingular_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) (x y : ZMod p) :
    ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod p))).toAffine.Nonsingular
      x y ↔ y ^ 2 = x ^ 3 - (d : ZMod p) * x := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (cm2C_ringChar_ne_two p hp2)
  have e1 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₁ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e2 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₂ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e3 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₃ = 0 := map_zero (Int.castRingHom (ZMod p))
  have e4 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₄ = -(d : ZMod p) := Int.cast_neg d
  have e6 : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.a₆ = 0 := map_zero (Int.castRingHom (ZMod p))
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff, e1, e2, e3,
    e4, e6]
  constructor
  · rintro ⟨h, -⟩
    linear_combination h
  · intro h
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨h1, h3⟩ := hcon
    have hy : y = 0 := by
      have : (2 : ZMod p) * y = 0 := by linear_combination h3
      exact (mul_eq_zero.mp this).resolve_left h2
    have hx : x = 0 := by
      have : (2 : ZMod p) * (d : ZMod p) * x = 0 := by
        rw [hy] at h
        linear_combination (3 : ZMod p) * h - x * h1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hd)
    have : (d : ZMod p) = 0 := by
      rw [hx] at h1
      linear_combination h1
    exact hd this

theorem cm2C_sum_ite_sq_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a : F) :
    ∑ y : F, (if y ^ 2 = a then (1 : ℤ) else 0) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a, Finset.sum_boole]
  congr 2
  ext y
  rw [Finset.mem_filter, Set.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ y, h⟩⟩

theorem cm2C_card_point_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) :
    (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) := by
  have hF : ringChar (ZMod p) ≠ 2 := cm2C_ringChar_ne_two p hp2
  have e : ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - (d : ZMod p) * xy.1} :=
    (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight
        (fun xy => cm2C_nonsingular_iff p hp2 d hd xy.1 xy.2)))
  rw [Nat.card_congr e, Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.cast_add, Nat.cast_one, Finset.natCast_card_filter, Fintype.sum_prod_type]
  have h1 : ∀ x : ZMod p,
      ∑ y : ZMod p, (if y ^ 2 = x ^ 3 - (d : ZMod p) * x then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) + 1 := fun x => cm2C_sum_ite_sq_eq hF _
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

theorem cm2C_sum_pow_eq {F : Type*} [Field F] [Fintype F] (k : ℕ) (hk : k ≠ 0) :
    ∑ x : F, x ^ k = if Fintype.card F - 1 ∣ k then -1 else 0 := by
  classical
  let φ : Fˣ ↪ F := ⟨fun x ↦ x, Units.val_injective⟩
  have hφ : Finset.univ.map φ = Finset.univ \ {(0 : F)} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, φ, Function.Embedding.coeFn_mk]
    exact isUnit_iff_ne_zero
  calc ∑ x : F, x ^ k = ∑ x ∈ Finset.univ \ {(0 : F)}, x ^ k := by
        rw [← Finset.sum_sdiff ({0} : Finset F).subset_univ, Finset.sum_singleton, zero_pow hk,
          add_zero]
    _ = ∑ x : Fˣ, (x ^ k : F) := by
        rw [← hφ, Finset.sum_map]
        rfl
    _ = if Fintype.card F - 1 ∣ k then -1 else 0 := FiniteField.sum_pow_units F k

theorem cm2C_sum_cubic_pow {F : Type*} [Field F] [Fintype F] (D : F) (e : ℕ)
    (hq : Fintype.card F = 4 * e + 1) :
    ∑ x : F, (x ^ 3 - D * x) ^ (2 * e) = -(((2 * e).choose e : ℕ) : F) * (-D) ^ e := by
  have he : 0 < e := by
    have := Fintype.one_lt_card (α := F)
    omega
  have h1 : ∀ x : F, (x ^ 3 - D * x) ^ (2 * e) = ∑ j ∈ Finset.range (2 * e + 1),
      (((2 * e).choose j : ℕ) : F) * (-D) ^ (2 * e - j) * x ^ (2 * e + 2 * j) := by
    intro x
    have hx : x ^ 3 - D * x = x * (x ^ 2 + -D) := by ring
    rw [hx, mul_pow, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add, pow_mul x 2 j]
    ring
  have h2 : ∀ j ∈ Finset.range (2 * e + 1), ∑ x : F,
      (((2 * e).choose j : ℕ) : F) * (-D) ^ (2 * e - j) * x ^ (2 * e + 2 * j) =
      if j = e then -(((2 * e).choose e : ℕ) : F) * (-D) ^ e else 0 := by
    intro j hj
    have hj' : j ≤ 2 * e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum, cm2C_sum_pow_eq _ (by omega), hq, Nat.add_sub_cancel]
    by_cases hje : j = e
    · subst hje
      have hdvd : 4 * j ∣ 2 * j + 2 * j := ⟨1, by omega⟩
      have hsub : 2 * j - j = j := by omega
      rw [if_pos rfl, if_pos hdvd, hsub]
      ring
    · have hdvd : ¬ 4 * e ∣ 2 * e + 2 * j := by
        rintro ⟨c, hc⟩
        rcases c with _ | _ | c
        · omega
        · omega
        · have : 4 * e * 2 ≤ 4 * e * (c + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      rw [if_neg hje, if_neg hdvd, mul_zero]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm, Finset.sum_congr rfl h2,
    Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]

theorem cm2C_trace_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (d : ℤ) (hd : (d : ZMod p) ≠ 0) :
    ((((p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ZMod p)) =
      (((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) *
        (-(d : ZMod p)) ^ ((p - 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := cm2C_ringChar_ne_two p hp2
  have hq : Fintype.card (ZMod p) = 4 * ((p - 1) / 4) + 1 := by
    rw [ZMod.card]
    omega
  have hsum : ((∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) : ℤ) : ZMod p) =
      -(((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) *
        (-(d : ZMod p)) ^ ((p - 1) / 4) := by
    rw [Int.cast_sum, ← cm2C_sum_cubic_pow (d : ZMod p) ((p - 1) / 4) hq]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [quadraticChar_eq_pow_of_char_ne_two' hF, ZMod.card]
    congr 1
    omega
  have hsub : (p : ℤ) + 1 - ((p : ℤ) + 1 +
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x)) =
      -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) := by ring
  rw [cm2C_card_point_eq p hp2 d hd, hsub, Int.cast_neg, hsum]
  ring

end OMACM2

end cm2C_piece

section cm2K_piece

namespace OMACM2

theorem cm2K_two_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h3 := Nat.le_of_dvd (by norm_num) h2
  have h4 := (Fact.out : p.Prime).two_le
  omega

theorem cm2K_five_le (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) : 5 ≤ p := by
  have h2 := (Fact.out : p.Prime).two_le
  omega

theorem cm2K_eq_of_dvd_sub {p : ℕ} (hp5 : 5 ≤ p) {x y u v : ℤ} (hx : x ^ 2 + y ^ 2 = p)
    (hu : u ^ 2 + v ^ 2 = p) (hd : (p : ℤ) ∣ x - u) : x = u := by
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℤ) ≤ p := by linarith
  have hlt : (x - u) ^ 2 < (p : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (x + u), sq_nonneg y, sq_nonneg v]
  have habs : |x - u| < (p : ℤ) := abs_lt_of_sq_lt_sq hlt hp0
  have h0 : x - u = 0 := Int.eq_zero_of_abs_lt_dvd hd habs
  linarith

theorem cm2K_eq_of_intCast_eq {p : ℕ} (hp5 : 5 ≤ p) {x y u v : ℤ} (hx : x ^ 2 + y ^ 2 = p)
    (hu : u ^ 2 + v ^ 2 = p) (hd : (x : ZMod p) = (u : ZMod p)) : x = u := by
  apply cm2K_eq_of_dvd_sub hp5 hx hu
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hd, sub_self]

theorem cm2K_eq_neg_of_intCast_eq_neg {p : ℕ} (hp5 : 5 ≤ p) {x y u v : ℤ}
    (hx : x ^ 2 + y ^ 2 = p) (hu : u ^ 2 + v ^ 2 = p) (hd : (x : ZMod p) = -(u : ZMod p)) :
    x = -u := by
  have hu' : (-u) ^ 2 + v ^ 2 = (p : ℤ) := by
    rw [← hu]
    ring
  apply cm2K_eq_of_intCast_eq hp5 hx hu'
  rw [hd, Int.cast_neg]

end OMACM2

end cm2K_piece

section cm2F_piece

namespace OMACM2

section cm2F_PrimePowers

open IsDedekindDomain NumberField ArithmeticFunction

theorem cm2F_mul_apply_prime_pow {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ x ∈ Finset.range (k + 1), f (p ^ x) * g (p ^ (k - x)) := by
  exact OMABridge.mul_apply_prime_pow f g hp k
theorem cm2F_one_apply_prime_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (1 : ArithmeticFunction R) (p ^ j) = if j = 0 then 1 else 0 := by
  exact OMABridge.one_apply_prime_pow hp j
theorem cm2F_mul_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R]
    (f g : ArithmeticFunction R) {p : ℕ} (hp : p.Prime)
    (hg : ∀ j, g (p ^ j) = if j = 0 then 1 else 0) (k : ℕ) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [cm2F_mul_apply_prime_pow f g hp, Finset.sum_eq_single k]
  · rw [Nat.sub_self, hg 0, if_pos rfl, mul_one]
  · intro b hb hbk
    have hlt : b < k + 1 := Finset.mem_range.mp hb
    rw [hg, if_neg (by omega), mul_zero]
  · intro h
    simp at h

theorem cm2F_prod_apply_prime_pow_of_trivial {R : Type*} [CommSemiring R] {ι : Type*}
    (f : ι → ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, f i (p ^ j) = if j = 0 then 1 else 0) (j : ℕ) :
    (∏ i ∈ s, f i) (p ^ j) = if j = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using cm2F_one_apply_prime_pow (R := R) hp j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, cm2F_mul_apply_prime_pow_of_trivial _ _ hp
      (fun j ↦ ih (fun i' hi' ↦ h i' (Finset.mem_insert_of_mem hi')) j)]
    exact h i (Finset.mem_insert_self i s) j

theorem cm2F_ofPowerSeries_apply_prime_pow_of_ne {R : Type*} [CommSemiring R] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (F : PowerSeries R)
    (hF : F.constantCoeff = 1) (j : ℕ) :
    ofPowerSeries q F (p ^ j) = if j = 0 then 1 else 0 := by
  exact OMABridge.ofPowerSeries_apply_prime_pow_of_ne hp hq hne F hF j
theorem cm2F_card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  exact OMABridge.card_residueField v
theorem cm2F_northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simp only [cm2F_card_residueField]
  refine ⟨fun n ↦ ?_⟩
  exact (Set.finite_Iic n).preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ))
    (fun v _ w _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))

theorem cm2F_constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

theorem cm2F_LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k
      ((E.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm p :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPowerSeries
          ((Rat.HeightOneSpectrum.primesEquiv.symm p :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p with hv₀
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v ↦
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have : Northcott q := cm2F_northcott_card
  have hF : ∀ v, (F v).constantCoeff = 1 := fun v ↦ cm2F_constantCoeff_localPowerSeries _ _
  have hev := tendsTo_eulerProduct_ofPowerSeries q F hF ((p : ℕ) ^ k)
  obtain ⟨s, hs, hv₀s⟩ := (hev.and (Filter.eventually_ge_atTop {v₀})).exists
  have hmem : v₀ ∈ s := Finset.singleton_subset_iff.mp hv₀s
  have hL : E.LFunction ((p : ℕ) ^ k) =
      (∏ i ∈ s, ofPowerSeries (q i) (F i)) ((p : ℕ) ^ k) := hs.symm
  have hq : ∀ v, q v = ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) :=
    fun v ↦ cm2F_card_residueField v
  rw [hL, ← Finset.mul_prod_erase s _ hmem, cm2F_mul_apply_prime_pow_of_trivial _ _ p.2
    (cm2F_prod_apply_prime_pow_of_trivial _ p.2 _ ?_)]
  · have hq₀ : q v₀ = (p : ℕ) := by rw [hq, hv₀, Equiv.apply_symm_apply]
    rw [hq₀, ofPowerSeries_apply_pow p.2.one_lt]
  · intro i hi j
    have hne : i ≠ v₀ := (Finset.mem_erase.mp hi).1
    rw [hq i]
    refine cm2F_ofPowerSeries_apply_prime_pow_of_ne p.2 (Rat.HeightOneSpectrum.primesEquiv i).2
      (fun h ↦ hne ?_) _ (hF i) j
    rw [hv₀, Equiv.eq_symm_apply]
    exact Subtype.ext h

end cm2F_PrimePowers

section cm2F_MinimalInvariance

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma cm2F_val_u_eq_one_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 := by
  exact OMACME.val_u_eq_one_of_isMinimal (W := W) (C := C)
theorem cm2F_localPolynomial_eq_one_of_isMinimal (V : WeierstrassCurve K) [V.IsElliptic]
    (W : WeierstrassCurve K) [IsMinimal R W]
    (hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ < 1)
    (hc₄ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄ < 1)
    (D : VariableChange K) (h : D • V = W) :
    V.localPolynomial R = 1 := by
  have hell : W.IsElliptic := by
    rw [← h]
    infer_instance
  have hEq : V.minimal R = ((V.exists_isMinimal R).choose * D⁻¹) • W := by
    rw [← h, mul_smul, inv_smul_smul]
    rfl
  have key : ∀ (W₂ : WeierstrassCurve K) [IsMinimal R W₂],
      W₂ = ((V.exists_isMinimal R).choose * D⁻¹) • W →
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.Δ < 1 ∧
        valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.c₄ < 1 := by
    intro W₂ _ hW₂
    subst hW₂
    have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((((V.exists_isMinimal R).choose * D⁻¹).u : Kˣ) : K) = 1 :=
      cm2F_val_u_eq_one_of_isMinimal (R := R) (W := W)
        (C := (V.exists_isMinimal R).choose * D⁻¹)
    constructor
    · rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
        one_pow, one_mul]
      exact hΔ
    · rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
        one_pow, one_mul]
      exact hc₄
  obtain ⟨h1, h2⟩ := key (V.minimal R) hEq
  unfold WeierstrassCurve.localPolynomial
  rw [if_neg (fun hg => h1.ne hg.goodReduction),
    if_neg (fun hs => h2.ne hs.multiplicativeReduction),
    if_neg (fun hm => h2.ne hm.multiplicativeReduction)]

end cm2F_MinimalInvariance

section cm2F_Rationals

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain NumberField

lemma cm2F_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {((((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) : ℕ) :
        v.adicCompletionIntegers ℚ)} := by
  exact OMACME.maximalIdeal_adicCompletionIntegers v
lemma cm2F_maximalIdeal_adicCompletionIntegers_symm (P : Nat.Primes) :
    IsLocalRing.maximalIdeal
      ((Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) =
      Ideal.span {(((P : ℕ) : ℕ) : (Rat.HeightOneSpectrum.primesEquiv.symm P :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)} := by
  have h := cm2F_maximalIdeal_adicCompletionIntegers (Rat.HeightOneSpectrum.primesEquiv.symm P)
  rwa [Equiv.apply_symm_apply] at h

end cm2F_Rationals

end OMACM2

end cm2F_piece

section cm2G_piece

namespace OMACM2

lemma cm2G_hasSum_theta1_odd {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℤ ↦ (4 * (k : ℝ) + 1) * Real.exp (-Real.pi * (4 * (k : ℝ) + 1) ^ 2 * x))
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x)) := by
  have h := (HurwitzZeta.hasSum_int_oddKernel (1 / 4) (x := 16 * x) (by positivity)).mul_left 4
  refine h.congr_fun fun k ↦ ?_
  rw [show -Real.pi * ((k : ℝ) + 1 / 4) ^ 2 * (16 * x) =
    -Real.pi * (4 * (k : ℝ) + 1) ^ 2 * x by ring]
  ring

lemma cm2G_sin_quarter_int (k : ℤ) :
    Real.sin (2 * Real.pi * (1 / 4) * (4 * (k : ℝ) + 1)) = 1 := by
  rw [show 2 * Real.pi * (1 / 4) * (4 * (k : ℝ) + 1) = Real.pi / 2 + k * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]

lemma cm2G_natAbs_mul_sin (k : ℤ) :
    (((4 * k + 1).natAbs : ℕ) : ℝ) *
      Real.sin (2 * Real.pi * (1 / 4) * (((4 * k + 1).natAbs : ℕ) : ℝ)) = 4 * (k : ℝ) + 1 := by
  rw [Nat.cast_natAbs]
  push_cast
  rcases abs_cases (4 * (k : ℝ) + 1) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h, cm2G_sin_quarter_int, mul_one]
  · rw [h, mul_neg, Real.sin_neg, cm2G_sin_quarter_int]
    ring

lemma cm2G_natAbs_sq_cast (k : ℤ) :
    ((((4 * k + 1).natAbs : ℕ) : ℝ)) ^ 2 = (4 * (k : ℝ) + 1) ^ 2 := by
  rw [Nat.cast_natAbs]
  push_cast
  exact sq_abs _

lemma cm2G_sin_quarter_even (m : ℕ) :
    Real.sin (2 * Real.pi * (1 / 4) * ((2 * m : ℕ) : ℝ)) = 0 := by
  rw [show 2 * Real.pi * (1 / 4) * ((2 * m : ℕ) : ℝ) = m * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]

lemma cm2G_hasSum_theta1_sin {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℤ ↦ (4 * (k : ℝ) + 1) * Real.exp (-Real.pi * (4 * (k : ℝ) + 1) ^ 2 * x))
      (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) x / 2) := by
  have h := (HurwitzZeta.hasSum_nat_sinKernel (1 / 4) hx).div_const 2
  have hinj : Function.Injective (fun k : ℤ ↦ (4 * k + 1).natAbs) := by
    intro a b hab
    simp only at hab
    omega
  rw [← hinj.hasSum_iff] at h
  · refine h.congr_fun fun k ↦ ?_
    simp only [Function.comp]
    rw [cm2G_natAbs_sq_cast, ← cm2G_natAbs_mul_sin k]
    ring
  · intro n hn
    have hn2 : n % 2 = 0 := by
      by_contra hodd
      apply hn
      rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h1 | h3
      · exact ⟨(n / 4 : ℕ), by simp only; omega⟩
      · exact ⟨-((n / 4 : ℕ) : ℤ) - 1, by simp only; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [cm2G_sin_quarter_even, mul_zero, zero_mul, zero_div]

lemma cm2G_sinKernel_quarter {x : ℝ} (hx : 0 < x) :
    HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) x =
      8 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x) := by
  have h := (cm2G_hasSum_theta1_sin hx).unique (cm2G_hasSum_theta1_odd hx)
  linarith

lemma cm2G_sq_rpow_half {u : ℝ} (hu : 0 ≤ u) : (u ^ 2) ^ (1 / 2 : ℝ) = u := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hu]

lemma cm2G_sq_rpow_three_half {u : ℝ} (hu : 0 ≤ u) : (u ^ 2) ^ (3 / 2 : ℝ) = u ^ 3 := by
  rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu, ← Real.rpow_natCast u 3]
  congr 1
  norm_num

lemma cm2G_oddKernel_quarter_fe {v : ℝ} (hv : 0 < v) :
    HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (v ^ 2) =
      8 / v ^ 3 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) ((4 / v) ^ 2) := by
  rw [HurwitzZeta.oddKernel_functional_equation, cm2G_sinKernel_quarter (by positivity),
    cm2G_sq_rpow_three_half hv.le]
  rw [show 16 * (1 / v ^ 2) = (4 / v) ^ 2 by field_simp; norm_num]
  ring

lemma cm2G_evenKernel_half_fe {v : ℝ} (hv : 0 < v) :
    HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (v ^ 2) =
      1 / v * HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) ((1 / v) ^ 2) := by
  rw [HurwitzZeta.evenKernel_functional_equation, cm2G_sq_rpow_half hv.le]
  rw [show 1 / v ^ 2 = (1 / v) ^ 2 by field_simp]

lemma cm2G_cexp_half (m : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * (m : ℂ)) =
      (((if m % 2 = 0 then 1 else -1 : ℝ)) : ℂ) := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * (m : ℂ) =
    (m : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  by_cases h : m % 2 = 0
  · rw [if_pos h, Even.neg_one_zpow (Int.even_iff.mpr h)]
    norm_num
  · rw [if_neg h, Odd.neg_one_zpow (Int.odd_iff.mpr (by omega))]
    norm_num

lemma cm2G_hasSum_cos {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℤ ↦ (if m % 2 = 0 then (1 : ℝ) else -1) *
        Real.exp (-Real.pi * (m : ℝ) ^ 2 * x))
      (HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) x) := by
  have h := HurwitzZeta.hasSum_int_cosKernel (1 / 2) hx
  rw [← Complex.hasSum_ofReal]
  refine h.congr_fun fun m ↦ ?_
  rw [cm2G_cexp_half, Complex.ofReal_mul]

end OMACM2

end cm2G_piece

section cm2H_piece

namespace OMACM2

lemma cm2H_mellin_of_fe_odd {F : ℝ → ℂ} (hcont : ContinuousOn F (Set.Ioi 0))
    (hfe : ∀ x : ℝ, 0 < x → F (1 / x) = -(((x ^ (2 : ℝ) : ℝ) : ℂ) * F x))
    (htop : ∀ r : ℝ, Asymptotics.IsBigO Filter.atTop F (fun x : ℝ => x ^ r)) :
    Differentiable ℂ (mellin F) ∧ (∀ s : ℂ, MellinConvergent F s) ∧ mellin F 1 = 0 ∧
      MellinConvergent (fun t : ℝ => Real.log t • F t) 1 ∧
      HasDerivAt (mellin F) (mellin (fun t : ℝ => Real.log t • F t) 1) 1 := by
  let P : WeakFEPair ℂ :=
    { f := F
      g := F
      k := 2
      ε := -1
      f₀ := 0
      g₀ := 0
      hf_int := hcont.locallyIntegrableOn measurableSet_Ioi
      hg_int := hcont.locallyIntegrableOn measurableSet_Ioi
      hk := two_pos
      hε := neg_ne_zero.mpr one_ne_zero
      h_feq := fun x hx => by simpa using hfe x hx
      hf_top := fun r => by simpa using htop r
      hg_top := fun r => by simpa using htop r }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  have hΛ : P.Λ = mellin F := hP.Λ_eq
  have hΛ' : P.symm.Λ = mellin F := hP.symm_Λ_eq
  have hd := mellin_hasDerivAt_of_isBigO_rpow (a := 2) (b := 0) (s := 1) P.hf_int
    (hP.hf_top (-2)) (by simp) (hP.hf_zero (-0)) (by simp)
  refine ⟨?_, fun s => ?_, ?_, hd.1, hd.2⟩
  · have h := hP.differentiable_Λ
    rw [hΛ] at h
    exact h
  · exact (hP.hasMellin s).1
  · have h : mellin F (((2 : ℝ) : ℂ) - 1) = (-1 : ℂ) • mellin F 1 := by
      have h' := P.functional_equation 1
      rw [hΛ, hΛ'] at h'
      exact h'
    have h2 : ((2 : ℝ) : ℂ) - 1 = 1 := by norm_num
    rw [h2, neg_one_smul] at h
    linear_combination (1 / 2 : ℂ) * h

lemma cm2H_integral_Ioi_eq_two_mul {G : ℝ → ℝ}
    (hG : MeasureTheory.IntegrableOn G (Set.Ioi 0))
    (hsym : ∀ x : ℝ, 0 < x → G (1 / x) = x ^ 2 * G x) :
    ∫ t in Set.Ioi (0 : ℝ), G t = 2 * ∫ t in Set.Ioi (1 : ℝ), G t := by
  have hsub := MeasureTheory.integral_comp_rpow_Ioi ((Set.Ioi (1 : ℝ)).indicator G)
    (p := -1) (by norm_num)
  have hR : ∫ y in Set.Ioi (0 : ℝ), (Set.Ioi (1 : ℝ)).indicator G y =
      ∫ y in Set.Ioi (1 : ℝ), G y := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
  have hL : ∫ x in Set.Ioi (0 : ℝ),
      (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Set.Ioi (1 : ℝ)).indicator G (x ^ (-1 : ℝ)) =
        ∫ x in Set.Ioc (0 : ℝ) 1, G x := by
    have h1 : ∫ x in Set.Ioc (0 : ℝ) 1, G x =
        ∫ x in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator G x := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
    rw [h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    have hinv : x ^ (-1 : ℝ) = 1 / x := by rw [Real.rpow_neg_one, one_div]
    have hpow : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
      rw [show ((-1 : ℝ) - 1) = -(2 : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_two]
    show (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Set.Ioi (1 : ℝ)).indicator G (x ^ (-1 : ℝ)) =
      (Set.Ioo (0 : ℝ) 1).indicator G x
    rw [hinv, hpow, abs_neg, abs_one, one_mul, smul_eq_mul]
    by_cases hx1 : x < 1
    · have h1x : (1 : ℝ) < 1 / x := by
        rw [lt_div_iff₀ hx0]
        linarith
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h1x),
        Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hx0, hx1⟩), hsym x hx0]
      field_simp
    · have h1x : 1 / x ≤ 1 := by
        rw [div_le_iff₀ hx0]
        linarith
      rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr h1x),
        Set.indicator_of_notMem (fun h => hx1 h.2), mul_zero]
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), G t =
      (∫ t in Set.Ioc (0 : ℝ) 1, G t) + ∫ t in Set.Ioi (1 : ℝ), G t := by
    rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hG.mono_set Set.Ioc_subset_Ioi_self) (hG.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hsplit, ← hL, hsub, hR]
  ring

end OMACM2

end cm2H_piece

namespace OMACM8

abbrev W1 : WeierstrassCurve ℤ := ⟨0, 0, 0, -1, 0⟩

def chi8Z (n : ℕ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0

noncomputable def cmTw (n : ℕ) : ℤ := chi8Z n * OMACM.cmCoeff n

noncomputable def cm2Tw (n : ℕ) : ℤ := chi8Z n * OMACM2.cm2Coeff n

end OMACM8

section cm8Tw_piece

namespace OMACM8

lemma cm8Tw_chi8Z_mod (n : ℕ) : chi8Z (n % 8) = chi8Z n := by
  unfold chi8Z
  rw [Nat.mod_mod]

lemma cm8Tw_chi8Z_mul_aux :
    ∀ a < 8, ∀ b < 8, chi8Z (a * b % 8) = chi8Z a * chi8Z b := by
  decide

lemma cm8Tw_chi8Z_one : chi8Z 1 = 1 := by
  decide

lemma cm8Tw_chi8Z_even {n : ℕ} (h : n % 2 = 0) : chi8Z n = 0 := by
  unfold chi8Z
  rw [if_neg (by omega), if_neg (by omega)]

lemma cm8Tw_chi8Z_odd {n : ℕ} (h : n % 2 = 1) : chi8Z n = 1 ∨ chi8Z n = -1 := by
  unfold chi8Z
  by_cases h1 : n % 8 = 1 ∨ n % 8 = 7
  · left
    rw [if_pos h1]
  · right
    rw [if_neg h1, if_pos (by omega)]

lemma cm8Tw_chi8Z_sq {n : ℕ} (h : n % 2 = 1) : chi8Z n ^ 2 = 1 := by
  rcases cm8Tw_chi8Z_odd h with h1 | h1 <;> rw [h1] <;> norm_num

lemma cm8Tw_abs_chi8Z_le (n : ℕ) : |chi8Z n| ≤ 1 := by
  unfold chi8Z
  split_ifs <;> norm_num

theorem chi8Z_mul (m n : ℕ) : chi8Z (m * n) = chi8Z m * chi8Z n := by
  rw [← cm8Tw_chi8Z_mod (m * n), ← cm8Tw_chi8Z_mod m, ← cm8Tw_chi8Z_mod n, Nat.mul_mod]
  exact cm8Tw_chi8Z_mul_aux (m % 8) (Nat.mod_lt _ (by norm_num)) (n % 8)
    (Nat.mod_lt _ (by norm_num))

lemma cm8Tw_chi8Z_pow (n k : ℕ) : chi8Z (n ^ k) = chi8Z n ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, cm8Tw_chi8Z_one]
  | succ k ih => rw [pow_succ, pow_succ, chi8Z_mul, ih]

lemma cm8Tw_prime_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hp2
  · exact h

lemma cm8Tw_twist_mul (c : ℕ → ℤ) {m n : ℕ} (h : c (m * n) = c m * c n) :
    chi8Z (m * n) * c (m * n) = chi8Z m * c m * (chi8Z n * c n) := by
  rw [chi8Z_mul, h]
  ring

lemma cm8Tw_twist_two_pow (c : ℕ → ℤ) (j : ℕ) :
    chi8Z (2 ^ (j + 1)) * c (2 ^ (j + 1)) = 0 := by
  have h2 : 2 ^ (j + 1) % 2 = 0 := by
    rw [pow_succ]
    omega
  rw [cm8Tw_chi8Z_even h2, zero_mul]

lemma cm8Tw_twist_prime_pow (c : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ)
    (h : c (p ^ (j + 2)) = c p * c (p ^ (j + 1)) - (p : ℤ) * c (p ^ j)) :
    chi8Z (p ^ (j + 2)) * c (p ^ (j + 2)) =
      chi8Z p * c p * (chi8Z (p ^ (j + 1)) * c (p ^ (j + 1))) -
        (p : ℤ) * (chi8Z (p ^ j) * c (p ^ j)) := by
  have hsq : chi8Z p ^ 2 = 1 := cm8Tw_chi8Z_sq (cm8Tw_prime_odd hp hp2)
  rw [cm8Tw_chi8Z_pow p (j + 2), cm8Tw_chi8Z_pow p (j + 1), cm8Tw_chi8Z_pow p j, h]
  linear_combination (-(p : ℤ) * chi8Z p ^ j * c (p ^ j)) * hsq

lemma cm8Tw_twist_abs_le_abs (c : ℕ → ℤ) (n : ℕ) : |chi8Z n * c n| ≤ |c n| := by
  rw [abs_mul]
  calc |chi8Z n| * |c n| ≤ 1 * |c n| :=
        mul_le_mul_of_nonneg_right (cm8Tw_abs_chi8Z_le n) (abs_nonneg _)
    _ = |c n| := one_mul _

lemma cm8Tw_twist_abs_le (c : ℕ → ℤ) {n : ℕ} (h : |c n| ≤ 3 * n) :
    |chi8Z n * c n| ≤ 3 * n :=
  (cm8Tw_twist_abs_le_abs c n).trans h

lemma cm8Tw_twist_norm_le (c : ℕ → ℤ) (n : ℕ) :
    ‖((chi8Z n * c n : ℤ) : ℂ)‖ ≤ ‖((c n : ℤ) : ℂ)‖ := by
  rw [Complex.norm_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast cm8Tw_twist_abs_le_abs c n

lemma cm8Tw_twist_lseriesSummable (c : ℕ → ℤ) {s : ℂ}
    (h : LSeriesSummable (fun n : ℕ ↦ ((c n : ℤ) : ℂ)) s) :
    LSeriesSummable (fun n : ℕ ↦ ((chi8Z n * c n : ℤ) : ℂ)) s := by
  rw [LSeriesSummable, ← summable_norm_iff] at h ⊢
  exact h.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ LSeries.norm_term_le s (cm8Tw_twist_norm_le c n))

theorem cmTw_zero : cmTw 0 = 0 := by
  unfold cmTw
  rw [OMACM.cmCoeff_zero, mul_zero]

theorem cmTw_one : cmTw 1 = 1 := by
  unfold cmTw
  rw [OMACM.cmCoeff_one, cm8Tw_chi8Z_one, mul_one]

theorem cmTw_mul {m n : ℕ} (h : m.Coprime n) : cmTw (m * n) = cmTw m * cmTw n := by
  unfold cmTw
  exact cm8Tw_twist_mul OMACM.cmCoeff (OMACM.cmCoeff_mul h)

theorem cmTw_two_pow (j : ℕ) : cmTw (2 ^ (j + 1)) = 0 := by
  unfold cmTw
  exact cm8Tw_twist_two_pow OMACM.cmCoeff j

theorem cmTw_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    cmTw (p ^ (j + 2)) = cmTw p * cmTw (p ^ (j + 1)) - (p : ℤ) * cmTw (p ^ j) := by
  unfold cmTw
  exact cm8Tw_twist_prime_pow OMACM.cmCoeff hp hp2 j (OMACM.cmCoeff_prime_pow hp hp2 j)

theorem abs_cmTw_le (n : ℕ) : |cmTw n| ≤ 3 * n := by
  unfold cmTw
  exact cm8Tw_twist_abs_le OMACM.cmCoeff (OMACM.abs_cmCoeff_le n)

theorem lseriesSummable_cmTw {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ ((cmTw n : ℤ) : ℂ)) s := by
  unfold cmTw
  exact cm8Tw_twist_lseriesSummable OMACM.cmCoeff (OMACM.lseriesSummable_cmCoeff hs)

end OMACM8

end cm8Tw_piece

section cm8CntA_piece

namespace OMACM8

theorem cm8CntA_chi8Z_eq_neg_one_pow (p : ℕ) (hp : p % 4 = 1) :
    chi8Z p = (-1) ^ ((p - 1) / 4) := by
  have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases h8 with h8 | h8
  · have he : Even ((p - 1) / 4) := Nat.even_iff.mpr (by omega)
    rw [he.neg_one_pow, chi8Z, if_pos (Or.inl h8)]
  · have ho : Odd ((p - 1) / 4) := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_one_pow, chi8Z, if_neg (by omega), if_pos (Or.inr h8)]

theorem cm8CntA_chi8Z_eq_chi8 (n : ℕ) : chi8Z n = ZMod.χ₈ n := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, chi8Z]
  split_ifs <;> omega

theorem cm8CntA_chi8Z_eq_or (p : ℕ) (hp : p % 4 = 1) : chi8Z p = 1 ∨ chi8Z p = -1 := by
  have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases h8 with h8 | h8
  · left
    rw [chi8Z, if_pos (Or.inl h8)]
  · right
    rw [chi8Z, if_neg (by omega), if_pos (Or.inr h8)]

theorem cm8CntA_neg_one_pow (p : ℕ) (hp : p % 4 = 1) :
    (-1 : ZMod p) ^ ((p - 1) / 4) = ((chi8Z p : ℤ) : ZMod p) := by
  rw [cm8CntA_chi8Z_eq_neg_one_pow p hp, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem cm8CntA_four_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (4 : ZMod p) ^ ((p - 1) / 4) = ((chi8Z p : ℤ) : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := OMACM2.cm2C_ringChar_ne_two p hp2
  have h := FiniteField.two_pow_card hF
  rw [ZMod.card] at h
  have h4 : (4 : ZMod p) = 2 ^ 2 := by norm_num
  have he : 2 * ((p - 1) / 4) = p / 2 := by omega
  rw [h4, ← pow_mul, he, h, cm8CntA_chi8Z_eq_chi8]

theorem cm8CntA_neg_four_pow (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (-4 : ZMod p) ^ ((p - 1) / 4) = 1 := by
  have h4 : (-4 : ZMod p) = -1 * 4 := by ring
  rw [h4, mul_pow, cm8CntA_neg_one_pow p hp, cm8CntA_four_pow p hp, ← Int.cast_mul]
  rcases cm8CntA_chi8Z_eq_or p hp with h | h <;> rw [h] <;> norm_num

theorem cm8CntA_card_point_gen (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ)
    (hd : (d : ZMod p) ≠ 0) :
    (p % 4 = 3 → (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1) ∧
    (p % 4 = 1 → ∃ A B : ℤ, A ^ 2 + B ^ 2 = p ∧
      (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = p + 1 - 2 * A) := by
  have hF : ringChar (ZMod p) ≠ 2 := OMACM2.cm2C_ringChar_ne_two p hp2
  have hcard := OMACM2.cm2C_card_point_eq p hp2 d hd
  have hχ : quadraticChar (ZMod p) (-1) = ZMod.χ₄ p := by
    rw [quadraticChar_neg_one hF, ZMod.card]
  constructor
  ·
    intro h3
    have hneg : quadraticChar (ZMod p) (-1) = -1 := by
      rw [hχ, ZMod.χ₄_nat_three_mod_four h3]
    have hS : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) = 0 :=
      OMACM2.cm2B_sum_char_odd hneg (fun x => x ^ 3 - (d : ZMod p) * x) (fun x => by ring)
    rw [hcard, hS, add_zero]
  ·
    intro h1
    have hneg : quadraticChar (ZMod p) (-1) = 1 := by
      rw [hχ, ZMod.χ₄_nat_one_mod_four h1]
    obtain ⟨A, B, hAB, hS⟩ :=
      OMACM2.cm2B_exists_sq_add_sq_jac hF hneg (neg_ne_zero.mpr hd)
    rw [ZMod.card] at hAB
    refine ⟨A, B, hAB, ?_⟩
    have hS' : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - (d : ZMod p) * x) = -(2 * A) := by
      rw [← hS]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 1
      ring
    rw [hcard, hS']
    ring

theorem cm8CntA_trace_eq_mul (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (d d' : ℤ)
    (hd : (d : ZMod p) ≠ 0) (hd' : (d' : ZMod p) ≠ 0) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h : (-(d : ZMod p)) ^ ((p - 1) / 4) = (ε : ZMod p) * (-(d' : ZMod p)) ^ ((p - 1) / 4)) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      ε * ((p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -d', 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := OMACM2.cm2K_two_ne_zero p hp
  have hp5 : 5 ≤ p := OMACM2.cm2K_five_le p hp
  obtain ⟨A, B, hAB, hN⟩ := (cm8CntA_card_point_gen p hp2 d hd).2 hp
  obtain ⟨A', B', hAB', hN'⟩ := (cm8CntA_card_point_gen p hp2 d' hd').2 hp
  have e1 : (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -d, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 2 * A := by
    rw [hN]
    ring
  have e2 : (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -d', 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = 2 * A' := by
    rw [hN']
    ring
  have ht := OMACM2.cm2C_trace_eq p hp d hd
  have ht' := OMACM2.cm2C_trace_eq p hp d' hd'
  rw [e1, Int.cast_mul, Int.cast_ofNat] at ht
  rw [e2, Int.cast_mul, Int.cast_ofNat] at ht'
  rw [e1, e2]
  have key : (A : ZMod p) = (ε : ZMod p) * (A' : ZMod p) := by
    apply mul_left_cancel₀ h2
    linear_combination ht - (ε : ZMod p) * ht' +
      (((2 * ((p - 1) / 4)).choose ((p - 1) / 4) : ℕ) : ZMod p) * h
  rcases hε with rfl | rfl
  · have hA : A = A' := by
      apply OMACM2.cm2K_eq_of_intCast_eq hp5 hAB hAB'
      rw [key, Int.cast_one, one_mul]
    rw [hA, one_mul]
  · have hA : A = -A' := by
      apply OMACM2.cm2K_eq_neg_of_intCast_eq_neg hp5 hAB hAB'
      rw [key, Int.cast_neg, Int.cast_one, neg_one_mul]
    rw [hA]
    ring

theorem cm8CntA_mod_four (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have h := hp.out.eq_two_or_odd
  omega

theorem cm8CntA_two_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (OMACM2.cm2C_ringChar_ne_two p hp2)

theorem cm8CntA_one_ne_zero (p : ℕ) [Fact p.Prime] : ((1 : ℤ) : ZMod p) ≠ 0 := by
  rw [Int.cast_one]
  exact one_ne_zero

theorem cm8CntA_four_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((4 : ℤ) : ZMod p) ≠ 0 := by
  have h2 := cm8CntA_two_ne_zero p hp2
  have h22 : ((4 : ℤ) : ZMod p) = 2 * 2 := by norm_num
  rw [h22]
  exact mul_ne_zero h2 h2

theorem card_point_W1 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card (W1.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      chi8Z p * ((p : ℤ) + 1 -
        (Nat.card (OMACM.W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) := by
  have hd : ((1 : ℤ) : ZMod p) ≠ 0 := cm8CntA_one_ne_zero p
  have hd' : ((4 : ℤ) : ZMod p) ≠ 0 := cm8CntA_four_ne_zero p hp2
  rcases cm8CntA_mod_four p hp2 with hp | hp
  ·
    exact cm8CntA_trace_eq_mul p hp 1 4 hd hd' (chi8Z p) (cm8CntA_chi8Z_eq_or p hp) (by
      rw [Int.cast_one, Int.cast_ofNat, cm8CntA_neg_four_pow p hp, mul_one,
        cm8CntA_neg_one_pow p hp])
  ·
    rw [(cm8CntA_card_point_gen p hp2 1 hd).1 hp, (cm8CntA_card_point_gen p hp2 4 hd').1 hp]
    ring

end OMACM8

end cm8CntA_piece

section cm8P2b_piece

namespace OMACM8

section cm8P2b_MinimalInvariance

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma cm8P2b_not_isUnit_two (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) :
    ¬ IsUnit (2 : R) :=
  (OMACME.not_isUnit_iff_two_dvd h2 2).mpr dvd_rfl

lemma cm8P2b_two_ne_zero (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) :
    (2 : R) ≠ 0 := by
  intro h0
  apply IsDiscreteValuationRing.not_a_field R
  rw [h2, h0]
  exact Ideal.span_singleton_eq_bot.mpr rfl

lemma cm8P2b_two_pow_dvd_of_intCast (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (k : ℕ) (n : ℤ) (h : (2 : R) ^ k ∣ (n : R)) : (2 : ℤ) ^ k ∣ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h2n : (2 : ℤ) ∣ n := by
      by_contra hn
      have hodd : Odd n := Int.not_even_iff_odd.mp (fun he => hn (even_iff_two_dvd.mp he))
      obtain ⟨t, rfl⟩ := hodd
      have h2d : (2 : R) ∣ ((2 * t + 1 : ℤ) : R) :=
        (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans h
      have h1 : (2 : R) ∣ 1 := by
        have e : (1 : R) = ((2 * t + 1 : ℤ) : R) - 2 * (t : R) := by
          push_cast
          ring
        rw [e]
        exact dvd_sub h2d (dvd_mul_right 2 _)
      exact cm8P2b_not_isUnit_two h2 (isUnit_of_dvd_one h1)
    obtain ⟨m, rfl⟩ := h2n
    obtain ⟨d, hd⟩ := h
    have hm : (2 : R) ^ k ∣ (m : R) := by
      refine ⟨d, ?_⟩
      apply mul_left_cancel₀ (cm8P2b_two_ne_zero h2)
      have e : (2 : R) * (m : R) = ((2 * m : ℤ) : R) := by
        push_cast
        ring
      rw [e, hd]
      ring
    rw [pow_succ']
    exact mul_dvd_mul_left 2 (ih m hm)

lemma cm8P2b_two_pow_dvd_intCast_iff (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (k : ℕ) (n : ℤ) : (2 : R) ^ k ∣ (n : R) ↔ (2 : ℤ) ^ k ∣ n := by
  refine ⟨cm8P2b_two_pow_dvd_of_intCast h2 k n, fun h => ?_⟩
  have h' := Int.cast_dvd_cast (α := R) ((2 : ℤ) ^ k) n h
  rwa [Int.cast_pow, Int.cast_ofNat] at h'

lemma cm8P2b_exists_of_val_u_lt_one (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₀ W₁ : WeierstrassCurve R) (C : VariableChange K)
    (hW₁ : C • W₀.map (algebraMap R K) = W₁.map (algebraMap R K))
    (hlt : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) < 1) :
    ∃ r : R, W₁.Δ * (2 * r) ^ 12 = W₀.Δ ∧ W₁.c₄ * (2 * r) ^ 4 = W₀.c₄ := by
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hlt.le
  have hrm : r ∈ IsLocalRing.maximalIdeal R := by
    rw [← hr] at hlt
    exact (valuation_lt_one_iff_mem _ _).mp hlt
  rw [h2, Ideal.mem_span_singleton] at hrm
  obtain ⟨r', rfl⟩ := hrm
  have hinv : ((C.u⁻¹ : Kˣ) : K) * algebraMap R K (2 * r') = 1 := by
    rw [hr]
    exact Units.inv_mul C.u
  refine ⟨r', ?_, ?_⟩
  · apply IsFractionRing.injective R K
    have h1 := variableChange_Δ (W₀.map (algebraMap R K)) C
    rw [hW₁] at h1
    have h1' : algebraMap R K W₁.Δ = ((C.u⁻¹ : Kˣ) : K) ^ 12 * algebraMap R K W₀.Δ := by
      simpa only [map_Δ] using h1
    rw [map_mul, map_pow, h1', mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]
  · apply IsFractionRing.injective R K
    have h1 := variableChange_c₄ (W₀.map (algebraMap R K)) C
    rw [hW₁] at h1
    have h1' : algebraMap R K W₁.c₄ = ((C.u⁻¹ : Kˣ) : K) ^ 4 * algebraMap R K W₀.c₄ := by
      simpa only [map_c₄] using h1
    rw [map_mul, map_pow, h1', mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]

theorem cm8P2b_isMinimal_of_forall (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₀ : WeierstrassCurve R)
    (h : ∀ (W₁ : WeierstrassCurve R) (r : R),
      W₁.Δ * (2 * r) ^ 12 = W₀.Δ → W₁.c₄ * (2 * r) ^ 4 = W₀.c₄ → False) :
    IsMinimal R (W₀.map (algebraMap R K)) := by
  have hint : IsIntegral R (W₀.map (algebraMap R K)) := ⟨⟨W₀, rfl⟩⟩
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀.map (algebraMap R K)) := by
    rw [one_smul]
    exact hint
  refine ⟨⟨hint1, fun C hC _ => ?_⟩⟩
  obtain ⟨W₁, hW₁⟩ := hC.integral
  have hu : 1 ≤ valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hΔ₁, hc₁⟩ := cm8P2b_exists_of_val_u_lt_one h2 W₀ W₁ C hW₁ hlt
    exact h W₁ r hΔ₁ hc₁
  refine Subtype.coe_le_coe.mp ?_
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, one_smul,
    variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hu))

theorem cm8P2b_isMinimal_of_Δ (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₀ : WeierstrassCurve R) (hΔ : ¬ (2 : R) ^ 12 ∣ W₀.Δ) :
    IsMinimal R (W₀.map (algebraMap R K)) :=
  cm8P2b_isMinimal_of_forall h2 W₀ fun W₁ r hΔ₁ _ =>
    hΔ ⟨W₁.Δ * r ^ 12, by rw [← hΔ₁]; ring⟩

theorem cm8P2b_isMinimal_of_c₄ (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (W₀ : WeierstrassCurve R) (h5 : (2 : R) ^ 5 ∣ W₀.c₄) (h8 : ¬ (2 : R) ^ 8 ∣ W₀.c₄) :
    IsMinimal R (W₀.map (algebraMap R K)) := by
  refine cm8P2b_isMinimal_of_forall h2 W₀ fun W₁ r _ hc₁ => ?_
  rcases OMACME.isUnit_c₄_or_sixteen_dvd_c₄ h2 W₁ with hcu | ⟨d, hd⟩
  · have hr : ¬ IsUnit r := by
      intro hr
      obtain ⟨e, he⟩ := h5
      have h16 : (2 : R) ^ 4 ≠ 0 := pow_ne_zero 4 (cm8P2b_two_ne_zero h2)
      have h2e : W₁.c₄ * r ^ 4 = 2 * e := by
        apply mul_left_cancel₀ h16
        linear_combination hc₁ + he
      exact cm8P2b_not_isUnit_two h2 (isUnit_of_dvd_unit ⟨e, h2e⟩ (hcu.mul (hr.pow 4)))
    obtain ⟨s, rfl⟩ := (OMACME.not_isUnit_iff_two_dvd h2 r).mp hr
    exact h8 ⟨W₁.c₄ * s ^ 4, by rw [← hc₁]; ring⟩
  · exact h8 ⟨d * r ^ 4, by rw [← hc₁, hd]; ring⟩

theorem cm8P2b_localPolynomial_eq_one (h2 : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)})
    (V : WeierstrassCurve K) [V.IsElliptic] (W₀ : WeierstrassCurve R)
    (hV : V = W₀.map (algebraMap R K)) (hmin : IsMinimal R (W₀.map (algebraMap R K)))
    (hΔ : (2 : R) ∣ W₀.Δ) (hc₄ : (2 : R) ∣ W₀.c₄) : V.localPolynomial R = 1 := by
  refine OMACME.localPolynomial_eq_one_of_isMinimal V (W₀.map (algebraMap R K)) ?_ ?_ 1
    (by rw [one_smul, hV])
  · rw [map_Δ]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change W₀.Δ ∈ IsLocalRing.maximalIdeal R
    rw [h2, Ideal.mem_span_singleton]
    exact hΔ
  · rw [map_c₄]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change W₀.c₄ ∈ IsLocalRing.maximalIdeal R
    rw [h2, Ideal.mem_span_singleton]
    exact hc₄

end cm8P2b_MinimalInvariance

section cm8P2b_Rationals

open WeierstrassCurve IsDedekindDomain NumberField

theorem cm8P2b_localPolynomial_two (W : WeierstrassCurve ℤ) (hΔ0 : W.Δ ≠ 0)
    (hΔ : (2 : ℤ) ∣ W.Δ) (hc₄ : (2 : ℤ) ∣ W.c₄)
    (hmin : ¬ (2 : ℤ) ^ 12 ∣ W.Δ ∨ ((2 : ℤ) ^ 5 ∣ W.c₄ ∧ ¬ (2 : ℤ) ^ 8 ∣ W.c₄)) :
    ((W.map (Int.castRingHom ℚ)).baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
  set v : HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have h2 : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) = Ideal.span {2} :=
    OMACME.maximalIdeal_two
  have hE : (W.map (Int.castRingHom ℚ)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, isUnit_iff_ne_zero]
    simpa using hΔ0
  have hell : ((W.map (Int.castRingHom ℚ)).baseChange (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs ((W.map (Int.castRingHom ℚ)).map
      (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  have hΔ₁ : (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).Δ =
      ((W.Δ : ℤ) : v.adicCompletionIntegers ℚ) := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
  have hc₁ : (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).c₄ =
      ((W.c₄ : ℤ) : v.adicCompletionIntegers ℚ) := by
    rw [WeierstrassCurve.map_c₄, eq_intCast]
  have hmin' : IsMinimal (v.adicCompletionIntegers ℚ)
      ((W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))).map
        (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ))) := by
    rcases hmin with hmin | ⟨h5, h8⟩
    · refine cm8P2b_isMinimal_of_Δ h2 _ ?_
      rwa [hΔ₁, cm8P2b_two_pow_dvd_intCast_iff h2]
    · refine cm8P2b_isMinimal_of_c₄ h2 _ ?_ ?_
      · rwa [hc₁, cm8P2b_two_pow_dvd_intCast_iff h2]
      · rwa [hc₁, cm8P2b_two_pow_dvd_intCast_iff h2]
  refine cm8P2b_localPolynomial_eq_one h2 _
    (W.map (Int.castRingHom (v.adicCompletionIntegers ℚ))) ?_ hmin' ?_ ?_
  · rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext_int _ _
  · rw [hΔ₁]
    simpa using Int.cast_dvd_cast (α := v.adicCompletionIntegers ℚ) 2 W.Δ hΔ
  · rw [hc₁]
    simpa using Int.cast_dvd_cast (α := v.adicCompletionIntegers ℚ) 2 W.c₄ hc₄

theorem cm8P2b_LFunction_two_pow_of_minimal (W : WeierstrassCurve ℤ) (hΔ0 : W.Δ ≠ 0)
    (hΔ : (2 : ℤ) ∣ W.Δ) (hc₄ : (2 : ℤ) ∣ W.c₄)
    (hmin : ¬ (2 : ℤ) ^ 12 ∣ W.Δ ∨ ((2 : ℤ) ^ 5 ∣ W.c₄ ∧ ¬ (2 : ℤ) ^ 8 ∣ W.c₄)) (j : ℕ) :
    (W.map (Int.castRingHom ℚ)).LFunction (2 ^ (j + 1)) = 0 := by
  have h := OMACME.LFunction_prime_pow (W.map (Int.castRingHom ℚ)) ⟨2, Nat.prime_two⟩ (j + 1)
  have hps : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    have h1 := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    rwa [one_mul] at h1
  unfold WeierstrassCurve.localPowerSeries at h
  rw [cm8P2b_localPolynomial_two W hΔ0 hΔ hc₄ hmin, Polynomial.coe_one, hps] at h
  rw [h, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)]

theorem cm8P2b_LFunction_two_pow (a : ℤ) (ha : ¬ (16 : ℤ) ∣ a) (j : ℕ) :
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction (2 ^ (j + 1)) = 0 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (dvd_zero 16)
  have hmap : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) =
      (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ) := by
    ext <;> simp
  have hΔ₀ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).Δ = -64 * a ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hc₀ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).c₄ = -48 * a := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have h := cm8P2b_LFunction_two_pow_of_minimal ⟨0, 0, 0, a, 0⟩
    (by rw [hΔ₀]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha0))
    (by rw [hΔ₀]; exact Dvd.dvd.mul_right (by norm_num) _)
    (by rw [hc₀]; exact Dvd.dvd.mul_right (by norm_num) _)
    (by
      rw [hΔ₀, hc₀]
      by_cases ha2 : (2 : ℤ) ∣ a
      · right
        constructor <;> omega
      · left
        intro h12
        have h3 : (2 : ℤ) ∣ a ^ 3 := by
          generalize a ^ 3 = b at h12
          omega
        exact ha2 (Int.prime_two.dvd_of_dvd_pow h3)) j
  rwa [hmap] at h

end cm8P2b_Rationals

end OMACM8

end cm8P2b_piece

section cm8ThB_piece

namespace OMACM8

noncomputable def cm8ThB_termA (x : ℝ) (a : ℤ) : ℝ :=
  if a % 4 = 1 then (a : ℝ) * Real.exp (-Real.pi * (a : ℝ) ^ 2 * x) else 0

noncomputable def cm8ThB_termB (x : ℝ) (c : ℤ) : ℝ :=
  if c % 2 = 1 then Real.exp (-Real.pi * (c : ℝ) ^ 2 * x) else 0

noncomputable def cm8ThB_termC (x : ℝ) (b : ℤ) : ℝ :=
  if b % 4 = 0 then Real.exp (-Real.pi * (b : ℝ) ^ 2 * x)
  else if b % 4 = 2 then -Real.exp (-Real.pi * (b : ℝ) ^ 2 * x) else 0

lemma cm8ThB_hasSum_termA {x : ℝ} (hx : 0 < x) :
    HasSum (cm8ThB_termA x)
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x)) := by
  have h := OMACM.cmF_hasSum_theta1_odd hx
  have hinj : Function.Injective (fun k : ℤ ↦ 4 * k + 1) := by
    intro a b hab
    simp only at hab
    omega
  refine (hinj.hasSum_iff (f := cm8ThB_termA x) ?_).mp (h.congr_fun fun k ↦ ?_)
  · intro a ha
    have h4 : ¬ a % 4 = 1 := fun h4 ↦ ha ⟨a / 4, by simp only; omega⟩
    simp only [cm8ThB_termA, if_neg h4]
  · simp only [Function.comp, cm8ThB_termA]
    rw [if_pos (by omega)]
    push_cast
    ring_nf

lemma cm8ThB_hasSum_termB {x : ℝ} (hx : 0 < x) :
    HasSum (cm8ThB_termB x)
      (HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * x)) := by
  have h := HurwitzZeta.hasSum_int_evenKernel (1 / 2) (t := 4 * x) (by positivity)
  have hinj : Function.Injective (fun k : ℤ ↦ 2 * k + 1) := by
    intro a b hab
    simp only at hab
    omega
  refine (hinj.hasSum_iff (f := cm8ThB_termB x) ?_).mp (h.congr_fun fun k ↦ ?_)
  · intro c hc
    have h2 : ¬ c % 2 = 1 := fun h2 ↦ hc ⟨c / 2, by simp only; omega⟩
    simp only [cm8ThB_termB, if_neg h2]
  · simp only [Function.comp, cm8ThB_termB]
    rw [if_pos (by omega)]
    push_cast
    ring_nf

lemma cm8ThB_hasSum_termC {x : ℝ} (hx : 0 < x) :
    HasSum (cm8ThB_termC x)
      (HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * x)) := by
  have h := OMACM2.cm2G_hasSum_cos (x := 4 * x) (by positivity)
  have hinj : Function.Injective (fun m : ℤ ↦ 2 * m) := by
    intro a b hab
    simp only at hab
    omega
  refine (hinj.hasSum_iff (f := cm8ThB_termC x) ?_).mp (h.congr_fun fun m ↦ ?_)
  · intro b hb
    have h0 : ¬ b % 4 = 0 := fun h0 ↦ hb ⟨b / 2, by simp only; omega⟩
    have h2 : ¬ b % 4 = 2 := fun h2 ↦ hb ⟨b / 2, by simp only; omega⟩
    simp only [cm8ThB_termC, if_neg h0, if_neg h2]
  · simp only [Function.comp, cm8ThB_termC]
    have e : -Real.pi * (((2 * m : ℤ)) : ℝ) ^ 2 * x = -Real.pi * (m : ℝ) ^ 2 * (4 * x) := by
      push_cast
      ring
    rw [e]
    by_cases hm : m % 2 = 0
    · rw [if_pos hm, if_pos (by omega), one_mul]
    · rw [if_neg hm, if_neg (by omega), if_pos (by omega)]
      ring

def cm8ThB_wF (u v : ℤ) : ℤ := if (u - v) % 4 = 1 then u - v else 0

def cm8ThB_wG (a b : ℤ) : ℤ :=
  if a % 4 = 1 then (if b % 4 = 0 then a else if b % 4 = 2 then -a else 0) else 0

noncomputable def cm8ThB_f (w : ℤ → ℤ → ℤ) (x : ℝ) (p : ℤ × ℤ) : ℝ :=
  (w p.1 p.2 : ℝ) * Real.exp (-Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * x)

lemma cm8ThB_termG_eq (x : ℝ) (a b : ℤ) :
    cm8ThB_termA x a * cm8ThB_termC x b =
      (cm8ThB_wG a b : ℝ) * Real.exp (-Real.pi * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * x) := by
  have hexp : Real.exp (-Real.pi * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * x) =
      Real.exp (-Real.pi * (a : ℝ) ^ 2 * x) * Real.exp (-Real.pi * (b : ℝ) ^ 2 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  unfold cm8ThB_termA cm8ThB_termC cm8ThB_wG
  split_ifs <;> push_cast <;> ring

lemma cm8ThB_termF_eq (y : ℝ) (u v : ℤ) :
    cm8ThB_termA y (u - v) * cm8ThB_termB y (u + v) =
      (cm8ThB_wF u v : ℝ) * Real.exp (-Real.pi * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * (2 * y)) := by
  have hexp : Real.exp (-Real.pi * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * (2 * y)) =
      Real.exp (-Real.pi * (((u - v : ℤ)) : ℝ) ^ 2 * y) *
        Real.exp (-Real.pi * (((u + v : ℤ)) : ℝ) ^ 2 * y) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  unfold cm8ThB_termA cm8ThB_termB cm8ThB_wF
  by_cases h : (u - v) % 4 = 1
  · rw [if_pos h, if_pos (by omega), if_pos h]
    ring
  · rw [if_neg h, if_neg h]
    push_cast
    ring

lemma cm8ThB_hasSum_G {x : ℝ} (hx : 0 < x) :
    HasSum (cm8ThB_f cm8ThB_wG x)
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x) *
        HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * x)) := by
  have h := (cm8ThB_hasSum_termA hx).mul (cm8ThB_hasSum_termC hx)
    (summable_mul_of_summable_norm (cm8ThB_hasSum_termA hx).summable.norm
      (cm8ThB_hasSum_termC hx).summable.norm)
  refine h.congr_fun fun p ↦ ?_
  exact (cm8ThB_termG_eq x p.1 p.2).symm

lemma cm8ThB_hasSum_F {y : ℝ} (hy : 0 < y) :
    HasSum (cm8ThB_f cm8ThB_wF (2 * y))
      (4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * y) *
        HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * y)) := by
  have h := (cm8ThB_hasSum_termA hy).mul (cm8ThB_hasSum_termB hy)
    (summable_mul_of_summable_norm (cm8ThB_hasSum_termA hy).summable.norm
      (cm8ThB_hasSum_termB hy).summable.norm)
  have hinj : Function.Injective (fun p : ℤ × ℤ ↦ (p.1 - p.2, p.1 + p.2)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    refine Prod.ext ?_ ?_ <;> omega
  rw [← hinj.hasSum_iff] at h
  · refine h.congr_fun fun p ↦ ?_
    exact (cm8ThB_termF_eq y p.1 p.2).symm
  · intro p hp
    by_cases h1 : p.1 % 4 = 1
    · by_cases h2 : p.2 % 2 = 1
      · exact absurd ⟨((p.1 + p.2) / 2, (p.2 - p.1) / 2),
          Prod.ext (by simp only; omega) (by simp only; omega)⟩ hp
      · simp only [cm8ThB_termB, if_neg h2, mul_zero]
    · simp only [cm8ThB_termA, if_neg h1, zero_mul]

def cm8ThB_rotEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, -p.1)
  invFun p := (-p.2, p.1)
  left_inv p := Prod.ext (neg_neg p.1) rfl
  right_inv p := Prod.ext rfl (neg_neg p.2)

lemma cm8ThB_hasSum_sym {f : ℤ × ℤ → ℝ} {S : ℝ} (h : HasSum f S) :
    HasSum (fun p : ℤ × ℤ ↦ f p + f (p.2, -p.1) + f (-p.1, -p.2) + f (-p.2, p.1))
      (4 * S) := by
  have h1 : HasSum (fun p : ℤ × ℤ ↦ f (p.2, -p.1)) S :=
    (cm8ThB_rotEquiv.hasSum_iff (f := f)).mpr h
  have h2 : HasSum (fun p : ℤ × ℤ ↦ f (-p.1, -p.2)) S :=
    (cm8ThB_rotEquiv.hasSum_iff (f := fun p : ℤ × ℤ ↦ f (p.2, -p.1))).mpr h1
  have h3 : HasSum (fun p : ℤ × ℤ ↦ f (-p.2, p.1)) S :=
    (cm8ThB_rotEquiv.symm.hasSum_iff (f := f)).mpr h
  have h4 := ((h.add h1).add h2).add h3
  rw [show S + S + S + S = 4 * S by ring] at h4
  exact h4

lemma cm8ThB_sym_eq (w : ℤ → ℤ → ℤ) (x : ℝ) (p : ℤ × ℤ) :
    cm8ThB_f w x p + cm8ThB_f w x (p.2, -p.1) + cm8ThB_f w x (-p.1, -p.2) +
        cm8ThB_f w x (-p.2, p.1) =
      ((w p.1 p.2 + w p.2 (-p.1) + w (-p.1) (-p.2) + w (-p.2) p.1 : ℤ) : ℝ) *
        Real.exp (-Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * x) := by
  have e1 : -Real.pi * ((p.2 : ℝ) ^ 2 + (((-p.1 : ℤ)) : ℝ) ^ 2) * x =
      -Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * x := by
    push_cast
    ring
  have e2 : -Real.pi * ((((-p.1 : ℤ)) : ℝ) ^ 2 + (((-p.2 : ℤ)) : ℝ) ^ 2) * x =
      -Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * x := by
    push_cast
    ring
  have e3 : -Real.pi * ((((-p.2 : ℤ)) : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * x =
      -Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * x := by
    push_cast
    ring
  simp only [cm8ThB_f]
  rw [e1, e2, e3]
  push_cast
  ring

lemma cm8ThB_rot (a b : ℤ) :
    cm8ThB_wF a b + cm8ThB_wF b (-a) + cm8ThB_wF (-a) (-b) + cm8ThB_wF (-b) a =
      2 * (cm8ThB_wG a b + cm8ThB_wG b (-a) + cm8ThB_wG (-a) (-b) + cm8ThB_wG (-b) a) := by
  unfold cm8ThB_wF cm8ThB_wG
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> omega

lemma cm8ThB_kernel_identity {y : ℝ} (hy : 0 < y) :
    HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * y) *
        HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * y) =
      2 * (HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * (2 * y)) *
        HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * (2 * y))) := by
  have hF := cm8ThB_hasSum_sym (cm8ThB_hasSum_F hy)
  have hG := (cm8ThB_hasSum_sym (cm8ThB_hasSum_G (x := 2 * y) (by positivity))).mul_left 2
  have h := hF.unique (hG.congr_fun fun p ↦ by
    rw [cm8ThB_sym_eq, cm8ThB_sym_eq, cm8ThB_rot p.1 p.2]
    push_cast
    ring)
  linarith

lemma cm8ThB_chi8Z_eq {n : ℕ} {v : ℤ × ℤ} (hv : v ∈ OMACM.cmF_fiber n) :
    chi8Z n * v.1 = cm8ThB_wG v.1 v.2 := by
  rw [OMACM.cmF_mem_fiber] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v.1 = 4 * k + 1 := ⟨v.1 / 4, by omega⟩
  unfold chi8Z cm8ThB_wG
  rw [if_pos h2]
  by_cases hb : v.2 % 4 = 0
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, v.2 = 4 * m := ⟨v.2 / 4, by omega⟩
    obtain ⟨N, hN⟩ : ∃ N : ℤ, (n : ℤ) = 8 * N + 1 :=
      ⟨2 * k ^ 2 + k + 2 * m ^ 2, by rw [← h1, hk, hm]; ring⟩
    rw [if_pos hb, if_pos (by omega)]
    ring
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, v.2 = 4 * m + 2 := ⟨v.2 / 4, by omega⟩
    obtain ⟨N, hN⟩ : ∃ N : ℤ, (n : ℤ) = 8 * N + 5 :=
      ⟨2 * k ^ 2 + k + 2 * m ^ 2 + 2 * m, by rw [← h1, hk, hm]; ring⟩
    rw [if_neg hb, if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    ring

lemma cm8ThB_cmTw_eq (n : ℕ) : cmTw n = ∑ v ∈ OMACM.cmF_fiber n, cm8ThB_wG v.1 v.2 := by
  unfold cmTw
  rw [OMACM.cmF_coeff_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hv ↦ cm8ThB_chi8Z_eq hv

noncomputable def cm8ThB_theta (x : ℝ) : ℝ :=
  4 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x) *
    HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * x)

lemma cm8ThB_hasSum_theta {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (cmTw n : ℝ) * Real.exp (-Real.pi * n * x)) (cm8ThB_theta x) := by
  have h := (cm8ThB_hasSum_G hx).tsum_fiberwise (fun p : ℤ × ℤ ↦ (p.1 ^ 2 + p.2 ^ 2).toNat)
  refine h.congr_fun fun n ↦ ?_
  rw [tsum_subtype ((fun p : ℤ × ℤ ↦ (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n})
    (cm8ThB_f cm8ThB_wG x)]
  rw [tsum_eq_sum (s := OMACM.cmF_fiber n)]
  · rw [cm8ThB_cmTw_eq, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv' := OMACM.cmF_mem_fiber.mp hv
    rw [Set.indicator_of_mem]
    · have h2 : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 = n := by exact_mod_cast hv'.1
      rw [← h2]
      rfl
    · simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [hv'.1]
      exact Int.toNat_natCast n
  · intro v hv
    rw [OMACM.cmF_mem_fiber] at hv
    by_cases hmem : v ∈ (fun p : ℤ × ℤ ↦ (p.1 ^ 2 + p.2 ^ 2).toNat) ⁻¹' {n}
    · rw [Set.indicator_of_mem hmem]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
      have hsum : v.1 ^ 2 + v.2 ^ 2 = n := by
        have : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
        omega
      have hw : cm8ThB_wG v.1 v.2 = 0 := by
        unfold cm8ThB_wG
        by_cases h1 : v.1 % 4 = 1
        · have h2 : ¬ v.2 % 2 = 0 := fun h2 ↦ hv ⟨hsum, h1, h2⟩
          rw [if_pos h1, if_neg (by omega), if_neg (by omega)]
        · rw [if_neg h1]
      simp only [cm8ThB_f, hw, Int.cast_zero, zero_mul]
    · rw [Set.indicator_of_notMem hmem]

lemma cm8ThB_theta_fe {x : ℝ} (hx : 0 < x) :
    cm8ThB_theta (1 / (8 * x)) = 8 * x ^ 2 * cm8ThB_theta x := by
  unfold cm8ThB_theta
  obtain ⟨w, hw, hw2⟩ : ∃ w : ℝ, 0 < w ∧ w ^ 2 = 2 * x :=
    ⟨Real.sqrt (2 * x), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  have hx2 : x = w ^ 2 / 2 := by linarith
  have e1 : HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * (1 / (8 * x))) =
      w ^ 3 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (8 * x) := by
    have h := OMACM2.cm2G_oddKernel_quarter_fe (v := 2 / w) (by positivity)
    rw [show (2 / w) ^ 2 = 16 * (1 / (8 * x)) by rw [hx2]; field_simp; ring,
      show (4 / (2 / w)) ^ 2 = 8 * x by rw [hx2]; field_simp; ring] at h
    rw [h]
    field_simp
    norm_num
  have e2 : HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * (1 / (8 * x))) =
      w * HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (2 * x) := by
    have h := OMACM2.cm2G_evenKernel_half_fe hw
    rw [show (1 / w) ^ 2 = 4 * (1 / (8 * x)) by rw [hx2]; field_simp; ring, hw2] at h
    rw [h]
    field_simp
  have e3 := cm8ThB_kernel_identity (y := x / 2) (by positivity)
  rw [show 16 * (x / 2) = 8 * x by ring, show 4 * (x / 2) = 2 * x by ring,
    show 16 * (2 * (x / 2)) = 16 * x by ring, show 4 * (2 * (x / 2)) = 4 * x by ring] at e3
  have hw4 : w ^ 4 = 4 * x ^ 2 := by
    rw [hx2]
    ring
  rw [e1, e2]
  linear_combination (4 * w ^ 4) * e3 +
    (8 * HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * x) *
      HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * x)) * hw4

theorem thetaTw_functional_equation {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-(Real.pi / Real.sqrt 8) * n / t)) =
      t ^ 2 * ∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-(Real.pi / Real.sqrt 8) * n * t) := by
  have hs : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  generalize Real.sqrt 8 = s at hs hs2 ⊢
  have hx : 0 < t / s := by positivity
  have h1 := (cm8ThB_hasSum_theta (x := 1 / (8 * (t / s))) (by positivity)).tsum_eq
  have h2 := (cm8ThB_hasSum_theta hx).tsum_eq
  have h3 : (∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-(Real.pi / s) * n / t)) =
      ∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-Real.pi * n * (1 / (8 * (t / s)))) := by
    refine tsum_congr fun n ↦ ?_
    congr 2
    have e : 8 * (t / s) = s * t := by
      rw [← mul_div_assoc, div_eq_iff hs.ne']
      linear_combination (-t) * hs2
    rw [e]
    field_simp
  have h4 : (∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-(Real.pi / s) * n * t)) =
      ∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-Real.pi * n * (t / s)) := by
    refine tsum_congr fun n ↦ ?_
    congr 2
    field_simp
  rw [h3, h4, h1, h2, cm8ThB_theta_fe hx]
  have h5 : 8 * (t / s) ^ 2 = t ^ 2 := by
    rw [div_pow, hs2]
    field_simp
  rw [h5]

end OMACM8

end cm8ThB_piece

section cm8HE_piece

namespace OMACM8

lemma cm8HE_c_zero {c : ℕ → ℝ} (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) : c 0 = 0 := by
  have h0 : |c 0| ≤ 0 := by
    have h := hbound 0
    rwa [Nat.cast_zero, mul_zero] at h
  exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))

lemma cm8HE_summable_major {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) :
    Summable fun n : ℕ => 3 * ((n : ℝ) ^ 1 * Real.exp (-(κ * a) * n)) := by
  have h : 0 < κ * a := mul_pos hκ ha
  exact (Real.summable_pow_mul_exp_neg_nat_mul 1 h).mul_left 3

lemma cm8HE_norm_term_le {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    {a t : ℝ} (hat : a ≤ t) (n : ℕ) :
    ‖c n * Real.exp (-κ * n * t)‖ ≤ 3 * ((n : ℝ) ^ 1 * Real.exp (-(κ * a) * n)) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  have h1 : Real.exp (-κ * n * t) ≤ Real.exp (-(κ * a) * n) := by
    apply Real.exp_le_exp.mpr
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg (mul_nonneg hκ.le h0) (sub_nonneg.mpr hat)]
  calc |c n| * Real.exp (-κ * n * t)
      ≤ (3 * n) * Real.exp (-(κ * a) * n) := by
        gcongr
        exact hbound n
    _ = 3 * ((n : ℝ) ^ 1 * Real.exp (-(κ * a) * n)) := by ring

lemma cm8HE_summable_theta {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => c n * Real.exp (-κ * n * t) :=
  Summable.of_norm_bounded (cm8HE_summable_major hκ ht) (cm8HE_norm_term_le hκ hbound le_rfl)

lemma cm8HE_continuousOn_theta {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    ContinuousOn (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-κ * n * t)) (Set.Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  have hmem : Set.Ioi (x / 2) ∈ nhds x := Ioi_mem_nhds (by linarith)
  have hc : ContinuousOn (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-κ * n * t))
      (Set.Ioi (x / 2)) := by
    refine continuousOn_tsum (fun n => ?_) (cm8HE_summable_major hκ (half_pos hx0)) ?_
    · fun_prop
    · intro n t ht
      exact cm8HE_norm_term_le hκ hbound (le_of_lt ht) n
  exact (hc.continuousAt hmem).continuousWithinAt

lemma cm8HE_norm_term_le_exp {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    ‖c n * Real.exp (-κ * n * t)‖ ≤
      3 * ((n : ℝ) ^ 1 * Real.exp (-(κ * (1 / 2)) * n)) * Real.exp (-(κ / 2) * t) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : |c 0| = 0 := abs_eq_zero.mpr (cm8HE_c_zero hbound)
    simp [h1]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : Real.exp (-κ * n * t) ≤
        Real.exp (-(κ * (1 / 2)) * n) * Real.exp (-(κ / 2) * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have key : (n : ℝ) / 2 + t / 2 ≤ n * t := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left key hκ.le]
    calc |c n| * Real.exp (-κ * n * t)
        ≤ (3 * n) * (Real.exp (-(κ * (1 / 2)) * n) * Real.exp (-(κ / 2) * t)) := by
          gcongr
          exact hbound n
      _ = _ := by ring

lemma cm8HE_theta_bound {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      ‖∑' n : ℕ, c n * Real.exp (-κ * n * t)‖ ≤ C * Real.exp (-(κ / 2) * t) := by
  refine ⟨∑' n : ℕ, 3 * ((n : ℝ) ^ 1 * Real.exp (-(κ * (1 / 2)) * n)), fun t ht => ?_⟩
  have hs := (cm8HE_summable_major (a := 1 / 2) hκ (by norm_num)).hasSum.mul_right
    (Real.exp (-(κ / 2) * t))
  exact tsum_of_norm_bounded hs (cm8HE_norm_term_le_exp hκ hbound ht)

lemma cm8HE_theta_isBigO {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ))
      (fun t : ℝ => t ^ r) := by
  obtain ⟨C, hC⟩ := cm8HE_theta_bound hκ hbound
  have h1 : Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ))
      (fun t : ℝ => Real.exp (-(κ / 2) * t)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hC t ht
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop (half_pos hκ) r).isBigO

lemma cm8HE_theta_fe {c : ℕ → ℝ} {κ : ℝ}
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-κ * n / t)) =
      t ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * t)) {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, c n * Real.exp (-κ * n * (1 / x))) =
      x ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * x) := by
  rw [← hFE x hx]
  refine tsum_congr fun n => ?_
  rw [mul_one_div]

lemma cm8HE_mellin_theta_entire {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-κ * n / t)) =
      t ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * t)) :
    Differentiable ℂ
        (mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ))) ∧
      ∀ s : ℂ, MellinConvergent
        (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s :=
  OMACM.cmG_mellin_entire_of_fe
    (F := fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn (cm8HE_continuousOn_theta hκ hbound))
    (fun x hx => by rw [cm8HE_theta_fe hFE hx, Real.rpow_two, Complex.ofReal_mul])
    (cm8HE_theta_isBigO hκ hbound)

lemma cm8HE_mellin_theta_eq {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hc0 : c 0 = 0)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) {s : ℂ}
    (hs : 0 < s.re) (hsum : LSeriesSummable (fun n : ℕ ↦ (c n : ℂ)) s) :
    mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s =
      Complex.Gamma s * (κ : ℂ) ^ (-s) * LSeries (fun n : ℕ ↦ (c n : ℂ)) s := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hmel : HasSum (fun n : ℕ => Complex.Gamma s * (c n : ℂ) / ((κ * n : ℝ) : ℂ) ^ s)
      (mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s) := by
    refine hasSum_mellin (a := fun n : ℕ => (c n : ℂ)) (p := fun n : ℕ => κ * n)
      (fun n => ?_) hs (fun t ht => ?_) ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · left
        simp [hc0]
      · right
        have : (0 : ℝ) < n := by exact_mod_cast hn
        positivity
    · have h := Complex.hasSum_ofReal.mpr
        (cm8HE_summable_theta hκ hbound (Set.mem_Ioi.mp ht)).hasSum
      have hfun : (fun n : ℕ => ((c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) =
          fun n : ℕ => (c n : ℂ) * ((Real.exp (-(κ * n) * t) : ℝ) : ℂ) := by
        funext n
        rw [Complex.ofReal_mul]
        congr 3
        ring
      rw [hfun] at h
      exact h
    · have h2 := hsum.norm.mul_left (κ ^ (-s.re))
      refine h2.congr fun n => ?_
      rw [LSeries.norm_term_eq]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hc0]
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hn0 _
        have h2 : (0 : ℝ) < κ ^ s.re := Real.rpow_pos_of_pos hκ _
        rw [if_neg hn.ne', Real.mul_rpow hκ.le (Nat.cast_nonneg n), Real.rpow_neg hκ.le]
        field_simp
  have hL : HasSum (fun n : ℕ => Complex.Gamma s * (κ : ℂ) ^ (-s) *
      LSeries.term (fun n : ℕ ↦ (c n : ℂ)) s n)
      (Complex.Gamma s * (κ : ℂ) ^ (-s) * LSeries (fun n : ℕ ↦ (c n : ℂ)) s) :=
    hsum.hasSum.mul_left _
  have hfun : (fun n : ℕ => Complex.Gamma s * (c n : ℂ) / ((κ * n : ℝ) : ℂ) ^ s) =
      fun n : ℕ => Complex.Gamma s * (κ : ℂ) ^ (-s) *
        LSeries.term (fun n : ℕ ↦ (c n : ℂ)) s n := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc0]
    · have hn0 : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have h1 : ((n : ℕ) : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hn0 h.1
      have h2 : (κ : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hκc h.1
      rw [LSeries.term_of_ne_zero hn.ne', Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hκ.le (Nat.cast_nonneg n), Complex.cpow_neg,
        Complex.ofReal_natCast]
      field_simp
  rw [hfun] at hmel
  exact hmel.unique hL

lemma cm8HE_integral_exp {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in Set.Ioi (1 : ℝ), Real.exp (-κ * n * t) = Real.exp (-κ * n) / (κ * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : -κ * n < 0 := by
    have := mul_pos hκ hn0
    linarith
  rw [integral_exp_mul_Ioi ha 1, mul_one, neg_mul, neg_div_neg_eq]

lemma cm8HE_integrable_term {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) (n : ℕ) :
    MeasureTheory.Integrable (fun t : ℝ => c n * Real.exp (-κ * n * t))
      (MeasureTheory.volume.restrict (Set.Ioi 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : (fun t : ℝ => c 0 * Real.exp (-κ * ((0 : ℕ) : ℝ) * t)) = fun _ : ℝ => (0 : ℝ) := by
      funext t
      rw [cm8HE_c_zero hbound, zero_mul]
    rw [e]
    exact MeasureTheory.integrable_zero ℝ ℝ _
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h := (exp_neg_integrableOn_Ioi 1 (mul_pos hκ hn0)).const_mul (c n)
    simp only [neg_mul] at h ⊢
    exact h

lemma cm8HE_integral_norm_term (c : ℕ → ℝ) (κ : ℝ) (n : ℕ) :
    ∫ t in Set.Ioi (1 : ℝ), ‖c n * Real.exp (-κ * n * t)‖ =
      |c n| * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-κ * n * t) := by
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  show ‖c n * Real.exp (-κ * n * t)‖ = |c n| * Real.exp (-κ * n * t)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma cm8HE_abs_mul_integral_le {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) (n : ℕ) :
    |c n| * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-κ * n * t) ≤ 3 / κ * Real.exp (-κ * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : |c 0| = 0 := abs_eq_zero.mpr (cm8HE_c_zero hbound)
    rw [h0, zero_mul]
    positivity
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [cm8HE_integral_exp hκ hn]
    calc |c n| * (Real.exp (-κ * n) / (κ * n))
        ≤ (3 * n) * (Real.exp (-κ * n) / (κ * n)) :=
          mul_le_mul_of_nonneg_right (hbound n) (by positivity)
      _ = 3 / κ * Real.exp (-κ * n) := by
          field_simp

lemma cm8HE_summable_abs {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    Summable fun n : ℕ => |c n| * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-κ * n * t) := by
  have hmajor : Summable fun n : ℕ => 3 / κ * Real.exp (-κ * n) := by
    have h2 := (Real.summable_pow_mul_exp_neg_nat_mul 0 hκ).mul_left (3 / κ)
    simp only [pow_zero, one_mul] at h2
    exact h2
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg _)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le))
    (cm8HE_abs_mul_integral_le hκ hbound) hmajor

lemma cm8HE_integral_theta_eq_tsum {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n) :
    (∫ t in Set.Ioi (1 : ℝ), ∑' n : ℕ, c n * Real.exp (-κ * n * t)) =
      1 / κ * ∑' n : ℕ, c n * Real.exp (-κ * n) / n := by
  have hsum : Summable fun n : ℕ =>
      ∫ t in Set.Ioi (1 : ℝ), ‖c n * Real.exp (-κ * n * t)‖ := by
    simp only [cm8HE_integral_norm_term]
    exact cm8HE_summable_abs hκ hbound
  have h := MeasureTheory.integral_tsum_of_summable_integral_norm
    (cm8HE_integrable_term hκ hbound) hsum
  rw [← h, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cm8HE_c_zero hbound]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [MeasureTheory.integral_const_mul, cm8HE_integral_exp hκ hn]
    field_simp

lemma cm8HE_mellin_theta_one {c : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, |c n| ≤ 3 * n)
    (hFE : ∀ t : ℝ, 0 < t → (∑' n : ℕ, c n * Real.exp (-κ * n / t)) =
      t ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * t)) :
    mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) 1 =
      ((2 / κ * ∑' n : ℕ, c n * Real.exp (-κ * n) / n : ℝ) : ℂ) := by
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) (Set.Ioi 0) := by
    have h := (cm8HE_mellin_theta_entire hκ hbound hFE).2 1
    unfold MellinConvergent at h
    simp only [sub_self, Complex.cpow_zero, one_smul] at h
    exact h
  have hintR : MeasureTheory.IntegrableOn
      (fun t : ℝ => ∑' n : ℕ, c n * Real.exp (-κ * n * t)) (Set.Ioi 0) := by
    have h := hint.re
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
    exact h
  have hmel :
      mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) 1 =
        ((∫ t in Set.Ioi 0, ∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ) := by
    unfold mellin
    simp only [sub_self, Complex.cpow_zero, one_smul]
    exact integral_ofReal
  rw [hmel, OMACM2.cm2H_integral_Ioi_eq_two_mul hintR (fun x hx => cm8HE_theta_fe hFE hx),
    cm8HE_integral_theta_eq_tsum hκ hbound]
  congr 1
  ring

end OMACM8

end cm8HE_piece

section cm8NumB_piece

namespace OMACM8

lemma cm8NumB_kappa_ge_one : (1 : ℝ) ≤ Real.pi / Real.sqrt 8 := by
  have h8 : Real.sqrt 8 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h80 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_gt_three
  rw [le_div_iff₀ h80]
  linarith

lemma cm8NumB_x_pos : 0 < Real.exp (-(Real.pi / Real.sqrt 8)) := Real.exp_pos _

lemma cm8NumB_x_le : Real.exp (-(Real.pi / Real.sqrt 8)) ≤ 1 / 2 := by
  have hk := cm8NumB_kappa_ge_one
  have h1 := Real.add_one_le_exp (Real.pi / Real.sqrt 8)
  have h2 : (2 : ℝ) ≤ Real.exp (Real.pi / Real.sqrt 8) := by linarith
  have h3 : Real.exp (Real.pi / Real.sqrt 8) * Real.exp (-(Real.pi / Real.sqrt 8)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (Real.exp_pos (-(Real.pi / Real.sqrt 8))).le]

lemma cm8NumB_x_lt_one : Real.exp (-(Real.pi / Real.sqrt 8)) < 1 := by
  have h := cm8NumB_x_le
  linarith

lemma cm8NumB_exp_eq (n : ℕ) :
    Real.exp (-(Real.pi / Real.sqrt 8) * n) = Real.exp (-(Real.pi / Real.sqrt 8)) ^ n := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

noncomputable def cm8NumB_term (n : ℕ) : ℝ :=
  (cmTw n : ℝ) * Real.exp (-(Real.pi / Real.sqrt 8) * n) / n

lemma cm8NumB_cmTw_eq_zero {n : ℕ} (h : n % 4 ≠ 1) : cmTw n = 0 := by
  rw [cmTw, OMACM.cmD_coeff_eq_zero h, mul_zero]

lemma cm8NumB_cmTw_one : cmTw 1 = 1 := by
  rw [cmTw, OMACM.cmCoeff_one, mul_one]
  rfl

lemma cm8NumB_abs_coeff_le (n : ℕ) : |(cmTw n : ℝ)| ≤ 3 * n := by
  have h : ((|cmTw n| : ℤ) : ℝ) ≤ ((3 * (n : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr (abs_cmTw_le n)
  rw [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h
  exact h

lemma cm8NumB_abs_term_le (n : ℕ) :
    |cm8NumB_term n| ≤ 3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ n := by
  have hx0 := cm8NumB_x_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cm8NumB_term, Nat.cast_zero, div_zero, abs_zero]
    positivity
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [cm8NumB_term, cm8NumB_exp_eq, abs_div, abs_mul, abs_of_pos hn0,
      abs_of_pos (pow_pos hx0 n), div_le_iff₀ hn0]
    calc |(cmTw n : ℝ)| * Real.exp (-(Real.pi / Real.sqrt 8)) ^ n
        ≤ 3 * n * Real.exp (-(Real.pi / Real.sqrt 8)) ^ n :=
          mul_le_mul_of_nonneg_right (cm8NumB_abs_coeff_le n) (pow_pos hx0 n).le
      _ = 3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ n * n := by ring

lemma cm8NumB_summable : Summable cm8NumB_term := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one cm8NumB_x_pos.le cm8NumB_x_lt_one).mul_left 3) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact cm8NumB_abs_term_le n

lemma cm8NumB_head :
    ∑ i ∈ Finset.range 5, cm8NumB_term i = Real.exp (-(Real.pi / Real.sqrt 8)) := by
  have t0 : cm8NumB_term 0 = 0 := by
    rw [cm8NumB_term, cm8NumB_cmTw_eq_zero (by norm_num), Int.cast_zero, zero_mul, zero_div]
  have t1 : cm8NumB_term 1 = Real.exp (-(Real.pi / Real.sqrt 8)) := by
    rw [cm8NumB_term, cm8NumB_cmTw_one, Int.cast_one, one_mul, Nat.cast_one, mul_one, div_one]
  have t2 : cm8NumB_term 2 = 0 := by
    rw [cm8NumB_term, cm8NumB_cmTw_eq_zero (by norm_num), Int.cast_zero, zero_mul, zero_div]
  have t3 : cm8NumB_term 3 = 0 := by
    rw [cm8NumB_term, cm8NumB_cmTw_eq_zero (by norm_num), Int.cast_zero, zero_mul, zero_div]
  have t4 : cm8NumB_term 4 = 0 := by
    rw [cm8NumB_term, cm8NumB_cmTw_eq_zero (by norm_num), Int.cast_zero, zero_mul, zero_div]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [t0, t1, t2, t3, t4]
  ring

lemma cm8NumB_tail_ge :
    -(3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ 5 *
        (1 - Real.exp (-(Real.pi / Real.sqrt 8)))⁻¹) ≤
      ∑' n : ℕ, cm8NumB_term (n + 5) := by
  have hx0 := cm8NumB_x_pos
  have hx1 := cm8NumB_x_lt_one
  have hg := ((hasSum_geometric_of_lt_one hx0.le hx1).mul_left
    (3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ 5)).neg
  refine hasSum_le (fun n ↦ ?_) hg ((summable_nat_add_iff 5).mpr cm8NumB_summable).hasSum
  have h := cm8NumB_abs_term_le (n + 5)
  have h2 : 3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ (n + 5) =
      3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ 5 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ n := by
    rw [pow_add]
    ring
  have h3 := neg_abs_le (cm8NumB_term (n + 5))
  linarith

theorem tsum_cmTw_pos :
    0 < ∑' n : ℕ, (cmTw n : ℝ) * Real.exp (-(Real.pi / Real.sqrt 8) * n) / n := by
  show 0 < ∑' n : ℕ, cm8NumB_term n
  rw [← cm8NumB_summable.sum_add_tsum_nat_add 5, cm8NumB_head]
  have htail := cm8NumB_tail_ge
  have hx0 := cm8NumB_x_pos
  have hx := cm8NumB_x_le
  have h4 : Real.exp (-(Real.pi / Real.sqrt 8)) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hx0.le hx 4
  have h1 : 3 * Real.exp (-(Real.pi / Real.sqrt 8)) ^ 5 *
      (1 - Real.exp (-(Real.pi / Real.sqrt 8)))⁻¹ < Real.exp (-(Real.pi / Real.sqrt 8)) := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr h4), mul_nonneg hx0.le (sub_nonneg.mpr hx)]
  linarith

end OMACM8

end cm8NumB_piece

section cm8NumD_piece

namespace OMACM8

lemma cm8NumD_abs_chi8Z_le (n : ℕ) : |chi8Z n| ≤ 1 := by
  unfold chi8Z
  split_ifs
  · exact abs_one.le
  · rw [abs_neg]
    exact abs_one.le
  · rw [abs_zero]
    exact zero_le_one

end OMACM8

end cm8NumD_piece

namespace OMACM8

theorem not_dvd_two_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {d : ℤ} (k : ℕ)
    (h : d = 2 ^ k ∨ d = -2 ^ k) : ¬ (p : ℤ) ∣ d := by
  intro hd
  have h' : (p : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := by
    rcases h with h | h
    · rw [h] at hd; simpa using hd
    · rw [h] at hd; simpa using (dvd_neg.mp hd)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h')))

theorem trace_W4 (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card (OMACM.W4.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      OMACM.cmCoeff p := by
  haveI := OMACM.isElliptic_E4
  have hb := (OMAAE.bridge OMACM.E4 OMACM.W4 1 (by rw [one_smul, OMACM.W4_map_eq]) p hp.out
    (OMACM.not_dvd_W4_Δ hp.out hp2)).1
  rw [← hb, OMACM.LFunction_E4_prime hp.out hp2]

end OMACM8

namespace OMATW

abbrev ETw (D n : ℤ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, ((-(D * n ^ 2) : ℤ) : ℚ), 0⟩

noncomputable def baseCoeff (D : ℤ) : ℕ → ℤ :=
  if D = 4 ∨ D = -1 then OMACM.cmCoeff
  else if D = 1 ∨ D = -4 then OMACM8.cmTw
  else if D = 2 ∨ D = -8 then OMACM2.cm2Coeff
  else OMACM8.cm2Tw

noncomputable def twCoeff (D n : ℤ) (m : ℕ) : ℤ := jacobiSym n m * baseCoeff D m

noncomputable def latticeCoeff (φa φb : ℤ → ℤ → ℤ) (m : ℕ) : ℤ :=
  ∑ v ∈ ((Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = m), (φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2)

def IsPeriodic2 (M : ℕ) (φ : ℤ → ℤ → ℤ) : Prop :=
  ∀ a b : ℤ, φ (a + M) b = φ a b ∧ φ a (b + M) = φ a b

end OMATW

section tw4A1_piece

namespace OMATW

section tw4A1_Divisibility

lemma tw4A1_pow_dvd_of_pow_dvd_cube {R : Type*} [CommRing R] [IsDomain R] {π : R}
    (hπ : Prime π) (k : ℕ) (a : R) (h : π ^ (3 * k) ∣ a ^ 3) : π ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨b, rfl⟩ : π ∣ a :=
      hπ.dvd_of_dvd_pow ((dvd_pow_self π (by omega)).trans h)
    obtain ⟨c, hc⟩ := h
    have hb : π ^ (3 * k) ∣ b ^ 3 := by
      refine ⟨c, mul_left_cancel₀ (pow_ne_zero 3 hπ.ne_zero) ?_⟩
      rw [← mul_pow, hc]
      ring
    rw [pow_succ']
    exact mul_dvd_mul_left π (ih b hb)

lemma tw4A1_dvd_of_intCast {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (hπ : ¬ IsUnit ((p : ℕ) : R)) (n : ℤ) (h : ((p : ℕ) : R) ∣ (n : R)) : (p : ℤ) ∣ n := by
  by_contra hn
  obtain ⟨x, y, hxy⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hn
  refine hπ (isUnit_of_dvd_one ?_)
  have e := congrArg (Int.cast : ℤ → R) hxy
  push_cast at e
  rw [← e]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)

end tw4A1_Divisibility

section tw4A1_MinimalInvariance

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma tw4A1_not_isUnit {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) :
    ¬ IsUnit π := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, hπ]
  exact Ideal.mem_span_singleton_self π

lemma tw4A1_ne_zero {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) : π ≠ 0 := by
  intro h0
  apply IsDiscreteValuationRing.not_a_field R
  rw [hπ, h0]
  exact Ideal.span_singleton_eq_bot.mpr rfl

lemma tw4A1_prime {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) : Prime π := by
  rw [← Ideal.span_singleton_prime (tw4A1_ne_zero hπ), ← hπ]
  infer_instance

theorem tw4A1_isMinimal_of_uniformizer {π : R}
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) (h2 : ¬ π ∣ 2) (a : R)
    (hπa : π ∣ a) (ha : ¬ π ^ 4 ∣ a) :
    IsMinimal R ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).map (algebraMap R K)) ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).map (algebraMap R K)).Δ < 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).map (algebraMap R K)).c₄ < 1 := by
  have hπp : Prime π := tw4A1_prime hπ
  have hΔ₀ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).Δ = -64 * a ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hc₀ : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve R).c₄ = -48 * a := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  set W₀ : WeierstrassCurve R := ⟨0, 0, 0, a, 0⟩
  have hint : IsIntegral R (W₀.map (algebraMap R K)) := ⟨⟨W₀, rfl⟩⟩
  have hint1 : IsIntegral R ((1 : VariableChange K) • W₀.map (algebraMap R K)) := by
    rw [one_smul]
    exact hint
  refine ⟨⟨⟨hint1, fun C hC _ => ?_⟩⟩, ?_, ?_⟩
  · obtain ⟨W₁, hW₁⟩ := hC.integral
    have hu : 1 ≤ valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hlt.le
      have hrm : r ∈ IsLocalRing.maximalIdeal R := by
        rw [← hr] at hlt
        exact (valuation_lt_one_iff_mem _ _).mp hlt
      rw [hπ, Ideal.mem_span_singleton] at hrm
      obtain ⟨r', rfl⟩ := hrm
      have hinv : ((C.u⁻¹ : Kˣ) : K) * algebraMap R K (π * r') = 1 := by
        rw [hr]
        exact Units.inv_mul C.u
      have hΔ₁ : W₁.Δ * (π * r') ^ 12 = -64 * a ^ 3 := by
        apply IsFractionRing.injective R K
        have h1 := variableChange_Δ (W₀.map (algebraMap R K)) C
        rw [hW₁] at h1
        have h1' : algebraMap R K W₁.Δ = ((C.u⁻¹ : Kˣ) : K) ^ 12 * algebraMap R K W₀.Δ := by
          simpa only [WeierstrassCurve.baseChange, map_Δ] using h1
        rw [map_mul, map_pow, h1', hΔ₀, mul_right_comm, ← mul_pow, hinv, one_pow, one_mul]
      have h64 : ¬ π ∣ (64 : R) := by
        have h : (64 : R) = 2 ^ 6 := by norm_num
        rw [h]
        exact fun hd => h2 (hπp.dvd_of_dvd_pow hd)
      have h12 : π ^ (3 * 4) ∣ a ^ 3 :=
        hπp.pow_dvd_of_dvd_mul_left 12 h64 ⟨-(W₁.Δ * r' ^ 12), by linear_combination hΔ₁⟩
      exact ha (tw4A1_pow_dvd_of_pow_dvd_cube hπp 4 a h12)
    refine Subtype.coe_le_coe.mp ?_
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, one_smul,
      variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hu))
  · rw [map_Δ, hΔ₀]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change -64 * a ^ 3 ∈ IsLocalRing.maximalIdeal R
    rw [hπ, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_left (dvd_pow hπa (by norm_num)) _
  · rw [map_c₄, hc₀]
    refine (valuation_lt_one_iff_mem _ _).mpr ?_
    change -48 * a ∈ IsLocalRing.maximalIdeal R
    rw [hπ, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_left hπa _

lemma tw4A1_pow_dvd_of_intCast {p : ℕ} (hp : p.Prime)
    (hπ : IsLocalRing.maximalIdeal R = Ideal.span {((p : ℕ) : R)}) (k : ℕ) (n : ℤ)
    (h : ((p : ℕ) : R) ^ k ∣ (n : R)) : (p : ℤ) ^ k ∣ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ : (p : ℤ) ∣ n :=
      tw4A1_dvd_of_intCast hp (tw4A1_not_isUnit hπ) n
        ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans h)
    obtain ⟨d, hd⟩ := h
    have hm : ((p : ℕ) : R) ^ k ∣ (m : R) := by
      refine ⟨d, mul_left_cancel₀ (tw4A1_ne_zero hπ) ?_⟩
      have e : ((p : ℕ) : R) * (m : R) = (((p : ℤ) * m : ℤ) : R) := by
        push_cast
        ring
      rw [e, hd]
      ring
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih m hm)

end tw4A1_MinimalInvariance

section tw4A1_Rationals

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain NumberField

theorem tw4A1_localPolynomial (a : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpa : (p : ℤ) ∣ a) (hp4 : ¬ (p : ℤ) ^ 4 ∣ a) :
    ((⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localPolynomial
          ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
            HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ) = 1 := by
  set v : HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)
  have hπ : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
      Ideal.span {((p : ℕ) : v.adicCompletionIntegers ℚ)} :=
    OMACM2.cm2F_maximalIdeal_adicCompletionIntegers_symm ⟨p, hp⟩
  have h2 : ¬ ((p : ℕ) : v.adicCompletionIntegers ℚ) ∣ 2 := by
    intro h
    have h' : ((p : ℕ) : v.adicCompletionIntegers ℚ) ∣
        ((2 : ℤ) : v.adicCompletionIntegers ℚ) := by
      rwa [Int.cast_ofNat]
    have h3 : (p : ℤ) ∣ 2 := tw4A1_dvd_of_intCast hp (tw4A1_not_isUnit hπ) 2 h'
    have h4 : p ∣ 2 := by exact_mod_cast h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4)
  have hπa : ((p : ℕ) : v.adicCompletionIntegers ℚ) ∣
      ((a : ℤ) : v.adicCompletionIntegers ℚ) := by
    have h := Int.cast_dvd_cast (α := v.adicCompletionIntegers ℚ) _ _ hpa
    rwa [Int.cast_natCast] at h
  have hπ4 : ¬ ((p : ℕ) : v.adicCompletionIntegers ℚ) ^ 4 ∣
      ((a : ℤ) : v.adicCompletionIntegers ℚ) :=
    fun h => hp4 (tw4A1_pow_dvd_of_intCast hp hπ 4 a h)
  obtain ⟨hmin, hΔ, hc₄⟩ := tw4A1_isMinimal_of_uniformizer (R := v.adicCompletionIntegers ℚ)
    (K := v.adicCompletion ℚ) hπ h2 (a : v.adicCompletionIntegers ℚ) hπa hπ4
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hp4 (dvd_zero _)
  have hE : (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
    have hΔ' : (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).Δ = -64 * (a : ℚ) ^ 3 := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [WeierstrassCurve.isElliptic_iff, hΔ', isUnit_iff_ne_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (by exact_mod_cast ha0))
  have hell : ((⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).baseChange
      (v.adicCompletion ℚ)).IsElliptic :=
    inferInstanceAs ((⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).map
      (algebraMap ℚ (v.adicCompletion ℚ))).IsElliptic
  refine OMACM2.cm2F_localPolynomial_eq_one_of_isMinimal _ _ hΔ hc₄ 1 ?_
  rw [one_smul]
  ext <;> simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_zero, map_intCast]

end tw4A1_Rationals

theorem LFunction_prime_pow_of_additive (a : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpa : (p : ℤ) ∣ a) (hp4 : ¬ (p : ℤ) ^ 4 ∣ a) (j : ℕ) :
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ).LFunction (p ^ (j + 1)) = 0 := by
  have h := OMACM2.cm2F_LFunction_prime_pow (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ)
    ⟨p, hp⟩ (j + 1)
  have hps : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    have h1 := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    rwa [one_mul] at h1
  unfold WeierstrassCurve.localPowerSeries at h
  rw [tw4A1_localPolynomial a p hp hp2 hpa hp4, Polynomial.coe_one, hps] at h
  rw [h, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j)]

end OMATW

end tw4A1_piece

section tw4A2_piece

namespace OMATW

theorem tw4A2_not_dvd_of_dvd_eight {D : ℤ} (hD : D ∣ 8) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ (p : ℤ) ∣ D := by
  intro h
  exact OMACM8.not_dvd_two_pow hp hp2 (d := 8) 3 (Or.inl (by norm_num)) (h.trans hD)

theorem tw4A2_ne_zero_of_dvd_eight {D : ℤ} (hD : D ∣ 8) : D ≠ 0 := by
  rintro rfl
  rw [zero_dvd_iff] at hD
  norm_num at hD

theorem tw4A2_not_sixteen_dvd {D n : ℤ} (hD : D ∣ 8) (hodd : Odd n) :
    ¬ (16 : ℤ) ∣ -(D * n ^ 2) := by
  intro h
  rw [dvd_neg] at h
  have h1 : (8 : ℤ) * 2 ∣ 8 * n ^ 2 := by
    have h16 : (8 : ℤ) * 2 = 16 := by norm_num
    rw [h16]
    exact h.trans (mul_dvd_mul_right hD _)
  have h2 : (2 : ℤ) ∣ n ^ 2 := (mul_dvd_mul_iff_left (by norm_num)).mp h1
  have h3 : (2 : ℤ) ∣ n := Int.prime_two.dvd_of_dvd_pow h2
  exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h3)

theorem tw4A2_not_pow_four_dvd {D n : ℤ} (hD : D ∣ 8) (hn : Squarefree n) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ^ 4 ∣ -(D * n ^ 2) := by
  intro h
  rw [dvd_neg] at h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p : ℤ) ^ 4 ∣ n ^ 2 :=
    hpZ.pow_dvd_of_dvd_mul_left 4 (tw4A2_not_dvd_of_dvd_eight hD hp hp2) h
  have h2 : ((p : ℤ) ^ 2) ^ 2 ∣ n ^ 2 := by rwa [← pow_mul]
  have h3 : (p : ℤ) ^ 2 ∣ n := (Int.pow_dvd_pow_iff two_ne_zero).mp h2
  rw [pow_two] at h3
  exact hpZ.not_isUnit (hn _ h3)

theorem tw4A2_intCast_ne_zero {p : ℕ} {d : ℤ} (h : ¬ (p : ℤ) ∣ d) : ((d : ℤ) : ZMod p) ≠ 0 :=
  fun h0 ↦ h ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h0)

theorem tw4A2_Δ (a : ℤ) : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).Δ = -64 * a ^ 3 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem tw4A2_map_eq (a : ℤ) : (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) =
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ) := by
  ext
  · exact map_zero (Int.castRingHom ℚ)
  · exact map_zero (Int.castRingHom ℚ)
  · exact map_zero (Int.castRingHom ℚ)
  · exact eq_intCast (Int.castRingHom ℚ) a
  · exact map_zero (Int.castRingHom ℚ)

theorem tw4A2_isElliptic (a : ℤ) (ha : a ≠ 0) :
    (⟨0, 0, 0, (a : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [← tw4A2_map_eq, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ,
    isUnit_iff_ne_zero, tw4A2_Δ, eq_intCast, Int.cast_ne_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)

theorem tw4A2_not_dvd_Δ {D n : ℤ} (hD : D ∣ 8) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : ¬ (p : ℤ) ∣ n) :
    ¬ (p : ℤ) ∣ (⟨0, 0, 0, -(D * n ^ 2), 0⟩ : WeierstrassCurve ℤ).Δ := by
  rw [tw4A2_Δ]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro h
  rcases hpZ.dvd_or_dvd h with h | h
  · exact OMACM8.not_dvd_two_pow hp hp2 (d := -64) 6 (Or.inr (by norm_num)) h
  · have h1 := hpZ.dvd_of_dvd_pow h
    rw [dvd_neg] at h1
    rcases hpZ.dvd_or_dvd h1 with h2 | h2
    · exact tw4A2_not_dvd_of_dvd_eight hD hp hp2 h2
    · exact hpn (hpZ.dvd_of_dvd_pow h2)

theorem tw4A2_jacobiSym_eq_or (p : ℕ) [Fact p.Prime] (n : ℤ) (hn : ((n : ℤ) : ZMod p) ≠ 0) :
    jacobiSym n p = 1 ∨ jacobiSym n p = -1 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact legendreSym.eq_one_or_neg_one p hn

theorem tw4A2_jacobiSym_eq_zero (p : ℕ) [Fact p.Prime] (n : ℤ) (h : (p : ℤ) ∣ n) :
    jacobiSym n p = 0 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr h

theorem tw4A2_jacobiSym_cast (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (n : ℤ) :
    ((jacobiSym n p : ℤ) : ZMod p) = ((n : ℤ) : ZMod p) ^ (2 * ((p - 1) / 4)) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]
  congr 1
  omega

theorem tw4A2_trace_twist (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (D n : ℤ)
    (hD : ((D : ℤ) : ZMod p) ≠ 0) (hn : ((n : ℤ) : ZMod p) ≠ 0) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -(D * n ^ 2), 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      jacobiSym n p * ((p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -D, 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) := by
  have hDn : (((D * n ^ 2 : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul, Int.cast_pow]
    exact mul_ne_zero hD (pow_ne_zero 2 hn)
  rcases OMACM8.cm8CntA_mod_four p hp2 with hp | hp
  ·
    refine OMACM8.cm8CntA_trace_eq_mul p hp (D * n ^ 2) D hDn hD (jacobiSym n p)
      (tw4A2_jacobiSym_eq_or p n hn) ?_
    rw [tw4A2_jacobiSym_cast p hp n, Int.cast_mul, Int.cast_pow, pow_mul, ← mul_pow]
    congr 1
    ring
  ·
    rw [(OMACM8.cm8CntA_card_point_gen p hp2 (D * n ^ 2) hDn).1 hp,
      (OMACM8.cm8CntA_card_point_gen p hp2 D hD).1 hp]
    ring

theorem tw4A2_LFunction_ETw_of (D : ℤ) (hD : D ∣ 8) (c : ℕ → ℤ) (c0 : c 0 = 0) (c1 : c 1 = 1)
    (cmul : ∀ {m n : ℕ}, m.Coprime n → c (m * n) = c m * c n)
    (c2 : ∀ j : ℕ, c (2 ^ (j + 1)) = 0)
    (crec : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∀ j : ℕ,
      c (p ^ (j + 2)) = c p * c (p ^ (j + 1)) - (p : ℤ) * c (p ^ j))
    (hbase : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -D, 0⟩ : WeierstrassCurve ℤ).map
        (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = c p)
    (n : ℤ) (hn : Squarefree n) (hodd : Odd n) (m : ℕ) :
    (ETw D n).LFunction m = jacobiSym n m * c m := by
  have ha0 : -(D * n ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (tw4A2_ne_zero_of_dvd_eight hD) (pow_ne_zero 2 hn.ne_zero))
  haveI hE : (ETw D n).IsElliptic := tw4A2_isElliptic _ ha0
  have hmult := OMAHecke.isMultiplicative_LFunction (ETw D n : WeierstrassCurve ℚ)
  have g0 : jacobiSym n 0 * c 0 = 0 := by rw [c0, mul_zero]
  have hg : ArithmeticFunction.IsMultiplicative
      (⟨fun k ↦ jacobiSym n k * c k, g0⟩ : ArithmeticFunction ℤ) := by
    refine ⟨?_, fun {m₁ m₂} h ↦ ?_⟩
    · show jacobiSym n 1 * c 1 = 1
      rw [jacobiSym.one_right, c1, one_mul]
    · show jacobiSym n (m₁ * m₂) * c (m₁ * m₂) =
        jacobiSym n m₁ * c m₁ * (jacobiSym n m₂ * c m₂)
      rcases Nat.eq_zero_or_pos m₁ with rfl | h1
      · rw [zero_mul, c0, mul_zero, zero_mul]
      rcases Nat.eq_zero_or_pos m₂ with rfl | h2
      · rw [mul_zero, c0, mul_zero, mul_zero]
      rw [jacobiSym.mul_right' n h1.ne' h2.ne', cmul h]
      ring
  have key : ((ETw D n).LFunction : ArithmeticFunction ℤ) =
      ⟨fun k ↦ jacobiSym n k * c k, g0⟩ := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmult _ hg]
    intro p i hpp
    show (ETw D n).LFunction (p ^ i) = jacobiSym n (p ^ i) * c (p ^ i)
    haveI : Fact p.Prime := ⟨hpp⟩
    by_cases hp2 : p = 2
    ·
      subst hp2
      rcases i with _ | j
      · rw [pow_zero, hmult.map_one, jacobiSym.one_right, c1, one_mul]
      · rw [c2, mul_zero]
        exact OMACM8.cm8P2b_LFunction_two_pow _ (tw4A2_not_sixteen_dvd hD hodd) j
    · by_cases hpn : (p : ℤ) ∣ n
      ·
        rcases i with _ | j
        · rw [pow_zero, hmult.map_one, jacobiSym.one_right, c1, one_mul]
        · rw [jacobiSym.pow_right, tw4A2_jacobiSym_eq_zero p n hpn, zero_pow (Nat.succ_ne_zero j),
            zero_mul]
          exact LFunction_prime_pow_of_additive _ p hpp hp2
            (dvd_neg.mpr (Dvd.dvd.mul_left (dvd_pow hpn two_ne_zero) D))
            (tw4A2_not_pow_four_dvd hD hn hpp hp2) j
      ·
        have hb := OMAAE.bridge (ETw D n) ⟨0, 0, 0, -(D * n ^ 2), 0⟩ 1
          (by rw [one_smul, tw4A2_map_eq]) p hpp (tw4A2_not_dvd_Δ hD hpp hp2 hpn)
        have hnp : ((n : ℤ) : ZMod p) ≠ 0 := tw4A2_intCast_ne_zero hpn
        have hDp : ((D : ℤ) : ZMod p) ≠ 0 :=
          tw4A2_intCast_ne_zero (tw4A2_not_dvd_of_dvd_eight hD hpp hp2)
        have hJ2 : jacobiSym n p * jacobiSym n p = 1 := by
          rcases tw4A2_jacobiSym_eq_or p n hnp with h | h <;> rw [h] <;> norm_num
        have h1 : (ETw D n).LFunction p = jacobiSym n p * c p := by
          rw [hb.1, tw4A2_trace_twist p hp2 D n hDp hnp, hbase p hp2]
        induction i using Nat.twoStepInduction with
        | zero => rw [pow_zero, hmult.map_one, jacobiSym.one_right, c1, one_mul]
        | one => rw [pow_one, h1]
        | more j ih0 ih1 =>
          rw [hb.2 j, crec hpp hp2 j, ih0, ih1, h1, jacobiSym.pow_right, jacobiSym.pow_right,
            jacobiSym.pow_right]
          linear_combination ((p : ℤ) * jacobiSym n p ^ j * c (p ^ j)) * hJ2
  exact congrArg (fun f : ArithmeticFunction ℤ ↦ f m) key

theorem tw4A2_baseCoeff_four : baseCoeff 4 = OMACM.cmCoeff := by
  unfold baseCoeff
  rw [if_pos (Or.inl rfl)]

theorem tw4A2_baseCoeff_one : baseCoeff 1 = OMACM8.cmTw := by
  unfold baseCoeff
  rw [if_neg (by norm_num), if_pos (Or.inl rfl)]

theorem tw4A2_base_four (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -4, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = OMACM.cmCoeff p :=
  OMACM8.trace_W4 p hp2

theorem tw4A2_base_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) + 1 - (Nat.card ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) = OMACM8.cmTw p := by
  have h := OMACM8.card_point_W1 p hp2
  rw [OMACM8.trace_W4 p hp2] at h
  exact h

end OMATW

end tw4A2_piece

section tw4REP_piece

namespace OMATW

noncomputable def tw4REP_sum (wa wb : ℤ → ℤ) (m : ℕ) : ℤ :=
  ∑ v ∈ ((Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = m ∧ v.1 % 4 = 1 ∧ v.2 % 2 = 0),
      (wa v.2 * v.1 + wb v.2 * v.2)

def tw4REP_chi (b : ℤ) : ℤ := if b % 4 = 0 then 1 else -1

lemma tw4REP_cmCoeff (m : ℕ) : OMACM.cmCoeff m = tw4REP_sum (fun _ ↦ 1) (fun _ ↦ 0) m := by
  unfold OMACM.cmCoeff tw4REP_sum
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change v.1 = 1 * v.1 + 0 * v.2
  ring

lemma tw4REP_chi8Z {a b : ℤ} {m : ℕ} (h : a ^ 2 + b ^ 2 = m) (ha : a % 4 = 1) (hb : b % 2 = 0) :
    OMACM8.chi8Z m = tw4REP_chi b := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
  unfold OMACM8.chi8Z tw4REP_chi
  by_cases hj : (2 * j) % 4 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
    have h1 : (m : ℤ) = 8 * (2 * k ^ 2 + k + 2 * i ^ 2) + 1 := by
      rw [← h]
      ring
    rw [if_pos hj, if_pos (Or.inl (by omega))]
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
    have h1 : (m : ℤ) = 8 * (2 * k ^ 2 + k + 2 * i ^ 2 + 2 * i) + 5 := by
      rw [← h]
      ring
    rw [if_neg hj, if_neg (by omega), if_pos (Or.inr (by omega))]

lemma tw4REP_twist (wa wb : ℤ → ℤ) (m : ℕ) :
    OMACM8.chi8Z m * tw4REP_sum wa wb m =
      tw4REP_sum (fun b ↦ tw4REP_chi b * wa b) (fun b ↦ tw4REP_chi b * wb b) m := by
  unfold tw4REP_sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.mem_filter] at hv
  rw [tw4REP_chi8Z hv.2.1 hv.2.2.1 hv.2.2.2]
  ring

def tw4REP_phi (n : ℤ) (w : ℤ → ℤ) (a b : ℤ) : ℤ :=
  if a % 4 = 1 ∧ b % 2 = 0 then w b * jacobiSym n (a ^ 2 + b ^ 2).toNat else 0

lemma tw4REP_latticeCoeff (n : ℤ) (wa wb : ℤ → ℤ) (m : ℕ) :
    jacobiSym n m * tw4REP_sum wa wb m =
      latticeCoeff (tw4REP_phi n wa) (tw4REP_phi n wb) m := by
  unfold tw4REP_sum latticeCoeff
  rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  unfold tw4REP_phi
  by_cases h1 : v.1 ^ 2 + v.2 ^ 2 = m
  · by_cases h2 : v.1 % 4 = 1 ∧ v.2 % 2 = 0
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, if_pos h2, h1, Int.toNat_natCast]
      ring
    · rw [if_neg (fun h ↦ h2 h.2), if_pos h1, if_neg h2, if_neg h2]
      ring
  · rw [if_neg (fun h ↦ h1 h.1), if_neg h1]

end OMATW

end tw4REP_piece

section tw4TG1_piece

namespace OMATW

lemma tw4TG1_periodic_fst {M : ℕ} {w : ℤ → ℤ → ℤ} (h : IsPeriodic2 M w) (a b k : ℤ) :
    w (a + k * M) b = w a b := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [← ih, ← (h (a + (i : ℤ) * M) b).1]
    congr 1
    ring
  | pred i ih =>
    rw [← ih, ← (h (a + (-(i : ℤ) - 1) * M) b).1]
    congr 1
    ring

lemma tw4TG1_periodic_snd {M : ℕ} {w : ℤ → ℤ → ℤ} (h : IsPeriodic2 M w) (a b k : ℤ) :
    w a (b + k * M) = w a b := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [← ih, ← (h a (b + (i : ℤ) * M)).2]
    congr 1
    ring
  | pred i ih =>
    rw [← ih, ← (h a (b + (-(i : ℤ) - 1) * M)).2]
    congr 1
    ring

lemma tw4TG1_periodic_emod {M : ℕ} {w : ℤ → ℤ → ℤ} (h : IsPeriodic2 M w) (a b : ℤ) :
    w (a % (M : ℤ)) (b % (M : ℤ)) = w a b := by
  have e1 : a % (M : ℤ) = a + (-(a / (M : ℤ))) * M := by
    have := Int.emod_add_mul_ediv a (M : ℤ)
    linarith
  have e2 : b % (M : ℤ) = b + (-(b / (M : ℤ))) * M := by
    have := Int.emod_add_mul_ediv b (M : ℤ)
    linarith
  rw [e1, e2, tw4TG1_periodic_fst h, tw4TG1_periodic_snd h]

lemma tw4TG1_emod_mem {M : ℕ} (hM : 0 < M) (a : ℤ) : a % (M : ℤ) ∈ Finset.Ico (0 : ℤ) M := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩

noncomputable def tw4TG1_fiber (m : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 + v.2 ^ 2 = m)

lemma tw4TG1_coeff_eq (φa φb : ℤ → ℤ → ℤ) (m : ℕ) :
    latticeCoeff φa φb m = ∑ v ∈ tw4TG1_fiber m, (φa v.1 v.2 * v.1 + φb v.1 v.2 * v.2) := rfl

lemma tw4TG1_mem_fiber {m : ℕ} {v : ℤ × ℤ} : v ∈ tw4TG1_fiber m ↔ v.1 ^ 2 + v.2 ^ 2 = m := by
  unfold tw4TG1_fiber
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    have h1 : v.1 ^ 2 ≤ m := by nlinarith [sq_nonneg v.2, h]
    have h2 : v.2 ^ 2 ≤ m := by nlinarith [sq_nonneg v.1, h]
    have h3 : v.1 ≤ v.1 ^ 2 := Int.le_self_sq v.1
    have h4 : -v.1 ≤ v.1 ^ 2 := by
      have := Int.le_self_sq (-v.1)
      rwa [neg_sq] at this
    have h5 : v.2 ≤ v.2 ^ 2 := Int.le_self_sq v.2
    have h6 : -v.2 ≤ v.2 ^ 2 := by
      have := Int.le_self_sq (-v.2)
      rwa [neg_sq] at this
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

noncomputable def tw4TG1_termA (M : ℕ) (r : ℤ) (t : ℝ) (a : ℤ) : ℝ :=
  if a % (M : ℤ) = r then (a : ℝ) * Real.exp (-Real.pi * (a : ℝ) ^ 2 * t) else 0

noncomputable def tw4TG1_termB (M : ℕ) (s : ℤ) (t : ℝ) (b : ℤ) : ℝ :=
  if b % (M : ℤ) = s then Real.exp (-Real.pi * (b : ℝ) ^ 2 * t) else 0

noncomputable def tw4TG1_kerA (M : ℕ) (r : ℤ) (t : ℝ) : ℝ :=
  (M : ℝ) * HurwitzZeta.oddKernel (((r : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) ((M : ℝ) ^ 2 * t)

noncomputable def tw4TG1_kerB (M : ℕ) (s : ℤ) (t : ℝ) : ℝ :=
  HurwitzZeta.evenKernel (((s : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) ((M : ℝ) ^ 2 * t)

lemma tw4TG1_injective {M : ℕ} (hM : 0 < M) (r : ℤ) :
    Function.Injective (fun n : ℤ ↦ (M : ℤ) * n + r) := by
  intro a b hab
  simp only at hab
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  exact mul_left_cancel₀ hMz (by linarith)

lemma tw4TG1_not_emod {M : ℕ} {r a : ℤ} (ha : a ∉ Set.range (fun n : ℤ ↦ (M : ℤ) * n + r)) :
    ¬ a % (M : ℤ) = r := by
  intro h4
  apply ha
  refine ⟨a / (M : ℤ), ?_⟩
  simp only
  rw [← h4]
  exact Int.mul_ediv_add_emod a M

lemma tw4TG1_emod_eq {M : ℕ} {r : ℤ} (hr0 : 0 ≤ r) (hrM : r < M) (n : ℤ) :
    ((M : ℤ) * n + r) % (M : ℤ) = r := by
  rw [Int.add_comm, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt hr0 hrM

lemma tw4TG1_hasSum_termA {M : ℕ} (hM : 0 < M) {r : ℤ} (hr0 : 0 ≤ r) (hrM : r < M) {t : ℝ}
    (ht : 0 < t) : HasSum (tw4TG1_termA M r t) (tw4TG1_kerA M r t) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h := (HurwitzZeta.hasSum_int_oddKernel ((r : ℝ) / (M : ℝ)) (x := (M : ℝ) ^ 2 * t)
    (by positivity)).mul_left (M : ℝ)
  unfold tw4TG1_kerA
  refine ((tw4TG1_injective hM r).hasSum_iff (f := tw4TG1_termA M r t) ?_).mp
    (h.congr_fun fun n ↦ ?_)
  · intro a ha
    simp only [tw4TG1_termA, if_neg (tw4TG1_not_emod ha)]
  · simp only [Function.comp, tw4TG1_termA]
    rw [if_pos (tw4TG1_emod_eq hr0 hrM n)]
    push_cast
    have e1 : (M : ℝ) * ((n : ℝ) + (r : ℝ) / M) = M * n + r := by field_simp
    have e2 : -Real.pi * ((n : ℝ) + (r : ℝ) / M) ^ 2 * ((M : ℝ) ^ 2 * t) =
        -Real.pi * ((M : ℝ) * n + r) ^ 2 * t := by
      rw [← e1]
      ring
    rw [e2, ← mul_assoc, e1]

lemma tw4TG1_hasSum_termB {M : ℕ} (hM : 0 < M) {s : ℤ} (hs0 : 0 ≤ s) (hsM : s < M) {t : ℝ}
    (ht : 0 < t) : HasSum (tw4TG1_termB M s t) (tw4TG1_kerB M s t) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h := HurwitzZeta.hasSum_int_evenKernel ((s : ℝ) / (M : ℝ)) (t := (M : ℝ) ^ 2 * t)
    (by positivity)
  unfold tw4TG1_kerB
  refine ((tw4TG1_injective hM s).hasSum_iff (f := tw4TG1_termB M s t) ?_).mp
    (h.congr_fun fun n ↦ ?_)
  · intro b hb
    simp only [tw4TG1_termB, if_neg (tw4TG1_not_emod hb)]
  · simp only [Function.comp, tw4TG1_termB]
    rw [if_pos (tw4TG1_emod_eq hs0 hsM n)]
    push_cast
    have e1 : (M : ℝ) * ((n : ℝ) + (s : ℝ) / M) = M * n + s := by field_simp
    have e2 : -Real.pi * ((n : ℝ) + (s : ℝ) / M) ^ 2 * ((M : ℝ) ^ 2 * t) =
        -Real.pi * ((M : ℝ) * n + s) ^ 2 * t := by
      rw [← e1]
      ring
    rw [e2]

noncomputable def tw4TG1_W (φa φb : ℤ → ℤ → ℤ) (t : ℝ) (x : ℤ × ℤ) : ℝ :=
  ((φa x.1 x.2 * x.1 + φb x.1 x.2 * x.2 : ℤ) : ℝ) *
    Real.exp (-Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t)

noncomputable def tw4TG1_G (M : ℕ) (φa φb : ℤ → ℤ → ℤ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M,
    ((φa r s : ℝ) * (tw4TG1_kerA M r t * tw4TG1_kerB M s t) +
      (φb r s : ℝ) * (tw4TG1_kerB M r t * tw4TG1_kerA M s t))

lemma tw4TG1_W_eq {M : ℕ} (hM : 0 < M) {φa φb : ℤ → ℤ → ℤ} (ha : IsPeriodic2 M φa)
    (hb : IsPeriodic2 M φb) (t : ℝ) (x : ℤ × ℤ) :
    tw4TG1_W φa φb t x = ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M,
      ((φa r s : ℝ) * (tw4TG1_termA M r t x.1 * tw4TG1_termB M s t x.2) +
        (φb r s : ℝ) * (tw4TG1_termB M r t x.1 * tw4TG1_termA M s t x.2)) := by
  rw [Finset.sum_eq_single_of_mem _ (tw4TG1_emod_mem hM x.1),
    Finset.sum_eq_single_of_mem _ (tw4TG1_emod_mem hM x.2)]
  · simp only [tw4TG1_termA, tw4TG1_termB, if_true]
    rw [tw4TG1_periodic_emod ha, tw4TG1_periodic_emod hb, tw4TG1_W]
    have e : -Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t =
        -Real.pi * (x.1 : ℝ) ^ 2 * t + -Real.pi * (x.2 : ℝ) ^ 2 * t := by ring
    rw [e, Real.exp_add]
    push_cast
    ring
  · intro s _ hs'
    have h : ¬ x.2 % (M : ℤ) = s := fun h ↦ hs' h.symm
    simp only [tw4TG1_termA, tw4TG1_termB, if_neg h, mul_zero, add_zero]
  · intro r _ hr'
    have h : ¬ x.1 % (M : ℤ) = r := fun h ↦ hr' h.symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp only [tw4TG1_termA, tw4TG1_termB, if_neg h, zero_mul, mul_zero, add_zero]

lemma tw4TG1_hasSum_W {M : ℕ} (hM : 0 < M) {φa φb : ℤ → ℤ → ℤ} (ha : IsPeriodic2 M φa)
    (hb : IsPeriodic2 M φb) {t : ℝ} (ht : 0 < t) :
    HasSum (tw4TG1_W φa φb t) (tw4TG1_G M φa φb t) := by
  have h : HasSum (fun x : ℤ × ℤ ↦ ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M,
      ((φa r s : ℝ) * (tw4TG1_termA M r t x.1 * tw4TG1_termB M s t x.2) +
        (φb r s : ℝ) * (tw4TG1_termB M r t x.1 * tw4TG1_termA M s t x.2)))
      (tw4TG1_G M φa φb t) := by
    unfold tw4TG1_G
    refine hasSum_sum fun r hr ↦ hasSum_sum fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hr hs
    have hAr := tw4TG1_hasSum_termA hM hr.1 hr.2 ht
    have hBr := tw4TG1_hasSum_termB hM hr.1 hr.2 ht
    have hAs := tw4TG1_hasSum_termA hM hs.1 hs.2 ht
    have hBs := tw4TG1_hasSum_termB hM hs.1 hs.2 ht
    exact ((hAr.mul hBs (summable_mul_of_summable_norm hAr.summable.norm
      hBs.summable.norm)).mul_left _).add
        ((hBr.mul hAs (summable_mul_of_summable_norm hBr.summable.norm
          hAs.summable.norm)).mul_left _)
  exact h.congr_fun fun x ↦ tw4TG1_W_eq hM ha hb t x

lemma tw4TG1_hasSum_theta {M : ℕ} (hM : 0 < M) {φa φb : ℤ → ℤ → ℤ} (ha : IsPeriodic2 M φa)
    (hb : IsPeriodic2 M φb) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ ((latticeCoeff φa φb m : ℤ) : ℝ) * Real.exp (-Real.pi * m * t))
      (tw4TG1_G M φa φb t) := by
  have h := (tw4TG1_hasSum_W hM ha hb ht).tsum_fiberwise
    (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat)
  refine h.congr_fun fun n ↦ ?_
  rw [tsum_subtype ((fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat) ⁻¹' {n}) (tw4TG1_W φa φb t)]
  rw [tsum_eq_sum (s := tw4TG1_fiber n)]
  · rw [tw4TG1_coeff_eq, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [tw4TG1_mem_fiber] at hv
    rw [Set.indicator_of_mem]
    · have h2 : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 = n := by exact_mod_cast hv
      rw [tw4TG1_W, h2]
    · simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [hv]
      exact Int.toNat_natCast n
  · intro v hv
    rw [tw4TG1_mem_fiber] at hv
    by_cases hmem : v ∈ (fun x : ℤ × ℤ ↦ (x.1 ^ 2 + x.2 ^ 2).toNat) ⁻¹' {n}
    · exfalso
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
      have h0 : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
      apply hv
      omega
    · rw [Set.indicator_of_notMem hmem]

end OMATW

end tw4TG1_piece

namespace OMATW

theorem cast_fun_eq (c : ℕ → ℤ) :
    (fun m : ℕ ↦ (((c m : ℤ) : ℝ) : ℂ)) = fun m : ℕ ↦ ((c m : ℤ) : ℂ) := by
  funext m
  simp

end OMATW

namespace OMARN

lemma leadN_crt_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) (F : ℤ → ℂ)
    (hF : ∀ x q : ℤ, F (x + (m : ℤ) * n * q) = F x) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n), F r =
      ∑ a ∈ Finset.Ico (0 : ℤ) m, ∑ c ∈ Finset.Ico (0 : ℤ) n, F (n * a + m * c) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hmn : (0 : ℤ) < (m : ℤ) * n := mul_pos hm' hn'
  have hcop : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  have hmod : ∀ x : ℤ, F (x % ((m : ℤ) * n)) = F x := by
    intro x
    have h1 := hF (x % ((m : ℤ) * n)) (x / ((m : ℤ) * n))
    rw [Int.emod_add_mul_ediv] at h1
    exact h1.symm
  rw [← Finset.sum_product']
  have hinj : Set.InjOn (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n))
      (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n : Finset (ℤ × ℤ)) := by
    rintro ⟨a, c⟩ hp ⟨a', c'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at hp hp'
    simp only at heq
    have hdvd : (m : ℤ) * n ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
      Int.ModEq.dvd heq
    have h1 : (m : ℤ) ∣ (a' - a) := by
      have h2 : (m : ℤ) ∣ (a' - a) * n := by
        have h3 : (m : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_right _ _).trans hdvd
        have h4 : (a' - a) * (n : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - m * (c' - c) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.dvd_of_dvd_mul_right h2
    have h1' : (n : ℤ) ∣ (c' - c) := by
      have h2 : (n : ℤ) ∣ (c' - c) * m := by
        have h3 : (n : ℤ) ∣ ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) :=
          (dvd_mul_left _ _).trans hdvd
        have h4 : (c' - c) * (m : ℤ) =
            ((n : ℤ) * a' + m * c') - ((n : ℤ) * a + m * c) - n * (a' - a) := by ring
        rw [h4]
        exact dvd_sub h3 (dvd_mul_right _ _)
      exact hcop.symm.dvd_of_dvd_mul_right h2
    have ea : a' - a = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by
      rw [abs_lt]
      constructor <;> linarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2])
    have ec : c' - c = 0 := Int.eq_zero_of_abs_lt_dvd h1' (by
      rw [abs_lt]
      constructor <;> linarith [hp.2.1, hp.2.2, hp'.2.1, hp'.2.2])
    exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  have himg : (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) n).image
      (fun p : ℤ × ℤ ↦ ((n : ℤ) * p.1 + m * p.2) % ((m : ℤ) * n)) =
        Finset.Ico (0 : ℤ) ((m : ℤ) * n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hmn.ne', Int.emod_lt_of_pos _ hmn⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Int.card_Ico, Int.card_Ico,
        Int.card_Ico]
      simp
  rw [← himg, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun p _ ↦ hmod _

noncomputable def leadN_e (M : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * j / M)

lemma leadN_e_add (M : ℕ) (i j : ℤ) : leadN_e M (i + j) = leadN_e M i * leadN_e M j := by
  unfold leadN_e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma leadN_e_mul_self {M : ℕ} (hM : 0 < M) (q : ℤ) : leadN_e M ((M : ℤ) * q) = 1 := by
  unfold leadN_e
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have e : 2 * (Real.pi : ℂ) * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) / M =
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

lemma leadN_e_add_mul {M : ℕ} (hM : 0 < M) (j q : ℤ) :
    leadN_e M (j + (M : ℤ) * q) = leadN_e M j := by
  rw [leadN_e_add, leadN_e_mul_self hM, mul_one]

lemma leadN_e_scale_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    leadN_e (m * n) ((n : ℤ) * j) = leadN_e m j := by
  unfold leadN_e
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

lemma leadN_e_scale_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℤ) :
    leadN_e (m * n) ((m : ℤ) * j) = leadN_e n j := by
  unfold leadN_e
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  push_cast
  field_simp

noncomputable def leadN_F (M : ℕ) (f : ℤ → ℤ → ℂ) (k l : ℤ) : ℂ :=
  ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M, f r s * leadN_e M (r * k + s * l)

def leadN_Per (M : ℕ) (f : ℤ → ℤ → ℂ) : Prop :=
  ∀ a b q : ℤ, f (a + M * q) b = f a b ∧ f a (b + M * q) = f a b

lemma leadN_F_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) {f g : ℤ → ℤ → ℂ}
    (hf : leadN_Per m f) (hg : leadN_Per n g) (k l : ℤ) :
    leadN_F (m * n) (fun a b ↦ f a b * g a b) k l =
      leadN_F m (fun a b ↦ f (n * a) (n * b)) k l *
        leadN_F n (fun a b ↦ g (m * a) (m * b)) k l := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hcast : ((m * n : ℕ) : ℤ) = (m : ℤ) * n := by push_cast; ring
  unfold leadN_F
  rw [hcast]
  rw [leadN_crt_sum hm hn h (fun r ↦ ∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
    f r s * g r s * leadN_e (m * n) (r * k + s * l))]
  swap
  · intro x q
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
    have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
    have e3 : (x + (m : ℤ) * n * q) * k + s * l = (x * k + s * l) + ((m * n : ℕ) : ℤ) * (q * k) := by
      push_cast
      ring
    rw [e3, leadN_e_add_mul hmn]
    congr 2
    · rw [e1]
      exact (hf x s (n * q)).1
    · rw [e2]
      exact (hg x s (m * q)).1
  have step : ∀ a c : ℤ, (∑ s ∈ Finset.Ico (0 : ℤ) ((m : ℤ) * n),
      f (n * a + m * c) s * g (n * a + m * c) s *
        leadN_e (m * n) ((n * a + m * c) * k + s * l)) =
      ∑ a' ∈ Finset.Ico (0 : ℤ) m, ∑ c' ∈ Finset.Ico (0 : ℤ) n,
        (f (n * a) (n * a') * leadN_e m (a * k + a' * l)) *
          (g (m * c) (m * c') * leadN_e n (c * k + c' * l)) := by
    intro a c
    rw [leadN_crt_sum hm hn h (fun s ↦ f (n * a + m * c) s * g (n * a + m * c) s *
      leadN_e (m * n) ((n * a + m * c) * k + s * l))]
    · refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      have e1 : f ((n : ℤ) * a + m * c) (n * a' + m * c') = f (n * a) (n * a') := by
        rw [(hf _ _ c).1, (hf _ _ c').2]
      have e2 : g ((n : ℤ) * a + m * c) (n * a' + m * c') = g (m * c) (m * c') := by
        have e3 : (n : ℤ) * a + m * c = m * c + n * a := by ring
        have e4 : (n : ℤ) * a' + m * c' = m * c' + n * a' := by ring
        rw [e3, e4, (hg _ _ a).1, (hg _ _ a').2]
      have e5 : ((n : ℤ) * a + m * c) * k + (n * a' + m * c') * l =
          (n : ℤ) * (a * k + a' * l) + (m : ℤ) * (c * k + c' * l) := by ring
      rw [e1, e2, e5, leadN_e_add, leadN_e_scale_right hm hn, leadN_e_scale_left hm hn]
      ring
    · intro x q
      have e1 : x + (m : ℤ) * n * q = x + m * (n * q) := by ring
      have e2 : x + (m : ℤ) * n * q = x + n * (m * q) := by ring
      have e3 : ((n : ℤ) * a + m * c) * k + (x + (m : ℤ) * n * q) * l =
          (((n : ℤ) * a + m * c) * k + x * l) + ((m * n : ℕ) : ℤ) * (q * l) := by
        push_cast
        ring
      rw [e3, leadN_e_add_mul hmn]
      congr 2
      · rw [e1]
        exact (hf _ x (n * q)).2
      · rw [e2]
        exact (hg _ x (m * q)).2
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ step a c]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]

section Prime

variable {p : ℕ} [Fact p.Prime]

noncomputable def leadN_chi (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma leadN_chi_quad : (leadN_chi p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

lemma leadN_ringChar (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hp2

lemma leadN_chi_ne_one (hp2 : p ≠ 2) : leadN_chi p ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
    (quadraticChar_ne_one (leadN_ringChar hp2))

lemma leadN_chi_zero : leadN_chi p 0 = 0 := MulChar.map_zero _

lemma leadN_chi_sq {x : ZMod p} (hx : x ≠ 0) : leadN_chi p x * leadN_chi p x = 1 := by
  rw [← map_mul, ← pow_two]
  unfold leadN_chi
  rw [MulChar.ringHomComp_apply, quadraticChar_sq_one' hx]
  simp

noncomputable def leadN_G (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (leadN_chi p) ZMod.stdAddChar

lemma leadN_G_sq (hp2 : p ≠ 2) : leadN_G p ^ 2 = leadN_chi p (-1) * p := by
  have h := gaussSum_sq (leadN_chi_ne_one hp2) leadN_chi_quad (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  exact h

lemma leadN_two_ne_zero (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)

lemma leadN_four_ne_zero (hp2 : p ≠ 2) : (4 : ZMod p) ≠ 0 := by
  have e : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [e]
  exact mul_ne_zero (leadN_two_ne_zero hp2) (leadN_two_ne_zero hp2)

lemma leadN_chi_neg_one_sq : leadN_chi p (-1) * leadN_chi p (-1) = 1 :=
  leadN_chi_sq (neg_ne_zero.mpr one_ne_zero)

lemma leadN_G_ne_zero (hp2 : p ≠ 2) : leadN_G p ≠ 0 := by
  intro h
  have h1 := leadN_G_sq hp2
  rw [h, zero_pow two_ne_zero] at h1
  have h2 : leadN_chi p (-1) * leadN_chi p (-1) * (p : ℂ) = 0 := by
    rw [mul_assoc, ← h1, mul_zero]
  rw [leadN_chi_neg_one_sq, one_mul] at h2
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h2

lemma leadN_chi_mul_G (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ t : ZMod p, leadN_chi p t * ZMod.stdAddChar (t * x) = leadN_chi p x * leadN_G p := by
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, leadN_chi_zero, zero_mul]
    exact MulChar.sum_eq_zero_of_ne_one (leadN_chi_ne_one hp2)
  · have h := gaussSum_mulShift (leadN_chi p) ZMod.stdAddChar (Units.mk0 x hx)
    rw [Units.val_mk0] at h
    have h2 : gaussSum (leadN_chi p) (AddChar.mulShift ZMod.stdAddChar x) =
        ∑ t : ZMod p, leadN_chi p t * ZMod.stdAddChar (t * x) := by
      unfold gaussSum
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [AddChar.mulShift_apply, mul_comm x t]
    rw [← h2, leadN_G, ← h, ← mul_assoc, leadN_chi_sq hx, one_mul]

lemma leadN_sum_sq (hp2 : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) = leadN_chi p t * leadN_G p := by
  classical
  have h1 : ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
      ∑ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) :=
    (Finset.sum_fiberwise Finset.univ (fun a : ZMod p ↦ a ^ 2)
      (fun a ↦ (ZMod.stdAddChar (t * a ^ 2) : ℂ))).symm
  have h2 : ∀ x : ZMod p, ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
      (ZMod.stdAddChar (t * a ^ 2) : ℂ) =
        leadN_chi p x * ZMod.stdAddChar (x * t) + ZMod.stdAddChar (x * t) := by
    intro x
    have h3 : ∀ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x),
        (ZMod.stdAddChar (t * a ^ 2) : ℂ) = ZMod.stdAddChar (x * t) := by
      intro a ha
      rw [(Finset.mem_filter.mp ha).2, mul_comm]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    have h4 := quadraticChar_card_sqrts (leadN_ringChar hp2) x
    have h5 : ({a : ZMod p | a ^ 2 = x}.toFinset) =
        Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x) := by
      ext a
      simp
    rw [h5] at h4
    have h6 : (((Finset.univ.filter (fun a : ZMod p ↦ a ^ 2 = x)).card : ℕ) : ℂ) =
        leadN_chi p x + 1 := by
      unfold leadN_chi
      rw [MulChar.ringHomComp_apply]
      have h7 := congrArg (Int.cast : ℤ → ℂ) h4
      push_cast at h7
      rw [h7]
      simp
    rw [h6]
    ring
  rw [h1, Finset.sum_congr rfl fun x _ ↦ h2 x, Finset.sum_add_distrib, leadN_chi_mul_G hp2 t,
    AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p), if_neg ht, Nat.cast_zero, add_zero]

lemma leadN_sum_quad (hp2 : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) (u : ZMod p) :
    ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2 + a * u) : ℂ) =
      ZMod.stdAddChar (-(u ^ 2 / (4 * t))) * (leadN_chi p t * leadN_G p) := by
  have h2 : (2 : ZMod p) ≠ 0 := leadN_two_ne_zero hp2
  have h4 : (4 : ZMod p) ≠ 0 := leadN_four_ne_zero hp2
  calc ∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2 + a * u) : ℂ)
      = ∑ a : ZMod p, ZMod.stdAddChar (-(u ^ 2 / (4 * t))) *
          (ZMod.stdAddChar (t * (Equiv.addRight (u / (2 * t)) a) ^ 2) : ℂ) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← AddChar.map_add_eq_mul]
        congr 1
        simp only [Equiv.coe_addRight]
        field_simp
        ring
    _ = ∑ a : ZMod p, ZMod.stdAddChar (-(u ^ 2 / (4 * t))) *
          (ZMod.stdAddChar (t * a ^ 2) : ℂ) :=
        Equiv.sum_comp (Equiv.addRight (u / (2 * t)))
          (fun a ↦ ZMod.stdAddChar (-(u ^ 2 / (4 * t))) * (ZMod.stdAddChar (t * a ^ 2) : ℂ))
    _ = ZMod.stdAddChar (-(u ^ 2 / (4 * t))) * (leadN_chi p t * leadN_G p) := by
        rw [← Finset.mul_sum, leadN_sum_sq hp2 ht]

lemma leadN_gauss_zmod (hp2 : p ≠ 2) (u v : ZMod p) :
    ∑ a : ZMod p, ∑ b : ZMod p,
        leadN_chi p (a ^ 2 + b ^ 2) * ZMod.stdAddChar (a * u + b * v) =
      p * leadN_chi p (u ^ 2 + v ^ 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := leadN_two_ne_zero hp2
  have h4 : (4 : ZMod p) ≠ 0 := leadN_four_ne_zero hp2
  apply mul_left_cancel₀ (leadN_G_ne_zero hp2)
  have hterm : ∀ a b : ZMod p, leadN_G p *
      (leadN_chi p (a ^ 2 + b ^ 2) * ZMod.stdAddChar (a * u + b * v)) =
        ∑ t : ZMod p, leadN_chi p t *
          ((ZMod.stdAddChar (t * a ^ 2 + a * u) : ℂ) * ZMod.stdAddChar (t * b ^ 2 + b * v)) := by
    intro a b
    rw [← mul_assoc, mul_comm (leadN_G p), ← leadN_chi_mul_G hp2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  have h1 : leadN_G p * ∑ a : ZMod p, ∑ b : ZMod p,
      leadN_chi p (a ^ 2 + b ^ 2) * ZMod.stdAddChar (a * u + b * v) =
        ∑ t : ZMod p, leadN_chi p t *
          ((∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2 + a * u) : ℂ)) *
            ∑ b : ZMod p, (ZMod.stdAddChar (t * b ^ 2 + b * v) : ℂ)) := by
    rw [Finset.mul_sum]
    have e1 : ∀ a : ZMod p, leadN_G p * ∑ b : ZMod p,
        leadN_chi p (a ^ 2 + b ^ 2) * ZMod.stdAddChar (a * u + b * v) =
          ∑ t : ZMod p, ∑ b : ZMod p, leadN_chi p t *
            ((ZMod.stdAddChar (t * a ^ 2 + a * u) : ℂ) * ZMod.stdAddChar (t * b ^ 2 + b * v)) := by
      intro a
      rw [Finset.mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ hterm a b
    rw [Finset.sum_congr rfl fun a _ ↦ e1 a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  have h3 : ∀ t : ZMod p, leadN_chi p t *
      ((∑ a : ZMod p, (ZMod.stdAddChar (t * a ^ 2 + a * u) : ℂ)) *
        ∑ b : ZMod p, (ZMod.stdAddChar (t * b ^ 2 + b * v) : ℂ)) =
      leadN_G p ^ 2 * (leadN_chi p t * ZMod.stdAddChar (-((u ^ 2 + v ^ 2) / (4 * t)))) := by
    intro t
    by_cases ht : t = 0
    · rw [ht, leadN_chi_zero, zero_mul, zero_mul, mul_zero]
    · rw [leadN_sum_quad hp2 ht u, leadN_sum_quad hp2 ht v]
      have e : -((u ^ 2 + v ^ 2) / (4 * t)) = -(u ^ 2 / (4 * t)) + -(v ^ 2 / (4 * t)) := by ring
      rw [e, AddChar.map_add_eq_mul]
      linear_combination (leadN_G p ^ 2 * leadN_chi p t *
        (ZMod.stdAddChar (-(u ^ 2 / (4 * t))) : ℂ) * ZMod.stdAddChar (-(v ^ 2 / (4 * t)))) *
          leadN_chi_sq ht
  have hinv : Function.Involutive (fun t : ZMod p ↦ -(4 * t)⁻¹) := by
    intro t
    by_cases ht : t = 0
    · simp [ht]
    · simp only
      field_simp
  have h5 : ∀ t : ZMod p, leadN_chi p (-(4 * t)⁻¹) *
      (ZMod.stdAddChar (-((u ^ 2 + v ^ 2) / (4 * (-(4 * t)⁻¹)))) : ℂ) =
        leadN_chi p (-1) * (leadN_chi p t * ZMod.stdAddChar (t * (u ^ 2 + v ^ 2))) := by
    intro t
    by_cases ht : t = 0
    · simp [ht, leadN_chi_zero]
    · have h4t : (4 * t : ZMod p) ≠ 0 := mul_ne_zero h4 ht
      have e1 : -((u ^ 2 + v ^ 2) / (4 * (-(4 * t)⁻¹))) = t * (u ^ 2 + v ^ 2) := by
        field_simp
      have e2 : leadN_chi p (-(4 * t)⁻¹) = leadN_chi p (-1) * leadN_chi p t := by
        have e3 : (-(4 * t)⁻¹ : ZMod p) = (-1) * (4 * t)⁻¹ := by ring
        have e4 : leadN_chi p ((4 * t)⁻¹) = leadN_chi p (4 * t) := by
          have e5 : leadN_chi p ((4 * t)⁻¹) * leadN_chi p (4 * t) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ h4t, map_one]
          have e6 := leadN_chi_sq h4t
          linear_combination (leadN_chi p (4 * t)) * e5 - (leadN_chi p ((4 * t)⁻¹)) * e6
        have e7 : leadN_chi p (4 * t) = leadN_chi p t := by
          have e8 : (4 * t : ZMod p) = 2 * 2 * t := by ring
          rw [e8, map_mul, map_mul, leadN_chi_sq h2, one_mul]
        rw [e3, map_mul, e4, e7]
      rw [e1, e2, mul_assoc]
  have h6 : ∑ t : ZMod p, leadN_chi p t *
      (ZMod.stdAddChar (-((u ^ 2 + v ^ 2) / (4 * t))) : ℂ) =
        leadN_chi p (-1) * (leadN_chi p (u ^ 2 + v ^ 2) * leadN_G p) := by
    rw [← Fintype.sum_bijective _ hinv.bijective
      (fun t ↦ leadN_chi p (-1) * (leadN_chi p t * ZMod.stdAddChar (t * (u ^ 2 + v ^ 2))))
      (fun t ↦ leadN_chi p t * (ZMod.stdAddChar (-((u ^ 2 + v ^ 2) / (4 * t))) : ℂ))
      (fun t ↦ (h5 t).symm), ← Finset.mul_sum, leadN_chi_mul_G hp2]
  rw [h1, Finset.sum_congr rfl fun t _ ↦ h3 t, ← Finset.mul_sum, h6]
  linear_combination (leadN_chi p (-1) * leadN_chi p (u ^ 2 + v ^ 2) * leadN_G p) *
    leadN_G_sq hp2 + ((p : ℂ) * leadN_chi p (u ^ 2 + v ^ 2) * leadN_G p) *
      (leadN_chi_neg_one_sq (p := p))

end Prime

noncomputable def leadN_J (n : ℕ) (a b : ℤ) : ℂ := ((jacobiSym (a ^ 2 + b ^ 2) n : ℤ) : ℂ)

lemma leadN_sum_Ico_zmod (N : ℕ) [NeZero N] (H : ZMod N → ℂ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) N, H (r : ZMod N) = ∑ x : ZMod N, H x := by
  refine Finset.sum_bij' (fun r _ ↦ (r : ZMod N)) (fun x _ ↦ (x.val : ℤ))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x _
    exact Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt x⟩
  · intro r hr
    rw [Finset.mem_Ico] at hr
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hr.1 hr.2]
  · intro x _
    simp

lemma leadN_gauss_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (u v : ℤ) :
    leadN_F p (leadN_J p) u v = p * leadN_J p u v := by
  haveI : Fact p.Prime := ⟨hp⟩
  have key := leadN_gauss_zmod hp2 (u : ZMod p) (v : ZMod p)
  have hJ : ∀ a b : ℤ, leadN_J p a b = leadN_chi p ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) := by
    intro a b
    unfold leadN_J leadN_chi
    rw [MulChar.ringHomComp_apply, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
    push_cast
    rfl
  have he : ∀ j : ℤ, leadN_e p j = ZMod.stdAddChar (j : ZMod p) :=
    fun j ↦ (ZMod.stdAddChar_coe j).symm
  unfold leadN_F
  rw [hJ u v, ← key, ← leadN_sum_Ico_zmod p (fun x ↦ ∑ b : ZMod p,
    leadN_chi p (x ^ 2 + b ^ 2) * ZMod.stdAddChar (x * (u : ZMod p) + b * (v : ZMod p)))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← leadN_sum_Ico_zmod p (fun y ↦ leadN_chi p ((r : ZMod p) ^ 2 + y ^ 2) *
    ZMod.stdAddChar ((r : ZMod p) * (u : ZMod p) + y * (v : ZMod p)))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hJ, he]
  push_cast
  rfl

lemma leadN_J_per (n : ℕ) : leadN_Per n (leadN_J n) := by
  intro a b q
  unfold leadN_J
  constructor
  · congr 1
    rw [jacobiSym.mod_left ((a + n * q) ^ 2 + b ^ 2), jacobiSym.mod_left (a ^ 2 + b ^ 2)]
    congr 1
    have e : (a + (n : ℤ) * q) ^ 2 + b ^ 2 = (a ^ 2 + b ^ 2) + n * (2 * a * q + n * q ^ 2) := by
      ring
    rw [e, Int.add_mul_emod_self_left]
  · congr 1
    rw [jacobiSym.mod_left (a ^ 2 + (b + n * q) ^ 2), jacobiSym.mod_left (a ^ 2 + b ^ 2)]
    congr 1
    have e : a ^ 2 + (b + (n : ℤ) * q) ^ 2 = (a ^ 2 + b ^ 2) + n * (2 * b * q + n * q ^ 2) := by
      ring
    rw [e, Int.add_mul_emod_self_left]

lemma leadN_J_scale {m n : ℕ} (h : Nat.Coprime m n) (a b : ℤ) :
    leadN_J n (m * a) (m * b) = leadN_J n a b := by
  unfold leadN_J
  congr 1
  have e : ((m : ℤ) * a) ^ 2 + (m * b) ^ 2 = (m : ℤ) ^ 2 * (a ^ 2 + b ^ 2) := by ring
  have hg : Int.gcd (m : ℤ) (n : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact h
  rw [e, jacobiSym.mul_left, jacobiSym.sq_one' hg, one_mul]

lemma leadN_gauss_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) (u v : ℤ) :
    leadN_F (m * n) (leadN_J (m * n)) u v =
      leadN_F m (leadN_J m) u v * leadN_F n (leadN_J n) u v := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  have e1 : leadN_J (m * n) = fun a b ↦ leadN_J m a b * leadN_J n a b := by
    funext a b
    unfold leadN_J
    rw [jacobiSym.mul_right]
    push_cast
    rfl
  have e2 : (fun a b : ℤ ↦ leadN_J m (n * a) (n * b)) = leadN_J m := by
    funext a b
    exact leadN_J_scale h.symm a b
  have e3 : (fun a b : ℤ ↦ leadN_J n (m * a) (m * b)) = leadN_J n := by
    funext a b
    exact leadN_J_scale h a b
  rw [e1, leadN_F_mul hm hn h (leadN_J_per m) (leadN_J_per n), e2, e3]

theorem leadN_gauss (n : ℕ) (hodd : Odd n) (hsq : Squarefree n) (u v : ℤ) :
    leadN_F n (leadN_J n) u v = n * leadN_J n u v := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    have hk1 : k = 1 := ((Nat.squarefree_pow_iff hp.ne_one hk.ne').mp hsq).2
    subst hk1
    rw [pow_one] at hodd ⊢
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact absurd hodd (by decide)
    exact leadN_gauss_prime hp hp2 u v
  | zero => exact absurd hodd (by decide)
  | one =>
    have e : Finset.Ico (0 : ℤ) ((1 : ℕ) : ℤ) = {0} := by decide
    unfold leadN_F leadN_J leadN_e
    rw [e]
    simp
  | coprime a b ha hb hab iha ihb =>
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    have hsa : Squarefree a := hsq.of_mul_left
    have hsb : Squarefree b := hsq.of_mul_right
    haveI : NeZero a := ⟨by omega⟩
    haveI : NeZero b := ⟨by omega⟩
    rw [leadN_gauss_mul (by omega) (by omega) hab, iha hoa hsa, ihb hob hsb]
    unfold leadN_J
    rw [jacobiSym.mul_right]
    push_cast
    ring

noncomputable def leadN_T (M : ℕ) (φ : ℤ → ℤ → ℤ) (k l : ℤ) : ℝ :=
  ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M,
    (φ r s : ℝ) * (Real.sin (2 * Real.pi * ((r : ℝ) / M) * k) *
      Real.cos (2 * Real.pi * ((s : ℝ) / M) * l))

lemma leadN_hasSum_sin (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun k : ℤ ↦ (k : ℝ) * Real.sin (2 * Real.pi * a * k) *
        Real.exp (-Real.pi * (k : ℝ) ^ 2 * y))
      (HurwitzZeta.sinKernel (a : UnitAddCircle) y) := by
  have h := HurwitzZeta.hasSum_int_sinKernel a hy
  have h2 := ((Complex.hasSum_iff _ _).mp h).1
  rw [Complex.ofReal_re] at h2
  refine h2.congr_fun fun k ↦ ?_
  have e : (2 * (Real.pi : ℂ) * Complex.I * a * k) =
      ((2 * Real.pi * a * k : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im]
  ring

lemma leadN_hasSum_cos (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun l : ℤ ↦ Real.cos (2 * Real.pi * a * l) * Real.exp (-Real.pi * (l : ℝ) ^ 2 * y))
      (HurwitzZeta.cosKernel (a : UnitAddCircle) y) := by
  have h := HurwitzZeta.hasSum_int_cosKernel a hy
  have h2 := ((Complex.hasSum_iff _ _).mp h).1
  rw [Complex.ofReal_re] at h2
  refine h2.congr_fun fun l ↦ ?_
  have e : (2 * (Real.pi : ℂ) * Complex.I * a * l) =
      ((2 * Real.pi * a * l : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma leadN_inversion {M : ℕ} (hM : 0 < M) (φ : ℤ → ℤ → ℤ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℤ × ℤ ↦ leadN_T M φ p.1 p.2 * (p.1 : ℝ) *
        Real.exp (-Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * (1 / ((M : ℝ) ^ 2 * t))))
      ((M : ℝ) ^ 3 * t ^ 2 * OMATW.tw4TG1_G M φ (fun _ _ ↦ 0) t) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hx : (0 : ℝ) < (M : ℝ) ^ 2 * t := by positivity
  have hy : (0 : ℝ) < 1 / ((M : ℝ) ^ 2 * t) := by positivity
  set y : ℝ := 1 / ((M : ℝ) ^ 2 * t) with hydef
  have hprod : ∀ r s : ℤ, HasSum (fun p : ℤ × ℤ ↦
      ((p.1 : ℝ) * Real.sin (2 * Real.pi * ((r : ℝ) / M) * p.1) *
        Real.exp (-Real.pi * (p.1 : ℝ) ^ 2 * y)) *
      (Real.cos (2 * Real.pi * ((s : ℝ) / M) * p.2) * Real.exp (-Real.pi * (p.2 : ℝ) ^ 2 * y)))
      (HurwitzZeta.sinKernel (((r : ℝ) / M : ℝ) : UnitAddCircle) y *
        HurwitzZeta.cosKernel (((s : ℝ) / M : ℝ) : UnitAddCircle) y) := by
    intro r s
    have hS := leadN_hasSum_sin ((r : ℝ) / M) hy
    have hC := leadN_hasSum_cos ((s : ℝ) / M) hy
    exact hS.mul hC (summable_mul_of_summable_norm hS.summable.norm hC.summable.norm)
  have hsum : HasSum (fun p : ℤ × ℤ ↦ ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M,
      (φ r s : ℝ) * (((p.1 : ℝ) * Real.sin (2 * Real.pi * ((r : ℝ) / M) * p.1) *
        Real.exp (-Real.pi * (p.1 : ℝ) ^ 2 * y)) *
      (Real.cos (2 * Real.pi * ((s : ℝ) / M) * p.2) * Real.exp (-Real.pi * (p.2 : ℝ) ^ 2 * y))))
      (∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M,
        (φ r s : ℝ) * (HurwitzZeta.sinKernel (((r : ℝ) / M : ℝ) : UnitAddCircle) y *
          HurwitzZeta.cosKernel (((s : ℝ) / M : ℝ) : UnitAddCircle) y)) :=
    hasSum_sum fun r _ ↦ hasSum_sum fun s _ ↦ (hprod r s).mul_left _
  have hval : (∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M,
        (φ r s : ℝ) * (HurwitzZeta.sinKernel (((r : ℝ) / M : ℝ) : UnitAddCircle) y *
          HurwitzZeta.cosKernel (((s : ℝ) / M : ℝ) : UnitAddCircle) y)) =
      (M : ℝ) ^ 3 * t ^ 2 * OMATW.tw4TG1_G M φ (fun _ _ ↦ 0) t := by
    unfold OMATW.tw4TG1_G OMATW.tw4TG1_kerA OMATW.tw4TG1_kerB
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [HurwitzZeta.oddKernel_functional_equation, HurwitzZeta.evenKernel_functional_equation]
    have h1 : ((M : ℝ) ^ 2 * t) ^ (3 / 2 : ℝ) * ((M : ℝ) ^ 2 * t) ^ (1 / 2 : ℝ) =
        ((M : ℝ) ^ 2 * t) ^ 2 := by
      rw [← Real.rpow_add hx, ← Real.rpow_two]
      norm_num
    have h2 : (0 : ℝ) < ((M : ℝ) ^ 2 * t) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
    have h3 : (0 : ℝ) < ((M : ℝ) ^ 2 * t) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
    simp only [Int.cast_zero, zero_mul, add_zero]
    rw [← hydef]
    field_simp
    linear_combination ((φ r s : ℝ) *
      HurwitzZeta.sinKernel (((r : ℝ) / M : ℝ) : UnitAddCircle) y *
        HurwitzZeta.cosKernel (((s : ℝ) / M : ℝ) : UnitAddCircle) y) * h1
  rw [← hval]
  refine hsum.congr_fun fun p ↦ ?_
  unfold leadN_T
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have e : -Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * y =
      -Real.pi * (p.1 : ℝ) ^ 2 * y + -Real.pi * (p.2 : ℝ) ^ 2 * y := by ring
  rw [e, Real.exp_add]
  ring

lemma leadN_e_im (M : ℕ) (j : ℤ) : (leadN_e M j).im = Real.sin (2 * Real.pi * j / M) := by
  unfold leadN_e
  have e : 2 * (Real.pi : ℂ) * Complex.I * j / M = ((2 * Real.pi * j / M : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_ofReal_mul_I_im]

lemma leadN_T_eq_im (M : ℕ) (φ : ℤ → ℤ → ℤ) (k l : ℤ) :
    leadN_T M φ k l = ((leadN_F M (fun a b ↦ ((φ a b : ℤ) : ℂ)) k l).im +
      (leadN_F M (fun a b ↦ ((φ a b : ℤ) : ℂ)) k (-l)).im) / 2 := by
  have him : ∀ (l' : ℤ), (leadN_F M (fun a b ↦ ((φ a b : ℤ) : ℂ)) k l').im =
      ∑ r ∈ Finset.Ico (0 : ℤ) M, ∑ s ∈ Finset.Ico (0 : ℤ) M,
        (φ r s : ℝ) * Real.sin (2 * Real.pi * ((r : ℝ) / M) * k + 2 * Real.pi * ((s : ℝ) / M) * l') := by
    intro l'
    unfold leadN_F
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have e1 : ((φ r s : ℤ) : ℂ) = (((φ r s : ℤ) : ℝ) : ℂ) := by push_cast; rfl
    show (((φ r s : ℤ) : ℂ) * leadN_e M (r * k + s * l')).im = _
    rw [e1, Complex.im_ofReal_mul, leadN_e_im]
    congr 2
    push_cast
    ring
  rw [him l, him (-l), ← Finset.sum_add_distrib]
  unfold leadN_T
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have e2 : 2 * Real.pi * ((s : ℝ) / M) * ((-l : ℤ) : ℝ) = -(2 * Real.pi * ((s : ℝ) / M) * l) := by
    push_cast
    ring
  rw [e2, Real.sin_add, Real.sin_add, Real.sin_neg, Real.cos_neg]
  ring

lemma leadN_T_twist {n : ℕ} (hodd : Odd n) (hsq : Squarefree n) (φ₄ : ℤ → ℤ → ℤ)
    (hφ : ∀ a b q : ℤ, φ₄ (a + 4 * q) b = φ₄ a b ∧ φ₄ a (b + 4 * q) = φ₄ a b) (k l : ℤ) :
    leadN_T (4 * n) (fun a b ↦ φ₄ a b * jacobiSym (a ^ 2 + b ^ 2) n) k l =
      n * (jacobiSym (k ^ 2 + l ^ 2) n : ℝ) * leadN_T 4 (fun a b ↦ φ₄ (n * a) (n * b)) k l := by
  have hn : 0 < n := hodd.pos
  have hcop : Nat.Coprime 4 n := by
    have h2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
    exact Nat.Coprime.pow_left 2 h2
  have hper : leadN_Per 4 (fun a b ↦ ((φ₄ a b : ℤ) : ℂ)) := by
    intro a b q
    constructor
    · show ((φ₄ (a + ((4 : ℕ) : ℤ) * q) b : ℤ) : ℂ) = ((φ₄ a b : ℤ) : ℂ)
      rw [Nat.cast_ofNat, (hφ a b q).1]
    · show ((φ₄ a (b + ((4 : ℕ) : ℤ) * q) : ℤ) : ℂ) = ((φ₄ a b : ℤ) : ℂ)
      rw [Nat.cast_ofNat, (hφ a b q).2]
  have key : ∀ k' l' : ℤ,
      leadN_F (4 * n) (fun a b ↦ ((φ₄ a b * jacobiSym (a ^ 2 + b ^ 2) n : ℤ) : ℂ)) k' l' =
        leadN_F 4 (fun a b ↦ ((φ₄ (n * a) (n * b) : ℤ) : ℂ)) k' l' *
          (((n * (jacobiSym (k' ^ 2 + l' ^ 2) n : ℝ) : ℝ)) : ℂ) := by
    intro k' l'
    have e1 : (fun a b : ℤ ↦ ((φ₄ a b * jacobiSym (a ^ 2 + b ^ 2) n : ℤ) : ℂ)) =
        fun a b ↦ ((φ₄ a b : ℤ) : ℂ) * leadN_J n a b := by
      funext a b
      unfold leadN_J
      push_cast
      rfl
    have e2 : (fun a b : ℤ ↦ leadN_J n (((4 : ℕ) : ℤ) * a) (((4 : ℕ) : ℤ) * b)) = leadN_J n := by
      funext a b
      exact leadN_J_scale hcop a b
    rw [e1, leadN_F_mul (by norm_num) hn hcop hper (leadN_J_per n), e2, leadN_gauss n hodd hsq]
    unfold leadN_J
    push_cast
    rfl
  have hneg : jacobiSym (k ^ 2 + (-l) ^ 2) n = jacobiSym (k ^ 2 + l ^ 2) n := by
    rw [neg_sq]
  rw [leadN_T_eq_im, leadN_T_eq_im, key k l, key k (-l), hneg, Complex.im_mul_ofReal,
    Complex.im_mul_ofReal]
  ring

def leadN_s4 (j : ℤ) : ℤ := if j % 4 = 1 then 1 else if j % 4 = 3 then -1 else 0

def leadN_c4 (j : ℤ) : ℤ := if j % 4 = 0 then 1 else if j % 4 = 2 then -1 else 0

def leadN_al (a : ℤ) : ℤ := if a % 4 = 1 then 1 else 0

def leadN_be (b : ℤ) : ℤ := if b % 2 = 0 then 1 else 0

def leadN_bo (b : ℤ) : ℤ := if b % 4 = 0 then 1 else if b % 4 = 2 then -1 else 0

lemma leadN_sin_quarter (j : ℤ) : Real.sin (Real.pi / 2 * j) = (leadN_s4 j : ℝ) := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, j = 4 * q + j % 4 := ⟨j / 4, by omega⟩
  have hr : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  unfold leadN_s4
  rcases hr with h | h | h | h
  · rw [if_neg (by omega), if_neg (by omega), hq, h]
    have e : Real.pi / 2 * ((4 * q + 0 : ℤ) : ℝ) = 0 + q * (2 * Real.pi) := by push_cast; ring
    rw [e, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    norm_num
  · rw [if_pos h, hq, h]
    have e : Real.pi / 2 * ((4 * q + 1 : ℤ) : ℝ) = Real.pi / 2 + q * (2 * Real.pi) := by
      push_cast; ring
    rw [e, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
    norm_num
  · rw [if_neg (by omega), if_neg (by omega), hq, h]
    have e : Real.pi / 2 * ((4 * q + 2 : ℤ) : ℝ) = Real.pi + q * (2 * Real.pi) := by
      push_cast; ring
    rw [e, Real.sin_add_int_mul_two_pi, Real.sin_pi]
    norm_num
  · rw [if_neg (by omega), if_pos h, hq, h]
    have e : Real.pi / 2 * ((4 * q + 3 : ℤ) : ℝ) = (Real.pi / 2 + Real.pi) + q * (2 * Real.pi) := by
      push_cast; ring
    rw [e, Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num

lemma leadN_cos_quarter (j : ℤ) : Real.cos (Real.pi / 2 * j) = (leadN_c4 j : ℝ) := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, j = 4 * q + j % 4 := ⟨j / 4, by omega⟩
  have hr : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  unfold leadN_c4
  rcases hr with h | h | h | h
  · rw [if_pos h, hq, h]
    have e : Real.pi / 2 * ((4 * q + 0 : ℤ) : ℝ) = 0 + q * (2 * Real.pi) := by push_cast; ring
    rw [e, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    norm_num
  · rw [if_neg (by omega), if_neg (by omega), hq, h]
    have e : Real.pi / 2 * ((4 * q + 1 : ℤ) : ℝ) = Real.pi / 2 + q * (2 * Real.pi) := by
      push_cast; ring
    rw [e, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]
    norm_num
  · rw [if_neg (by omega), if_pos h, hq, h]
    have e : Real.pi / 2 * ((4 * q + 2 : ℤ) : ℝ) = Real.pi + q * (2 * Real.pi) := by
      push_cast; ring
    rw [e, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    norm_num
  · rw [if_neg (by omega), if_neg (by omega), hq, h]
    have e : Real.pi / 2 * ((4 * q + 3 : ℤ) : ℝ) = (Real.pi / 2 + Real.pi) + q * (2 * Real.pi) := by
      push_cast; ring
    rw [e, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_two]
    norm_num

lemma leadN_sum_Ico4 (f : ℤ → ℤ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((4 : ℕ) : ℤ), f r = f 0 + f 1 + f 2 + f 3 := by
  have e : Finset.Ico (0 : ℤ) ((4 : ℕ) : ℤ) = {0, 1, 2, 3} := by decide
  rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma leadN_T_prod (M : ℕ) (f g : ℤ → ℤ) (k l : ℤ) :
    leadN_T M (fun a b ↦ f a * g b) k l =
      (∑ r ∈ Finset.Ico (0 : ℤ) M, (f r : ℝ) * Real.sin (2 * Real.pi * ((r : ℝ) / M) * k)) *
        ∑ s ∈ Finset.Ico (0 : ℤ) M, (g s : ℝ) * Real.cos (2 * Real.pi * ((s : ℝ) / M) * l) := by
  unfold leadN_T
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  push_cast
  ring

lemma leadN_sin_sum4 (f : ℤ → ℤ) (k : ℤ) :
    (∑ r ∈ Finset.Ico (0 : ℤ) ((4 : ℕ) : ℤ),
        (f r : ℝ) * Real.sin (2 * Real.pi * ((r : ℝ) / ((4 : ℕ) : ℝ)) * k)) =
      ((∑ r ∈ Finset.Ico (0 : ℤ) ((4 : ℕ) : ℤ), f r * leadN_s4 (r * k) : ℤ) : ℝ) := by
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have e : 2 * Real.pi * ((r : ℝ) / ((4 : ℕ) : ℝ)) * k = Real.pi / 2 * ((r * k : ℤ) : ℝ) := by
    push_cast
    ring
  rw [e, leadN_sin_quarter]
  push_cast
  rfl

lemma leadN_cos_sum4 (g : ℤ → ℤ) (l : ℤ) :
    (∑ s ∈ Finset.Ico (0 : ℤ) ((4 : ℕ) : ℤ),
        (g s : ℝ) * Real.cos (2 * Real.pi * ((s : ℝ) / ((4 : ℕ) : ℝ)) * l)) =
      ((∑ s ∈ Finset.Ico (0 : ℤ) ((4 : ℕ) : ℤ), g s * leadN_c4 (s * l) : ℤ) : ℝ) := by
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have e : 2 * Real.pi * ((s : ℝ) / ((4 : ℕ) : ℝ)) * l = Real.pi / 2 * ((s * l : ℤ) : ℝ) := by
    push_cast
    ring
  rw [e, leadN_cos_quarter]
  push_cast
  rfl

lemma leadN_A4 {n : ℕ} (hodd : Odd n) (k : ℤ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) ((4 : ℕ) : ℤ), leadN_al (n * r) * leadN_s4 (r * k) =
      leadN_s4 n * leadN_s4 k := by
  rw [leadN_sum_Ico4]
  obtain ⟨c, hc⟩ := hodd
  have hn : (n : ℤ) % 4 = 1 ∨ (n : ℤ) % 4 = 3 := by omega
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  unfold leadN_al leadN_s4
  rcases hn with hn | hn <;> rcases hk with hk | hk | hk | hk <;>
    (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> norm_num

lemma leadN_Be4 {n : ℕ} (hodd : Odd n) (l : ℤ) :
    ∑ s ∈ Finset.Ico (0 : ℤ) ((4 : ℕ) : ℤ), leadN_be (n * s) * leadN_c4 (s * l) =
      if l % 2 = 0 then 2 else 0 := by
  rw [leadN_sum_Ico4]
  obtain ⟨c, hc⟩ := hodd
  have hn : (n : ℤ) % 4 = 1 ∨ (n : ℤ) % 4 = 3 := by omega
  have hl : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
  unfold leadN_be leadN_c4
  rcases hn with hn | hn <;> rcases hl with hl | hl | hl | hl <;>
    (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> norm_num

lemma leadN_Bo4 {n : ℕ} (hodd : Odd n) (l : ℤ) :
    ∑ s ∈ Finset.Ico (0 : ℤ) ((4 : ℕ) : ℤ), leadN_bo (n * s) * leadN_c4 (s * l) =
      if l % 2 = 1 then 2 else 0 := by
  rw [leadN_sum_Ico4]
  obtain ⟨c, hc⟩ := hodd
  have hn : (n : ℤ) % 4 = 1 ∨ (n : ℤ) % 4 = 3 := by omega
  have hl : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
  unfold leadN_bo leadN_c4
  rcases hn with hn | hn <;> rcases hl with hl | hl | hl | hl <;>
    (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> norm_num

def leadN_phi (β : ℤ → ℤ) (n : ℕ) (a b : ℤ) : ℤ :=
  leadN_al a * β b * jacobiSym (a ^ 2 + b ^ 2) n

lemma leadN_al_add (a q : ℤ) : leadN_al (a + 4 * q) = leadN_al a := by
  unfold leadN_al
  have h : (a + 4 * q) % 4 = a % 4 := by omega
  rw [h]

lemma leadN_be_add (b q : ℤ) : leadN_be (b + 4 * q) = leadN_be b := by
  unfold leadN_be
  have h : (b + 4 * q) % 2 = b % 2 := by omega
  rw [h]

lemma leadN_bo_add (b q : ℤ) : leadN_bo (b + 4 * q) = leadN_bo b := by
  unfold leadN_bo
  have h : (b + 4 * q) % 4 = b % 4 := by omega
  rw [h]

lemma leadN_T_phi {n : ℕ} (hodd : Odd n) (hsq : Squarefree n) (β : ℤ → ℤ)
    (hβ : ∀ b q : ℤ, β (b + 4 * q) = β b) (k l : ℤ) :
    leadN_T (4 * n) (leadN_phi β n) k l =
      n * (jacobiSym (k ^ 2 + l ^ 2) n : ℝ) * ((leadN_s4 n : ℝ) * (leadN_s4 k : ℝ) *
        ((∑ s ∈ Finset.Ico (0 : ℤ) ((4 : ℕ) : ℤ), β (n * s) * leadN_c4 (s * l) : ℤ) : ℝ)) := by
  have h := leadN_T_twist hodd hsq (fun a b ↦ leadN_al a * β b)
    (fun a b q ↦ ⟨by rw [leadN_al_add], by rw [hβ]⟩) k l
  have e : (fun a b : ℤ ↦ (fun a b ↦ leadN_al a * β b) a b * jacobiSym (a ^ 2 + b ^ 2) n) =
      leadN_phi β n := rfl
  rw [e] at h
  rw [h, leadN_T_prod 4 (fun a ↦ leadN_al (n * a)) (fun b ↦ β (n * b)), leadN_sin_sum4,
    leadN_cos_sum4, leadN_A4 hodd]
  push_cast
  ring

lemma leadN_T_even {n : ℕ} (hodd : Odd n) (hsq : Squarefree n) (k l : ℤ) :
    leadN_T (4 * n) (leadN_phi leadN_be n) k l =
      n * (jacobiSym (k ^ 2 + l ^ 2) n : ℝ) * ((leadN_s4 n : ℝ) * (leadN_s4 k : ℝ) *
        (((if l % 2 = 0 then 2 else 0 : ℤ)) : ℝ)) := by
  rw [leadN_T_phi hodd hsq leadN_be leadN_be_add, leadN_Be4 hodd]

lemma leadN_T_odd {n : ℕ} (hodd : Odd n) (hsq : Squarefree n) (k l : ℤ) :
    leadN_T (4 * n) (leadN_phi leadN_bo n) k l =
      n * (jacobiSym (k ^ 2 + l ^ 2) n : ℝ) * ((leadN_s4 n : ℝ) * (leadN_s4 k : ℝ) *
        (((if l % 2 = 1 then 2 else 0 : ℤ)) : ℝ)) := by
  rw [leadN_T_phi hodd hsq leadN_bo leadN_bo_add, leadN_Bo4 hodd]

lemma leadN_recip {n : ℕ} (hodd : Odd n) {a b : ℤ} (ha : a % 4 = 1) (hb : b % 2 = 0) :
    jacobiSym (n : ℤ) (a ^ 2 + b ^ 2).toNat = jacobiSym (a ^ 2 + b ^ 2) n := by
  have h4 : (a ^ 2 + b ^ 2) % 4 = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 1 := ⟨a / 4, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j := ⟨b / 2, by omega⟩
    have e : (4 * k + 1) ^ 2 + (2 * j) ^ 2 = 4 * (4 * k ^ 2 + 2 * k + j ^ 2) + 1 := by ring
    rw [e]
    omega
  have h0 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  generalize a ^ 2 + b ^ 2 = S at h4 h0 ⊢
  have hN : ((S.toNat : ℕ) : ℤ) = S := Int.toNat_of_nonneg h0
  have hN4 : S.toNat % 4 = 1 := by omega
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four hN4 hodd, hN]

lemma leadN_tw4REP_phi_eq {n : ℕ} (hodd : Odd n) (w β : ℤ → ℤ)
    (hw : ∀ b : ℤ, b % 2 = 0 → w b = β b) (hβ : ∀ b : ℤ, ¬ b % 2 = 0 → β b = 0) :
    OMATW.tw4REP_phi (n : ℤ) w = leadN_phi β n := by
  funext a b
  unfold OMATW.tw4REP_phi leadN_phi leadN_al
  by_cases h : a % 4 = 1 ∧ b % 2 = 0
  · rw [if_pos h, if_pos h.1, leadN_recip hodd h.1 h.2, hw b h.2]
    ring
  · rw [if_neg h]
    by_cases h1 : a % 4 = 1
    · rw [if_pos h1, hβ b (fun h2 ↦ h ⟨h1, h2⟩)]
      ring
    · rw [if_neg h1]
      ring

lemma leadN_tw4REP_phi_zero (n : ℤ) (w : ℤ → ℤ) (hw : ∀ b : ℤ, w b = 0) :
    OMATW.tw4REP_phi n w = fun _ _ ↦ 0 := by
  funext a b
  unfold OMATW.tw4REP_phi
  rw [hw, zero_mul, ite_self]

lemma leadN_twCoeff_even {n : ℕ} (hodd : Odd n) (m : ℕ) :
    OMATW.twCoeff 4 (n : ℤ) m =
      OMATW.latticeCoeff (leadN_phi leadN_be n) (fun _ _ ↦ 0) m := by
  have e : OMATW.baseCoeff 4 = OMACM.cmCoeff := by norm_num [OMATW.baseCoeff]
  unfold OMATW.twCoeff
  rw [e, OMATW.tw4REP_cmCoeff, OMATW.tw4REP_latticeCoeff,
    leadN_tw4REP_phi_eq hodd _ leadN_be, leadN_tw4REP_phi_zero]
  · intro b
    rfl
  · intro b hb
    unfold leadN_be
    rw [if_pos hb]
  · intro b hb
    unfold leadN_be
    rw [if_neg hb]

lemma leadN_twCoeff_odd {n : ℕ} (hodd : Odd n) (m : ℕ) :
    OMATW.twCoeff 1 (n : ℤ) m =
      OMATW.latticeCoeff (leadN_phi leadN_bo n) (fun _ _ ↦ 0) m := by
  have e : OMATW.baseCoeff 1 = OMACM8.cmTw := by norm_num [OMATW.baseCoeff]
  unfold OMATW.twCoeff
  rw [e]
  unfold OMACM8.cmTw
  rw [OMATW.tw4REP_cmCoeff, OMATW.tw4REP_twist, OMATW.tw4REP_latticeCoeff,
    leadN_tw4REP_phi_eq hodd _ leadN_bo, leadN_tw4REP_phi_zero]
  · intro b
    simp
  · intro b hb
    unfold leadN_bo OMATW.tw4REP_chi
    by_cases h4 : b % 4 = 0
    · rw [if_pos h4, if_pos h4]
      ring
    · rw [if_neg h4, if_neg h4, if_pos (by omega)]
      ring
  · intro b hb
    unfold leadN_bo
    rw [if_neg (by omega), if_neg (by omega)]

lemma leadN_phi_per (β : ℤ → ℤ) (hβ : ∀ b q : ℤ, β (b + 4 * q) = β b) (n : ℕ) :
    OMATW.IsPeriodic2 (4 * n) (leadN_phi β n) := by
  intro a b
  have hM : ((4 * n : ℕ) : ℤ) = 4 * (n : ℤ) := by push_cast; ring
  rw [hM]
  unfold leadN_phi
  constructor
  · rw [leadN_al_add]
    congr 1
    rw [jacobiSym.mod_left ((a + 4 * n) ^ 2 + b ^ 2), jacobiSym.mod_left (a ^ 2 + b ^ 2)]
    congr 1
    have e : (a + 4 * (n : ℤ)) ^ 2 + b ^ 2 = (a ^ 2 + b ^ 2) + n * (8 * a + 16 * n) := by ring
    rw [e, Int.add_mul_emod_self_left]
  · rw [hβ]
    congr 1
    rw [jacobiSym.mod_left (a ^ 2 + (b + 4 * n) ^ 2), jacobiSym.mod_left (a ^ 2 + b ^ 2)]
    congr 1
    have e : a ^ 2 + (b + 4 * (n : ℤ)) ^ 2 = (a ^ 2 + b ^ 2) + n * (8 * b + 16 * n) := by ring
    rw [e, Int.add_mul_emod_self_left]

lemma leadN_zero_per (M : ℕ) : OMATW.IsPeriodic2 M (fun _ _ ↦ 0) := fun _ _ ↦ ⟨rfl, rfl⟩

noncomputable def leadN_Th (β : ℤ → ℤ) (n : ℕ) (x : ℝ) : ℝ :=
  OMATW.tw4TG1_G (4 * n) (leadN_phi β n) (fun _ _ ↦ 0) x

lemma leadN_hasSum_even {n : ℕ} (hodd : Odd n) {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℕ ↦ (OMATW.twCoeff 4 (n : ℤ) m : ℝ) * Real.exp (-Real.pi * m * x))
      (leadN_Th leadN_be n x) := by
  have hM : 0 < 4 * n := by have := hodd.pos; omega
  have h := OMATW.tw4TG1_hasSum_theta hM (leadN_phi_per leadN_be leadN_be_add n)
    (leadN_zero_per _) hx
  refine h.congr_fun fun m ↦ ?_
  rw [leadN_twCoeff_even hodd]

lemma leadN_hasSum_odd {n : ℕ} (hodd : Odd n) {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℕ ↦ (OMATW.twCoeff 1 (n : ℤ) m : ℝ) * Real.exp (-Real.pi * m * x))
      (leadN_Th leadN_bo n x) := by
  have hM : 0 < 4 * n := by have := hodd.pos; omega
  have h := OMATW.tw4TG1_hasSum_theta hM (leadN_phi_per leadN_bo leadN_bo_add n)
    (leadN_zero_per _) hx
  refine h.congr_fun fun m ↦ ?_
  rw [leadN_twCoeff_odd hodd]

lemma leadN_s4_sq {n : ℕ} (hodd : Odd n) : (leadN_s4 n : ℝ) * (leadN_s4 n : ℝ) = 1 := by
  obtain ⟨c, hc⟩ := hodd
  have hn : (n : ℤ) % 4 = 1 ∨ (n : ℤ) % 4 = 3 := by omega
  unfold leadN_s4
  rcases hn with hn | hn
  · rw [if_pos hn]
    norm_num
  · rw [if_neg (by omega), if_pos hn]
    norm_num

lemma leadN_even_weights (k l : ℤ) :
    leadN_s4 k * (if l % 2 = 0 then 2 else 0) * k =
      2 * (leadN_al k * leadN_be l * k + leadN_al (-k) * leadN_be l * (-k)) := by
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hl : l % 2 = 0 ∨ l % 2 = 1 := by omega
  unfold leadN_s4 leadN_al leadN_be
  rcases hk with hk | hk | hk | hk <;> rcases hl with hl | hl <;>
    (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> ring

theorem leadN_Th_fe_even {n : ℕ} (hodd : Odd n) (hsq : Squarefree n) {t : ℝ} (ht : 0 < t) :
    leadN_Th leadN_be n (1 / (16 * (n : ℝ) ^ 2 * t)) =
      (leadN_s4 n : ℝ) * (16 * (n : ℝ) ^ 2 * t ^ 2 * leadN_Th leadN_be n t) := by
  have hn : 0 < n := hodd.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 0 < 4 * n := by omega
  have hMc : ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  have hy0 : 0 < 1 / (16 * (n : ℝ) ^ 2 * t) := by positivity
  set y : ℝ := 1 / (16 * (n : ℝ) ^ 2 * t) with hy
  have hper := leadN_phi_per leadN_be leadN_be_add n
  have hB := leadN_inversion hM (leadN_phi leadN_be n) ht
  have hyM : 1 / (((4 * n : ℕ) : ℝ) ^ 2 * t) = y := by
    rw [hMc, hy]
    congr 1
    ring
  rw [hyM] at hB
  have hA := OMATW.tw4TG1_hasSum_W hM hper (leadN_zero_per _) hy0
  have hA' : HasSum (fun p : ℤ × ℤ ↦
      OMATW.tw4TG1_W (leadN_phi leadN_be n) (fun _ _ ↦ 0) y (-p.1, p.2))
      (OMATW.tw4TG1_G (4 * n) (leadN_phi leadN_be n) (fun _ _ ↦ 0) y) :=
    ((Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)).hasSum_iff
      (f := OMATW.tw4TG1_W (leadN_phi leadN_be n) (fun _ _ ↦ 0) y)).mpr hA
  have hsum := (hA.add hA').mul_left (2 * (n : ℝ) * (leadN_s4 n : ℝ))
  have key := hB.unique (hsum.congr_fun fun p ↦ ?_)
  ·
    unfold leadN_Th
    rw [hMc] at key
    have h1 := leadN_s4_sq hodd
    have hn3 : (n : ℝ) ≠ 0 := hn'.ne'
    have key2 : 16 * (n : ℝ) ^ 2 * t ^ 2 *
        OMATW.tw4TG1_G (4 * n) (leadN_phi leadN_be n) (fun _ _ ↦ 0) t =
        (leadN_s4 n : ℝ) * OMATW.tw4TG1_G (4 * n) (leadN_phi leadN_be n) (fun _ _ ↦ 0) y := by
      apply mul_left_cancel₀ hn3
      linear_combination (1 / 4 : ℝ) * key
    rw [key2, ← mul_assoc, h1, one_mul]
  ·
    obtain ⟨k, l⟩ := p
    show leadN_T (4 * n) (leadN_phi leadN_be n) k l * (k : ℝ) *
        Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) * y) =
      2 * (n : ℝ) * (leadN_s4 n : ℝ) *
        (OMATW.tw4TG1_W (leadN_phi leadN_be n) (fun _ _ ↦ 0) y (k, l) +
          OMATW.tw4TG1_W (leadN_phi leadN_be n) (fun _ _ ↦ 0) y (-k, l))
    rw [leadN_T_even hodd hsq]
    unfold OMATW.tw4TG1_W leadN_phi
    have hE : Real.exp (-Real.pi * ((((-k : ℤ)) : ℝ) ^ 2 + (l : ℝ) ^ 2) * y) =
        Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) * y) := by
      congr 1
      push_cast
      ring
    have hJ : jacobiSym ((-k) ^ 2 + l ^ 2) n = jacobiSym (k ^ 2 + l ^ 2) n := by rw [neg_sq]
    simp only []
    rw [hE, hJ]
    have hw := congrArg (Int.cast : ℤ → ℝ) (leadN_even_weights k l)
    push_cast at hw ⊢
    linear_combination ((n : ℝ) * (jacobiSym (k ^ 2 + l ^ 2) n : ℝ) * (leadN_s4 n : ℝ) *
      Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) * y)) * hw

lemma leadN_odd_weights (u v : ℤ) :
    leadN_s4 (u - v) * (if (u + v) % 2 = 1 then 2 else 0) * (u - v) =
      2 * (OMACM8.cm8ThB_wF u v + OMACM8.cm8ThB_wF (-u) (-v)) := by
  have hd : (u - v) % 4 = 0 ∨ (u - v) % 4 = 1 ∨ (u - v) % 4 = 2 ∨ (u - v) % 4 = 3 := by omega
  unfold leadN_s4 OMACM8.cm8ThB_wF
  rcases hd with hd | hd | hd | hd <;>
    (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])) <;> ring

lemma leadN_odd_wG (u v : ℤ) : leadN_al u * leadN_bo v * u = OMACM8.cm8ThB_wG u v := by
  unfold leadN_al leadN_bo OMACM8.cm8ThB_wG
  split_ifs <;> ring

lemma leadN_odd_zero {k l : ℤ} (h : ¬ (k % 2 = 1 ∧ l % 2 = 1)) :
    leadN_s4 k * (if l % 2 = 1 then 2 else 0) = 0 := by
  unfold leadN_s4
  by_cases h1 : k % 2 = 1
  · rw [if_neg (fun h2 ↦ h ⟨h1, h2⟩), mul_zero]
  · rw [if_neg (by omega), if_neg (by omega), zero_mul]

lemma leadN_rot (n : ℕ) (a b : ℤ) :
    jacobiSym (a ^ 2 + b ^ 2) n * (OMACM8.cm8ThB_wF a b + OMACM8.cm8ThB_wF (-a) (-b)) +
      jacobiSym (b ^ 2 + (-a) ^ 2) n * (OMACM8.cm8ThB_wF b (-a) + OMACM8.cm8ThB_wF (-b) (- -a)) +
      jacobiSym ((-a) ^ 2 + (-b) ^ 2) n *
        (OMACM8.cm8ThB_wF (-a) (-b) + OMACM8.cm8ThB_wF (- -a) (- -b)) +
      jacobiSym ((-b) ^ 2 + a ^ 2) n * (OMACM8.cm8ThB_wF (-b) a + OMACM8.cm8ThB_wF (- -b) (-a)) =
    4 * (jacobiSym (a ^ 2 + b ^ 2) n * OMACM8.cm8ThB_wG a b +
      jacobiSym (b ^ 2 + (-a) ^ 2) n * OMACM8.cm8ThB_wG b (-a) +
      jacobiSym ((-a) ^ 2 + (-b) ^ 2) n * OMACM8.cm8ThB_wG (-a) (-b) +
      jacobiSym ((-b) ^ 2 + a ^ 2) n * OMACM8.cm8ThB_wG (-b) a) := by
  have e1 : jacobiSym (b ^ 2 + (-a) ^ 2) n = jacobiSym (a ^ 2 + b ^ 2) n := by
    rw [neg_sq, add_comm]
  have e2 : jacobiSym ((-a) ^ 2 + (-b) ^ 2) n = jacobiSym (a ^ 2 + b ^ 2) n := by
    rw [neg_sq, neg_sq]
  have e3 : jacobiSym ((-b) ^ 2 + a ^ 2) n = jacobiSym (a ^ 2 + b ^ 2) n := by
    rw [neg_sq, add_comm]
  rw [e1, e2, e3, neg_neg, neg_neg]
  linear_combination (2 * jacobiSym (a ^ 2 + b ^ 2) n) * OMACM8.cm8ThB_rot a b

theorem leadN_Th_fe_odd {n : ℕ} (hodd : Odd n) (hsq : Squarefree n) {t : ℝ} (ht : 0 < t) :
    leadN_Th leadN_bo n (1 / (8 * (n : ℝ) ^ 2 * t)) =
      ((leadN_s4 n : ℝ) * (jacobiSym 2 n : ℝ)) *
        (8 * (n : ℝ) ^ 2 * t ^ 2 * leadN_Th leadN_bo n t) := by
  have hn : 0 < n := hodd.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 0 < 4 * n := by omega
  have hMc : ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  have hy0 : 0 < 1 / (16 * (n : ℝ) ^ 2 * t) := by positivity
  set y : ℝ := 1 / (16 * (n : ℝ) ^ 2 * t) with hy
  have hx0 : 0 < 1 / (8 * (n : ℝ) ^ 2 * t) := by positivity
  set x : ℝ := 1 / (8 * (n : ℝ) ^ 2 * t) with hx
  have hxy : x = 2 * y := by
    rw [hx, hy]
    field_simp
    ring
  have hper := leadN_phi_per leadN_bo leadN_bo_add n
  have hB := leadN_inversion hM (leadN_phi leadN_bo n) ht
  have hyM : 1 / (((4 * n : ℕ) : ℝ) ^ 2 * t) = y := by
    rw [hMc, hy]
    congr 1
    ring
  rw [hyM] at hB
  have hinj : Function.Injective (fun q : ℤ × ℤ ↦ (q.1 - q.2, q.1 + q.2)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    refine Prod.ext ?_ ?_ <;> omega
  have hzero : ∀ p : ℤ × ℤ, p ∉ Set.range (fun q : ℤ × ℤ ↦ (q.1 - q.2, q.1 + q.2)) →
      leadN_T (4 * n) (leadN_phi leadN_bo n) p.1 p.2 * (p.1 : ℝ) *
        Real.exp (-Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * y) = 0 := by
    rintro ⟨k, l⟩ hp
    have hkl : ¬ (k % 2 = 1 ∧ l % 2 = 1) := by
      rintro ⟨h1, h2⟩
      exact hp ⟨((k + l) / 2, (l - k) / 2), Prod.ext (by simp only; omega) (by simp only; omega)⟩
    show leadN_T (4 * n) (leadN_phi leadN_bo n) k l * (k : ℝ) *
      Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) * y) = 0
    rw [leadN_T_odd hodd hsq]
    have hz := congrArg (Int.cast : ℤ → ℝ) (leadN_odd_zero hkl)
    push_cast at hz ⊢
    rw [mul_assoc (leadN_s4 n : ℝ), hz]
    ring
  have hB' := (hinj.hasSum_iff hzero).mpr hB
  set c₀ : ℝ := 2 * (n : ℝ) * (leadN_s4 n : ℝ) * (jacobiSym 2 n : ℝ) with hc₀
  have hF : HasSum (fun q : ℤ × ℤ ↦ c₀ * OMACM8.cm8ThB_f (fun u v ↦ jacobiSym (u ^ 2 + v ^ 2) n *
      (OMACM8.cm8ThB_wF u v + OMACM8.cm8ThB_wF (-u) (-v))) x q)
      (((4 * n : ℕ) : ℝ) ^ 3 * t ^ 2 *
        OMATW.tw4TG1_G (4 * n) (leadN_phi leadN_bo n) (fun _ _ ↦ 0) t) := by
    refine hB'.congr_fun fun q ↦ ?_
    obtain ⟨u, v⟩ := q
    show c₀ * ((((jacobiSym (u ^ 2 + v ^ 2) n *
        (OMACM8.cm8ThB_wF u v + OMACM8.cm8ThB_wF (-u) (-v)) : ℤ)) : ℝ) *
          Real.exp (-Real.pi * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * x)) =
      leadN_T (4 * n) (leadN_phi leadN_bo n) (u - v) (u + v) * (((u - v : ℤ)) : ℝ) *
        Real.exp (-Real.pi * ((((u - v : ℤ)) : ℝ) ^ 2 + (((u + v : ℤ)) : ℝ) ^ 2) * y)
    rw [leadN_T_odd hodd hsq]
    have e1 : (u - v) ^ 2 + (u + v) ^ 2 = 2 * (u ^ 2 + v ^ 2) := by ring
    have e2 : -Real.pi * ((((u - v : ℤ)) : ℝ) ^ 2 + (((u + v : ℤ)) : ℝ) ^ 2) * y =
        -Real.pi * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * x := by
      rw [hxy]
      push_cast
      ring
    rw [e1, jacobiSym.mul_left, e2]
    have hw := congrArg (Int.cast : ℤ → ℝ) (leadN_odd_weights u v)
    push_cast at hw ⊢
    rw [hc₀]
    linear_combination (-(n : ℝ) * (jacobiSym 2 n : ℝ) * (jacobiSym (u ^ 2 + v ^ 2) n : ℝ) *
      (leadN_s4 n : ℝ) * Real.exp (-Real.pi * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * x)) * hw
  have hA := OMATW.tw4TG1_hasSum_W hM hper (leadN_zero_per _) hx0
  have hG : HasSum (OMACM8.cm8ThB_f (fun u v ↦ jacobiSym (u ^ 2 + v ^ 2) n *
      OMACM8.cm8ThB_wG u v) x)
      (OMATW.tw4TG1_G (4 * n) (leadN_phi leadN_bo n) (fun _ _ ↦ 0) x) := by
    refine hA.congr_fun fun q ↦ ?_
    obtain ⟨u, v⟩ := q
    show (((jacobiSym (u ^ 2 + v ^ 2) n * OMACM8.cm8ThB_wG u v : ℤ)) : ℝ) *
        Real.exp (-Real.pi * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * x) =
      (((leadN_phi leadN_bo n u v * u + 0 * v : ℤ)) : ℝ) *
        Real.exp (-Real.pi * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) * x)
    have hint : leadN_phi leadN_bo n u v * u + 0 * v =
        jacobiSym (u ^ 2 + v ^ 2) n * OMACM8.cm8ThB_wG u v := by
      unfold leadN_phi
      rw [← leadN_odd_wG]
      ring
    rw [hint]
  have hFs := OMACM8.cm8ThB_hasSum_sym hF
  have hGs := (OMACM8.cm8ThB_hasSum_sym hG).mul_left (4 * c₀)
  have key := hFs.unique (hGs.congr_fun fun p ↦ ?_)
  ·
    unfold leadN_Th
    rw [hMc] at key
    have h1 := leadN_s4_sq hodd
    have h2 : (jacobiSym 2 n : ℝ) * (jacobiSym 2 n : ℝ) = 1 := by
      have hg : Int.gcd (2 : ℤ) (n : ℤ) = 1 := by
        have h3 : Int.gcd ((2 : ℕ) : ℤ) (n : ℤ) = 1 := by
          rw [Int.gcd_natCast_natCast]
          exact Nat.coprime_two_left.mpr hodd
        exact_mod_cast h3
      have h4 := jacobiSym.sq_one hg
      have h5 := congrArg (Int.cast : ℤ → ℝ) h4
      push_cast at h5
      rw [← h5]
      ring
    have hn3 : (n : ℝ) ≠ 0 := hn'.ne'
    have key2 : 8 * (n : ℝ) ^ 2 * t ^ 2 *
        OMATW.tw4TG1_G (4 * n) (leadN_phi leadN_bo n) (fun _ _ ↦ 0) t =
        ((leadN_s4 n : ℝ) * (jacobiSym 2 n : ℝ)) *
          OMATW.tw4TG1_G (4 * n) (leadN_phi leadN_bo n) (fun _ _ ↦ 0) x := by
      apply mul_left_cancel₀ hn3
      rw [hc₀] at key
      linear_combination (1 / 32 : ℝ) * key
    rw [key2, ← mul_assoc]
    have h3 : (leadN_s4 n : ℝ) * (jacobiSym 2 n : ℝ) * ((leadN_s4 n : ℝ) * (jacobiSym 2 n : ℝ)) =
        1 := by
      linear_combination ((jacobiSym 2 n : ℝ) * (jacobiSym 2 n : ℝ)) * h1 + h2
    rw [h3, one_mul]
  ·
    show c₀ * OMACM8.cm8ThB_f (fun u v ↦ jacobiSym (u ^ 2 + v ^ 2) n *
          (OMACM8.cm8ThB_wF u v + OMACM8.cm8ThB_wF (-u) (-v))) x p +
        c₀ * OMACM8.cm8ThB_f (fun u v ↦ jacobiSym (u ^ 2 + v ^ 2) n *
          (OMACM8.cm8ThB_wF u v + OMACM8.cm8ThB_wF (-u) (-v))) x (p.2, -p.1) +
        c₀ * OMACM8.cm8ThB_f (fun u v ↦ jacobiSym (u ^ 2 + v ^ 2) n *
          (OMACM8.cm8ThB_wF u v + OMACM8.cm8ThB_wF (-u) (-v))) x (-p.1, -p.2) +
        c₀ * OMACM8.cm8ThB_f (fun u v ↦ jacobiSym (u ^ 2 + v ^ 2) n *
          (OMACM8.cm8ThB_wF u v + OMACM8.cm8ThB_wF (-u) (-v))) x (-p.2, p.1) =
      4 * c₀ * (OMACM8.cm8ThB_f (fun u v ↦ jacobiSym (u ^ 2 + v ^ 2) n *
          OMACM8.cm8ThB_wG u v) x p +
        OMACM8.cm8ThB_f (fun u v ↦ jacobiSym (u ^ 2 + v ^ 2) n *
          OMACM8.cm8ThB_wG u v) x (p.2, -p.1) +
        OMACM8.cm8ThB_f (fun u v ↦ jacobiSym (u ^ 2 + v ^ 2) n *
          OMACM8.cm8ThB_wG u v) x (-p.1, -p.2) +
        OMACM8.cm8ThB_f (fun u v ↦ jacobiSym (u ^ 2 + v ^ 2) n *
          OMACM8.cm8ThB_wG u v) x (-p.2, p.1))
    rw [← mul_add, ← mul_add, ← mul_add, OMACM8.cm8ThB_sym_eq, OMACM8.cm8ThB_sym_eq]
    have hr := congrArg (Int.cast : ℤ → ℝ) (leadN_rot n p.1 p.2)
    rw [hr]
    push_cast
    ring

lemma leadN_sign_even {n : ℕ} (hodd : Odd n) :
    (leadN_s4 n : ℝ) = if n % 4 = 1 then (1 : ℝ) else -1 := by
  obtain ⟨c, hc⟩ := hodd
  unfold leadN_s4
  by_cases h : n % 4 = 1
  · rw [if_pos h, if_pos (by omega)]
    norm_num
  · rw [if_neg h, if_neg (by omega), if_pos (by omega)]
    norm_num

lemma leadN_sign_odd {n : ℕ} (hodd : Odd n) :
    (leadN_s4 n : ℝ) * (jacobiSym 2 n : ℝ) = if n % 8 = 1 ∨ n % 8 = 3 then (1 : ℝ) else -1 := by
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  obtain ⟨c, hc⟩ := hodd
  unfold leadN_s4
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases h8 with h | h | h | h
  · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    norm_num
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
    norm_num
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    norm_num
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
      if_neg (by omega)]
    norm_num

theorem theta_fe_even (n : ℕ) (hn : Squarefree n) (hodd : Odd n) {t : ℝ} (ht : 0 < t) :
    (∑' m : ℕ, (OMATW.twCoeff 4 (n : ℤ) m : ℝ) * Real.exp (-(Real.pi / (4 * n)) * m / t)) =
      (if n % 4 = 1 then (1 : ℝ) else -1) *
        (t ^ 2 * ∑' m : ℕ, (OMATW.twCoeff 4 (n : ℤ) m : ℝ) *
          Real.exp (-(Real.pi / (4 * n)) * m * t)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hodd.pos
  have hx1 : 0 < 1 / (4 * (n : ℝ) * t) := by positivity
  have hx2 : 0 < t / (4 * (n : ℝ)) := by positivity
  have h1 : (∑' m : ℕ, (OMATW.twCoeff 4 (n : ℤ) m : ℝ) *
      Real.exp (-(Real.pi / (4 * n)) * m / t)) = leadN_Th leadN_be n (1 / (4 * (n : ℝ) * t)) := by
    rw [← (leadN_hasSum_even hodd hx1).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    congr 2
    field_simp
  have h2 : (∑' m : ℕ, (OMATW.twCoeff 4 (n : ℤ) m : ℝ) *
      Real.exp (-(Real.pi / (4 * n)) * m * t)) = leadN_Th leadN_be n (t / (4 * (n : ℝ))) := by
    rw [← (leadN_hasSum_even hodd hx2).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    congr 2
    field_simp
  have h3 := leadN_Th_fe_even hodd hn hx2
  have e1 : 1 / (16 * (n : ℝ) ^ 2 * (t / (4 * (n : ℝ)))) = 1 / (4 * (n : ℝ) * t) := by
    field_simp
    ring
  have e2 : 16 * (n : ℝ) ^ 2 * (t / (4 * (n : ℝ))) ^ 2 = t ^ 2 := by
    field_simp
    ring
  rw [e1, e2] at h3
  rw [h1, h2, h3, leadN_sign_even hodd]

theorem theta_fe_odd (n : ℕ) (hn : Squarefree n) (hodd : Odd n) {t : ℝ} (ht : 0 < t) :
    (∑' m : ℕ, (OMATW.twCoeff 1 (n : ℤ) m : ℝ) *
        Real.exp (-(Real.pi / (n * Real.sqrt 8)) * m / t)) =
      (if n % 8 = 1 ∨ n % 8 = 3 then (1 : ℝ) else -1) *
        (t ^ 2 * ∑' m : ℕ, (OMATW.twCoeff 1 (n : ℤ) m : ℝ) *
          Real.exp (-(Real.pi / (n * Real.sqrt 8)) * m * t)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hodd.pos
  have hs : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  generalize Real.sqrt 8 = s at hs hs2 ⊢
  have hx1 : 0 < 1 / ((n : ℝ) * s * t) := by positivity
  have hx2 : 0 < t / ((n : ℝ) * s) := by positivity
  have h1 : (∑' m : ℕ, (OMATW.twCoeff 1 (n : ℤ) m : ℝ) *
      Real.exp (-(Real.pi / (n * s)) * m / t)) = leadN_Th leadN_bo n (1 / ((n : ℝ) * s * t)) := by
    rw [← (leadN_hasSum_odd hodd hx1).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    congr 2
    field_simp
  have h2 : (∑' m : ℕ, (OMATW.twCoeff 1 (n : ℤ) m : ℝ) *
      Real.exp (-(Real.pi / (n * s)) * m * t)) = leadN_Th leadN_bo n (t / ((n : ℝ) * s)) := by
    rw [← (leadN_hasSum_odd hodd hx2).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    congr 2
    field_simp
  have h3 := leadN_Th_fe_odd hodd hn hx2
  have e1 : 1 / (8 * (n : ℝ) ^ 2 * (t / ((n : ℝ) * s))) = 1 / ((n : ℝ) * s * t) := by
    rw [← hs2]
    field_simp
  have e2 : 8 * (n : ℝ) ^ 2 * (t / ((n : ℝ) * s)) ^ 2 = t ^ 2 := by
    rw [div_pow, mul_pow, hs2]
    field_simp
  rw [e1, e2] at h3
  rw [h1, h2, h3, leadN_sign_odd hodd]

theorem leadN_exists_entire_of_theta_fe_odd (c : ℕ → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hbound : ∀ m : ℕ, |c m| ≤ 3 * m)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) =
      -(t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t)))
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun m : ℕ ↦ (c m : ℂ)) s) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun m : ℕ ↦ (c m : ℂ)) s) ∧ L 1 = 0 := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hc0 : c 0 = 0 := OMACM8.cm8HE_c_zero hbound
  have hfe : ∀ x : ℝ, 0 < x →
      (((∑' n : ℕ, c n * Real.exp (-κ * n * (1 / x)) : ℝ)) : ℂ) =
        -(((x ^ (2 : ℝ) : ℝ) : ℂ) * (((∑' n : ℕ, c n * Real.exp (-κ * n * x) : ℝ)) : ℂ)) := by
    intro x hx
    have h1 : (∑' n : ℕ, c n * Real.exp (-κ * n * (1 / x))) =
        -(x ^ 2 * ∑' n : ℕ, c n * Real.exp (-κ * n * x)) := by
      rw [← hFE x hx]
      refine tsum_congr fun n ↦ ?_
      rw [mul_one_div]
    rw [h1, Real.rpow_two]
    push_cast
    ring
  obtain ⟨hdiff, -, hone, -, -⟩ := OMACM2.cm2H_mellin_of_fe_odd
    (F := fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn (OMACM8.cm8HE_continuousOn_theta hκ hbound))
    hfe (OMACM8.cm8HE_theta_isBigO hκ hbound)
  refine ⟨fun s => mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s *
      (κ : ℂ) ^ s * (Complex.Gamma s)⁻¹, ?_, ?_, ?_⟩
  · exact (hdiff.mul (differentiable_id.const_cpow (Or.inl hκc))).mul
      Complex.differentiable_one_div_Gamma
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
    have hpow : (κ : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => hκc h.1
    show mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) s *
      (κ : ℂ) ^ s * (Complex.Gamma s)⁻¹ = _
    rw [OMACM8.cm8HE_mellin_theta_eq hκ hc0 hbound hs0 (hsum s hs), Complex.cpow_neg]
    field_simp
  · show mellin (fun t : ℝ => ((∑' n : ℕ, c n * Real.exp (-κ * n * t) : ℝ) : ℂ)) 1 *
      (κ : ℂ) ^ (1 : ℂ) * (Complex.Gamma 1)⁻¹ = 0
    rw [hone, zero_mul, zero_mul]

lemma leadN_abs_jacobiSym_le (a : ℤ) (b : ℕ) : |jacobiSym a b| ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> rw [h] <;> norm_num

lemma leadN_twCoeff_bound (D n : ℤ) (hb : ∀ m : ℕ, |OMATW.baseCoeff D m| ≤ 3 * m) (m : ℕ) :
    |((OMATW.twCoeff D n m : ℤ) : ℝ)| ≤ 3 * m := by
  have h1 : |OMATW.twCoeff D n m| ≤ 3 * m := by
    unfold OMATW.twCoeff
    rw [abs_mul]
    calc |jacobiSym n m| * |OMATW.baseCoeff D m| ≤ 1 * |OMATW.baseCoeff D m| :=
          mul_le_mul_of_nonneg_right (leadN_abs_jacobiSym_le n m) (abs_nonneg _)
      _ = |OMATW.baseCoeff D m| := one_mul _
      _ ≤ 3 * m := hb m
  have h2 : ((|OMATW.twCoeff D n m| : ℤ) : ℝ) ≤ ((3 * (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
  simpa using h2

lemma leadN_abs_twCoeff_le (D : ℤ) (hD : D = 1 ∨ D = 4) (n : ℤ) (m : ℕ) :
    |OMATW.twCoeff D n m| ≤ |OMACM.cmCoeff m| := by
  unfold OMATW.twCoeff
  rw [abs_mul]
  have hJ := leadN_abs_jacobiSym_le n m
  rcases hD with rfl | rfl
  · have e : OMATW.baseCoeff 1 = OMACM8.cmTw := by norm_num [OMATW.baseCoeff]
    rw [e]
    unfold OMACM8.cmTw
    rw [abs_mul]
    have h8 := OMACM8.cm8NumD_abs_chi8Z_le m
    calc |jacobiSym n m| * (|OMACM8.chi8Z m| * |OMACM.cmCoeff m|)
        ≤ 1 * (1 * |OMACM.cmCoeff m|) :=
          mul_le_mul hJ (mul_le_mul_of_nonneg_right h8 (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = |OMACM.cmCoeff m| := by ring
  · have e : OMATW.baseCoeff 4 = OMACM.cmCoeff := by norm_num [OMATW.baseCoeff]
    rw [e]
    calc |jacobiSym n m| * |OMACM.cmCoeff m| ≤ 1 * |OMACM.cmCoeff m| :=
          mul_le_mul_of_nonneg_right hJ (abs_nonneg _)
      _ = |OMACM.cmCoeff m| := one_mul _

lemma leadN_twCoeff_supp (D : ℤ) (hD : D = 1 ∨ D = 4) (n : ℤ) {m : ℕ} (hm : m % 4 ≠ 1) :
    ((OMATW.twCoeff D n m : ℤ) : ℝ) = 0 := by
  have h := leadN_abs_twCoeff_le D hD n m
  rw [OMACM.cmD_coeff_eq_zero hm, abs_zero] at h
  rw [abs_nonpos_iff.mp h, Int.cast_zero]

end OMARN
end


/- BSDPrimeFamilyExtension -/
section
namespace OMABL

open Filter Topology

noncomputable def leadB_e (m : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z)

noncomputable def leadB_f (c : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, (c m : ℂ) * leadB_e m z

noncomputable def leadB_F (c : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, (c m : ℂ) / (m : ℂ) * leadB_e m z

lemma leadB_norm_e (m : ℕ) (z : ℂ) :
    ‖leadB_e m z‖ = Real.exp (-(2 * Real.pi * m * z.im)) := by
  unfold leadB_e
  rw [Complex.norm_exp]
  congr 1
  have h : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z) =
      ((2 * Real.pi * m : ℝ) : ℂ) * (Complex.I * z) := by
    push_cast
    ring
  rw [h, Complex.re_ofReal_mul, Complex.I_mul_re]
  ring

lemma leadB_e_add (m : ℕ) (z w : ℂ) : leadB_e m (z + w) = leadB_e m z * leadB_e m w := by
  unfold leadB_e
  rw [← Complex.exp_add]
  congr 1
  ring

lemma leadB_hasDerivAt_e (m : ℕ) (z : ℂ) :
    HasDerivAt (leadB_e m) (leadB_e m z * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))) z := by
  have h := ((hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))).cexp
  simp only [id, mul_one] at h
  exact h

lemma leadB_differentiable_e (m : ℕ) : Differentiable ℂ (leadB_e m) :=
  fun z ↦ (leadB_hasDerivAt_e m z).differentiableAt

noncomputable def leadB_B (τ : ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * m * τ))

lemma leadB_B_term_le {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    (m : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * m * τ)) ≤
      2 / (Real.pi * τ) ^ 2 * Real.exp (-(Real.pi * τ)) ^ m := by
  have hpi := Real.pi_pos
  have hu : 0 ≤ Real.pi * τ * m := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hu
  have h2 : Real.exp (-(2 * Real.pi * m * τ)) =
      Real.exp (-(Real.pi * τ * m)) * Real.exp (-(Real.pi * τ * m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (-(Real.pi * τ)) ^ m = Real.exp (-(Real.pi * τ * m)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h4 : Real.exp (Real.pi * τ * m) * Real.exp (-(Real.pi * τ * m)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE : 0 < Real.exp (-(Real.pi * τ * m)) := Real.exp_pos _
  have hpt : 0 < (Real.pi * τ) ^ 2 := by positivity
  rw [h2, h3, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hE.le
  rw [le_div_iff₀ hpt]
  have h5 : (m : ℝ) ^ 2 * (Real.pi * τ) ^ 2 ≤ 2 * Real.exp (Real.pi * τ * m) := by
    nlinarith
  calc (m : ℝ) ^ 2 * Real.exp (-(Real.pi * τ * m)) * (Real.pi * τ) ^ 2
      = ((m : ℝ) ^ 2 * (Real.pi * τ) ^ 2) * Real.exp (-(Real.pi * τ * m)) := by ring
    _ ≤ (2 * Real.exp (Real.pi * τ * m)) * Real.exp (-(Real.pi * τ * m)) :=
        mul_le_mul_of_nonneg_right h5 hE.le
    _ = 2 := by rw [mul_assoc, h4, mul_one]

lemma leadB_q_lt_one {τ : ℝ} (hτ : 0 < τ) : Real.exp (-(Real.pi * τ)) < 1 := by
  rw [Real.exp_lt_one_iff]
  have := Real.pi_pos
  nlinarith

lemma leadB_summable_B {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun m : ℕ ↦ (m : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * m * τ))) := by
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ leadB_B_term_le hτ m) ?_
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le (leadB_q_lt_one hτ)).mul_left _

lemma leadB_B_nonneg (τ : ℝ) : 0 ≤ leadB_B τ :=
  tsum_nonneg fun m ↦ by positivity

lemma leadB_B_le {τ : ℝ} (hτ : 0 < τ) : leadB_B τ ≤ 1 / τ ^ 2 + 1 / τ ^ 3 := by
  have hpi := Real.pi_gt_three
  have hq0 : 0 < Real.exp (-(Real.pi * τ)) := Real.exp_pos _
  have hq1 := leadB_q_lt_one hτ
  have hgeo := (summable_geometric_of_lt_one hq0.le hq1).mul_left (2 / (Real.pi * τ) ^ 2)
  have h1 : leadB_B τ ≤ ∑' m : ℕ, 2 / (Real.pi * τ) ^ 2 * Real.exp (-(Real.pi * τ)) ^ m :=
    (leadB_summable_B hτ).tsum_le_tsum (fun m ↦ leadB_B_term_le hτ m) hgeo
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1] at h1
  have hpt : 0 < Real.pi * τ := by positivity
  have h2 : Real.exp (-(Real.pi * τ)) ≤ 1 / (1 + Real.pi * τ) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have := Real.add_one_le_exp (Real.pi * τ)
    linarith
  have h3 : Real.pi * τ / (1 + Real.pi * τ) ≤ 1 - Real.exp (-(Real.pi * τ)) := by
    have : 1 - 1 / (1 + Real.pi * τ) = Real.pi * τ / (1 + Real.pi * τ) := by
      field_simp
      ring
    linarith
  have h4 : (1 - Real.exp (-(Real.pi * τ)))⁻¹ ≤ 1 + 1 / (Real.pi * τ) := by
    rw [inv_le_comm₀ (by linarith) (by positivity)]
    refine le_trans (le_of_eq ?_) h3
    field_simp
    ring
  have h5 : 2 / (Real.pi * τ) ^ 2 * (1 - Real.exp (-(Real.pi * τ)))⁻¹ ≤
      2 / (Real.pi * τ) ^ 2 * (1 + 1 / (Real.pi * τ)) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : 2 / (Real.pi * τ) ^ 2 * (1 + 1 / (Real.pi * τ)) =
      2 / Real.pi ^ 2 * (1 / τ ^ 2) + 2 / Real.pi ^ 3 * (1 / τ ^ 3) := by
    field_simp
  have h7 : 2 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h8 : 2 / Real.pi ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (3 : ℝ) ^ 3 ≤ Real.pi ^ 3 := pow_le_pow_left₀ (by norm_num) hpi.le 3
    linarith
  have h9 : 0 ≤ 1 / τ ^ 2 := by positivity
  have h10 : 0 ≤ 1 / τ ^ 3 := by positivity
  nlinarith

lemma leadB_c_zero {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) : c 0 = 0 := by
  have h := hc 0
  rw [Nat.cast_zero, mul_zero] at h
  exact abs_nonpos_iff.mp h

lemma leadB_norm_fterm_le {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) (m : ℕ) {z : ℂ} {δ : ℝ}
    (hz : δ ≤ z.im) :
    ‖(c m : ℂ) * leadB_e m z‖ ≤ 3 * ((m : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * m * δ))) := by
  have hpi := Real.pi_pos
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, leadB_norm_e]
  have h1 : Real.exp (-(2 * Real.pi * m * z.im)) ≤ Real.exp (-(2 * Real.pi * m * δ)) := by
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ 2 * Real.pi * m := by positivity
    nlinarith
  have h2 : |c m| ≤ 3 * (m : ℝ) ^ 2 := by
    refine (hc m).trans ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  calc |c m| * Real.exp (-(2 * Real.pi * m * z.im))
      ≤ 3 * (m : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * m * δ)) :=
        mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
    _ = 3 * ((m : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * m * δ))) := by ring

lemma leadB_norm_Fterm_le {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) (m : ℕ) {z : ℂ} {δ : ℝ}
    (hz : δ ≤ z.im) :
    ‖(c m : ℂ) / (m : ℂ) * leadB_e m z‖ ≤
      3 * ((m : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * m * δ))) := by
  have hpi := Real.pi_pos
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, leadB_norm_e]
  have h1 : Real.exp (-(2 * Real.pi * m * z.im)) ≤ Real.exp (-(2 * Real.pi * m * δ)) := by
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ 2 * Real.pi * m := by positivity
    nlinarith
  have h2 : |c m| / (m : ℝ) ≤ 3 * (m : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [div_le_iff₀ (by linarith)]
      refine (hc m).trans ?_
      nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (sub_nonneg.mpr hm1)]
  calc |c m| / (m : ℝ) * Real.exp (-(2 * Real.pi * m * z.im))
      ≤ 3 * (m : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * m * δ)) :=
        mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
    _ = 3 * ((m : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * m * δ))) := by ring

lemma leadB_summable_f {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun m : ℕ ↦ (c m : ℂ) * leadB_e m z) :=
  Summable.of_norm_bounded ((leadB_summable_B hz).mul_left 3)
    (fun m ↦ leadB_norm_fterm_le hc m le_rfl)

lemma leadB_summable_F {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun m : ℕ ↦ (c m : ℂ) / (m : ℂ) * leadB_e m z) :=
  Summable.of_norm_bounded ((leadB_summable_B hz).mul_left 3)
    (fun m ↦ leadB_norm_Fterm_le hc m le_rfl)

lemma leadB_norm_f_le {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {z : ℂ} (hz : 0 < z.im) :
    ‖leadB_f c z‖ ≤ 3 * leadB_B z.im := by
  unfold leadB_f leadB_B
  rw [← tsum_mul_left]
  exact tsum_of_norm_bounded ((leadB_summable_B hz).mul_left 3).hasSum
    (fun m ↦ leadB_norm_fterm_le hc m le_rfl)

lemma leadB_norm_F_le {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {z : ℂ} (hz : 0 < z.im) :
    ‖leadB_F c z‖ ≤ 3 * leadB_B z.im := by
  unfold leadB_F leadB_B
  rw [← tsum_mul_left]
  exact tsum_of_norm_bounded ((leadB_summable_B hz).mul_left 3).hasSum
    (fun m ↦ leadB_norm_Fterm_le hc m le_rfl)

lemma leadB_isOpen_half (δ : ℝ) : IsOpen {w : ℂ | δ < w.im} :=
  isOpen_lt continuous_const Complex.continuous_im

lemma leadB_differentiableAt_f {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {z : ℂ}
    (hz : 0 < z.im) : DifferentiableAt ℂ (leadB_f c) z := by
  have hδ : 0 < z.im / 2 := by positivity
  have h := Complex.differentiableOn_tsum_of_summable_norm (F := fun (m : ℕ) (w : ℂ) ↦ (c m : ℂ) * leadB_e m w)
    (U := {w : ℂ | z.im / 2 < w.im}) ((leadB_summable_B hδ).mul_left 3)
    (fun m ↦ ((leadB_differentiable_e m).const_mul _).differentiableOn)
    (leadB_isOpen_half _) (fun m w hw ↦ leadB_norm_fterm_le hc m (le_of_lt hw))
  exact h.differentiableAt ((leadB_isOpen_half _).mem_nhds (by show z.im / 2 < z.im; linarith))

lemma leadB_differentiableAt_F {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {z : ℂ}
    (hz : 0 < z.im) : DifferentiableAt ℂ (leadB_F c) z := by
  have hδ : 0 < z.im / 2 := by positivity
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun (m : ℕ) (w : ℂ) ↦ (c m : ℂ) / (m : ℂ) * leadB_e m w)
    (U := {w : ℂ | z.im / 2 < w.im}) ((leadB_summable_B hδ).mul_left 3)
    (fun m ↦ ((leadB_differentiable_e m).const_mul _).differentiableOn)
    (leadB_isOpen_half _) (fun m w hw ↦ leadB_norm_Fterm_le hc m (le_of_lt hw))
  exact h.differentiableAt ((leadB_isOpen_half _).mem_nhds (by show z.im / 2 < z.im; linarith))

theorem leadB_hasDerivAt_F {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (leadB_F c) (2 * (Real.pi : ℂ) * Complex.I * leadB_f c z) z := by
  have hδ : 0 < z.im / 2 := by positivity
  have h := Complex.hasSum_deriv_of_summable_norm
    (F := fun (m : ℕ) (w : ℂ) ↦ (c m : ℂ) / (m : ℂ) * leadB_e m w)
    (U := {w : ℂ | z.im / 2 < w.im}) (z := z) ((leadB_summable_B hδ).mul_left 3)
    (fun m ↦ ((leadB_differentiable_e m).const_mul _).differentiableOn)
    (leadB_isOpen_half _) (fun m w hw ↦ leadB_norm_Fterm_le hc m (le_of_lt hw))
    (by show z.im / 2 < z.im; linarith)
  have hterm : ∀ m : ℕ, deriv (fun w : ℂ ↦ (c m : ℂ) / (m : ℂ) * leadB_e m w) z =
      2 * (Real.pi : ℂ) * Complex.I * ((c m : ℂ) * leadB_e m z) := by
    intro m
    rw [((leadB_hasDerivAt_e m z).const_mul ((c m : ℂ) / (m : ℂ))).deriv]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [leadB_c_zero hc]
    · have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
  have h2 : deriv (leadB_F c) z = 2 * (Real.pi : ℂ) * Complex.I * leadB_f c z := by
    have h3 := h.tsum_eq
    simp only [hterm] at h3
    rw [tsum_mul_left] at h3
    exact h3.symm
  rw [← h2]
  exact (leadB_differentiableAt_F hc hz).hasDerivAt

noncomputable def leadB_S (N : ℝ) (z : ℂ) : ℂ := -1 / ((N : ℂ) * z)

noncomputable def leadB_omega (c : ℕ → ℝ) (κ : ℝ) : ℝ :=
  2 * ∑' m : ℕ, c m * Real.exp (-κ * m) / m

lemma leadB_S_eq (N : ℝ) (z : ℂ) : leadB_S N z = ((-(1 / N) : ℝ) : ℂ) * z⁻¹ := by
  unfold leadB_S
  push_cast
  rw [div_eq_mul_inv, mul_inv]
  ring

lemma leadB_S_im (N : ℝ) (z : ℂ) : (leadB_S N z).im = z.im / (N * Complex.normSq z) := by
  rw [leadB_S_eq, Complex.im_ofReal_mul, Complex.inv_im]
  ring

lemma leadB_S_im_pos {N : ℝ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) : 0 < (leadB_S N z).im := by
  rw [leadB_S_im]
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  positivity

lemma leadB_ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  rintro rfl
  simp at hz

lemma leadB_S_S {N : ℝ} (hN : N ≠ 0) {z : ℂ} (hz : z ≠ 0) : leadB_S N (leadB_S N z) = z := by
  have hN' : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN
  unfold leadB_S
  field_simp

lemma leadB_hasDerivAt_S (N : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (leadB_S N) (1 / ((N : ℂ) * z ^ 2)) z := by
  have h := (hasDerivAt_inv hz).const_mul ((-(1 / N) : ℝ) : ℂ)
  have e : leadB_S N = fun w : ℂ ↦ ((-(1 / N) : ℝ) : ℂ) * w⁻¹ := by
    funext w
    exact leadB_S_eq N w
  rw [e]
  refine h.congr_deriv ?_
  push_cast
  ring

lemma leadB_S_mul_I {N s : ℝ} (hN : N ≠ 0) (hs : s ≠ 0) :
    leadB_S N ((s : ℂ) * Complex.I) = ((1 / (N * s) : ℝ) : ℂ) * Complex.I := by
  have hN' : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  unfold leadB_S
  push_cast
  rw [div_eq_iff (mul_ne_zero hN' (mul_ne_zero hs' Complex.I_ne_zero))]
  field_simp
  rw [Complex.I_sq]

lemma leadB_e_mul_I (m : ℕ) (s : ℝ) :
    leadB_e m ((s : ℂ) * Complex.I) = ((Real.exp (-(2 * Real.pi * m * s)) : ℝ) : ℂ) := by
  unfold leadB_e
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (m : ℂ) * (s : ℂ)) * Complex.I_mul_I

lemma leadB_f_mul_I (c : ℕ → ℝ) (s : ℝ) :
    leadB_f c ((s : ℂ) * Complex.I) =
      ((∑' m : ℕ, c m * Real.exp (-(2 * Real.pi * m * s)) : ℝ) : ℂ) := by
  unfold leadB_f
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [leadB_e_mul_I]
  push_cast
  rfl

lemma leadB_F_mul_I (c : ℕ → ℝ) (s : ℝ) :
    leadB_F c ((s : ℂ) * Complex.I) =
      ((∑' m : ℕ, c m / m * Real.exp (-(2 * Real.pi * m * s)) : ℝ) : ℂ) := by
  unfold leadB_F
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [leadB_e_mul_I]
  push_cast
  rfl

lemma leadB_N_pos {κ N : ℝ} (hκ : 0 < κ) (hN : N * κ ^ 2 = 4 * Real.pi ^ 2) : 0 < N := by
  have hpi := Real.pi_pos
  have h1 : 0 < N * κ ^ 2 := by rw [hN]; positivity
  have h2 : 0 < κ ^ 2 := by positivity
  by_contra h
  have h3 : N * κ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) h2.le
  linarith

lemma leadB_N_eq {κ N : ℝ} (hκ : 0 < κ) (hN : N * κ ^ 2 = 4 * Real.pi ^ 2) :
    N = 4 * Real.pi ^ 2 / κ ^ 2 := by
  rw [eq_div_iff (by positivity)]
  exact hN

lemma leadB_im_mul_I (s : ℝ) : (((s : ℂ)) * Complex.I).im = s := by
  simp

lemma leadB_fricke_axis {c : ℕ → ℝ} {κ N : ℝ} (hκ : 0 < κ) (hN : N * κ ^ 2 = 4 * Real.pi ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) =
      t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t)) {t : ℝ} (ht : 0 < t) :
    leadB_f c (leadB_S N (((κ * t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) =
      -((N : ℂ) * ((((κ * t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) ^ 2) *
        leadB_f c (((κ * t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
  have hpi := Real.pi_pos
  have hNpos := leadB_N_pos hκ hN
  have hs : κ * t / (2 * Real.pi) ≠ 0 := by positivity
  rw [leadB_S_mul_I hNpos.ne' hs, leadB_f_mul_I, leadB_f_mul_I]
  have e1 : (∑' m : ℕ, c m * Real.exp (-(2 * Real.pi * m * (1 / (N * (κ * t / (2 * Real.pi))))))) =
      ∑' m : ℕ, c m * Real.exp (-κ * m / t) := by
    refine tsum_congr fun m ↦ ?_
    congr 2
    have : 1 / (N * (κ * t / (2 * Real.pi))) = κ / (2 * Real.pi * t) := by
      rw [leadB_N_eq hκ hN]
      field_simp
      norm_num
    rw [this]
    field_simp
  have e2 : (∑' m : ℕ, c m * Real.exp (-(2 * Real.pi * m * (κ * t / (2 * Real.pi))))) =
      ∑' m : ℕ, c m * Real.exp (-κ * m * t) := by
    refine tsum_congr fun m ↦ ?_
    congr 2
    field_simp
  rw [e1, e2, hFE t ht]
  have e3 : -((N : ℂ) * ((((κ * t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) ^ 2) =
      ((t ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    have : N * (κ * t / (2 * Real.pi)) ^ 2 = t ^ 2 := by
      rw [leadB_N_eq hκ hN]
      field_simp
      norm_num
    rw [← this]
    push_cast
    ring
  rw [e3]
  push_cast
  ring

theorem leadB_fricke_f {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {κ N : ℝ} (hκ : 0 < κ)
    (hN : N * κ ^ 2 = 4 * Real.pi ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) =
      t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t)) {z : ℂ} (hz : 0 < z.im) :
    leadB_f c (leadB_S N z) = -((N : ℂ) * z ^ 2) * leadB_f c z := by
  have hpi := Real.pi_pos
  have hNpos := leadB_N_pos hκ hN
  have hUo : IsOpen {w : ℂ | 0 < w.im} := leadB_isOpen_half 0
  have hUc : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have h1 : AnalyticOnNhd ℂ (fun w : ℂ ↦ leadB_f c (leadB_S N w)) {w : ℂ | 0 < w.im} := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hUo
    have hw' : 0 < w.im := hw
    exact ((leadB_differentiableAt_f hc (leadB_S_im_pos hNpos hw')).comp w
      (leadB_hasDerivAt_S N (leadB_ne_zero_of_im_pos hw')).differentiableAt).differentiableWithinAt
  have h2 : AnalyticOnNhd ℂ (fun w : ℂ ↦ -((N : ℂ) * w ^ 2) * leadB_f c w) {w : ℂ | 0 < w.im} := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hUo
    have hw' : 0 < w.im := hw
    exact (DifferentiableAt.mul (by fun_prop) (leadB_differentiableAt_f hc hw')).differentiableWithinAt
  have hz₀ : (((κ * 1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) ∈ {w : ℂ | 0 < w.im} := by
    show 0 < ((((κ * 1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)).im
    rw [leadB_im_mul_I]
    positivity
  have hφ : Tendsto (fun t : ℝ ↦ (((κ * t / (2 * Real.pi) : ℝ)) : ℂ) * Complex.I) (𝓝[≠] 1)
      (𝓝[≠] (((κ * 1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous (fun t : ℝ ↦ (((κ * t / (2 * Real.pi) : ℝ)) : ℂ) * Complex.I) := by
        fun_prop
      exact (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro h
      apply ht
      have h3 := mul_right_cancel₀ Complex.I_ne_zero h
      have h4 : κ * t / (2 * Real.pi) = κ * 1 / (2 * Real.pi) := by exact_mod_cast h3
      field_simp at h4
      exact h4
  have hfreq : ∃ᶠ w in 𝓝[≠] (((κ * 1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I),
      leadB_f c (leadB_S N w) = -((N : ℂ) * w ^ 2) * leadB_f c w := by
    refine hφ.frequently ?_
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with t ht
    exact leadB_fricke_axis hκ hN hFE ht
  exact h1.eqOn_of_preconnected_of_frequently_eq h2 hUc hz₀ hfreq hz

theorem leadB_fricke_F {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {κ N : ℝ} (hκ : 0 < κ)
    (hN : N * κ ^ 2 = 4 * Real.pi ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) =
      t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t)) {z : ℂ} (hz : 0 < z.im) :
    leadB_F c (leadB_S N z) + leadB_F c z = ((leadB_omega c κ : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hNpos := leadB_N_pos hκ hN
  have hN' : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  have hUo : IsOpen {w : ℂ | 0 < w.im} := leadB_isOpen_half 0
  have hUc : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hderiv : ∀ w ∈ {w : ℂ | 0 < w.im},
      HasDerivAt (fun w : ℂ ↦ leadB_F c (leadB_S N w) + leadB_F c w) 0 w := by
    intro w hw
    have hw' : 0 < w.im := hw
    have hw0 : w ≠ 0 := leadB_ne_zero_of_im_pos hw'
    have h : HasDerivAt (fun w : ℂ ↦ leadB_F c (leadB_S N w) + leadB_F c w)
        (2 * (Real.pi : ℂ) * Complex.I * leadB_f c (leadB_S N w) * (1 / ((N : ℂ) * w ^ 2)) +
          2 * (Real.pi : ℂ) * Complex.I * leadB_f c w) w :=
      ((leadB_hasDerivAt_F hc (leadB_S_im_pos hNpos hw')).comp w
        (leadB_hasDerivAt_S N hw0)).add (leadB_hasDerivAt_F hc hw')
    refine h.congr_deriv ?_
    rw [leadB_fricke_f hc hκ hN hFE hw']
    field_simp
    ring
  have hz₀ : (((κ / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) ∈ {w : ℂ | 0 < w.im} := by
    show 0 < ((((κ / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)).im
    rw [leadB_im_mul_I]
    positivity
  have hconst := hUo.is_const_of_deriv_eq_zero hUc
    (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hderiv w hw).deriv) hz hz₀
  have hs : κ / (2 * Real.pi) ≠ 0 := by positivity
  have hfix : leadB_S N (((κ / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      ((κ / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    rw [leadB_S_mul_I hNpos.ne' hs]
    congr 2
    rw [leadB_N_eq hκ hN]
    field_simp
    norm_num
  have hval : leadB_F c (((κ / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      ((∑' m : ℕ, c m * Real.exp (-κ * m) / m : ℝ) : ℂ) := by
    rw [leadB_F_mul_I]
    congr 1
    refine tsum_congr fun m ↦ ?_
    have : -(2 * Real.pi * m * (κ / (2 * Real.pi))) = -κ * m := by
      field_simp
    rw [this]
    ring
  rw [hconst, hfix, hval]
  unfold leadB_omega
  push_cast
  ring

lemma leadB_tendsto_poly (N : ℝ) (K : ℝ) :
    Tendsto (fun t : ℝ ↦ K * ((N * t) ^ 2 + (N * t) ^ 3)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun t : ℝ ↦ K * ((N * t) ^ 2 + (N * t) ^ 3)) := by fun_prop
  have h := hcont.tendsto 0
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma leadB_B_inv_le {N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    leadB_B (1 / (N * t)) ≤ (N * t) ^ 2 + (N * t) ^ 3 := by
  have h := leadB_B_le (τ := 1 / (N * t)) (by positivity)
  have e : 1 / (1 / (N * t)) ^ 2 + 1 / (1 / (N * t)) ^ 3 = (N * t) ^ 2 + (N * t) ^ 3 := by
    field_simp
  rw [e] at h
  exact h

theorem leadB_tendsto_F_axis {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {κ N : ℝ} (hκ : 0 < κ)
    (hN : N * κ ^ 2 = 4 * Real.pi ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) =
      t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t)) :
    Tendsto (fun t : ℝ ↦ leadB_F c ((t : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 ((leadB_omega c κ : ℝ) : ℂ)) := by
  have hNpos := leadB_N_pos hκ hN
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (leadB_tendsto_poly N 3)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have him : 0 < (((t : ℂ)) * Complex.I).im := by rw [leadB_im_mul_I]; exact ht'
  have h1 := leadB_fricke_F hc hκ hN hFE him
  have h2 : leadB_F c ((t : ℂ) * Complex.I) - ((leadB_omega c κ : ℝ) : ℂ) =
      -leadB_F c (leadB_S N ((t : ℂ) * Complex.I)) := by
    rw [← h1]
    ring
  rw [h2, norm_neg, leadB_S_mul_I hNpos.ne' ht'.ne']
  have him2 : 0 < ((((1 / (N * t) : ℝ) : ℂ)) * Complex.I).im := by
    rw [leadB_im_mul_I]; positivity
  have h3 := leadB_norm_F_le hc him2
  rw [leadB_im_mul_I] at h3
  have h4 := leadB_B_inv_le hNpos ht'
  linarith

theorem leadB_tendsto_f_axis {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {κ N : ℝ} (hκ : 0 < κ)
    (hN : N * κ ^ 2 = 4 * Real.pi ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) =
      t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t)) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 2 * leadB_f c ((t : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
  have hNpos := leadB_N_pos hκ hN
  have hN' : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  refine squeeze_zero_norm' ?_ (leadB_tendsto_poly N (3 / N))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'.ne'
  have hNt : 1 / (N * t) ≠ 0 := by positivity
  have him2 : 0 < ((((1 / (N * t) : ℝ) : ℂ)) * Complex.I).im := by
    rw [leadB_im_mul_I]; positivity
  have h1 := leadB_fricke_f hc hκ hN hFE him2
  have h2 : leadB_S N (((1 / (N * t) : ℝ) : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
    rw [leadB_S_mul_I hNpos.ne' hNt]
    congr 2
    field_simp
  rw [h2] at h1
  have h3 : (t : ℂ) ^ 2 * leadB_f c ((t : ℂ) * Complex.I) =
      ((1 / N : ℝ) : ℂ) * leadB_f c (((1 / (N * t) : ℝ) : ℂ) * Complex.I) := by
    rw [h1, mul_pow, Complex.I_sq]
    push_cast
    field_simp
  rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h4 := leadB_norm_f_le hc him2
  rw [leadB_im_mul_I] at h4
  have h5 := leadB_B_inv_le hNpos ht'
  have h6 : 1 / N * ‖leadB_f c (((1 / (N * t) : ℝ) : ℂ) * Complex.I)‖ ≤
      1 / N * (3 * ((N * t) ^ 2 + (N * t) ^ 3)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc 1 / N * ‖leadB_f c (((1 / (N * t) : ℝ) : ℂ) * Complex.I)‖
      ≤ 1 / N * (3 * ((N * t) ^ 2 + (N * t) ^ 3)) := h6
    _ = 3 / N * ((N * t) ^ 2 + (N * t) ^ 3) := by ring

lemma leadB_e_quarter {m : ℕ} (hm : m % 4 = 1) : leadB_e m (1 / 4) = Complex.I := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 4 * k + 1 := ⟨m / 4, by omega⟩
  unfold leadB_e
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((4 * k + 1 : ℕ) : ℂ) * (1 / 4) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma leadB_e_add_quarter {m : ℕ} (hm : m % 4 = 1) (z : ℂ) :
    leadB_e m (z + 1 / 4) = Complex.I * leadB_e m z := by
  rw [leadB_e_add, leadB_e_quarter hm, mul_comm]

theorem leadB_f_add_quarter {c : ℕ → ℝ} (hsupp : ∀ m : ℕ, m % 4 ≠ 1 → c m = 0) (z : ℂ) :
    leadB_f c (z + 1 / 4) = Complex.I * leadB_f c z := by
  unfold leadB_f
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m % 4 = 1
  · rw [leadB_e_add_quarter hm]
    ring
  · rw [hsupp m hm]
    simp

theorem leadB_F_add_quarter {c : ℕ → ℝ} (hsupp : ∀ m : ℕ, m % 4 ≠ 1 → c m = 0) (z : ℂ) :
    leadB_F c (z + 1 / 4) = Complex.I * leadB_F c z := by
  unfold leadB_F
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m % 4 = 1
  · rw [leadB_e_add_quarter hm]
    ring
  · rw [hsupp m hm]
    simp

theorem leadB_f_sub_quarter {c : ℕ → ℝ} (hsupp : ∀ m : ℕ, m % 4 ≠ 1 → c m = 0) (z : ℂ) :
    leadB_f c (z - 1 / 4) = -Complex.I * leadB_f c z := by
  have h := leadB_f_add_quarter hsupp (z - 1 / 4)
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, neg_mul, Complex.I_mul_I]
  ring

theorem leadB_F_sub_quarter {c : ℕ → ℝ} (hsupp : ∀ m : ℕ, m % 4 ≠ 1 → c m = 0) (z : ℂ) :
    leadB_F c (z - 1 / 4) = -Complex.I * leadB_F c z := by
  have h := leadB_F_add_quarter hsupp (z - 1 / 4)
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, neg_mul, Complex.I_mul_I]
  ring

lemma leadB_norm_e_real_sub_one_le (m : ℕ) (ξ : ℝ) :
    ‖leadB_e m (ξ : ℂ) - 1‖ ≤ 2 * Real.pi * m * |ξ| := by
  have hpi := Real.pi_pos
  unfold leadB_e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (ξ : ℂ) =
      Complex.I * ((2 * Real.pi * m * ξ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]

lemma leadB_im_add_real (z : ℂ) (ξ : ℝ) : (z + (ξ : ℂ)).im = z.im := by
  simp

theorem leadB_f_horizontal {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {z : ℂ} (hz : 0 < z.im)
    (ξ : ℝ) :
    ‖leadB_f c (z + (ξ : ℂ)) - leadB_f c z‖ ≤ 6 * Real.pi * |ξ| * leadB_B z.im := by
  have hpi := Real.pi_pos
  have hz' : 0 < (z + (ξ : ℂ)).im := by rw [leadB_im_add_real]; exact hz
  unfold leadB_f
  rw [← (leadB_summable_f hc hz').tsum_sub (leadB_summable_f hc hz)]
  unfold leadB_B
  rw [← tsum_mul_left]
  refine tsum_of_norm_bounded ((leadB_summable_B hz).mul_left (6 * Real.pi * |ξ|)).hasSum
    (fun m ↦ ?_)
  have e : (c m : ℂ) * leadB_e m (z + (ξ : ℂ)) - (c m : ℂ) * leadB_e m z =
      (c m : ℂ) * leadB_e m z * (leadB_e m (ξ : ℂ) - 1) := by
    rw [leadB_e_add]
    ring
  rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, leadB_norm_e]
  have h1 := leadB_norm_e_real_sub_one_le m ξ
  have h2 := hc m
  have h3 : 0 < Real.exp (-(2 * Real.pi * m * z.im)) := Real.exp_pos _
  calc |c m| * Real.exp (-(2 * Real.pi * m * z.im)) * ‖leadB_e m (ξ : ℂ) - 1‖
      ≤ (3 * m) * Real.exp (-(2 * Real.pi * m * z.im)) * (2 * Real.pi * m * |ξ|) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h2 h3.le) h1 (norm_nonneg _) ?_
        positivity
    _ = 6 * Real.pi * |ξ| * ((m : ℝ) ^ 2 * Real.exp (-(2 * Real.pi * m * z.im))) := by ring

theorem leadB_F_horizontal {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {z : ℂ} (hz : 0 < z.im)
    (ξ : ℝ) :
    ‖leadB_F c (z + (ξ : ℂ)) - leadB_F c z‖ ≤
      2 * Real.pi * |ξ| * (‖leadB_f c z‖ + 6 * Real.pi * |ξ| * leadB_B z.im) := by
  have hpi := Real.pi_pos
  have hB := leadB_B_nonneg z.im
  have hseg : ∀ w ∈ segment ℝ z (z + (ξ : ℂ)), ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ w = z + ((θ * ξ : ℝ) : ℂ) := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b, hb, by linarith, ?_⟩
    have ha' : a = 1 - b := by linarith
    rw [ha', Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hderiv : ∀ w ∈ segment ℝ z (z + (ξ : ℂ)),
      HasDerivWithinAt (leadB_F c) (2 * (Real.pi : ℂ) * Complex.I * leadB_f c w)
        (segment ℝ z (z + (ξ : ℂ))) w := by
    intro w hw
    obtain ⟨θ, -, -, rfl⟩ := hseg w hw
    have him : 0 < (z + ((θ * ξ : ℝ) : ℂ)).im := by rw [leadB_im_add_real]; exact hz
    exact (leadB_hasDerivAt_F hc him).hasDerivWithinAt
  have hbound : ∀ w ∈ segment ℝ z (z + (ξ : ℂ)),
      ‖2 * (Real.pi : ℂ) * Complex.I * leadB_f c w‖ ≤
        2 * Real.pi * (‖leadB_f c z‖ + 6 * Real.pi * |ξ| * leadB_B z.im) := by
    intro w hw
    obtain ⟨θ, hθ0, hθ1, rfl⟩ := hseg w hw
    have h1 := leadB_f_horizontal hc hz (θ * ξ)
    have h2 : ‖leadB_f c (z + ((θ * ξ : ℝ) : ℂ))‖ ≤
        ‖leadB_f c z‖ + ‖leadB_f c (z + ((θ * ξ : ℝ) : ℂ)) - leadB_f c z‖ := by
      have := norm_add_le (leadB_f c z) (leadB_f c (z + ((θ * ξ : ℝ) : ℂ)) - leadB_f c z)
      rwa [add_sub_cancel] at this
    have h3 : |θ * ξ| ≤ |ξ| := by
      rw [abs_mul, abs_of_nonneg hθ0]
      exact mul_le_of_le_one_left (abs_nonneg _) hθ1
    have h4 : 6 * Real.pi * |θ * ξ| * leadB_B z.im ≤ 6 * Real.pi * |ξ| * leadB_B z.im := by
      apply mul_le_mul_of_nonneg_right _ hB
      apply mul_le_mul_of_nonneg_left h3
      positivity
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpi, Complex.norm_ofNat, mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_segment z (z + (ξ : ℂ))) (left_mem_segment ℝ z (z + (ξ : ℂ)))
    (right_mem_segment ℝ z (z + (ξ : ℂ)))
  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at h
  calc ‖leadB_F c (z + (ξ : ℂ)) - leadB_F c z‖
      ≤ 2 * Real.pi * (‖leadB_f c z‖ + 6 * Real.pi * |ξ| * leadB_B z.im) * |ξ| := h
    _ = 2 * Real.pi * |ξ| * (‖leadB_f c z‖ + 6 * Real.pi * |ξ| * leadB_B z.im) := by ring

def leadB_Good (c : ℕ → ℝ) (ω : ℝ) (r : ℝ) (β : ℂ) : Prop :=
  Tendsto (fun t : ℝ ↦ leadB_F c ((r : ℂ) + (t : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 ((ω : ℂ) * β)) ∧
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ 2 * leadB_f c ((r : ℂ) + (t : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0)

theorem leadB_good_zero {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {κ N : ℝ} (hκ : 0 < κ)
    (hN : N * κ ^ 2 = 4 * Real.pi ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) =
      t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t)) :
    leadB_Good c (leadB_omega c κ) 0 1 := by
  constructor
  · have h := leadB_tendsto_F_axis hc hκ hN hFE
    simpa using h
  · have h := leadB_tendsto_f_axis hc hκ hN hFE
    simpa using h

theorem leadB_good_add_quarter {c : ℕ → ℝ} (hsupp : ∀ m : ℕ, m % 4 ≠ 1 → c m = 0) {ω r : ℝ}
    {β : ℂ} (h : leadB_Good c ω r β) : leadB_Good c ω (r + 1 / 4) (Complex.I * β) := by
  have e : ∀ t : ℝ, (((r + 1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((r : ℂ) + (t : ℂ) * Complex.I) + 1 / 4 := by
    intro t
    push_cast
    ring
  constructor
  · have h1 := h.1.const_mul Complex.I
    have e2 : (ω : ℂ) * (Complex.I * β) = Complex.I * ((ω : ℂ) * β) := by ring
    rw [e2]
    refine h1.congr fun t ↦ ?_
    rw [e t, leadB_F_add_quarter hsupp]
  · have h1 := h.2.const_mul Complex.I
    rw [mul_zero] at h1
    refine h1.congr fun t ↦ ?_
    rw [e t, leadB_f_add_quarter hsupp]
    ring

theorem leadB_good_sub_quarter {c : ℕ → ℝ} (hsupp : ∀ m : ℕ, m % 4 ≠ 1 → c m = 0) {ω r : ℝ}
    {β : ℂ} (h : leadB_Good c ω r β) : leadB_Good c ω (r - 1 / 4) (-Complex.I * β) := by
  have e : ∀ t : ℝ, (((r - 1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((r : ℂ) + (t : ℂ) * Complex.I) - 1 / 4 := by
    intro t
    push_cast
    ring
  constructor
  · have h1 := h.1.const_mul (-Complex.I)
    have e2 : (ω : ℂ) * (-Complex.I * β) = -Complex.I * ((ω : ℂ) * β) := by ring
    rw [e2]
    refine h1.congr fun t ↦ ?_
    rw [e t, leadB_F_sub_quarter hsupp]
  · have h1 := h.2.const_mul (-Complex.I)
    rw [mul_zero] at h1
    refine h1.congr fun t ↦ ?_
    rw [e t, leadB_f_sub_quarter hsupp]
    ring

lemma leadB_B_le_cube {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) : leadB_B τ ≤ 2 / τ ^ 3 := by
  have h := leadB_B_le hτ
  have h1 : 1 / τ ^ 2 ≤ 1 / τ ^ 3 := by
    apply one_div_le_one_div_of_le (by positivity)
    have : τ ^ 3 = τ ^ 2 * τ := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hτ1
  have h2 : 2 / τ ^ 3 = 1 / τ ^ 3 + 1 / τ ^ 3 := by ring
  linarith

lemma leadB_re_vert (r t : ℝ) : ((r : ℂ) + (t : ℂ) * Complex.I).re = r := by simp

lemma leadB_im_vert (r t : ℝ) : ((r : ℂ) + (t : ℂ) * Complex.I).im = t := by simp

lemma leadB_normSq_vert (r t : ℝ) :
    Complex.normSq ((r : ℂ) + (t : ℂ) * Complex.I) = r ^ 2 + t ^ 2 := by
  rw [Complex.normSq_apply, leadB_re_vert, leadB_im_vert]
  ring

theorem leadB_good_parabolic {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {ω r : ℝ} {β : ℂ}
    (h : leadB_Good c ω r β) {α : Type*} {l : Filter α} {ξ τ : α → ℝ}
    (hτpos : ∀ᶠ a in l, 0 < τ a) (hτ : Tendsto τ l (𝓝 0)) {C : ℝ} (hC : 0 ≤ C)
    (hξ : ∀ᶠ a in l, |ξ a| ≤ C * τ a ^ 2) :
    Tendsto (fun a ↦ leadB_F c (((r + ξ a : ℝ) : ℂ) + (τ a : ℂ) * Complex.I)) l
        (𝓝 ((ω : ℂ) * β)) ∧
      Tendsto (fun a ↦ (τ a : ℂ) ^ 2 * leadB_f c (((r + ξ a : ℝ) : ℂ) + (τ a : ℂ) * Complex.I)) l
        (𝓝 0) := by
  have hpi := Real.pi_pos
  have hτ' : Tendsto τ l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hτ, hτpos⟩
  have h1 : Tendsto (fun a ↦ leadB_F c ((r : ℂ) + (τ a : ℂ) * Complex.I)) l (𝓝 ((ω : ℂ) * β)) :=
    h.1.comp hτ'
  have h2 : Tendsto (fun a ↦ (τ a : ℂ) ^ 2 * leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I)) l
      (𝓝 0) := h.2.comp hτ'
  have h2n : Tendsto (fun a ↦ ‖(τ a : ℂ) ^ 2 * leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I)‖) l
      (𝓝 0) := by
    have := h2.norm
    rwa [norm_zero] at this
  have hτ1 : ∀ᶠ a in l, τ a ≤ 1 := hτ.eventually (eventually_le_nhds zero_lt_one)
  have e : ∀ a, (((r + ξ a : ℝ) : ℂ) + (τ a : ℂ) * Complex.I) =
      ((r : ℂ) + (τ a : ℂ) * Complex.I) + ((ξ a : ℝ) : ℂ) := by
    intro a
    push_cast
    ring
  constructor
  ·
    have hD : Tendsto (fun a ↦ leadB_F c (((r + ξ a : ℝ) : ℂ) + (τ a : ℂ) * Complex.I) -
        leadB_F c ((r : ℂ) + (τ a : ℂ) * Complex.I)) l (𝓝 0) := by
      have hg : Tendsto (fun a ↦ 2 * Real.pi * C *
          ‖(τ a : ℂ) ^ 2 * leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I)‖ +
            24 * Real.pi ^ 2 * C ^ 2 * τ a) l (𝓝 0) := by
        have := (h2n.const_mul (2 * Real.pi * C)).add (hτ.const_mul (24 * Real.pi ^ 2 * C ^ 2))
        simpa using this
      refine squeeze_zero_norm' ?_ hg
      filter_upwards [hτpos, hτ1, hξ] with a ha0 ha1 haξ
      have him : 0 < ((r : ℂ) + (τ a : ℂ) * Complex.I).im := by rw [leadB_im_vert]; exact ha0
      have hh := leadB_F_horizontal hc him (ξ a)
      rw [leadB_im_vert] at hh
      rw [e a]
      have hB := leadB_B_le_cube ha0 ha1
      have hB0 := leadB_B_nonneg (τ a)
      have hf0 := norm_nonneg (leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I))
      have hnorm : ‖(τ a : ℂ) ^ 2 * leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I)‖ =
          τ a ^ 2 * ‖leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I)‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hnorm]
      have hξ0 := abs_nonneg (ξ a)
      have hτ2 : 0 ≤ τ a ^ 2 := by positivity
      have k1 : |ξ a| * leadB_B (τ a) ≤ C * τ a ^ 2 * (2 / τ a ^ 3) :=
        mul_le_mul haξ hB hB0 (by positivity)
      have k2 : C * τ a ^ 2 * (2 / τ a ^ 3) = 2 * C / τ a := by
        field_simp
      have k3 : |ξ a| * (|ξ a| * leadB_B (τ a)) ≤ C * τ a ^ 2 * (2 * C / τ a) := by
        rw [← k2]
        exact mul_le_mul haξ k1 (by positivity) (by positivity)
      have k4 : C * τ a ^ 2 * (2 * C / τ a) = 2 * C ^ 2 * τ a := by
        field_simp
      have k5 : |ξ a| * ‖leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I)‖ ≤
          C * τ a ^ 2 * ‖leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_right haξ hf0
      calc ‖leadB_F c ((r : ℂ) + (τ a : ℂ) * Complex.I + ((ξ a : ℝ) : ℂ)) -
            leadB_F c ((r : ℂ) + (τ a : ℂ) * Complex.I)‖
          ≤ 2 * Real.pi * |ξ a| * (‖leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I)‖ +
              6 * Real.pi * |ξ a| * leadB_B (τ a)) := hh
        _ = 2 * Real.pi * (|ξ a| * ‖leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I)‖) +
              12 * Real.pi ^ 2 * (|ξ a| * (|ξ a| * leadB_B (τ a))) := by ring
        _ ≤ 2 * Real.pi * (C * τ a ^ 2 * ‖leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I)‖) +
              12 * Real.pi ^ 2 * (C * τ a ^ 2 * (2 * C / τ a)) := by
            have := mul_le_mul_of_nonneg_left k5 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
            have := mul_le_mul_of_nonneg_left k3 (by positivity : (0 : ℝ) ≤ 12 * Real.pi ^ 2)
            linarith
        _ = 2 * Real.pi * C * (τ a ^ 2 * ‖leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I)‖) +
              24 * Real.pi ^ 2 * C ^ 2 * τ a := by
            rw [k4]
            ring
    have := hD.add h1
    rw [zero_add] at this
    refine this.congr fun a ↦ ?_
    ring
  ·
    have hD : Tendsto (fun a ↦ (τ a : ℂ) ^ 2 *
        (leadB_f c (((r + ξ a : ℝ) : ℂ) + (τ a : ℂ) * Complex.I) -
          leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I))) l (𝓝 0) := by
      have hg : Tendsto (fun a ↦ 12 * Real.pi * C * τ a) l (𝓝 0) := by
        have := hτ.const_mul (12 * Real.pi * C)
        simpa using this
      refine squeeze_zero_norm' ?_ hg
      filter_upwards [hτpos, hτ1, hξ] with a ha0 ha1 haξ
      have him : 0 < ((r : ℂ) + (τ a : ℂ) * Complex.I).im := by rw [leadB_im_vert]; exact ha0
      have hh := leadB_f_horizontal hc him (ξ a)
      rw [leadB_im_vert] at hh
      rw [e a, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hB := leadB_B_le_cube ha0 ha1
      have hB0 := leadB_B_nonneg (τ a)
      have hτ2 : 0 ≤ τ a ^ 2 := by positivity
      have k1 : |ξ a| * leadB_B (τ a) ≤ C * τ a ^ 2 * (2 / τ a ^ 3) :=
        mul_le_mul haξ hB hB0 (by positivity)
      have k2 : C * τ a ^ 2 * (2 / τ a ^ 3) = 2 * C / τ a := by
        field_simp
      have k6 : τ a ^ 2 * (2 * C / τ a) = 2 * C * τ a := by
        field_simp
      calc τ a ^ 2 * ‖leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I + ((ξ a : ℝ) : ℂ)) -
            leadB_f c ((r : ℂ) + (τ a : ℂ) * Complex.I)‖
          ≤ τ a ^ 2 * (6 * Real.pi * |ξ a| * leadB_B (τ a)) :=
            mul_le_mul_of_nonneg_left hh hτ2
        _ = 6 * Real.pi * (τ a ^ 2 * (|ξ a| * leadB_B (τ a))) := by ring
        _ ≤ 6 * Real.pi * (τ a ^ 2 * (2 * C / τ a)) := by
            rw [← k2]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 hτ2) (by positivity)
        _ = 12 * Real.pi * C * τ a := by
            rw [k6]
            ring
    have := hD.add h2
    rw [zero_add] at this
    refine this.congr fun a ↦ ?_
    ring

noncomputable def leadB_tau (N r t : ℝ) : ℝ := t / (N * (r ^ 2 + t ^ 2))

noncomputable def leadB_xi (N r t : ℝ) : ℝ := t ^ 2 / (N * r * (r ^ 2 + t ^ 2))

lemma leadB_S_re (N : ℝ) (z : ℂ) : (leadB_S N z).re = -z.re / (N * Complex.normSq z) := by
  rw [leadB_S_eq, Complex.re_ofReal_mul, Complex.inv_re]
  ring

lemma leadB_sq_add_sq_pos {r : ℝ} (hr : r ≠ 0) (t : ℝ) : 0 < r ^ 2 + t ^ 2 := by
  have h1 : 0 < r ^ 2 := lt_of_le_of_ne (sq_nonneg r) (pow_ne_zero 2 hr).symm
  have h2 := sq_nonneg t
  linarith

lemma leadB_S_vertical {N r : ℝ} (hN : N ≠ 0) (hr : r ≠ 0) (t : ℝ) :
    leadB_S N ((r : ℂ) + (t : ℂ) * Complex.I) =
      ((-1 / (N * r) + leadB_xi N r t : ℝ) : ℂ) + (leadB_tau N r t : ℂ) * Complex.I := by
  have hD := leadB_sq_add_sq_pos hr t
  apply Complex.ext
  · rw [leadB_S_re, leadB_re_vert, leadB_normSq_vert, leadB_re_vert]
    unfold leadB_xi
    field_simp
    ring
  · rw [leadB_S_im, leadB_im_vert, leadB_normSq_vert, leadB_im_vert]
    rfl

lemma leadB_tau_pos {N r : ℝ} (hN : 0 < N) (hr : r ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < leadB_tau N r t := by
  have hD := leadB_sq_add_sq_pos hr t
  unfold leadB_tau
  positivity

lemma leadB_tendsto_tau {N r : ℝ} (hN : N ≠ 0) (hr : r ≠ 0) :
    Tendsto (leadB_tau N r) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (leadB_tau N r) 0 := by
    unfold leadB_tau
    refine ContinuousAt.div continuousAt_id (by fun_prop) ?_
    have := leadB_sq_add_sq_pos hr 0
    exact mul_ne_zero hN this.ne'
  have h := hc.tendsto
  have e : leadB_tau N r 0 = 0 := by
    unfold leadB_tau
    rw [zero_div]
  rw [e] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma leadB_xi_le {N r : ℝ} (hN : 0 < N) (hr : r ≠ 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |leadB_xi N r t| ≤ N * (r ^ 2 + 1) / |r| * leadB_tau N r t ^ 2 := by
  have hD := leadB_sq_add_sq_pos hr t
  have hr' : 0 < |r| := abs_pos.mpr hr
  have e : |leadB_xi N r t| = N * (r ^ 2 + t ^ 2) / |r| * leadB_tau N r t ^ 2 := by
    unfold leadB_xi leadB_tau
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hN, abs_of_pos hD, abs_of_nonneg (sq_nonneg t)]
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply div_le_div_of_nonneg_right _ hr'.le
  apply mul_le_mul_of_nonneg_left _ hN.le
  nlinarith

theorem leadB_good_inv {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {κ N : ℝ} (hκ : 0 < κ)
    (hN : N * κ ^ 2 = 4 * Real.pi ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) =
      t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t)) {r : ℝ} (hr : r ≠ 0) {β' : ℂ}
    (h : leadB_Good c (leadB_omega c κ) (-1 / (N * r)) β') :
    leadB_Good c (leadB_omega c κ) r (1 - β') := by
  have hNpos := leadB_N_pos hκ hN
  have hN0 : N ≠ 0 := hNpos.ne'
  have hr' : 0 < |r| := abs_pos.mpr hr
  have hpar := leadB_good_parabolic hc h (l := 𝓝[>] 0) (ξ := leadB_xi N r) (τ := leadB_tau N r)
    (C := N * (r ^ 2 + 1) / |r|)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact leadB_tau_pos hNpos hr ht)
    (leadB_tendsto_tau hN0 hr) (by positivity)
    (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)]
        with t ht ht1
      exact leadB_xi_le hNpos hr ht ht1)
  constructor
  ·
    have h1 := (tendsto_const_nhds (x := ((leadB_omega c κ : ℝ) : ℂ))).sub hpar.1
    have e2 : ((leadB_omega c κ : ℝ) : ℂ) - ((leadB_omega c κ : ℝ) : ℂ) * β' =
        ((leadB_omega c κ : ℝ) : ℂ) * (1 - β') := by ring
    rw [e2] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have him : 0 < ((r : ℂ) + (t : ℂ) * Complex.I).im := by rw [leadB_im_vert]; exact ht'
    have hF := leadB_fricke_F hc hκ hN hFE him
    rw [leadB_S_vertical hN0 hr t] at hF
    rw [← hF]
    ring
  ·
    have hK : Tendsto (fun t : ℝ ↦ -(N : ℂ) * ((N * (r ^ 2 + t ^ 2) : ℝ) : ℂ) ^ 2 *
        leadB_S N ((r : ℂ) + (t : ℂ) * Complex.I) ^ 2) (𝓝[>] 0)
        (𝓝 (-(N : ℂ) * ((N * (r ^ 2 + (0 : ℝ) ^ 2) : ℝ) : ℂ) ^ 2 *
          leadB_S N ((r : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) ^ 2)) := by
      have hne : (r : ℂ) + ((0 : ℝ) : ℂ) * Complex.I ≠ 0 := by
        simpa using hr
      have hS : ContinuousAt (fun t : ℝ ↦ leadB_S N ((r : ℂ) + (t : ℂ) * Complex.I)) 0 :=
        ContinuousAt.comp (f := fun t : ℝ ↦ (r : ℂ) + (t : ℂ) * Complex.I) (g := leadB_S N)
          (leadB_hasDerivAt_S N hne).continuousAt (by fun_prop)
      have hcont : ContinuousAt (fun t : ℝ ↦ -(N : ℂ) * ((N * (r ^ 2 + t ^ 2) : ℝ) : ℂ) ^ 2 *
          leadB_S N ((r : ℂ) + (t : ℂ) * Complex.I) ^ 2) 0 :=
        ContinuousAt.mul (by fun_prop) (hS.pow 2)
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h1 := hK.mul hpar.2
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hD := leadB_sq_add_sq_pos hr t
    have him : 0 < ((r : ℂ) + (t : ℂ) * Complex.I).im := by rw [leadB_im_vert]; exact ht'
    have hz0 : (r : ℂ) + (t : ℂ) * Complex.I ≠ 0 := leadB_ne_zero_of_im_pos him
    have him2 := leadB_S_im_pos hNpos him
    have hf := leadB_fricke_f hc hκ hN hFE him2
    rw [leadB_S_S hN0 hz0] at hf
    rw [← leadB_S_vertical hN0 hr t, hf]
    have hτ : (t : ℂ) ^ 2 = ((N * (r ^ 2 + t ^ 2) : ℝ) : ℂ) ^ 2 * (leadB_tau N r t : ℂ) ^ 2 := by
      rw [← mul_pow, ← Complex.ofReal_mul]
      congr 2
      unfold leadB_tau
      field_simp
    rw [hτ]
    ring

def leadB_cls (a b : ZMod 8) : ZMod 4 × ZMod 4 :=
  if b.val % 2 = 1 then
    (if a.val % 4 = 0 then (1, 1)
     else if a.val % 4 = 2 then (3, 3)
     else if a.val % 4 = b.val % 4 then (1, 3) else (3, 1))
  else if b.val % 4 = 2 then
    (if a.val % 4 = (b.val / 2) % 4 then (2, 0) else (0, 2))
  else if b.val = 4 then (2, 2) else (0, 0)

lemma leadB_cls_add : ∀ a b : ZMod 8, (b.val % 2 = 0 → a.val % 2 = 1) →
    leadB_cls (a + b) b = ((leadB_cls a b).2, -(leadB_cls a b).1) := by
  decide

lemma leadB_cls_sub : ∀ a b : ZMod 8, (b.val % 2 = 0 → a.val % 2 = 1) →
    leadB_cls (a - b) b = (-(leadB_cls a b).2, (leadB_cls a b).1) := by
  decide

lemma leadB_cls_inv_odd_pos : ∀ a b : ZMod 8, b.val % 2 = 1 →
    leadB_cls a b = (1 - (leadB_cls (-b) (2 * a)).1, 1 - (leadB_cls (-b) (2 * a)).2) := by
  decide

lemma leadB_cls_inv_odd_neg : ∀ a b : ZMod 8, b.val % 2 = 1 →
    leadB_cls a b = (1 - (leadB_cls b (-2 * a)).1, 1 - (leadB_cls b (-2 * a)).2) := by
  decide

lemma leadB_cls_inv_even_pos : ∀ a h : ZMod 8, a.val % 2 = 1 →
    leadB_cls a (2 * h) = (1 - (leadB_cls (-h) a).1, 1 - (leadB_cls (-h) a).2) := by
  decide

lemma leadB_cls_inv_even_neg : ∀ a h : ZMod 8, a.val % 2 = 1 →
    leadB_cls a (2 * h) = (1 - (leadB_cls h (-a)).1, 1 - (leadB_cls h (-a)).2) := by
  decide

lemma leadB_cls_zero : leadB_cls 0 1 = (1, 1) := by decide

def leadB_T (x y u v : ℤ) : Prop :=
  leadB_cls (x : ZMod 8) (y : ZMod 8) = (((u + v : ℤ) : ZMod 4), ((u - v : ℤ) : ZMod 4))

lemma leadB_val_mod_two (x : ℤ) : ((x : ZMod 8)).val % 2 = 1 ↔ x % 2 = 1 := by
  have h := ZMod.val_intCast (n := 8) x
  push_cast at h
  omega

lemma leadB_val_mod_two' (x : ℤ) : ((x : ZMod 8)).val % 2 = 0 ↔ x % 2 = 0 := by
  have h := ZMod.val_intCast (n := 8) x
  push_cast at h
  omega

lemma leadB_T_zero : leadB_T 0 1 1 0 := by
  unfold leadB_T
  rw [Int.cast_zero, Int.cast_one, leadB_cls_zero]
  rfl

lemma leadB_T_add {x y u v : ℤ} (hp : y % 2 = 0 → x % 2 = 1) (h : leadB_T x y u v) :
    leadB_T (x + y) y (-v) u := by
  unfold leadB_T at *
  have hpar : ((y : ZMod 8)).val % 2 = 0 → ((x : ZMod 8)).val % 2 = 1 :=
    fun h0 ↦ (leadB_val_mod_two x).mpr (hp ((leadB_val_mod_two' y).mp h0))
  rw [Int.cast_add, leadB_cls_add _ _ hpar, h]
  refine Prod.ext ?_ ?_
  · show ((u - v : ℤ) : ZMod 4) = ((-v + u : ℤ) : ZMod 4)
    congr 1
    ring
  · show -((u + v : ℤ) : ZMod 4) = ((-v - u : ℤ) : ZMod 4)
    push_cast
    ring

lemma leadB_T_sub {x y u v : ℤ} (hp : y % 2 = 0 → x % 2 = 1) (h : leadB_T x y u v) :
    leadB_T (x - y) y v (-u) := by
  unfold leadB_T at *
  have hpar : ((y : ZMod 8)).val % 2 = 0 → ((x : ZMod 8)).val % 2 = 1 :=
    fun h0 ↦ (leadB_val_mod_two x).mpr (hp ((leadB_val_mod_two' y).mp h0))
  rw [Int.cast_sub, leadB_cls_sub _ _ hpar, h]
  refine Prod.ext ?_ ?_
  · show -((u - v : ℤ) : ZMod 4) = ((v + -u : ℤ) : ZMod 4)
    push_cast
    ring
  · show ((u + v : ℤ) : ZMod 4) = ((v - -u : ℤ) : ZMod 4)
    congr 1
    ring

lemma leadB_T_inv_odd_pos {x y u v : ℤ} (hy : y % 2 = 1) (h : leadB_T (-y) (2 * x) u v) :
    leadB_T x y (1 - u) (-v) := by
  unfold leadB_T at *
  rw [Int.cast_neg, Int.cast_mul] at h
  rw [leadB_cls_inv_odd_pos _ _ ((leadB_val_mod_two y).mpr hy)]
  have e : ((2 : ℤ) : ZMod 8) = 2 := rfl
  rw [e] at h
  rw [h]
  refine Prod.ext ?_ ?_
  · show 1 - ((u + v : ℤ) : ZMod 4) = ((1 - u + -v : ℤ) : ZMod 4)
    push_cast
    ring
  · show 1 - ((u - v : ℤ) : ZMod 4) = ((1 - u - -v : ℤ) : ZMod 4)
    push_cast
    ring

lemma leadB_T_inv_odd_neg {x y u v : ℤ} (hy : y % 2 = 1) (h : leadB_T y (-2 * x) u v) :
    leadB_T x y (1 - u) (-v) := by
  unfold leadB_T at *
  rw [Int.cast_mul] at h
  rw [leadB_cls_inv_odd_neg _ _ ((leadB_val_mod_two y).mpr hy)]
  have e : ((-2 : ℤ) : ZMod 8) = -2 := rfl
  rw [e] at h
  rw [h]
  refine Prod.ext ?_ ?_
  · show 1 - ((u + v : ℤ) : ZMod 4) = ((1 - u + -v : ℤ) : ZMod 4)
    push_cast
    ring
  · show 1 - ((u - v : ℤ) : ZMod 4) = ((1 - u - -v : ℤ) : ZMod 4)
    push_cast
    ring

lemma leadB_cast_even {y : ℤ} (hy : y % 2 = 0) : (y : ZMod 8) = 2 * ((y / 2 : ℤ) : ZMod 8) := by
  have e : y = 2 * (y / 2) := by omega
  conv_lhs => rw [e]
  rw [Int.cast_mul]
  rfl

lemma leadB_T_inv_even_pos {x y u v : ℤ} (hy : y % 2 = 0) (hx : x % 2 = 1)
    (h : leadB_T (-(y / 2)) x u v) : leadB_T x y (1 - u) (-v) := by
  unfold leadB_T at *
  rw [Int.cast_neg] at h
  rw [leadB_cast_even hy, leadB_cls_inv_even_pos _ _ ((leadB_val_mod_two x).mpr hx), h]
  refine Prod.ext ?_ ?_
  · show 1 - ((u + v : ℤ) : ZMod 4) = ((1 - u + -v : ℤ) : ZMod 4)
    push_cast
    ring
  · show 1 - ((u - v : ℤ) : ZMod 4) = ((1 - u - -v : ℤ) : ZMod 4)
    push_cast
    ring

lemma leadB_T_inv_even_neg {x y u v : ℤ} (hy : y % 2 = 0) (hx : x % 2 = 1)
    (h : leadB_T (y / 2) (-x) u v) : leadB_T x y (1 - u) (-v) := by
  unfold leadB_T at *
  rw [Int.cast_neg] at h
  rw [leadB_cast_even hy, leadB_cls_inv_even_neg _ _ ((leadB_val_mod_two x).mpr hx), h]
  refine Prod.ext ?_ ?_
  · show 1 - ((u + v : ℤ) : ZMod 4) = ((1 - u + -v : ℤ) : ZMod 4)
    push_cast
    ring
  · show 1 - ((u - v : ℤ) : ZMod 4) = ((1 - u - -v : ℤ) : ZMod 4)
    push_cast
    ring

lemma leadB_odd_of_coprime_even {x y : ℤ} (h : IsCoprime x y) (hy : y % 2 = 0) : x % 2 = 1 := by
  by_contra hx
  have hx0 : x % 2 = 0 := by omega
  have hu : IsUnit (2 : ℤ) :=
    h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hx0) (Int.dvd_of_emod_eq_zero hy)
  rcases Int.isUnit_iff.mp hu with h2 | h2 <;> omega

lemma leadB_coprime_two_of_odd {y : ℤ} (hy : y % 2 = 1) : IsCoprime y 2 :=
  ⟨1, -(y / 2), by omega⟩

theorem leadB_pair_induction (Q : ℤ → ℤ → Prop) (h0 : Q 0 1)
    (hadd : ∀ x y : ℤ, 0 < y → IsCoprime x y → Q x y → Q (x + y) y)
    (hsub : ∀ x y : ℤ, 0 < y → IsCoprime x y → Q x y → Q (x - y) y)
    (h1 : ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → y % 2 = 1 → Q (-y) (2 * x) → Q x y)
    (h2 : ∀ x y : ℤ, x < 0 → 0 < y → IsCoprime x y → y % 2 = 1 → Q y (-2 * x) → Q x y)
    (h3 : ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → y % 2 = 0 → Q (-(y / 2)) x → Q x y)
    (h4 : ∀ x y : ℤ, x < 0 → 0 < y → IsCoprime x y → y % 2 = 0 → Q (y / 2) (-x) → Q x y) :
    ∀ y : ℤ, 0 < y → ∀ x : ℤ, IsCoprime x y → Q x y := by
  have htrans : ∀ y : ℤ, 0 < y → ∀ k : ℤ, ∀ x : ℤ, IsCoprime x y → Q x y → Q (x + k * y) y := by
    intro y hy k
    induction k using Int.induction_on with
    | zero =>
      intro x _ h
      simpa using h
    | succ k ih =>
      intro x hx h
      have h' := hadd _ y hy (hx.add_mul_right_left k) (ih x hx h)
      have e : x + ((k : ℤ) + 1) * y = x + k * y + y := by ring
      rw [e]
      exact h'
    | pred k ih =>
      intro x hx h
      have h' := hsub _ y hy (hx.add_mul_right_left (-(k : ℤ))) (ih x hx h)
      have e : x + (-(k : ℤ) - 1) * y = x + -(k : ℤ) * y - y := by ring
      rw [e]
      exact h'
  have main : ∀ n : ℕ, ∀ y : ℤ, 0 < y → y ≤ n → ∀ x : ℤ, IsCoprime x y → Q x y := by
    intro n
    induction n with
    | zero =>
      intro y hy hyn
      rw [Nat.cast_zero] at hyn
      omega
    | succ n ih =>
      intro y hy hyn x hx
      rw [Nat.cast_succ] at hyn
      by_cases hy1 : y = 1
      · subst hy1
        have h := htrans 1 one_pos x 0 isCoprime_one_right h0
        simpa using h
      · have hy2 : 2 ≤ y := by omega
        obtain ⟨k, x0, hx0, hlo, hhi⟩ :
            ∃ k x0 : ℤ, x = x0 + k * y ∧ -y ≤ 2 * x0 ∧ 2 * x0 < y := by
          refine ⟨(2 * x + y) / (2 * y), x - (2 * x + y) / (2 * y) * y, by ring, ?_, ?_⟩
          · have h := Int.ediv_mul_le (2 * x + y) (b := 2 * y) (by omega)
            linarith
          · have h := Int.lt_ediv_add_one_mul_self (2 * x + y) (b := 2 * y) (by omega)
            linarith
        have hx0c : IsCoprime x0 y := by
          rw [hx0] at hx
          exact IsCoprime.add_mul_right_left_iff.mp hx
        suffices h : Q x0 y by
          rw [hx0]
          exact htrans y hy k x0 hx0c h
        have hx0ne : x0 ≠ 0 := by
          rintro rfl
          have hu : IsUnit y := isCoprime_zero_left.mp hx0c
          rcases Int.isUnit_iff.mp hu with h | h <;> omega
        rcases Int.emod_two_eq_zero_or_one y with hpar | hpar
        ·
          have hy' : y = 2 * (y / 2) := by omega
          have hc2 : IsCoprime (y / 2) x0 := by
            rw [hy'] at hx0c
            exact hx0c.of_mul_right_right.symm
          rcases lt_or_gt_of_ne hx0ne with hneg | hpos
          · exact h4 x0 y hneg hy hx0c hpar
              (ih (-x0) (by omega) (by omega) (y / 2) hc2.neg_right)
          · exact h3 x0 y hpos hy hx0c hpar
              (ih x0 hpos (by omega) (-(y / 2)) hc2.neg_left)
        ·
          have hc2 : IsCoprime y (2 * x0) :=
            (leadB_coprime_two_of_odd hpar).mul_right hx0c.symm
          rcases lt_or_gt_of_ne hx0ne with hneg | hpos
          · have e : -2 * x0 = -(2 * x0) := by ring
            exact h2 x0 y hneg hy hx0c hpar
              (ih (-2 * x0) (by omega) (by omega) y (by rw [e]; exact hc2.neg_right))
          · exact h1 x0 y hpos hy hx0c hpar
              (ih (2 * x0) (by omega) (by omega) (-y) hc2.neg_left)
  intro y hy x hx
  exact main y.toNat y hy (by omega) x hx

lemma leadB_good_inv_pair {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m) {κ : ℝ} (hκ : 0 < κ)
    (hN : (32 : ℝ) * κ ^ 2 = 4 * Real.pi ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) =
      t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t))
    {x y X Y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hY : Y ≠ 0) (hrel : 2 * x * X = -(y * Y)) {u v : ℤ}
    (hG : leadB_Good c (leadB_omega c κ) ((X : ℝ) / Y / 4) ((u : ℂ) + (v : ℂ) * Complex.I)) :
    leadB_Good c (leadB_omega c κ) ((x : ℝ) / y / 4)
      (((1 - u : ℤ) : ℂ) + ((-v : ℤ) : ℂ) * Complex.I) := by
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  have hY' : (Y : ℝ) ≠ 0 := by exact_mod_cast hY
  have hrel' : 2 * (x : ℝ) * X = -(y * Y) := by exact_mod_cast hrel
  have hr : (x : ℝ) / y / 4 ≠ 0 := by positivity
  have hr' : (X : ℝ) / Y / 4 = -1 / (32 * ((x : ℝ) / y / 4)) := by
    field_simp
    linear_combination 16 * hrel'
  rw [hr'] at hG
  have h := leadB_good_inv hc hκ hN hFE hr hG
  have e : (((1 - u : ℤ) : ℂ) + ((-v : ℤ) : ℂ) * Complex.I) =
      1 - ((u : ℂ) + (v : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [e]
  exact h

theorem leadB_cusps {c : ℕ → ℝ} (hc : ∀ m : ℕ, |c m| ≤ 3 * m)
    (hsupp : ∀ m : ℕ, m % 4 ≠ 1 → c m = 0) {κ : ℝ} (hκ : 0 < κ)
    (hN : (32 : ℝ) * κ ^ 2 = 4 * Real.pi ^ 2)
    (hFE : ∀ t : ℝ, 0 < t → (∑' m : ℕ, c m * Real.exp (-κ * m / t)) =
      t ^ 2 * ∑' m : ℕ, c m * Real.exp (-κ * m * t)) :
    ∀ y : ℤ, 0 < y → ∀ x : ℤ, IsCoprime x y → ∃ u v : ℤ,
      leadB_Good c (leadB_omega c κ) ((x : ℝ) / y / 4) ((u : ℂ) + (v : ℂ) * Complex.I) ∧
        leadB_T x y u v := by
  apply leadB_pair_induction
  ·
    refine ⟨1, 0, ?_, leadB_T_zero⟩
    have e1 : (((0 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) / 4) = 0 := by simp
    have e2 : (((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) = 1 := by simp
    rw [e1, e2]
    exact leadB_good_zero hc hκ hN hFE
  ·
    rintro x y hy hxy ⟨u, v, hG, hT⟩
    refine ⟨-v, u, ?_, leadB_T_add (leadB_odd_of_coprime_even hxy) hT⟩
    have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
    have e1 : (((x + y : ℤ) : ℝ) / (y : ℝ) / 4) = (x : ℝ) / (y : ℝ) / 4 + 1 / 4 := by
      push_cast
      field_simp
    have e2 : (((-v : ℤ) : ℂ) + (u : ℂ) * Complex.I) =
        Complex.I * ((u : ℂ) + (v : ℂ) * Complex.I) := by
      push_cast
      linear_combination (-(v : ℂ)) * Complex.I_mul_I
    rw [e1, e2]
    exact leadB_good_add_quarter hsupp hG
  ·
    rintro x y hy hxy ⟨u, v, hG, hT⟩
    refine ⟨v, -u, ?_, leadB_T_sub (leadB_odd_of_coprime_even hxy) hT⟩
    have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
    have e1 : (((x - y : ℤ) : ℝ) / (y : ℝ) / 4) = (x : ℝ) / (y : ℝ) / 4 - 1 / 4 := by
      push_cast
      field_simp
    have e2 : (((v : ℤ) : ℂ) + ((-u : ℤ) : ℂ) * Complex.I) =
        -Complex.I * ((u : ℂ) + (v : ℂ) * Complex.I) := by
      push_cast
      linear_combination (v : ℂ) * Complex.I_mul_I
    rw [e1, e2]
    exact leadB_good_sub_quarter hsupp hG
  ·
    rintro x y hx hy hxy hpar ⟨u, v, hG, hT⟩
    exact ⟨1 - u, -v, leadB_good_inv_pair hc hκ hN hFE hx.ne' hy.ne' (by omega) (by ring) hG,
      leadB_T_inv_odd_pos hpar hT⟩
  ·
    rintro x y hx hy hxy hpar ⟨u, v, hG, hT⟩
    exact ⟨1 - u, -v, leadB_good_inv_pair hc hκ hN hFE hx.ne hy.ne' (by omega) (by ring) hG,
      leadB_T_inv_odd_neg hpar hT⟩
  ·
    rintro x y hx hy hxy hpar ⟨u, v, hG, hT⟩
    have hy2 : y = 2 * (y / 2) := by omega
    refine ⟨1 - u, -v, leadB_good_inv_pair hc hκ hN hFE hx.ne' hy.ne' hx.ne' ?_ hG,
      leadB_T_inv_even_pos hpar (leadB_odd_of_coprime_even hxy hpar) hT⟩
    conv_rhs => rw [hy2]
    ring
  ·
    rintro x y hx hy hxy hpar ⟨u, v, hG, hT⟩
    have hy2 : y = 2 * (y / 2) := by omega
    refine ⟨1 - u, -v, leadB_good_inv_pair hc hκ hN hFE hx.ne hy.ne' (by omega) ?_ hG,
      leadB_T_inv_even_neg hpar (leadB_odd_of_coprime_even hxy hpar) hT⟩
    conv_rhs => rw [hy2]
    ring

noncomputable def leadB_c (m : ℕ) : ℝ := (OMACM8.cmTw m : ℝ)

lemma leadB_c_bound (m : ℕ) : |leadB_c m| ≤ 3 * m := OMACM8.cm8NumB_abs_coeff_le m

lemma leadB_c_supp (m : ℕ) (hm : m % 4 ≠ 1) : leadB_c m = 0 := by
  unfold leadB_c
  rw [OMACM8.cm8NumB_cmTw_eq_zero hm, Int.cast_zero]

lemma leadB_kappa_pos : 0 < Real.pi / Real.sqrt 8 := by
  have h := Real.pi_pos
  have h8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  positivity

lemma leadB_kappa_sq : (32 : ℝ) * (Real.pi / Real.sqrt 8) ^ 2 = 4 * Real.pi ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  ring

lemma leadB_c_FE : ∀ t : ℝ, 0 < t →
    (∑' m : ℕ, leadB_c m * Real.exp (-(Real.pi / Real.sqrt 8) * m / t)) =
      t ^ 2 * ∑' m : ℕ, leadB_c m * Real.exp (-(Real.pi / Real.sqrt 8) * m * t) :=
  fun _ ht ↦ OMACM8.thetaTw_functional_equation ht

noncomputable def leadB_omega0 : ℝ := leadB_omega leadB_c (Real.pi / Real.sqrt 8)

lemma leadB_omega0_pos : 0 < leadB_omega0 := by
  have h := OMACM8.tsum_cmTw_pos
  show 0 < 2 * ∑' m : ℕ, (OMACM8.cmTw m : ℝ) * Real.exp (-(Real.pi / Real.sqrt 8) * m) / m
  linarith

lemma leadB_good_zero0 : leadB_Good leadB_c leadB_omega0 0 1 :=
  leadB_good_zero leadB_c_bound leadB_kappa_pos leadB_kappa_sq leadB_c_FE

lemma leadB_sum_range_zmod {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p] (f : ZMod p → M) :
    ∑ a ∈ Finset.range p, f (a : ZMod p) = ∑ x : ZMod p, f x := by
  refine Finset.sum_bij (fun a _ ↦ (a : ZMod p)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro a ha b hb h
    rw [Finset.mem_range] at ha hb
    have h1 := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

lemma leadB_qsum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (g : ZMod p → ℂ) (u : ZMod p) :
    ∑ x : ZMod p, ((quadraticChar (ZMod p) x : ℤ) : ℂ) * g (u * x) =
      ((quadraticChar (ZMod p) u : ℤ) : ℂ) *
        ∑ x : ZMod p, ((quadraticChar (ZMod p) x : ℤ) : ℂ) * g x := by
  by_cases hu : u = 0
  · subst hu
    simp only [zero_mul, quadraticChar_zero, Int.cast_zero]
    rw [← Finset.sum_mul, ← Int.cast_sum,
      quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)]
    simp
  · have hsq : ((quadraticChar (ZMod p) u : ℤ) : ℂ) ^ 2 = 1 := by
      have h := quadraticChar_sq_one hu
      exact_mod_cast h
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ u hu)
      (fun x ↦ ((quadraticChar (ZMod p) x : ℤ) : ℂ) * g x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    show _ = ((quadraticChar (ZMod p) u : ℤ) : ℂ) *
      (((quadraticChar (ZMod p) (u * x) : ℤ) : ℂ) * g (u * x))
    rw [map_mul]
    push_cast
    linear_combination (-(((quadraticChar (ZMod p) x : ℤ) : ℂ)) * g (u * x)) * hsq

lemma leadB_e_one_nat (n : ℕ) : leadB_e 1 (n : ℂ) = 1 := by
  unfold leadB_e
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) * (n : ℂ) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

lemma leadB_e_mod {p : ℕ} (hp : 0 < p) (k : ℕ) :
    leadB_e 1 (((k % p : ℕ) : ℂ) / p) = leadB_e 1 ((k : ℂ) / p) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : (k : ℂ) = ((k % p : ℕ) : ℂ) + (p : ℂ) * ((k / p : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div k p).symm
  have h : (k : ℂ) / p = ((k % p : ℕ) : ℂ) / p + ((k / p : ℕ) : ℂ) := by
    rw [div_add' _ _ _ hp']
    congr 1
    linear_combination h2
  rw [h, leadB_e_add, leadB_e_one_nat, mul_one]

noncomputable def leadB_G (p : ℕ) [Fact p.Prime] : ℂ :=
  ∑ a ∈ Finset.range p, ((legendreSym p a : ℤ) : ℂ) * leadB_e 1 ((a : ℂ) / p)

theorem leadB_gauss {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (m : ℕ) :
    ∑ a ∈ Finset.range p, ((legendreSym p a : ℤ) : ℂ) * leadB_e m ((a : ℂ) / p) =
      ((legendreSym p m : ℤ) : ℂ) * leadB_G p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hg : ∀ k a : ℕ, leadB_e k ((a : ℂ) / p) =
      leadB_e 1 (((((k : ZMod p) * (a : ZMod p)).val : ℕ) : ℂ) / p) := by
    intro k a
    rw [← Nat.cast_mul, ZMod.val_natCast, leadB_e_mod hp]
    unfold leadB_e
    congr 1
    push_cast
    ring
  have hL : ∀ a : ℕ, legendreSym p (a : ℤ) = quadraticChar (ZMod p) (a : ZMod p) := by
    intro a
    unfold legendreSym
    rw [Int.cast_natCast]
  have h1 : ∑ a ∈ Finset.range p, ((legendreSym p a : ℤ) : ℂ) * leadB_e m ((a : ℂ) / p) =
      ∑ a ∈ Finset.range p, ((quadraticChar (ZMod p) (a : ZMod p) : ℤ) : ℂ) *
        leadB_e 1 (((((m : ZMod p) * (a : ZMod p)).val : ℕ) : ℂ) / p) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hL, hg]
  have h2 : leadB_G p = ∑ a ∈ Finset.range p, ((quadraticChar (ZMod p) (a : ZMod p) : ℤ) : ℂ) *
      leadB_e 1 ((((a : ZMod p).val : ℕ) : ℂ) / p) := by
    unfold leadB_G
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hL, hg 1 a, Nat.cast_one, one_mul]
  have h3 := leadB_sum_range_zmod p (fun x : ZMod p ↦ ((quadraticChar (ZMod p) x : ℤ) : ℂ) *
    leadB_e 1 (((((m : ZMod p) * x).val : ℕ) : ℂ) / p))
  have h4 := leadB_sum_range_zmod p (fun x : ZMod p ↦ ((quadraticChar (ZMod p) x : ℤ) : ℂ) *
    leadB_e 1 (((x.val : ℕ) : ℂ) / p))
  have h5 := leadB_qsum p hp2 (fun y : ZMod p ↦ leadB_e 1 (((y.val : ℕ) : ℂ) / p)) (m : ZMod p)
  rw [h1, h2, hL]
  exact (h3.trans h5).trans (congrArg (fun w : ℂ ↦ ((quadraticChar (ZMod p) (m : ZMod p) : ℤ) : ℂ) * w)
    h4.symm)

noncomputable def leadB_tw (p : ℕ) (m : ℕ) : ℝ := ((OMATW.twCoeff 1 (p : ℤ) m : ℤ) : ℝ)

lemma leadB_tw_bound (p : ℕ) (m : ℕ) : |leadB_tw p m| ≤ 3 * m :=
  OMARN.leadN_twCoeff_bound 1 p
    (fun m ↦ by rw [OMATW.tw4A2_baseCoeff_one]; exact OMACM8.abs_cmTw_le m) m

lemma leadB_kappa_p_pos {p : ℕ} (hp : 0 < p) : 0 < Real.pi / (p * Real.sqrt 8) := by
  have h := Real.pi_pos
  have h8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  positivity

lemma leadB_kappa_p_sq {p : ℕ} (hp : 0 < p) :
    (32 * (p : ℝ) ^ 2) * (Real.pi / (p * Real.sqrt 8)) ^ 2 = 4 * Real.pi ^ 2 := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  field_simp
  norm_num

end OMABL
end


/- BSDCuspAction -/
section
namespace BSDCuspAction
noncomputable section
open OMABL Complex Filter
open scoped Topology

def Good (r : ℝ) (z : ℂ) := leadB_Good leadB_c leadB_omega0 r z

theorem unique {r : ℝ} {z w : ℂ} (h : Good r z) (h' : Good r w) : z=w :=
  mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr leadB_omega0_pos.ne') (tendsto_nhds_unique h.1 h'.1)

end
end BSDCuspAction
end


/- BSDReflectedCusps -/
section
namespace BSDReflectedCusps
noncomputable section
open BSDCuspAction OMABL Complex Filter
open scoped Topology ComplexConjugate

private theorem good_exists (r : ℚ) : ∃ u v : ℤ, Good r ((u:ℂ)+(v:ℂ)*I) := by
  let t := 4*r
  have hn : 0 < (t.den:ℤ) := by exact_mod_cast t.den_pos
  have hc : IsCoprime t.num (t.den:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact t.reduced
  obtain ⟨u,v,h,_⟩ := leadB_cusps leadB_c_bound leadB_c_supp leadB_kappa_pos leadB_kappa_sq
    leadB_c_FE t.den hn t.num hc
  refine ⟨u,v,?_⟩
  have ht : ((t.num:ℝ)/t.den)/4=(r:ℝ) := by
    rw [← Rat.cast_def]
    dsimp [t]; push_cast; ring
  simpa only [Good,leadB_omega0,Int.cast_natCast,ht] using h

def reInt (r : ℚ) : ℤ := (good_exists r).choose
def imInt (r : ℚ) : ℤ := (good_exists r).choose_spec.choose
def value (r : ℚ) : ℂ := (reInt r:ℂ)+(imInt r:ℂ)*I

theorem good (r : ℚ) : Good r (value r) := (good_exists r).choose_spec.choose_spec
@[simp] theorem re_value (r : ℚ) : (value r).re=(reInt r:ℝ) := by simp [value]
@[simp] theorem value_zero : value 0=1 := unique (by simpa using good 0 : Good 0 (value 0)) leadB_good_zero0

private theorem periodic_one (r : ℚ) : value (r+1)=value r := by
  have h1 := leadB_good_add_quarter leadB_c_supp (good r)
  have h2 := leadB_good_add_quarter leadB_c_supp h1
  have h3 := leadB_good_add_quarter leadB_c_supp h2
  have h4 := leadB_good_add_quarter leadB_c_supp h3
  have hr : (r:ℝ)+1/4+1/4+1/4+1/4 = ((r+1:ℚ):ℝ) := by push_cast; ring
  rw [hr,show I*(I*(I*(I*value r)))=value r by rw [← mul_assoc,I_mul_I]; ring_nf; simp [I_sq]] at h4
  exact unique (good _) h4

theorem periodic (r : ℚ) (k : ℤ) : value (r+(k:ℚ))=value r := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    simpa only [Int.cast_add,Int.cast_one,add_assoc] using (periodic_one (r+((k:ℤ):ℚ))).trans ih
  | pred k ih =>
    rw [← periodic_one (r+((-(k:ℤ)-1:ℤ):ℚ)),show r+((-(k:ℤ)-1:ℤ):ℚ)+1=r+((-(k:ℤ):ℤ):ℚ) by push_cast; ring,ih]

end
end BSDReflectedCusps
end


/- BSDCuspEvaluator -/
section
namespace BSDCuspEvaluator
open BSDReflectedCusps OMABL Complex

def J : GaussianInt := ⟨0,1⟩
def turn (k : ℤ) : GaussianInt := J^(k%4).toNat

@[simp] theorem coe_J : (J:ℂ)=I := by simp [J,GaussianInt.toComplex_def']
private theorem quarter (r : ℚ) : value (r+1/4)=I*value r := by
  exact BSDCuspAction.unique (good _) (by simpa [BSDCuspAction.Good] using leadB_good_add_quarter leadB_c_supp (good r))

private theorem turn_value (r : ℚ) (k : ℤ) : value (r+(k:ℚ)/4)=(turn k:ℂ)*value r := by
  have split : r+(k:ℚ)/4=(r+((k%4:ℤ):ℚ)/4)+((k/4:ℤ):ℚ) := by
    have h : (k:ℚ)=((k%4:ℤ):ℚ)+4*((k/4:ℤ):ℚ) := by exact_mod_cast (by omega : k=k%4+4*(k/4))
    linear_combination h/4
  rw [split,periodic]; unfold turn
  generalize hh : k%4=d
  have lo : 0≤d := by omega
  have hi : d<4 := by omega
  interval_cases d
  · simp
  · simpa using quarter r
  · rw [show r+(2:ℤ)/4=(r+1/4)+1/4 by norm_num; ring,quarter,quarter]
    simp [← mul_assoc,I_mul_I,I_sq]
  · rw [show r+(3:ℤ)/4=((r+1/4)+1/4)+1/4 by norm_num; ring,quarter,quarter,quarter]
    simp [← mul_assoc,I_mul_I,pow_succ]

private theorem inverse {r s : ℚ} (hr : r≠0) (hs : 32*r*s= -1) : value r=1-value s := by
  have h : -(1:ℝ)/(32*(r:ℝ))=(s:ℝ) := by
    field_simp [show (r:ℝ)≠0 by exact_mod_cast hr]
    have he : 32*(r:ℝ)*(s:ℝ)= -1 := by exact_mod_cast hs
    linear_combination -he
  apply BSDCuspAction.unique (good r)
  apply leadB_good_inv leadB_c_bound leadB_kappa_pos leadB_kappa_sq leadB_c_FE (by exact_mod_cast hr)
  rw [h]; exact good s

private theorem neg_eighth : value (-(1:ℚ)/8)=1-I := by
  have hi := quarter 0
  simp only [zero_add,value_zero,mul_one] at hi
  rw [inverse (s:=1/4) (by norm_num) (by norm_num),hi]

def evaluatePair : ℕ → ℤ → ℕ → GaussianInt
  | 0, _, _ => 0
  | fuel+1, x, n =>
    let k := (2*x+n)/(2*n)
    let b := x-k*n
    turn k * (if b=0 then 1 else if 2*b= -(n:ℤ) then 1-J
      else 1-evaluatePair fuel (if b<0 then n else -(n:ℤ)) (2*b.natAbs))

theorem pair_correct (fuel : ℕ) (x : ℤ) (n : ℕ) (hn : 0<n) (hf : n≤fuel) :
    (evaluatePair fuel x n:ℂ)=value ((x:ℚ)/n/4) := by
  induction fuel generalizing x n with
  | zero => omega
  | succ fuel ih =>
    let k : ℤ := (2*x+n)/(2*n)
    let b : ℤ := x-k*n
    have lo : -(n:ℤ)≤2*b := by
      have H := Int.ediv_mul_le (2*x+n) (b:=2*(n:ℤ)) (by omega)
      dsimp [b,k]; linarith
    have hi : 2*b<(n:ℤ) := by
      have H := Int.lt_ediv_add_one_mul_self (2*x+n) (b:=2*(n:ℤ)) (by omega)
      dsimp [b,k]; linarith
    have hnq : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
    have hb : x=b+k*n := by dsimp [b]; ring
    have hrat : (x:ℚ)/n/4=(b:ℚ)/n/4+(k:ℚ)/4 := by
      rw [show (x:ℚ)=(b:ℚ)+k*n by exact_mod_cast hb]; field_simp
    rw [hrat,turn_value,evaluatePair]
    change (((turn k)*(if b=0 then 1 else if 2*b= -(n:ℤ) then 1-J else
      1-evaluatePair fuel (if b<0 then n else -(n:ℤ)) (2*b.natAbs)):GaussianInt):ℂ)=_
    rw [GaussianInt.toComplex_mul]
    congr 1
    by_cases hb0 : b=0
    · rw [if_pos hb0]; simp [hb0]
    rw [if_neg hb0]
    by_cases ht : 2*b= -(n:ℤ)
    · rw [if_pos ht]
      have hh : (b:ℚ)/n/4= -1/8 := by
        have ht' : 2*(b:ℚ)= -(n:ℚ) := by exact_mod_cast ht
        field_simp; linear_combination 4*ht'
      simp [hh,neg_eighth]
    · rw [if_neg ht]
      have hden : 0<2*b.natAbs := by omega
      have hlt : 2*b.natAbs≤fuel := by omega
      rw [GaussianInt.toComplex_sub,GaussianInt.toComplex_one,ih _ _ hden hlt]
      apply Eq.symm
      apply inverse (by exact div_ne_zero (div_ne_zero (by exact_mod_cast hb0) hnq) (by norm_num))
      split_ifs with hn'
      · have h : ((b.natAbs:ℕ):ℚ)= -(b:ℚ) := by
          have hh := congrArg (Int.cast : ℤ → ℚ) (show (b.natAbs:ℤ)= -b by omega)
          simpa only [Int.cast_natCast,Int.cast_neg] using hh
        push_cast; rw [h]; field_simp [hnq,show (b:ℚ)≠0 by exact_mod_cast hb0]; ring
      · have h : ((b.natAbs:ℕ):ℚ)=(b:ℚ) := by
          have hh := congrArg (Int.cast : ℤ → ℚ) (show (b.natAbs:ℤ)=b by omega)
          simpa only [Int.cast_natCast] using hh
        push_cast; rw [h]; field_simp [hnq,show (b:ℚ)≠0 by exact_mod_cast hb0]; ring

def evaluate (r : ℚ) : GaussianInt := evaluatePair r.den (4*r.num) r.den

theorem correct (r : ℚ) : (evaluate r:ℂ)=value r := by
  rw [evaluate,pair_correct _ _ _ r.den_pos (le_refl _)]
  congr 1
  conv_rhs => rw [← Rat.num_div_den r]
  push_cast; ring

end BSDCuspEvaluator
end


/- BSDCongruentSampling -/
section
namespace BSDRankSampling

open Filter

def congruentCurve (N : ℕ) : WeierstrassCurve.Affine ℚ :=
  ⟨0,0,0, ((-((N:ℤ)^2):ℤ):ℚ), 0⟩

instance (N : ℕ) [NeZero N] : (congruentCurve N).IsElliptic :=
  OMATW.tw4A2_isElliptic _ (neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast NeZero.ne N)))

end BSDRankSampling
end


/- BSDPrimeGauss -/
section
namespace BSDPrimeGauss

open Complex Filter
open scoped Topology

noncomputable def chi (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

noncomputable def gauss (p : ℕ) [Fact p.Prime] := gaussSum (chi p) ZMod.stdAddChar

theorem chi_jacobi (p : ℕ) [Fact p.Prime] (n : ℤ) :
    chi p (n:ZMod p) = (jacobiSym n p : ℂ) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]; rfl

theorem gauss_ne_zero (p : ℕ) [Fact p.Prime] (h : p≠2) : gauss p≠0 := by
  unfold gauss
  apply gaussSum_ne_zero_of_nontrivial _ _ (ZMod.isPrimitive_stdAddChar p)
  · rw [ZMod.card]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  · exact (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α:=ℂ))).mpr
      (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))

end BSDPrimeGauss
end


/- BSDPrimeAbel -/
section
noncomputable section
open OMATW OMACM8 OMARN MeasureTheory Complex Real Filter Set
open scoped Topology

namespace BSDPrimeAbel
open BSDPrimeGauss

def scale (p : ℕ) : ℝ := π/((p:ℝ)*Real.sqrt 8)
def c (p m : ℕ) : ℝ := (twCoeff 1 (p:ℤ) m:ℤ)
def theta (p : ℕ) (t : ℝ) := ∑' m : ℕ, c p m * Real.exp (-scale p*m*t)
def canonical (p : ℕ) (s : ℂ) :=
  mellin (fun t : ℝ ↦ ((theta p t:ℝ):ℂ)) s * (scale p:ℂ)^s * (Complex.Gamma s)⁻¹

theorem even_theta {p : ℕ} (hsq : Squarefree p) (ho : Odd p) (hr : p%8=1 ∨ p%8=3)
    (t : ℝ) (ht : 0<t) :
    (∑' m : ℕ, c p m*Real.exp (-scale p*m/t))=t^2*theta p t := by
  simpa [c,theta,scale,hr] using theta_fe_odd p hsq ho ht

end BSDPrimeAbel
end
end


/- BSDCuspTwist -/
section
namespace BSDCuspTwist
noncomputable section
open OMABL Complex Filter BSDPrimeGauss BSDPrimeAbel
open scoped Topology

def twist (p : ℕ) [Fact p.Prime] (c₀ : ℕ → ℝ) (m : ℕ) : ℝ := (legendreSym p m:ℝ)*c₀ m

theorem birch (p : ℕ) [Fact p.Prime] (hp : p≠2) (c₀ : ℕ → ℝ)
    (hc : ∀ m : ℕ, |c₀ m|≤3*m) {z : ℂ} (hz : 0<z.im) :
    (∑ a : Fin p, (legendreSym p a.val:ℂ)*leadB_F c₀ (z+(a.val:ℂ)/p)) =
      leadB_G p*leadB_F (twist p c₀) z := by
  have ha (a : Fin p) : 0 < (z+(a.val:ℂ)/p).im := by simpa [Complex.div_natCast_im] using hz
  have H := hasSum_sum (s:=Finset.univ) (fun (a : Fin p) _ ↦
    ((leadB_summable_F hc (ha a)).hasSum).mul_left (legendreSym p a.val:ℂ))
  unfold leadB_F
  rw [← H.tsum_eq,← tsum_mul_left]
  apply tsum_congr; intro m
  have hg := leadB_gauss hp m
  rw [← Fin.sum_univ_eq_sum_range] at hg
  calc
    _ = ((c₀ m:ℂ)/m*leadB_e m z)*
        ∑ a : Fin p, (legendreSym p a.val:ℂ)*leadB_e m ((a.val:ℂ)/p) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; rw [leadB_e_add]; ring
    _ = _ := by rw [hg]; unfold twist; push_cast; ring

theorem gauss_nonzero (p : ℕ) [Fact p.Prime] (hp : p≠2) : leadB_G p≠0 := by
  suffices h : leadB_G p=gauss p by rw [h]; exact gauss_ne_zero p hp
  unfold leadB_G gauss gaussSum
  rw [← leadB_sum_range_zmod p]
  apply Finset.sum_congr rfl; intro a _
  rw [show (a:ZMod p)=((a:ℤ):ZMod p) by norm_cast,chi_jacobi,ZMod.stdAddChar_coe,
    jacobiSym.legendreSym.to_jacobiSym]
  unfold leadB_e; push_cast; congr 2; ring

theorem central_eq_omega {N : ℕ} (hsq : Squarefree N) (ho : Odd N) (hr : N%8=1 ∨ N%8=3) :
    canonical N 1=(leadB_omega (leadB_tw N) (scale N):ℂ) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast ho.pos
  have hk : 0<scale N := by unfold scale; positivity
  have hb := leadB_tw_bound N
  have h := OMACM8.cm8HE_mellin_theta_one hk hb (even_theta hsq ho hr)
  unfold canonical theta
  simp only [show c N=leadB_tw N from rfl]
  rw [Complex.cpow_one,Complex.Gamma_one,inv_one,mul_one,h]
  unfold leadB_omega; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk.ne']

end
end BSDCuspTwist
end


/- BSDDoubleBirch -/
section
namespace BSDDoubleBirch
noncomputable section
open OMABL BSDCuspTwist BSDPrimeAbel BSDReflectedCusps Complex Filter
open scoped Topology

theorem twist_tw {p : ℕ} [Fact p.Prime] (hp : Odd p) (q : ℕ) :
    twist p (leadB_tw q)=leadB_tw (p*q) := by
  funext m
  by_cases hm : m%4=1
  · have h := jacobiSym.quadratic_reciprocity_one_mod_four hm hp
    unfold twist leadB_tw OMATW.twCoeff
    rw [jacobiSym.legendreSym.to_jacobiSym,h,Nat.cast_mul,jacobiSym.mul_left]
    push_cast; ring
  · have hz := OMARN.leadN_twCoeff_supp 1 (Or.inl rfl) (q:ℤ) hm
    have hz' := OMARN.leadN_twCoeff_supp 1 (Or.inl rfl) ((p*q:ℕ):ℤ) hm
    unfold twist leadB_tw; rw [hz,mul_zero]; exact hz'.symm

end
end BSDDoubleBirch
end


/- BSDIteratedBirch -/
section
namespace BSDIteratedBirch
open OMABL BSDCuspTwist
open scoped BigOperators

def weight (p a : ℕ) : ℤ :=
  if (a:ZMod p)=0 then 0 else if (a:ZMod p)^(p/2)=1 then 1 else -1

theorem weight_eq (p : ℕ) [Fact p.Prime] (a : ℕ) : weight p a=legendreSym p a := by
  unfold weight; split_ifs with h h'
  · exact ((legendreSym.eq_zero_iff p a).mpr (by exact_mod_cast h)).symm
  · exact ((legendreSym.eq_one_iff' p h).mpr ((ZMod.euler_criterion p h).mpr h')).symm
  · exact ((legendreSym.eq_neg_one_iff' p).mpr (fun H ↦ h' ((ZMod.euler_criterion p h).mp H))).symm

def transform {R : Type*} [Ring R] (f : ℚ → R) : List ℕ → ℚ → R
  | [], r => f r
  | p::ps, r => ∑ a : Fin p, (weight p a.val:R)*transform f ps (r+(a.val:ℚ)/p)

def oddPrimes (ps : List ℕ) : Prop := ∀ p ∈ ps, p.Prime ∧ p≠2
noncomputable def gauss (p : ℕ) : ℂ := if hp : p.Prime then @leadB_G p ⟨hp⟩ else 0
noncomputable def gaussFactor (ps : List ℕ) := (ps.map gauss).prod

theorem of_factors {n : ℕ} (ho : Odd n) : oddPrimes n.primeFactorsList := by
  intro p hp; refine ⟨Nat.prime_of_mem_primeFactorsList hp,?_⟩
  rintro rfl; exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactorsList hp)

theorem gauss_ne {ps : List ℕ} (h : oddPrimes ps) : gaussFactor ps≠0 := by
  induction ps with
  | nil => simp [gaussFactor]
  | cons p ps ih =>
    have hp := h p (by simp)
    have : Fact p.Prime := ⟨hp.1⟩
    change gauss p*gaussFactor ps≠0
    rw [gauss,dif_pos hp.1]
    exact mul_ne_zero (gauss_nonzero p hp.2) (ih fun q hq ↦ h q (by simp [hq]))

theorem birch_list (ps : List ℕ) (h : oddPrimes ps) (z : ℂ) (hz : 0<z.im) (r : ℚ) :
    transform (fun t : ℚ ↦ leadB_F leadB_c (z+(t:ℂ))) ps r=
      gaussFactor ps*leadB_F (leadB_tw ps.prod) (z+(r:ℂ)) := by
  induction ps generalizing r with
  | nil =>
    have h1 : leadB_tw 1=leadB_c := by funext m; simp [leadB_tw,leadB_c,OMATW.twCoeff,OMATW.tw4A2_baseCoeff_one]
    simp [transform,gaussFactor,h1]
  | cons p ps ih =>
    have hp := h p (by simp)
    have : Fact p.Prime := ⟨hp.1⟩
    have ht : oddPrimes ps := fun q hq ↦ h q (by simp [hq])
    simp only [transform,ih ht,weight_eq,gaussFactor,List.map_cons,List.prod_cons]
    rw [show gauss p=leadB_G p by simp [gauss,hp.1]]
    have H := birch p hp.2 _ (leadB_tw_bound ps.prod) (z:=z+(r:ℂ)) (by simpa using hz)
    rw [BSDDoubleBirch.twist_tw (hp.1.odd_of_ne_two hp.2)] at H
    rw [show leadB_G p*(List.map gauss ps).prod*leadB_F (leadB_tw (p*ps.prod)) (z+(r:ℂ))=
      (List.map gauss ps).prod*(leadB_G p*leadB_F (leadB_tw (p*ps.prod)) (z+(r:ℂ))) by ring,← H,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    push_cast; rw [← add_assoc]; ring

theorem transform_smul (f : ℚ → ℂ) (ps : List ℕ) (r : ℚ) (c : ℂ) :
    transform (fun t ↦ c*f t) ps r=c*transform f ps r := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    simp only [transform,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring

open Filter in
theorem transform_limit {α : Type*} {l : Filter α} (v : ℚ → ℂ) (f : α → ℚ → ℂ)
    (h : ∀ r, Tendsto (fun t ↦ f t r) l (nhds (v r))) (ps : List ℕ) (r : ℚ) :
    Tendsto (fun t ↦ transform (f t) ps r) l (nhds (transform v ps r)) := by
  induction ps generalizing r with
  | nil => exact h r
  | cons p ps ih => exact tendsto_finsetSum _ fun a _ ↦ (ih _).const_mul _
end BSDIteratedBirch
end


/- BSDEighthTranslate -/
section
namespace BSDEighthTranslate
noncomputable section
open OMABL Complex BSDReflectedCusps

def phase : ℂ := leadB_e 1 (1/8)
def coeff (n m : ℕ) : ℝ := ((OMATW.twCoeff 4 n m:ℤ):ℝ)

theorem phase_ne_zero : phase≠0 := Complex.exp_ne_zero _

private theorem phase_class {m d : ℕ} (h : m%8=d) : leadB_e m (1/8)=leadB_e d (1/8) := by
  have he : m=8*(m/8)+d := by omega
  unfold leadB_e
  have H : 2*(Real.pi:ℂ)*I*(m:ℂ)*(1/8)=(m/8:ℕ)*(2*(Real.pi:ℂ)*I)+2*(Real.pi:ℂ)*I*d*(1/8) := by
    conv_lhs => rw [he]
    push_cast; ring
  rw [H,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,one_mul]

private theorem five : leadB_e 5 (1/8)= -phase := by
  unfold phase leadB_e
  rw [show 2*(Real.pi:ℂ)*I*(5:ℕ)*(1/8)=2*(Real.pi:ℂ)*I*(1:ℕ)*(1/8)+(Real.pi:ℂ)*I by norm_num; ring,
    Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]

theorem translate (n : ℕ) (z : ℂ) : leadB_F (leadB_tw n) (z+1/8)=phase*leadB_F (coeff n) z := by
  unfold leadB_F; rw [← tsum_mul_left]
  apply tsum_congr; intro m
  rw [leadB_e_add]
  unfold leadB_tw coeff OMATW.twCoeff
  rw [OMATW.tw4A2_baseCoeff_one,OMATW.tw4A2_baseCoeff_four,OMACM8.cmTw]
  by_cases hm : m%4=1
  · have h8 : m%8=1 ∨ m%8=5 := by omega
    rcases h8 with h|h
    · rw [phase_class h]; change _=leadB_e 1 (1/8)*_
      have hh : OMACM8.chi8Z m=1 := by simp [OMACM8.chi8Z,h]
      rw [hh]; push_cast; ring
    · rw [phase_class h,five]
      have hh : OMACM8.chi8Z m= -1 := by simp [OMACM8.chi8Z,h]
      rw [hh]; push_cast; ring
  · have H := OMARN.leadN_twCoeff_supp 4 (by decide) (n:ℤ) hm
    unfold OMATW.twCoeff at H; rw [OMATW.tw4A2_baseCoeff_four] at H
    have Hz : jacobiSym (n:ℤ) m*OMACM.cmCoeff m=0 := by exact_mod_cast H
    rw [show jacobiSym (n:ℤ) m*(OMACM8.chi8Z m*OMACM.cmCoeff m)=OMACM8.chi8Z m*(jacobiSym (n:ℤ) m*OMACM.cmCoeff m) by ring,Hz]; simp
end
end BSDEighthTranslate
end


/- BSDEvenTwistMellin -/
section
namespace BSDEvenTwistMellin
noncomputable section
open OMABL OMARN OMACM8 OMATW Complex Filter BSDEighthTranslate
open scoped Topology

def scale (n : ℕ) : ℝ := Real.pi/(4*n)
def theta (n : ℕ) (t : ℝ) := ∑' m : ℕ, coeff n m*Real.exp (-scale n*m*t)
def canonical (n : ℕ) (s : ℂ) := mellin (fun t : ℝ ↦ ((theta n t:ℝ):ℂ)) s*
    (scale n:ℂ)^s*(Complex.Gamma s)⁻¹

theorem bound (n m : ℕ) : |coeff n m|≤3*m := by
  exact leadN_twCoeff_bound 4 n (fun j ↦ by rw [tw4A2_baseCoeff_four]; exact OMACM.abs_cmCoeff_le j) m

theorem FE {n : ℕ} (hsq : Squarefree n) (ho : Odd n) (h4 : n%4=1) (t : ℝ) (ht : 0<t) :
    (∑' m : ℕ, coeff n m*Real.exp (-scale n*m/t))=t^2*theta n t := by
  simpa [coeff,theta,scale,h4] using theta_fe_even n hsq ho ht

theorem central {n : ℕ} (hsq : Squarefree n) (ho : Odd n) (h4 : n%4=1) :
    canonical n 1=(leadB_omega (coeff n) (scale n):ℂ) := by
  have hn : 0<(n:ℝ) := by exact_mod_cast ho.pos
  have hk : 0<scale n := by unfold scale; positivity
  have h := cm8HE_mellin_theta_one hk (bound n) (FE hsq ho h4)
  unfold canonical theta
  rw [Complex.cpow_one,Complex.Gamma_one,inv_one,mul_one,h]
  unfold leadB_omega; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk.ne']

theorem axis {n : ℕ} (hsq : Squarefree n) (ho : Odd n) (h4 : n%4=1) :
    Tendsto (fun t : ℝ ↦ leadB_F (coeff n) ((t:ℂ)*I)) (𝓝[>] 0) (𝓝 (canonical n 1)) := by
  have hn : 0<(n:ℝ) := by exact_mod_cast ho.pos
  have hk : 0<scale n := by unfold scale; positivity
  rw [central hsq ho h4]
  apply leadB_tendsto_F_axis (N:=64*(n:ℝ)^2) (bound n) hk _ (FE hsq ho h4)
  unfold scale; field_simp; ring

end
end BSDEvenTwistMellin
end


/- BSDCentralValueAlgorithm -/
section
namespace BSDCentralValueAlgorithm
open BSDIteratedBirch BSDCuspEvaluator BSDReflectedCusps OMABL Complex Filter
open scoped Topology

def symbol (n : ℕ) (r : ℚ) : GaussianInt := transform evaluate n.primeFactorsList r

private theorem cast_transform (ps : List ℕ) (r : ℚ) :
    ((transform evaluate ps r:GaussianInt):ℂ)=transform value ps r := by
  induction ps generalizing r with
  | nil => exact correct r
  | cons p ps ih =>
    simp only [transform]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [map_mul,map_intCast,ih]

theorem radial {n : ℕ} (ho : Odd n) (r : ℚ) :
    Tendsto (fun t : ℝ ↦ gaussFactor n.primeFactorsList*leadB_F (leadB_tw n) ((t:ℂ)*I+(r:ℂ)))
      (𝓝[>] 0) (𝓝 ((leadB_omega0:ℂ)*(symbol n r:ℂ))) := by
  have H := transform_limit (fun r ↦ (leadB_omega0:ℂ)*value r)
    (fun (t:ℝ) (r:ℚ) ↦ leadB_F leadB_c ((t:ℂ)*I+(r:ℂ)))
    (fun r ↦ by simpa only [add_comm ((_:ℂ)*I),Complex.ofReal_ratCast] using (good r).1)
    n.primeFactorsList r
  rw [transform_smul,← cast_transform] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Nat.prod_primeFactorsList ho.pos.ne'] using
    birch_list n.primeFactorsList (of_factors ho) ((t:ℂ)*I) (by simpa using ht) r

theorem odd_identity {n : ℕ} (hs : Squarefree n) (ho : Odd n) (h8 : n%8=1 ∨ n%8=3) :
    (leadB_omega0:ℂ)*(symbol n 0:ℂ)=gaussFactor n.primeFactorsList*BSDPrimeAbel.canonical n 1 := by
  have H := radial ho 0
  simp only [Rat.cast_zero,add_zero] at H
  rw [BSDCuspTwist.central_eq_omega hs ho h8]
  exact tendsto_nhds_unique H ((leadB_tendsto_F_axis (leadB_tw_bound n) (leadB_kappa_p_pos ho.pos)
    (leadB_kappa_p_sq ho.pos) (BSDPrimeAbel.even_theta hs ho h8)).const_mul _)

theorem even_identity {n : ℕ} (hs : Squarefree n) (ho : Odd n) (h4 : n%4=1) :
    (leadB_omega0:ℂ)*(symbol n (1/8):ℂ)=
      (gaussFactor n.primeFactorsList*BSDEighthTranslate.phase)*BSDEvenTwistMellin.canonical n 1 := by
  have H := radial ho (1/8)
  have G := (BSDEvenTwistMellin.axis hs ho h4).const_mul (gaussFactor n.primeFactorsList*BSDEighthTranslate.phase)
  apply tendsto_nhds_unique _ G
  convert H using 1
  funext t
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,BSDEighthTranslate.translate,mul_assoc]

def orderZero (N : ℕ) : Bool :=
  if N%8=5 ∨ N%8=6 ∨ N%8=7 then false
  else if N%2=0 then decide (symbol (N/2) (1/8)≠0) else decide (symbol N 0≠0)

end BSDCentralValueAlgorithm
end


/- OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1 -/
section
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

section MinimalInvariance

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma val_le_one_iff_mem_range (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 ↔ ∃ r : R, algebraMap R K r = x := by
  exact OMABridge.val_le_one_iff_mem_range x
lemma val_eq_one_iff_exists_unit (x : K) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) x = 1 ↔
      ∃ u : Rˣ, algebraMap R K (u : R) = x := by
  exact OMABridge.val_eq_one_iff_exists_unit x
lemma val_add_eq_left {v : Valuation K (WithZero (Multiplicative ℤ))} {a b : K} (h : v a < v b) :
    v (b + a) = v b :=
  v.map_add_eq_of_lt_left h

lemma val_rst_le_one_of_isIntegral {W : WeierstrassCurve K} {C : VariableChange K}
    [hW : IsIntegral R W] [hCW : IsIntegral R (C • W)]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) C.r ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.s ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.t ≤ 1 := by
  exact OMABridge.val_rst_le_one_of_isIntegral (W := W) (C := C) hu
lemma exists_integral_variableChange_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    ∃ CR : VariableChange R, CR.map (algebraMap R K) = C := by
  exact OMABridge.exists_integral_variableChange_of_isMinimal (W := W) (C := C)
lemma card_point_variableChange_eq {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  exact OMABridge.card_point_variableChange_eq W C
lemma splitPoly_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    let Q (E : WeierstrassCurve F) : Polynomial F :=
      Polynomial.C E.c₄ * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * E.c₄) * Polynomial.X -
        Polynomial.C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)
    Q (C • W) = Polynomial.C ((C.u⁻¹ : Fˣ) ^ 6 : F) *
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) := by
  intro Q
  have hcomp :
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) =
      Polynomial.C (W.c₄ * (C.u : F) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) * Polynomial.X +
      Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [Q, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp, map_add, map_sub, map_mul,
      map_pow, map_ofNat, Polynomial.ofNat_comp]
    ring
  rw [hcomp]
  have hrhs :
      Polynomial.C ((C.u⁻¹ : Fˣ) ^ 6 : F) *
        (Polynomial.C (W.c₄ * (C.u : F) ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) * Polynomial.X +
        Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
          (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄))) =
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2)) * Polynomial.X ^ 2 +
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F)))) *
        Polynomial.X +
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄))) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hrhs]
  have h0 : -((54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [b₂, b₄, b₆, c₄, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
    ring
  have h1 : (C • W).a₁ * (C • W).c₄ =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) := by
    simp only [variableChange_a₁, variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
    ring
  have h2 : (C • W).c₄ = ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2) := by
    simp only [variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
  have hQ : Q (C • W) =
      Polynomial.C ((C • W).c₄) * Polynomial.X ^ 2 +
      Polynomial.C ((C • W).a₁ * (C • W).c₄) * Polynomial.X +
      Polynomial.C (-(54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) := by
    simp only [Q, map_neg, sub_eq_add_neg]
  rw [hQ, h0, h1, h2]

open Classical in

lemma localPolynomial_eq_of_isMinimal {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    letI q : ℤ := Nat.card (ResidueField R)
    letI a₁ : ℤ := q + 1 - (Nat.card (W.reduction R).toAffine.Point)
    letI a₂ : ℤ := q + 1 - (Nat.card ((C • W).reduction R).toAffine.Point)
    (if W.HasGoodReduction R then 1 - Polynomial.C a₁ * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if W.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) =
    (if (C • W).HasGoodReduction R then 1 - Polynomial.C a₂ * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if (C • W).HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if (C • W).HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) := by
  obtain ⟨CR, hCR⟩ := exists_integral_variableChange_of_isMinimal (R := R) (W := W) (C := C)
  have hIM : integralModel R (C • W) = CR • integralModel R W := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (integralModel R (C • W))⁄K = (CR • integralModel R W).map (algebraMap R K)
    rw [baseChange_integralModel_eq, ← WeierstrassCurve.map_variableChange, hCR]
    exact congrArg (C • ·) (baseChange_integralModel_eq R W).symm
  set Cκ : VariableChange (ResidueField R) := CR.map (residue R)
  have hred : (C • W).reduction R = Cκ • W.reduction R := by
    simp only [reduction, hIM, ← WeierstrassCurve.map_variableChange, Cκ]
  have hcard : Nat.card ((C • W).reduction R).toAffine.Point = Nat.card (W.reduction R).toAffine.Point := by
    rw [hred]
    exact card_point_variableChange_eq (W.reduction R) Cκ
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 :=
    (val_eq_one_iff_exists_unit (R := R) (C.u : K)).mpr ⟨CR.u, congrArg (fun D => (D.u : K)) hCR⟩
  have hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hc4 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).c₄ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄ := by
    rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hgood : W.HasGoodReduction R ↔ (C • W).HasGoodReduction R := by
    simp only [hasGoodReduction_iff, hW, hCW, true_and, hΔ]
  have hmult : W.HasMultiplicativeReduction R ↔ (C • W).HasMultiplicativeReduction R := by
    simp only [hasMultiplicativeReduction_iff, hW, hCW, true_and, hΔ, hc4]
  have hsplit : W.HasSplitMultiplicativeReduction R ↔ (C • W).HasSplitMultiplicativeReduction R := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ => ?_
    have hmap : ∀ E : WeierstrassCurve R,
        Polynomial.map (algebraMap R (ResidueField R))
          (Polynomial.C E.c₄ * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * E.c₄) * Polynomial.X -
            Polynomial.C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)) =
        Polynomial.C (E.map (residue R)).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((E.map (residue R)).a₁ * (E.map (residue R)).c₄) * Polynomial.X -
          Polynomial.C (54 * (E.map (residue R)).b₆ -
            3 * (E.map (residue R)).b₂ * (E.map (residue R)).b₄ +
            (E.map (residue R)).a₂ * (E.map (residue R)).c₄) := by
      intro E
      have hres : algebraMap R (ResidueField R) = residue R := rfl
      rw [hres]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_sub, map_add, map_mul,
        map_ofNat, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_c₄]
    rw [hmap, hmap]
    change Polynomial.Splits _ ↔ Polynomial.Splits _
    have hpoly := splitPoly_variableChange (W.reduction R) Cκ
    have hred' : (integralModel R (C • W)).map (residue R) = Cκ • (integralModel R W).map (residue R) := hred
    rw [hred']
    dsimp only [reduction] at hpoly
    rw [hpoly]
    have hdeg_lin : ∀ a b : ResidueField R,
        (Polynomial.C a * Polynomial.X + Polynomial.C b).degree ≤ 1 := fun a b => by
      have h1 : (Polynomial.C a * Polynomial.X).degree ≤ 1 :=
        (Polynomial.degree_mul_le _ _).trans <| by
          have hC : (Polynomial.C a).degree ≤ 0 := Polynomial.degree_C_le
          have hX : (Polynomial.X : Polynomial (ResidueField R)).degree ≤ 1 := Polynomial.degree_X_le
          simpa using add_le_add hC hX
      exact (Polynomial.degree_add_le _ _).trans
        (max_le h1 (Polynomial.degree_C_le.trans (by norm_num)))
    constructor
    · intro hs
      have h1 := Polynomial.Splits.comp_of_degree_le_one hs
        (hdeg_lin (Cκ.u : ResidueField R) Cκ.s)
      exact (Polynomial.Splits.C _).mul h1
    · intro hs
      have h1 : (Polynomial.C (W.reduction R).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((W.reduction R).a₁ * (W.reduction R).c₄) * Polynomial.X -
            Polynomial.C (54 * (W.reduction R).b₆ - 3 * (W.reduction R).b₂ * (W.reduction R).b₄ +
              (W.reduction R).a₂ * (W.reduction R).c₄)).comp
            (Polynomial.C (Cκ.u : ResidueField R) * Polynomial.X + Polynomial.C Cκ.s) |>.Splits := by
        have hmul := (Polynomial.Splits.C ((Cκ.u : ResidueField R) ^ 6)).mul hs
        have hcancel : Polynomial.C ((Cκ.u : ResidueField R) ^ 6) *
            Polynomial.C ((Cκ.u⁻¹ : (ResidueField R)ˣ) ^ 6 : ResidueField R) = 1 := by
          rw [← Polynomial.C_mul, ← mul_pow, Cκ.u.mul_inv, one_pow, map_one]
        rwa [← mul_assoc, hcancel, one_mul] at hmul
      have hinv := Polynomial.Splits.comp_of_degree_le_one h1
        (hdeg_lin ((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R)
          (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s))
      have hcancel : (Polynomial.C (Cκ.u : ResidueField R) * Polynomial.X + Polynomial.C Cκ.s).comp
          (Polynomial.C ((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Polynomial.X +
            Polynomial.C (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s)) =
          Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        have hu' : (Cκ.u : ResidueField R) * (Cκ.u⁻¹ : (ResidueField R)ˣ) = 1 := Cκ.u.mul_inv
        rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, hu', map_one, one_mul, ← Polynomial.C_mul]
        have : (Cκ.u : ResidueField R) * (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s) +
            Cκ.s = 0 := by linear_combination -Cκ.s * hu'
        rw [add_assoc, ← Polynomial.C_add, this, map_zero, add_zero]
      rwa [Polynomial.comp_assoc, hcancel, Polynomial.comp_X] at hinv
  simp only [hgood, hsplit, hmult, hcard]

end MinimalInvariance

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1
end


/- BSDModelInvariance -/
section
open WeierstrassCurve Polynomial IsLocalRing

namespace BSDModelInvariance

section Local
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

open Classical in
private noncomputable def minimalPolynomial (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [IsMinimal R W] : Polynomial ℤ :=
  let q : ℤ := Nat.card (ResidueField R)
  let a : ℤ := q+1-(Nat.card (W.reduction R).toAffine.Point)
  if W.HasGoodReduction R then 1-C a*X+C q*X^2
  else if W.HasSplitMultiplicativeReduction R then 1-X
  else if W.HasMultiplicativeReduction R then 1+X else 1

theorem localPolynomial_change (E : WeierstrassCurve K) [E.IsElliptic] (D : VariableChange K) :
    (D • E).localPolynomial R = E.localPolynomial R := by
  classical
  have : (E.minimal R).IsElliptic := by unfold minimal; infer_instance
  let U := ((D • E).exists_isMinimal R).choose * D * (E.exists_isMinimal R).choose⁻¹
  have he : (D • E).minimal R=U • E.minimal R := by simp [U,minimal,mul_smul]
  have eq (W : WeierstrassCurve K) [IsMinimal R W] (h : W=U • E.minimal R) :
      minimalPolynomial R W = minimalPolynomial R (E.minimal R) := by
    subst W
    exact (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1.localPolynomial_eq_of_isMinimal
      (R:=R) (W:=E.minimal R) (C:=U)).symm
  exact eq _ he

end Local

open IsDedekindDomain NumberField in
theorem LFunction_change {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)
    [E.IsElliptic] (D : VariableChange K) : (D • E).LFunction = E.LFunction := by
  unfold LFunction
  congr 1
  funext v
  have : (E.baseChange (v.adicCompletion K)).IsElliptic := by change (E.map _).IsElliptic; infer_instance
  unfold localEulerFactor localPowerSeries
  change _ = _
  rw [show (D • E).baseChange (v.adicCompletion K) =
      D.map (algebraMap K (v.adicCompletion K)) • E.baseChange (v.adicCompletion K) by
        exact (map_variableChange ..).symm,localPolynomial_change]

end BSDModelInvariance
end


/- BSDTwoBaseTwists -/
section
namespace BSDTwoBaseTwists
open OMATW OMARN OMACM8

theorem coefficients (D : ℤ) (hD : D = 1 ∨ D = 4) (n : ℤ)
    (hn : Squarefree n) (hodd : Odd n) (m : ℕ) : (ETw D n).LFunction m = twCoeff D n m := by
  unfold twCoeff
  rcases hD with rfl | rfl
  · rw [tw4A2_baseCoeff_one]
    exact tw4A2_LFunction_ETw_of 1 (by norm_num) OMACM8.cmTw OMACM8.cmTw_zero OMACM8.cmTw_one
      (fun h ↦ OMACM8.cmTw_mul h) OMACM8.cmTw_two_pow
      (fun hp hp2 j ↦ OMACM8.cmTw_prime_pow hp hp2 j)
      (fun p _ hp2 ↦ tw4A2_base_one p hp2) n hn hodd m
  · rw [tw4A2_baseCoeff_four]
    exact tw4A2_LFunction_ETw_of 4 (by norm_num) OMACM.cmCoeff OMACM.cmCoeff_zero
      OMACM.cmCoeff_one (fun h ↦ OMACM.cmCoeff_mul h) OMACM.cmCoeff_two_pow
      (fun hp hp2 j ↦ OMACM.cmCoeff_prime_pow hp hp2 j)
      (fun p _ hp2 ↦ tw4A2_base_four p hp2) n hn hodd m

theorem summable_twist (D : ℤ) (hD : D = 1 ∨ D = 4) (n : ℤ)
    (s : ℂ) (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun m : ℕ ↦ ((twCoeff D n m : ℤ) : ℂ)) s := by
  have hbase : LSeriesSummable (fun m : ℕ ↦ ((baseCoeff D m : ℤ) : ℂ)) s := by
    rcases hD with rfl | rfl
    · rw [tw4A2_baseCoeff_one]; exact lseriesSummable_cmTw hs
    · rw [tw4A2_baseCoeff_four]; exact OMACM.lseriesSummable_cmCoeff hs
  rw [LSeriesSummable, ← summable_norm_iff] at hbase ⊢
  refine hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ LSeries.norm_term_le s ?_)
  simp only [twCoeff, Int.cast_mul, norm_mul, Complex.norm_intCast]
  apply mul_le_of_le_one_left (abs_nonneg _)
  exact_mod_cast leadN_abs_jacobiSym_le n m

theorem vanishing_of_FE (D : ℤ) (hD : D = 1 ∨ D = 4) (n : ℤ)
    (hn : Squarefree n) (hodd : Odd n) (hb : ∀ m : ℕ, |OMATW.baseCoeff D m| ≤ 3 * m)
    (κ : ℝ) (hκ : 0 < κ)
    (hFE : ∀ t : ℝ, 0 < t →
      (∑' m : ℕ, ((OMATW.twCoeff D n m : ℤ) : ℝ) * Real.exp (-κ * m / t)) =
        -(t ^ 2 * ∑' m : ℕ, ((OMATW.twCoeff D n m : ℤ) : ℝ) * Real.exp (-κ * m * t))) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      HasseWeil.HasMeromorphicContinuation (OMATW.ETw D n) L ∧ L 1 = 0 := by
  have hsum := summable_twist D hD n
  obtain ⟨L, hLd, hLe, hL1⟩ := leadN_exists_entire_of_theta_fe_odd
    (fun m : ℕ ↦ ((OMATW.twCoeff D n m : ℤ) : ℝ)) κ hκ (leadN_twCoeff_bound D n hb) hFE
    (fun s hs ↦ by
      rw [OMATW.cast_fun_eq]
      exact hsum s hs)
  refine ⟨L, hLd, ⟨fun x ↦ (hLd.analyticAt x).meromorphicAt, fun s hs ↦ ?_⟩, hL1⟩
  rw [hLe s hs]
  show LSeries (fun m : ℕ ↦ (((OMATW.twCoeff D n m : ℤ) : ℝ) : ℂ)) s =
    LSeries ((↑) ∘ (OMATW.ETw D n).LFunction) s
  congr 1
  funext m
  simp [coefficients D hD n hn hodd m]

theorem negative_sign (N : ℕ) (hN : Squarefree N)
    (h8 : N % 8 = 5 ∨ N % 8 = 6 ∨ N % 8 = 7) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      HasseWeil.HasMeromorphicContinuation
        (⟨0, 0, 0, ((-((N : ℤ) ^ 2) : ℤ) : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) L ∧ L 1 = 0 := by
  rcases Nat.even_or_odd N with hev | hodd
  ·
    obtain ⟨n, rfl⟩ := hev
    have hn4 : n % 4 = 3 := by omega
    have hnodd : Odd n := Nat.odd_iff.mpr (by omega)
    have hsqn : Squarefree n := Squarefree.squarefree_of_dvd ⟨2, by ring⟩ hN
    have hsq : Squarefree ((n : ℤ)) := Int.squarefree_natCast.mpr hsqn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hnodd.pos
    have hbase : OMATW.baseCoeff 4 = OMACM.cmCoeff := by norm_num [OMATW.baseCoeff]
    have h := vanishing_of_FE 4 (by decide) n hsq (by exact_mod_cast hnodd)
      (fun m ↦ by rw [hbase]; exact OMACM.abs_cmCoeff_le m)
      (Real.pi / (4 * n)) (by positivity)
      (fun t ht ↦ by
        rw [theta_fe_even n hsqn hnodd ht, if_neg (by omega)]
        ring)
    have e : (OMATW.ETw 4 n) = (⟨0, 0, 0, ((-(((n + n : ℕ) : ℤ) ^ 2) : ℤ) : ℚ), 0⟩ :
        WeierstrassCurve.Affine ℚ) := by
      have : (4 * (n : ℤ) ^ 2) = ((n + n : ℕ) : ℤ) ^ 2 := by push_cast; ring
      simp only [OMATW.ETw, this]
    rw [← e]
    exact h
  ·
    have hsq : Squarefree ((N : ℤ)) := Int.squarefree_natCast.mpr hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hodd.pos
    have hbase : OMATW.baseCoeff 1 = OMACM8.cmTw := by norm_num [OMATW.baseCoeff]
    have h := vanishing_of_FE 1 (by decide) N hsq (by exact_mod_cast hodd)
      (fun m ↦ by rw [hbase]; exact OMACM8.abs_cmTw_le m)
      (Real.pi / (N * Real.sqrt 8)) (by positivity)
      (fun t ht ↦ by
        obtain ⟨c, hc⟩ := hodd
        rw [theta_fe_odd N hN ⟨c, hc⟩ ht, if_neg (by omega)]
        ring)
    have e : (OMATW.ETw 1 N) = (⟨0, 0, 0, ((-((N : ℤ) ^ 2) : ℤ) : ℚ), 0⟩ :
        WeierstrassCurve.Affine ℚ) := by
      simp only [OMATW.ETw, one_mul]
    rw [← e]
    exact h

open BSDPrimeAbel Complex in
theorem odd_continuation {p : ℕ} (hsq : Squarefree p) (ho : Odd p) (hr : p%8=1 ∨ p%8=3) :
    Differentiable ℂ (canonical p) ∧
    HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve p) (canonical p) := by
  have hb : ∀ m : ℕ, |c p m| ≤ 3*m := (fun m ↦ leadN_twCoeff_bound 1 (p:ℤ) (fun j ↦ by rw [tw4A2_baseCoeff_one]; exact OMACM8.abs_cmTw_le j) m)
  have hn : 0<(p:ℝ) := by exact_mod_cast ho.pos
  have hκ : 0<scale p := by unfold scale; positivity
  have hκc := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hd : Differentiable ℂ (canonical p) := ((cm8HE_mellin_theta_entire hκ hb (even_theta hsq ho hr)).1.mul
      (differentiable_id.const_cpow (Or.inl hκc))).mul Complex.differentiable_one_div_Gamma
  refine ⟨hd,fun s ↦ (hd.analyticAt s).meromorphicAt,?_⟩
  intro s hs
  have hsum := summable_twist 1 (by decide) (p:ℤ)
  have hs0 : 0<s.re := by linarith
  have hpow : (scale p:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hκc)
  have hG := Complex.Gamma_ne_zero_of_re_pos hs0
  have H : LSeriesSummable (fun n : ℕ ↦ (c p n:ℂ)) s := by rw [show (fun n ↦ (c p n:ℂ))=fun n ↦ ((twCoeff 1 (p:ℤ) n:ℤ):ℂ) by funext n; simp [c]]; exact hsum s hs
  unfold canonical theta
  rw [cm8HE_mellin_theta_eq hκ (cm8HE_c_zero hb) hb hs0 H,Complex.cpow_neg]
  have eqc : (fun n : ℕ ↦ (c p n:ℂ))=(↑) ∘ (BSDRankSampling.congruentCurve p).LFunction := by
    have eqn : ETw 1 (p:ℤ)=BSDRankSampling.congruentCurve p := by simp [ETw,BSDRankSampling.congruentCurve]
    rw [← eqn]; funext n; simp [c,coefficients 1 (by decide) (p:ℤ) (Int.squarefree_natCast.mpr hsq) (by exact_mod_cast ho) n]
  rw [eqc]; field_simp; rfl

open BSDEvenTwistMellin Complex BSDEighthTranslate in
theorem even_continuation {n : ℕ} (hsq : Squarefree n) (ho : Odd n) (h4 : n%4=1) :
    Differentiable ℂ (canonical n) ∧
    HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve (2*n)) (canonical n) := by
  have hn : 0<(n:ℝ) := by exact_mod_cast ho.pos
  have hk : 0<scale n := by unfold scale; positivity
  have hkc := Complex.ofReal_ne_zero.mpr hk.ne'
  have hd : Differentiable ℂ (canonical n) := ((cm8HE_mellin_theta_entire hk (bound n) (FE hsq ho h4)).1.mul
      (differentiable_id.const_cpow (Or.inl hkc))).mul Complex.differentiable_one_div_Gamma
  refine ⟨hd,fun s ↦ (hd.analyticAt s).meromorphicAt,?_⟩
  intro s hs
  have hsum := summable_twist 4 (by decide) (n:ℤ)
  have hs0 : 0<s.re := by linarith
  have hpow : (scale n:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hkc)
  have hG := Complex.Gamma_ne_zero_of_re_pos hs0
  have H : LSeriesSummable (fun m : ℕ ↦ (coeff n m:ℂ)) s := by
    rw [show (fun m ↦ (coeff n m:ℂ))=fun m ↦ ((twCoeff 4 (n:ℤ) m:ℤ):ℂ) by funext m; simp [coeff]]
    exact hsum s hs
  unfold canonical theta
  rw [cm8HE_mellin_theta_eq hk (cm8HE_c_zero (bound n)) (bound n) hs0 H,Complex.cpow_neg]
  have eqc : (fun m : ℕ ↦ (coeff n m:ℂ))=(↑) ∘ (BSDRankSampling.congruentCurve (2*n)).LFunction := by
    have eqn : ETw 4 (n:ℤ)=BSDRankSampling.congruentCurve (2*n) := by
      unfold ETw BSDRankSampling.congruentCurve; congr 1 <;> push_cast <;> ring
    rw [← eqn]; funext m
    simp [coeff,coefficients 4 (by decide) (n:ℤ) (Int.squarefree_natCast.mpr hsq) (by exact_mod_cast ho) m]
  rw [eqc]; field_simp; rfl

open BSDCentralValueAlgorithm BSDIteratedBirch OMABL Complex
open scoped Topology
private theorem nonzero_iff {z : GaussianInt} {G L : ℂ} (hG : G≠0) (h : (leadB_omega0:ℂ)*(z:ℂ)=G*L) :
    z≠0 ↔ L≠0 := by
  have hω := Complex.ofReal_ne_zero.mpr leadB_omega0_pos.ne'
  have hc : (z:ℂ)=0 ↔ z=0 := GaussianInt.toComplex_injective.eq_iff' GaussianInt.toComplex_zero
  simpa only [mul_ne_zero_iff,hω,hG,true_and,ne_eq,hc,not_false_eq_true] using congrArg (fun w : ℂ ↦ w≠0) h |>.to_iff

theorem correct_order {N : ℕ} (hs : Squarefree N) (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve N) L) :
    orderZero N=true ↔ meromorphicOrderAt L 1=0 := by
  unfold orderZero
  split_ifs with h h2
  · obtain ⟨M, hd, hM, hzero⟩ := negative_sign N hs h
    have hg := meromorphicOrderAt_congr (hL.unique hM 1)
    simp only [Bool.false_eq_true, false_iff]
    intro H
    exact ((hd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp (hg ▸ H)) hzero
  · let n := N/2
    have hn : 2*n=N := by dsimp [n]; omega
    have h4d : ¬4∣N := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    have h4 : n%4=1 := by dsimp [n]; omega
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    have hsq : Squarefree n := hs.squarefree_of_dvd ⟨2,by rw [← hn]; ring⟩
    obtain ⟨hd,hM⟩ := even_continuation hsq ho h4
    rw [← hn] at hL
    rw [← meromorphicOrderAt_congr (hM.unique hL 1)]
    simp only [decide_eq_true_eq]
    exact (nonzero_iff (mul_ne_zero (gauss_ne (of_factors ho)) BSDEighthTranslate.phase_ne_zero)
      (even_identity hsq ho h4)).trans (hd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.symm
  · have ho : Odd N := Nat.odd_iff.mpr (by omega)
    have h8 : N%8=1 ∨ N%8=3 := by omega
    obtain ⟨hd,hM⟩ := odd_continuation hs ho h8
    rw [← meromorphicOrderAt_congr (hM.unique hL 1)]
    simp only [decide_eq_true_eq]
    exact (nonzero_iff (gauss_ne (of_factors ho)) (odd_identity hs ho h8)).trans
      (hd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.symm

open WeierstrassCurve BSDCuspEvaluator BSDIteratedBirch BSDCentralValueAlgorithm BSDRankSampling

private def cuspStep (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) : GaussianInt :=
  let k := (2*x + d) / (2*d)
  let b := x - k*d
  J ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-J
    else 1 - previous (if b < 0 then d else -(d : ℤ)) (2*b.natAbs))

private def pair (fuel : ℕ) := Nat.rec (motive := fun _ ↦ ℤ → ℕ → GaussianInt)
  (fun _ _ ↦ 0) (fun _ previous ↦ cuspStep previous) fuel

private theorem pair_eq (fuel : ℕ) : pair fuel = evaluatePair fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => change cuspStep (pair fuel) = _; rw [ih]; rfl

private def base (r : ℚ) := pair r.den (4*r.num) r.den
private theorem base_eq : base = evaluate := by
  funext r; exact congrFun (congrFun (pair_eq _) _) _

private def twist (p : ℕ) (f : ℚ → GaussianInt) (r : ℚ) :=
  ∑ a : Fin p, (weight p a.val : GaussianInt) * f (r + (a.val : ℚ)/p)

private theorem fold_eq (ps : List ℕ) : ps.foldr twist base = transform evaluate ps := by
  induction ps with
  | nil => exact base_eq
  | cons p ps ih => rw [List.foldr_cons, ih]; rfl

private def certificate (n : ℕ) : GaussianInt :=
  if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then 0
  else if n % 2 = 0 then (n/2).primeFactorsList.foldr twist base (1/8)
  else n.primeFactorsList.foldr twist base 0

private theorem certificate_nonzero (n : ℕ) : certificate n ≠ 0 ↔ orderZero n = true := by
  unfold certificate orderZero symbol
  simp only [fold_eq]
  split_ifs <;> simp

end BSDTwoBaseTwists
end

namespace TunnellCoates

open WeierstrassCurve WeierstrassCurve.Affine


lemma E_discriminant {K : Type*} [CommRing K] (n : K) : (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).Δ = 64*n^6 := by
  simp [Δ, b₂,b₄,b₆,b₈]
  ring

lemma E_equation {K : Type*} [CommRing K] (n x y : K) :
    (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Equation x y ↔ y^2 = x^3-n^2*x := by
  simp [Affine.equation_iff,sub_eq_add_neg]

lemma E_elliptic {K : Type*} [Field K] {n : K} (h2 : (2:K) ≠ 0) (hn : n ≠ 0) :
    (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).IsElliptic := by
  constructor
  rw [E_discriminant, show (64:K)=(2:K)^6 by norm_num, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn)

lemma card_points {K : Type*} [Field K] [Fintype K] [DecidableEq K] (n : K)
    [(⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).IsElliptic] : Nat.card (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.Point =
    (Finset.univ.filter (fun xy : K × K => xy.2^2 = xy.1^3-n^2*xy.1)).card + 1 := by
  classical
  have eqv := (⟨0,0,0,-n^2,0⟩ : WeierstrassCurve _).toAffine.pointEquiv.trans
    ((Equiv.subtypeEquivRight (fun xy : K×K => E_equation n xy.1 xy.2)).optionCongr)
  calc
    _ = Nat.card (Option {xy : K×K // xy.2^2 = xy.1^3-n^2*xy.1}) := Nat.card_congr eqv
    _ = _ := by simp [Nat.card_eq_fintype_card, Fintype.card_subtype]


end TunnellCoates
namespace BSDTunnellEuler
lemma weight_prime_power (p : Nat.Primes) (s : ℝ) (k : ℕ) (a : ℂ) :
    a / ((p.val ^ k : ℕ) : ℂ) ^ (s : ℂ) = a * ((p.val : ℂ) ^ (-(s : ℂ))) ^ k := by
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul,
      Complex.cpow_neg, inv_pow, div_eq_mul_inv]

theorem tsum_of_euler_recurrence (c : ℕ → ℂ) (A B : ℂ) (hs : Summable c)
    (h0 : c 0 = 1) (h1 : c 1 = A)
    (hr : ∀ r, c (r + 2) = A * c (r + 1) - B * c r) :
    HasSum c ((1 - A + B)⁻¹) := by
  let S := ∑' k, c k
  let S1 := ∑' k : ℕ, c (k + 1)
  let S2 := ∑' k : ℕ, c (k + 2)
  have hs1 : Summable (fun k : ℕ => c (k + 1)) := (summable_nat_add_iff 1).mpr hs
  have hS0 : S = 1 + S1 := by simpa only [S, S1, h0] using hs.tsum_eq_zero_add
  have hS1 : S1 = A + S2 := by simpa only [S1, S2, h1] using hs1.tsum_eq_zero_add
  have hS2 : S2 = A * S1 - B * S := by
    dsimp only [S2, S1, S]
    simp_rw [hr]
    rw [Summable.tsum_sub (hs1.mul_left A) (hs.mul_left B), tsum_mul_left, tsum_mul_left]
  have heq : (1 - A + B) * S = 1 := by
    linear_combination (1 - A) * hS0 + hS1 + hS2
  have hne : 1 - A + B ≠ 0 := by
    intro hz
    simp [hz] at heq
  have hS : S = (1 - A + B)⁻¹ := by
    field_simp [hne]
    simpa [mul_comm] using heq
  exact hS ▸ hs.hasSum

end BSDTunnellEuler
namespace BSDTunnellEuler
open WeierstrassCurve BSDRankSampling


def trace (n : ℕ) (p : Nat.Primes) : ℤ :=
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
    xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card

noncomputable def factor (n : ℕ) (s : ℝ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ 2*n then 1 else
    let T := (p.val : ℂ)^(-(s:ℂ))
    (1 - (trace n p : ℂ)*T+(p.val:ℂ)*T^2)⁻¹

private theorem bad {n : ℕ} (hs : Squarefree n) (p : Nat.Primes) (hp : p.val ∣ 2*n) (j : ℕ) :
    (congruentCurve n).LFunction (p.val^(j+1))=0 := by
  have hsq := Int.squarefree_natCast.mpr hs
  by_cases he : p.val=2
  · rw [he]
    apply OMACM8.cm8P2b_LFunction_two_pow
    intro h
    rw [dvd_neg] at h
    have hd : (4:ℤ)^2 ∣ (n:ℤ)^2 := by norm_num; exact h
    have hh := (Int.pow_dvd_pow_iff two_ne_zero).mp hd
    exact (by decide : ¬ IsUnit (2:ℤ)) (hsq 2 (by norm_num; exact hh))
  · have hnot : ¬p.val ∣ 2 := fun h ↦ he ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left p.property.ne_one)
    have hpn := (p.property.dvd_mul.mp hp).resolve_left hnot
    have hd : (p.val:ℤ) ∣ (n:ℤ) := by exact_mod_cast hpn
    apply OMATW.LFunction_prime_pow_of_additive _ _ p.property he (dvd_neg.mpr (dvd_pow hd two_ne_zero))
    simpa only [one_mul] using OMATW.tw4A2_not_pow_four_dvd (D:=1) (by decide) hsq p.property he

private theorem good {n : ℕ} (hs : Squarefree n) (p : Nat.Primes) (hp : ¬p.val ∣ 2*n) :
    (congruentCurve n).LFunction p.val=trace n p ∧
    ∀ j : ℕ, (congruentCurve n).LFunction (p.val^(j+2))=
      (congruentCurve n).LFunction p.val*(congruentCurve n).LFunction (p.val^(j+1))-
      (p.val:ℤ)*(congruentCurve n).LFunction (p.val^j) := by
  have : NeZero n := ⟨hs.ne_zero⟩
  have : Fact p.val.Prime := ⟨p.property⟩
  have he : p.val ≠ 2 := fun e ↦ hp (e ▸ dvd_mul_right 2 n)
  have hn : ¬p.val ∣ n := fun h ↦ hp (dvd_mul_of_dvd_right h 2)
  have hz : ¬(p.val:ℤ) ∣ (n:ℤ) := by exact_mod_cast hn
  let W : WeierstrassCurve ℤ := ⟨0,0,0,-(n:ℤ)^2,0⟩
  have hmap : (1 : VariableChange ℚ) • congruentCurve n=W.map (Int.castRingHom ℚ) := by
    rw [one_smul]; rfl
  have hdisc : ¬(p.val:ℤ) ∣ W.Δ := by
    simpa only [W,one_mul] using OMATW.tw4A2_not_dvd_Δ (D:=1) (by decide) p.property he hz
  have hb := OMAAE.bridge _ W 1 hmap p.val p.property hdisc
  refine ⟨hb.1.trans ?_,hb.2⟩
  have h2 : (2:ZMod p.val)≠0 := by
    change ((2:ℕ):ZMod p.val) ≠ 0
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (fun hd ↦ he (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left p.property.ne_one))
  have hn0 : (n:ZMod p.val)≠0 := (ZMod.natCast_eq_zero_iff n _).not.mpr hn
  have := TunnellCoates.E_elliptic h2 hn0
  have hc := TunnellCoates.card_points (n:ZMod p.val)
  have hW : W.map (Int.castRingHom (ZMod p.val)) =
      (⟨0,0,0,-(n:ZMod p.val)^2,0⟩ : WeierstrassCurve _) := by ext <;> simp [W]
  rw [hW,hc]
  unfold trace
  push_cast; ring

theorem hasProd {n : ℕ} (hsq : Squarefree n) (s : ℝ) (H : LSeriesSummable ((↑) ∘ (congruentCurve n).LFunction) (s:ℂ)) :
    HasProd (factor n s) ((congruentCurve n).LSeries (s:ℂ)) := by
  let E := congruentCurve n
  let c (m : ℕ) : ℂ := (E.LFunction m:ℤ)
  let f (m : ℕ) := c m / (m:ℂ)^(s:ℂ)
  have hm := OMAHecke.isMultiplicative_LFunction E
  have hone : f 1=1 := by simp [f,c,hm.map_one]
  have hzero : f 0=0 := by simp [f,c]
  have hmul {i j : ℕ} (h : i.Coprime j) : f (i*j)=f i*f j := by
    simp [f,c,hm.map_mul_of_coprime h,Complex.natCast_mul_natCast_cpow,div_mul_div_comm]
  have hc0 : c 0=0 := by simp [c]
  have heq : LSeries.term c (s:ℂ) = f := by
    funext m; rw [LSeries.term_def₀ hc0,Complex.cpow_neg]; rfl
  have hsum : HasSum f (E.LSeries (s:ℂ)) := by
    rw [← heq]; exact H.hasSum
  have hprod := EulerProduct.eulerProduct_hasProd hone (fun h ↦ hmul h) hsum.summable.norm hzero
  have hloc (p : Nat.Primes) : (∑' k : ℕ, f (p.val^k)) = factor n s p := by
    let T := (p.val:ℂ)^(-(s:ℂ))
    let v (k : ℕ) := c (p.val^k)*T^k
    have hw (k : ℕ) : f (p.val^k)=v k := weight_prime_power p s k _
    simp_rw [hw]
    have h0 : v 0=1 := by simp [v,c,hm.map_one]
    unfold factor
    split_ifs with hp
    · have hvan (k : ℕ) (hk : k≠0) : v k=0 := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simp [v,c,E,bad hsq p hp j]
      simpa only [h0] using (hasSum_single (0:ℕ) hvan).tsum_eq
    · have hg := good hsq p hp
      have h := hsum.summable.comp_injective (Nat.pow_right_injective p.property.one_lt)
      change Summable (fun k : ℕ ↦ f (p.val^k)) at h
      have hsumv : Summable v := by simpa only [hw] using h
      apply (tsum_of_euler_recurrence v ((trace n p:ℂ)*T) ((p.val:ℂ)*T^2) hsumv h0 ?_ ?_).tsum_eq
      · simp [v,c,E,hg.1]
      · intro k
        dsimp only [v,c,E]
        rw [hg.2 k,hg.1,pow_add T k 2,pow_add T k 1,pow_one]
        push_cast; ring
  simpa only [hloc,hsum.tsum_eq] using hprod

end BSDTunnellEuler

namespace BSDTwoBaseTwists
open BSDCentralValueAlgorithm BSDRankSampling OMATW
private theorem positive_data {n : ℕ} (hn : Squarefree n) (hc : n%8=1 ∨ n%8=2 ∨ n%8=3) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ HasseWeil.HasMeromorphicContinuation (congruentCurve n) L ∧
      ∀ s : ℝ, 2<s → LSeriesSummable ((↑) ∘ (congruentCurve n).LFunction) (s:ℂ) := by
  by_cases h : n%8=2
  · let a := n/2
    have eq : 2*a=n := by dsimp [a]; omega
    have ha : Squarefree a := hn.squarefree_of_dvd ⟨2,by rw [← eq]; ring⟩
    have h4 : a%4=1 := by dsimp [a]; omega
    have ho : Odd a := Nat.odd_iff.mpr (by omega)
    obtain ⟨hd,hL⟩ := even_continuation ha ho h4
    rw [eq] at hL
    refine ⟨_,hd,hL,?_⟩
    intro x hx
    have eqn : ETw 4 (a:ℤ) = congruentCurve n := by
      rw [←eq]; unfold ETw congruentCurve; congr 1 <;> push_cast <;> ring
    rw [← eqn]
    have e : ((↑) ∘ (ETw 4 (a:ℤ)).LFunction : ℕ → ℂ) = fun j ↦ ((twCoeff 4 (a:ℤ) j:ℤ):ℂ) := by
      funext j; simp [Function.comp_apply,coefficients 4 (by decide) (a:ℤ) (Int.squarefree_natCast.mpr ha) (by exact_mod_cast ho) j]
    rw [e]
    exact summable_twist 4 (by decide) (a:ℤ) x (by change 3/2<x; linarith)
  · have h8 : n%8=1 ∨ n%8=3 := by omega
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    obtain ⟨hd,hL⟩ := odd_continuation hn ho h8
    refine ⟨_,hd,hL,?_⟩
    intro x hx
    have eqn : ETw 1 (n:ℤ) = congruentCurve n := by simp [ETw,congruentCurve]
    rw [←eqn]
    have e : ((↑) ∘ (ETw 1 (n:ℤ)).LFunction : ℕ → ℂ) = fun j ↦ ((twCoeff 1 (n:ℤ) j:ℤ):ℂ) := by
      funext j; simp [Function.comp_apply,coefficients 1 (by decide) (n:ℤ) (Int.squarefree_natCast.mpr hn) (by exact_mod_cast ho) j]
    rw [e]
    exact summable_twist 1 (by decide) (n:ℤ) x (by change 3/2<x; linarith)
theorem normalization : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro n hn hsym
  change certificate n ≠ 0 at hsym
  have ho := (certificate_nonzero n).mp hsym
  have hn4 : ¬4∣n := Nat.squarefree_iff_prime_squarefree.mp hn 2 Nat.prime_two
  have hsign : ¬ (n%8=5 ∨ n%8=6 ∨ n%8=7) := by
    intro h
    simp [orderZero,h] at ho
  have hc : n%8=1 ∨ n%8=2 ∨ n%8=3 := by omega
  obtain ⟨L,hd,hL,hs⟩ := positive_data hn hc
  refine ⟨hc,L,⟨fun z _ ↦ hd.analyticAt z, fun x hx ↦ ?_⟩,?_⟩
  · rw [hL.2 x (by change 3/2 < x; linarith)]
    exact BSDTunnellEuler.hasProd hn x (hs x hx)
  · exact (hd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp ((correct_order hn L hL).mp ho)
end BSDTwoBaseTwists

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H1 := BSDTwoBaseTwists.normalization
