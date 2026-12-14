import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R1
import Mathlib

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H2.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R5.H2.R1
-- Same statement as the merged step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R1.H1; its proof is reused unchanged.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R1.H1.lean (via LTS Wiki)

open scoped BigOperators

namespace EulerConvolution

theorem abs_prod_apply_le_pow_of_dvd {ι : Type*} (F : ι → ArithmeticFunction ℤ)
    (S : Finset ι) (k n : ℕ)
    (h : ∀ i ∈ S, ∀ m : ℕ, m ∣ n → |F i m| ≤ (m : ℤ) ^ k) :
    |(∏ i ∈ S, F i) n| ≤ (n : ℤ) ^ (k + S.card) := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    by_cases h1 : n = 1
    · subst n
      simp
    · rw [Finset.prod_empty, ArithmeticFunction.one_apply_ne h1, abs_zero, Finset.card_empty,
        Nat.add_zero]
      exact pow_nonneg (Int.natCast_nonneg n) k
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, ArithmeticFunction.mul_apply,
      ← Nat.add_assoc]
    have hcard : (n.divisorsAntidiagonal.card : ℤ) ≤ (n : ℤ) := by
      rw [← Nat.map_div_right_divisors, Finset.card_map]
      exact_mod_cast Nat.card_divisors_le_self n
    calc
      |∑ a ∈ n.divisorsAntidiagonal, F i a.1 * (∏ j ∈ S, F j) a.2| ≤
          ∑ a ∈ n.divisorsAntidiagonal, |F i a.1 * (∏ j ∈ S, F j) a.2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ n.divisorsAntidiagonal, (n : ℤ) ^ (k + S.card) := by
        apply Finset.sum_le_sum
        intro a ha
        have hab := (Nat.mem_divisorsAntidiagonal.mp ha).1
        have ha₁ : a.1 ∣ n := ⟨a.2, hab.symm⟩
        have ha₂ : a.2 ∣ n := ⟨a.1, by rw [mul_comm, hab]⟩
        have hone : 1 ≤ (a.1 : ℤ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.left_ne_zero_of_mem_divisorsAntidiagonal ha)
        have hleft : |F i a.1| ≤ (a.1 : ℤ) ^ (k + S.card) :=
          (h i (Finset.mem_insert_self _ _) _ ha₁).trans <|
            pow_le_pow_right₀ hone (Nat.le_add_right _ _)
        have hright : |(∏ j ∈ S, F j) a.2| ≤ (a.2 : ℤ) ^ (k + S.card) :=
          ih a.2 fun j hj m hm ↦ h j (Finset.mem_insert_of_mem hj) m (hm.trans ha₂)
        rw [abs_mul, ← hab, Nat.cast_mul, mul_pow]
        exact mul_le_mul hleft hright (abs_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _)
      _ = (n.divisorsAntidiagonal.card : ℤ) * (n : ℤ) ^ (k + S.card) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℤ) * (n : ℤ) ^ (k + S.card) :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg (Int.natCast_nonneg _) _)
      _ = (n : ℤ) ^ (k + S.card + 1) := (pow_succ' _ _).symm

end EulerConvolution

namespace EulerGrowth

open ArithmeticFunction Filter
open scoped BigOperators

private theorem prod_apply_eq_one_on_dvd {ι : Type*} {F : ι → ArithmeticFunction ℤ}
    (S : Finset ι) (n : ℕ)
    (h : ∀ i ∈ S, ∀ m : ℕ, m ∣ n → F i m = (1 : ArithmeticFunction ℤ) m) :
    (∏ i ∈ S, F i) n = (1 : ArithmeticFunction ℤ) n := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, ← one_mul (1 : ArithmeticFunction ℤ), mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hleft := Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal ha)
    have hright := Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal ha)
    rw [h i (Finset.mem_insert_self _ _) a.1 hleft,
      ih a.2 fun j hj m hm ↦ h j (Finset.mem_insert_of_mem hj) m (hm.trans hright)]

private theorem prod_apply_eq_prod_subset_on_dvd {ι : Type*} {F : ι → ArithmeticFunction ℤ}
    {S T : Finset ι} (hST : S ⊆ T) (n : ℕ)
    (h : ∀ i ∈ T, i ∉ S → ∀ m : ℕ, m ∣ n → F i m = (1 : ArithmeticFunction ℤ) m) :
    (∏ i ∈ T, F i) n = (∏ i ∈ S, F i) n := by
  classical
  calc
    (∏ i ∈ T, F i) n = ((∏ i ∈ T \ S, F i) * (∏ i ∈ S, F i)) n := by
      rw [Finset.prod_sdiff hST]
    _ = ((1 : ArithmeticFunction ℤ) * (∏ i ∈ S, F i)) n := by
      simp only [mul_apply]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hadvd := Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal ha)
      rw [prod_apply_eq_one_on_dvd _ a.1 fun i hi m hm ↦
        h i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2 m (hm.trans hadvd)]
    _ = _ := by rw [one_mul]

theorem abs_eulerProduct_apply_le_pow {ι : Type*} (F : ι → ArithmeticFunction ℤ) (k d : ℕ)
    (hM : ∀ i, (F i).IsMultiplicative)
    (hfib : ∀ p : ℕ, p.Prime → ∃ S : Finset ι, S.card ≤ d ∧
      (∀ i ∉ S, ∀ j : ℕ, F i (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) ∧
      (∀ i ∈ S, ∀ j : ℕ, |F i (p ^ j)| ≤ ((p ^ j : ℕ) : ℤ) ^ k))
    (n : ℕ) : |eulerProduct F n| ≤ (n : ℤ) ^ (k + d) := by
  classical
  have hOne : (1 : ArithmeticFunction ℤ).IsMultiplicative := isMultiplicative_one
  have hpoint (n : ℕ) : ∀ᶠ i in cofinite, F i n = (1 : ArithmeticFunction ℤ) n := by
    induction n using Nat.recOnPrimeCoprime with
    | zero => simp
    | prime_pow p j hp =>
      obtain ⟨S, _, hS, _⟩ := hfib p hp
      have hOutside : ∀ᶠ i in cofinite, i ∉ S := S.finite_toSet.compl_mem_cofinite
      exact hOutside.mono fun i hi ↦ hS i hi j
    | coprime a b _ _ hab iha ihb =>
      filter_upwards [iha, ihb] with i ha hb
      rw [(hM i).map_mul_of_coprime hab, hOne.map_mul_of_coprime hab, ha, hb]
  have hprime (p j : ℕ) (hp : p.Prime) :
      |eulerProduct F (p ^ j)| ≤ ((p ^ j : ℕ) : ℤ) ^ (k + d) := by
    obtain ⟨S, hcard, hout, hbound⟩ := hfib p hp
    obtain ⟨T, hT, hST⟩ :=
      ((tendsTo_eulerProduct_of_tendsTo F hpoint (p ^ j)).and (eventually_ge_atTop S)).exists
    have hEq : (∏ i ∈ T, F i) (p ^ j) = (∏ i ∈ S, F i) (p ^ j) := by
      apply prod_apply_eq_prod_subset_on_dvd hST
      intro i _ hi m hm
      obtain ⟨s, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hm
      exact hout i hi s
    rw [← hT, hEq]
    have hProd := EulerConvolution.abs_prod_apply_le_pow_of_dvd F S k (p ^ j) (by
      intro i hi m hm
      obtain ⟨s, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hm
      exact hbound i hi s)
    have hpj : 1 ≤ ((p ^ j : ℕ) : ℤ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero j hp.ne_zero)
    exact hProd.trans (pow_le_pow_right₀ hpj (Nat.add_le_add_left hcard k))
  have hG : (eulerProduct F).IsMultiplicative := isMultiplicative_eulerProduct F hM
  induction n using Nat.recOnPrimeCoprime with
  | zero =>
    rw [ArithmeticFunction.map_zero, abs_zero]
    exact pow_nonneg (Int.natCast_nonneg 0) _
  | prime_pow p j hp => exact hprime p j hp
  | coprime a b _ _ hab iha ihb =>
    rw [hG.map_mul_of_coprime hab, abs_mul, Nat.cast_mul, mul_pow]
    exact mul_le_mul iha ihb (abs_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _)

end EulerGrowth

namespace PowerSeries

private theorem abs_le_pow_of_quadratic_recurrence (a b q : ℤ) (c : ℕ → ℤ)
    (hq : 2 ≤ q) (ha : |a| ≤ q ^ 2) (hb : |b| ≤ q)
    (hzero : c 0 = 1) (hone : c 1 = a)
    (hrec : ∀ n, c (n + 2) = a * c (n + 1) - b * c n) (k : ℕ) :
    |c k| ≤ q ^ (3 * k) := by
  have hq0 : 0 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hbase : 1 ≤ q ^ 3 := one_le_pow₀ hq1
  have hsum : q ^ 2 + q ≤ q ^ 3 := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg q)
    have h₂ := mul_nonneg hq0 (sub_nonneg.mpr hq1)
    nlinarith only [h₁, h₂]
  have hq2 : q ^ 2 ≤ q ^ 3 := (le_add_of_nonneg_right hq0).trans hsum
  have hpair (n : ℕ) : |c n| ≤ (q ^ 3) ^ n ∧ |c (n + 1)| ≤ (q ^ 3) ^ (n + 1) := by
    induction n with
    | zero => exact ⟨by simp [hzero], by simpa [hone] using ha.trans hq2⟩
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        change |c (n + 2)| ≤ (q ^ 3) ^ (n + 2)
        have hprev : |c n| ≤ (q ^ 3) ^ (n + 1) :=
          ih.1.trans (pow_le_pow_right₀ hbase (Nat.le_succ n))
        calc
          |c (n + 2)| = |a * c (n + 1) - b * c n| := by rw [hrec]
          _ ≤ |a| * |c (n + 1)| + |b| * |c n| := by
            simpa only [sub_zero, zero_sub, abs_neg, abs_mul] using
              abs_sub_le (a * c (n + 1)) 0 (b * c n)
          _ ≤ q ^ 2 * (q ^ 3) ^ (n + 1) + q * (q ^ 3) ^ (n + 1) := by
            exact add_le_add (mul_le_mul ha ih.2 (abs_nonneg _) (sq_nonneg q))
              (mul_le_mul hb hprev (abs_nonneg _) hq0)
          _ = (q ^ 2 + q) * (q ^ 3) ^ (n + 1) := by rw [add_mul]
          _ ≤ q ^ 3 * (q ^ 3) ^ (n + 1) := mul_le_mul_of_nonneg_right hsum (by positivity)
          _ = (q ^ 3) ^ (n + 2) := (pow_succ' (q ^ 3) (n + 1)).symm
  simpa only [pow_mul] using (hpair k).1

theorem coeff_invOfUnit_quadratic_abs_le (a b q : ℤ)
    (hq : 2 ≤ q) (ha : |a| ≤ q ^ 2) (hb : |b| ≤ q) (k : ℕ) :
    |coeff k (invOfUnit (1 - C a * X + C b * X ^ 2) 1)| ≤ q ^ (3 * k) := by
  let p : PowerSeries ℤ := 1 - C a * X + C b * X ^ 2
  let f := invOfUnit p 1
  change |coeff k f| ≤ q ^ (3 * k)
  have hconst : constantCoeff p = ((1 : ℤˣ) : ℤ) := by simp [p]
  have hprod : f - C a * (X * f) + C b * (X ^ 2 * f) = 1 := by
    simpa only [p, add_mul, sub_mul, one_mul, mul_assoc] using mul_invOfUnit p 1 hconst
  have hzero : coeff 0 f = 1 := by simp [f, coeff_zero_eq_constantCoeff]
  have hone : coeff 1 f = a := by
    have h := congrArg (coeff 1) hprod
    have hshift : coeff 1 (X * f) = coeff 0 f := coeff_succ_X_mul 0 f
    have hshift₂ : coeff 1 (X ^ 2 * f) = 0 := by
      rw [coeff_X_pow_mul', if_neg (by decide : ¬ (2 : ℕ) ≤ 1)]
    simp only [map_add, map_sub, coeff_C_mul, hshift, hshift₂, hzero, mul_one, mul_zero,
      add_zero, coeff_one, Nat.one_ne_zero, if_false] at h
    exact sub_eq_zero.mp h
  have hrec (n : ℕ) : coeff (n + 2) f = a * coeff (n + 1) f - b * coeff n f := by
    have h := congrArg (coeff (n + 2)) hprod
    have hshift : coeff (n + 2) (X * f) = coeff (n + 1) f := coeff_succ_X_mul (n + 1) f
    have hn : n + 2 ≠ 0 := by omega
    simp only [map_add, map_sub, coeff_C_mul, hshift, coeff_X_pow_mul, coeff_one, hn, if_false] at h
    linarith only [h]
  exact abs_le_pow_of_quadratic_recurrence a b q (fun n ↦ coeff n f) hq ha hb hzero hone hrec k

end PowerSeries

namespace WeierstrassCurve

private theorem card_affine_points_le {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (W : Affine F) : Nat.card W.Point ≤ Nat.card F ^ 2 + 1 := by
  let e : W.Point → Option (F × F)
    | .zero => none
    | .some x y _ => some (x, y)
  have he : Function.Injective e := by
    rintro (_ | ⟨x, y, _⟩) (_ | ⟨x', y', _⟩) h
    · rfl
    · contradiction
    · contradiction
    · simpa only [e, Option.some.injEq, Prod.mk.injEq, Affine.Point.some.injEq] using h
  simpa only [Finite.card_option, Nat.card_prod, pow_two] using Nat.card_le_card_of_injective e he

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)

theorem localPowerSeries_coeff_abs_le [Finite (IsLocalRing.ResidueField R)] (k : ℕ) :
    |PowerSeries.coeff k (W.localPowerSeries R)| ≤
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) ^ (3 * k) := by
  classical
  let F := IsLocalRing.ResidueField R
  let q : ℤ := Nat.card F
  let c : ℤ := Nat.card ((W.minimal R).reduction R).toAffine.Point
  have hqNat : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq : 2 ≤ q := by
    dsimp only [q]
    exact_mod_cast hqNat
  have hcUp : c ≤ q ^ 2 + 1 := by
    dsimp only [c, q]
    exact_mod_cast card_affine_points_le ((W.minimal R).reduction R).toAffine
  have hcLow : 0 ≤ c := by
    dsimp only [c]
    positivity
  have hq01 : 0 ≤ q - 1 := by omega
  have hq02 : 0 ≤ q - 2 := by omega
  have hqnonneg : 0 ≤ q := by omega
  have hqSq : 1 ≤ q ^ 2 := one_le_pow₀ (by omega)
  have ha : |q + 1 - c| ≤ q ^ 2 := by
    apply abs_le.mpr
    constructor
    · linarith only [hcUp, hq]
    · nlinarith only [hcLow, mul_nonneg hq01 hq02, hq]
  change |PowerSeries.coeff k (W.localPowerSeries R)| ≤ q ^ (3 * k)
  unfold localPowerSeries localPolynomial
  split_ifs
  · simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    exact PowerSeries.coeff_invOfUnit_quadratic_abs_le (q + 1 - c) q q hq ha
      (abs_of_nonneg hqnonneg).le k
  · simpa using PowerSeries.coeff_invOfUnit_quadratic_abs_le 1 0 q hq
      (by simpa using hqSq) (by simpa using hqnonneg) k
  · simpa [sub_eq_add_neg] using PowerSeries.coeff_invOfUnit_quadratic_abs_le (-1) 0 q hq
      (by simpa using hqSq) (by simpa using hqnonneg) k
  · simpa using PowerSeries.coeff_invOfUnit_quadratic_abs_le 0 0 q hq
      (by simpa using sq_nonneg q) (by simpa using hqnonneg) k

theorem localEulerFactor_abs_le [Finite (IsLocalRing.ResidueField R)] (n : ℕ) :
    |W.localEulerFactor R n| ≤ (n : ℤ) ^ 3 := by
  let q := Nat.card (IsLocalRing.ResidueField R)
  have hq : 1 < q := Finite.one_lt_card
  change |ArithmeticFunction.ofPowerSeries q (W.localPowerSeries R) n| ≤ (n : ℤ) ^ 3
  by_cases hn : ∃ k : ℕ, q ^ k = n
  · obtain ⟨k, rfl⟩ := hn
    rw [ArithmeticFunction.ofPowerSeries_apply_pow hq]
    simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm k 3] using W.localPowerSeries_coeff_abs_le R k
  · rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn]
    simpa only [Pi.zero_apply, abs_zero] using (show (0 : ℤ) ≤ (n : ℤ) ^ 3 by positivity)

end WeierstrassCurve

open scoped algebraMap

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem residueMap_eq_zero_iff (x : R) :
    IsLocalRing.residue (v.adicCompletionIntegers K)
      (algebraMap R (v.adicCompletionIntegers K) x) = 0 ↔ x ∈ v.asIdeal := by
  rw [← not_iff_not]
  change IsLocalRing.residue (v.adicCompletionIntegers K)
    (algebraMap R (v.adicCompletionIntegers K) x) ≠ 0 ↔ x ∉ v.asIdeal
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, adicCompletionIntegers.isUnit_iff_valued_eq_one]
  change Valued.v ((algebraMap R K x : K) : v.adicCompletion K) = 1 ↔ x ∉ v.asIdeal
  have hv : Valued.v ((algebraMap R K x : K) : v.adicCompletion K) =
      v.valuation K (algebraMap R K x) :=
    v.valuedAdicCompletion_eq_valuation' (algebraMap R K x)
  rw [hv]
  exact v.valuation_eq_one_iff_notMem

theorem ker_adicCompletionResidueMap :
    RingHom.ker ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap R (v.adicCompletionIntegers K))) = v.asIdeal := by
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, v.residueMap_eq_zero_iff]

theorem liesOver_span_of_charP {p : ℕ}
    [CharP (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) p] :
    v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
  let A := v.adicCompletionIntegers K
  let ρ := (IsLocalRing.residue A).comp (algebraMap R A)
  refine ⟨?_⟩
  ext z
  rw [Ideal.mem_span_singleton, Ideal.mem_under,
    ← v.residueMap_eq_zero_iff (K := K) (algebraMap ℤ R z)]
  rw [algebraMap_int_eq]
  change (p : ℤ) ∣ z ↔ ρ (z : R) = 0
  rw [map_intCast, CharP.intCast_eq_zero_iff]

theorem exists_residue_card_eq_prime_pow_liesOver
    [Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))] :
    ∃ (p : ℕ) (f : ℕ+), p.Prime ∧
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = p ^ (f : ℕ) ∧
      v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers K)
  let := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  let := hp
  obtain ⟨f, hp', hf⟩ := FiniteField.card k p
  refine ⟨p, f, hp', ?_, v.liesOver_span_of_charP (K := K)⟩
  rw [← Nat.card_eq_fintype_card] at hf
  exact hf

end IsDedekindDomain.HeightOneSpectrum

open scoped algebraMap Topology

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem adicCompletionResidueMap_surjective :
    Function.Surjective ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap R (v.adicCompletionIntegers K))) := by
  classical
  let A := v.adicCompletionIntegers K
  let ρ := (IsLocalRing.residue A).comp (algebraMap R A)
  intro y
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := A) y
  have hnbhd : {z : v.adicCompletion K | Valued.v (z - a.1) < 1} ∈ 𝓝 a.1 := by
    refine Valued.mem_nhds.2 ⟨1, ?_⟩
    intro z hz
    simpa only [Set.mem_ofPred_eq, Units.val_one, Valuation.restrict_lt_one_iff] using hz
  obtain ⟨x, hx⟩ := (v.denseRange_algebraMap (K := K)).mem_nhds hnbhd
  change Valued.v (algebraMap K (v.adicCompletion K) x - a.1) < 1 at hx
  have hva : Valued.v a.1 ≤ 1 := a.2
  have hvx : Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1 := by
    calc
      _ = Valued.v ((algebraMap K (v.adicCompletion K) x - a.1) + a.1) := by
        rw [sub_add_cancel]
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) x - a.1)) (Valued.v a.1) :=
        Valued.v.map_add _ _
      _ ≤ 1 := max_le hx.le hva
  let b : A := ⟨algebraMap K (v.adicCompletion K) x, hvx⟩
  have hab : IsLocalRing.residue A b = IsLocalRing.residue A a := by
    rw [← sub_eq_zero, ← map_sub]
    by_contra h
    have hu : IsUnit (b - a) := (IsLocalRing.residue_ne_zero_iff_isUnit (R := A) (b - a)).1 h
    have hv : Valued.v (b - a).1 = 1 :=
      (adicCompletionIntegers.isUnit_iff_valued_eq_one (K := K) (v := v)).1 hu
    exact hx.ne hv
  have hvx' : v.valuation K x ≤ 1 := by
    have hval : Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
      v.valuedAdicCompletion_eq_valuation' x
    rwa [← hval]
  obtain ⟨n, d, hxd⟩ := v.exists_primeCompl_mul_eq_of_integer x hvx'
  have hbd : b * algebraMap R A d.1 = algebraMap R A n := by
    apply Subtype.ext
    have h := congrArg (algebraMap K (v.adicCompletion K)) hxd
    rw [map_mul] at h
    exact h
  have hres : IsLocalRing.residue A b * ρ d.1 = ρ n := by
    change IsLocalRing.residue A b * IsLocalRing.residue A (algebraMap R A d.1) =
      IsLocalRing.residue A (algebraMap R A n)
    rw [← map_mul, hbd]
  let := Ideal.Quotient.field v.asIdeal
  have hdq : Ideal.Quotient.mk v.asIdeal d.1 ≠ 0 :=
    fun hz ↦ d.2 (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal d.1)⁻¹
  let φ := Ideal.Quotient.lift v.asIdeal ρ fun z hz ↦
    (v.residueMap_eq_zero_iff (K := K) z).2 hz
  have hde : ρ d.1 * ρ e = 1 := by
    change φ (Ideal.Quotient.mk v.asIdeal d.1) * φ (Ideal.Quotient.mk v.asIdeal e) = 1
    rw [← map_mul, he, mul_inv_cancel₀ hdq, map_one]
  use n * e
  change ρ (n * e) = IsLocalRing.residue A a
  rw [map_mul, ← hres, mul_assoc, hde, mul_one, hab]

theorem completionResidueEquiv :
    Nonempty ((R ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  rw [← v.ker_adicCompletionResidueMap (K := K)]
  exact ⟨RingHom.quotientKerEquivOfSurjective (v.adicCompletionResidueMap_surjective (K := K))⟩

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

open NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem finite_adicCompletionResidueField : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  obtain ⟨e⟩ := v.completionResidueEquiv (K := K)
  exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) e.toEquiv

end IsDedekindDomain.HeightOneSpectrum

namespace WeierstrassCurve

section LocalField

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)

theorem localEulerFactor_isMultiplicative : (W.localEulerFactor R).IsMultiplicative := by
  have h₁ : (W.localPowerSeries R).constantCoeff = 1 := by
    simp [localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  change (ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
    (W.localPowerSeries R)).IsMultiplicative
  rcases finite_or_infinite (IsLocalRing.ResidueField R) with h | h
  · let : Finite (IsLocalRing.ResidueField R) := h
    let := Fintype.ofFinite (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
      (by simpa only [Nat.card_eq_fintype_card] using
        FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)) _ h₁
  · let : Infinite (IsLocalRing.ResidueField R) := h
    rw [Nat.card_eq_zero_of_infinite]
    have hunit : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      simp [ArithmeticFunction.ofPowerSeries, h₁]
    rw [hunit]
    exact ArithmeticFunction.isMultiplicative_one

end LocalField

section NumberField

open ArithmeticFunction IsDedekindDomain NumberField

variable {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)

theorem LFunction_isMultiplicative : W.LFunction.IsMultiplicative := by
  unfold LFunction
  exact isMultiplicative_eulerProduct _ fun p ↦
    (W.baseChange (p.adicCompletion K)).localEulerFactor_isMultiplicative
      (p.adicCompletionIntegers K)

theorem LFunction_apply_one : W.LFunction 1 = 1 :=
  W.LFunction_isMultiplicative.map_one

end NumberField

end WeierstrassCurve

/-! The local Euler factors above a rational prime are indexed by a finite fiber. -/

namespace WeierstrassCurve

open IsDedekindDomain NumberField
open scoped BigOperators

variable {K : Type*} [Field K] [NumberField K]

theorem exists_rationalPrimeFiber (p : ℕ) (hp : p.Prime) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S.card ≤ Module.finrank ℚ K ∧
      ∀ v, v ∈ S ↔ v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
  classical
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP0 : P ≠ ⊥ := by simp [P, hp.ne_zero]
  let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  let : P.IsMaximal := (inferInstance : P.IsPrime).isMaximal hP0
  let toPlace (q : P.primesOver (𝓞 K)) : HeightOneSpectrum (𝓞 K) :=
    ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver hP0 q.2⟩
  refine ⟨Finset.univ.image toPlace, ?_, ?_⟩
  · calc
      (Finset.univ.image toPlace).card ≤ (Finset.univ : Finset (P.primesOver (𝓞 K))).card :=
        Finset.card_image_le
      _ = ∑ _q : P.primesOver (𝓞 K), (1 : ℕ) := Finset.card_eq_sum_ones _
      _ ≤ ∑ q : P.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
        apply Finset.sum_le_sum
        intro q _
        exact Nat.succ_le_of_lt (Nat.mul_pos (q.1.ramificationIdx_pos ℤ) (q.1.inertiaDeg_pos ℤ))
      _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
      _ = Module.finrank ℚ K := RingOfIntegers.rank K
  · intro v
    change v ∈ Finset.univ.image toPlace ↔ v.asIdeal.LiesOver P
    rw [Finset.mem_image]
    constructor
    · rintro ⟨q, _, rfl⟩
      exact q.2.2
    · intro hv
      let q : P.primesOver (𝓞 K) := ⟨v.asIdeal, v.isPrime, hv⟩
      exact ⟨q, Finset.mem_univ q, HeightOneSpectrum.ext rfl⟩

variable (W : WeierstrassCurve K)

private theorem eulerFactor_eq_one_of_not_liesOver
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : ¬v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))) (j : ℕ) :
    ((W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
  let κ := IsLocalRing.ResidueField (v.adicCompletionIntegers K)
  let : Finite κ := v.finite_adicCompletionResidueField
  let f := (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  change ArithmeticFunction.ofPowerSeries (Nat.card κ) f (p ^ j) = _
  by_cases hj : j = 0
  · subst j
    simp [f, localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  have hpj : p ^ j ≠ 1 := (one_lt_pow' hp.one_lt hj).ne'
  have hq : 1 < Nat.card κ := Finite.one_lt_card
  obtain ⟨l, e, hl, hcard, hover⟩ := v.exists_residue_card_eq_prime_pow_liesOver (K := K)
  have hq_eq : Nat.card κ = l ^ (e : ℕ) := hcard
  have hnot : ¬∃ k : ℕ, (Nat.card κ) ^ k = p ^ j := by
    rintro ⟨k, hk⟩
    rw [hq_eq, ← pow_mul] at hk
    have he : (e : ℕ) * k ≠ 0 := by
      intro h
      apply hpj
      simpa only [h, pow_zero] using hk.symm
    have hdiv : l ∣ p ^ j := by
      rw [← hk]
      exact dvd_pow_self l he
    have heq : l = p := Nat.prime_eq_prime_of_dvd_pow hl hp hdiv
    exact hv (by simpa only [heq] using hover)
  rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hnot,
    Pi.zero_apply, ArithmeticFunction.one_apply_ne hpj]

theorem numberFieldEulerFactor_primeFiber (p : ℕ) (hp : p.Prime) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S.card ≤ Module.finrank ℚ K ∧
      (∀ v ∉ S, ∀ j : ℕ, ((W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) (p ^ j) =
        (1 : ArithmeticFunction ℤ) (p ^ j)) ∧
      (∀ v ∈ S, ∀ j : ℕ, |((W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) (p ^ j)| ≤ ((p ^ j : ℕ) : ℤ) ^ 3) := by
  obtain ⟨S, hS, hmem⟩ := exists_rationalPrimeFiber (K := K) p hp
  refine ⟨S, hS, ?_, ?_⟩
  · intro v hv j
    exact W.eulerFactor_eq_one_of_not_liesOver v hp
      (fun h ↦ hv ((hmem v).mpr h)) j
  · intro v _ j
    let := v.finite_adicCompletionResidueField
    exact (W.baseChange (v.adicCompletion K)).localEulerFactor_abs_le
      (v.adicCompletionIntegers K) (p ^ j)

theorem LFunction_abs_le_pow (n : ℕ) :
    |W.LFunction n| ≤ (n : ℤ) ^ (Module.finrank ℚ K + 3) := by
  have hM (v : HeightOneSpectrum (𝓞 K)) : ((W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)).IsMultiplicative :=
    (W.baseChange (v.adicCompletion K)).localEulerFactor_isMultiplicative
      (v.adicCompletionIntegers K)
  change |ArithmeticFunction.eulerProduct (fun v : HeightOneSpectrum (𝓞 K) ↦ ((W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K))) n| ≤ _
  rw [Nat.add_comm (Module.finrank ℚ K) 3]
  exact EulerGrowth.abs_eulerProduct_apply_le_pow (fun v : HeightOneSpectrum (𝓞 K) ↦ ((W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)))
    3 (Module.finrank ℚ K) hM W.numberFieldEulerFactor_primeFiber n

theorem LFunction_norm_le_pow (n : ℕ) :
    ‖(W.LFunction n : ℂ)‖ ≤ (n : ℝ) ^ (Module.finrank ℚ K + 3) := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast W.LFunction_abs_le_pow n

end WeierstrassCurve

namespace BSDCentralOrder

open Filter Set
open scoped Topology

private theorem order_at_one_ne_top_of_real_limit {L : ℂ → ℂ}
    (hL : Meromorphic L) (h : Tendsto (fun t : ℝ ↦ L (t : ℂ)) atTop (𝓝 (1 : ℂ))) :
    meromorphicOrderAt L 1 ≠ ⊤ := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp (h.eventually_ne one_ne_zero)
  let a : ℝ := r + 1
  have ha : r < a := lt_add_one r
  have hright : ∀ᶠ t in 𝓝[>] a, a < t := self_mem_nhdsWithin
  have hcast : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] a) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact hright.mono fun _ ht ↦ Complex.ofReal_injective.ne ht.ne'
  apply hL.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨(a : ℂ), ?_⟩ 1
  intro htop
  obtain ⟨t, htzero, ht⟩ := ((hcast.eventually (meromorphicOrderAt_eq_top_iff.mp htop)).and
    hright).exists
  exact hr t (ha.trans ht).le htzero

private theorem continuation_order_ne_top {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation W L)
    (hconv : LSeries.abscissaOfAbsConv (fun n ↦ (W.LFunction n : ℂ)) < ⊤) :
    meromorphicOrderAt L 1 ≠ ⊤ := by
  have hlimit : Tendsto (fun t : ℝ ↦ W.LSeries (t : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    change Tendsto (fun t : ℝ ↦ LSeries (fun n ↦ (W.LFunction n : ℂ)) (t : ℂ)) atTop
      (𝓝 (1 : ℂ))
    let f : ℕ → ℂ := fun n ↦ (W.LFunction n : ℂ)
    have hf : f 1 = (1 : ℂ) := by
      change (W.LFunction 1 : ℂ) = 1
      rw [W.LFunction_apply_one, Int.cast_one]
    have ht : Tendsto (fun t : ℝ ↦ LSeries f (t : ℂ)) atTop (𝓝 (f 1)) :=
      LSeries.tendsto_atTop hconv
    rw [hf] at ht
    exact ht
  apply order_at_one_ne_top_of_real_limit hL.1 (hlimit.congr' ?_)
  filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with t ht
  exact (hL.2 t (by simpa using ht)).symm

theorem ellipticLSeries_summable_degree_add_five {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) :
    LSeriesSummable (fun n ↦ (W.LFunction n : ℂ)) ((Module.finrank ℚ K + 5 : ℕ) : ℂ) := by
  let d := Module.finrank ℚ K
  refine LSeriesSummable_of_le_const_mul_rpow (x := (d : ℝ) + 4) ?_ ?_
  · change (d : ℝ) + 4 < ((d + 5 : ℕ) : ℂ).re
    rw [Complex.natCast_re, Nat.cast_add, Nat.cast_ofNat]
    linarith
  · refine ⟨1, fun n _ ↦ ?_⟩
    rw [one_mul, show (d : ℝ) + 4 - 1 = ((d + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    exact W.LFunction_norm_le_pow n

theorem central_order_ne_top {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation W L) :
    meromorphicOrderAt L 1 ≠ ⊤ :=
  continuation_order_ne_top hL
    ((ellipticLSeries_summable_degree_add_five W).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))

end BSDCentralOrder

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H2_R1.H1 := by
  intro K _ _ _ E _ L hL
  exact BSDCentralOrder.central_order_ne_top hL
