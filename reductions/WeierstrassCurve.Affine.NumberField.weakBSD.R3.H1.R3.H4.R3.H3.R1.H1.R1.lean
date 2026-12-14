import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R3.H3.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R3.H3.R1.H1
-- Credit: @Eloitor

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R3_H3_R1_H1_R1


/- Normalize the hyper-Bessel theta sum by multiplying by the positive
argument. The two remaining arithmetic statements ask only for vanishing
two-by-two determinants at rational points. Neither involves a choice of
root number, a continuation, or the complex functional equation. -/

open MeasureTheory Set Filter Asymptotics Complex NumberField
open scoped Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K → E.j = 0 →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    ∃ c : ℝ, 0 < c ∧
      let T := fun x : ℝ ↦ (x : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * (c * x)) : ℂ)
      ∀ p q : ℚ, 0 < p → 0 < q →
        T (1 / (p : ℝ)) * T q = T (1 / (q : ℝ)) * T p

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K → E.j = 1728 →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    ∃ c : ℝ, 0 < c ∧
      let T := fun x : ℝ ↦ (x : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * (c * x)) : ℂ)
      ∀ p q : ℚ, 0 < p → 0 < q →
        T (1 / (p : ℝ)) * T q = T (1 / (q : ℝ)) * T p

/- The following estimates and Mellin transform computations are due to
@csjune in the critical-strip reduction. They apply over every number field. -/
section
open MeasureTheory Finset Set Filter Asymptotics Complex ArithmeticFunction WeierstrassCurve
  NumberField IsDedekindDomain Polynomial
open scoped MatrixGroups ModularForm Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L869-L1946 (via LTS Wiki)
lemma equationFiber_natCard_le_two {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) (x : F) :
    Nat.card {y : F // W.Equation x y} ≤ 2 := by
  let p : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree <;> norm_num
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  rw [show Nat.card {y : F // W.Equation x y} = Set.ncard {y : F | W.Equation x y} from rfl]
  have hset : {y : F | W.Equation x y} = p.rootSet F := by
    ext y
    rw [Polynomial.mem_rootSet_of_ne hp0, aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self,
      Polynomial.map_id, Set.mem_setOf_eq, WeierstrassCurve.Affine.equation_iff]
    dsimp [p]
    simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    constructor <;> intro h <;> linear_combination h
  rw [hset]
  exact (Polynomial.ncard_rootSet_le p F).trans hdeg.le

lemma natCard_point_bounds {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  letI : Fintype F := Fintype.ofFinite F
  let encode : W.Point → Option {xy : F × F // W.Equation xy.1 xy.2}
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  have hinj : Function.Injective encode := by
    intro P Q h
    cases P <;> cases Q <;> simp_all [encode]
  letI : Finite W.Point := Finite.of_injective encode hinj
  let eqv : {xy : F × F // W.Equation xy.1 xy.2} ≃ Σ x : F, {y : F // W.Equation x y} :=
    { toFun := fun xy ↦ ⟨xy.1.1, xy.1.2, xy.2⟩
      invFun := fun xy ↦ ⟨(xy.1, xy.2.1), xy.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨@Nat.card_pos W.Point ⟨.zero⟩ _, ?_⟩
  calc
    Nat.card W.Point ≤ Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := Finite.card_option
    _ = (∑ x : F, Nat.card {y : F // W.Equation x y}) + 1 := by
      rw [Nat.card_congr eqv, Nat.card_sigma]
    _ ≤ (∑ _x : F, 2) + 1 := by
      gcongr with x
      exact equationFiber_natCard_le_two W x
    _ = 2 * Nat.card F + 1 := by simp [Nat.card_eq_fintype_card, mul_comm]

lemma powerSeries_inv_quad_bound {a b q : ℤ} (hq : 1 ≤ q) (ha : |a| ≤ q) (hb : |b| ≤ q)
    (F : PowerSeries ℤ)
    (hF : F * ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1) :
    ∀ m : ℕ, |F.coeff m| ≤ (2 * q) ^ m := by
  have hpoly : ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) =
      1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]
  rw [hpoly] at hF
  have h0 : F.coeff 0 = 1 := by
    have hc := congrArg (PowerSeries.coeff 0) hF
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [mul_add, mul_sub, mul_one, map_add, map_sub, map_mul] using hc
  have hmul1 : ∀ k : ℕ, (F * (PowerSeries.C a * PowerSeries.X)).coeff (k + 1) = a * F.coeff k := by
    intro k
    have : F * (PowerSeries.C a * PowerSeries.X) = (PowerSeries.C a * F) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
  have hmul2_one : (F * (PowerSeries.C b * PowerSeries.X ^ 2)).coeff 1 = 0 := by
    have : F * (PowerSeries.C b * PowerSeries.X ^ 2) =
        ((PowerSeries.C b * F) * PowerSeries.X) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have hmul2 : ∀ k : ℕ, (F * (PowerSeries.C b * PowerSeries.X ^ 2)).coeff (k + 2) = b * F.coeff k := by
    intro k
    have : F * (PowerSeries.C b * PowerSeries.X ^ 2) =
        ((PowerSeries.C b * F) * PowerSeries.X) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | n
    · rw [h0]; simp
    · have h1 := congrArg (PowerSeries.coeff 1) hF
      rw [mul_add, mul_sub, mul_one, map_add, map_sub, hmul1 0, hmul2_one, add_zero, h0, mul_one,
        PowerSeries.coeff_one, if_neg one_ne_zero] at h1
      have hF1 : F.coeff 1 = a := sub_eq_zero.mp h1
      rw [hF1, pow_one]; linarith
    · have hn := congrArg (PowerSeries.coeff (n + 2)) hF
      rw [mul_add, mul_sub, mul_one, map_add, map_sub, hmul1 (n + 1), hmul2 n,
        PowerSeries.coeff_one, if_neg (by omega)] at hn
      have hrec : F.coeff (n + 2) = a * F.coeff (n + 1) + (-b) * F.coeff n := by linarith
      have ih1 : |F.coeff (n + 1)| ≤ (2 * q) ^ (n + 1) := ih (n + 1) (by omega)
      have ih0 : |F.coeff n| ≤ (2 * q) ^ n := ih n (by omega)
      have hpow0 : 0 ≤ (2 * q) ^ n := pow_nonneg (by linarith) n
      have hpow1 : 0 ≤ (2 * q) ^ (n + 1) := pow_nonneg (by linarith) (n + 1)
      rw [hrec]
      calc
        |a * F.coeff (n + 1) + (-b) * F.coeff n|
            ≤ |a * F.coeff (n + 1)| + |(-b) * F.coeff n| := abs_add_le _ _
        _ = |a| * |F.coeff (n + 1)| + |b| * |F.coeff n| := by rw [abs_mul, abs_mul, abs_neg]
        _ ≤ q * (2 * q) ^ (n + 1) + q * (2 * q) ^ n :=
          add_le_add (mul_le_mul ha ih1 (abs_nonneg _) (by linarith))
            (mul_le_mul hb ih0 (abs_nonneg _) (by linarith))
        _ = (2 * q ^ 2 + q) * (2 * q) ^ n := by rw [pow_succ]; ring
        _ ≤ (4 * q ^ 2) * (2 * q) ^ n := mul_le_mul_of_nonneg_right (by nlinarith) hpow0
        _ = (2 * q) ^ (n + 2) := by rw [pow_add]; ring

lemma localPowerSeries_coeff_bound {R V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field V] [Algebra R V] [IsFractionRing R V]
    [Finite (IsLocalRing.ResidueField R)] (W : WeierstrassCurve V) (m : ℕ) :
    |(((W.localPowerSeries R).coeff m : ℤ) : ℝ)| ≤
      (2 * (Nat.card (IsLocalRing.ResidueField R) : ℝ)) ^ m := by
  classical
  let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
  have hq_pos : 0 < Nat.card (IsLocalRing.ResidueField R) :=
    Nat.card_pos (α := IsLocalRing.ResidueField R)
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hFp : W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 := by
    have hc : PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by
      unfold localPolynomial
      split_ifs <;> simp
    exact PowerSeries.invOfUnit_mul _ _ hc
  suffices hint : |(W.localPowerSeries R).coeff m| ≤ (2 * q) ^ m by
    exact_mod_cast hint
  obtain ⟨a, b, ha, hb, hp⟩ : ∃ a b : ℤ, |a| ≤ q ∧ |b| ≤ q ∧
      W.localPolynomial R = 1 - C a * X + C b * X ^ 2 := by
    unfold localPolynomial
    split_ifs with hg hm hm'
    · let C' := ((W.minimal R).reduction R).toAffine
      obtain ⟨hlo, hhi⟩ := natCard_point_bounds C'
      refine ⟨q + 1 - (Nat.card C'.Point : ℤ), q, ?_, ?_, rfl⟩
      · rw [abs_le]
        dsimp [q] at *
        constructor <;> omega
      · rw [abs_of_nonneg (by linarith)]
    · refine ⟨1, 0, by rw [abs_one]; exact hq, by simp; linarith, by simp⟩
    · refine ⟨-1, 0, by simp [hq], by simp; linarith, ?_⟩
      ext k; rcases k with _ | _ | k <;> simp
    · refine ⟨0, 0, by simp; linarith, by simp; linarith, by simp⟩
  rw [hp] at hFp
  exact powerSeries_inv_quad_bound hq ha hb _ hFp m

lemma comap_maximalIdeal_adicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap (𝓞 K) K x : K) : v.adicCompletion K) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

lemma adicCompletionIntegers_residueField_equiv {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty ((𝓞 K ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) := by
  refine ⟨RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
    (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v).symm)) ⟨?_, ?_⟩⟩
  · exact Ideal.quotientMap_injective' (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hball : {z : v.adicCompletion K | Valued.v (z - (x : v.adicCompletion K)) < 1} ∈
        nhds (x : v.adicCompletion K) := by
      rw [Valued.mem_nhds]
      exact ⟨1, fun z hz ↦ by simpa using hz⟩
    obtain ⟨w, hwball, z, rfl⟩ :=
      mem_closure_iff_nhds.mp ((v.denseRange_algebraMap K) (x : v.adicCompletion K)) _ hball
    rw [Set.mem_setOf_eq] at hwball
    have hz1 : v.valuation K z ≤ 1 := by
      rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
        (v.valuedAdicCompletion_eq_valuation' z).symm]
      calc Valued.v (algebraMap K (v.adicCompletion K) z)
          = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
              + (x : v.adicCompletion K)) := by ring_nf
        _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
              (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
        _ ≤ 1 := max_le hwball.le x.2
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine Ideal.Quotient.eq.mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      (WithZero (Multiplicative ℤ))))).mpr ?_
    have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
        algebraMap (𝓞 K) (v.adicCompletion K) a) < 1 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), ← map_sub,
        show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap (𝓞 K) K a)) =
          v.valuation K (z - algebraMap (𝓞 K) K a) from v.valuedAdicCompletion_eq_valuation' _,
        Valuation.map_sub_swap]
      simpa using ha
    rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    calc Valued.v ((x : v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) a)
        = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
            + (algebraMap K (v.adicCompletion K) z - algebraMap (𝓞 K) (v.adicCompletion K) a)) := by
          ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

lemma local_card_eq_norm {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm := by
  obtain ⟨e⟩ := adicCompletionIntegers_residueField_equiv v
  exact Nat.card_congr e.symm.toEquiv

lemma prime_norm_sq_summable (K : Type*) [Field K] [NumberField K] :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ 2)⁻¹) := by
  classical
  let A : ℕ → ℂ := fun n ↦ Nat.card {I : Ideal (𝓞 K) | I.absNorm = n}
  have hn : ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * dedekindZeta K x ≠ 0 :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  obtain ⟨x, hx, hx2⟩ :=
    (hn.and ((eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds)).exists
  have hxS : LSeriesSummable A x := by
    by_contra h
    exact hx (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable A x h))
  have htS : LSeriesSummable A (2 : ℝ) := hxS.of_re_le_re hx2.le
  have hnorm := summable_norm_iff.mpr htS
  let F : Ideal (𝓞 K) → ℝ := fun I ↦ ((I.absNorm : ℝ) ^ 2)⁻¹
  have hId : Summable F := by
    apply (summable_partition (f := F) (s := fun n : ℕ ↦ {I | I.absNorm = n})
      (fun I ↦ by dsimp [F]; positivity)
      (fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩)).mpr
    have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) | I.absNorm = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    constructor
    · intro n
      letI : Fintype {I : Ideal (𝓞 K) | I.absNorm = n} := @Fintype.ofFinite _ (hfin n)
      exact (hasSum_fintype _).summable
    · apply hnorm.congr
      intro n
      letI : Fintype {I : Ideal (𝓞 K) | I.absNorm = n} := @Fintype.ofFinite _ (hfin n)
      change ‖LSeries.term A ((2 : ℝ) : ℂ) n‖ = ∑' (i : {I : Ideal (𝓞 K) | I.absNorm = n}), F i.val
      rw [LSeries.norm_term_eq]
      have he (i : {I : Ideal (𝓞 K) | I.absNorm = n}) : F i.val = ((n : ℝ) ^ 2)⁻¹ :=
        congrArg (fun a : ℕ ↦ ((a : ℝ) ^ 2)⁻¹) i.property
      simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Complex.ofReal_re, Real.rpow_two]
      by_cases h : n = 0
      · simp [h]
      · simp [h, A, div_eq_mul_inv, Nat.card_eq_fintype_card]
  exact hId.comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext h)

lemma boundedSums_mul_three {B D : ℝ} {f g : ArithmeticFunction ℤ}
    (hf : ∀ S : Finset ℕ, ∑ n ∈ S, |((f n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ B)
    (hg : ∀ S : Finset ℕ, ∑ n ∈ S, |((g n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ D) :
    ∀ S : Finset ℕ, ∑ n ∈ S, |(((f * g) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ B * D := by
  classical
  intro S
  let wf : ℕ → ℝ := fun n ↦ |((f n : ℤ) : ℝ)| / (n : ℝ) ^ 3
  let wg : ℕ → ℝ := fun n ↦ |((g n : ℤ) : ℝ)| / (n : ℝ) ^ 3
  let H : ℕ × ℕ → ℝ := fun p ↦ wf p.1 * wg p.2
  have hterm (n : ℕ) : |(((f * g) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ ∑ p ∈ n.divisorsAntidiagonal, H p := by
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc
      _ ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
        rw [sum_div]
        apply sum_congr rfl
        intro p hp
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [← he, Nat.cast_mul, mul_pow, Int.cast_mul, abs_mul]
        dsimp [H, wf, wg]
        ring
  let pairs := S.biUnion Nat.divisorsAntidiagonal
  have hdis : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj ↦ h
      ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have hsub : pairs ⊆ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd) :=
    fun p hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ hterm n
    _ = ∑ p ∈ pairs, H p := (sum_biUnion hdis).symm
    _ ≤ ∑ p ∈ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd), H p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by dsimp [H, wf, wg]; positivity
    _ = (∑ i ∈ pairs.image Prod.fst, wf i) * ∑ j ∈ pairs.image Prod.snd, wg j := by
      rw [sum_product, sum_mul_sum]
    _ ≤ B * D := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ by dsimp [wg]; positivity)
      (by simpa using hf ∅)

lemma lFunction_summable_three (K : Type*) [Field K] [NumberField K]
    (W : WeierstrassCurve K) :
    Summable (fun n : ℕ ↦ ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3) := by
  classical
  let q : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ v.asIdeal.absNorm
  let G : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let F : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v ↦ ofPowerSeries (q v) (G v)
  letI : Northcott q := ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩
  have hfin_res : ∀ v : HeightOneSpectrum (𝓞 K),
      Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
    intro v
    obtain ⟨e⟩ := adicCompletionIntegers_residueField_equiv v
    haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) e.toEquiv
  have hq2 : ∀ v, 1 < q v := by
    intro v
    letI : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      @Fintype.ofFinite _ (hfin_res v)
    letI : Field (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := inferInstance
    dsimp [q]
    rw [← local_card_eq_norm v, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have h0 : ∀ v, (G v).constantCoeff = 1 := fun v ↦ by simp [G, localPowerSeries]
  have hloc : ∀ v, ∀ S : Finset ℕ, ∑ n ∈ S, |((F v n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤
      1 + 4 * ((q v : ℝ) ^ 2)⁻¹ := by
    intro v S
    let w : ℕ → ℝ := fun n ↦ |((F v n : ℤ) : ℝ)| / (n : ℝ) ^ 3
    let r : ℝ := 2 * ((q v : ℝ) ^ 2)⁻¹
    have hqv2 : (2 : ℝ) ≤ q v := by exact_mod_cast hq2 v
    have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
    have hr_half : r ≤ 1 / 2 := by
      dsimp [r]
      have hsq : (4 : ℝ) ≤ (q v : ℝ) ^ 2 := by nlinarith
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hgeom := hasSum_geometric_of_lt_one hr_nonneg (hr_half.trans_lt (by norm_num))
    have hcoeff (m : ℕ) : w (q v ^ m) ≤ r ^ m := by
      letI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := hfin_res v
      have hb := localPowerSeries_coeff_bound (R := v.adicCompletionIntegers K)
        (W.baseChange (v.adicCompletion K)) m
      rw [local_card_eq_norm v] at hb
      dsimp [w, F, q]
      rw [ofPowerSeries_apply_pow (hq2 v), Nat.cast_pow, ← pow_mul, mul_comm m 3, pow_mul]
      calc
        |(((G v).coeff m : ℤ) : ℝ)| / ((v.asIdeal.absNorm : ℝ) ^ 3) ^ m
            ≤ (2 * (v.asIdeal.absNorm : ℝ)) ^ m / ((v.asIdeal.absNorm : ℝ) ^ 3) ^ m :=
          div_le_div_of_nonneg_right hb (by positivity)
        _ = r ^ m := by
          rw [← div_pow]
          congr 1
          dsimp [r, q]
          field_simp
    have hoff (n : ℕ) (hn : n ∉ Set.range (q v ^ ·)) : w n = 0 := by
      simp [w, F, ofPowerSeries_apply (hq2 v), Function.extend_apply' _ _ _ hn]
    have hinj := Nat.pow_right_injective (hq2 v)
    have hsub : Function.support w ⊆ Set.range (q v ^ ·) := fun n hn ↦ by
      by_contra he; exact hn (hoff n he)
    have hcomp : Summable (w ∘ (q v ^ ·)) :=
      hgeom.summable.of_nonneg_of_le (fun _ ↦ by dsimp [w]; positivity) hcoeff
    have hw := (hinj.summable_iff hoff).mp hcomp
    calc
      ∑ n ∈ S, w n ≤ ∑' n, w n := hw.sum_le_tsum S (fun _ _ ↦ by dsimp [w]; positivity)
      _ = ∑' m : ℕ, w (q v ^ m) := (hinj.tsum_eq hsub).symm
      _ ≤ ∑' m : ℕ, r ^ m := hcomp.tsum_le_tsum hcoeff hgeom.summable
      _ = (1 - r)⁻¹ := hgeom.tsum_eq
      _ ≤ 1 + 4 * ((q v : ℝ) ^ 2)⁻¹ := by
        have h1mr : 1 / 2 ≤ 1 - r := by linarith
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        dsimp [r] at h1mr ⊢
        nlinarith [show 0 ≤ ((q v : ℝ) ^ 2)⁻¹ by positivity]
  let b : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ 4 * ((q v : ℝ) ^ 2)⁻¹
  have hb0 : ∀ v, 0 ≤ b v := fun v ↦ by dsimp [b]; positivity
  have hbsu : Summable b := (prime_norm_sq_summable K).mul_left 4
  have hprod (T : Finset (HeightOneSpectrum (𝓞 K))) :
      ∀ S : Finset ℕ, ∑ n ∈ S, |(((∏ v ∈ T, F v) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ ∏ v ∈ T, (1 + b v) := by
    induction T using Finset.induction_on with
    | empty =>
      intro S
      have he (n : ℕ) : |(((1 : ArithmeticFunction ℤ) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 =
          if n = 1 then 1 else 0 := by
        by_cases h : n = 1 <;> simp [h]
      simp_rw [Finset.prod_empty, he]
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    | insert v T hv ih =>
      intro S
      rw [prod_insert hv, prod_insert hv]
      exact boundedSums_mul_three (hloc v) ih S
  have hstab := tendsTo_eulerProduct_ofPowerSeries q G h0
  have heqF : W.LFunction = eulerProduct F := by
    unfold WeierstrassCurve.LFunction localEulerFactor
    simp only [F, q, G, local_card_eq_norm]
  have hB : ∀ S : Finset ℕ, ∑ n ∈ S, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 ≤
      Real.exp (∑' v, b v) := by
    intro S
    rw [heqF]
    obtain ⟨T, hT⟩ := (S.eventually_all.mpr fun n _ ↦ hstab n).exists
    calc
      ∑ n ∈ S, ‖((eulerProduct F n : ℤ) : ℂ)‖ / (n : ℝ) ^ 3
          = ∑ n ∈ S, |(((∏ v ∈ T, F v) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [Complex.norm_intCast, ← hT n hn]
      _ ≤ ∏ v ∈ T, (1 + b v) := hprod T S
      _ ≤ Real.exp (∑ v ∈ T, b v) := Real.prod_one_add_le_exp_sum T hb0
      _ ≤ Real.exp (∑' v, b v) := Real.exp_le_exp.mpr (hbsu.sum_le_tsum T (fun v _ ↦ hb0 v))
  exact summable_of_sum_le (fun n ↦ by positivity) hB

lemma amgm_exp_lower (m : ℕ) {t : ℝ} (ht : 0 < t) (u : Fin m → ℝ) :
    ((m + 1 : ℕ) : ℝ) * t ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤
      t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  let s : ℝ := Real.log t / d
  have hes : Real.exp s = t ^ (1 / d) := by
    rw [Real.rpow_def_of_pos ht]
    congr 1; dsimp [s]; ring
  have hms : Real.exp ((m + 1 : ℝ) * s) = t := by
    have : (m + 1 : ℝ) * s = Real.log t := by
      dsimp [s, d]; push_cast; field_simp [hd.ne']
    rw [this, Real.exp_log ht]
  have h0 : Real.exp s * (1 + (m : ℝ) * s - ∑ i, u i) ≤ t * Real.exp (-(∑ i, u i)) := by
    have hlin := Real.add_one_le_exp ((m : ℝ) * s - ∑ i, u i)
    calc
      Real.exp s * (1 + (m : ℝ) * s - ∑ i, u i)
          = Real.exp s * (((m : ℝ) * s - ∑ i, u i) + 1) := by ring
      _ ≤ Real.exp s * Real.exp ((m : ℝ) * s - ∑ i, u i) :=
          mul_le_mul_of_nonneg_left hlin (Real.exp_pos s).le
      _ = Real.exp ((m + 1 : ℝ) * s) * Real.exp (-(∑ i, u i)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = t * Real.exp (-(∑ i, u i)) := by rw [hms]
  have hi : ∀ i : Fin m, Real.exp s * (1 + u i - s) ≤ Real.exp (u i) := by
    intro i
    have hlin := Real.add_one_le_exp (u i - s)
    calc
      Real.exp s * (1 + u i - s) = Real.exp s * ((u i - s) + 1) := by ring
      _ ≤ Real.exp s * Real.exp (u i - s) := mul_le_mul_of_nonneg_left hlin (Real.exp_pos s).le
      _ = Real.exp (u i) := by rw [← Real.exp_add]; congr 1; ring
  have hsum : ∑ i : Fin m, Real.exp s * (1 + u i - s) ≤ ∑ i : Fin m, Real.exp (u i) :=
    Finset.sum_le_sum fun i _ ↦ hi i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
  rw [show t ^ (1 / ((m + 1 : ℕ) : ℝ)) = Real.exp s from hes.symm]
  have hcomb := add_le_add h0 hsum
  calc
    ((m + 1 : ℕ) : ℝ) * Real.exp s
        = Real.exp s * (1 + (m : ℝ) * s - ∑ i, u i) +
            Real.exp s * ((m : ℝ) + ∑ i, u i - (m : ℝ) * s) := by push_cast; ring
    _ ≤ t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := hcomb

lemma phi_one_coord_sq_le {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) (j : Fin m) :
    (u j) ^ 2 / (4 * (m : ℝ) ^ 2) ≤ Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hexp_ge : Real.exp (|u j| / (m : ℝ)) ≤ Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
    rcases le_total 0 (u j) with huj | huj
    · rw [abs_of_nonneg huj]
      have hdiv : u j / (m : ℝ) ≤ u j := div_le_self huj hmR
      have h1 : Real.exp (u j / (m : ℝ)) ≤ Real.exp (u j) := Real.exp_le_exp.mpr hdiv
      have h2 : Real.exp (u j) ≤ ∑ i, Real.exp (u i) :=
        Finset.single_le_sum (fun i _ ↦ (Real.exp_pos (u i)).le) (Finset.mem_univ j)
      linarith [Real.exp_pos (-(∑ i, u i))]
    · rw [abs_of_nonpos huj]
      let s : ℝ := -(u j) / (m : ℝ)
      have hms : (m : ℝ) * s = -(u j) := by dsimp [s]; field_simp [hm0.ne']
      have hsum_split : ∑ i : Fin m, u i = u j + ∑ i ∈ Finset.univ.erase j, u i :=
        (Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)).symm
      have h0 : Real.exp s * (1 + ((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i) ≤
          Real.exp (-(∑ i, u i)) := by
        have hlin := Real.add_one_le_exp (((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i)
        calc
          Real.exp s * (1 + ((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i)
              = Real.exp s * ((((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i) + 1) := by ring
          _ ≤ Real.exp s * Real.exp (((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i) :=
              mul_le_mul_of_nonneg_left hlin (Real.exp_pos s).le
          _ = Real.exp (-(∑ i, u i)) := by
              rw [← Real.exp_add, hsum_split]
              congr 1
              linarith [hms]
      have hi : ∀ i ∈ Finset.univ.erase j, Real.exp s * (1 + u i - s) ≤ Real.exp (u i) := by
        intro i _
        have hlin := Real.add_one_le_exp (u i - s)
        calc
          Real.exp s * (1 + u i - s) = Real.exp s * ((u i - s) + 1) := by ring
          _ ≤ Real.exp s * Real.exp (u i - s) := mul_le_mul_of_nonneg_left hlin (Real.exp_pos s).le
          _ = Real.exp (u i) := by rw [← Real.exp_add]; congr 1; ring
      have herase := Finset.sum_le_sum hi
      have hcard : ((Finset.univ.erase j : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        simpa using Nat.cast_sub hm
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, hcard] at herase
      have hle_sum : ∑ i ∈ Finset.univ.erase j, Real.exp (u i) ≤ ∑ i : Fin m, Real.exp (u i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
          (fun i _ _ ↦ (Real.exp_pos (u i)).le)
      have hcomb : (m : ℝ) * Real.exp s ≤ Real.exp (-(∑ i, u i)) + ∑ i : Fin m, Real.exp (u i) := by
        have hadd := add_le_add h0 (herase.trans hle_sum)
        calc
          (m : ℝ) * Real.exp s = Real.exp s * (1 + ((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i) +
              Real.exp s * ((m : ℝ) - 1 + ∑ i ∈ Finset.univ.erase j, u i - ((m : ℝ) - 1) * s) := by ring
          _ ≤ _ := hadd
      have h1m : Real.exp s ≤ (m : ℝ) * Real.exp s :=
        le_mul_of_one_le_left (Real.exp_pos s).le hmR
      exact h1m.trans hcomb
  have hsq : (u j) ^ 2 / (4 * (m : ℝ) ^ 2) ≤ Real.exp (|u j| / (m : ℝ)) := by
    have hn : 0 ≤ |u j| / (2 * (m : ℝ)) := by positivity
    have hle : |u j| / (2 * (m : ℝ)) ≤ Real.exp (|u j| / (2 * (m : ℝ))) := by
      linarith [Real.add_one_le_exp (|u j| / (2 * (m : ℝ)))]
    calc
      (u j) ^ 2 / (4 * (m : ℝ) ^ 2) = (|u j| / (2 * (m : ℝ))) ^ 2 := by
        rw [div_pow, sq_abs]; ring
      _ ≤ Real.exp (|u j| / (2 * (m : ℝ))) ^ 2 := pow_le_pow_left₀ hn hle 2
      _ = Real.exp (|u j| / (m : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  exact hsq.trans hexp_ge

lemma phi_one_sum_sq_le {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) :
    ∑ j : Fin m, (u j) ^ 2 / (4 * (m : ℝ) ^ 3) ≤
      Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ phi_one_coord_sq_le hm u j
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div] at hsum
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  calc
    ∑ j : Fin m, (u j) ^ 2 = ((∑ j : Fin m, (u j) ^ 2) / (4 * (m : ℝ) ^ 2)) * (4 * (m : ℝ) ^ 2) := by
      field_simp [hm0.ne']
    _ ≤ ((m : ℝ) * (Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) * (4 * (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = (Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)) * (4 * (m : ℝ) ^ 3) := by ring

lemma kernel_bound_multidim {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 1 ≤ t) :
    ‖∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))‖ ≤
      ((∫ y : ℝ, Real.exp (-(1 / (8 * (m : ℝ) ^ 3)) * y ^ 2)) ^ m) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) / 2) * t ^ (1 / ((m + 1 : ℕ) : ℝ))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : 0 < 1 / (8 * (m : ℝ) ^ 3) := by positivity
  let f : (Fin m → ℝ) → ℝ :=
    fun u ↦ Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let g1 : ℝ → ℝ := fun y ↦ Real.exp (-(1 / (8 * (m : ℝ) ^ 3)) * y ^ 2)
  let g : (Fin m → ℝ) → ℝ := fun u ↦ ∏ j : Fin m, g1 (u j)
  have hg1 : Integrable g1 := integrable_exp_neg_mul_sq hc
  have hg : Integrable g := Integrable.fintype_prod (f := fun _ y ↦ g1 y) (fun _ ↦ hg1)
  let E_decay : ℝ := Real.exp (-(((m + 1 : ℕ) : ℝ) / 2) * t ^ (1 / ((m + 1 : ℕ) : ℝ)))
  have hmajor : ∀ u : Fin m → ℝ, f u ≤ E_decay * g u := by
    intro u
    have ht_pos : 0 < t := by linarith
    have ham := amgm_exp_lower m ht_pos u
    have hphi1 : Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) ≤
        t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
      have : 1 * Real.exp (-(∑ i, u i)) ≤ t * Real.exp (-(∑ i, u i)) :=
        mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
      linarith
    have hsq := (phi_one_sum_sq_le hm u).trans hphi1
    have hg_eq : g u = Real.exp (-(∑ j : Fin m, (1 / (8 * (m : ℝ) ^ 3)) * (u j) ^ 2)) := by
      dsimp [g, g1]
      rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    dsimp [f, E_decay]
    rw [hg_eq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq' : ∑ j : Fin m, (1 / (8 * (m : ℝ) ^ 3)) * (u j) ^ 2 =
        (1 / 2) * ∑ j : Fin m, (u j) ^ 2 / (4 * (m : ℝ) ^ 3) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq']
    linarith
  have hgp : Integrable (fun u ↦ E_decay * g u) := hg.const_mul E_decay
  have hfn : ∀ u, 0 ≤ f u := fun _ ↦ (Real.exp_pos _).le
  have hf : Integrable f := hgp.mono' (by dsimp [f]; fun_prop) (Eventually.of_forall fun u ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfn u)]
    exact hmajor u)
  change ‖∫ u, f u‖ ≤ ((∫ y, g1 y) ^ m) * E_decay
  have hprod_int : ∫ u : Fin m → ℝ, g u = (∫ y : ℝ, g1 y) ^ m := by
    simpa [g, Fintype.card_fin] using integral_fintype_prod_volume_eq_pow (ι := Fin m) g1
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hfn), mul_comm, ← hprod_int,
    ← integral_const_mul]
  exact integral_mono hf hgp hmajor

lemma kernel_continuousOn {m : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (fun t : ℝ ↦ ∫ u : Fin m → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) (Set.Ioi 0) := by
  intro t₀ ht₀
  rw [Set.mem_Ioi] at ht₀
  refine ContinuousAt.continuousWithinAt ?_
  let δ : ℝ := min 1 (t₀ / 2)
  have hδ0 : 0 < δ := lt_min zero_lt_one (half_pos ht₀)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : 0 < δ / (4 * (m : ℝ) ^ 3) := by positivity
  let g1 : ℝ → ℝ := fun y ↦ Real.exp (-(δ / (4 * (m : ℝ) ^ 3)) * y ^ 2)
  let bound : (Fin m → ℝ) → ℝ := fun u ↦ ∏ j : Fin m, g1 (u j)
  have hbound : Integrable bound :=
    Integrable.fintype_prod (f := fun _ y ↦ g1 y) (fun _ ↦ integrable_exp_neg_mul_sq hc)
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound ?_
  · exact Eventually.of_forall fun t ↦ Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Ioi_mem_nhds (half_lt_self ht₀)] with t ht
    refine Eventually.of_forall fun u ↦ ?_
    have htδ : δ ≤ t := (min_le_right 1 (t₀ / 2)).trans (Set.mem_Ioi.mp ht).le
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : δ * (Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)) ≤
        t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
      have ha : δ * Real.exp (-(∑ i, u i)) ≤ t * Real.exp (-(∑ i, u i)) :=
        mul_le_mul_of_nonneg_right htδ (Real.exp_pos _).le
      have hb : δ * ∑ i, Real.exp (u i) ≤ 1 * ∑ i, Real.exp (u i) :=
        mul_le_mul_of_nonneg_right hδ1 (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le)
      linarith
    have h2 := mul_le_mul_of_nonneg_left (phi_one_sum_sq_le hm u) hδ0.le
    have hbound_eq : bound u = Real.exp (-(∑ j : Fin m, (δ / (4 * (m : ℝ) ^ 3)) * (u j) ^ 2)) := by
      dsimp [bound, g1]
      rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    rw [hbound_eq]
    apply Real.exp_le_exp.mpr
    have hsum_eq : ∑ j : Fin m, (δ / (4 * (m : ℝ) ^ 3)) * (u j) ^ 2 =
        δ * ∑ j : Fin m, (u j) ^ 2 / (4 * (m : ℝ) ^ 3) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]
    linarith
  · exact Eventually.of_forall fun u ↦ Continuous.continuousAt (by fun_prop)

lemma pow_mul_exp_neg_le (k : ℕ) {z b : ℝ} (hz : 0 ≤ z) (hb : 0 < b) :
    z ^ k * Real.exp (-(b * z)) ≤ ((k : ℝ) / b) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.exp_le_one_iff, mul_nonneg hb.le hz]
  · have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hy : 0 ≤ b * z / (k : ℝ) := by positivity
    have hle : b * z / (k : ℝ) ≤ Real.exp (b * z / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (b * z / (k : ℝ))]
    have hp : (b / (k : ℝ)) ^ k * z ^ k ≤ Real.exp (b * z) := by
      calc
        (b / (k : ℝ)) ^ k * z ^ k = (b * z / (k : ℝ)) ^ k := by rw [← mul_pow]; ring_nf
        _ ≤ Real.exp (b * z / (k : ℝ)) ^ k := pow_le_pow_left₀ hy hle k
        _ = Real.exp (b * z) := by
          rw [← Real.exp_nat_mul]
          congr 1; field_simp [hkR.ne']
    have hc : ((k : ℝ) / b) ^ k * (b / (k : ℝ)) ^ k = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hb.ne', div_self hkR.ne', one_pow]
    apply le_of_mul_le_mul_right _ (show 0 < (b / (k : ℝ)) ^ k by positivity)
    rw [hc]
    calc
      z ^ k * Real.exp (-(b * z)) * (b / (k : ℝ)) ^ k
          = ((b / (k : ℝ)) ^ k * z ^ k) * Real.exp (-(b * z)) := by ring
      _ ≤ Real.exp (b * z) * Real.exp (-(b * z)) :=
          mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma ofReal_exp_cpow (x : ℝ) (z : ℂ) :
    ((Real.exp x : ℝ) : ℂ) ^ z = Complex.exp (z * x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, mul_comm]

lemma integral_exp_mul_exp_neg_exp {s : ℂ} (hs : 0 < s.re) :
    ∫ u : ℝ, Complex.exp (s * u) * ((Real.exp (-Real.exp u) : ℝ) : ℂ) = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1))
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  rw [h]
  congr 1; funext u
  rw [abs_of_pos (Real.exp_pos u), ofReal_exp_cpow, Complex.real_smul, Complex.ofReal_exp u]
  have key : Complex.exp (s * u) = Complex.exp u * Complex.exp ((s - 1) * u) := by
    rw [← Complex.exp_add]; ring_nf
  rw [key]; ring

lemma integral_rexp_mul_exp_neg_exp {σ : ℝ} (hσ : 0 < σ) :
    ∫ u : ℝ, Real.exp (σ * u) * Real.exp (-Real.exp u) = Real.Gamma σ := by
  rw [Real.Gamma_eq_integral hσ]
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ => Real.exp (-y) * y ^ (σ - 1))
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  rw [h]
  congr 1; funext u
  rw [abs_of_pos (Real.exp_pos u), smul_eq_mul, ← Real.exp_mul, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma integrable_rexp_mul_exp_neg_exp {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun u : ℝ => Real.exp (σ * u) * Real.exp (-Real.exp u)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rexp_mul_exp_neg_exp hσ]
  exact (Real.Gamma_pos_of_pos hσ).ne'

lemma split_exp_complex (t S A : ℝ) :
    ((Real.exp (-(t * Real.exp (-S) + A)) : ℝ) : ℂ) =
      Complex.exp (-(((Real.exp (-S) : ℝ) : ℂ) * (t : ℂ))) * ((Real.exp (-A) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 2; ring

lemma hasMellin_kernel_multidim (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ ↦ ((∫ u : Fin m → ℝ,
        Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ))
      s (Complex.Gamma s ^ (m + 1)) := by
  let F : ℝ → (Fin m → ℝ) → ℂ := fun t u ↦
    (t : ℂ) ^ (s - 1) * ((Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)
  have hint_t : ∀ u : Fin m → ℝ, ∫ t in Ioi (0 : ℝ), F t u =
      Complex.exp (s * (∑ i, u i : ℝ)) * Complex.Gamma s *
        ((Real.exp (-(∑ i, Real.exp (u i))) : ℝ) : ℂ) := by
    intro u
    dsimp only [F]
    simp_rw [split_exp_complex, ← mul_assoc]
    rw [integral_mul_const, Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (Real.exp_pos _)]
    congr 2
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, one_div, ← Real.exp_neg, neg_neg,
      ofReal_exp_cpow]
  have hint_norm : ∀ u : Fin m → ℝ, ∫ t in Ioi (0 : ℝ), ‖F t u‖ =
      Real.Gamma s.re * ∏ i, (Real.exp (s.re * u i) * Real.exp (-Real.exp (u i))) := by
    intro u
    have hcongr : ∀ t ∈ Ioi (0 : ℝ), ‖F t u‖ =
        t ^ (s.re - 1) * Real.exp (-(Real.exp (-(∑ i, u i)) * t)) *
          Real.exp (-(∑ i, Real.exp (u i))) := by
      intro t ht
      dsimp only [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
      simp only [Complex.sub_re, Complex.one_re]
      congr 3; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs (Real.exp_pos _), one_div, ← Real.exp_neg,
      neg_neg, ← Real.exp_mul, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum,
      ← Finset.mul_sum, ← Finset.sum_neg_distrib]
    ring_nf
  have hmeas : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × (Fin m → ℝ) ↦ F p.1 p.2)
    dsimp only [F]; fun_prop
  have hI : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin m → ℝ))) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun u ↦ ?_
      apply Integrable.of_integral_ne_zero
      change ∫ t in Ioi (0 : ℝ), F t u ≠ 0
      rw [hint_t u]
      exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero_of_re_pos hs))
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    · simp only [Function.uncurry_apply_pair, hint_norm]
      refine Integrable.const_mul ?_ _
      exact Integrable.fintype_prod (f := fun _ u ↦ Real.exp (s.re * u) * Real.exp (-Real.exp u))
        fun _ ↦ integrable_rexp_mul_exp_neg_exp hs
  have heq : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) •
      ((∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)) =
      fun t ↦ ∫ u : Fin m → ℝ, F t u := by
    funext t
    rw [← integral_complex_ofReal, smul_eq_mul, ← integral_const_mul]
  refine ⟨?_, ?_⟩
  · change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) •
      ((∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)) (Ioi 0)
    rw [heq]
    exact hI.integral_prod_left
  · change ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) •
      ((∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ) = _
    rw [heq, integral_integral_swap hI]
    simp_rw [hint_t]
    have hprod : ∀ u : Fin m → ℝ,
        Complex.exp (s * (∑ i, u i : ℝ)) * Complex.Gamma s *
          ((Real.exp (-(∑ i, Real.exp (u i))) : ℝ) : ℂ) =
        Complex.Gamma s *
          ∏ i, (Complex.exp (s * (u i : ℝ)) * ((Real.exp (-Real.exp (u i)) : ℝ) : ℂ)) := by
      intro u
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
        Complex.ofReal_prod, Complex.ofReal_sum, Finset.mul_sum]
      ring
    simp_rw [hprod]
    rw [integral_const_mul, integral_fintype_prod_volume_eq_pow
      (fun x : ℝ => Complex.exp (s * (x : ℂ)) * ((Real.exp (-Real.exp x) : ℝ) : ℂ)),
      integral_exp_mul_exp_neg_exp hs, Fintype.card_fin, pow_succ']

lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : ℕ → α → E}
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a ↦ ∑' i, F i a) μ := by
  have hlin : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i ↦
    (ofReal_integral_norm_eq_lintegral_enorm (hF_int i)).symm
  have hfin : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun i ↦ (hF_int i).aestronglyMeasurable.enorm)]
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ a ∂μ, HasSum (fun i ↦ F i a) (∑' i, F i a) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun i ↦
      (hF_int i).aestronglyMeasurable.enorm) hfin] with a ha
    have h1 : Summable (fun i ↦ ‖F i a‖₊) := ENNReal.tsum_coe_ne_top_iff_summable.1 ha.ne
    have h2 : Summable (fun i ↦ ‖F i a‖) := by
      simpa only [coe_nnnorm] using NNReal.summable_coe.2 h1
    exact h2.of_norm.hasSum
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n a ↦ ∑ i ∈ Finset.range n, F i a)
    (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hF_int i).aestronglyMeasurable)
    (hae.mono fun a h ↦ h.tendsto_sum_nat), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun _ ↦ enorm_tsum_le_tsum_enorm) ?_
  exact lt_top_iff_ne_top.2 hfin

lemma integral_norm_comp_mul_left (g : ℝ → ℂ) (s : ℂ) {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g (b * t)‖ =
      b ^ (-s.re) * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g t‖ := by
  have key := integral_comp_mul_left_Ioi (fun y : ℝ ↦ ‖(y : ℂ) ^ (s - 1) • g y‖) 0 hb
  rw [mul_zero] at key
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖((b * t : ℝ) : ℂ) ^ (s - 1) • g (b * t)‖ =
      b ^ (s.re - 1) * ‖(t : ℂ) ^ (s - 1) • g (b * t)‖ := by
    intro t ht
    rw [norm_smul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hb ht),
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Real.mul_rpow hb.le (le_of_lt ht)]
    simp only [Complex.sub_re, Complex.one_re]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, smul_eq_mul] at key
  have hb1 : b ^ (s.re - 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hpow : b ^ (-s.re) * b ^ (s.re - 1) = b⁻¹ := by
    rw [← Real.rpow_add hb, show -s.re + (s.re - 1) = -1 by ring, Real.rpow_neg_one]
  have hIb : ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g (b * t)‖ =
      (b ^ (s.re - 1))⁻¹ * (b⁻¹ * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g t‖) := by
    rw [← key]; field_simp
  rw [hIb, ← hpow]; field_simp

lemma hasMellin_tsum_unit {a : ℕ → ℂ} (ha0 : a 0 = 0) {W : ℝ → ℂ} {s M : ℂ}
    (hW : HasMellin W s M) (hs : LSeriesSummable a s) :
    HasMellin (fun x : ℝ ↦ ∑' n : ℕ, a n * W ((n : ℝ) * x)) s (M * LSeries a s) := by
  let F : ℕ → ℝ → ℂ := fun n t ↦ (t : ℂ) ^ (s - 1) * (a n * W ((n : ℝ) * t))
  have hterm : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [F, ha0, zero_mul, mul_zero]; exact integrable_zero _ _ _
    · have hb : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1 : MellinConvergent (fun t ↦ W ((n : ℝ) * t)) s :=
        (MellinConvergent.comp_mul_left hb).2 hW.1
      have h2 := h1.const_smul (a n)
      simpa only [F, MellinConvergent, smul_eq_mul, IntegrableOn] using h2
  have hnorm : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ =
      (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • W t‖) * ‖LSeries.term a s n‖ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, ha0]
    · have hb : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn0 : n ≠ 0 := hn.ne'
      have h := integral_norm_comp_mul_left W s hb
      have hpt : ∀ t, ‖F n t‖ = ‖a n‖ * ‖(t : ℂ) ^ (s - 1) • W ((n : ℝ) * t)‖ := fun t ↦ by
        simp only [F, norm_mul, norm_smul]; ring
      simp_rw [hpt]
      rw [integral_const_mul, h, LSeries.norm_term_eq, if_neg hn0, Real.rpow_neg (Nat.cast_nonneg n)]
      field_simp
  have hsumI : Summable fun n ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hnorm]; exact hs.norm.mul_left _
  have hintegrand : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • ∑' n : ℕ, a n * W ((n : ℝ) * t)) =
      fun t ↦ ∑' n, F n t := funext fun t ↦ by rw [smul_eq_mul, ← tsum_mul_left]
  refine ⟨?_, ?_⟩
  · change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • ∑' n : ℕ, a n * W ((n : ℝ) * t)) (Ioi 0)
    rw [hintegrand]; exact integrable_tsum_of_summable_integral_norm hterm hsumI
  · change ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • ∑' n : ℕ, a n * W ((n : ℝ) * t) = _
    rw [hintegrand, ← integral_tsum_of_summable_integral_norm hterm hsumI, LSeries, ← tsum_mul_left]
    congr 1; funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, ha0]
    · have hb : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn0 : n ≠ 0 := hn.ne'
      have hm := mellin_comp_mul_left W s hb
      have hval : ∫ t in Ioi (0 : ℝ), F n t = a n * mellin (fun t ↦ W ((n : ℝ) * t)) s := by
        rw [mellin, ← integral_const_mul]
        congr 1; funext t; simp only [F, smul_eq_mul]; ring
      rw [hval, hm, hW.2, LSeries.term_of_ne_zero hn0, smul_eq_mul,
        Complex.ofReal_natCast, Complex.cpow_neg (n : ℂ)]
      ring

lemma lSeriesSummable_and_bound_of_three_le_re {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) {s : ℂ} (hs : 3 ≤ s.re) :
    LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) s ∧
      ‖LSeries (fun n : ℕ ↦ (W.LFunction n : ℂ)) s‖ ≤
        ∑' n : ℕ, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 := by
  have h3 := lFunction_summable_three K W
  have hdom : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ ↦ (W.LFunction n : ℂ)) s n‖ ≤
      ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, if_neg hn.ne']
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpow : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le hn1 hs
      rw [Real.rpow_ofNat] at hpow
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hpow
  have hLS : LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) s :=
    summable_norm_iff.mp (h3.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom)
  refine ⟨hLS, ?_⟩
  calc
    ‖LSeries (fun n : ℕ ↦ (W.LFunction n : ℂ)) s‖
        = ‖∑' n : ℕ, LSeries.term (fun n : ℕ ↦ (W.LFunction n : ℂ)) s n‖ := rfl
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ ↦ (W.LFunction n : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hLS.norm
    _ ≤ ∑' n : ℕ, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 := hLS.norm.tsum_le_tsum hdom h3

lemma theta_stretched_atTop {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (ha : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ 3) {m : ℕ} (hm : 1 ≤ m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 1 ≤ x →
      ‖∑' n : ℕ, a n * ((∫ u : Fin m → ℝ,
        Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)‖ ≤
        A * Real.exp (-((((m + 1 : ℕ) : ℝ) / 4) * x ^ (1 / ((m + 1 : ℕ) : ℝ)))) := by
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  let G : ℝ := (∫ y : ℝ, Real.exp (-(1 / (8 * (m : ℝ) ^ 3)) * y ^ 2)) ^ m
  have hG : 0 ≤ G := pow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) m
  let B : ℝ := (((3 * (m + 1) : ℕ) : ℝ) / (d / 4)) ^ (3 * (m + 1))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let v : ℕ → ℝ := fun n ↦ ‖a n‖ / (n : ℝ) ^ 3
  have hv : ∀ n, 0 ≤ v n := fun n ↦ by dsimp [v]; positivity
  refine ⟨(∑' n, v n) * (G * B), mul_nonneg (tsum_nonneg hv) (mul_nonneg hG hB), ?_⟩
  intro x hx
  let ex : ℝ := Real.exp (-((d / 4) * x ^ (1 / d)))
  have hex : 0 ≤ ex := (Real.exp_pos _).le
  let term : ℕ → ℂ := fun n ↦ a n * ((∫ u : Fin m → ℝ,
    Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)
  have hmaj : ∀ n : ℕ, ‖term n‖ ≤ v n * (G * B * ex) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [term, v, ha0]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnx1 : 1 ≤ (n : ℝ) * x := one_le_mul_of_one_le_of_one_le hn1 hx
      have hW := kernel_bound_multidim hm hnx1
      let un : ℝ := (n : ℝ) ^ (1 / d)
      let vx : ℝ := x ^ (1 / d)
      have hun1 : 1 ≤ un := Real.one_le_rpow hn1 (by positivity)
      have hvx1 : 1 ≤ vx := Real.one_le_rpow hx (by positivity)
      have huv_mul : ((n : ℝ) * x) ^ (1 / d) = un * vx :=
        Real.mul_rpow (Nat.cast_nonneg n) (by linarith)
      have huv_ineq : (d / 4) * un + (d / 4) * vx ≤ (d / 2) * (un * vx) := by
        have : un + vx ≤ 2 * (un * vx) := by nlinarith
        nlinarith
      have hexp_split : Real.exp (-(d / 2) * ((n : ℝ) * x) ^ (1 / d)) ≤
          Real.exp (-((d / 4) * un)) * ex := by
        dsimp [ex]
        rw [← Real.exp_add, huv_mul]
        apply Real.exp_le_exp.mpr
        linarith
      have hun_pow : un ^ (3 * (m + 1)) = (n : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast un (3 * (m + 1)), ← Real.rpow_mul (Nat.cast_nonneg n)]
        have hexp : (1 / d) * ((3 * (m + 1) : ℕ) : ℝ) = 3 := by
          dsimp [d]; push_cast; field_simp [hd.ne']
        rw [hexp, Real.rpow_ofNat]
      have hpoly_exp : (n : ℝ) ^ 3 * Real.exp (-((d / 4) * un)) ≤ B := by
        rw [← hun_pow]
        exact pow_mul_exp_neg_le (3 * (m + 1)) (by positivity) (by positivity)
      have hn3_pos : 0 < (n : ℝ) ^ 3 := by positivity
      have ha_split : ‖a n‖ = v n * (n : ℝ) ^ 3 := by
        dsimp [v]; field_simp [hn3_pos.ne']
      dsimp [term]
      rw [norm_mul, Complex.norm_real, ha_split]
      calc
        v n * (n : ℝ) ^ 3 * ‖∫ u : Fin m → ℝ,
            Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))‖
            ≤ v n * (n : ℝ) ^ 3 * (G * Real.exp (-(d / 2) * ((n : ℝ) * x) ^ (1 / d))) :=
              mul_le_mul_of_nonneg_left hW (by positivity)
        _ ≤ v n * (n : ℝ) ^ 3 * (G * (Real.exp (-((d / 4) * un)) * ex)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split hG) (by positivity)
        _ = v n * G * ((n : ℝ) ^ 3 * Real.exp (-((d / 4) * un))) * ex := by ring
        _ ≤ v n * G * B * ex :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpoly_exp (mul_nonneg (hv n) hG)) hex
        _ = v n * (G * B * ex) := by ring
  have hsum_maj : Summable fun n ↦ v n * (G * B * ex) := ha.mul_right _
  have hsum_norm : Summable fun n ↦ ‖term n‖ :=
    hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj
  calc
    ‖∑' n, term n‖ ≤ ∑' n, ‖term n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n, v n * (G * B * ex) := hsum_norm.tsum_le_tsum hmaj hsum_maj
    _ = (∑' n, v n) * (G * B) * ex := by rw [tsum_mul_right]; ring

lemma theta_continuousAt {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (ha : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ 3) {m : ℕ} (hm : 1 ≤ m)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousAt (fun x : ℝ ↦ ∑' n : ℕ, a n * ((∫ u : Fin m → ℝ,
      Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)) x₀ := by
  let δ : ℝ := min 1 (x₀ / 2)
  have hδ0 : 0 < δ := lt_min zero_lt_one (half_pos hx₀)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  let c_g : ℝ := δ / (8 * (m : ℝ) ^ 3)
  have hcg : 0 < c_g := by dsimp [c_g]; positivity
  let Gδ : ℝ := (∫ y : ℝ, Real.exp (-c_g * y ^ 2)) ^ m
  have hGδ : 0 ≤ Gδ := pow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) m
  let bδ : ℝ := (d / 2) * δ ^ (1 / d)
  have hbδ : 0 < bδ := by dsimp [bδ]; positivity
  let Bδ : ℝ := (((3 * (m + 1) : ℕ) : ℝ) / bδ) ^ (3 * (m + 1))
  let ub : ℕ → ℝ := fun n ↦ (‖a n‖ / (n : ℝ) ^ 3) * (Gδ * Bδ)
  have hub_sum : Summable ub := ha.mul_right (Gδ * Bδ)
  let F : ℕ → ℝ → ℂ := fun n x ↦ a n * ((∫ u : Fin m → ℝ,
    Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)
  have hcont_on : ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, F n x) (Ioi δ) := by
    refine continuousOn_tsum (u := ub) ?_ hub_sum ?_
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hzero : F 0 = fun _ ↦ 0 := by ext x; simp [F, ha0]
        rw [hzero]; exact continuousOn_const
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hW_cont := kernel_continuousOn hm
        have hmul_maps : MapsTo (fun x : ℝ ↦ (n : ℝ) * x) (Ioi δ) (Ioi 0) := by
          intro x hx; rw [Set.mem_Ioi] at hx ⊢
          exact mul_pos hn_pos (hδ0.trans hx)
        have hcomp : ContinuousOn (fun x : ℝ ↦ ∫ u : Fin m → ℝ,
            Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) (Ioi δ) :=
          hW_cont.comp (Continuous.continuousOn (by fun_prop)) hmul_maps
        exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcomp)
    · intro n x hx
      rw [Set.mem_Ioi] at hx
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [F, ub, ha0]
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hx_pos : 0 < x := hδ0.trans hx
        have hnx_pos : 0 < (n : ℝ) * x := mul_pos (by linarith) hx_pos
        have hnx_ge_δ : δ ≤ (n : ℝ) * x := by
          calc δ = 1 * δ := (one_mul δ).symm
            _ ≤ (n : ℝ) * x := mul_le_mul hn1 hx.le hδ0.le (by linarith)
        let f_int : (Fin m → ℝ) → ℝ :=
          fun u ↦ Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
        let g1 : ℝ → ℝ := fun y ↦ Real.exp (-c_g * y ^ 2)
        let g : (Fin m → ℝ) → ℝ := fun u ↦ ∏ j : Fin m, g1 (u j)
        have hg : Integrable g :=
          Integrable.fintype_prod (f := fun _ y ↦ g1 y) (fun _ ↦ integrable_exp_neg_mul_sq hcg)
        let E_n : ℝ := Real.exp (-(bδ * (n : ℝ) ^ (1 / d)))
        have hmaj_u : ∀ u : Fin m → ℝ, f_int u ≤ E_n * g u := by
          intro u
          have ham := amgm_exp_lower m hnx_pos u
          have hnx_rpow : δ ^ (1 / d) * (n : ℝ) ^ (1 / d) ≤ ((n : ℝ) * x) ^ (1 / d) := by
            rw [Real.mul_rpow (by linarith) hx_pos.le, mul_comm]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hδ0.le hx.le (by positivity)) (by positivity)
          have hhalf1 : bδ * (n : ℝ) ^ (1 / d) ≤
              (1 / 2) * ((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)) := by
            have hd_mul : d * (δ ^ (1 / d) * (n : ℝ) ^ (1 / d)) ≤
                d * ((n : ℝ) * x) ^ (1 / d) :=
              mul_le_mul_of_nonneg_left hnx_rpow hd.le
            dsimp [bδ, d] at hd_mul ⊢
            linarith
          have hphi_δ : δ * (Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)) ≤
              (n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
            have ha1 : δ * Real.exp (-(∑ i, u i)) ≤ (n : ℝ) * x * Real.exp (-(∑ i, u i)) :=
              mul_le_mul_of_nonneg_right hnx_ge_δ (Real.exp_pos _).le
            have hb1 : δ * ∑ i, Real.exp (u i) ≤ 1 * ∑ i, Real.exp (u i) :=
              mul_le_mul_of_nonneg_right hδ1 (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le)
            linarith
          have hsq := (mul_le_mul_of_nonneg_left (phi_one_sum_sq_le hm u) hδ0.le).trans hphi_δ
          have hg_eq : g u = Real.exp (-(∑ j : Fin m, c_g * (u j) ^ 2)) := by
            dsimp [g, g1]
            rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
            congr 1; apply Finset.sum_congr rfl; intro j _; ring
          have hsq' : ∑ j : Fin m, c_g * (u j) ^ 2 =
              (1 / 2) * (δ * ∑ j : Fin m, (u j) ^ 2 / (4 * (m : ℝ) ^ 3)) := by
            dsimp [c_g]; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          dsimp [f_int, E_n]
          rw [hg_eq, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [hsq']
          linarith
        have hgp : Integrable (fun u ↦ E_n * g u) := hg.const_mul E_n
        have hfn : ∀ u, 0 ≤ f_int u := fun _ ↦ (Real.exp_pos _).le
        have hf_int : Integrable f_int := hgp.mono' (by dsimp [f_int]; fun_prop)
          (Eventually.of_forall fun u ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hfn u)]; exact hmaj_u u)
        have hprod_int : ∫ u : Fin m → ℝ, g u = Gδ := by
          simpa [g, Gδ, g1, Fintype.card_fin] using
            integral_fintype_prod_volume_eq_pow (ι := Fin m) g1
        have hW_le : ‖∫ u, f_int u‖ ≤ Gδ * E_n := by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hfn), mul_comm, ← hprod_int,
            ← integral_const_mul]
          exact integral_mono hf_int hgp hmaj_u
        have hun_pow : ((n : ℝ) ^ (1 / d)) ^ (3 * (m + 1)) = (n : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast _ (3 * (m + 1)), ← Real.rpow_mul (Nat.cast_nonneg n)]
          have hexp : (1 / d) * ((3 * (m + 1) : ℕ) : ℝ) = 3 := by
            dsimp [d]; push_cast; field_simp [hd.ne']
          rw [hexp, Real.rpow_ofNat]
        have hpoly_exp : (n : ℝ) ^ 3 * E_n ≤ Bδ := by
          dsimp [E_n, Bδ]
          rw [← hun_pow]
          exact pow_mul_exp_neg_le (3 * (m + 1)) (by positivity) hbδ
        have hn3_pos : 0 < (n : ℝ) ^ 3 := by positivity
        have ha_split : ‖a n‖ = (‖a n‖ / (n : ℝ) ^ 3) * (n : ℝ) ^ 3 := by
          field_simp [hn3_pos.ne']
        dsimp [F, ub]
        rw [norm_mul, Complex.norm_real]
        calc
          ‖a n‖ * ‖∫ u, f_int u‖
              ≤ ((‖a n‖ / (n : ℝ) ^ 3) * (n : ℝ) ^ 3) * (Gδ * E_n) := by
                rw [← ha_split]
                exact mul_le_mul_of_nonneg_left hW_le (norm_nonneg _)
          _ = (‖a n‖ / (n : ℝ) ^ 3) * Gδ * ((n : ℝ) ^ 3 * E_n) := by ring
          _ ≤ (‖a n‖ / (n : ℝ) ^ 3) * Gδ * Bδ :=
                mul_le_mul_of_nonneg_left hpoly_exp (by positivity)
          _ = (‖a n‖ / (n : ℝ) ^ 3) * (Gδ * Bδ) := by ring
  exact hcont_on.continuousAt (Ioi_mem_nhds ((min_le_right 1 (x₀ / 2)).trans_lt (half_lt_self hx₀)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L2093-L2107 (via LTS Wiki)
lemma stretched_exp_isBigO_rpow_atTop {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (r : ℝ) :
    (fun x : ℝ ↦ Real.exp (-(c * x ^ α))) =O[atTop] (fun x : ℝ ↦ x ^ (-r)) := by
  have hT : Tendsto (fun x : ℝ ↦ x ^ α) atTop atTop := tendsto_rpow_atTop hα
  have h1 : (fun y : ℝ ↦ Real.exp (-c * y)) =O[atTop] (fun y : ℝ ↦ y ^ (-r / α)) :=
    (isLittleO_exp_neg_mul_rpow_atTop hc (-r / α)).isBigO
  refine (h1.comp_tendsto hT).congr' ?_ ?_
  · filter_upwards with x
    dsimp only [Function.comp_apply]
    congr 1; ring
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul hx.le]
    congr 1
    field_simp [hα.ne']

end

/-- A continuous identity on positive rational inputs extends along sequences from above. -/
lemma positive_extension {F G : ℝ → ℂ}
    (hF : ∀ x > 0, ContinuousAt F x) (hG : ∀ x > 0, ContinuousAt G x)
    (h : ∀ p : ℚ, 0 < p → F p = G p) (x : ℝ) (hx : 0 < x) : F x = G x := by
  obtain ⟨u, _, hu, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto x
  have he : (fun n ↦ F (u n)) =ᶠ[atTop] fun n ↦ G (u n) := by
    filter_upwards with n
    exact h (u n) (by exact_mod_cast hx.trans (hu n))
  exact tendsto_nhds_unique (((hF x hx).tendsto.comp ht).congr' he)
    ((hG x hx).tendsto.comp ht)

/-- Inversion is an involution. Proportionality therefore gives a single sign,
even if the central value vanishes. -/
lemma sign_of_minors (T : ℝ → ℂ) (hT : ∀ x > 0, ContinuousAt T x)
    (h : ∀ p q : ℚ, 0 < p → 0 < q →
      T (1 / (p : ℝ)) * T q = T (1 / (q : ℝ)) * T p) :
    ∃ w : ℂ, w^2 = 1 ∧ ∀ x > 0, T (1/x) = w * T x := by
  by_cases hn : ∃ q : ℚ, 0 < q ∧ T q ≠ 0
  · obtain ⟨q, hq, hne⟩ := hn
    let w := T (1 / (q : ℝ)) / T q
    have hw : ∀ x > 0, T (1/x) = w * T x := by
      refine positive_extension (F := fun x ↦ T (1/x)) (G := fun x ↦ w * T x) ?_ ?_ ?_
      · intro x hx
        exact (hT _ (one_div_pos.mpr hx)).comp (f := fun t : ℝ ↦ 1 / t)
          (continuousAt_const.div continuousAt_id hx.ne')
      · intro x hx
        exact continuousAt_const.mul (hT x hx)
      · intro p hp
        change T (1 / (p : ℝ)) = _ / T q * T p
        rw [div_mul_eq_mul_div, eq_div_iff hne]
        exact h p q hp hq
    refine ⟨w, ?_, hw⟩
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hi := hw _ (one_div_pos.mpr hq')
    rw [one_div_one_div, hw _ hq', ← mul_assoc, ← sq] at hi
    exact mul_right_cancel₀ hne (hi.symm.trans (one_mul _).symm)
  · have hz : ∀ x > 0, T x = 0 := by
      refine positive_extension (G := fun _ ↦ 0) hT (fun _ _ ↦ continuousAt_const) ?_
      exact fun q hq ↦ by_contra fun hne ↦ hn ⟨q, hq, hne⟩
    exact ⟨1, one_pow _, fun x hx ↦ by rw [hz _ (one_div_pos.mpr hx), hz x hx, mul_zero]⟩

lemma theta_pair (F : ℝ → ℂ) (hF : ∀ x > 0, ContinuousAt F x)
    (htop : ∀ r : ℝ, F =O[atTop] fun x ↦ x ^ r)
    (h : let T := fun x : ℝ ↦ (x : ℂ) * F x
         ∀ p q : ℚ, 0 < p → 0 < q →
           T (1 / (p : ℝ)) * T q = T (1 / (q : ℝ)) * T p) :
    ∃ w : ℂ, w^2 = 1 ∧ Differentiable ℂ (mellin F) ∧
      ∀ s : ℂ, mellin F s = w * mellin F (2-s) := by
  obtain ⟨w, hw, hsign⟩ := sign_of_minors (fun x ↦ (x : ℂ) * F x)
    (fun x hx ↦ continuous_ofReal.continuousAt.mul (hF x hx)) h
  have hint : LocallyIntegrableOn F (Ioi 0) :=
    ContinuousOn.locallyIntegrableOn (fun x hx ↦ (hF x hx).continuousWithinAt) measurableSet_Ioi
  have hw0 : w ≠ 0 := by
    rintro rfl
    norm_num at hw
  have hfe : ∀ x ∈ Ioi (0 : ℝ), F (1/x) = (w * ↑(x ^ (2 : ℝ))) • F x := by
    intro x hx
    have h0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
    have he := hsign x hx
    rw [ofReal_div, ofReal_one, one_div, ← div_eq_inv_mul, div_eq_iff h0] at he
    rw [he, Real.rpow_ofNat, ofReal_pow, smul_eq_mul]
    ring
  have hdecay : ∀ r : ℝ, (fun x ↦ F x - 0) =O[atTop] fun x ↦ x ^ r := by
    simpa only [sub_zero] using htop
  let P : WeakFEPair ℂ :=
    ⟨F, F, 2, w, 0, 0, hint, hint, two_pos, hw0, hfe, hdecay, hdecay⟩
  have hp : IsStrongFEPair P := ⟨rfl, rfl⟩
  refine ⟨w, hw, hp.Λ_eq ▸ hp.differentiable_Λ, fun s ↦ ?_⟩
  have he := P.functional_equation (2-s)
  rw [hp.Λ_eq, hp.symm_Λ_eq] at he
  change mellin F ((↑(2 : ℝ) : ℂ) - (2-s)) = w • mellin F (2-s) at he
  simpa only [ofReal_ofNat, sub_sub_cancel, smul_eq_mul] using he

/-- Identify a Mellin transform from its far right half-plane and undo the
completion. The scale of the real-variable kernel determines the conductor term. -/
lemma remove_completion {M f : ℂ → ℂ} {d : ℕ} {b w : ℂ}
    (hM : Differentiable ℂ M) (hfe : ∀ s : ℂ, M s = w * M (2-s))
    (hf : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ f s)
    (hmatch : ∀ s : ℂ, 3 < s.re → M s = exp (-s * b) * Gamma s ^ d * f s)
    (z : ℂ) (hz : 0 < z.re) (hz' : z.re < 1/2) :
    f z = w * exp ((1-z) * (-2*b)) * Gamma (2-z) ^ d * (Gamma z)⁻¹ ^ d * f (2-z) := by
  let U : Set ℂ := {s | 0 < s.re}
  let C := fun s : ℂ ↦ exp (-s * b) * Gamma s ^ d * f s
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hC : DifferentiableOn ℂ C U := by
    intro s hs
    change 0 < s.re at hs
    have hg : DifferentiableAt ℂ Gamma s := by
      apply differentiableAt_Gamma
      intro n hn
      rw [hn, neg_re, natCast_re] at hs
      exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hs
    exact ((((differentiableAt_id.neg.mul_const b).cexp).mul (hg.pow d)).mul
      (hf s hs)).differentiableWithinAt
  have h4 : (4 : ℂ) ∈ U := by change 0 < (4 : ℂ).re; norm_num
  have he : M =ᶠ[𝓝 (4 : ℂ)] C := by
    have h3 : IsOpen {s : ℂ | 3 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [h3.mem_nhds (show (4 : ℂ) ∈ {s : ℂ | 3 < s.re} by
      change 3 < (4 : ℂ).re; norm_num)] with s hs
    exact hmatch s hs
  have heq : EqOn M C U :=
    (hM.differentiableOn.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
      (hC.analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected h4 he
  have h2 : (2-z) ∈ U := by
    change 0 < (2-z).re
    norm_num [sub_re]
    linarith
  have hinv : exp (z*b) * exp (-z*b) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  have hgg : (Gamma z)⁻¹ ^ d * Gamma z ^ d = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos hz), one_pow]
  calc
    f z = (exp (z*b) * exp (-z*b)) * ((Gamma z)⁻¹ ^ d * Gamma z ^ d) * f z := by
      rw [hinv, hgg, one_mul, one_mul]
    _ = exp (z*b) * (Gamma z)⁻¹ ^ d * M z := by rw [heq hz]; dsimp only [C]; ring
    _ = _ := by
      rw [hfe, heq h2, show (1-z)*(-2*b) = z*b + (-(2-z))*b by ring, exp_add]
      dsimp only [C]
      ring

lemma rescale_top {θ : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ r : ℝ, θ =O[atTop] fun x ↦ x ^ (-r)) (r : ℝ) :
    (fun x ↦ θ (c*x)) =O[atTop] fun x ↦ x ^ r := by
  have ht : Tendsto (fun x : ℝ ↦ c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hb := (h (-r)).comp_tendsto ht
  simp only [neg_neg, Function.comp_def] at hb
  refine hb.trans (IsBigO.of_bound (c ^ r) ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.mul_rpow hc.le hx, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R3_H3_R1.H1 := by
  intro h1 h2 K _ _ _ E _ hreal hcm hj f hf hfL
  have hd2 : 2 ≤ Module.finrank ℚ K := by
    have hne : InfinitePlace.nrComplexPlaces K ≠ 0 :=
      fun he ↦ hreal (nrComplexPlaces_eq_zero_iff.mp he)
    have hdeg := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L2220-L2252 (via LTS Wiki)
  let d : ℕ := Module.finrank ℚ K
  let m : ℕ := d - 1
  have hm : 1 ≤ m := by dsimp [m, d]; omega
  have hm1 : m + 1 = d := by dsimp [m, d]; omega
  have ha0 : (fun n : ℕ ↦ (E.LFunction n : ℂ)) 0 = 0 := by
    change ((E.LFunction 0 : ℤ) : ℂ) = 0
    rw [ArithmeticFunction.map_zero, Int.cast_zero]
  have ha_sum : Summable fun n : ℕ ↦ ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 :=
    lFunction_summable_three K E
  let Wc : ℝ → ℂ := fun t ↦ ((∫ u : Fin m → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)
  let θ : ℝ → ℂ := fun x ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * Wc ((n : ℝ) * x)
  have hcont : ContinuousOn θ (Ioi 0) :=
    fun x₀ hx₀ ↦ (theta_continuousAt ha0 ha_sum hm hx₀).continuousWithinAt
  obtain ⟨A, _, hA_bound⟩ := theta_stretched_atTop ha0 ha_sum hm
  have htop : ∀ r : ℝ, θ =O[atTop] (fun x : ℝ ↦ x ^ (-r)) := by
    intro r
    let c : ℝ := ((m + 1 : ℕ) : ℝ) / 4
    let α : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    have hc : 0 < c := by dsimp [c]; positivity
    have hα : 0 < α := by dsimp [α]; positivity
    have hO1 : θ =O[atTop] (fun x : ℝ ↦ Real.exp (-(c * x ^ α))) := by
      refine IsBigO.of_bound A ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hA_bound x hx
    exact hO1.trans (stretched_exp_isBigO_rpow_atTop hc hα r)
  have hmellin : ∀ s : ℂ, 3 < s.re → mellin θ s = Complex.Gamma s ^ d * LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) s := by
    intro s hs
    have hW := hasMellin_kernel_multidim m (by linarith : 0 < s.re)
    rw [hm1] at hW
    have hLS := (lSeriesSummable_and_bound_of_three_le_re E (by linarith : 3 ≤ s.re)).1
    exact (hasMellin_tsum_unit ha0 hW hLS).2
  have hex : ∃ c : ℝ, 0 < c ∧
      let T := fun x : ℝ ↦ (x : ℂ) * θ (c*x)
      ∀ p q : ℚ, 0 < p → 0 < q →
        T (1 / (p : ℝ)) * T q = T (1 / (q : ℝ)) * T p := by
    rcases hj with hj | hj
    · exact h1 K E hreal hcm hj
    · exact h2 K E hreal hcm hj
  obtain ⟨c, hc, hdet⟩ := hex
  let F : ℝ → ℂ := fun x ↦ θ (c*x)
  have hcF : ∀ x > 0, ContinuousAt F x := by
    intro x hx
    exact (hcont.continuousAt (Ioi_mem_nhds (mul_pos hc hx))).comp (f := fun t : ℝ ↦ c*t)
      (continuousAt_const.mul continuousAt_id)
  obtain ⟨w, hw, hdiff, hfe⟩ := theta_pair F hcF (rescale_top hc htop) hdet
  have hmatch : ∀ s : ℂ, 3 < s.re →
      mellin F s = exp (-s * (Real.log c : ℂ)) * Gamma s ^ d * f s := by
    intro s hs
    dsimp only [F]
    rw [mellin_comp_mul_left θ s hc, hmellin s hs, hfL s (by linarith),
      smul_eq_mul, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hc.ne'),
      ← ofReal_log hc.le, mul_comm _ (-s), mul_assoc]
  refine ⟨-2 * Real.log c, w, hw, fun z hz hz' ↦ ?_⟩
  rw [ofReal_mul, ofReal_neg, ofReal_ofNat]
  exact remove_completion hdiff hfe hf hmatch z hz hz'

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R3_H3_R1_H1_R1
