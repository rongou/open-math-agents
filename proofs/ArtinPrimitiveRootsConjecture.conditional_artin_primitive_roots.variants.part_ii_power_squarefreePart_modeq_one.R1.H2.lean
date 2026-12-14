import OMAReductions.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_variants_part_ii_power_squarefreePart_modeq_one_R1
import Mathlib

/-!
Ultra-compact standalone proof of Hooley's GRH Artin primitive root theorems:
- `OMA_Artin.conditional_parts_i` (Artin conditional parts.i)
- `OMA_Artin.hooley_tail` (unified Hooley tail implying parts.ii.R1.H2 and both power variants)
-/

namespace OMA_Artin
open Module
open scoped Real NumberField nonZeroDivisors
noncomputable section
abbrev E1 := @Finset.sum_congr
abbrev E2 := @Finset.sum_le_sum
abbrev E3 := @Finset.sum_le_sum_of_subset_of_nonneg
abbrev E4 := @Finset.sum_nonneg
abbrev E5 := @Finset.sum_filter
abbrev E6 := @Finset.sum_subset
abbrev E7 := @Finset.sum_insert
abbrev E8 := @Finset.sum_singleton
abbrev E9 := @Finset.sum_const
abbrev F0 := @Finset.sum_comm
abbrev F1 := @Finset.sum_image
abbrev F2 := @Finset.sum_add_distrib
abbrev F3 := @Finset.sum_sub_distrib
abbrev F4 := @Finset.mul_sum
abbrev F5 := @Finset.sum_mul
abbrev F6 := @Finset.prod_congr
abbrev F7 := @Finset.prod_insert
abbrev F8 := @Finset.prod_mul_distrib
abbrev F9 := @Finset.prod_pow
abbrev G0 := @Finset.mem_filter
abbrev G1 := @Finset.mem_powerset
abbrev G2 := @Finset.mem_product
abbrev G3 := @Finset.card_le_card
abbrev G4 := @Finset.card_union_le
abbrev G5 := @Finset.card_univ
abbrev G6 := @Finset.filter_subset
abbrev G7 := @Finset.Icc_subset_Icc_right
abbrev G8 := @Finset.sum_filter_add_sum_filter_not
abbrev G9 := @Finset.sum_ite_eq'
abbrev H0 := @Finset.mem_biUnion
abbrev H1 := @Finset.mem_subtype
abbrev H3 := @Finset.dvd_prod_of_mem
abbrev H4 := @Finset.mem_insert_self
abbrev H5 := @Finset.mem_insert_of_mem
abbrev H6 := @MeasureTheory.integral_const_mul
abbrev H7 := @MeasureTheory.setIntegral_congr_fun
abbrev H8 := @MeasureTheory.lintegral_tsum
abbrev H9 := @MeasureTheory.ofReal_integral_eq_lintegral_ofReal
abbrev I0 := @MeasureTheory.integrableOn_const
abbrev I1 := @MeasureTheory.norm_integral_le_integral_norm
abbrev I2 := @Complex.ne_zero_of_re_pos
abbrev I3 := @Complex.abs_re_le_norm
abbrev I4 := @Complex.norm_cpow_eq_rpow_re_of_pos
abbrev I5 := @NumberField.discr_ne_zero
abbrev I6 := @IntermediateField.mem_adjoin_simple_self
abbrev I7 := @Polynomial.separable_X_pow_sub_C
abbrev I8 := @Polynomial.monic_X_pow_sub_C
abbrev I9 := @Polynomial.natDegree_X_pow_sub_C
abbrev J0 := @Polynomial.card_rootSet_eq_natDegree
abbrev J1 := @Polynomial.mem_rootSet_of_ne
abbrev J2 := @continuousOn_const
abbrev J3 := @continuous_const
abbrev J4 := @continuousOn_finsetSum
abbrev J5 := @measurableSet_Ioi
abbrev J6 := @Nat.mul_div_cancel'
abbrev J7 := @Nat.pos_of_ne_zero
abbrev J8 := @Real.exp_pos
abbrev J9 := @Real.norm_of_nonneg
abbrev K0 := @Nat.cast_nonneg
abbrev K1 := @Nat.prime_of_mem_primeFactors
abbrev K2 := @Subtype.ext
abbrev K3 := @Complex.ofReal_ne_zero
abbrev K4 := @Nat.dvd_of_mem_divisors
abbrev K5 := @Nat.le_of_dvd
abbrev K6 := @Nat.prod_primeFactors_of_squarefree
abbrev K7 := @Complex.cpow_def_of_ne_zero
abbrev K8 := @Nat.squarefree_mul_iff
abbrev K9 := @Real.rpow_pos_of_pos
abbrev L0 := @Nat.mem_primeFactors
abbrev L1 := @Nat.cast_ne_zero
abbrev L2 := @Real.log_nonneg
abbrev L3 := @Finset.mem_univ
abbrev L4 := @Complex.ofReal_mul
abbrev L5 := @Nat.dvd_of_mem_primeFactors
abbrev L6 := @Nat.card_eq_fintype_card
abbrev L7 := @Complex.exp_add
abbrev L8 := @ArithmeticFunction.vonMangoldt_nonneg
abbrev L9 := @Complex.norm_real
abbrev M0 := @Real.log_le_log
abbrev M1 := @Real.log_pos
abbrev M2 := @Nat.not_even_iff_odd
abbrev M3 := @LSeries.norm_term_eq
abbrev M4 := @FractionalIdeal.mem_spanSingleton_self
abbrev M5 := @Real.exp_le_exp
abbrev M6 := @FractionalIdeal.absNorm_nonneg
abbrev M7 := @Complex.norm_exp
abbrev M8 := @Set.mem_singleton_iff
abbrev M9 := @ZMod.pow_card_sub_one_eq_one
abbrev N0 := @Matrix.det_transpose
abbrev N1 := @Nat.one_le_iff_ne_zero
abbrev N2 := @Complex.ofReal_re
abbrev N3 := @Real.add_one_le_exp
abbrev N4 := @Multiset.mem_toFinset
abbrev N5 := @Nat.eq_zero_or_pos
abbrev N6 := @Real.sq_sqrt
abbrev N7 := @Real.exp_add
abbrev N8 := @Matrix.of_apply
abbrev N9 := @Metric.tendsto_nhds
abbrev O0 := @Nat.cast_pos
abbrev O1 := @Real.rpow_nonneg
abbrev O2 := @Real.log_le_sub_one_of_pos
abbrev O3 := @Prod.ext
abbrev O4 := @Matrix.diagonal_apply
abbrev O5 := @ZMod.intCast_zmod_eq_zero_iff_dvd
abbrev O6 := @Ideal.finite_setOfPred_absNorm_eq
abbrev O7 := @Nat.div_pos
abbrev O8 := @Real.rpow_add
abbrev O9 := @Nat.pos_of_mem_divisors
abbrev P0 := @Complex.mul_cpow_ofReal_nonneg
abbrev P1 := @Set.inter_subset_right
abbrev P2 := @Module.finrank_pos
abbrev P3 := @Matrix.transpose_apply
abbrev P4 := @Int.natAbs_ne_zero
abbrev P5 := @Complex.ofReal_sum
abbrev P6 := @Complex.ofReal_div
abbrev P7 := @Real.sqrt_pos
abbrev P8 := @Set.mem_inter_iff
abbrev P9 := @Set.ncard_coe_finset
abbrev Q0 := @Matrix.det_mul
abbrev Q1 := @Int.natAbs_pos
abbrev Q2 := @Real.norm_eq_abs
abbrev Q3 := @Nat.mem_divisors
abbrev Q4 := @Matrix.mul_apply
abbrev Q5 := @Nat.prod_primeFactors_dvd
abbrev Q6 := @Nat.totient_pos
abbrev Q7 := @Real.mul_self_sqrt
abbrev Q8 := @Nat.div_dvd_of_dvd
abbrev Q9 := @Complex.ofReal_pow
abbrev R0 := @Complex.ofReal_inv
abbrev R2 := @Nat.mul_div_cancel_left
abbrev R3 := @Set.mem_ofPred_eq
abbrev R4 := @Real.log_pow
abbrev R5 := @Real.log_exp
abbrev R6 := @Nat.cast_mul
abbrev R7 := @Submodule.subset_span
abbrev R8 := @Nat.pos_of_dvd_of_pos
abbrev R9 := @Int.squarefree_natAbs
abbrev S0 := @Nat.succ_ne_zero
abbrev S3 := @Real.rpow_one
abbrev S4 := @Real.rpow_neg
abbrev S5 := @Nat.primeFactors_mul
abbrev S6 := @Nat.pow_le_pow_right
abbrev S7 := @Complex.normSq_apply
abbrev S8 := @Nat.mem_divisorsAntidiagonal
abbrev S9 := @UniqueFactorizationMonoid.prime_of_normalized_factor
abbrev T0 := @Real.log_mul
abbrev T1 := @Set.finite_coe_iff
abbrev T2 := @Nat.eq_of_mul_eq_mul_right
abbrev T3 := @Nat.coprime_primes
abbrev T4 := @Ideal.absNorm_eq_zero_iff
abbrev T5 := @Real.sqrt_eq_rpow
abbrev T6 := @Nat.cast_le
abbrev T7 := @Complex.real_smul
abbrev T8 := @ZMod.natCast_eq_zero_iff
abbrev T9 := @Nat.mul_dvd_mul_iff_left
abbrev U0 := @Real.pi_gt_three
abbrev U1 := @Nat.gcd_pos_of_pos_left
abbrev U2 := @Matrix.one_apply
abbrev U3 := @Int.cast_ne_zero
abbrev U4 := @Real.exp_sum
abbrev U5 := @Nat.le_floor
abbrev U6 := @Nat.floor_le
abbrev U7 := @Ideal.prime_of_isPrime
abbrev U8 := @Complex.norm_of_nonneg
abbrev U9 := @Nat.one_le_cast
abbrev V0 := @Int.natCast_dvd
abbrev V1 := @Complex.sq_norm
abbrev V2 := @Set.image_univ
abbrev V3 := @Nat.odd_mul
abbrev V4 := @Finset.disjoint_left
abbrev V5 := @Complex.sub_re
abbrev V6 := @Complex.one_re
abbrev V7 := @Nat.pow_le_pow_left
abbrev V8 := @Ideal.prod_normalizedFactors_eq_self
abbrev V9 := @Finite.of_injective
abbrev W0 := @ArithmeticFunction.vonMangoldt_apply
abbrev W1 := @Real.rpow_mul
abbrev W2 := @Real.log_sqrt
abbrev W3 := @Nat.div_mul_cancel
abbrev W4 := @Complex.ofReal_sub
abbrev W5 := @Nat.totient_mul_prod_primeFactors
abbrev W6 := @Real.rpow_le_rpow_of_exponent_le
abbrev W7 := @Real.log_one
abbrev W8 := @Real.log_div
abbrev W9 := @Real.exp_log
abbrev X0 := @Real.dist_eq
abbrev X1 := @Nat.card_Icc
abbrev X2 := @Ideal.absNorm_bot
abbrev X3 := @Real.sqrt_nonneg
abbrev X4 := @Rat.cast_intCast
abbrev X5 := @Finset.mem_range
abbrev X6 := @Multiset.count_replicate_self
abbrev X7 := @Nat.totient_mul
abbrev X8 := @Matrix.diagonal_mul_diagonal
abbrev X9 := @Set.inter_subset_inter_left
abbrev Y0 := @Nat.prime_dvd_prime_iff_eq
abbrev Y1 := @Finset.mem_Icc
abbrev Y2 := @Nat.eq_of_mul_eq_mul_left
abbrev Y3 := @Nat.coprime_mul_iff_right
abbrev Y4 := @Int.natAbs_eq
abbrev Y5 := @Set.indicator_of_notMem
abbrev Y6 := @Nat.pow_right_injective
abbrev Y7 := @Multiset.prod_replicate
abbrev Y8 := @Real.exp_neg
abbrev Y9 := @Rat.cast_mul
abbrev Z0 := @Nat.cast_sub
abbrev Z1 := @Int.cast_smul_eq_zsmul
abbrev Z2 := @mul_le_mul_of_nonneg_left
abbrev Z3 := @mul_le_mul_of_nonneg_right
abbrev Z4 := @congrArg
abbrev Z5 := @norm_nonneg
abbrev Z6 := @div_le_div_of_nonneg_right
abbrev Z7 := @mul_nonneg
abbrev Z8 := @div_eq_mul_inv
abbrev Z9 := @mul_comm
abbrev aa := @tsum_mul_left
abbrev ab := @tendsto_natCast_atTop_atTop
abbrev ac := @norm_mul
abbrev ad := @one_mul
abbrev ae := @mul_ne_zero
abbrev af := @abs_nonneg
abbrev ag := @pow_ne_zero
abbrev ah := @div_le_div_iff₀
abbrev ai := @if_neg
abbrev aj := @tendsto_const_nhds
abbrev ak := @sq_nonneg
abbrev al := @mul_zero
abbrev am := @mul_pos
abbrev an := @tendsto_of_tendsto_of_tendsto_of_le_of_le'
abbrev ao := @le_abs_self
abbrev aq := @div_le_div_of_nonneg_left
abbrev ar := @even_iff_two_dvd
abbrev au := @isLittleO_log_rpow_atTop
abbrev av := @mul_one
abbrev aw := @tsum_congr
abbrev ax := @nsmul_eq_mul
abbrev ay := @le_div_iff₀
abbrev az := @div_le_iff₀
abbrev aA := @mul_le_mul
abbrev aB := @inv_nonneg
abbrev aC := @zero_mul
abbrev aD := @lt_of_le_of_lt
abbrev aE := @if_pos
abbrev aF := @zero_pow
abbrev aG := @inv_mul_cancel₀
abbrev aH := @two_ne_zero
abbrev aI := @lt_of_lt_of_le
abbrev aJ := @norm_div
abbrev aL := @add_zero
abbrev aM := @div_mul_eq_mul_div
abbrev aN := @one_ne_zero
abbrev aO := @sub_zero
abbrev aP := @pow_pos
abbrev aQ := @mul_pow
abbrev aR := @abs_le
abbrev aS := @div_nonneg
abbrev aT := @mul_right_injective₀
abbrev aU := @le_max_left
abbrev aV := @mul_inv_cancel₀
abbrev aW := @tsum_fintype
abbrev aX := @le_max_right
abbrev aY := @div_pos
abbrev aZ := @isPrimePow_nat_iff
abbrev ba := @orderOf_dvd_of_pow_eq_one
abbrev bb := @sub_ne_zero
abbrev bc := @map_pow
abbrev bd := @div_le_self
abbrev be := @dvd_mul_right
abbrev bf := @zero_add
abbrev bg := @true_and
abbrev bh := @sub_nonneg
abbrev bi := @tsum_nonneg
abbrev bj := @map_prod
abbrev bk := @map_intCast
abbrev bl := @div_self
abbrev bm := @abs_of_nonneg
abbrev bn := @pow_succ
abbrev bo := @one_div
abbrev bp := @zero_lt_one
abbrev bq := @zero_le_one
abbrev br := @inv_ne_zero
abbrev bs := @div_pow
abbrev bt := @squarefree_one
abbrev bu := @pow_nonneg
abbrev bv := @norm_pow
abbrev bw := @norm_inv
abbrev bx := @neg_add_cancel
abbrev bz := @eq_intCast
abbrev bA := @mul_lt_mul_of_pos_right
abbrev bB := @inv_anti₀
abbrev bC := @two_pos
abbrev bE := @one_pos
abbrev bF := @mul_lt_mul_of_pos_left
abbrev bG := @map_one
abbrev bH := @le_mul_of_one_le_right
abbrev bI := @inv_pos
abbrev bJ := @dvd_pow_self
abbrev bK := @dvd_mul_left
abbrev FI (K : Type) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K
abbrev CG (K : Type) [Field K] [NumberField K] := ClassGroup (𝓞 K)
abbrev IP := NumberField.InfinitePlace
abbrev NP := Nat.Primes
abbrev CF := CyclotomicField
abbrev HH := ArtinPrimitiveRootsConjecture.HooleyHypothesis
abbrev EH := ERH.ExtendedRiemannHypothesis

/- Section 1: Multivariate Lattice Gaussian Poisson Summation -/

section GaussianPoisson

open Complex Real Filter MeasureTheory Topology Finset Matrix
open scoped Real FourierTransform BigOperators

lemma q4 {c : ℝ} (e : 0 < c) :
    (λ x : ℝ ↦ rexp (-c * x ^ 2)) =O[cocompact ℝ] (λ x : ℝ ↦ |x| ^ (-2 : ℝ)) := by
  have d : (λ x : ℝ ↦ rexp (-c * x ^ 2)) =O[atTop] (λ x : ℝ ↦ |x| ^ (-2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [J9 (J8 _).le, J9 (by positivity),
      abs_of_pos hx, S4 hx.le, Real.rpow_two, ← Z8,
      neg_mul, Y8, ← bo, ah (J8 _) (sq_pos_of_pos hx)]
    have h : c * x ^ 2 ≤ rexp (c * x ^ 2) := by linarith [N3 (c * x ^ 2)]
    have j := Z2 h (aB.2 e.le)
    rw [← mul_assoc, aG e.ne', ad] at j
    linarith [Z9 c⁻¹ (rexp (c * x ^ 2))]
  rw [cocompact_eq_atBot_atTop, Asymptotics.isBigO_sup]
  exact ⟨by simpa only [Function.comp_def, neg_sq, abs_neg] using d.comp_tendsto tendsto_neg_atBot_atTop, d⟩

lemma d8 {c : ℝ} (l : 0 < c) (ξ : ℝ) :
    Summable (λ k : ℤ ↦ cexp (-(π / c : ℂ) * ((k : ℂ) - ξ) ^ 2)) := by
  have e : 0 < π / c := aY Real.pi_pos l
  have h (s : ℝ) : (λ x : ℝ ↦ rexp (-(π / c) * (x - s) ^ 2)) =O[atTop] (λ x : ℝ ↦ |x| ^ (-2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (4 * (π / c)⁻¹) ?_
    filter_upwards [eventually_gt_atTop (max 1 (2 * |s|))] with x hx
    have o : 1 < x := aD (aU _ _) hx
    have r : 2 * |s| < x := aD (aX _ _) hx
    have u : x / 2 ≤ x - s := by have := ao s; linarith
    have n : (π / c) * (x / 2) ^ 2 ≤ rexp ((π / c) * (x - s) ^ 2) := by
      have := N3 ((π / c) * (x - s) ^ 2)
      nlinarith [Z2 (show (x / 2) ^ 2 ≤ (x - s) ^ 2 by nlinarith) e.le]
    rw [J9 (J8 _).le, J9 (by positivity),
      abs_of_pos (by linarith : 0 < x), S4 (by linarith : 0 ≤ x), Real.rpow_two,
      neg_mul, Y8, ← bo, ← Z8,
      ah (J8 _) (sq_pos_of_pos (by linarith : 0 < x))]
    have w : x ^ 2 ≤ 4 * (π / c)⁻¹ * rexp ((π / c) * (x - s) ^ 2) := by
      have := Z2 n (show 0 ≤ 4 * (π / c)⁻¹ by positivity)
      have v : 4 * (π / c)⁻¹ * (π / c * (x / 2) ^ 2) = x ^ 2 := by field_simp [e.ne']; ring
      linarith
    linarith
  have j : (λ x : ℝ ↦ rexp (-(π / c) * (x - ξ) ^ 2)) =O[cocompact ℝ] (λ x : ℝ ↦ |x| ^ (-2 : ℝ)) := by
    rw [cocompact_eq_atBot_atTop, Asymptotics.isBigO_sup]
    refine ⟨?_, h ξ⟩
    have := (h (-ξ)).comp_tendsto tendsto_neg_atBot_atTop
    simpa only [Function.comp_def, show ∀ x : ℝ, (-x - -ξ) ^ 2 = (x - ξ) ^ 2 from λ x ↦ by ring, abs_neg] using this
  refine Summable.of_norm ?_
  have d (k : ℤ) : ‖cexp (-(π / c : ℂ) * ((k : ℂ) - ξ) ^ 2)‖ =
      rexp (-(π / c) * ((k : ℝ) - ξ) ^ 2) := by
    rw [M7]; congr 1
    rw [show (-(π / c : ℂ) * ((k : ℂ) - ξ) ^ 2) = (((-(π / c) * ((k : ℝ) - ξ) ^ 2 : ℝ) : ℂ)) by push_cast; ring,
      N2]
  simp_rw [d]
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) (j.comp_tendsto Int.tendsto_coe_cofinite)

lemma t4 {c : ℝ} (o : 0 < c) (α ξ : ℝ) :
    (∑' n : ℤ, cexp (-π * c * ((n : ℂ) + α) ^ 2 + 2 * π * I * ξ * n)) =
      (√c : ℂ)⁻¹ *
        ∑' k : ℤ, cexp (-(π / c : ℂ) * ((k : ℂ) - ξ) ^ 2 + 2 * π * I * ((k : ℂ) - ξ) * α) := by
  let f : ℝ → ℂ := λ x ↦ cexp (-π * (c : ℂ) * (x : ℂ) ^ 2 + 2 * π * (I * ξ) * (x : ℂ))
  have u := fourier_gaussian_pi' (by simpa using o : 0 < (c : ℂ).re) (I * ξ)
  have h (x : ℝ) : ‖f x‖ = rexp (-(π * c) * x ^ 2) := by
    dsimp only [f]; rw [M7]; congr 1
    rw [show -π * (c : ℂ) * (x : ℂ) ^ 2 + 2 * π * (I * ξ) * (x : ℂ) =
        ((-(π * c) * x ^ 2 : ℝ) : ℂ) + ((2 * π * ξ * x : ℝ) : ℂ) * I by push_cast; ring,
      add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, aL]
  have l : f =O[cocompact ℝ] (λ x : ℝ ↦ |x| ^ (-2 : ℝ)) := by
    rw [← Asymptotics.isBigO_norm_left]; simp_rw [h]
    simpa only [J9 (J8 _).le] using (q4 (am Real.pi_pos o)).norm_left
  have d (t : ℝ) : 𝓕 f t = (√c : ℂ)⁻¹ * cexp (-(π / c : ℂ) * ((t : ℂ) - ξ) ^ 2) := by
    change (𝓕 λ x : ℝ ↦ cexp (-π * (c : ℂ) * (x : ℂ) ^ 2 + 2 * π * (I * ξ) * (x : ℂ))) t = _
    rw [u]; dsimp only; congr 1
    · rw [bo, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow o.le, ← T5]
    · congr 1; simp only [← mul_assoc, I_mul_I]; ring
  have j : Summable (λ k : ℤ ↦ 𝓕 f k) := by
    simp_rw [d]; exact (d8 o ξ).mul_left _
  have r := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (by fun_prop : Continuous f) one_lt_two l j α
  have e := Z4 (λ z : ℂ ↦ cexp (-2 * π * I * ξ * α) * z) r
  rw [← aa, ← aa] at e
  calc (∑' n : ℤ, cexp (-π * c * ((n : ℂ) + α) ^ 2 + 2 * π * I * ξ * n))
      = ∑' n : ℤ, cexp (-2 * π * I * ξ * α) * f (α + n) :=
        aw λ n ↦ by dsimp only [f]; rw [← L7]; congr 1; push_cast; ring
    _ = ∑' k : ℤ, cexp (-2 * π * I * ξ * α) * (𝓕 f k * fourier k (α : UnitAddCircle)) := e
    _ = (√c : ℂ)⁻¹ *
          ∑' k : ℤ, cexp (-(π / c : ℂ) * ((k : ℂ) - ξ) ^ 2 + 2 * π * I * ((k : ℂ) - ξ) * α) := by
        rw [← aa]; refine aw λ k ↦ ?_
        rw [d, fourier_coe_apply]; simp only [ofReal_one, div_one, ofReal_intCast]
        have v : cexp (-2 * π * I * ξ * α) * (cexp (-(π / c : ℂ) * ((k : ℂ) - ξ) ^ 2) *
            cexp (2 * π * I * (k : ℂ) * α)) =
            cexp (-(π / c : ℂ) * ((k : ℂ) - ξ) ^ 2 + 2 * π * I * ((k : ℂ) - ξ) * α) := by
          rw [← L7, ← L7]; congr 1; ring
        linear_combination (√c : ℂ)⁻¹ * v

lemma h9 :
    ∀ {n : ℕ} (f : Fin n → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable (λ m : Fin n → ℤ ↦ ∏ j, f j (m j))
  | 0, _, _, _ => Summable.of_finite
  | n + 1, f, d, o => by
    let h : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      ⟨λ p ↦ Fin.cons p.1 p.2, λ g ↦ (g 0, λ j ↦ g j.succ), λ ⟨_, _⟩ ↦ rfl,
        λ g ↦ by ext i; refine Fin.cases rfl (λ _ ↦ rfl) i⟩
    have l := h9 (λ j ↦ f j.succ) (λ j k ↦ d j.succ k) (λ j ↦ o j.succ)
    have e := (o 0).mul_of_nonneg l (d 0) (λ m ↦ Finset.prod_nonneg λ j _ ↦ d j.succ (m j))
    refine (h.summable_iff.1 ?_)
    refine e.congr λ ⟨m₀, m⟩ ↦ ?_
    simp [h, Fin.prod_univ_succ]

lemma c4 {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) (ξ : Fin n → ℝ) :
    Summable (λ m : Fin n → ℤ ↦ rexp (-π * ∑ i, (B.mulVec (λ j ↦ (m j : ℝ) - ξ j) i) ^ 2)) := by
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := ((Matrix.toLin' B).equivOfDetNeZero (by simpa using hB)).toContinuousLinearEquiv
  let C : ℝ := max 1 ‖e.symm.toContinuousLinearMap‖
  have hC : 0 < C := aI bE (aU _ _)
  have d (v : Fin n → ℝ) : ‖v‖ ^ 2 ≤ C ^ 2 * ∑ i, (B.mulVec v i) ^ 2 := by
    have h1 : ‖v‖ ≤ C * ‖e v‖ := by
      calc ‖v‖ = ‖e.symm (e v)‖ := by simp
        _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e v‖ := e.symm.toContinuousLinearMap.le_opNorm (e v)
        _ ≤ C * ‖e v‖ := Z3 (aX _ _) (Z5 _)
    have h2 : ‖e v‖ ^ 2 ≤ ∑ i, (B.mulVec v i) ^ 2 := by
      rw [Pi.norm_def]
      obtain rfl | r := N5 n
      · simp
      · have w : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, r⟩, L3 _⟩
        obtain ⟨i₀, _, u⟩ := Finset.exists_mem_eq_sup Finset.univ w (λ i : Fin n ↦ ‖e v i‖₊)
        rw [u]; simp only [coe_nnnorm, Q2, sq_abs]
        exact Finset.single_le_sum (f := λ i ↦ (B.mulVec v i) ^ 2) (λ i _ ↦ ak _) (L3 i₀)
    exact (show ‖v‖ ^ 2 ≤ C ^ 2 * ‖e v‖ ^ 2 by nlinarith [Z5 v, Z5 (e v)]).trans
      (Z2 h2 (ak C))
  let γ : ℝ := π / (C ^ 2 * max 1 (n : ℝ))
  have hγ : 0 < γ := by have : (0 : ℝ) < max 1 (n : ℝ) := aI bE (aU _ _); positivity
  have o : Summable (λ m : Fin n → ℤ ↦ ∏ j : Fin n, rexp (-γ * ((m j : ℝ) - ξ j) ^ 2)) := by
    refine h9 (λ j k ↦ rexp (-γ * ((k : ℝ) - ξ j) ^ 2))
      (λ _ _ ↦ (J8 _).le) λ j ↦ ?_
    refine ((d8 (aY Real.pi_pos hγ) (ξ j)).norm).congr λ k ↦ ?_
    rw [M7]; congr 1
    rw [show (-(π / ((π / γ : ℝ) : ℂ)) * ((k : ℂ) - ξ j) ^ 2) = (((-γ * ((k : ℝ) - ξ j) ^ 2 : ℝ) : ℂ)) by
      push_cast; field_simp [Real.pi_ne_zero, hγ.ne'], N2]
  refine Summable.of_nonneg_of_le (λ _ ↦ (J8 _).le) (λ m ↦ ?_) o
  rw [← U4, M5, ← F4]
  have l : (0 : ℝ) < max 1 (n : ℝ) := aI bE (aU _ _)
  have h : ∑ j : Fin n, ((m j : ℝ) - ξ j) ^ 2 ≤ max 1 (n : ℝ) * ‖λ j ↦ (m j : ℝ) - ξ j‖ ^ 2 := by
    have h0 (j : Fin n) : ((m j : ℝ) - ξ j) ^ 2 ≤ ‖λ j ↦ (m j : ℝ) - ξ j‖ ^ 2 := by
      have := norm_le_pi_norm (λ j ↦ (m j : ℝ) - ξ j) j
      rw [Q2] at this; nlinarith [af ((m j : ℝ) - ξ j), sq_abs ((m j : ℝ) - ξ j)]
    calc ∑ j : Fin n, ((m j : ℝ) - ξ j) ^ 2
        ≤ ∑ _j : Fin n, ‖λ j ↦ (m j : ℝ) - ξ j‖ ^ 2 := E2 λ j _ ↦ h0 j
      _ = (n : ℝ) * ‖λ j ↦ (m j : ℝ) - ξ j‖ ^ 2 := by simp
      _ ≤ max 1 (n : ℝ) * ‖λ j ↦ (m j : ℝ) - ξ j‖ ^ 2 := Z3 (aX _ _) (ak _)
  have h1 := d (λ j ↦ (m j : ℝ) - ξ j)
  have h2 : γ * ∑ j : Fin n, ((m j : ℝ) - ξ j) ^ 2 ≤ π * ∑ i, (B.mulVec (λ j ↦ (m j : ℝ) - ξ j) i) ^ 2 := by
    calc γ * ∑ j : Fin n, ((m j : ℝ) - ξ j) ^ 2
        ≤ γ * (max 1 (n : ℝ) * ‖λ j ↦ (m j : ℝ) - ξ j‖ ^ 2) := Z2 h hγ.le
      _ ≤ γ * (max 1 (n : ℝ) * (C ^ 2 * ∑ i, (B.mulVec (λ j ↦ (m j : ℝ) - ξ j) i) ^ 2)) :=
          Z2 (Z2 h1 l.le) hγ.le
      _ = π * ∑ i, (B.mulVec (λ j ↦ (m j : ℝ) - ξ j) i) ^ 2 := by dsimp only [γ]; field_simp [hC.ne', l.ne']
  linarith

lemma q9 {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : v ≠ 0) :
    ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Q * Qᵀ = 1 ∧ |Q.det| = 1 ∧ Q.mulVec v = Fin.cons (α := λ _ ↦ ℝ) (√(∑ i, v i ^ 2)) 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let e : E := (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm v
  have u1 : e ≠ 0 := λ h ↦ hv (by simpa [e] using Z4 (WithLp.equiv 2 _) h)
  have r : ‖e‖ ^ 2 = ∑ i, v i ^ 2 := by
    rw [EuclideanSpace.norm_eq, N6 (E4 λ _ _ ↦ ak _)]; simp [e]
  have d : 0 < ‖e‖ := norm_pos_iff.2 u1
  let o : E := (‖e‖)⁻¹ • e
  have h2 : ‖o‖ = 1 := by simp [o, norm_smul, abs_of_pos d, aG d.ne']
  let S : Submodule ℝ E := Submodule.span ℝ {o}
  have h5 : finrank ℝ Sᗮ = n := by
    have w := Submodule.finrank_add_finrank_orthogonal S
    have hS : finrank ℝ S = 1 := finrank_span_singleton (norm_ne_zero_iff.1 (by rw [h2]; exact aN))
    rw [finrank_euclideanSpace_fin] at w; omega
  let l : OrthonormalBasis (Fin n) ℝ Sᗮ := (stdOrthonormalBasis ℝ Sᗮ).reindex (Fintype.equivFinOfCardEq (by simp [h5]))
  let u : Fin (n + 1) → E := Fin.cons o (λ j ↦ (l j : E))
  have h0 : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro i j
    refine Fin.cases ?_ (λ i' ↦ ?_) i <;> refine Fin.cases ?_ (λ j' ↦ ?_) j
    · simp [u, h2]
    · simp only [u, Fin.cons_zero, Fin.cons_succ, ai (Fin.succ_ne_zero j').symm]
      exact (Submodule.mem_orthogonal S _).1 (l j').2 o (R7 (Set.mem_singleton _))
    · simp only [u, Fin.cons_succ, Fin.cons_zero, ai (Fin.succ_ne_zero i')]
      exact (Submodule.mem_orthogonal' S _).1 (l i').2 o (R7 (Set.mem_singleton _))
    · simp only [u, Fin.cons_succ, Fin.succ_inj]
      exact (orthonormal_iff_ite.1 l.orthonormal) i' j'
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of λ i j ↦ (u i).ofLp j
  have h3 : Q * Qᵀ = 1 := by
    ext i j; simp only [Q4, P3, N8, U2, Q]
    have h := (orthonormal_iff_ite.1 h0) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    convert h using 1; exact E1 rfl λ k _ ↦ by simp [Z9]
  have h4 : |Q.det| = 1 := by
    have w : Q.det ^ 2 = 1 := by
      have := Z4 Matrix.det h3
      rwa [Q0, N0, Matrix.det_one, ← sq] at this
    nlinarith [sq_abs Q.det, af Q.det]
  refine ⟨Q, h3, h4, ?_⟩
  ext i; refine Fin.cases ?_ (λ i' ↦ ?_) i
  · simp only [Matrix.mulVec, dotProduct, Q, N8, Fin.cons_zero]
    have w : ∑ j, (u 0).ofLp j * v j = inner ℝ (u 0) e := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; exact E1 rfl λ k _ ↦ by simp [e, Z9]
    rw [w]; dsimp only [u, o]; rw [Fin.cons_zero]
    rw [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial, ← r, Real.sqrt_sq d.le]
    field_simp [d.ne']
  · simp only [Matrix.mulVec, dotProduct, Q, N8, Fin.cons_succ, Pi.zero_apply]
    have w : ∑ j, (u i'.succ).ofLp j * v j = inner ℝ (u i'.succ) e := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; exact E1 rfl λ k _ ↦ by simp [e, Z9]
    rw [w]; dsimp only [u]; rw [Fin.cons_succ]
    have u2 : e ∈ S := by
      rw [show e = ‖e‖ • o by simp [o, smul_smul, aV d.ne']]
      exact Submodule.smul_mem _ _ (R7 (Set.mem_singleton _))
    exact (Submodule.mem_orthogonal' S _).1 (l i').2 e u2

theorem i9 :
    ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (_hB : B.det ≠ 0) (ξ : Fin n → ℝ),
      (∑' m : Fin n → ℤ, cexp (-π * ∑ i, ((B.mulVec (λ j ↦ (m j : ℝ)) i : ℝ) : ℂ) ^ 2 +
          2 * π * I * ∑ j, (ξ j : ℂ) * (m j : ℂ))) =
        ((|B.det| : ℝ) : ℂ)⁻¹ *
          ∑' k : Fin n → ℤ, cexp (-π * ∑ i, (((Bᵀ)⁻¹.mulVec (λ j ↦ (k j : ℝ) - ξ j) i : ℝ) : ℂ) ^ 2)
  | 0, B, _, ξ => by simp [Matrix.det_isEmpty]
  | n + 1, B, hB, ξ => by
    let v₀ : Fin (n + 1) → ℝ := λ i ↦ B i 0
    have hv₀ : v₀ ≠ 0 := λ h0 ↦ hB (Matrix.det_eq_zero_of_column_eq_zero 0 λ i ↦ congrFun h0 i)
    obtain ⟨Q, hQQT, hQdet, hQv₀⟩ := q9 v₀ hv₀
    have hQTQ : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQQT
    have hQnorm (w : Fin (n + 1) → ℝ) : ∑ i, (Q.mulVec w i) ^ 2 = ∑ i, w i ^ 2 := by
      have h1 : (Q.mulVec w) ⬝ᵥ (Q.mulVec w) = w ⬝ᵥ w := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hQTQ, Matrix.vecMul_one]
      simpa only [dotProduct, sq] using h1
    let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Q * B
    have hRdet : |R.det| = |B.det| := by rw [Q0, abs_mul, hQdet, ad]
    have z0 : R.det ≠ 0 := λ h0 ↦ hB (abs_eq_zero.1 (by rw [← hRdet, h0, abs_zero]))
    let c : ℝ := ∑ i, v₀ i ^ 2
    have hc : 0 < c := by
      obtain ⟨i, hi⟩ : ∃ i, v₀ i ≠ 0 := by by_contra h; push Not at h; exact hv₀ (funext h)
      exact Finset.sum_pos' (λ _ _ ↦ ak _) ⟨i, L3 i, sq_pos_of_ne_zero hi⟩
    have hR0 (i : Fin (n + 1)) : R i 0 = Fin.cons (α := λ _ ↦ ℝ) (√c) 0 i := by
      simpa [R, Q4, Matrix.mulVec, dotProduct, v₀, c] using congrFun hQv₀ i
    let r : Fin n → ℝ := λ j ↦ R 0 j.succ
    let e : Matrix (Fin n) (Fin n) ℝ := Matrix.of λ i j ↦ R i.succ j.succ
    let α : Fin n → ℝ := λ j ↦ r j / √c
    have hsqc : √c ≠ 0 := (P7.2 hc).ne'
    have hdetR : R.det = √c * e.det := by
      rw [Matrix.det_succ_column_zero]
      simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, ad, hR0, Fin.cons_zero, Fin.cons_succ,
        Pi.zero_apply, al, aC, Finset.sum_const_zero, aL]
      rfl
    have h4 : e.det ≠ 0 := λ h0 ↦ z0 (by rw [hdetR, h0, al])
    have hRdet_abs : |B.det| = √c * |e.det| := by
      rw [← hRdet, hdetR, abs_mul, abs_of_pos (P7.2 hc)]
    have hRmul (l : ℝ) (m : Fin n → ℝ) :
        ∑ i, (B.mulVec (Fin.cons l m) i) ^ 2 = c * (l + ∑ j, α j * m j) ^ 2 + ∑ i, (e.mulVec m i) ^ 2 := by
      rw [← hQnorm, Matrix.mulVec_mulVec]
      change ∑ i, (R.mulVec (Fin.cons l m) i) ^ 2 = _
      rw [Fin.sum_univ_succ]; congr 1
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hR0, Fin.cons_zero, Fin.cons_succ]
        have h1 : √c * l + ∑ j, R 0 j.succ * m j = √c * (l + ∑ j, α j * m j) := by
          rw [mul_add, F4]; congr 1
          exact E1 rfl λ j _ ↦ by dsimp only [α, r]; field_simp [hsqc]
        rw [h1, aQ, N6 hc.le]
      · exact E1 rfl λ i _ ↦ by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hR0, Fin.cons_succ, Pi.zero_apply,
            aC, bf, e, N8]
    have hRinv (y₀ : ℝ) (y : Fin n → ℝ) :
        ∑ i, ((Bᵀ)⁻¹.mulVec (Fin.cons y₀ y) i) ^ 2 =
          y₀ ^ 2 / c + ∑ i, ((eᵀ)⁻¹.mulVec (λ j ↦ y j - y₀ * α j) i) ^ 2 := by
      have hRT_inv : Q * (Bᵀ)⁻¹ = (Rᵀ)⁻¹ := by
        have h1 : (Q * (Bᵀ)⁻¹) * Rᵀ = 1 := by
          calc (Q * (Bᵀ)⁻¹) * Rᵀ = Q * ((Bᵀ)⁻¹ * Bᵀ) * Qᵀ := by simp [R, Matrix.transpose_mul, Matrix.mul_assoc]
            _ = Q * 1 * Qᵀ := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (by rw [N0]; exact hB))]
            _ = 1 := by rw [Matrix.mul_one, hQQT]
        calc Q * (Bᵀ)⁻¹ = (Q * (Bᵀ)⁻¹) * (Rᵀ * (Rᵀ)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (by rw [N0]; exact z0)), Matrix.mul_one]
          _ = ((Q * (Bᵀ)⁻¹) * Rᵀ) * (Rᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = (Rᵀ)⁻¹ := by rw [h1, Matrix.one_mul]
      rw [← hQnorm, Matrix.mulVec_mulVec, hRT_inv]
      let z : Fin (n + 1) → ℝ := Fin.cons (y₀ / √c) ((eᵀ)⁻¹.mulVec (λ j ↦ y j - y₀ * α j))
      have hRz : Rᵀ.mulVec z = Fin.cons y₀ y := by
        ext i; refine Fin.cases ?_ (λ i' ↦ ?_) i
        · simp only [Matrix.mulVec, dotProduct, P3, Fin.sum_univ_succ, hR0,
            Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, aC, Finset.sum_const_zero, aL, z]
          field_simp [hsqc]
        · change (∑ j : Fin (n + 1), R j i'.succ * z j) = y i'
          rw [Fin.sum_univ_succ]; dsimp only [z]; rw [Fin.cons_zero]
          have h1 : R 0 i'.succ * (y₀ / √c) = y₀ * α i' := by dsimp only [α, r]; field_simp [hsqc]
          have h2 : ∑ j : Fin n, R j.succ i'.succ * (Fin.cons (α := λ _ ↦ ℝ) (y₀ / √c)
              ((eᵀ)⁻¹.mulVec (λ k ↦ y k - y₀ * α k)) j.succ) = y i' - y₀ * α i' := by
            have := congrFun (Matrix.mulVec_mulVec (λ k ↦ y k - y₀ * α k) eᵀ (eᵀ)⁻¹) i'
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (by rw [N0]; exact h4)),
              Matrix.one_mulVec] at this
            simpa only [Fin.cons_succ, Matrix.mulVec, dotProduct, e, P3, N8] using this
          rw [h1, h2]; ring
      have hzeq : (Rᵀ)⁻¹.mulVec (Fin.cons y₀ y) = z := by
        rw [← hRz, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (by rw [N0]; exact z0)),
          Matrix.one_mulVec]
      rw [hzeq, Fin.sum_univ_succ]; simp only [z, Fin.cons_zero, Fin.cons_succ, bs, N6 hc.le]
    let o : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      ⟨λ p ↦ Fin.cons p.1 p.2, λ f ↦ (f 0, λ j ↦ f j.succ), λ ⟨_, _⟩ ↦ rfl,
        λ f ↦ by ext i; refine Fin.cases rfl (λ _ ↦ rfl) i⟩
    have u1 {k : ℕ} (u v : Fin k → ℝ) :
        (-π * ∑ i, (u i : ℂ) ^ 2 + 2 * π * I * ∑ j, (v j : ℂ)).re = -π * ∑ i, u i ^ 2 := by
      have hu : (∑ i, (u i : ℂ) ^ 2) = ((∑ i, u i ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      have hv : (∑ j, (v j : ℂ)) = ((∑ j, v j : ℝ) : ℂ) := by push_cast; rfl
      rw [hu, hv, show -π * ((∑ i, u i ^ 2 : ℝ) : ℂ) + 2 * π * I * ((∑ j, v j : ℝ) : ℂ) =
          ((-π * ∑ i, u i ^ 2 : ℝ) : ℂ) + ((2 * π * ∑ j, v j : ℝ) : ℂ) * I by push_cast; ring,
        add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, aL]
    have h3 : Summable (λ p : ℤ × (Fin n → ℤ) ↦
        cexp (-π * ∑ i, ((B.mulVec (λ j ↦ (o p j : ℝ)) i : ℝ) : ℂ) ^ 2 +
          2 * π * I * ∑ j, (ξ j : ℂ) * (o p j : ℂ))) := by
      refine Summable.of_norm ?_
      have h0 : Summable (λ m : Fin (n + 1) → ℤ ↦ rexp (-π * ∑ i, (B.mulVec (λ j ↦ (m j : ℝ)) i) ^ 2)) := by
        simpa using c4 B hB 0
      refine (h0.comp_injective o.injective).congr λ p ↦ ?_
      dsimp only [Function.comp_def]; rw [M7]; congr 1
      have hre := u1 (B.mulVec λ j ↦ (o p j : ℝ)) (λ j ↦ ξ j * (o p j : ℝ))
      simp only [ofReal_mul, ofReal_intCast] at hre; exact hre.symm
    let G (m : Fin n → ℤ) (d : ℤ) : ℂ :=
      (√c : ℂ)⁻¹ * cexp (-(π / c : ℂ) * ((d : ℂ) - ξ 0) ^ 2) *
        cexp (-π * ∑ i, ((e.mulVec (λ j ↦ (m j : ℝ)) i : ℝ) : ℂ) ^ 2 +
          2 * π * I * ∑ j, (((ξ j.succ + ((d : ℝ) - ξ 0) * α j : ℝ) : ℂ)) * (m j : ℂ))
    have hG_sum : Summable (Function.uncurry G) := by
      refine Summable.of_norm ?_
      have h1 := (d8 hc (ξ 0)).norm.mul_left ‖(√c : ℂ)⁻¹‖
      have h2 : Summable (λ m : Fin n → ℤ ↦ rexp (-π * ∑ i, (e.mulVec (λ j ↦ (m j : ℝ)) i) ^ 2)) := by
        simpa using c4 e h4 0
      refine (h2.mul_of_nonneg h1 (λ _ ↦ (J8 _).le) (λ _ ↦ Z7 (Z5 _) (Z5 _))).congr λ ⟨m, d⟩ ↦ ?_
      simp only [Function.uncurry, G, ac, M7]
      have hre := u1 (e.mulVec λ j ↦ (m j : ℝ)) (λ j ↦ (ξ j.succ + ((d : ℝ) - ξ 0) * α j) * (m j : ℝ))
      simp only [ofReal_mul, ofReal_intCast] at hre; rw [hre]; ring
    have h5 : Summable (λ p : ℤ × (Fin n → ℤ) ↦
        cexp (-π * ∑ i, (((Bᵀ)⁻¹.mulVec (λ j ↦ (o p j : ℝ) - ξ j) i : ℝ) : ℂ) ^ 2)) := by
      refine Summable.of_norm ?_
      have hBi : (Bᵀ)⁻¹.det ≠ 0 := by rw [Matrix.det_nonsing_inv, N0, Ring.inverse_eq_inv']; exact br hB
      refine ((c4 (Bᵀ)⁻¹ hBi ξ).comp_injective o.injective).congr λ p ↦ ?_
      dsimp only [Function.comp_def]; rw [M7]; congr 1
      rw [show -π * ∑ i, (((Bᵀ)⁻¹.mulVec (λ j ↦ (o p j : ℝ) - ξ j) i : ℝ) : ℂ) ^ 2 =
          ((-π * ∑ i, ((Bᵀ)⁻¹.mulVec (λ j ↦ (o p j : ℝ) - ξ j) i) ^ 2 : ℝ) : ℂ) by push_cast; rfl, N2]
    calc (∑' m : Fin (n + 1) → ℤ, cexp (-π * ∑ i, ((B.mulVec (λ j ↦ (m j : ℝ)) i : ℝ) : ℂ) ^ 2 +
            2 * π * I * ∑ j, (ξ j : ℂ) * (m j : ℂ)))
        = ∑' m : Fin n → ℤ, ∑' l : ℤ,
            cexp (-π * ∑ i, ((B.mulVec (λ j ↦ (o (l, m) j : ℝ)) i : ℝ) : ℂ) ^ 2 +
              2 * π * I * ∑ j, (ξ j : ℂ) * (o (l, m) j : ℂ)) := by
          rw [← o.tsum_eq, Summable.tsum_prod' h3 (λ l ↦ h3.comp_injective λ a b h ↦ by cases h; rfl)]
          exact (Summable.tsum_comm (f := λ l m ↦ cexp (-π * ∑ i, ((B.mulVec (λ j ↦ (o (l, m) j : ℝ)) i : ℝ) : ℂ) ^ 2 +
            2 * π * I * ∑ j, (ξ j : ℂ) * (o (l, m) j : ℂ))) h3).symm
      _ = ∑' m : Fin n → ℤ, ∑' d : ℤ, G m d := by
          refine aw λ m ↦ ?_
          have u2 (l : ℤ) : (λ j : Fin (n + 1) ↦ (o (l, m) j : ℝ)) = Fin.cons (l : ℝ) (λ j ↦ (m j : ℝ)) := by
            ext j; refine Fin.cases rfl (λ _ ↦ rfl) j
          have hstep (l : ℤ) :
              cexp (-π * ∑ i, ((B.mulVec (λ j ↦ (o (l, m) j : ℝ)) i : ℝ) : ℂ) ^ 2 +
                2 * π * I * ∑ j, (ξ j : ℂ) * (o (l, m) j : ℂ)) =
              cexp (-π * ∑ i, ((e.mulVec (λ j ↦ (m j : ℝ)) i : ℝ) : ℂ) ^ 2 +
                2 * π * I * ∑ j, (ξ j.succ : ℂ) * (m j : ℂ)) *
              cexp (-π * c * ((l : ℂ) + ∑ j, α j * (m j : ℝ)) ^ 2 + 2 * π * I * ξ 0 * l) := by
            rw [← L7]; congr 1
            have hmc := Z4 (λ r : ℝ ↦ (r : ℂ)) (hRmul (l : ℝ) (λ j ↦ (m j : ℝ)))
            simp only [ofReal_sum, ofReal_pow, ofReal_add, ofReal_mul] at hmc
            rw [u2 l, hmc, Fin.sum_univ_succ]; simp only [o, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
            push_cast; ring
          simp_rw [hstep, aa, t4 hc (∑ j, α j * (m j : ℝ)) (ξ 0), ← aa]
          refine aw λ d ↦ ?_
          dsimp only [G]
          have hcomb : cexp (-π * ∑ i, ((e.mulVec (λ j ↦ (m j : ℝ)) i : ℝ) : ℂ) ^ 2 +
                2 * π * I * ∑ j, (ξ j.succ : ℂ) * (m j : ℂ)) *
              cexp (-(π / c : ℂ) * ((d : ℂ) - ξ 0) ^ 2 +
                2 * π * I * ((d : ℂ) - ξ 0) * ((∑ j, α j * (m j : ℝ) : ℝ) : ℂ)) =
              cexp (-(π / c : ℂ) * ((d : ℂ) - ξ 0) ^ 2) *
              cexp (-π * ∑ i, ((e.mulVec (λ j ↦ (m j : ℝ)) i : ℝ) : ℂ) ^ 2 +
                2 * π * I * ∑ j, (((ξ j.succ + ((d : ℝ) - ξ 0) * α j : ℝ) : ℂ)) * (m j : ℂ)) := by
            rw [← L7, ← L7]; congr 1
            have hsum : (∑ j, (((ξ j.succ + ((d : ℝ) - ξ 0) * α j : ℝ) : ℂ)) * (m j : ℂ)) =
                (∑ j, (ξ j.succ : ℂ) * (m j : ℂ)) + ((d : ℂ) - ξ 0) * ((∑ j, α j * (m j : ℝ) : ℝ) : ℂ) := by
              rw [ofReal_sum, F4, ← F2]
              exact E1 rfl λ j _ ↦ by push_cast; ring
            rw [hsum]; ring
          linear_combination (√c : ℂ)⁻¹ * hcomb
      _ = ∑' d : ℤ, ∑' m : Fin n → ℤ, G m d := (Summable.tsum_comm (f := G) hG_sum).symm
      _ = ((|B.det| : ℝ) : ℂ)⁻¹ *
            ∑' k : Fin (n + 1) → ℤ, cexp (-π * ∑ i, (((Bᵀ)⁻¹.mulVec (λ j ↦ (k j : ℝ) - ξ j) i : ℝ) : ℂ) ^ 2) := by
          rw [← o.tsum_eq, Summable.tsum_prod' h5 (λ d ↦ h5.comp_injective λ a b h ↦ by cases h; rfl),
            ← aa]
          refine aw λ d ↦ ?_
          dsimp only [G]
          rw [aa, i9 e h4 (λ j ↦ ξ j.succ + ((d : ℝ) - ξ 0) * α j),
            ← aa, ← aa, ← aa]
          refine aw λ k' ↦ ?_
          have u2 : (λ j : Fin (n + 1) ↦ (o (d, k') j : ℝ) - ξ j) =
              Fin.cons ((d : ℝ) - ξ 0) (λ j ↦ (k' j : ℝ) - ξ j.succ) := by
            ext j; refine Fin.cases rfl (λ _ ↦ rfl) j
          have hin := hRinv ((d : ℝ) - ξ 0) (λ j ↦ (k' j : ℝ) - ξ j.succ)
          rw [show (λ j ↦ ((k' j : ℝ) - ξ j.succ) - ((d : ℝ) - ξ 0) * α j) =
              λ j ↦ (k' j : ℝ) - (ξ j.succ + ((d : ℝ) - ξ 0) * α j) by funext j; ring] at hin
          have hinc : (∑ i, (((Bᵀ)⁻¹.mulVec (λ j ↦ (o (d, k') j : ℝ) - ξ j) i : ℝ) : ℂ) ^ 2) =
              ((d : ℂ) - ξ 0) ^ 2 / c +
                ∑ i, (((eᵀ)⁻¹.mulVec (λ j ↦ (k' j : ℝ) - (ξ j.succ + ((d : ℝ) - ξ 0) * α j)) i : ℝ) : ℂ) ^ 2 := by
            rw [u2]; simpa [ofReal_sum, ofReal_pow, ofReal_add, ofReal_div, ofReal_sub] using Z4 (λ r : ℝ ↦ (r : ℂ)) hin
          rw [hinc, hRdet_abs, ofReal_mul, mul_inv]
          have hexp : cexp (-(π / c : ℂ) * ((d : ℂ) - ξ 0) ^ 2) *
              cexp (-π * ∑ i, (((eᵀ)⁻¹.mulVec (λ j ↦ (k' j : ℝ) - (ξ j.succ + ((d : ℝ) - ξ 0) * α j)) i : ℝ) : ℂ) ^ 2) =
              cexp (-π * (((d : ℂ) - ξ 0) ^ 2 / c +
                ∑ i, (((eᵀ)⁻¹.mulVec (λ j ↦ (k' j : ℝ) - (ξ j.succ + ((d : ℝ) - ξ 0) * α j)) i : ℝ) : ℂ) ^ 2)) := by
            rw [← L7]; congr 1; ring
          linear_combination ((√c : ℂ)⁻¹ * ((|e.det| : ℝ) : ℂ)⁻¹) * hexp

theorem m6 {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (l : B.det ≠ 0) :
    (∑' m : Fin n → ℤ, rexp (-π * ∑ i, (B.mulVec (λ j ↦ (m j : ℝ)) i) ^ 2)) =
      |B.det|⁻¹ * ∑' k : Fin n → ℤ, rexp (-π * ∑ i, ((Bᵀ)⁻¹.mulVec (λ j ↦ (k j : ℝ)) i) ^ 2) := by
  have d := i9 B l 0
  have h : (∑' m : Fin n → ℤ, cexp (-π * ∑ i, ((B.mulVec (λ j ↦ (m j : ℝ)) i : ℝ) : ℂ) ^ 2 +
      2 * π * I * ∑ j, ((0 : Fin n → ℝ) j : ℂ) * (m j : ℂ))) =
      ((∑' m : Fin n → ℤ, rexp (-π * ∑ i, (B.mulVec (λ j ↦ (m j : ℝ)) i) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine aw λ m ↦ ?_
    simp [Complex.ofReal_exp]
  have e : (∑' k : Fin n → ℤ, cexp (-π * ∑ i, (((Bᵀ)⁻¹.mulVec (λ j ↦ (k j : ℝ) - (0 : Fin n → ℝ) j) i : ℝ) : ℂ) ^ 2)) =
      ((∑' k : Fin n → ℤ, rexp (-π * ∑ i, ((Bᵀ)⁻¹.mulVec (λ j ↦ (k j : ℝ)) i) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine aw λ k ↦ ?_
    simp [Complex.ofReal_exp]
  rw [h, e, ← R0, ← L4] at d
  exact Complex.ofReal_injective d

end GaussianPoisson

/- Section 2: Hecke Theta Functional Equation and Dedekind Zeta Completion -/
section HeckeCompletion

open Real Complex MeasureTheory Filter Topology NumberField NumberField.InfinitePlace Set Matrix
open FractionalIdeal (spanSingleton)
open scoped NumberField nonZeroDivisors Classical

variable (K : Type) [Field K] [NumberField K]

abbrev x8 :=
  {v : IP K // v.IsReal} ⊕ ({v : IP K // v.IsComplex} ⊕ {v : IP K // v.IsComplex})

lemma x9 : Fintype.card (x8 K) = finrank ℚ K := by
  have d := InfinitePlace.sum_mult_eq (K := K)
  rw [InfinitePlace.sum_eq_sum_add_sum] at d
  have e : (∑ v : {v : IP K // v.IsReal}, v.1.mult) = Fintype.card {v : IP K // v.IsReal} := by
    calc _ = ∑ _v : {v : IP K // v.IsReal}, 1 := E1 rfl λ v _ ↦ IsReal.mult_eq_one v.2
      _ = _ := by simp
  have h : (∑ v : {v : IP K // v.IsComplex}, v.1.mult) = 2 * Fintype.card {v : IP K // v.IsComplex} := by
    calc _ = ∑ _v : {v : IP K // v.IsComplex}, 2 := E1 rfl λ v _ ↦ IsComplex.mult_eq_two v.2
      _ = _ := by simp [Z9]
  change Fintype.card ({v : IP K // v.IsReal} ⊕
    ({v : IP K // v.IsComplex} ⊕ {v : IP K // v.IsComplex})) = _
  rw [Fintype.card_sum, Fintype.card_sum]; rw [e, h] at d; omega

def i0 : Fin (finrank ℚ K) ≃ x8 K :=
  (Fintype.equivFinOfCardEq (x9 K)).symm

def g2 (i : Fin (finrank ℚ K)) : IP K :=
  match i0 K i with
  | Sum.inl v => v.1
  | Sum.inr (Sum.inl v) => v.1
  | Sum.inr (Sum.inr v) => v.1

def g6 (x : K) (i : Fin (finrank ℚ K)) : ℝ :=
  match i0 K i with
  | Sum.inl v => (v.1.embedding x).re
  | Sum.inr (Sum.inl v) => √2 * (v.1.embedding x).re
  | Sum.inr (Sum.inr v) => √2 * (v.1.embedding x).im

def s2 (i : Fin (finrank ℚ K)) : ℝ :=
  match i0 K i with
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => -1

lemma D9 (x y : K) (i : Fin (finrank ℚ K)) :
    g6 K (x + y) i = g6 K x i + g6 K y i := by
  unfold g6; cases i0 K i with
  | inl v => simp [map_add]
  | inr w => cases w <;> simp [map_add, mul_add]

lemma t0 (q : ℚ) (x : K) (i : Fin (finrank ℚ K)) :
    g6 K (q • x) i = (q : ℝ) * g6 K x i := by
  have d : q • x = algebraMap ℚ K q * x := Algebra.smul_def q x
  rw [d]; unfold g6; cases i0 K i with
  | inl v => simp [map_mul, Complex.mul_re]
  | inr w =>
    cases w with
    | inl v => simp [map_mul, Complex.mul_re]; ring
    | inr v => simp [map_mul, Complex.mul_im]; ring

lemma u6 {ι : Type*} (s : Finset ι) (f : ι → K) (i : Fin (finrank ℚ K)) :
    g6 K (∑ j ∈ s, f j) i = ∑ j ∈ s, g6 K (f j) i := by
  induction s using Finset.induction_on with
  | empty => unfold g6; cases i0 K i with | inl _ => simp | inr w => cases w <;> simp
  | insert a s ha ih => rw [E7 ha, E7 ha, D9, ih]

omit [NumberField K] in
lemma j1 {v : IP K} (h : v.IsReal) (x : K) :
    (v.embedding x).im = 0 := by
  have d := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 h)
  have e : star (v.embedding x) = v.embedding x := congrFun (Z4 DFunLike.coe d) x
  have j := Z4 Complex.im e
  simp only [Complex.star_def, Complex.conj_im] at j; linarith

lemma j9 (x : K) (y : IP K → ℝ) (h : ∀ v, 0 ≤ y v) :
    ∑ i, (√(y (g2 K i)) * g6 K x i) ^ 2 =
      ∑ v : IP K, (v.mult : ℝ) * y v * (v x) ^ 2 := by
  rw [← Equiv.sum_comp (i0 K).symm]
  simp only [g2, g6, Equiv.apply_symm_apply, Fintype.sum_sum_type]
  rw [InfinitePlace.sum_eq_sum_add_sum]
  congr 1
  · refine E1 rfl λ v _ ↦ ?_
    rw [IsReal.mult_eq_one v.2, Nat.cast_one, ad, aQ, N6 (h v.1),
      ← InfinitePlace.norm_embedding_eq, V1, S7, j1 K v.2]
    ring
  · rw [← F2]; refine E1 rfl λ v _ ↦ ?_
    rw [IsComplex.mult_eq_two v.2, Nat.cast_ofNat, ← InfinitePlace.norm_embedding_eq, V1,
      S7]
    have e := N6 (h v.1)
    have d : √2 ^ 2 = 2 := N6 (by norm_num)
    calc (√(y v.1) * (√2 * (v.1.embedding x).re)) ^ 2 +
          (√(y v.1) * (√2 * (v.1.embedding x).im)) ^ 2
        = (√(y v.1) ^ 2) * (√2 ^ 2) *
            ((v.1.embedding x).re * (v.1.embedding x).re + (v.1.embedding x).im * (v.1.embedding x).im) := by ring
      _ = 2 * y v.1 * ((v.1.embedding x).re * (v.1.embedding x).re + (v.1.embedding x).im * (v.1.embedding x).im) := by
          rw [e, d]; ring

lemma y0 (x y : K) :
    ∑ i, g6 K x i * s2 K i * g6 K y i = ((Algebra.trace ℚ K (x * y) : ℚ) : ℝ) := by
  have e (φ : K →+* ℂ) : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ := by
    ext z; simp [ComplexEmbedding.conjugate]
  let o : (K →+* ℂ) ≃ (K →ₐ[ℚ] ℂ) := ⟨RingHom.toRatAlgHom, AlgHom.toRingHom, λ _ ↦ rfl, λ _ ↦ rfl⟩
  have h0 : ((Algebra.trace ℚ K (x * y) : ℚ) : ℂ) = ∑ φ : K →+* ℂ, φ (x * y) := by
    have w := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x * y)
    rw [eq_ratCast] at w; rw [w, ← Equiv.sum_comp o]; rfl
  have n := Z4 Complex.re h0
  simp only [Complex.ratCast_re, Complex.re_sum] at n
  rw [n, ← Finset.univ.sum_fiberwise (λ φ : K →+* ℂ ↦ InfinitePlace.mk φ), InfinitePlace.sum_eq_sum_add_sum]
  rw [← Equiv.sum_comp (i0 K).symm]
  simp only [g6, s2, Equiv.apply_symm_apply, Fintype.sum_sum_type]
  congr 1
  · refine E1 rfl λ v _ ↦ ?_
    have d : Finset.univ.filter (λ φ : K →+* ℂ ↦ InfinitePlace.mk φ = v.1) = {v.1.embedding} := by
      ext φ; simp only [G0, L3, bg, Finset.mem_singleton]
      rw [show (InfinitePlace.mk φ = v.1) ↔ (InfinitePlace.mk φ = InfinitePlace.mk v.1.embedding) by
          rw [InfinitePlace.mk_embedding], InfinitePlace.mk_eq_iff]
      have l := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 v.2)
      constructor
      · rintro (h | h); · exact h
        · rw [← l, ← h, e]
      · intro h; exact Or.inl h
    rw [d, E8, map_mul, Complex.mul_re, j1 K v.2 x, j1 K v.2 y]
    ring
  · rw [← F2]; refine E1 rfl λ v _ ↦ ?_
    have u : v.1.embedding ≠ ComplexEmbedding.conjugate v.1.embedding := by
      intro h; exact (InfinitePlace.not_isReal_iff_isComplex.2 v.2)
        (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 h.symm))
    have d : Finset.univ.filter (λ φ : K →+* ℂ ↦ InfinitePlace.mk φ = v.1) =
        {v.1.embedding, ComplexEmbedding.conjugate v.1.embedding} := by
      ext φ; simp only [G0, L3, bg, Finset.mem_insert, Finset.mem_singleton]
      rw [show (InfinitePlace.mk φ = v.1) ↔ (InfinitePlace.mk φ = InfinitePlace.mk v.1.embedding) by
          rw [InfinitePlace.mk_embedding], InfinitePlace.mk_eq_iff]
      constructor
      · rintro (h | h); · exact Or.inl h
        · exact Or.inr (by rw [← h, e])
      · rintro (h | h); · exact Or.inl h
        · exact Or.inr (by rw [h, e])
    rw [d, Finset.sum_pair u]
    have j : ComplexEmbedding.conjugate v.1.embedding (x * y) = starRingEnd ℂ (v.1.embedding (x * y)) := rfl
    rw [j, Complex.conj_re, map_mul, Complex.mul_re]
    have r : √2 * √2 = 2 := Q7 (by norm_num)
    calc √2 * (v.1.embedding x).re * 1 * (√2 * (v.1.embedding y).re) +
          √2 * (v.1.embedding x).im * (-1) * (√2 * (v.1.embedding y).im)
        = (√2 * √2) *
            ((v.1.embedding x).re * (v.1.embedding y).re - (v.1.embedding x).im * (v.1.embedding y).im) := by ring
      _ = _ := by rw [r]; ring

def b2 (I : (FI K)ˣ) : (FI K)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ I.1) (FractionalIdeal.dual_ne_zero ℤ ℚ I.ne_zero)

lemma p1 (I : (FI K)ˣ) :
    (b2 K I).1 = FractionalIdeal.dual ℤ ℚ I.1 := rfl

def Ω (I : (FI K)ˣ) (y : IP K → ℝ) : ℝ :=
  ∑' x : (I.1 : Set K), rexp (-π * ∑ v : IP K, (v.mult : ℝ) * y v * (v x.1) ^ 2)

lemma s3 (y : IP K → ℝ) (d : ∀ v, 0 < y v) :
    ∏ i : Fin (finrank ℚ K), √(y (g2 K i)) =
      ∏ v : IP K, (y v) ^ ((v.mult : ℝ) / 2) := by
  classical
  rw [← Equiv.prod_comp (i0 K).symm]
  simp only [g2, Equiv.apply_symm_apply, Fintype.prod_sum_type]
  rw [InfinitePlace.prod_eq_prod_mul_prod]
  congr 1
  · refine F6 rfl λ v _ ↦ ?_
    rw [IsReal.mult_eq_one v.2, Nat.cast_one, T5]
  · rw [← F8]; refine F6 rfl λ v _ ↦ ?_
    rw [IsComplex.mult_eq_two v.2, Nat.cast_ofNat, bl aH, S3, Q7 (d v.1).le]

lemma b3 (I : (FI K)ˣ) (y : IP K → ℝ) (hy : ∀ v, 0 < y v) :
    Summable (λ x : (I.1 : Set K) ↦ rexp (-π * ∑ v : IP K, (v.mult : ℝ) * y v * (v x.1) ^ 2)) ∧
    ((FractionalIdeal.absNorm (b2 K I).1 : ℝ) * √|(NumberField.discr K : ℝ)|) *
      ((FractionalIdeal.absNorm I.1 : ℝ) * √|(NumberField.discr K : ℝ)|) = 1 ∧
    Ω K I y =
      ((FractionalIdeal.absNorm I.1 : ℝ) * √|(NumberField.discr K : ℝ)| *
        ∏ v : IP K, (y v) ^ ((v.mult : ℝ) / 2))⁻¹ *
      Ω K (b2 K I) (λ v ↦ (y v)⁻¹) := by
  classical
  let n := finrank ℚ K
  have hcardI : Fintype.card (Module.Free.ChooseBasisIndex ℤ I.1) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.fractionalIdeal_rank, NumberField.RingOfIntegers.rank]
  have hcardO : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank]
  let eI : Module.Free.ChooseBasisIndex ℤ I.1 ≃ Fin n := Fintype.equivFinOfCardEq hcardI
  let eO : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin n := Fintype.equivFinOfCardEq hcardO
  let b : Module.Basis (Fin n) ℚ K := (NumberField.basisOfFractionalIdeal K I).reindex eI
  let bD : Module.Basis (Fin n) ℚ K := b.traceDual
  let l : Module.Basis (Fin n) ℚ K := (NumberField.integralBasis K).reindex eO
  have o : Submodule.span ℤ (Set.range b) = (I.1 : Submodule (𝓞 K) K).restrictScalars ℤ := by
    ext x; simp only [Submodule.restrictScalars_mem, b, Module.Basis.coe_reindex, Set.range_comp,
      Equiv.range_eq_univ, V2]
    exact NumberField.mem_span_basisOfFractionalIdeal (K := K)
  have u1 : Submodule.span ℤ (Set.range bD) = ((b2 K I).1 : Submodule (𝓞 K) K).restrictScalars ℤ := by
    rw [p1, FractionalIdeal.coe_dual ℤ ℚ I.ne_zero]
    change Submodule.span ℤ (Set.range ((Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) b)) =
      (Algebra.traceForm ℚ K).dualSubmodule ((I.1 : Submodule (𝓞 K) K).restrictScalars ℤ)
    rw [← o]
    exact ((Algebra.traceForm ℚ K).dualSubmodule_span_of_basis (traceForm_nondegenerate ℚ K) b).symm
  let eLat (B0 : Module.Basis (Fin n) ℚ K) (S : FI K)
      (hS : Submodule.span ℤ (Set.range B0) = (S : Submodule (𝓞 K) K).restrictScalars ℤ) : (Fin n → ℤ) ≃ (S : Set K) :=
    Equiv.ofBijective
      (λ m ↦ ⟨∑ j, (m j : ℚ) • B0 j, by
        have hmem : (∑ j, (m j : ℚ) • B0 j) ∈ Submodule.span ℤ (Set.range B0) := by
          refine Submodule.sum_mem _ λ j _ ↦ ?_
          rw [Z1 ℚ]
          exact Submodule.smul_mem _ _ (R7 (Set.mem_range_self j))
        rwa [hS] at hmem⟩)
      ⟨λ m₁ m₂ h ↦ by
        have hv : ∑ j, (m₁ j : ℚ) • B0 j = ∑ j, (m₂ j : ℚ) • B0 j := Z4 Subtype.val h
        funext j; have := Z4 (λ x ↦ B0.repr x j) hv
        simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, av,
          Finsupp.finsetSum_apply, Finsupp.single_apply, G9, L3, ↓reduceIte] at this
        exact Int.cast_injective this,
       λ ⟨x, hx⟩ ↦ by
        have hx' : x ∈ Submodule.span ℤ (Set.range B0) := by rwa [hS]
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx'
        obtain ⟨c, hc⟩ := hx'
        refine ⟨λ j ↦ c j, K2 ?_⟩
        dsimp only
        rw [← hc, Finsupp.sum_fintype c (λ i a ↦ a • B0 i) (λ _ ↦ zero_smul _ _)]
        exact E1 rfl λ j _ ↦ by rw [Z1 ℚ]⟩
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of λ i j ↦ g6 K (b j) i
  let e : Matrix (Fin n) (Fin n) ℝ := Matrix.of λ i j ↦ g6 K (bD j) i
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (s2 K)
  have hJJ : J * J = 1 := by
    rw [X8]; ext i j
    simp only [O4, U2]
    split_ifs with h
    · unfold s2; cases i0 K i with | inl _ => norm_num | inr w => cases w <;> norm_num
    · rfl
  have hJdet : |J.det| = 1 := by
    have h1 : J.det ^ 2 = 1 := by
      have := Z4 Matrix.det hJJ; rwa [Q0, Matrix.det_one, ← sq] at this
    nlinarith [sq_abs J.det, af J.det]
  have hMTJMD : Mᵀ * J * e = 1 := by
    ext j k; simp only [Q4, P3, M, e, J, O4,
      N8, mul_ite, al, G9, L3, ↓reduceIte, U2]
    rw [y0 K (b j) (bD k)]
    have htr : Algebra.trace ℚ K (b j * bD k) = if j = k then 1 else 0 := by simp [bD]
    rw [htr]; split_ifs <;> simp
  have hMTJM : Mᵀ * J * M = (Algebra.traceMatrix ℚ b).map (algebraMap ℚ ℝ) := by
    ext j k; simp only [Q4, P3, M, J, O4,
      N8, mul_ite, al, G9, L3, ↓reduceIte,
      Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, eq_ratCast]
    exact y0 K (b j) (b k)
  have h5 : |(Algebra.discr ℚ b : ℝ)| = ((FractionalIdeal.absNorm I.1 : ℝ) * √|(NumberField.discr K : ℝ)|) ^ 2 := by
    have h1 : Algebra.discr ℚ b = (l.toMatrix b).det ^ 2 * Algebra.discr ℚ l := by
      have hvec : (b : Fin n → K) = (l : Fin n → K) ᵥ* (l.toMatrix b).map (algebraMap ℚ K) := by
        ext j; simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Module.Basis.toMatrix_apply]
        conv_lhs => rw [← l.sum_repr (b j)]
        exact E1 rfl λ i _ ↦ by rw [Algebra.smul_def, Z9]
      conv_lhs => rw [hvec]
      rw [Algebra.discr_of_matrix_vecMul]
    have hdet_eq : |(l.toMatrix b).det| = FractionalIdeal.absNorm I.1 := by
      have h2 := NumberField.det_basisOfFractionalIdeal_eq_absNorm K I (eO.trans eI.symm)
      rw [← h2]; congr 1
      rw [Module.Basis.det_apply]
      have hmat : (NumberField.integralBasis K).toMatrix ((NumberField.basisOfFractionalIdeal K I).reindex (eO.trans eI.symm).symm) =
          (l.toMatrix b).submatrix eO eO := by
        ext i j; simp [l, b, Module.Basis.toMatrix_apply]
      rw [hmat, Matrix.det_submatrix_equiv_self]
    have h4 : Algebra.discr ℚ l = (NumberField.discr K : ℚ) := by
      rw [show (l : Fin n → K) = (NumberField.integralBasis K) ∘ eO.symm from funext λ i ↦ Module.Basis.reindex_apply _ _ _,
        Algebra.discr_reindex ℚ (NumberField.integralBasis K) eO,
        NumberField.discr, Algebra.discr_def, Algebra.discr_def, ← bz (algebraMap ℤ ℚ),
        (algebraMap ℤ ℚ).map_det]
      congr 1; ext i j
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, NumberField.integralBasis_apply,
        ← map_mul, Algebra.trace_localization ℤ ℤ⁰]
    have hq : |Algebra.discr ℚ b| = (FractionalIdeal.absNorm I.1) ^ 2 * |(NumberField.discr K : ℚ)| := by
      rw [h1, abs_mul, abs_pow, hdet_eq, h4]
    have hr := Z4 (λ q : ℚ ↦ (q : ℝ)) hq
    simp only [Rat.cast_abs, Y9, Rat.cast_pow, X4] at hr
    rw [hr, aQ, N6 (af _)]
  have z0 : |M.det| = (FractionalIdeal.absNorm I.1 : ℝ) * √|(NumberField.discr K : ℝ)| := by
    have hsq : |M.det| ^ 2 = ((FractionalIdeal.absNorm I.1 : ℝ) * √|(NumberField.discr K : ℝ)|) ^ 2 := by
      have h1 := Z4 (λ A : Matrix (Fin n) (Fin n) ℝ ↦ |A.det|) hMTJM
      rw [Q0, Q0, N0, abs_mul, abs_mul, hJdet, av, ← sq] at h1
      have hmap : ((Algebra.traceMatrix ℚ b).map (algebraMap ℚ ℝ)).det = (Algebra.discr ℚ b : ℝ) := by
        simpa [Algebra.discr_def, eq_ratCast] using ((algebraMap ℚ ℝ).map_det (Algebra.traceMatrix ℚ b)).symm
      rw [hmap] at h1; exact h1.trans h5
    have hnn : 0 ≤ (FractionalIdeal.absNorm I.1 : ℝ) * √|(NumberField.discr K : ℝ)| := by
      have : (0 : ℚ) ≤ FractionalIdeal.absNorm I.1 := by exact_mod_cast M6 I.1
      exact Z7 (by exact_mod_cast this) (X3 _)
    nlinarith [af M.det]
  have hM_ne : M.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at z0
    have hpos1 : (0 : ℝ) < FractionalIdeal.absNorm I.1 := by
      have : (0 : ℚ) < FractionalIdeal.absNorm I.1 := lt_of_le_of_ne (M6 I.1)
        (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.2 I.ne_zero))
      exact_mod_cast this
    have hpos2 : 0 < √|(NumberField.discr K : ℝ)| :=
      P7.2 (abs_pos.2 (U3.2 (I5 K)))
    linarith [am hpos1 hpos2]
  have r : ((FractionalIdeal.absNorm (b2 K I).1 : ℝ) * √|(NumberField.discr K : ℝ)|) *
      ((FractionalIdeal.absNorm I.1 : ℝ) * √|(NumberField.discr K : ℝ)|) = 1 := by
    have hd : FractionalIdeal.absNorm (b2 K I).1 =
        ((NumberField.discr K).natAbs : ℚ)⁻¹ * (FractionalIdeal.absNorm I.1)⁻¹ := by
      rw [p1, FractionalIdeal.dual_eq_mul_inv ℤ ℚ I.1, map_mul, map_inv₀,
        show FractionalIdeal.dual ℤ ℚ (1 : FI K) =
          (↑(differentIdeal ℤ (𝓞 K)) : FI K)⁻¹ by
            rw [coeIdeal_differentIdeal ℤ ℚ, inv_inv],
        map_inv₀, FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal K (𝓞 K)]
    have hr := Z4 (λ q : ℚ ↦ (q : ℝ)) hd
    simp only [Y9, Rat.cast_inv, Rat.cast_natCast] at hr
    have hD : (0 : ℝ) < |(NumberField.discr K : ℝ)| := abs_pos.2 (U3.2 (I5 K))
    have hDabs : ((NumberField.discr K).natAbs : ℝ) = |(NumberField.discr K : ℝ)| := by
      have h1 : ((NumberField.discr K).natAbs : ℤ) = |NumberField.discr K| := Int.natCast_natAbs _
      have h2 := Z4 (λ z : ℤ ↦ (z : ℝ)) h1
      simpa only [Int.cast_natCast, Int.cast_abs] using h2
    have hNI : (FractionalIdeal.absNorm I.1 : ℝ) ≠ 0 := by
      exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.2 I.ne_zero)
    rw [hr, hDabs]; field_simp [hD.ne', hNI]; rw [N6 hD.le]
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal λ i ↦ √(y (g2 K i))
  let d : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal λ i ↦ √((y (g2 K i))⁻¹)
  let B : Matrix (Fin n) (Fin n) ℝ := D * M
  have u2 : D.det = ∏ v : IP K, (y v) ^ ((v.mult : ℝ) / 2) := by
    rw [Matrix.det_diagonal]; exact s3 K y hy
  have hDpos : 0 < D.det := by
    rw [u2]; exact Finset.prod_pos λ v _ ↦ K9 (hy v) _
  have hBdet : |B.det| = (FractionalIdeal.absNorm I.1 : ℝ) * √|(NumberField.discr K : ℝ)| *
      ∏ v : IP K, (y v) ^ ((v.mult : ℝ) / 2) := by
    rw [Q0, abs_mul, abs_of_pos hDpos, u2, z0, Z9]
  have u : B.det ≠ 0 := by rw [Q0]; exact ae hDpos.ne' hM_ne
  have hBT_inv : (Bᵀ)⁻¹ = d * J * e := by
    have hDD : D * d = 1 := by
      rw [X8]; ext i j
      simp only [O4, U2]
      split_ifs with h
      · rw [← Real.sqrt_mul (hy _).le, aV (hy _).ne', Real.sqrt_one]
      · rfl
    have hmul : Bᵀ * (d * J * e) = 1 := by
      have hDT : Dᵀ = D := Matrix.diagonal_transpose _
      calc Bᵀ * (d * J * e) = Mᵀ * (D * d) * J * e := by simp [B, Matrix.transpose_mul, hDT, Matrix.mul_assoc]
        _ = Mᵀ * J * e := by rw [hDD, Matrix.mul_one]
        _ = 1 := hMTJMD
    calc (Bᵀ)⁻¹ = (Bᵀ)⁻¹ * (Bᵀ * (d * J * e)) := by rw [hmul, Matrix.mul_one]
      _ = ((Bᵀ)⁻¹ * Bᵀ) * (d * J * e) := by simp only [Matrix.mul_assoc]
      _ = d * J * e := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (by rw [N0]; exact u)), Matrix.one_mul]
  let e1 := eLat b I.1 o
  let e2 := eLat bD (b2 K I).1 u1
  have h3 (m : Fin n → ℤ) :
      ∑ i, (B.mulVec (λ j ↦ (m j : ℝ)) i) ^ 2 =
        ∑ v : IP K, (v.mult : ℝ) * y v * (v (e1 m).1) ^ 2 := by
    rw [← j9 K (e1 m).1 y (λ v ↦ (hy v).le)]
    refine E1 rfl λ i _ ↦ Z4 (· ^ 2) ?_
    have he1 : (e1 m).1 = ∑ j, (m j : ℚ) • b j := rfl
    rw [he1, u6, F4]
    simp only [B, D, M, Matrix.mulVec, dotProduct, Q4, O4, N8,
      ite_mul, aC, Finset.sum_ite_eq, L3, ↓reduceIte, t0, X4]
    exact E1 rfl λ j _ ↦ by ring
  have hquad2 (k : Fin n → ℤ) :
      ∑ i, ((Bᵀ)⁻¹.mulVec (λ j ↦ (k j : ℝ)) i) ^ 2 =
        ∑ v : IP K, (v.mult : ℝ) * (y v)⁻¹ * (v (e2 k).1) ^ 2 := by
    rw [← j9 K (e2 k).1 (λ v ↦ (y v)⁻¹) (λ v ↦ aB.2 (hy v).le)]
    refine E1 rfl λ i _ ↦ ?_
    have hval : ((Bᵀ)⁻¹.mulVec (λ j ↦ (k j : ℝ)) i) =
        s2 K i * (√((y (g2 K i))⁻¹) * g6 K (e2 k).1 i) := by
      have he2 : (e2 k).1 = ∑ j, (k j : ℚ) • bD j := rfl
      rw [hBT_inv, he2, u6, F4, F4]
      simp only [d, J, e, Matrix.mulVec, dotProduct, Q4, O4, N8,
        ite_mul, aC, mul_ite, al, Finset.sum_ite_eq, G9, L3, ↓reduceIte,
        t0, X4]
      exact E1 rfl λ j _ ↦ by ring
    rw [hval, aQ]
    have hsqJ : s2 K i ^ 2 = 1 := by
      unfold s2; cases i0 K i with | inl _ => norm_num | inr w => cases w <;> norm_num
    rw [hsqJ, ad]
  refine ⟨?_, r, ?_⟩
  · refine (e1.summable_iff).1 ?_
    have hs := c4 B u 0
    simp only [Pi.zero_apply, aO] at hs
    exact hs.congr λ m ↦ by dsimp only [Function.comp_def]; rw [h3 m]
  · unfold Ω
    rw [← e1.tsum_eq, ← e2.tsum_eq]
    have hP := m6 B u
    rw [hBdet] at hP
    convert hP using 1
    · exact aw λ m ↦ by rw [h3 m]
    · congr 1; exact aw λ k ↦ by rw [hquad2 k]

lemma q5 : Fintype.card (IP K) = Units.rank K + 1 := by
  have h : 0 < Fintype.card (IP K) := by
    have d := InfinitePlace.sum_mult_eq (K := K)
    have e : 0 < finrank ℚ K := P2
    by_contra h0; push Not at h0
    have : IsEmpty (IP K) := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 h0)
    simp at d; omega
  change Fintype.card (IP K) = (Fintype.card (IP K) - 1) + 1
  omega

def r0 : ℝ × (Fin (Units.rank K) → ℝ) →ₗ[ℝ] (IP K → ℝ) where
  toFun p v := (2 / (finrank ℚ K : ℝ)) * p.1 +
    ∑ j : Fin (Units.rank K), p.2 j * (2 * Real.log (v (Units.fundSystem K j)))
  map_add' p q := by
    ext v; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul, F2]; ring
  map_smul' c p := by
    ext v; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add]; congr 1; · ring
    · rw [F4]; exact E1 rfl λ j _ ↦ by ring

lemma g8 (p : ℝ × (Fin (Units.rank K) → ℝ)) :
    ∑ v : IP K, (v.mult : ℝ) * r0 K p v = 2 * p.1 := by
  simp only [r0, LinearMap.coe_mk, AddHom.coe_mk, mul_add, F2]
  have e : (∑ v : IP K, (v.mult : ℝ) * ((2 / (finrank ℚ K : ℝ)) * p.1)) = 2 * p.1 := by
    rw [← F5]
    have d : (∑ v : IP K, (v.mult : ℝ)) = (finrank ℚ K : ℝ) := by
      exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
    have h : (finrank ℚ K : ℝ) ≠ 0 := L1.2 Module.finrank_pos.ne'
    rw [d]; field_simp [h]
  have l : (∑ v : IP K, (v.mult : ℝ) *
      ∑ j : Fin (Units.rank K), p.2 j * (2 * Real.log (v (Units.fundSystem K j)))) = 0 := by
    simp_rw [F4]; rw [F0]
    refine Finset.sum_eq_zero λ j _ ↦ ?_
    calc ∑ v : IP K, (v.mult : ℝ) * (p.2 j * (2 * Real.log (v (Units.fundSystem K j))))
        = (2 * p.2 j) * ∑ v : IP K, (v.mult : ℝ) * Real.log (v (Units.fundSystem K j)) := by
          rw [F4]; exact E1 rfl λ v _ ↦ by ring
      _ = 0 := by rw [NumberField.Units.sum_mult_mul_log, al]
  rw [e, l, aL]

lemma p2 : Function.Injective (r0 K) := by
  rw [injective_iff_map_eq_zero]; intro ⟨τ, u⟩ h
  have hτ : τ = 0 := by
    have := g8 K (τ, u)
    rw [h] at this; simp only [Pi.zero_apply, al, Finset.sum_const_zero] at this; linarith
  subst hτ
  have n : u = 0 := by
    have d := NumberField.Units.isMaxRank_fundSystem K
    rw [NumberField.Units.IsMaxRank, Fintype.linearIndependent_iff] at d
    funext j
    refine d u ?_ j
    ext w
    have l := congrFun h w.1
    simp only [r0, LinearMap.coe_mk, AddHom.coe_mk, al, bf, Pi.zero_apply] at l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have e : (∑ i, u i * NumberField.Units.logEmbedding K (Additive.ofMul (Units.fundSystem K i)) w) =
        ((w.1.mult : ℝ) / 2) * ∑ i, u i * (2 * Real.log (w.1 (Units.fundSystem K i))) := by
      rw [F4]; refine E1 rfl λ i _ ↦ ?_
      change u i * ((w.1.mult : ℝ) * Real.log (w.1 (Units.fundSystem K i))) = _; ring
    rw [e, l, al]
  exact O3 rfl n

def a3 : (ℝ × (Fin (Units.rank K) → ℝ)) ≃ₗ[ℝ] (IP K → ℝ) :=
  LinearEquiv.ofBijective (r0 K)
    ⟨p2 K,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        simp [Module.finrank_prod, q5 K, add_comm])).1 (p2 K)⟩

lemma f6 (p : ℝ × (Fin (Units.rank K) → ℝ)) (v : IP K) :
    a3 K p v = (2 / (finrank ℚ K : ℝ)) * p.1 +
      ∑ j : Fin (Units.rank K), p.2 j * (2 * Real.log (v (Units.fundSystem K j))) := rfl

def r1 : Fin (Units.rank K + 1) ≃ IP K :=
  (Fintype.equivFinOfCardEq (q5 K)).symm

def e8 (r : ℕ) : (Fin (r + 1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin r → ℝ) where
  toFun f := (f 0, λ j ↦ f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by ext i; refine Fin.cases rfl (λ _ ↦ rfl) i
  right_inv p := O3 rfl rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def o9 : (Fin (Units.rank K + 1) → ℝ) ≃ₗ[ℝ] (Fin (Units.rank K + 1) → ℝ) :=
  (e8 (Units.rank K)).trans
    ((a3 K).trans (LinearEquiv.piCongrLeft' ℝ (λ _ ↦ ℝ) (r1 K).symm))

def c5 : ℝ := |LinearMap.det (o9 K : (Fin (Units.rank K + 1) → ℝ) →ₗ[ℝ] _)|

lemma o3 : 0 < c5 K :=
  abs_pos.2 (LinearEquiv.isUnit_det' (o9 K)).ne_zero

lemma k4 :
    Measure.map (a3 K) volume = ENNReal.ofReal (c5 K)⁻¹ • (volume : Measure (IP K → ℝ)) := by
  let e : (Fin (Units.rank K + 1) → ℝ) ≃ᵐ ℝ × (Fin (Units.rank K) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (λ _ ↦ ℝ) 0
  let n : (IP K → ℝ) ≃ᵐ (Fin (Units.rank K + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (λ _ ↦ ℝ) (r1 K).symm
  have r : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (λ _ ↦ ℝ) 0
  have o : MeasurePreserving n.symm volume volume :=
    (volume_measurePreserving_piCongrLeft (λ _ ↦ ℝ) (r1 K).symm).symm
  have h : (a3 K : ℝ × (Fin (Units.rank K) → ℝ) → IP K → ℝ) =
      n.symm ∘ (o9 K) ∘ e.symm := by
    ext p v
    change a3 K p v = a3 K (e8 (Units.rank K) (e.symm p)) ((r1 K) ((r1 K).symm v))
    have u : e8 (Units.rank K) (e.symm p) = p := by
      refine O3 ?_ (funext λ j ↦ ?_) <;> simp [e8, e]
    rw [u, Equiv.apply_symm_apply]
  have d : Measurable (o9 K) := (o9 K).toContinuousLinearEquiv.continuous.measurable
  have l : Measure.map (o9 K) (volume : Measure (Fin (Units.rank K + 1) → ℝ)) =
      ENNReal.ofReal (c5 K)⁻¹ • volume := by
    ext s hs
    rw [Measure.map_apply d hs, Measure.smul_apply, smul_eq_mul,
      Measure.addHaar_preimage_linearEquiv, LinearEquiv.det_coe_symm, abs_inv, c5]
  rw [h, ← Measure.map_map n.symm.measurable (d.comp e.symm.measurable),
    ← Measure.map_map d e.symm.measurable, r.symm.map_eq, l, Measure.map_smul, o.map_eq]

def Φ (r : ℕ) : Set (Fin r → ℝ) := Set.pi Set.univ λ _ : Fin r ↦ Set.Ico (0 : ℝ) 1

lemma a5 (r : ℕ) : MeasurableSet (Φ r) :=
  MeasurableSet.univ_pi λ _ ↦ measurableSet_Ico

lemma c6 (r : ℕ) : volume (Φ r) = 1 := by
  rw [Φ, MeasureTheory.volume_pi_pi]; simp

lemma a8 {r : ℕ} {f : (Fin r → ℝ) → ℝ}
    (d : ContinuousOn f (Set.pi Set.univ λ _ : Fin r ↦ Set.Icc (0 : ℝ) 1)) :
    IntegrableOn f (Φ r) :=
  (d.integrableOn_compact (isCompact_univ_pi λ _ ↦ isCompact_Icc)).mono_set
    λ _ hu j hj ↦ ⟨(hu j hj).1, (hu j hj).2.le⟩

lemma n3 (c : ℝ) :
    MeasurePreserving (λ x : ℝ ↦ Int.fract (x + c))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  let a := Int.fract c
  have h3 : 0 ≤ a := Int.fract_nonneg c
  have h4 : a < 1 := Int.fract_lt_one c
  have d : Measurable (λ x : ℝ ↦ Int.fract (x + c)) := measurable_fract.comp (measurable_id.add_const c)
  refine ⟨d, ?_⟩
  ext s hs
  rw [Measure.map_apply d hs, Measure.restrict_apply (d hs), Measure.restrict_apply hs]
  have l : Set.Ico (0 : ℝ) 1 = Set.Ico 0 (1 - a) ∪ Set.Ico (1 - a) 1 :=
    (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
  have v : Disjoint (Set.Ico (0 : ℝ) (1 - a)) (Set.Ico (1 - a) 1) :=
    Set.disjoint_left.2 λ _ n r ↦ by linarith [n.2, r.1]
  have j : Set.Ico (0 : ℝ) 1 = Set.Ico 0 a ∪ Set.Ico a 1 :=
    (Set.Ico_union_Ico_eq_Ico h3 h4.le).symm
  have o : Disjoint (Set.Ico (0 : ℝ) a) (Set.Ico a 1) :=
    Set.disjoint_left.2 λ _ n r ↦ by linarith [n.2, r.1]
  have n : (λ x : ℝ ↦ Int.fract (x + c)) ⁻¹' s ∩ Set.Ico 0 (1 - a) =
      (λ x : ℝ ↦ x + a) ⁻¹' (s ∩ Set.Ico a 1) := by
    ext x; simp only [P8, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨h, w, u⟩
      have e : Int.fract (x + c) = x + a := by
        rw [show x + c = (x + a) + (⌊c⌋ : ℤ) by dsimp only [a]; linarith [Int.fract_add_floor c],
          Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      rw [e] at h; exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, w, u⟩
      have e : Int.fract (x + c) = x + a := by
        rw [show x + c = (x + a) + (⌊c⌋ : ℤ) by dsimp only [a]; linarith [Int.fract_add_floor c],
          Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      exact ⟨by rwa [e], by linarith, by linarith⟩
  have r : (λ x : ℝ ↦ Int.fract (x + c)) ⁻¹' s ∩ Set.Ico (1 - a) 1 =
      (λ x : ℝ ↦ x + (a - 1)) ⁻¹' (s ∩ Set.Ico 0 a) := by
    ext x; simp only [P8, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨h, w, u⟩
      have e : Int.fract (x + c) = x + (a - 1) := by
        rw [show x + c = (x + (a - 1)) + ((⌊c⌋ + 1 : ℤ) : ℝ) by dsimp only [a]; push_cast; linarith [Int.fract_add_floor c],
          Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      rw [e] at h; exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, w, u⟩
      have e : Int.fract (x + c) = x + (a - 1) := by
        rw [show x + c = (x + (a - 1)) + ((⌊c⌋ + 1 : ℤ) : ℝ) by dsimp only [a]; push_cast; linarith [Int.fract_add_floor c],
          Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      exact ⟨by rwa [e], by linarith, by linarith⟩
  conv_lhs => rw [l]
  conv_rhs => rw [j]
  rw [Set.inter_union_distrib_left, measure_union (v.mono P1 P1)
    ((d hs).inter measurableSet_Ico), n, r, measure_preimage_add_right, measure_preimage_add_right,
    add_comm, ← measure_union (o.mono P1 P1) (hs.inter measurableSet_Ico),
    ← Set.inter_union_distrib_left]

lemma l7 :
    MeasurePreserving (λ x : ℝ ↦ 1 - x)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have d : Measurable (λ x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  refine ⟨d, ?_⟩
  ext s hs
  rw [Measure.map_apply d hs, Measure.restrict_apply (d hs), Measure.restrict_apply hs]
  have e : (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) = (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set (MeasureTheory.Ioo_ae_eq_Ico (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := 1)).symm
  have l : volume ((λ x : ℝ ↦ 1 - x) ⁻¹' s ∩ Set.Ico 0 1) = volume ((λ x : ℝ ↦ 1 - x) ⁻¹' s ∩ Set.Ioo 0 1) := by
    rw [← Measure.restrict_apply (d hs), e, Measure.restrict_apply (d hs)]
  have n : volume (s ∩ Set.Ico 0 1) = volume (s ∩ Set.Ioo 0 1) := by
    rw [← Measure.restrict_apply hs, e, Measure.restrict_apply hs]
  rw [l, n]
  have j : (λ x : ℝ ↦ 1 - x) ⁻¹' s ∩ Set.Ioo 0 1 = (λ x : ℝ ↦ 1 - x) ⁻¹' (s ∩ Set.Ioo 0 1) := by
    ext x; simp only [P8, Set.mem_preimage, Set.mem_Ioo]; constructor <;> rintro ⟨h, a, b⟩ <;> exact ⟨h, by linarith, by linarith⟩
  rw [j]
  exact (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet

lemma i1 (r : ℕ) :
    (volume : Measure (Fin r → ℝ)).restrict (Φ r) =
      Measure.pi λ _ : Fin r ↦ (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) :=
  Measure.restrict_pi_pi (λ _ : Fin r ↦ (volume : Measure ℝ)) (λ _ ↦ Set.Ico (0 : ℝ) 1)

lemma k5 {r : ℕ} (f : (Fin r → ℝ) → ℝ)
    (n : Continuous f) (h : ∀ u (k : Fin r → ℤ), f (λ j ↦ u j + k j) = f u) (a : Fin r → ℝ) :
    ∫ u in Φ r, f (λ j ↦ u j + a j) = ∫ u in Φ r, f u := by
  have e : MeasurePreserving (λ u : Fin r → ℝ ↦ λ j ↦ Int.fract (u j + a j))
      (volume.restrict (Φ r)) (volume.restrict (Φ r)) := by
    rw [i1]
    exact measurePreserving_pi _ _ (λ j ↦ n3 (a j))
  have l (u : Fin r → ℝ) : f (λ j ↦ u j + a j) = f (λ j ↦ Int.fract (u j + a j)) := by
    have := h (λ j ↦ Int.fract (u j + a j)) (λ j ↦ ⌊u j + a j⌋)
    rw [← this]; congr 1; funext j; exact (Int.fract_add_floor (u j + a j)).symm
  simp_rw [l]
  have d := integral_map (μ := (volume : Measure (Fin r → ℝ)).restrict (Φ r))
    e.measurable.aemeasurable (n.aestronglyMeasurable (μ := Measure.map _ _))
  rw [e.map_eq] at d; exact d.symm

lemma k6 {r : ℕ} (f : (Fin r → ℝ) → ℝ)
    (n : Continuous f) (h : ∀ u (k : Fin r → ℤ), f (λ j ↦ u j + k j) = f u) :
    ∫ u in Φ r, f (-u) = ∫ u in Φ r, f u := by
  have e : MeasurePreserving (λ u : Fin r → ℝ ↦ λ j ↦ 1 - u j)
      (volume.restrict (Φ r)) (volume.restrict (Φ r)) := by
    rw [i1]
    exact measurePreserving_pi _ _ (λ _ ↦ l7)
  have l (u : Fin r → ℝ) : f (-u) = f (λ j ↦ 1 - u j) := by
    have := h (-u) (λ _ ↦ (1 : ℤ))
    rw [← this]; congr 1; funext j; simp [sub_eq_neg_add]
  simp_rw [l]
  have d := integral_map (μ := (volume : Measure (Fin r → ℝ)).restrict (Φ r))
    e.measurable.aemeasurable (n.aestronglyMeasurable (μ := Measure.map _ _))
  rw [e.map_eq] at d; exact d.symm

lemma l8 {r : ℕ} (f : (Fin r → ℝ) → ENNReal) :
    ∫⁻ u : Fin r → ℝ, f u = ∑' k : Fin r → ℤ, ∫⁻ u in Φ r, f (λ j ↦ u j + k j) := by
  let S (k : Fin r → ℤ) : Set (Fin r → ℝ) := (λ u j ↦ u j + (k j : ℝ)) '' Φ r
  have e (k : Fin r → ℤ) : MeasurableSet (S k) := by
    have d : S k = (λ u j ↦ u j - (k j : ℝ)) ⁻¹' Φ r := by
      ext u; simp only [S, Set.mem_image, Set.mem_preimage]
      exact ⟨λ ⟨v, hv, u1⟩ ↦ by convert hv using 1; funext j; linarith [congrFun u1 j],
        λ hu ↦ ⟨λ j ↦ u j - k j, hu, funext λ j ↦ by ring⟩⟩
    rw [d]
    exact (measurable_pi_lambda _ λ j ↦ (measurable_pi_apply j).sub_const _ ) (a5 r)
  have h : (⋃ k : Fin r → ℤ, S k) = Set.univ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨λ j ↦ ⌊u j⌋, λ j ↦ Int.fract (u j), λ j _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      funext λ j ↦ Int.fract_add_floor (u j)⟩
  have n : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]; rintro u ⟨v₁, h4, rfl⟩ ⟨v₂, h5, u2⟩
    apply hne; funext j
    have l := h4 j (Set.mem_univ j); have h2 := h5 j (Set.mem_univ j)
    have h1' : 0 ≤ v₁ j ∧ v₁ j < 1 := l
    have h2' : 0 ≤ v₂ j ∧ v₂ j < 1 := h2
    have he : v₂ j + k₂ j = v₁ j + k₁ j := congrFun u2 j
    have h0 : (-1 : ℝ) < (k₁ j : ℝ) - k₂ j := by linarith [h1'.1, h2'.2]
    have w : (k₁ j : ℝ) - k₂ j < 1 := by linarith [h1'.2, h2'.1]
    have z0 : (-1 : ℤ) < k₁ j - k₂ j := by exact_mod_cast h0
    have h2z : k₁ j - k₂ j < 1 := by exact_mod_cast w
    omega
  rw [← setLIntegral_univ, ← h, lintegral_iUnion e n]
  refine aw λ k ↦ ?_
  let o : (Fin r → ℝ) ≃ᵐ (Fin r → ℝ) := MeasurableEquiv.addRight (λ j ↦ (k j : ℝ))
  have h3 : MeasurePreserving o volume volume := measurePreserving_add_right volume (λ j ↦ (k j : ℝ))
  have l := h3.setLIntegral_comp_preimage_emb o.measurableEmbedding f (S k)
  have d : o ⁻¹' S k = Φ r := Set.preimage_image_eq _ o.injective
  rw [d] at l
  exact l.symm

def a4 (I : (FI K)ˣ) : ℝ :=
  (FractionalIdeal.absNorm I.1 : ℝ) * √|(NumberField.discr K : ℝ)|

lemma f3 (I : (FI K)ˣ) : 0 < a4 K I := by
  have d : (0 : ℚ) < FractionalIdeal.absNorm I.1 :=
    lt_of_le_of_ne (M6 I.1) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.2 I.ne_zero))
  have e : 0 < √|(NumberField.discr K : ℝ)| :=
    P7.2 (abs_pos.2 (U3.2 (I5 K)))
  exact am (by exact_mod_cast d) e

lemma w5 (I : (FI K)ˣ) :
    a4 K (b2 K I) * a4 K I = 1 :=
  (b3 K I (λ _ ↦ 1) (λ _ ↦ bp)).2.1

def Ξ (I : (FI K)ˣ) (t : ℝ) (u : Fin (Units.rank K) → ℝ)
    (v : IP K) : ℝ :=
  rexp (a3 K (Real.log t - Real.log (a4 K I), u) v)

lemma k7 (I : (FI K)ˣ) (t : ℝ) (u : Fin (Units.rank K) → ℝ)
    (v : IP K) : 0 < Ξ K I t u v := J8 _

lemma w6 (I : (FI K)ˣ) {t : ℝ} (e : 0 < t)
    (u : Fin (Units.rank K) → ℝ) :
    ∏ v : IP K, (Ξ K I t u v) ^ ((v.mult : ℝ) / 2) = t / a4 K I := by
  have d : ∀ v : IP K,
      (Ξ K I t u v) ^ ((v.mult : ℝ) / 2) =
        rexp (((v.mult : ℝ) * a3 K (Real.log t - Real.log (a4 K I), u) v) / 2) := λ v ↦ by
    unfold Ξ; rw [← Real.exp_mul]; congr 1; ring
  simp_rw [d, ← U4, ← Finset.sum_div]
  rw [show ∑ v : IP K, (v.mult : ℝ) * a3 K (Real.log t - Real.log (a4 K I), u) v =
      2 * (Real.log t - Real.log (a4 K I)) from g8 K _,
    mul_div_cancel_left₀ _ aH, Real.exp_sub, W9 e, W9 (f3 K I)]

lemma A9 (I : (FI K)ˣ) {t : ℝ} (h : 0 < t)
    (u : Fin (Units.rank K) → ℝ) (v : IP K) :
    (Ξ K I (1 / t) u v)⁻¹ = Ξ K (b2 K I) t (-u) v := by
  unfold Ξ; rw [← Y8]; congr 1
  rw [show -a3 K (Real.log (1 / t) - Real.log (a4 K I), u) v =
      (a3 K (-(Real.log (1 / t) - Real.log (a4 K I), u))) v by rw [map_neg]; rfl]
  have j : Real.log (a4 K (b2 K I)) = -Real.log (a4 K I) := by
    have e := Z4 Real.log (w5 K I)
    rw [T0 (f3 K _).ne' (f3 K _).ne', W7] at e; linarith
  have d : -(Real.log (1 / t) - Real.log (a4 K I), u) =
      (Real.log t - Real.log (a4 K (b2 K I)), -u) := by
    refine O3 ?_ rfl
    simp only [Prod.fst_neg, W8 aN h.ne', W7, zero_sub]; linarith
  rw [d]

lemma g3 (I : (FI K)ˣ) (t : ℝ)
    (u : Fin (Units.rank K) → ℝ) (k : Fin (Units.rank K) → ℤ) :
    Ω K I (Ξ K I t (λ j ↦ u j + k j)) = Ω K I (Ξ K I t u) := by
  let η : (𝓞 K)ˣ := ∏ j : Fin (Units.rank K), Units.fundSystem K j ^ k j
  have h (x : K) (hx : x ∈ (I.1 : Set K)) : (η : K) * x ∈ (I.1 : Set K) := by
    have d : (η : 𝓞 K) • x ∈ (I.1 : Submodule (𝓞 K) K) := (I.1 : Submodule (𝓞 K) K).smul_mem (η : 𝓞 K) hx
    simpa [Algebra.smul_def] using d
  have e (x : K) (hx : x ∈ (I.1 : Set K)) : ((η⁻¹ : (𝓞 K)ˣ) : K) * x ∈ (I.1 : Set K) := by
    have d : ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) • x ∈ (I.1 : Submodule (𝓞 K) K) := (I.1 : Submodule (𝓞 K) K).smul_mem _ hx
    simpa [Algebra.smul_def] using d
  let eη : (I.1 : Set K) ≃ (I.1 : Set K) :=
    ⟨λ x ↦ ⟨(η : K) * x.1, h x.1 x.2⟩,
     λ x ↦ ⟨((η⁻¹ : (𝓞 K)ˣ) : K) * x.1, e x.1 x.2⟩,
     λ x ↦ K2 (by
       have d : ((η⁻¹ : (𝓞 K)ˣ) : K) * (η : K) = 1 := by
         exact_mod_cast (show ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (η : 𝓞 K) = 1 by exact_mod_cast Units.inv_mul η)
       calc ((η⁻¹ : (𝓞 K)ˣ) : K) * ((η : K) * x.1) = (((η⁻¹ : (𝓞 K)ˣ) : K) * (η : K)) * x.1 := by ring
         _ = x.1 := by rw [d, ad]),
     λ x ↦ K2 (by
       have d : (η : K) * ((η⁻¹ : (𝓞 K)ˣ) : K) = 1 := by
         exact_mod_cast (show (η : 𝓞 K) * ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 by exact_mod_cast Units.mul_inv η)
       calc (η : K) * (((η⁻¹ : (𝓞 K)ˣ) : K) * x.1) = ((η : K) * ((η⁻¹ : (𝓞 K)ˣ) : K)) * x.1 := by ring
         _ = x.1 := by rw [d, ad])⟩
  have hηv (v : IP K) :
      rexp (∑ j : Fin (Units.rank K), (k j : ℝ) * (2 * Real.log (v (Units.fundSystem K j)))) =
        (v (η : K)) ^ 2 := by
    let φ : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
    have hφ (w : (𝓞 K)ˣ) : ((φ w : Kˣ) : K) = (w : K) := rfl
    have r : (η : K) = ∏ j, ((Units.fundSystem K j : K) ^ k j) := by
      rw [← hφ η]; dsimp only [η]
      rw [bj, show ((∏ j, φ (Units.fundSystem K j ^ k j) : Kˣ) : K) =
        ∏ j, ((φ (Units.fundSystem K j ^ k j) : Kˣ) : K) from
          bj (Units.coeHom K) _ Finset.univ]
      refine F6 rfl λ j _ ↦ ?_
      rw [map_zpow, Units.val_zpow_eq_zpow_val, hφ]
    have n : v (η : K) = ∏ j, (v (Units.fundSystem K j)) ^ k j := by
      rw [r, bj]; exact F6 rfl λ j _ ↦ map_zpow₀ v _ _
    rw [n, ← F9, U4]
    refine F6 rfl λ j _ ↦ ?_
    have o : 0 < v (Units.fundSystem K j) := NumberField.Units.pos_at_place _ v
    rw [show (k j : ℝ) * (2 * Real.log (v (Units.fundSystem K j))) =
        Real.log (v (Units.fundSystem K j)) * ((2 * k j : ℤ) : ℝ) by push_cast; ring,
      ← Real.rpow_def_of_pos o, Real.rpow_intCast, Z9 (2 : ℤ), _root_.zpow_mul, zpow_two, ← sq]
  unfold Ω
  rw [← eη.symm.tsum_eq]
  refine aw λ x ↦ Z4 rexp (Z4 (-π * ·) (E1 rfl λ v _ ↦ ?_))
  have h0 : Ξ K I t (λ j ↦ u j + k j) v = Ξ K I t u v * (v (η : K)) ^ 2 := by
    rw [← hηv v]; unfold Ξ; rw [← N7]; congr 1
    simp only [f6, add_mul, F2]; ring
  have l : v (η : K) * v ((η⁻¹ : (𝓞 K)ˣ) : K) = 1 := by
    rw [← map_mul]
    have d : (η : K) * ((η⁻¹ : (𝓞 K)ˣ) : K) = 1 := by
      exact_mod_cast (show (η : 𝓞 K) * ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 by exact_mod_cast Units.mul_inv η)
    rw [d, bG]
  rw [h0, show (eη.symm x).1 = ((η⁻¹ : (𝓞 K)ˣ) : K) * x.1 from rfl, map_mul, aQ]
  calc (v.mult : ℝ) * (Ξ K I t u v * v (η : K) ^ 2) * (v ((η⁻¹ : (𝓞 K)ˣ) : K) ^ 2 * v x.1 ^ 2)
      = (v.mult : ℝ) * Ξ K I t u v * (v (η : K) * v ((η⁻¹ : (𝓞 K)ˣ) : K)) ^ 2 * v x.1 ^ 2 := by ring
    _ = (v.mult : ℝ) * Ξ K I t u v * v x.1 ^ 2 := by rw [l, one_pow, av]

def υ (I : (FI K)ˣ) (t : ℝ) : ℝ :=
  ∫ u in Φ (Units.rank K), Ω K I (Ξ K I t u)

lemma f7 (I : (FI K)ˣ) :
    ContinuousOn (λ p : ℝ × (Fin (Units.rank K) → ℝ) ↦ Ω K I (Ξ K I p.1 p.2))
      (Set.Ioi 0 ×ˢ Set.univ) := by
  intro ⟨t₀, u₀⟩ ⟨w, _⟩
  have ht₀' : 0 < t₀ := w
  let d : Set (ℝ × (Fin (Units.rank K) → ℝ)) :=
    Set.Icc (t₀ / 2) (2 * t₀) ×ˢ Set.pi Set.univ λ j ↦ Set.Icc (u₀ j - 1) (u₀ j + 1)
  have o : IsCompact d := isCompact_Icc.prod (isCompact_univ_pi λ _ ↦ isCompact_Icc)
  have e (v : IP K) :
      ContinuousOn (λ p : ℝ × (Fin (Units.rank K) → ℝ) ↦ Ξ K I p.1 p.2 v) d := by
    refine Real.continuous_exp.comp_continuousOn ?_
    simp only [f6]
    refine ContinuousOn.add ?_ (J4 _ λ j _ ↦ ?_)
    · refine continuousOn_const.mul ((ContinuousOn.log continuousOn_fst λ p hp ↦ ?_).sub J2)
      have : t₀ / 2 ≤ p.1 := hp.1.1; linarith
    · exact ((continuous_apply j).comp continuous_snd).continuousOn.mul J2
  have l (v : IP K) : ∃ m > 0, ∀ p ∈ d, m ≤ Ξ K I p.1 p.2 v := by
    have u : d.Nonempty := ⟨(t₀, u₀), ⟨by linarith, by linarith⟩, λ j _ ↦ ⟨by linarith, by linarith⟩⟩
    obtain ⟨p₀, _, l⟩ := o.exists_isMinOn u (e v)
    exact ⟨Ξ K I p₀.1 p₀.2 v, k7 K I _ _ v, λ p hp ↦ l hp⟩
  choose ymin hymin_pos hymin_le using l
  have h : Summable (λ x : (I.1 : Set K) ↦
      rexp (-π * ∑ v : IP K, (v.mult : ℝ) * ymin v * (v x.1) ^ 2)) :=
    (b3 K I ymin hymin_pos).1
  have n : ContinuousOn (λ p : ℝ × (Fin (Units.rank K) → ℝ) ↦ Ω K I (Ξ K I p.1 p.2)) d := by
    refine continuousOn_tsum (λ x ↦ ?_) h λ x p hp ↦ ?_
    · refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (J4 _ λ v _ ↦ ?_))
      exact (continuousOn_const.mul (e v)).mul J2
    · rw [J9 (J8 _).le, M5]
      have h0 : ∑ v : IP K, (v.mult : ℝ) * ymin v * (v x.1) ^ 2 ≤
          ∑ v : IP K, (v.mult : ℝ) * Ξ K I p.1 p.2 v * (v x.1) ^ 2 :=
        E2 λ v _ ↦ Z3
          (Z2 (hymin_le v p hp) (K0 _)) (ak _)
      nlinarith [Real.pi_pos]
  have r : d ∈ 𝓝 (t₀, u₀) := by
    rw [nhds_prod_eq]; refine Filter.prod_mem_prod (Icc_mem_nhds (by linarith) (by linarith)) ?_
    exact set_pi_mem_nhds Set.finite_univ λ j _ ↦ Icc_mem_nhds (by linarith) (by linarith)
  exact (n.continuousAt r).continuousWithinAt

lemma e9 {r : ℕ} {F : ℝ → (Fin r → ℝ) → ℝ}
    (d : ContinuousOn (λ p : ℝ × (Fin r → ℝ) ↦ F p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)) {t : ℝ} (e : 0 < t) :
    Continuous (λ u : Fin r → ℝ ↦ F t u) :=
  continuousOn_univ.1 (d.comp (continuousOn_const.prodMk continuousOn_id) λ _ _ ↦ ⟨e, trivial⟩)

lemma b4 (I : (FI K)ˣ) {t : ℝ} (d : 0 < t) :
    Continuous (λ u : Fin (Units.rank K) → ℝ ↦ Ω K I (Ξ K I t u)) :=
  e9 (F := λ t u ↦ Ω K I (Ξ K I t u))
    (f7 K I) d

lemma j3 {r : ℕ} (F : ℝ → (Fin r → ℝ) → ℝ) (d : ℝ) (l : 0 < d)
    (w : ContinuousOn (λ p : ℝ × (Fin r → ℝ) ↦ F p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)) :
    ContinuousAt (λ t : ℝ ↦ ∫ u in Φ r, F t u) d := by
  let U := Set.pi Set.univ λ _ : Fin r ↦ Set.Icc (0 : ℝ) 1
  let e := Set.Icc (d / 2) (2 * d) ×ˢ U
  have h : IsCompact e := isCompact_Icc.prod (isCompact_univ_pi λ _ ↦ isCompact_Icc)
  have o : e ⊆ Set.Ioi 0 ×ˢ Set.univ := λ p hp ↦ ⟨Set.mem_Ioi.2 (by linarith [hp.1.1, l]), trivial⟩
  obtain ⟨M, hM⟩ := h.exists_bound_of_continuousOn (w.mono o)
  refine continuousAt_of_dominated (bound := λ _ ↦ M) ?_ ?_ ?_ ?_
  · filter_upwards [Icc_mem_nhds (show d / 2 < d by linarith) (show d < 2 * d by linarith)] with t ht
    exact (e9 w (by linarith [ht.1, l])).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (show d / 2 < d by linarith) (show d < 2 * d by linarith)] with t ht
    filter_upwards [ae_restrict_mem (a5 r)] with u hu
    exact hM (t, u) ⟨ht, λ j hj ↦ ⟨(hu j hj).1, (hu j hj).2.le⟩⟩
  · exact I0 (by rw [c6]; exact ENNReal.one_ne_top)
  · filter_upwards [ae_restrict_mem (a5 r)] with u _
    have n : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin r → ℝ))) := isOpen_Ioi.prod isOpen_univ
    have v : (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin r → ℝ))) ∈ 𝓝 (d, u) :=
      n.mem_nhds ⟨Set.mem_Ioi.2 l, trivial⟩
    have hg : ContinuousAt (λ t : ℝ ↦ (t, u)) d := continuousAt_id.prodMk continuousAt_const
    exact ContinuousAt.comp (f := λ t : ℝ ↦ (t, u)) (w.continuousAt v) hg

lemma f8 (I : (FI K)ˣ) :
    ContinuousOn (υ K I) (Set.Ioi 0) :=
  λ d ht₀ ↦ (j3 (λ t u ↦ Ω K I (Ξ K I t u)) d ht₀
    (f7 K I)).continuousWithinAt

lemma B8 (I : (FI K)ˣ) {t : ℝ} (d : 0 < t) :
    υ K I (1 / t) = t * υ K (b2 K I) t := by
  unfold υ
  have j (u : Fin (Units.rank K) → ℝ) :
      Ω K I (Ξ K I (1 / t) u) = t * Ω K (b2 K I) (Ξ K (b2 K I) t (-u)) := by
    have h := (b3 K I (Ξ K I (1 / t) u) (k7 K I (1 / t) u)).2.2
    rw [w6 K I (one_div_pos.2 d) u] at h
    have l : a4 K I ≠ 0 := (f3 K I).ne'
    have e : (a4 K I * (1 / t / a4 K I))⁻¹ = t := by field_simp [l, d.ne']
    change Ω K I (Ξ K I (1 / t) u) =
      (a4 K I * (1 / t / a4 K I))⁻¹ * Ω K (b2 K I) (λ v ↦ (Ξ K I (1 / t) u v)⁻¹) at h
    rw [h, e]; congr 2; funext v; exact A9 K I d u v
  simp_rw [j, H6]
  congr 1
  exact k6 _ (b4 K (b2 K I) d)
    (g3 K (b2 K I) t)

lemma w7 (I : (FI K)ˣ) (α : Kˣ) {t : ℝ} (ht : 0 < t) :
    υ K (toPrincipalIdeal (𝓞 K) K α * I) t = υ K I t := by
  let J := toPrincipalIdeal (𝓞 K) K α * I
  let Nα : ℝ := ((|Algebra.norm ℚ (α : K)| : ℚ) : ℝ)
  have h : J.1 = spanSingleton (𝓞 K)⁰ (α : K) * I.1 := by
    simp [J, toPrincipalIdeal]
  have e : a4 K J = Nα * a4 K I := by
    unfold a4
    have o : FractionalIdeal.absNorm J.1 = |Algebra.norm ℚ (α : K)| * FractionalIdeal.absNorm I.1 := by
      rw [h, map_mul, FractionalIdeal.absNorm_span_singleton]
    have hr := Z4 (λ q : ℚ ↦ (q : ℝ)) o
    simp only [Y9] at hr; rw [hr]; dsimp only [Nα]; ring
  have d : 0 < Nα := by
    dsimp only [Nα]; exact_mod_cast abs_pos.2 ((Algebra.norm_eq_zero_iff (R := ℚ) (S := K)).not.2 α.ne_zero)
  have hα_pos (v : IP K) : 0 < v (α : K) := InfinitePlace.pos_iff.2 α.ne_zero
  let w : IP K → ℝ := λ v ↦ 2 * Real.log (v (α : K)) -
    (2 / (finrank ℚ K : ℝ)) * Real.log Nα
  let p := (a3 K).symm w
  have h3 : p.1 = 0 := by
    have h0 := g8 K p
    have l : r0 K p = w := (a3 K).apply_symm_apply w
    rw [l] at h0
    have h5 : ∑ v : IP K, (v.mult : ℝ) * w v = 0 := by
      simp only [w, mul_sub, F3]
      have hA : (∑ v : IP K, (v.mult : ℝ) * (2 * Real.log (v (α : K)))) = 2 * Real.log Nα := by
        have hp := Z4 Real.log (InfinitePlace.prod_eq_abs_norm (α : K))
        rw [Real.log_prod (λ v _ ↦ ag _ (hα_pos v).ne')] at hp
        simp_rw [R4] at hp
        change _ = 2 * Real.log ((|Algebra.norm ℚ (α : K)| : ℚ) : ℝ)
        rw [← hp, F4]; exact E1 rfl λ v _ ↦ by ring
      have hB : (∑ v : IP K, (v.mult : ℝ) * ((2 / (finrank ℚ K : ℝ)) * Real.log Nα)) = 2 * Real.log Nα := by
        rw [← F5]
        have hs : (∑ v : IP K, (v.mult : ℝ)) = (finrank ℚ K : ℝ) := by
          exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
        have hn : (finrank ℚ K : ℝ) ≠ 0 := L1.2 Module.finrank_pos.ne'
        rw [hs]; field_simp [hn]
      linarith
    linarith
  have h4 (u : Fin (Units.rank K) → ℝ) (v : IP K) :
      Ξ K J t u v * (v (α : K)) ^ 2 = Ξ K I t (λ j ↦ u j + p.2 j) v := by
    unfold Ξ
    rw [show (v (α : K)) ^ 2 = rexp (2 * Real.log (v (α : K))) by
        rw [Z9, Real.exp_mul, W9 (hα_pos v), Real.rpow_two],
      ← N7]; congr 1
    have l : a3 K (0, p.2) v = w v := by
      have h2 : p = (0, p.2) := O3 h3 rfl
      rw [← h2]; exact congrFun ((a3 K).apply_symm_apply w) v
    have r : Real.log (a4 K J) = Real.log Nα + Real.log (a4 K I) := by
      rw [e, T0 d.ne' (f3 K I).ne']
    rw [show (Real.log t - Real.log (a4 K I), λ j ↦ u j + p.2 j) =
        (Real.log t - Real.log (a4 K I), u) + (0, p.2) from O3 (by simp) rfl,
      map_add, Pi.add_apply, l]
    simp only [f6, r, w]; ring
  let eα : (I.1 : Set K) ≃ (J.1 : Set K) :=
    ⟨λ x ↦ ⟨(α : K) * x.1, by
      rw [h]
      exact FractionalIdeal.mul_mem_mul (M4 _ _) x.2⟩,
     λ y ↦ ⟨(α⁻¹ : Kˣ) * y.1, by
      have hy : y.1 ∈ spanSingleton (𝓞 K)⁰ (α : K) * I.1 := by rw [← h]; exact y.2
      have o : (α⁻¹ : Kˣ) * y.1 ∈ spanSingleton (𝓞 K)⁰ (α⁻¹ : Kˣ).1 *
          (spanSingleton (𝓞 K)⁰ (α : K) * I.1) :=
        FractionalIdeal.mul_mem_mul (M4 _ _) hy
      rw [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, Units.inv_mul,
        FractionalIdeal.spanSingleton_one, ad] at o
      exact o⟩,
     λ x ↦ K2 (by dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, ad]),
     λ y ↦ K2 (by dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, ad])⟩
  have n (u : Fin (Units.rank K) → ℝ) :
      Ω K J (Ξ K J t u) = Ω K I (Ξ K I t (λ j ↦ u j + p.2 j)) := by
    unfold Ω; rw [← eα.tsum_eq]
    refine aw λ x ↦ Z4 rexp (Z4 (-π * ·) (E1 rfl λ v _ ↦ ?_))
    change (v.mult : ℝ) * Ξ K J t u v * (v ((α : K) * x.1)) ^ 2 = _
    rw [map_mul, aQ, ← h4 u v]; ring
  change ∫ u in Φ (Units.rank K), Ω K J (Ξ K J t u) =
    ∫ u in Φ (Units.rank K), Ω K I (Ξ K I t u)
  simp_rw [n]
  exact k5 _ (b4 K I ht)
    (g3 K I t) p.2

lemma k3 (I : (FI K)ˣ) :
    ∃ C > 0, ∃ c > 0, ∀ t ≥ (1 : ℝ), ∀ u ∈ Φ (Units.rank K),
      0 ≤ Ω K I (Ξ K I t u) - 1 ∧
      Ω K I (Ξ K I t u) - 1 ≤ C * rexp (-c * t ^ (2 / (finrank ℚ K : ℝ))) := by
  let n := finrank ℚ K
  have l : (0 : ℝ) < n := O0.2 P2
  let U := Set.pi Set.univ λ _ : Fin (Units.rank K) ↦ Set.Icc (0 : ℝ) 1
  have hUcomp : IsCompact U := isCompact_univ_pi λ _ ↦ isCompact_Icc
  have hU_ne : U.Nonempty := ⟨0, λ _ _ ↦ ⟨le_rfl, bq⟩⟩
  have u1 (v : IP K) : ∃ m > 0, ∀ u ∈ U, m ≤ Ξ K I 1 u v := by
    have hcont : ContinuousOn (λ u ↦ Ξ K I 1 u v) U := by
      refine Real.continuous_exp.comp_continuousOn ?_
      simp only [f6]
      exact continuousOn_const.add (J4 _ λ j _ ↦
        (continuous_apply j).continuousOn.mul J2)
    obtain ⟨u₀, _, u1⟩ := hUcomp.exists_isMinOn hU_ne hcont
    exact ⟨Ξ K I 1 u₀ v, k7 K I 1 u₀ v, λ u hu ↦ u1 hu⟩
  choose m₀ hm₀_pos hm₀_le using u1
  let d : ℝ := Finset.univ.inf' (by
    have : 0 < Fintype.card (IP K) := by rw [q5 K]; omega
    exact Fintype.card_pos_iff.1 this |> λ _ ↦ Finset.univ_nonempty) m₀
  have h4 : 0 < d := (Finset.lt_inf'_iff _).2 λ v _ ↦ hm₀_pos v
  have hsc_lb (t : ℝ) (ht : 0 < t) (u : Fin (Units.rank K) → ℝ) (hu : u ∈ Φ (Units.rank K))
      (v : IP K) : d * t ^ (2 / (n : ℝ)) ≤ Ξ K I t u v := by
    have hfac : Ξ K I t u v = Ξ K I 1 u v * t ^ (2 / (n : ℝ)) := by
      unfold Ξ; rw [Real.rpow_def_of_pos ht, ← N7]; congr 1
      simp only [f6, W7]; ring
    rw [hfac]
    refine Z3 ?_ (K9 ht _).le
    exact (Finset.inf'_le m₀ (L3 v)).trans (hm₀_le v u λ j hj ↦ ⟨(hu j hj).1, (hu j hj).2.le⟩)
  have h5 (x : (I.1 : Set K)) (hx : x.1 ≠ 0) :
      (FractionalIdeal.absNorm I.1 : ℝ) ≤ |Algebra.norm ℚ x.1| := by
    have hsub : spanSingleton (𝓞 K)⁰ x.1 ≤ I.1 :=
      FractionalIdeal.spanSingleton_le_iff_mem.2 x.2
    have hq : FractionalIdeal.absNorm I.1 ≤ FractionalIdeal.absNorm (spanSingleton (𝓞 K)⁰ x.1) := by
      let J : FI K := spanSingleton (𝓞 K)⁰ x.1 * I.1⁻¹
      have hJ_le : J ≤ 1 := by
        calc J = spanSingleton (𝓞 K)⁰ x.1 * I.1⁻¹ := rfl
          _ ≤ I.1 * I.1⁻¹ := mul_le_mul' hsub le_rfl
          _ = 1 := aV I.ne_zero
      have hJ_ne : J ≠ 0 := ae (FractionalIdeal.spanSingleton_ne_zero_iff.2 hx) (br I.ne_zero)
      obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : Ideal (𝓞 K), (J₀ : FI K) = J := by
        refine ⟨(J : Submodule (𝓞 K) K).comap (Algebra.linearMap (𝓞 K) K), ?_⟩
        ext y; simp only [FractionalIdeal.mem_coeIdeal, Submodule.mem_comap, Algebra.linearMap_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hy
          have hy1 : y ∈ (1 : FI K) := hJ_le hy
          rw [FractionalIdeal.mem_one_iff] at hy1
          obtain ⟨a, rfl⟩ := hy1; exact ⟨a, hy, rfl⟩
      have hJ₀_ne : J₀ ≠ ⊥ := λ h0 ↦ hJ_ne (by rw [← hJ₀, h0]; simp)
      have h1_le : (1 : ℚ) ≤ FractionalIdeal.absNorm J := by
        rw [← hJ₀, FractionalIdeal.coeIdeal_absNorm]
        exact_mod_cast N1.2 (Ideal.absNorm_eq_zero_iff.not.2 hJ₀_ne)
      have hmul : FractionalIdeal.absNorm J * FractionalIdeal.absNorm I.1 =
          FractionalIdeal.absNorm (spanSingleton (𝓞 K)⁰ x.1) := by
        rw [← map_mul, show J * I.1 = spanSingleton (𝓞 K)⁰ x.1 by
          dsimp only [J]; rw [mul_assoc, aG I.ne_zero, av]]
      rw [← hmul]
      exact le_mul_of_one_le_left (M6 I.1) h1_le
    rw [FractionalIdeal.absNorm_span_singleton] at hq
    exact_mod_cast hq
  let δ : ℝ := (n : ℝ) * (FractionalIdeal.absNorm I.1 : ℝ) ^ (2 / (n : ℝ))
  have o : (0 : ℝ) < FractionalIdeal.absNorm I.1 := by
    have : (0 : ℚ) < FractionalIdeal.absNorm I.1 :=
      lt_of_le_of_ne (M6 I.1) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.2 I.ne_zero))
    exact_mod_cast this
  have hδ_pos : 0 < δ := am l (K9 o _)
  have hQ_lb (x : (I.1 : Set K)) (hx : x.1 ≠ 0) :
      δ ≤ ∑ v : IP K, (v.mult : ℝ) * (v x.1) ^ 2 := by
    have hsum_w : ∑ v : IP K, ((v.mult : ℝ) / n) = 1 := by
      rw [← Finset.sum_div, show ∑ v : IP K, (v.mult : ℝ) = n from by exact_mod_cast InfinitePlace.sum_mult_eq (K := K),
        bl l.ne']
    have u2 := Real.geom_mean_le_arith_mean_weighted Finset.univ (λ v : IP K ↦ (v.mult : ℝ) / n)
      (λ v : IP K ↦ (v x.1) ^ 2) (λ v _ ↦ by positivity) hsum_w (λ v _ ↦ ak _)
    have r (v : IP K) : 0 ≤ v x.1 := by rw [← InfinitePlace.norm_embedding_eq]; exact Z5 _
    have hprod : ∏ v : IP K, ((v x.1) ^ 2) ^ ((v.mult : ℝ) / n) = |Algebra.norm ℚ x.1| ^ (2 / (n : ℝ)) := by
      have h1 : ∀ v : IP K, ((v x.1) ^ 2) ^ ((v.mult : ℝ) / n) =
          ((v x.1) ^ v.mult) ^ (2 / (n : ℝ)) := λ v ↦ by
        rw [← Real.rpow_natCast (v x.1) 2, ← W1 (r v),
          ← Real.rpow_natCast (v x.1) v.mult, ← W1 (r v)]
        congr 1; push_cast; ring
      simp_rw [h1]
      rw [Real.finsetProd_rpow Finset.univ (λ v : IP K ↦ (v x.1) ^ v.mult)
          (λ v _ ↦ bu (r v) _), InfinitePlace.prod_eq_abs_norm]
    rw [hprod] at u2
    have h2 : (FractionalIdeal.absNorm I.1 : ℝ) ^ (2 / (n : ℝ)) ≤ |Algebra.norm ℚ x.1| ^ (2 / (n : ℝ)) :=
      Real.rpow_le_rpow o.le (h5 x hx) (by positivity)
    have h3 : (FractionalIdeal.absNorm I.1 : ℝ) ^ (2 / (n : ℝ)) ≤
        (∑ v : IP K, (v.mult : ℝ) * (v x.1) ^ 2) / n := by
      refine h2.trans (u2.trans_eq ?_)
      rw [Finset.sum_div]; exact E1 rfl λ v _ ↦ by ring
    exact (ay l).1 h3 |> λ h ↦ by linarith
  have e : Summable (λ x : (I.1 : Set K) ↦
      rexp (-π * ∑ v : IP K, (v.mult : ℝ) * (d / 2) * (v x.1) ^ 2)) :=
    (b3 K I (λ _ ↦ d / 2) (λ _ ↦ half_pos h4)).1
  let C : ℝ := Ω K I (λ _ ↦ d / 2)
  have hC_pos : 0 < C := by
    have h0mem : (0 : K) ∈ (I.1 : Set K) := I.1.zero_mem
    have h0le : (1 : ℝ) ≤ C := by
      have := e.le_tsum (⟨0, h0mem⟩ : (I.1 : Set K)) (λ _ _ ↦ (J8 _).le)
      simpa [C, Ω] using this
    linarith
  refine ⟨C, hC_pos, π * (d / 2) * δ, by positivity, λ t ht u hu ↦ ?_⟩
  have hht : 0 < t := zero_lt_one.trans_le ht
  have htpow : 1 ≤ t ^ (2 / (n : ℝ)) := Real.one_le_rpow ht (by positivity)
  have w := (b3 K I (Ξ K I t u) (k7 K I t u)).1
  let z0 : (I.1 : Set K) := ⟨0, I.1.zero_mem⟩
  have hz0_val : rexp (-π * ∑ v : IP K, (v.mult : ℝ) * Ξ K I t u v * (v z0.1) ^ 2) = 1 := by
    simp [z0]
  have hsplit : Ω K I (Ξ K I t u) - 1 =
      ∑' x : (I.1 : Set K), if x = z0 then (0 : ℝ) else
        rexp (-π * ∑ v : IP K, (v.mult : ℝ) * Ξ K I t u v * (v x.1) ^ 2) := by
    have h1 := w.tsum_eq_add_tsum_ite z0
    rw [hz0_val] at h1
    change (∑' x : (I.1 : Set K), rexp (-π * ∑ v : IP K, (v.mult : ℝ) * Ξ K I t u v * (v x.1) ^ 2)) - 1 = _
    linarith
  rw [hsplit]
  constructor
  · exact bi λ x ↦ by split_ifs <;> positivity
  · have hsum_nz : Summable (λ x : (I.1 : Set K) ↦ if x = z0 then (0 : ℝ) else
        rexp (-π * ∑ v : IP K, (v.mult : ℝ) * Ξ K I t u v * (v x.1) ^ 2)) :=
      w.of_nonneg_of_le (λ x ↦ by split_ifs <;> positivity)
        (λ x ↦ by split_ifs; exact (J8 _).le; exact le_rfl)
    calc (∑' x : (I.1 : Set K), if x = z0 then (0 : ℝ) else
            rexp (-π * ∑ v : IP K, (v.mult : ℝ) * Ξ K I t u v * (v x.1) ^ 2))
        ≤ ∑' x : (I.1 : Set K), rexp (-(π * (d / 2) * δ) * t ^ (2 / (n : ℝ))) *
            rexp (-π * ∑ v : IP K, (v.mult : ℝ) * (d / 2) * (v x.1) ^ 2) := by
          refine Summable.tsum_le_tsum (λ x ↦ ?_) hsum_nz (e.mul_left _)
          split_ifs with hx
          · positivity
          · have hxne : x.1 ≠ 0 := λ h0 ↦ hx (K2 h0)
            rw [← N7, M5]
            have hQ := hQ_lb x hxne
            have hlb : (d * t ^ (2 / (n : ℝ))) * ∑ v : IP K, (v.mult : ℝ) * (v x.1) ^ 2 ≤
                ∑ v : IP K, (v.mult : ℝ) * Ξ K I t u v * (v x.1) ^ 2 := by
              rw [F4]; refine E2 λ v _ ↦ ?_
              have hv := hsc_lb t hht u hu v
              have : (v.mult : ℝ) * (d * t ^ (2 / (n : ℝ))) * (v x.1) ^ 2 ≤
                  (v.mult : ℝ) * Ξ K I t u v * (v x.1) ^ 2 :=
                Z3 (Z2 hv (K0 _)) (ak _)
              linarith
            have hsum_eq : ∑ v : IP K, (v.mult : ℝ) * (d / 2) * (v x.1) ^ 2 =
                (d / 2) * ∑ v : IP K, (v.mult : ℝ) * (v x.1) ^ 2 := by
              rw [F4]; exact E1 rfl λ v _ ↦ by ring
            rw [hsum_eq]
            have hQnn : 0 ≤ ∑ v : IP K, (v.mult : ℝ) * (v x.1) ^ 2 :=
              E4 λ v _ ↦ by positivity
            have hstep : (d / 2) * t ^ (2 / (n : ℝ)) * δ + (d / 2) * ∑ v : IP K, (v.mult : ℝ) * (v x.1) ^ 2 ≤
                (d * t ^ (2 / (n : ℝ))) * ∑ v : IP K, (v.mult : ℝ) * (v x.1) ^ 2 := by
              have ha : (d / 2) * t ^ (2 / (n : ℝ)) * δ ≤
                  (d / 2) * t ^ (2 / (n : ℝ)) * ∑ v : IP K, (v.mult : ℝ) * (v x.1) ^ 2 :=
                Z2 hQ (by positivity)
              have hb : (d / 2) * ∑ v : IP K, (v.mult : ℝ) * (v x.1) ^ 2 ≤
                  (d / 2) * t ^ (2 / (n : ℝ)) * ∑ v : IP K, (v.mult : ℝ) * (v x.1) ^ 2 :=
                Z3 (bH (by positivity) htpow) hQnn
              linarith
            nlinarith [Real.pi_pos]
      _ = C * rexp (-(π * (d / 2) * δ) * t ^ (2 / (n : ℝ))) := by rw [aa, Z9]; rfl

lemma r2 (I : (FI K)ˣ) (M : ℝ) :
    (λ t : ℝ ↦ υ K I t - 1) =O[atTop] (λ t : ℝ ↦ t ^ M) := by
  obtain ⟨C, hC, c, o, n⟩ := k3 K I
  let α : ℝ := 2 / (finrank ℚ K : ℝ)
  have hα : 0 < α := aY bC (O0.2 P2)
  have r : Tendsto (λ t : ℝ ↦ rexp (-c * t ^ α) / t ^ M) atTop (𝓝 0) := by
    have h1 : Tendsto (λ y : ℝ ↦ y ^ (-M / α) * rexp (-y)) atTop (𝓝 0) := by
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-M / α) 1 bE
      simpa using this
    have h2 : Tendsto (λ t : ℝ ↦ c * t ^ α) atTop atTop :=
      Filter.Tendsto.const_mul_atTop o (tendsto_rpow_atTop hα)
    have w := (h1.comp h2).const_mul (c ^ (M / α))
    rw [al] at w
    refine w.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_def]
    rw [Real.mul_rpow o.le (K9 ht α).le, ← W1 ht.le,
      show α * (-M / α) = -M by field_simp [hα.ne'], S4 ht.le, ← mul_assoc, ← mul_assoc,
      ← O8 o, show M / α + -M / α = 0 by ring, Real.rpow_zero, ad,
      Z8, Z9, neg_mul]
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (r.eventually (Metric.ball_mem_nhds 0 bE))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 T)] with t ht
  have j : 1 ≤ t := (aU _ _).trans ht
  have h0 : T ≤ t := (aX _ _).trans ht
  have d : 0 < t := zero_lt_one.trans_le j
  have l : IntegrableOn (λ u ↦ Ω K I (Ξ K I t u)) (Φ (Units.rank K)) :=
    a8 (b4 K I d).continuousOn
  have v : υ K I t - 1 = ∫ u in Φ (Units.rank K), (Ω K I (Ξ K I t u) - 1) := by
    unfold υ
    rw [integral_sub l (I0 (by rw [c6]; exact ENNReal.one_ne_top)),
      setIntegral_const]; simp [Measure.real, c6]
  rw [v]
  have h4 : 0 ≤ ∫ u in Φ (Units.rank K), (Ω K I (Ξ K I t u) - 1) :=
    setIntegral_nonneg (a5 _) λ u hu ↦ (n t j u hu).1
  have h5 : ∫ u in Φ (Units.rank K), (Ω K I (Ξ K I t u) - 1) ≤
      C * rexp (-c * t ^ α) := by
    calc _ ≤ ∫ _u in Φ (Units.rank K), (C * rexp (-c * t ^ α)) :=
          setIntegral_mono_on (l.sub (I0 (by rw [c6]; exact ENNReal.one_ne_top)))
            (I0 (by rw [c6]; exact ENNReal.one_ne_top))
            (a5 _) λ u hu ↦ (n t j u hu).2
      _ = C * rexp (-c * t ^ α) := by rw [setIntegral_const]; simp [Measure.real, c6]
  have e := Metric.mem_ball.1 (hT t h0)
  rw [X0, aO, abs_of_pos (aY (J8 _) (K9 d _))] at e
  have h : rexp (-c * t ^ α) ≤ t ^ M := ((div_lt_one (K9 d M)).1 e).le
  rw [J9 h4, J9 (K9 d M).le]
  exact h5.trans (Z2 h hC.le)

lemma j4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ w : ℝ, rexp w • g (rexp w) = ∫ y in Set.Ioi (0 : ℝ), g y := by
  symm; rw [← Real.range_exp, ← V2]
  simpa [abs_of_pos (J8 _)] using integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ (λ x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (λ x _ y _ hxy ↦ Real.exp_injective hxy) g

lemma p3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    Integrable (λ w : ℝ ↦ rexp w • g (rexp w)) ↔ IntegrableOn g (Set.Ioi (0 : ℝ)) := by
  symm; rw [← Real.range_exp, ← V2]
  simpa [abs_of_pos (J8 _), IntegrableOn] using integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ (λ x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (λ x _ y _ hxy ↦ Real.exp_injective hxy) g

lemma p9 (g : ℝ → ENNReal) :
    ∫⁻ w : ℝ, ENNReal.ofReal (rexp w) * g (rexp w) = ∫⁻ y in Set.Ioi (0 : ℝ), g y := by
  symm; rw [← Real.range_exp, ← V2]
  simpa [abs_of_pos (J8 _)] using lintegral_image_eq_lintegral_abs_deriv_mul
    MeasurableSet.univ (λ x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (λ x _ y _ hxy ↦ Real.exp_injective hxy) g

lemma i2 {a : ℝ} (e : 0 < a) {z : ℂ} (r : 0 < z.re) :
    Integrable (λ w : ℝ ↦ cexp (-(a : ℂ) * rexp w) * cexp (z * w)) ∧
    ∫ w : ℝ, cexp (-(a : ℂ) * rexp w) * cexp (z * w) = (a : ℂ) ^ (-z) * Complex.Gamma z := by
  let g : ℝ → ℂ := λ y ↦ (y : ℂ) ^ (z - 1) * cexp (-(a : ℂ) * y)
  have o : ∀ w : ℝ, rexp w • g (rexp w) =
      cexp (-(a : ℂ) * rexp w) * cexp (z * w) := λ w ↦ by
    simp only [g, T7, K7 (K3.2 (J8 w).ne'),
      ← Complex.ofReal_log (J8 w).le, R5]
    rw [Complex.ofReal_exp, ← mul_assoc, ← L7, Z9 (cexp _)]
    congr 1; congr 1; ring
  have l : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (λ t : ℝ ↦ ((rexp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (z - 1)) (Set.Ioi (0 : ℝ)) :=
      Complex.GammaIntegral_convergent r
    have h1' : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) (λ t : ℝ ↦ ((rexp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (z - 1))) :=
      (integrable_indicator_iff J5).2 h1
    have h2' : Integrable (λ y : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
        (λ t : ℝ ↦ ((rexp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (z - 1)) (a * y)) :=
      h1'.comp_mul_left' e.ne'
    have h2 : IntegrableOn (λ y : ℝ ↦ ((rexp (-(a * y)) : ℝ) : ℂ) * ((a * y : ℝ) : ℂ) ^ (z - 1)) (Set.Ioi (0 : ℝ)) := by
      refine (integrable_indicator_iff J5).1 (h2'.congr (Filter.Eventually.of_forall λ y ↦ ?_))
      by_cases d : y ∈ Set.Ioi (0 : ℝ)
      · have j : a * y ∈ Set.Ioi (0 : ℝ) := am e d
        simp [Set.indicator_of_mem d, Set.indicator_of_mem j]
      · have j : a * y ∉ Set.Ioi (0 : ℝ) := λ h ↦ d (pos_of_mul_pos_right h e.le)
        simp [Y5 d, Y5 j]
    refine IntegrableOn.congr_fun (h2.const_mul ((a : ℂ) ^ (-(z - 1)))) (λ y d ↦ ?_) J5
    have hy' : 0 < y := d
    simp only [g, Complex.ofReal_exp, Complex.ofReal_neg, L4,
      P0 e.le hy'.le]
    have n : (a : ℂ) ≠ 0 := K3.2 e.ne'
    calc (a : ℂ) ^ (-(z - 1)) * (cexp (-(↑a * ↑y)) * ((a : ℂ) ^ (z - 1) * (y : ℂ) ^ (z - 1)))
        = ((a : ℂ) ^ (-(z - 1)) * (a : ℂ) ^ (z - 1)) * ((y : ℂ) ^ (z - 1) * cexp (-(a : ℂ) * y)) := by rw [← neg_mul]; ring
      _ = (y : ℂ) ^ (z - 1) * cexp (-(a : ℂ) * y) := by
          rw [← Complex.cpow_add _ _ n, bx, Complex.cpow_zero, ad]
  constructor
  · simp_rw [← o]; exact (p3 g).2 l
  · simp_rw [← o]; rw [j4 g]
    have u := mellin_comp_mul_left (λ y : ℝ ↦ cexp (-y)) z e
    simp only [mellin, smul_eq_mul] at u
    have v : ∫ y in Set.Ioi (0 : ℝ), g y = ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (z - 1) * cexp (-((a * y : ℝ) : ℂ)) :=
      H7 J5 λ y _ ↦ by simp [g]
    rw [v, u, Complex.Gamma_eq_integral r]
    unfold Complex.GammaIntegral
    congr 1; exact H7 J5 λ y _ ↦ by simp [Z9]

lemma g9 :
    ∀ {m : ℕ} (f : Fin m → ℝ → ℂ), (∀ i, Integrable (f i)) →
      Integrable (λ w : Fin m → ℝ ↦ ∏ i, f i (w i)) ∧
      (∫ w : Fin m → ℝ, ∏ i, f i (w i)) = ∏ i, ∫ t : ℝ, f i t
  | 0, _, _ => by
    constructor
    · exact Integrable.of_finite
    · simp [MeasureTheory.volume_pi, Measure.real]
  | m + 1, f, r => by
    have ⟨l, o⟩ := g9 (λ j : Fin m ↦ f j.succ) (λ j ↦ r j.succ)
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) := MeasurableEquiv.piFinSuccAbove (λ _ ↦ ℝ) 0
    have u : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (λ _ ↦ ℝ) 0
    let n : ℝ × (Fin m → ℝ) → ℂ := λ p ↦ f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)
    have d : Integrable n := (r 0).mul_prod l
    have h (w : Fin (m + 1) → ℝ) : (∏ i, f i (w i)) = n (e w) := by
      simp only [n, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]; rfl
    constructor
    · simp_rw [h]; exact (u.integrable_comp_emb e.measurableEmbedding).2 d
    · simp_rw [h]; rw [u.integral_comp e.measurableEmbedding n]; dsimp only [n]
      rw [Measure.volume_eq_prod]
      exact ((integral_prod_mul (μ := volume) (ν := volume) (f 0) (λ v : Fin m → ℝ ↦ ∏ j, f j.succ (v j))).trans
        (by rw [o])).trans (Fin.prod_univ_succ (λ i ↦ ∫ t : ℝ, f i t)).symm

lemma l9 {ι : Type*} [Fintype ι] (f : ι → ℝ → ℂ) (u : ∀ i, Integrable (f i)) :
    Integrable (λ w : ι → ℝ ↦ ∏ i, f i (w i)) ∧
    (∫ w : ι → ℝ, ∏ i, f i (w i)) = ∏ i, ∫ t : ℝ, f i t := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have ⟨l, n⟩ := g9 (λ j ↦ f (e j)) (λ j ↦ u (e j))
  let h : (ι → ℝ) ≃ᵐ (Fin (Fintype.card ι) → ℝ) := MeasurableEquiv.piCongrLeft (λ _ ↦ ℝ) e.symm
  have o : MeasurePreserving h volume volume := volume_measurePreserving_piCongrLeft (λ _ ↦ ℝ) e.symm
  let r : (Fin (Fintype.card ι) → ℝ) → ℂ := λ v ↦ ∏ j, f (e j) (v j)
  have d (w : ι → ℝ) : (∏ i, f i (w i)) = r (h w) := by
    rw [← Equiv.prod_comp e]; refine F6 rfl λ j _ ↦ ?_
    change f (e j) (w (e j)) = f (e j) (Equiv.piCongrLeft (λ _ ↦ ℝ) e.symm w j)
    rw [Equiv.piCongrLeft_apply_eq_cast]; simp
  constructor
  · simp_rw [d]; exact (o.integrable_comp_emb h.measurableEmbedding).2 l
  · simp_rw [d]; rw [o.integral_comp h.measurableEmbedding r, n, Equiv.prod_comp e (λ i ↦ ∫ t : ℝ, f i t)]

def Γ (s : ℂ) : ℂ :=
  cexp (s * (Real.log (NumberField.discr K).natAbs / 2 : ℝ)) *
    Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K

lemma f0 {s : ℂ} (e : 0 < s.re) : Γ K s ≠ 0 := by
  have d := Complex.Gammaℝ_ne_zero_of_re_pos e
  have h : Complex.Gammaℂ s ≠ 0 := by
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact ae d (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
  exact ae (ae (Complex.exp_ne_zero _) (ag _ d)) (ag _ h)

lemma m0 : Differentiable ℂ (λ s ↦ (Γ K s)⁻¹) := by
  simp only [Γ, mul_inv, ← inv_pow, ← Complex.exp_neg]
  exact ((by fun_prop : Differentiable ℂ
    (λ s : ℂ ↦ cexp (-(s * (Real.log (NumberField.discr K).natAbs / 2 : ℝ))))).mul
      (Complex.differentiable_Gammaℝ_inv.pow _)).mul (Complex.differentiable_Gammaℂ_inv.pow _)

structure EntireCompletion where
  xi : ℂ → ℂ
  entire : Differentiable ℂ xi
  reflect (s : ℂ) : xi (1 - s) = xi s
  series (s : ℂ) (hs : 1 < s.re) :
    xi s = s * (s - 1) * (Γ K s * dedekindZeta K s)

lemma i3 : Function.Surjective (ClassGroup.mk (R := 𝓞 K) K) := by
  intro C
  obtain ⟨I, d⟩ := QuotientGroup.mk'_surjective (toPrincipalIdeal (𝓞 K) (FractionRing (𝓞 K))).range C
  let e := FractionalIdeal.canonicalEquiv (𝓞 K)⁰ K (FractionRing (𝓞 K))
  refine ⟨Units.map e.symm.toMonoidHom I, ?_⟩
  rw [ClassGroup.mk_def, ← d]; congr 1
  ext; simp [e]

lemma k8 {I J : (FI K)ˣ} :
    ClassGroup.mk K I = ClassGroup.mk K J ↔ ∃ α : Kˣ, toPrincipalIdeal (𝓞 K) K α * I = J := by
  constructor
  · intro h
    have e : ClassGroup.mk K (J * I⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    rw [ClassGroup.mk_eq_one_iff] at e
    obtain ⟨α, hα⟩ := e
    have d : (J * I⁻¹).1 = spanSingleton (𝓞 K)⁰ α := by
      apply FractionalIdeal.coeToSubmodule_injective
      change ((J * I⁻¹).1 : Submodule (𝓞 K) K) = (spanSingleton (𝓞 K)⁰ α : Submodule (𝓞 K) K)
      rw [hα, FractionalIdeal.coe_spanSingleton]
    have hα_ne : α ≠ 0 := by
      intro l; rw [l, FractionalIdeal.spanSingleton_zero] at d
      exact (J * I⁻¹).ne_zero d
    refine ⟨Units.mk0 α hα_ne, ?_⟩
    apply Units.ext
    rw [Units.val_mul, show (toPrincipalIdeal (𝓞 K) K (Units.mk0 α hα_ne)).1 =
      spanSingleton (𝓞 K)⁰ α by simp [toPrincipalIdeal], ← d]
    simp [Units.val_mul]
  · rintro ⟨α, rfl⟩
    have j : ClassGroup.mk K (toPrincipalIdeal (𝓞 K) K α) = 1 := by
      rw [ClassGroup.mk_eq_one_iff]
      refine ⟨α.1, ?_⟩
      rw [show (toPrincipalIdeal (𝓞 K) K α).1 = spanSingleton (𝓞 K)⁰ α.1 by simp [toPrincipalIdeal],
        FractionalIdeal.coe_spanSingleton]
    rw [map_mul, j, ad]

def Ψ (C : CG K) : (FI K)ˣ :=
  (i3 K C⁻¹).choose

lemma d2 (C : CG K) :
    ClassGroup.mk K (Ψ K C) = C⁻¹ :=
  (i3 K C⁻¹).choose_spec

def b5 : ℝ :=
  (2 : ℝ) ^ nrComplexPlaces K * c5 K / (Units.torsionOrder K : ℝ)

lemma i7 : 0 < b5 K :=
  aY (am (by positivity) (o3 K)) (O0.2 (Units.torsionOrder_pos K))

def e3 (t : ℝ) : ℂ :=
  ((b5 K * ∑ C : CG K, υ K (Ψ K C) t : ℝ) : ℂ)

def d7 : ℂ :=
  ((b5 K * (Fintype.card (CG K) : ℝ) : ℝ) : ℂ)

lemma y1 : d7 K ≠ 0 := by
  unfold d7; rw [K3]
  exact ae (i7 K).ne' (L1.2 (Fintype.card_pos_iff.2 ⟨1⟩).ne')

lemma D3 {t : ℝ} (j : 0 < t) : e3 K (1 / t) = (t : ℂ) * e3 K t := by
  unfold e3
  rw [← L4]; congr 1
  let h : CG K := ClassGroup.mk K (b2 K 1)
  let σ : CG K ≃ CG K :=
    ⟨λ C ↦ (h * C)⁻¹, λ C ↦ h⁻¹ * C⁻¹, λ C ↦ by group, λ C ↦ by group⟩
  have d (C : CG K) :
      ClassGroup.mk K (b2 K (Ψ K C)) = ClassGroup.mk K (Ψ K (σ C)) := by
    have l : b2 K (Ψ K C) = b2 K 1 * (Ψ K C)⁻¹ := by
      apply Units.ext
      simpa [Units.val_mul, p1] using FractionalIdeal.dual_eq_mul_inv ℤ ℚ (Ψ K C).1
    rw [l, map_mul, map_inv, d2, inv_inv, d2]
    simp [σ, h]
  have e (C : CG K) :
      υ K (b2 K (Ψ K C)) t = υ K (Ψ K (σ C)) t := by
    obtain ⟨α, hα⟩ := (k8 K).1 (d C)
    rw [← hα, w7 K _ α j]
  calc b5 K * ∑ C : CG K, υ K (Ψ K C) (1 / t)
      = b5 K * ∑ C : CG K, (t * υ K (b2 K (Ψ K C)) t) := by
        congr 1; exact E1 rfl λ C _ ↦ B8 K _ j
    _ = t * (b5 K * ∑ C : CG K, υ K (Ψ K (σ C)) t) := by
        rw [← F4]; simp_rw [e]; ring
    _ = t * (b5 K * ∑ C : CG K, υ K (Ψ K C) t) := by
        rw [Equiv.sum_comp σ (λ C ↦ υ K (Ψ K C) t)]

lemma m1 (r : ℝ) : (λ t : ℝ ↦ e3 K t - d7 K) =O[atTop] (· ^ r) := by
  have e : (λ t : ℝ ↦ e3 K t - d7 K) =
      λ t : ℝ ↦ ((b5 K : ℂ) * (∑ C : CG K, λ s : ℝ ↦ ((υ K (Ψ K C) s - 1 : ℝ) : ℂ)) t) := by
    funext t; unfold e3 d7
    have d : (Fintype.card (CG K) : ℝ) = ∑ _C : CG K, (1 : ℝ) := by simp
    rw [← W4, ← mul_sub, d, ← F3, L4,
      P5, Finset.sum_apply]
  rw [e]
  refine Asymptotics.IsBigO.const_mul_left ?_ _
  refine Asymptotics.IsBigO.sum λ C _ ↦ ?_
  have h := r2 K (Ψ K C) r
  exact Asymptotics.isBigO_norm_left.1 (by simpa only [L9] using h.norm_left)

def c2 : WeakFEPair ℂ where
  f := e3 K
  g := e3 K
  k := 1
  ε := 1
  f₀ := d7 K
  g₀ := d7 K
  hf_int := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul (J4 _ λ C _ ↦ f8 K (Ψ K C)))).locallyIntegrableOn isOpen_Ioi.measurableSet
  hg_int := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul (J4 _ λ C _ ↦ f8 K (Ψ K C)))).locallyIntegrableOn isOpen_Ioi.measurableSet
  hk := bp
  hε := aN
  h_feq t ht := by simpa [S3, ad, smul_eq_mul] using D3 K ht
  hf_top := m1 K
  hg_top := m1 K

lemma f4 (I : (FI K)ˣ) (x : K) (hx : x ≠ 0)
    {s : ℂ} (hs : 0 < s.re) :
    let F : ℝ × (Fin (Units.rank K) → ℝ) → ℂ := λ p ↦
      (rexp p.1 : ℂ) ^ s * cexp (-π * ∑ v : IP K, (v.mult : ℝ) *
        Ξ K I (rexp p.1) p.2 v * (v x) ^ 2)
    Integrable F ∧
    ∫ p : ℝ × (Fin (Units.rank K) → ℝ), F p =
      (c5 K)⁻¹ * (2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) *
        ((FractionalIdeal.absNorm I.1 : ℝ) / ((|Algebra.norm ℚ x| : ℚ) : ℝ) : ℂ) ^ s * Γ K s := by
  intro F
  let cI : ℝ := Real.log (a4 K I)
  let G : (IP K → ℝ) → ℂ := λ w ↦
    ∏ v : IP K, (cexp (-(π * (v.mult : ℝ) * (v x) ^ 2 : ℝ) * rexp (w v)) *
      cexp (((v.mult : ℝ) / 2 : ℂ) * s * w v))
  have d (v : IP K) : 0 < v x := InfinitePlace.pos_iff.2 hx
  have h2 := l9
    (λ (v : IP K) (t : ℝ) ↦ cexp (-(π * (v.mult : ℝ) * (v x) ^ 2 : ℝ) * rexp t) *
      cexp (((v.mult : ℝ) / 2 : ℂ) * s * t))
    (λ v ↦ (i2 (a := π * (v.mult : ℝ) * (v x) ^ 2)
      (by have : 0 < (v.mult : ℝ) := O0.2 (by unfold InfinitePlace.mult; split_ifs <;> norm_num)
          exact am (am Real.pi_pos this) (sq_pos_of_pos (d v)))
      (z := ((v.mult : ℝ) / 2 : ℂ) * s)
      (by
        have hre : (((v.mult : ℝ) / 2 : ℂ) * s).re = ((v.mult : ℝ) / 2) * s.re := by
          rw [show ((v.mult : ℝ) / 2 : ℂ) = (((v.mult : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
        rw [hre]
        have : 0 < (v.mult : ℝ) := O0.2 (by unfold InfinitePlace.mult; split_ifs <;> norm_num)
        positivity)).1)
  have z0 : (∫ w : IP K → ℝ, G w) =
      (2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) * (((|Algebra.norm ℚ x| : ℚ) : ℝ) : ℂ) ^ (-s) *
        (Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) := by
    rw [h2.2]
    have hfac (v : IP K) :
        (∫ t : ℝ, cexp (-(π * (v.mult : ℝ) * (v x) ^ 2 : ℝ) * rexp t) *
          cexp (((v.mult : ℝ) / 2 : ℂ) * s * t)) =
        (π * (v.mult : ℝ) * (v x) ^ 2 : ℂ) ^ (-(((v.mult : ℝ) / 2 : ℂ) * s)) *
          Complex.Gamma (((v.mult : ℝ) / 2 : ℂ) * s) := by
      have hm_pos : 0 < (v.mult : ℝ) := O0.2 (by unfold InfinitePlace.mult; split_ifs <;> norm_num)
      have h1 := (i2 (a := π * (v.mult : ℝ) * (v x) ^ 2)
        (am (am Real.pi_pos hm_pos) (sq_pos_of_pos (d v)))
        (z := ((v.mult : ℝ) / 2 : ℂ) * s)
        (by
          rw [show ((v.mult : ℝ) / 2 : ℂ) = (((v.mult : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
          positivity)).2
      simpa using h1
    simp_rw [hfac, InfinitePlace.prod_eq_prod_mul_prod]
    have hReal : (∏ v : {v : IP K // v.IsReal},
        (π * (v.1.mult : ℝ) * (v.1 x) ^ 2 : ℂ) ^ (-(((v.1.mult : ℝ) / 2 : ℂ) * s)) *
          Complex.Gamma (((v.1.mult : ℝ) / 2 : ℂ) * s)) =
        (∏ v : {v : IP K // v.IsReal}, ((v.1 x : ℂ) ^ v.1.mult) ^ (-s)) *
          Complex.Gammaℝ s ^ nrRealPlaces K := by
      have l : (∏ _v : {v : IP K // v.IsReal}, Complex.Gammaℝ s) = Complex.Gammaℝ s ^ nrRealPlaces K := by
        simp [nrRealPlaces]
      rw [← l, ← F8]
      refine F6 rfl λ v _ ↦ ?_
      rw [IsReal.mult_eq_one v.2, Nat.cast_one, Complex.ofReal_one, av, pow_one, Complex.Gammaℝ_def,
        ← Q9, P0 Real.pi_pos.le (ak _),
        show (((v.1 x) ^ 2 : ℝ) : ℂ) ^ (-(1 / 2 * s)) = (v.1 x : ℂ) ^ (-s) by
          rw [K7 (K3.2 (sq_pos_of_pos (d v.1)).ne'),
            K7 (K3.2 (d v.1).ne'),
            ← Complex.ofReal_log (ak _), ← Complex.ofReal_log (d v.1).le, R4]
          congr 1; push_cast; ring]
      rw [show -(1 / 2 * s) = -s / 2 by ring, show (1 : ℂ) / 2 * s = s / 2 by ring]; ring
    have hComp : (∏ v : {v : IP K // v.IsComplex},
        (π * (v.1.mult : ℝ) * (v.1 x) ^ 2 : ℂ) ^ (-(((v.1.mult : ℝ) / 2 : ℂ) * s)) *
          Complex.Gamma (((v.1.mult : ℝ) / 2 : ℂ) * s)) =
        (2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) *
          (∏ v : {v : IP K // v.IsComplex}, ((v.1 x : ℂ) ^ v.1.mult) ^ (-s)) *
          Complex.Gammaℂ s ^ nrComplexPlaces K := by
      have h2pow : ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ) = ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ := by
        rw [_root_.zpow_neg, _root_.zpow_natCast, Complex.ofReal_ofNat]
      have l : (∏ _v : {v : IP K // v.IsComplex}, ((2 : ℂ)⁻¹ * Complex.Gammaℂ s)) =
          ((2 : ℂ)⁻¹ * Complex.Gammaℂ s) ^ nrComplexPlaces K := by simp [nrComplexPlaces]
      rw [show (2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) *
            (∏ v : {v : IP K // v.IsComplex}, ((v.1 x : ℂ) ^ v.1.mult) ^ (-s)) *
            Complex.Gammaℂ s ^ nrComplexPlaces K =
          (∏ v : {v : IP K // v.IsComplex}, ((v.1 x : ℂ) ^ v.1.mult) ^ (-s)) *
            (((2 : ℂ)⁻¹ * Complex.Gammaℂ s) ^ nrComplexPlaces K) by
        rw [aQ, inv_pow, ← h2pow]; ring]
      rw [← l, ← F8]
      refine F6 rfl λ v _ ↦ ?_
      rw [IsComplex.mult_eq_two v.2, Nat.cast_ofNat, Complex.ofReal_ofNat, bl (aH : (2 : ℂ) ≠ 0),
        ad, Complex.Gammaℂ,
        show (π : ℂ) * 2 = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        ← Q9, P0 (by positivity) (ak _),
        Q9, show ((2 * π : ℝ) : ℂ) = 2 * (π : ℂ) by push_cast; rfl]
      ring
    rw [hReal, hComp]
    have h3 : (∏ v : {v : IP K // v.IsReal}, ((v.1 x : ℂ) ^ v.1.mult) ^ (-s)) *
        (∏ v : {v : IP K // v.IsComplex}, ((v.1 x : ℂ) ^ v.1.mult) ^ (-s)) =
        (((|Algebra.norm ℚ x| : ℚ) : ℝ) : ℂ) ^ (-s) := by
      rw [← InfinitePlace.prod_eq_prod_mul_prod (f := λ v : IP K ↦ ((v x : ℂ) ^ v.mult) ^ (-s))]
      have h1 (v : IP K) : ((v x : ℂ) ^ v.mult) ^ (-s) = cexp (-s * Real.log (v x ^ v.mult)) := by
        rw [← Q9, K7 (K3.2 (ag _ (d v).ne')),
          ← Complex.ofReal_log (bu (d v).le _), Z9]
      simp_rw [h1, ← Complex.exp_sum, ← F4]
      have hlog : (∑ v : IP K, ((Real.log (v x ^ v.mult) : ℝ) : ℂ)) =
          ((Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) : ℝ) : ℂ) := by
        rw [← P5, ← Real.log_prod (λ v _ ↦ ag _ (d v).ne'),
          InfinitePlace.prod_eq_abs_norm]
      rw [hlog, K7 (K3.2 (by
        exact_mod_cast (abs_pos.2 ((Algebra.norm_eq_zero_iff (R := ℚ) (S := K)).not.2 hx)).ne')),
        ← Complex.ofReal_log (by exact_mod_cast af (Algebra.norm ℚ x)), Z9]
    linear_combination (2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) *
      (Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) * h3
  have hshift : ∀ p : ℝ × (Fin (Units.rank K) → ℝ),
      F (p.1 + cI, p.2) = (a4 K I : ℂ) ^ s * G (a3 K p) := λ ⟨τ, u⟩ ↦ by
    dsimp only [F, G, Ξ]
    have hlog_eq : Real.log (rexp (τ + cI)) - Real.log (a4 K I) = τ := by
      rw [R5]; dsimp only [cI]; ring
    rw [hlog_eq]
    have u1 : (rexp (τ + cI) : ℂ) ^ s = (a4 K I : ℂ) ^ s * cexp (s * τ) := by
      rw [K7 (K3.2 (J8 _).ne'),
        ← Complex.ofReal_log (J8 _).le, R5,
        K7 (K3.2 (f3 K I).ne'),
        ← Complex.ofReal_log (f3 K I).le, ← L7]
      congr 1; dsimp only [cI]; push_cast; ring
    have h5 : (∏ v : IP K,
        (cexp (-(π * (v.mult : ℝ) * (v x) ^ 2 : ℝ) * rexp (a3 K (τ, u) v)) *
          cexp (((v.mult : ℝ) / 2 : ℂ) * s * a3 K (τ, u) v))) =
        cexp (-π * ∑ v : IP K, (v.mult : ℝ) * rexp (a3 K (τ, u) v) * (v x) ^ 2) *
          cexp (s * τ) := by
      rw [F8, ← Complex.exp_sum, ← Complex.exp_sum]
      congr 1
      · congr 1; rw [P5, F4]
        exact E1 rfl λ v _ ↦ by push_cast; ring
      · congr 1
        have hsum : (∑ v : IP K, ((v.mult : ℝ) * a3 K (τ, u) v : ℝ)) = 2 * τ := g8 K (τ, u)
        have u2 := Z4 (λ r : ℝ ↦ (r : ℂ)) hsum
        simp only [P5, L4, Complex.ofReal_natCast, Complex.ofReal_ofNat] at u2
        calc ∑ v : IP K, ((v.mult : ℝ) / 2 : ℂ) * s * (a3 K (τ, u) v : ℂ)
            = (s / 2) * ∑ v : IP K, (v.mult : ℂ) * (a3 K (τ, u) v : ℂ) := by
              rw [F4]; exact E1 rfl λ v _ ↦ by push_cast; ring
          _ = (s / 2) * (2 * τ) := by rw [u2]
          _ = s * τ := by ring
    rw [u1, h5]; ring
  let tr : ℝ × (Fin (Units.rank K) → ℝ) ≃ᵐ ℝ × (Fin (Units.rank K) → ℝ) :=
    (MeasurableEquiv.addRight cI).prodCongr (MeasurableEquiv.refl _)
  have htr : MeasurePreserving tr volume volume :=
    (measurePreserving_add_right volume cI).prod (MeasurePreserving.id volume)
  have h4 : Measurable (a3 K) := (a3 K).toContinuousLinearEquiv.continuous.measurable
  have j : Integrable G (Measure.map (a3 K) volume) := by
    rw [k4 K]; exact h2.1.smul_measure ENNReal.ofReal_ne_top
  have h0 : Integrable (λ p ↦ G (a3 K p)) :=
    (integrable_map_measure j.aestronglyMeasurable h4.aemeasurable).1 j
  have o (p : ℝ × (Fin (Units.rank K) → ℝ)) :
      F (tr p) = (a4 K I : ℂ) ^ s * G (a3 K p) := hshift p
  constructor
  · exact (htr.integrable_comp_emb tr.measurableEmbedding).1 (by
      change Integrable (λ p ↦ F (tr p))
      simp_rw [o]; exact h0.const_mul _)
  · rw [← htr.integral_comp tr.measurableEmbedding]
    simp_rw [o]; rw [H6]
    have hmap : ∫ p, G (a3 K p) = ∫ w, G w ∂(Measure.map (a3 K) volume) :=
      (integral_map h4.aemeasurable j.aestronglyMeasurable).symm
    rw [hmap, k4 K, integral_smul_measure, ENNReal.toReal_ofReal (aB.2 (o3 K).le),
      T7, z0]
    have n : (0 : ℝ) < |(NumberField.discr K : ℝ)| := abs_pos.2 (U3.2 (I5 K))
    have hDabs : ((NumberField.discr K).natAbs : ℝ) = |(NumberField.discr K : ℝ)| := by
      have h1 : ((NumberField.discr K).natAbs : ℤ) = |NumberField.discr K| := Int.natCast_natAbs _
      simpa only [Int.cast_natCast, Int.cast_abs] using Z4 (λ z : ℤ ↦ (z : ℝ)) h1
    have e : (0 : ℝ) < FractionalIdeal.absNorm I.1 := by
      have : (0 : ℚ) < FractionalIdeal.absNorm I.1 :=
        lt_of_le_of_ne (M6 I.1) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.2 I.ne_zero))
      exact_mod_cast this
    have h : (0 : ℝ) < ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
      exact_mod_cast abs_pos.2 ((Algebra.norm_eq_zero_iff (R := ℚ) (S := K)).not.2 hx)
    have hpow : (a4 K I : ℂ) ^ s * (((|Algebra.norm ℚ x| : ℚ) : ℝ) : ℂ) ^ (-s) =
        (((FractionalIdeal.absNorm I.1 : ℝ) / ((|Algebra.norm ℚ x| : ℚ) : ℝ) : ℝ) : ℂ) ^ s *
          cexp (s * (Real.log (NumberField.discr K).natAbs / 2 : ℝ)) := by
      unfold a4
      rw [L4, P0 e.le (X3 _),
        K7 (K3.2 (P7.2 n).ne'),
        ← Complex.ofReal_log (P7.2 n).le, W2 n.le, ← hDabs,
        K7 (K3.2 e.ne'),
        K7 (K3.2 h.ne'),
        K7 (K3.2 (aY e h).ne'),
        ← Complex.ofReal_log e.le, ← Complex.ofReal_log h.le,
        ← Complex.ofReal_log (aY e h).le, W8 e.ne' h.ne']
      rw [mul_assoc, ← L7, ← L7, ← L7]
      congr 1; push_cast; ring
    unfold Γ
    rw [R0, ← P6]
    linear_combination ((c5 K : ℂ)⁻¹ * ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ) *
      (Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K)) * hpow

lemma m7 {r : ℕ} (f : ℝ × (Fin r → ℝ) → ℂ) (hf : Integrable f) :
    ∫ p, f p = ∑' k : Fin r → ℤ, ∫ p in (Set.univ : Set ℝ) ×ˢ Φ r,
      f (p.1, p.2 + λ j ↦ (k j : ℝ)) := by
  let d (k : Fin r → ℤ) : ℝ × (Fin r → ℝ) ≃ᵐ ℝ × (Fin r → ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight (λ j ↦ (k j : ℝ)))
  have n (k : Fin r → ℤ) : MeasurePreserving (d k) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (λ j ↦ (k j : ℝ)))
  let S (k : Fin r → ℤ) : Set (ℝ × (Fin r → ℝ)) := d k '' ((Set.univ : Set ℝ) ×ˢ Φ r)
  have h (k : Fin r → ℤ) : MeasurableSet (S k) :=
    (d k).measurableEmbedding.measurableSet_image.2 (MeasurableSet.univ.prod (a5 r))
  have h0 : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]
    rintro ⟨τ, w⟩ ⟨⟨_, u₁⟩, ⟨_, o⟩, e₁⟩ ⟨⟨_, u₂⟩, ⟨_, v⟩, e₂⟩
    apply hne; funext j
    have h1 : u₁ j + (k₁ j : ℝ) = u₂ j + (k₂ j : ℝ) := congrFun (Z4 Prod.snd (e₁.trans e₂.symm)) j
    have l : ⌊u₁ j + (k₁ j : ℝ)⌋ = k₁ j := by
      rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.2 (o j (Set.mem_univ j)), bf]
    have u : ⌊u₂ j + (k₂ j : ℝ)⌋ = k₂ j := by
      rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.2 (v j (Set.mem_univ j)), bf]
    rw [← l, h1, u]
  have e : (⋃ k : Fin r → ℤ, S k) = Set.univ := by
    ext ⟨τ, w⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨λ j ↦ ⌊w j⌋, ⟨τ, λ j ↦ Int.fract (w j)⟩, ⟨trivial, λ j _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩, ?_⟩
    exact O3 rfl (funext λ j ↦ by change Int.fract (w j) + (⌊w j⌋ : ℝ) = w j; exact Int.fract_add_floor (w j))
  rw [← setIntegral_univ, ← e, MeasureTheory.integral_iUnion h h0 (by rw [e]; exact hf.integrableOn)]
  congr 1; funext k
  exact (n k).setIntegral_image_emb (d k).measurableEmbedding f ((Set.univ : Set ℝ) ×ˢ Φ r)

lemma j2 {r : ℕ} (f : ℝ × (Fin r → ℝ) → ENNReal) (e : Measurable f) :
    ∫⁻ p, f p = ∑' k : Fin r → ℤ, ∫⁻ p in (Set.univ : Set ℝ) ×ˢ Φ r,
      f (p.1, p.2 + λ j ↦ (k j : ℝ)) := by
  rw [Measure.volume_eq_prod, lintegral_prod f e.aemeasurable]
  have d (τ : ℝ) : ∫⁻ u : Fin r → ℝ, f (τ, u) =
      ∑' k : Fin r → ℤ, ∫⁻ u in Φ r, f (τ, u + λ j ↦ (k j : ℝ)) :=
    l8 (λ u ↦ f (τ, u))
  simp_rw [d]
  have h (k : Fin r → ℤ) : Measurable (λ τ : ℝ ↦ ∫⁻ u in Φ r, f (τ, u + λ j ↦ (k j : ℝ))) :=
    (e.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).lintegral_prod_right'
  rw [H8 λ k ↦ (h k).aemeasurable]
  congr 1; funext k
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  exact (lintegral_prod (λ p : ℝ × (Fin r → ℝ) ↦ f (p.1, p.2 + λ j ↦ (k j : ℝ)))
    (e.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).aemeasurable).symm

abbrev Θ (C : CG K) :=
  {𝔞 : Ideal (𝓞 K) // ∃ h : 𝔞 ≠ ⊥, ClassGroup.mk K (Units.mk0 (𝔞 : FI K) (by simpa using h)) = C}

instance instCountableIdealInClass (C : CG K) : Countable (Θ K C) := by
  have (n : ℕ) : Finite {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 = n} :=
    T1.2 (O6 n)
  exact Function.Injective.countable (f := λ 𝔞 : Θ K C ↦
    (⟨Ideal.absNorm 𝔞.1, ⟨𝔞.1, rfl⟩⟩ : Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n}))
    λ _ _ h ↦ K2 (Z4 (λ x : Σ n : ℕ, {I : Ideal (𝓞 K) // Ideal.absNorm I = n} ↦ x.2.1) h)

lemma q1 (C : CG K) (𝔞 : Θ K C) :
    ∃ x₀ : Kˣ, spanSingleton (𝓞 K)⁰ x₀.1 = (𝔞.1 : FI K) * (Ψ K C).1 := by
  rcases 𝔞.2 with ⟨e, d⟩
  let u𝔞 : (FI K)ˣ := Units.mk0 (𝔞.1 : FI K) (by simpa using e)
  have h : ClassGroup.mk K (1 : (FI K)ˣ) = ClassGroup.mk K (u𝔞 * Ψ K C) := by
    rw [bG, map_mul, d, d2, mul_inv_cancel]
  obtain ⟨α, hα⟩ := (k8 K).1 h
  exact ⟨α, by simpa [toPrincipalIdeal, u𝔞] using Z4 Units.val hα⟩

def a0 (C : CG K) (𝔞 : Θ K C) : Kˣ :=
  (q1 K C 𝔞).choose

lemma g4 (C : CG K) (𝔞 : Θ K C) :
    spanSingleton (𝓞 K)⁰ (a0 K C 𝔞).1 =
      (𝔞.1 : FI K) * (Ψ K C).1 :=
  (q1 K C 𝔞).choose_spec

lemma B9 (C : CG K) (𝔞 : Θ K C) :
    (a0 K C 𝔞).1 ∈ (Ψ K C).1 := by
  have d : spanSingleton (𝓞 K)⁰ (a0 K C 𝔞).1 ≤ (Ψ K C).1 := by
    rw [g4]
    have e : (𝔞.1 : FI K) * (Ψ K C).1 ≤ 1 * (Ψ K C).1 := by
      rw [← FractionalIdeal.coe_le_coe, FractionalIdeal.coe_mul, FractionalIdeal.coe_mul]
      exact Submodule.mul_le.2 λ a ha c hc ↦ Submodule.mul_mem_mul (FractionalIdeal.coeIdeal_le_one ha) hc
    exact e.trans (by rw [ad])
  exact d (M4 _ _)

lemma t1 (C : CG K) (𝔞 : Θ K C) :
    (FractionalIdeal.absNorm (Ψ K C).1 : ℝ) / ((|Algebra.norm ℚ (a0 K C 𝔞).1| : ℚ) : ℝ) =
      (Ideal.absNorm 𝔞.1 : ℝ)⁻¹ := by
  have h : |(Algebra.norm ℚ (a0 K C 𝔞).1)| =
      (Ideal.absNorm 𝔞.1 : ℚ) * FractionalIdeal.absNorm (Ψ K C).1 := by
    rw [← FractionalIdeal.absNorm_span_singleton (𝓞 K) (a0 K C 𝔞).1, g4, map_mul,
      FractionalIdeal.coeIdeal_absNorm]
  have d : (FractionalIdeal.absNorm (Ψ K C).1 : ℝ) ≠ 0 := by
    exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.2 (Ψ K C).ne_zero
  have hN𝔞 : (Ideal.absNorm 𝔞.1 : ℝ) ≠ 0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 𝔞.2.1
  have e : ((|Algebra.norm ℚ (a0 K C 𝔞).1| : ℚ) : ℝ) =
      (Ideal.absNorm 𝔞.1 : ℝ) * (FractionalIdeal.absNorm (Ψ K C).1 : ℝ) := by exact_mod_cast h
  rw [e]; field_simp [d, hN𝔞]

def f5 (ζ : Units.torsion K) (k : Fin (Units.rank K) → ℤ) : (𝓞 K)ˣ :=
  ζ.1 * ∏ j, (Units.fundSystem K j) ^ (k j)

def k9 (C : CG K) :
    Θ K C × (Units.torsion K × (Fin (Units.rank K) → ℤ)) ≃
      {x : (Ψ K C).1 // x.1 ≠ 0} := by
  let I := Ψ K C
  let toI : Θ K C × (Units.torsion K × (Fin (Units.rank K) → ℤ)) →
      {x : I.1 // x.1 ≠ 0} :=
    λ ⟨𝔞, ζ, k⟩ ↦
      ⟨⟨algebraMap (𝓞 K) K (f5 K ζ k : 𝓞 K) * (a0 K C 𝔞).1,
        I.1.coeToSubmodule.smul_mem (f5 K ζ k : 𝓞 K) (B9 K C 𝔞)⟩,
        ae ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (Units.ne_zero _))
          (a0 K C 𝔞).ne_zero⟩
  refine Equiv.ofBijective toI ⟨?_, ?_⟩
  · rintro ⟨𝔞₁, ζ₁, k₁⟩ ⟨𝔞₂, ζ₂, k₂⟩ heq
    have h0 : algebraMap (𝓞 K) K (f5 K ζ₁ k₁ : 𝓞 K) * (a0 K C 𝔞₁).1 =
        algebraMap (𝓞 K) K (f5 K ζ₂ k₂ : 𝓞 K) * (a0 K C 𝔞₂).1 :=
      Z4 (λ z : {x : I.1 // x.1 ≠ 0} ↦ z.1.1) heq
    have r (u : (𝓞 K)ˣ) (y : K) :
        spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (u : 𝓞 K) * y) =
        spanSingleton (𝓞 K)⁰ y := by
      rw [← FractionalIdeal.spanSingleton_mul_spanSingleton]
      have h1 : spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1 := by
        apply FractionalIdeal.coeToSubmodule_injective
        change ((spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (u : 𝓞 K)) : FI K) : Submodule (𝓞 K) K) =
          ((1 : FI K) : Submodule (𝓞 K) K)
        rw [FractionalIdeal.coe_spanSingleton, FractionalIdeal.coe_one, Submodule.one_eq_range]
        ext z; simp only [Submodule.mem_span_singleton, LinearMap.mem_range, Algebra.linearMap_apply]
        constructor
        · rintro ⟨c, rfl⟩; exact ⟨c * u, by rw [Algebra.smul_def, map_mul]⟩
        · rintro ⟨c, rfl⟩; exact ⟨c * (u⁻¹ : (𝓞 K)ˣ), by
            rw [Algebra.smul_def, map_mul, mul_assoc, ← map_mul, Units.inv_mul, bG, av]⟩
      rw [h1, ad]
    have h𝔞_eq : 𝔞₁ = 𝔞₂ := by
      apply K2
      have z0 : (𝔞₁.1 : FI K) * I.1 = (𝔞₂.1 : FI K) * I.1 := by
        rw [← g4 K C 𝔞₁, ← g4 K C 𝔞₂, ← r (f5 K ζ₁ k₁), h0, r]
      have hcoe : (𝔞₁.1 : FI K) = (𝔞₂.1 : FI K) := by
        simpa [mul_assoc, ← Units.val_mul] using Z4 (· * (I⁻¹).1) z0
      exact FractionalIdeal.coeIdeal_injective hcoe
    subst h𝔞_eq
    have e : f5 K ζ₁ k₁ = f5 K ζ₂ k₂ :=
      Units.ext (IsFractionRing.injective (𝓞 K) K (mul_right_cancel₀ (a0 K C 𝔞₁).ne_zero h0))
    have h2 := (NumberField.Units.exist_unique_eq_mul_prod K (f5 K ζ₁ k₁)).unique
      (y₁ := (ζ₁, k₁)) (y₂ := (ζ₂, k₂)) rfl e
    exact O3 rfl h2
  · rintro ⟨⟨x, hxI⟩, d⟩
    have hle : spanSingleton (𝓞 K)⁰ x * (I⁻¹).1 ≤ 1 := by
      have hsp : spanSingleton (𝓞 K)⁰ x ≤ I.1 :=
        FractionalIdeal.spanSingleton_le_iff_mem.2 hxI
      have hm : spanSingleton (𝓞 K)⁰ x * (I⁻¹).1 ≤ I.1 * (I⁻¹).1 := by
        rw [← FractionalIdeal.coe_le_coe, FractionalIdeal.coe_mul, FractionalIdeal.coe_mul]
        exact Submodule.mul_le.2 λ a ha c w ↦ Submodule.mul_mem_mul (hsp ha) w
      exact hm.trans (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    obtain ⟨𝔞0, h𝔞0⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hle
    have h𝔞0_ne : 𝔞0 ≠ ⊥ := by
      intro h5; rw [h5, FractionalIdeal.coeIdeal_bot] at h𝔞0
      exact ae (by simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using d) I⁻¹.ne_zero h𝔞0.symm
    have h4 : ClassGroup.mk K (Units.mk0 (𝔞0 : FI K) (by simpa using h𝔞0_ne)) = C := by
      have e : Units.mk0 (𝔞0 : FI K) (by simpa using h𝔞0_ne) =
          toPrincipalIdeal (𝓞 K) K (Units.mk0 x d) * I⁻¹ :=
        Units.ext (by simpa [toPrincipalIdeal, Units.val_mul] using h𝔞0)
      rw [e, map_mul, map_inv, d2, inv_inv]
      have hpr : ClassGroup.mk K (toPrincipalIdeal (𝓞 K) K (Units.mk0 x d)) = 1 := by
        rw [ClassGroup.mk_eq_one_iff]
        exact ⟨x, by rw [show (toPrincipalIdeal (𝓞 K) K (Units.mk0 x d)).1 =
          spanSingleton (𝓞 K)⁰ x by simp [toPrincipalIdeal], FractionalIdeal.coe_spanSingleton]⟩
      rw [hpr, ad]
    let 𝔞 : Θ K C := ⟨𝔞0, h𝔞0_ne, h4⟩
    have n : spanSingleton (𝓞 K)⁰ x = spanSingleton (𝓞 K)⁰ (a0 K C 𝔞).1 := by
      rw [g4, show (𝔞.1 : FI K) = spanSingleton (𝓞 K)⁰ x * (I⁻¹).1 from h𝔞0,
        mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, av]
    have j : x * (a0 K C 𝔞).1⁻¹ ∈ (1 : FI K) := by
      have o : x ∈ spanSingleton (𝓞 K)⁰ (a0 K C 𝔞).1 := by
        rw [← n]; exact M4 _ _
      rcases (FractionalIdeal.mem_spanSingleton (𝓞 K)⁰).1 o with ⟨c, w⟩
      rw [← w, Algebra.smul_def, mul_assoc, aV (a0 K C 𝔞).ne_zero, av]
      exact (FractionalIdeal.mem_one_iff (𝓞 K)⁰).2 ⟨c, rfl⟩
    have l : (a0 K C 𝔞).1 * x⁻¹ ∈ (1 : FI K) := by
      have o : (a0 K C 𝔞).1 ∈ spanSingleton (𝓞 K)⁰ x := by
        rw [n]; exact M4 _ _
      rcases (FractionalIdeal.mem_spanSingleton (𝓞 K)⁰).1 o with ⟨c, w⟩
      rw [← w, Algebra.smul_def, mul_assoc, aV d, av]
      exact (FractionalIdeal.mem_one_iff (𝓞 K)⁰).2 ⟨c, rfl⟩
    rw [FractionalIdeal.mem_one_iff] at j l
    rcases j with ⟨u1, h3⟩; rcases l with ⟨u2, hu2⟩
    have v : u1 * u2 = 1 := IsFractionRing.injective (𝓞 K) K (by
      rw [map_mul, bG, h3, hu2]; field_simp [d, (a0 K C 𝔞).ne_zero])
    let u : (𝓞 K)ˣ := ⟨u1, u2, v, by rw [Z9]; exact v⟩
    obtain ⟨⟨ζ, k⟩, huk, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
    refine ⟨⟨𝔞, ζ, k⟩, K2 (K2 ?_)⟩
    change algebraMap (𝓞 K) K (f5 K ζ k : 𝓞 K) * (a0 K C 𝔞).1 = x
    have : f5 K ζ k = u := huk.symm
    rw [this, show (u : 𝓞 K) = u1 from rfl, h3, mul_assoc, aG (a0 K C 𝔞).ne_zero, av]

lemma y2 (C : CG K) (t : ℝ) (u : Fin (Units.rank K) → ℝ)
    (𝔞 : Θ K C) (ζ : Units.torsion K) (k : Fin (Units.rank K) → ℤ)
    (v : IP K) :
    Ξ K (Ψ K C) t u v * v (k9 K C (𝔞, ζ, k)).1.1 ^ 2 =
      Ξ K (Ψ K C) t (u + λ j ↦ (k j : ℝ)) v * v (a0 K C 𝔞).1 ^ 2 := by
  have hvζ : v (algebraMap (𝓞 K) K (ζ.1 : 𝓞 K)) = 1 := (NumberField.Units.mem_torsion K).1 ζ.2 v
  have h : (k9 K C (𝔞, ζ, k)).1.1 =
      algebraMap (𝓞 K) K (ζ.1 : 𝓞 K) *
        (∏ j, algebraMap (𝓞 K) K ((Units.fundSystem K j : (𝓞 K)ˣ) : 𝓞 K) ^ (k j)) *
        (a0 K C 𝔞).1 := by
    change algebraMap (𝓞 K) K ((ζ.1 * ∏ j, Units.fundSystem K j ^ k j : (𝓞 K)ˣ) : 𝓞 K) *
      (a0 K C 𝔞).1 = _
    rw [Units.val_mul, map_mul, show ((∏ j, Units.fundSystem K j ^ k j : (𝓞 K)ˣ) : 𝓞 K) =
      ∏ j, ((Units.fundSystem K j ^ k j : (𝓞 K)ˣ) : 𝓞 K) from bj (Units.coeHom (𝓞 K)) _ _, bj]
    congr 2; exact F6 rfl λ j _ ↦ by
      let φ : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
      have o : algebraMap (𝓞 K) K (((Units.fundSystem K j ^ k j : (𝓞 K)ˣ) : 𝓞 K)) =
          ((φ (Units.fundSystem K j ^ k j) : Kˣ) : K) := rfl
      rw [o, map_zpow, Units.val_zpow_eq_zpow_val]; rfl
  rw [h, map_mul, map_mul, hvζ, ad, aQ, bj, ← F9]
  have d : (∏ j, v (algebraMap (𝓞 K) K ((Units.fundSystem K j : (𝓞 K)ˣ) : 𝓞 K) ^ k j) ^ 2) =
      rexp (∑ j, (k j : ℝ) * (2 * Real.log (v (Units.fundSystem K j)))) := by
    rw [U4]; refine F6 rfl λ j _ ↦ ?_
    have e : 0 < v (Units.fundSystem K j) := NumberField.Units.pos_at_place _ v
    have n : v (algebraMap (𝓞 K) K ((Units.fundSystem K j : (𝓞 K)ˣ) : 𝓞 K) ^ k j) =
        (v (Units.fundSystem K j)) ^ k j :=
      map_zpow₀ v (algebraMap (𝓞 K) K ((Units.fundSystem K j : (𝓞 K)ˣ) : 𝓞 K)) (k j)
    rw [n, ← Real.rpow_intCast, ← Real.rpow_natCast, ← W1 e.le, Real.rpow_def_of_pos e]
    congr 1; push_cast; ring
  rw [d, ← mul_assoc]; congr 1
  unfold Ξ
  have l (a : ℝ) (w : Fin (Units.rank K) → ℝ) :
      a3 K (a, w) v = 2 / (finrank ℚ K : ℝ) * a +
        ∑ j, w j * (2 * Real.log (v (Units.fundSystem K j))) := rfl
  rw [l, l, ← N7]; congr 1
  simp only [Pi.add_apply, add_mul, F2]; ring

def e0 (C : CG K) (t : ℝ) (u : Fin (Units.rank K) → ℝ)
    (𝔞 : Θ K C) (k : Fin (Units.rank K) → ℤ) : ℝ :=
  rexp (-π * ∑ v : IP K, (v.mult : ℝ) *
    Ξ K (Ψ K C) t (u + λ j ↦ (k j : ℝ)) v * v (a0 K C 𝔞).1 ^ 2)

lemma c7 (C : CG K) (t : ℝ) (u : Fin (Units.rank K) → ℝ) :
    Summable (λ p : Θ K C × (Fin (Units.rank K) → ℤ) ↦ e0 K C t u p.1 p.2) ∧
    Ω K (Ψ K C) (Ξ K (Ψ K C) t u) - 1 =
      (Units.torsionOrder K : ℝ) *
        ∑' p : Θ K C × (Fin (Units.rank K) → ℤ), e0 K C t u p.1 p.2 := by
  let I := Ψ K C
  have l : Summable (λ x : I.1 ↦ rexp (-π * ∑ v : IP K,
      (v.mult : ℝ) * Ξ K I t u v * v x.1 ^ 2)) :=
    (b3 K I (Ξ K I t u) (k7 K I t u)).1
  let w : I.1 := ⟨0, I.1.zero_mem⟩
  have r : Ω K I (Ξ K I t u) - 1 =
      ∑' x : {x : I.1 // x.1 ≠ 0}, rexp (-π * ∑ v : IP K,
        (v.mult : ℝ) * Ξ K I t u v * v x.1.1 ^ 2) := by
    have h0 : rexp (-π * ∑ v : IP K, (v.mult : ℝ) * Ξ K I t u v * v w.1 ^ 2) = 1 := by simp [w]
    have e := l.tsum_eq_add_tsum_ite w
    rw [h0] at e
    have h2 : (∑' x : I.1, if x = w then (0 : ℝ) else
        rexp (-π * ∑ v : IP K, (v.mult : ℝ) * Ξ K I t u v * v x.1 ^ 2)) =
        ∑' x : {x : I.1 // x.1 ≠ 0}, rexp (-π * ∑ v : IP K,
          (v.mult : ℝ) * Ξ K I t u v * v x.1.1 ^ 2) := by
      rw [← tsum_subtype_eq_of_support_subset (s := {x : I.1 | x.1 ≠ 0}) (by
        intro x hx; simp only [Function.mem_support, R3] at hx ⊢
        intro h0; exact hx (aE (K2 h0)))]
      congr 1; funext x; exact ai (λ h ↦ x.2 (Z4 Subtype.val h))
    rw [h2] at e
    exact sub_eq_of_eq_add' e
  let eO := k9 K C
  have h1 (p : Θ K C × (Units.torsion K × (Fin (Units.rank K) → ℤ))) :
      rexp (-π * ∑ v : IP K, (v.mult : ℝ) * Ξ K I t u v * v (eO p).1.1 ^ 2) =
      e0 K C t u p.1 p.2.2 := by
    unfold e0; congr 1; congr 1
    exact E1 rfl λ v _ ↦ by rw [mul_assoc, y2, mul_assoc]
  have d : Summable (λ p : Θ K C × (Units.torsion K × (Fin (Units.rank K) → ℤ)) ↦
      e0 K C t u p.1 p.2.2) :=
    (eO.summable_iff.2 (l.subtype _)).congr h1
  have o : Summable (λ p : Θ K C × (Fin (Units.rank K) → ℤ) ↦ e0 K C t u p.1 p.2) :=
    d.comp_injective
      (i := λ p : Θ K C × (Fin (Units.rank K) → ℤ) ↦
        (p.1, (⟨1, Submonoid.one_mem _⟩ : Units.torsion K), p.2))
      (λ ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl)
  refine ⟨o, ?_⟩
  rw [r, ← eO.tsum_eq]
  simp_rw [h1]
  let n : Θ K C × (Units.torsion K × (Fin (Units.rank K) → ℤ)) ≃
      Units.torsion K × (Θ K C × (Fin (Units.rank K) → ℤ)) :=
    { toFun := λ ⟨𝔞, ζ, k⟩ ↦ (ζ, 𝔞, k), invFun := λ ⟨ζ, 𝔞, k⟩ ↦ (𝔞, ζ, k)
      left_inv := λ _ ↦ rfl, right_inv := λ _ ↦ rfl }
  have j : Summable (λ q : Units.torsion K × (Θ K C × (Fin (Units.rank K) → ℤ)) ↦
      e0 K C t u q.2.1 q.2.2) := n.symm.summable_iff.2 d
  let : Fintype (Units.torsion K) := Fintype.ofFinite _
  rw [← n.symm.tsum_eq]
  change (∑' q : Units.torsion K × (Θ K C × (Fin (Units.rank K) → ℤ)),
      e0 K C t u q.2.1 q.2.2) = _
  rw [j.tsum_prod, aW]; dsimp only
  rw [E9, G5, ax, ← L6]; rfl

lemma h6 (C : CG K) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (λ t : ℝ ↦ (t : ℂ) ^ (s - 1) * ((υ K (Ψ K C) t - 1 : ℝ) : ℂ)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((υ K (Ψ K C) t - 1 : ℝ) : ℂ)) =
      (Units.torsionOrder K : ℂ) * (c5 K : ℂ)⁻¹ *
        ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ) * Γ K s *
        ∑' 𝔞 : Θ K C, (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s ∧
    Summable (λ 𝔞 : Θ K C ↦ ‖(((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s‖) := by
  let I := Ψ K C
  let r := Units.rank K
  have o (C' : CG K) (t : ℝ) (ht : 0 < t) :
      υ K (Ψ K C') t - 1 = ∫ u in Φ r, (Ω K (Ψ K C') (Ξ K (Ψ K C') t u) - 1) := by
    unfold υ
    rw [integral_sub (a8 (b4 K _ ht).continuousOn)
      (a8 J2),
      setIntegral_const, Measure.real, c6, ENNReal.toReal_one, one_smul]
  have n (C' : CG K) (t : ℝ) (ht : 0 < t) : 0 ≤ υ K (Ψ K C') t - 1 := by
    rw [o C' t ht]; exact setIntegral_nonneg (a5 r) λ u _ ↦ by
      rw [(c7 K C' t u).2]
      exact Z7 (K0 _) (bi λ _ ↦ (J8 _).le)
  have hmc_re : MellinConvergent (λ t ↦ e3 K t - d7 K) (s.re : ℂ) :=
    ((c2 K).hasMellin (s := (s.re : ℂ)) (by simpa [c2] using hs)).1
  have u2 : IntegrableOn (λ t : ℝ ↦ (t : ℂ) ^ (s - 1) * ((υ K I t - 1 : ℝ) : ℂ)) (Set.Ioi 0) := by
    have hmeas : AEStronglyMeasurable (λ t : ℝ ↦ (t : ℂ) ^ (s - 1) * ((υ K I t - 1 : ℝ) : ℂ))
        (volume.restrict (Set.Ioi 0)) :=
      (ContinuousOn.mul (λ t ht ↦
        (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (Set.mem_Ioi.1 ht).ne')).continuousWithinAt)
        (Complex.continuous_ofReal.comp_continuousOn ((f8 K I).sub J2))).aestronglyMeasurable
        J5
    refine (hmc_re.const_mul ((b5 K)⁻¹ : ℂ)).mono hmeas
      ((ae_restrict_iff' J5).2 (Filter.Eventually.of_forall λ t ht ↦ ?_))
    have ht' : 0 < t := ht
    have u1 : υ K I t - 1 ≤ ∑ C' : CG K, (υ K (Ψ K C') t - 1) :=
      Finset.single_le_sum (f := λ C' : CG K ↦ υ K (Ψ K C') t - 1)
        (λ C' _ ↦ n C' t ht') (L3 C)
    have hdiff : e3 K t - d7 K = ((b5 K * ∑ C' : CG K, (υ K (Ψ K C') t - 1) : ℝ) : ℂ) := by
      unfold e3 d7
      have hc : (Fintype.card (CG K) : ℝ) = ∑ _C' : CG K, (1 : ℝ) := by simp
      rw [← W4, ← mul_sub, hc, ← F3]
    dsimp only; rw [smul_eq_mul, hdiff, ac, ac, ac, bw,
      I4 ht', I4 ht',
      V5, V6, V5, N2, V6,
      L9, L9, L9,
      J9 (n C t ht'), J9 (i7 K).le,
      J9 (Z7 (i7 K).le (le_trans (n C t ht') u1)),
      ← mul_assoc, Z9 ((b5 K)⁻¹), mul_assoc, inv_mul_cancel_left₀ (i7 K).ne']
    exact Z2 u1 (O1 ht'.le _)
  let l (𝔞 : Θ K C) (p : ℝ × (Fin r → ℝ)) : ℂ :=
    (rexp p.1 : ℂ) ^ s * cexp (-π * ∑ v : IP K, (v.mult : ℝ) *
      Ξ K I (rexp p.1) p.2 v * (v (a0 K C 𝔞).1) ^ 2)
  have h5 (𝔞 : Θ K C) (p : ℝ × (Fin r → ℝ)) :
      ‖l 𝔞 p‖ = rexp p.1 ^ s.re * rexp (-π * ∑ v : IP K, (v.mult : ℝ) *
        Ξ K I (rexp p.1) p.2 v * (v (a0 K C 𝔞).1) ^ 2) := by
    dsimp only [l]
    rw [ac, I4 (J8 _),
      show -π * ((∑ v : IP K, (v.mult : ℝ) * Ξ K I (rexp p.1) p.2 v * (v (a0 K C 𝔞).1) ^ 2 : ℝ) : ℂ) =
        ((-π * ∑ v : IP K, (v.mult : ℝ) * Ξ K I (rexp p.1) p.2 v * (v (a0 K C 𝔞).1) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, L9, J9 (J8 _).le]
  have h0 (𝔞 : Θ K C) : Measurable (l 𝔞) := by
    refine Continuous.measurable (Continuous.mul ?_ ?_)
    · exact continuous_iff_continuousAt.2 λ p ↦
        ContinuousAt.comp (g := λ t : ℝ ↦ (t : ℂ) ^ s)
          (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (J8 p.1).ne'))
          (Real.continuous_exp.comp continuous_fst).continuousAt
    · refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
      refine continuous_finsetSum _ λ v _ ↦ (continuous_const.mul ?_).mul J3
      have hsc (p : ℝ × (Fin r → ℝ)) : Ξ K I (rexp p.1) p.2 v =
          rexp (a3 K (p.1 - Real.log (a4 K I), p.2) v) := by
        unfold Ξ; rw [R5]
      simp_rw [hsc]
      exact Real.continuous_exp.comp ((continuous_apply v).comp
        ((a3 K).toContinuousLinearEquiv.continuous.comp ((continuous_fst.sub J3).prodMk continuous_snd)))
  let h (p : Θ K C × (Fin r → ℤ)) (q : ℝ × (Fin r → ℝ)) : ℂ :=
    l p.1 (q.1, q.2 + λ j ↦ (p.2 j : ℝ))
  have d (p : Θ K C × (Fin r → ℤ)) : Measurable (h p) :=
    (h0 p.1).comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
  have e : (∑' p : Θ K C × (Fin r → ℤ),
      ∫⁻ q in (Set.univ : Set ℝ) ×ˢ Φ r, ‖h p q‖ₑ) ≠ ⊤ := by
    have w : (∫⁻ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * ((υ K I t - 1 : ℝ) : ℂ)‖ₑ) < ⊤ := u2.2
    have hcomp : (∫⁻ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * ((υ K I t - 1 : ℝ) : ℂ)‖ₑ) =
        ∫⁻ τ : ℝ, ENNReal.ofReal (rexp τ ^ s.re * (υ K I (rexp τ) - 1)) := by
      rw [← p9]
      congr 1; funext τ
      rw [← ofReal_norm, ac, I4 (J8 _),
        V5, V6, L9, J9 (n C _ (J8 _)),
        ← ENNReal.ofReal_mul (J8 _).le, ← mul_assoc,
        show rexp τ * rexp τ ^ (s.re - 1) = rexp τ ^ s.re by
          rw [show rexp τ * rexp τ ^ (s.re - 1) = rexp τ ^ (1 : ℝ) * rexp τ ^ (s.re - 1) by rw [S3],
            ← O8 (J8 _)]; congr 1; ring]
    have hstep1 (τ : ℝ) : ENNReal.ofReal (rexp τ ^ s.re * (υ K I (rexp τ) - 1)) =
        (Units.torsionOrder K : ENNReal) *
          ∫⁻ u in Φ r, ∑' p : Θ K C × (Fin r → ℤ), ‖h p (τ, u)‖ₑ := by
      have h1 : rexp τ ^ s.re * (υ K I (rexp τ) - 1) =
          ∫ u in Φ r, rexp τ ^ s.re * (Ω K I (Ξ K I (rexp τ) u) - 1) := by
        rw [H6, o C _ (J8 τ)]
      have hint_u : IntegrableOn (λ u : Fin r → ℝ ↦ rexp τ ^ s.re * (Ω K I (Ξ K I (rexp τ) u) - 1))
          (Φ r) :=
        ((a8 (b4 K I (J8 τ)).continuousOn).sub
          (a8 J2)).const_mul _
      have hm_u : Measurable (λ u : Fin r → ℝ ↦ ∑' p : Θ K C × (Fin r → ℤ), ‖h p (τ, u)‖ₑ) :=
        Measurable.tsum λ p ↦ (d p).enorm.comp (measurable_const.prodMk measurable_id)
      rw [h1, H9 hint_u (ae_of_all _ λ u ↦ Z7 (O1 (J8 _).le _) (by
        rw [(c7 K C (rexp τ) u).2]
        exact Z7 (K0 _) (bi λ _ ↦ (J8 _).le)))]
      rw [← lintegral_const_mul _ hm_u]
      refine setLIntegral_congr_fun (a5 r) λ u _ ↦ ?_
      have horb := c7 K C (rexp τ) u
      rw [horb.2, ← mul_assoc, Z9 (rexp τ ^ s.re), mul_assoc,
        ENNReal.ofReal_mul (K0 _), ENNReal.ofReal_natCast]
      congr 1
      rw [← aa,
        ENNReal.ofReal_tsum_of_nonneg (f := λ p : Θ K C × (Fin r → ℤ) ↦
          rexp τ ^ s.re * e0 K C (rexp τ) u p.1 p.2)
          (λ _ ↦ Z7 (O1 (J8 _).le _) (J8 _).le) (horb.1.mul_left _)]
      congr 1; funext p
      rw [← ofReal_norm]; congr 1
      exact (h5 p.1 (τ, u + λ j ↦ (p.2 j : ℝ))).symm
    have hton : (∫⁻ τ : ℝ, ENNReal.ofReal (rexp τ ^ s.re * (υ K I (rexp τ) - 1))) =
        (Units.torsionOrder K : ENNReal) *
          ∑' p : Θ K C × (Fin r → ℤ), ∫⁻ q in (Set.univ : Set ℝ) ×ˢ Φ r, ‖h p q‖ₑ := by
      simp_rw [hstep1]
      rw [lintegral_const_mul _ (Measurable.tsum λ p ↦ (d p).enorm).lintegral_prod_right']
      congr 1
      have hlin (τ : ℝ) : (∫⁻ u in Φ r, ∑' p : Θ K C × (Fin r → ℤ), ‖h p (τ, u)‖ₑ) =
          ∑' p : Θ K C × (Fin r → ℤ), ∫⁻ u in Φ r, ‖h p (τ, u)‖ₑ :=
        H8 λ p ↦ ((d p).enorm.comp (measurable_const.prodMk measurable_id)).aemeasurable
      simp_rw [hlin]
      rw [H8 λ p ↦ (d p).enorm.lintegral_prod_right'.aemeasurable]
      congr 1; funext p
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod _ (d p).enorm.aemeasurable]
    rw [hcomp, hton] at w
    intro htop; rw [htop, ENNReal.mul_top (L1.2 (Units.torsionOrder_pos K).ne')] at w
    exact lt_irrefl ⊤ w
  have z0 : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((υ K I t - 1 : ℝ) : ℂ)) =
      (Units.torsionOrder K : ℂ) * (c5 K : ℂ)⁻¹ *
        ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ) * Γ K s *
        ∑' 𝔞 : Θ K C, (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s := by
    have h1 : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((υ K I t - 1 : ℝ) : ℂ)) =
        ∫ τ : ℝ, (rexp τ : ℂ) ^ s * ((υ K I (rexp τ) - 1 : ℝ) : ℂ) := by
      rw [← j4 (λ t : ℝ ↦ (t : ℂ) ^ (s - 1) * ((υ K I t - 1 : ℝ) : ℂ))]
      congr 1; funext τ; rw [T7, ← mul_assoc]; congr 1
      have hpos : (rexp τ : ℂ) ≠ 0 := K3.2 (J8 _).ne'
      rw [show (rexp τ : ℂ) * (rexp τ : ℂ) ^ (s - 1) = (rexp τ : ℂ) ^ (1 : ℂ) * (rexp τ : ℂ) ^ (s - 1) by rw [Complex.cpow_one],
        ← Complex.cpow_add _ _ hpos, add_sub_cancel]
    have h2 : (∫ τ : ℝ, (rexp τ : ℂ) ^ s * ((υ K I (rexp τ) - 1 : ℝ) : ℂ)) =
        (Units.torsionOrder K : ℂ) *
          ∫ q in (Set.univ : Set ℝ) ×ˢ Φ r, ∑' p : Θ K C × (Fin r → ℤ), h p q := by
      have hpi : IntegrableOn (λ q : ℝ × (Fin r → ℝ) ↦ ∑' p : Θ K C × (Fin r → ℤ), h p q)
          ((Set.univ : Set ℝ) ×ˢ Φ r) := by
        refine ⟨(Measurable.tsum d).aestronglyMeasurable, aD ?_ (lt_top_iff_ne_top.2 e)⟩
        calc ∫⁻ q in (Set.univ : Set ℝ) ×ˢ Φ r, ‖∑' p, h p q‖ₑ
            ≤ ∫⁻ q in (Set.univ : Set ℝ) ×ˢ Φ r, ∑' p, ‖h p q‖ₑ :=
              lintegral_mono λ q ↦ enorm_tsum_le_tsum_enorm
          _ = ∑' p, ∫⁻ q in (Set.univ : Set ℝ) ×ˢ Φ r, ‖h p q‖ₑ :=
              H8 λ p ↦ (d p).enorm.aemeasurable
      have hpi' : Integrable (λ q : ℝ × (Fin r → ℝ) ↦ ∑' p : Θ K C × (Fin r → ℤ), h p q)
          (volume.prod (volume.restrict (Φ r))) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hpi
        exact hpi
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        integral_prod _ hpi', ← H6]
      congr 1; funext τ; rw [← H6]
      have havgC : (rexp τ : ℂ) ^ s * ((υ K I (rexp τ) - 1 : ℝ) : ℂ) =
          ∫ u in Φ r, (rexp τ : ℂ) ^ s * ((Ω K I (Ξ K I (rexp τ) u) - 1 : ℝ) : ℂ) := by
        rw [H6]; congr 1
        rw [o C _ (J8 τ)]
        exact (integral_ofReal (f := λ u : Fin r → ℝ ↦ Ω K I (Ξ K I (rexp τ) u) - 1)).symm
      rw [havgC]
      refine H7 (a5 r) λ u _ ↦ ?_
      rw [(c7 K C (rexp τ) u).2, L4, Complex.ofReal_natCast,
        ← mul_assoc, Z9 ((rexp τ : ℂ) ^ s), mul_assoc]
      congr 1
      rw [Complex.ofReal_tsum, ← aa]
      congr 1; funext p; dsimp only [h, l, e0]
      congr 1; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have h3 : (∫ q in (Set.univ : Set ℝ) ×ˢ Φ r, ∑' p : Θ K C × (Fin r → ℤ), h p q) =
        ∑' p : Θ K C × (Fin r → ℤ), ∫ q in (Set.univ : Set ℝ) ×ˢ Φ r, h p q :=
      MeasureTheory.integral_tsum (λ p ↦ (d p).aestronglyMeasurable) e
    have hsumm_p : Summable (λ p : Θ K C × (Fin r → ℤ) ↦
        ∫ q in (Set.univ : Set ℝ) ×ˢ Φ r, h p q) := by
      refine ((ENNReal.summable_toReal e).congr λ p ↦ ?_).of_norm_bounded
        λ p ↦ I1 _
      have hintp : IntegrableOn (λ q ↦ ‖h p q‖) ((Set.univ : Set ℝ) ×ˢ Φ r) :=
        ⟨(d p).norm.aestronglyMeasurable, by
          simp only [HasFiniteIntegral, enorm_norm]
          exact aD (ENNReal.le_tsum p) (lt_top_iff_ne_top.2 e)⟩
      rw [← ENNReal.toReal_ofReal (setIntegral_nonneg (MeasurableSet.univ.prod (a5 r)) λ _ _ ↦ Z5 _),
        H9 hintp (ae_of_all _ λ _ ↦ Z5 _)]
      congr 1; congr 1; funext q; exact (ofReal_norm _).symm
    rw [h1, h2, h3, hsumm_p.tsum_prod]
    have hinner (𝔞 : Θ K C) :
        (∑' k : Fin r → ℤ, ∫ q in (Set.univ : Set ℝ) ×ˢ Φ r, h (𝔞, k) q) =
        (c5 K : ℂ)⁻¹ * ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ) *
          (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s * Γ K s := by
      have hI := f4 K I (a0 K C 𝔞).1 (a0 K C 𝔞).ne_zero (zero_lt_one.trans hs)
      rw [← m7 (l 𝔞) hI.1, hI.2, R0, ← P6,
        t1 K C 𝔞]
    simp_rw [hinner]
    rw [show (λ 𝔞 : Θ K C ↦
          (c5 K : ℂ)⁻¹ * ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ) *
            (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s * Γ K s) =
        (λ 𝔞 : Θ K C ↦
          ((c5 K : ℂ)⁻¹ * ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ) * Γ K s) *
            (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s) by funext 𝔞; ring,
      aa]; ring
  have h4 : Summable (λ 𝔞 : Θ K C ↦ ‖(((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s‖) := by
    have hfin_a : (∑' 𝔞 : Θ K C, ∫⁻ p : ℝ × (Fin r → ℝ), ‖l 𝔞 p‖ₑ) ≠ ⊤ := by
      have heq : (∑' 𝔞 : Θ K C, ∫⁻ p : ℝ × (Fin r → ℝ), ‖l 𝔞 p‖ₑ) =
          ∑' p : Θ K C × (Fin r → ℤ), ∫⁻ q in (Set.univ : Set ℝ) ×ˢ Φ r, ‖h p q‖ₑ := by
        rw [ENNReal.tsum_prod']; congr 1; funext 𝔞
        exact j2 (λ p ↦ ‖l 𝔞 p‖ₑ) (h0 𝔞).enorm
      rw [heq]; exact e
    have hsumm_re : Summable (λ 𝔞 : Θ K C ↦ ∫ p : ℝ × (Fin r → ℝ), ‖l 𝔞 p‖) := by
      refine (ENNReal.summable_toReal hfin_a).congr λ 𝔞 ↦ ?_
      have hI : Integrable (λ p : ℝ × (Fin r → ℝ) ↦ ‖l 𝔞 p‖) :=
        (f4 K I (a0 K C 𝔞).1 (a0 K C 𝔞).ne_zero (zero_lt_one.trans hs)).1.norm
      have hle : (∫⁻ p : ℝ × (Fin r → ℝ), ‖l 𝔞 p‖ₑ) = ENNReal.ofReal (∫ p : ℝ × (Fin r → ℝ), ‖l 𝔞 p‖) := by
        rw [H9 hI (ae_of_all _ λ _ ↦ Z5 _)]
        congr 1; funext p; exact (ofReal_norm _).symm
      rw [hle, ENNReal.toReal_ofReal (integral_nonneg λ _ ↦ Z5 _)]
    have hne_c : (c5 K : ℂ)⁻¹ * ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ) * Γ K (s.re : ℂ) ≠ 0 :=
      ae (ae (br (K3.2 (o3 K).ne'))
        (zpow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)))
        (f0 K (by simpa using zero_lt_one.trans hs))
    have hval_re (𝔞 : Θ K C) : (∫ p : ℝ × (Fin r → ℝ), ‖l 𝔞 p‖) =
        ‖(c5 K : ℂ)⁻¹ * ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ) * Γ K (s.re : ℂ)‖ *
          ‖(((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s‖ := by
      have hI := f4 K I (a0 K C 𝔞).1 (a0 K C 𝔞).ne_zero (by simpa using zero_lt_one.trans hs : 0 < ((s.re : ℂ)).re)
      have hEq : (∫ p : ℝ × (Fin r → ℝ), ((‖l 𝔞 p‖ : ℝ) : ℂ)) =
          (c5 K : ℂ)⁻¹ * ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ) *
            (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ (s.re : ℂ) * Γ K (s.re : ℂ) := by
        rw [← t1 K C 𝔞, P6, ← R0, ← hI.2]
        congr 1; funext p; dsimp only
        rw [h5 𝔞 p, L4, Complex.ofReal_cpow (J8 _).le, Complex.ofReal_exp]
        congr 1; push_cast; ring
      have hEq' := Z4 norm hEq
      rw [show (∫ p : ℝ × (Fin r → ℝ), ((‖l 𝔞 p‖ : ℝ) : ℂ)) = ((∫ p : ℝ × (Fin r → ℝ), ‖l 𝔞 p‖ : ℝ) : ℂ) from
        integral_ofReal (f := λ p : ℝ × (Fin r → ℝ) ↦ ‖l 𝔞 p‖),
        L9, J9 (integral_nonneg λ _ ↦ Z5 _)] at hEq'
      rw [hEq']
      have hNp : (0 : ℝ) < (Ideal.absNorm 𝔞.1 : ℝ)⁻¹ :=
        bI.2 (O0.2 (J7 (Ideal.absNorm_eq_zero_iff.not.2 𝔞.2.1)))
      simp only [ac, I4 hNp, N2]; ring
    have hmul := (hsumm_re.congr hval_re).mul_left
      ‖(c5 K : ℂ)⁻¹ * ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ) * Γ K (s.re : ℂ)‖⁻¹
    exact hmul.congr λ 𝔞 ↦ by rw [← mul_assoc, aG (norm_ne_zero_iff.2 hne_c), ad]
  exact ⟨u2, z0, h4⟩

lemma w8 {s : ℂ} (v : 1 < s.re) :
    HasMellin (λ t ↦ e3 K t - d7 K) s (Γ K s * dedekindZeta K s) := by
  refine ⟨((c2 K).hasMellin (s := s) (by simpa [c2] using v)).1, ?_⟩
  have j : mellin (λ t ↦ e3 K t - d7 K) s =
      (b5 K : ℂ) * ∑ C : CG K,
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((υ K (Ψ K C) t - 1 : ℝ) : ℂ) := by
    unfold mellin
    have h3 (t : ℝ) : (t : ℂ) ^ (s - 1) • (e3 K t - d7 K) =
        (b5 K : ℂ) * ∑ C : CG K, (t : ℂ) ^ (s - 1) * ((υ K (Ψ K C) t - 1 : ℝ) : ℂ) := by
      unfold e3 d7
      have hc : (Fintype.card (CG K) : ℝ) = ∑ _C : CG K, (1 : ℝ) := by simp
      rw [smul_eq_mul, ← W4, ← mul_sub, hc, ← F3,
        L4, P5, ← mul_assoc, Z9 ((t : ℂ) ^ (s - 1)), mul_assoc,
        F4, F4]
    simp_rw [h3, H6]
    rw [integral_finsetSum _ λ C _ ↦ (h6 K C v).1]
  rw [j]
  have l : (b5 K : ℂ) * ((Units.torsionOrder K : ℂ) * (c5 K : ℂ)⁻¹ *
      ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ)) = 1 := by
    unfold b5
    rw [P6, L4, Q9, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      _root_.zpow_neg, _root_.zpow_natCast]
    have hL : (c5 K : ℂ) ≠ 0 := K3.2 (o3 K).ne'
    have hT : (Units.torsionOrder K : ℂ) ≠ 0 := L1.2 (Units.torsionOrder_pos K).ne'
    have w : (2 : ℂ) ^ nrComplexPlaces K ≠ 0 := ag _ aH
    field_simp [hL, hT, w]
  calc (b5 K : ℂ) * ∑ C : CG K,
          ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((υ K (Ψ K C) t - 1 : ℝ) : ℂ)
      = (b5 K : ℂ) * ((Units.torsionOrder K : ℂ) * (c5 K : ℂ)⁻¹ *
          ((2 : ℝ) ^ (-(nrComplexPlaces K : ℤ)) : ℂ)) * Γ K s *
          ∑ C : CG K, ∑' 𝔞 : Θ K C, (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s := by
        simp_rw [(h6 K _ v).2.1, ← F4]; ring
    _ = Γ K s * ∑ C : CG K, ∑' 𝔞 : Θ K C, (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s := by
        rw [l, ad]
    _ = Γ K s * dedekindZeta K s := by
        congr 1
        let u : (Σ C : CG K, Θ K C) ≃ {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} :=
          { toFun := λ ⟨_, 𝔞⟩ ↦ ⟨𝔞.1, 𝔞.2.1⟩
            invFun := λ ⟨𝔞, h⟩ ↦ ⟨ClassGroup.mk K (Units.mk0 (𝔞 : FI K) (by simpa using h)), ⟨𝔞, h, rfl⟩⟩
            left_inv := λ ⟨C, ⟨𝔞, h, hC⟩⟩ ↦ by subst hC; rfl
            right_inv := λ ⟨_, _⟩ ↦ rfl }
        have e : Summable (λ p : Σ C : CG K, Θ K C ↦
            ‖(((Ideal.absNorm p.2.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s‖) :=
          (summable_sigma_of_nonneg (λ _ ↦ Z5 _)).2
            ⟨λ C ↦ (h6 K C v).2.2, summable_of_hasFiniteSupport (Set.toFinite _)⟩
        have d : Summable (λ p : Σ C : CG K, Θ K C ↦
            (((Ideal.absNorm p.2.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s) := e.of_norm
        have o : Summable (λ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦
            (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s) := u.summable_iff.1 d
        have r : (∑ C : CG K, ∑' 𝔞 : Θ K C, (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s) =
            ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥}, (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s := by
          have h1 : (∑ C : CG K, ∑' 𝔞 : Θ K C, (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s) =
              ∑' C : CG K, ∑' 𝔞 : Θ K C, (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s :=
            (aW _).symm
          rw [h1, ← d.tsum_sigma]
          exact u.tsum_eq (λ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦ (((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s)
        rw [r, dedekindZeta, LSeries,
          ← (o.hasSum.tsum_fiberwise (λ 𝔞 ↦ Ideal.absNorm 𝔞.1)).tsum_eq]
        congr 1; funext n
        by_cases hn : n = 0
        · subst hn
          have : IsEmpty ↥((λ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦ Ideal.absNorm 𝔞.1) ⁻¹' {0}) :=
            ⟨λ ⟨⟨𝔞, h2⟩, h0⟩ ↦ h2 (T4.1 (M8.1 h0))⟩
          simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero hn]
          have : Finite {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 = n} :=
            T1.2 (O6 n)
          let eN : ↥((λ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦ Ideal.absNorm 𝔞.1) ⁻¹' {n}) ≃
              {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 = n} :=
            { toFun := λ ⟨⟨𝔞, _⟩, h⟩ ↦ ⟨𝔞, M8.1 h⟩
              invFun := λ ⟨𝔞, h⟩ ↦ ⟨⟨𝔞, λ hb ↦ hn (by rw [← h, hb, X2])⟩, M8.2 h⟩
              left_inv := λ _ ↦ rfl, right_inv := λ _ ↦ rfl }
          have : Finite ↥((λ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦ Ideal.absNorm 𝔞.1) ⁻¹' {n}) :=
            Finite.of_equiv _ eN.symm
          let : Fintype ↥((λ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦ Ideal.absNorm 𝔞.1) ⁻¹' {n}) :=
            Fintype.ofFinite _
          rw [aW, E1 rfl (λ 𝔞 _ ↦ show (((Ideal.absNorm 𝔞.1.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s = ((n : ℂ) ^ s)⁻¹ by
            have h𝔞 : Ideal.absNorm 𝔞.1.1 = n := M8.1 𝔞.2
            rw [h𝔞, R0, Complex.ofReal_natCast, Complex.inv_cpow_eq_ite, ai (by
              simp [Real.pi_ne_zero.symm])]),
            E9, G5, ax, ← L6,
            Nat.card_congr eN, Z8]

def a9 : EntireCompletion K := by
  let P := c2 K
  have h (s : ℂ) : P.symm.Λ₀ s = P.Λ₀ s := by
    simp only [WeakFEPair.Λ₀, WeakFEPair.f_modif, WeakFEPair.symm, P, c2, inv_one]
  refine ⟨λ s ↦ s * (s - 1) * P.Λ₀ s + P.f₀,
    ((differentiable_id.mul (differentiable_id.sub_const _)).mul P.differentiable_Λ₀).add_const _, ?_, ?_⟩
  · intro s
    have d : P.Λ₀ (1 - s) = P.Λ₀ s := by
      simpa only [show P.k = 1 from rfl, show P.ε = 1 from rfl, Complex.ofReal_one, one_smul, h]
        using P.functional_equation₀ s
    rw [d]; ring
  · intro s hs
    have hΛ : P.Λ s = Γ K s * dedekindZeta K s :=
      (P.hasMellin (s := s) (by simpa [P, c2] using hs)).2.symm.trans (w8 K hs).2
    have j : s ≠ 0 := I2 (zero_lt_one.trans hs)
    have l : 1 - s ≠ 0 := bb.2 (λ e ↦ by simp [← e] at hs)
    have d : P.Λ₀ s = Γ K s * dedekindZeta K s + (1 / s) * P.f₀ + (1 / (1 - s)) * P.f₀ := by
      simpa only [hΛ, show P.k = 1 from rfl, show P.ε = 1 from rfl, show P.g₀ = P.f₀ from rfl,
        Complex.ofReal_one, smul_eq_mul] using P.Λ₀_eq s
    rw [d]; field_simp [j, l]; ring

lemma g5 : (a9 K).xi 1 ≠ 0 := by
  change (1 : ℂ) * (1 - 1) * (c2 K).Λ₀ 1 + (c2 K).f₀ ≠ 0
  simpa [c2] using y1 K

lemma o4 (a b : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖(c2 K).Λ₀ z‖ ≤ M := by
  let P := c2 K
  let k (s : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (s - 1) • P.f_modif t
  have d (s : ℂ) : IntegrableOn (k s) (Set.Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  refine ⟨∫ t in Set.Ioi (0 : ℝ), ‖k a t‖ + ‖k b t‖, λ s ha hb ↦ ?_⟩
  refine (I1 (k s)).trans
    (integral_mono_ae (d s).norm ((d a).norm.add (d b).norm) ?_)
  filter_upwards [ae_restrict_mem J5] with t e
  have ht' : 0 < t := e
  change ‖k s t‖ ≤ ‖k a t‖ + ‖k b t‖
  simp only [k, norm_smul, I4 ht', V5, V6, N2]
  rcases le_total t 1 with h | h
  · exact (Z3 (Real.rpow_le_rpow_of_exponent_ge ht' h (sub_le_sub_right ha 1))
      (Z5 _)).trans (le_add_of_nonneg_right (by positivity))
  · exact (Z3 (W6 h (sub_le_sub_right hb 1))
      (Z5 _)).trans (le_add_of_nonneg_left (by positivity))

lemma d1 {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (λ n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  let j : (Σ C : CG K, Θ K C) ≃ {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} :=
    { toFun := λ ⟨_, 𝔞⟩ ↦ ⟨𝔞.1, 𝔞.2.1⟩
      invFun := λ ⟨𝔞, h⟩ ↦ ⟨ClassGroup.mk K (Units.mk0 (𝔞 : FI K) (by simpa using h)), ⟨𝔞, h, rfl⟩⟩
      left_inv := λ ⟨C, ⟨𝔞, h, hC⟩⟩ ↦ by subst hC; rfl
      right_inv := λ ⟨_, _⟩ ↦ rfl }
  have l : Summable (λ p : Σ C : CG K, Θ K C ↦
      ‖(((Ideal.absNorm p.2.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s‖) :=
    (summable_sigma_of_nonneg (λ _ ↦ Z5 _)).2
      ⟨λ C ↦ (h6 K C hs).2.2, summable_of_hasFiniteSupport (Set.toFinite _)⟩
  have w : Summable (λ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦ ‖(((Ideal.absNorm 𝔞.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s‖) :=
    j.summable_iff.1 l
  have e := (w.hasSum.tsum_fiberwise (λ 𝔞 ↦ Ideal.absNorm 𝔞.1)).summable
  refine (e.congr λ n ↦ ?_).of_norm
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty ↥((λ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦ Ideal.absNorm 𝔞.1) ⁻¹' {0}) :=
      ⟨λ ⟨⟨𝔞, o⟩, u⟩ ↦ o (T4.1 (M8.1 u))⟩
    simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, aJ, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos (J7 hn)]
    have : Finite {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 = n} :=
      T1.2 (O6 n)
    let r : ↥((λ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦ Ideal.absNorm 𝔞.1) ⁻¹' {n}) ≃
        {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 = n} :=
      { toFun := λ ⟨⟨𝔞, _⟩, h⟩ ↦ ⟨𝔞, M8.1 h⟩
        invFun := λ ⟨𝔞, h⟩ ↦ ⟨⟨𝔞, λ v ↦ hn (by rw [← h, v, X2])⟩, M8.2 h⟩
        left_inv := λ _ ↦ rfl, right_inv := λ _ ↦ rfl }
    have : Finite ↥((λ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦ Ideal.absNorm 𝔞.1) ⁻¹' {n}) :=
      Finite.of_equiv _ r.symm
    let : Fintype ↥((λ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦ Ideal.absNorm 𝔞.1) ⁻¹' {n}) :=
      Fintype.ofFinite _
    rw [aW, E1 rfl (λ 𝔞 _ ↦ show ‖(((Ideal.absNorm 𝔞.1.1 : ℝ)⁻¹ : ℝ) : ℂ) ^ s‖ = ((n : ℝ) ^ s.re)⁻¹ by
      have h𝔞 : Ideal.absNorm 𝔞.1.1 = n := M8.1 𝔞.2
      have d : (0 : ℝ) < n := O0.2 (J7 hn)
      rw [h𝔞, I4 (bI.2 d), Real.inv_rpow d.le]),
      E9, G5, ax, ← L6,
      Nat.card_congr r, Z8]

end HeckeCompletion

section DedekindLogDeriv

open Complex Filter Topology NumberField UniqueFactorizationMonoid
open Ideal (absNorm)
open scoped NumberField

variable (K : Type) [Field K] [NumberField K]

abbrev b6 := {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}

def ψ (u : b6 K × ℕ) : ℕ := (absNorm u.1.1) ^ (u.2 + 1)

def ℓ (n : ℕ) : ℝ :=
  ∑' u : {u : b6 K × ℕ // ψ K u = n}, Real.log (absNorm u.1.1.1)

lemma c1 (P : b6 K) :
    ∃ p : ℕ, p.Prime ∧ P.1.LiesOver (Ideal.span {(p : ℤ)}) ∧
      absNorm P.1 = p ^ (P.1.inertiaDeg ℤ) ∧ 0 < P.1.inertiaDeg ℤ := by
  have : P.1.IsPrime := P.2.1
  let q : Ideal ℤ := P.1.under ℤ
  have : q.IsPrime := Ideal.IsPrime.under ℤ P.1
  have : P.1.LiesOver q := ⟨rfl⟩
  have e : q ≠ ⊥ := by
    intro w
    have d : (absNorm P.1 : ℤ) ∈ q := by
      change algebraMap ℤ (𝓞 K) (absNorm P.1 : ℤ) ∈ P.1
      simpa using Ideal.absNorm_mem P.1
    rw [w, Ideal.mem_bot, Nat.cast_eq_zero] at d
    exact P.2.2 (T4.1 d)
  obtain ⟨z, l⟩ := IsPrincipalIdealRing.principal q
  have u : Prime z := by
    have n : Ideal.IsPrime (Ideal.span {z}) := by
      have : (Ideal.span {z} : Ideal ℤ) = q := l.symm
      rw [this]; exact inferInstance
    have o : z ≠ 0 := λ h ↦ e (by rw [l, h]; exact Submodule.span_zero_singleton _)
    exact (Ideal.span_singleton_prime o).1 n
  let p : ℕ := z.natAbs
  have r : p.Prime := Int.prime_iff_natAbs_prime.1 u
  have j : q = Ideal.span {(p : ℤ)} := by
    rw [l]; change Ideal.span {z} = Ideal.span {(p : ℤ)}
    rw [Ideal.span_singleton_eq_span_singleton]
    exact Int.associated_natAbs z
  have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := by rw [← j]; exact inferInstance
  have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 r).irreducible
  have hN : absNorm P.1 = p ^ P.1.inertiaDeg ℤ := by
    simpa [p, Int.natAbs_abs, Int.natAbs_natCast] using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.1).symm
  have v : 0 < P.1.inertiaDeg ℤ := Ideal.inertiaDeg_pos (R := ℤ) P.1
  exact ⟨p, r, inferInstance, hN, v⟩

lemma c3 (P : b6 K) : 2 ≤ absNorm P.1 := by
  obtain ⟨p, e, _, d, h⟩ := c1 K P
  rw [d]
  exact e.two_le.trans (Nat.le_self_pow h.ne' p)

lemma ρ (n : ℕ) : 0 ≤ ℓ K n :=
  bi λ u ↦ L2 (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (c3 K u.1.1)))

lemma o2 : ℓ K 1 = 0 := by
  have : IsEmpty {u : b6 K × ℕ // ψ K u = 1} := ⟨λ ⟨⟨P, k⟩, e⟩ ↦ by
    have d : 2 ≤ ψ K (P, k) :=
      (c3 K P).trans (Nat.le_self_pow (S0 k) _)
    omega⟩
  rw [ℓ, tsum_empty]

lemma e4 (n : ℕ) :
    ℓ K n ≤ (finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, m, l, v, rfl⟩ := (aZ n).1 hpp
    rw [ArithmeticFunction.vonMangoldt_apply_pow v.ne', ArithmeticFunction.vonMangoldt_apply_prime l]
    let 𝔭 : Ideal ℤ := Ideal.span {(p : ℤ)}
    have : 𝔭.IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 l).irreducible
    have h𝔭_ne : 𝔭 ≠ ⊥ := by
      intro hb; exact l.ne_zero (by exact_mod_cast Ideal.span_singleton_eq_bot.1 hb)
    have : Finite (𝔭.primesOver (𝓞 K)) := Algebra.QuasiFinite.finite_primesOver 𝔭
    let : Fintype (𝔭.primesOver (𝓞 K)) := Fintype.ofFinite _
    have j (u : {u : b6 K × ℕ // ψ K u = p ^ m}) :
        u.1.1.1 ∈ 𝔭.primesOver (𝓞 K) := by
      obtain ⟨p', hp', h5, w, hf⟩ := c1 K u.1.1
      have h4 : p' ^ (u.1.1.1.inertiaDeg ℤ * (u.1.2 + 1)) = p ^ m := by
        rw [pow_mul, ← w]; exact u.2
      have h0 : p' = p := by
        have hd : p' ∣ p ^ m := by
          rw [← h4]; exact bJ p' (Nat.mul_ne_zero hf.ne' (S0 _))
        exact (Y0 hp' l).1 (hp'.dvd_of_dvd_pow hd)
      subst h0
      exact ⟨u.1.1.2.1, h5⟩
    let d : {u : b6 K × ℕ // ψ K u = p ^ m} → 𝔭.primesOver (𝓞 K) :=
      λ u ↦ ⟨u.1.1.1, j u⟩
    have e : Function.Injective d := by
      rintro ⟨⟨P₁, k₁⟩, h₁⟩ ⟨⟨P₂, k₂⟩, h₂⟩ heq
      have hP : P₁ = P₂ := K2 (Z4 (λ x : 𝔭.primesOver (𝓞 K) ↦ x.1) heq)
      subst hP
      have h2 : 1 < absNorm P₁.1 := aI (by decide) (c3 K P₁)
      have hk : k₁ + 1 = k₂ + 1 := Y6 h2 (h₁.trans h₂.symm)
      exact K2 (O3 rfl (Nat.succ.inj hk))
    have : Finite {u : b6 K × ℕ // ψ K u = p ^ m} := V9 d e
    let : Fintype {u : b6 K × ℕ // ψ K u = p ^ m} := Fintype.ofFinite _
    have h3 (u : {u : b6 K × ℕ // ψ K u = p ^ m}) :
        Real.log (absNorm u.1.1.1) = ((d u).1.inertiaDeg ℤ : ℝ) * Real.log p := by
      have : (d u).1.IsPrime := (d u).2.1
      have : (d u).1.LiesOver 𝔭 := (d u).2.2
      have w : absNorm (d u).1 = p ^ (d u).1.inertiaDeg ℤ := by
        simpa [𝔭, Int.natAbs_abs, Int.natAbs_natCast] using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) (d u).1).symm
      change Real.log (absNorm (d u).1) = _
      rw [w, Nat.cast_pow, R4]
    unfold ℓ
    rw [aW]
    simp_rw [h3]
    rw [← F5]
    refine Z3 ?_ (L2 (by exact_mod_cast l.one_le))
    have o : (∑ u : {u : b6 K × ℕ // ψ K u = p ^ m}, ((d u).1.inertiaDeg ℤ : ℝ)) ≤
        ∑ q : 𝔭.primesOver (𝓞 K), ((q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ : ℕ) : ℝ) := by
      have h1 : (∑ u : {u : b6 K × ℕ // ψ K u = p ^ m}, ((d u).1.inertiaDeg ℤ : ℝ)) =
          ∑ q ∈ Finset.univ.image d, (q.1.inertiaDeg ℤ : ℝ) :=
        (F1 (f := λ q : 𝔭.primesOver (𝓞 K) ↦ (q.1.inertiaDeg ℤ : ℝ)) (g := d)
          λ _ _ _ _ h ↦ e h).symm
      rw [h1]
      refine (E3 (Finset.subset_univ _) λ _ _ _ ↦ K0 _).trans
        (E2 λ q _ ↦ ?_)
      have : q.1.IsPrime := q.2.1
      have : q.1.LiesOver 𝔭 := q.2.2
      have r : 1 ≤ q.1.ramificationIdx ℤ := Ideal.ramificationIdx_pos (R := ℤ) (q := q.1)
      exact_mod_cast Nat.le_mul_of_pos_left (q.1.inertiaDeg ℤ) r
    refine o.trans ?_
    rw [← Nat.cast_sum, Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K) (p := 𝔭),
      NumberField.RingOfIntegers.rank]
  · have : IsEmpty {u : b6 K × ℕ // ψ K u = n} := by
      refine ⟨λ ⟨⟨P, k⟩, hu⟩ ↦ hpp ?_⟩
      obtain ⟨p, l, _, w, hf⟩ := c1 K P
      rw [← hu, ψ, w, ← pow_mul]
      exact l.isPrimePow.pow (Nat.mul_ne_zero hf.ne' (S0 k))
    rw [ℓ, tsum_empty]
    exact Z7 (K0 _) L8

lemma p4 (I : Ideal (𝓞 K)) (r : I ≠ ⊥) :
    Real.log (absNorm I) =
      ∑ P ∈ (normalizedFactors I).toFinset,
        ((normalizedFactors I).count P : ℝ) * Real.log (absNorm P) := by
  have j : (normalizedFactors I).prod = I :=
    V8 r
  have u : absNorm I = ((normalizedFactors I).map absNorm).prod := by
    conv_lhs => rw [← j]
    exact map_multiset_prod absNorm _
  have d : ∀ x ∈ ((normalizedFactors I).map absNorm).map (Nat.cast (R := ℝ)), x ≠ 0 := by
    intro x hx
    rcases Multiset.mem_map.1 hx with ⟨m, v, rfl⟩
    rcases Multiset.mem_map.1 v with ⟨P, e, rfl⟩
    have l : P ≠ ⊥ := (S9 P e).ne_zero
    exact L1.2 (Ideal.absNorm_eq_zero_iff.not.2 l)
  rw [u, Nat.cast_multiset_prod, Real.log_multiset_prod d, Multiset.map_map, Multiset.map_map]
  have o : ∀ (m : Multiset (Ideal (𝓞 K))) (f : Ideal (𝓞 K) → ℝ),
      (m.map f).sum = ∑ P ∈ m.toFinset, (m.count P : ℝ) * f P := by
    intro m f
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
      by_cases ha : a ∈ s
      · rw [Finset.insert_eq_of_mem (N4.2 ha)]
        rw [← Finset.add_sum_erase _ _ (N4.2 ha),
          ← Finset.add_sum_erase _ (λ P ↦ ((a ::ₘ s).count P : ℝ) * f P) (N4.2 ha)]
        have n : ∑ P ∈ s.toFinset.erase a, (s.count P : ℝ) * f P =
            ∑ P ∈ s.toFinset.erase a, ((a ::ₘ s).count P : ℝ) * f P :=
          E1 rfl λ P e ↦ by rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase e)]
        rw [n, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]; ring
      · rw [E7 (by rwa [N4]), Multiset.count_cons_self,
          Multiset.count_eq_zero.2 ha, Nat.cast_one, ad]
        congr 1
        refine E1 rfl λ P e ↦ ?_
        rw [Multiset.count_cons_of_ne (λ h ↦ ha (by rwa [← h, ← N4]))]
  exact o _ _

lemma n4 (n : ℕ) :
    (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ) * Complex.log n =
      LSeries.convolution (λ m ↦ (ℓ K m : ℂ))
        (λ m ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = m} : ℂ)) n := by
  by_cases hn : n = 0
  · subst hn; simp [LSeries.convolution_map_zero]
  rw [LSeries.convolution_def]
  have u1 : (0 : ℝ) < n := O0.2 (J7 hn)
  rw [show Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) by rw [← Complex.ofReal_natCast, Complex.ofReal_log u1.le],
    ← Complex.ofReal_natCast, ← L4]
  let e (m : ℕ) := {I : Ideal (𝓞 K) // absNorm I = m}
  let UT (m : ℕ) := {u : b6 K × ℕ // ψ K u = m}
  have hR : (Nat.card (e n) : ℝ) * Real.log n = ∑ p ∈ n.divisorsAntidiagonal, ℓ K p.1 * (Nat.card (e p.2) : ℝ) := by
    have hfinI (m : ℕ) : Finite (e m) := T1.2 (O6 m)
    have hfinU (m : ℕ) : Finite (UT m) := V9
      (f := λ u : UT m ↦ (⟨u.1.1.1 ^ (u.1.2 + 1), by rw [bc]; exact u.2⟩ : e m)) (by
        rintro ⟨⟨P₁, k₁⟩, e₁⟩ ⟨⟨P₂, k₂⟩, e₂⟩ h
        have w : P₁.1 ^ (k₁ + 1) = P₂.1 ^ (k₂ + 1) := Z4 Subtype.val h
        have hP1 := U7 P₁.2.2 P₁.2.1; have hP2 := U7 P₂.2.2 P₂.2.1
        have hPsub : P₁ = P₂ := K2 (associated_iff_eq.1 (associated_of_dvd_dvd
          (hP1.dvd_of_dvd_pow (w ▸ bJ _ (S0 _)))
          (hP2.dvd_of_dvd_pow (w.symm ▸ bJ _ (S0 _)))))
        subst hPsub
        exact K2 (O3 rfl (Nat.succ.inj (Y6
          (aI (by decide) (c3 K P₁)) (e₁.trans e₂.symm)))))
    let : Fintype (e n) := Fintype.ofFinite _
    have hlhs : (Nat.card (e n) : ℝ) * Real.log n = ∑ I : e n, Real.log (absNorm I.1) := by
      rw [L6, ← ax, ← G5, ← E9]
      exact E1 rfl λ I _ ↦ by rw [I.2]
    rw [hlhs]
    let S := {x : (b6 K × ℕ) × Ideal (𝓞 K) // ψ K x.1 * absNorm x.2 = n}
    let u2 := Σ p : n.divisorsAntidiagonal, UT p.1.1 × e p.1.2
    have hS_fin : Finite S := V9 (f := λ x : S ↦
      (⟨⟨(ψ K x.1.1, absNorm x.1.2), S8.2 ⟨x.2, hn⟩⟩, (⟨x.1.1, rfl⟩, ⟨x.1.2, rfl⟩)⟩ : u2))
      λ ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ K2 (O3 (Z4 (λ z : u2 ↦ z.2.1.1) h) (Z4 (λ z : u2 ↦ z.2.2.1) h))
    let : Fintype S := Fintype.ofFinite _
    have hS_lhs : (∑ I : e n, Real.log (absNorm I.1)) = ∑ x : S, Real.log (absNorm x.1.1.1.1) := by
      have hmap (I : e n) : Real.log (absNorm I.1) =
          ∑ x ∈ Finset.univ.filter (λ x : S ↦ x.1.1.1.1 ^ (x.1.1.2 + 1) * x.1.2 = I.1), Real.log (absNorm x.1.1.1.1) := by
        have l : I.1 ≠ ⊥ := λ hb ↦ hn (by rw [← I.2, hb, X2])
        rw [p4 K I.1 l]
        let o := normalizedFactors I.1
        change (∑ P ∈ o.toFinset, (o.count P : ℝ) * Real.log (absNorm P)) = _
        have hcnt (P : Ideal (𝓞 K)) : (o.count P : ℝ) * Real.log (absNorm P) =
            ∑ _k ∈ Finset.range (o.count P), Real.log (absNorm P) := by simp
        simp_rw [hcnt]; rw [Finset.sum_sigma']
        have v (P : Ideal (𝓞 K)) (k : ℕ) (hk : k < o.count P) : P ^ (k + 1) ∣ I.1 := by
          have hle : Multiset.replicate (k + 1) P ≤ o := Multiset.le_iff_count.2 λ a ↦ by
            by_cases ha : a = P
            · subst ha; rw [X6]; omega
            · rw [Multiset.count_replicate, ai (Ne.symm ha)]; exact Nat.zero_le _
          have h1 := Multiset.prod_dvd_prod_of_le hle
          rwa [Y7, V8 l] at h1
        refine Finset.sum_bij (λ (q : Σ P : Ideal (𝓞 K), ℕ) hq ↦ ?_) ?_ ?_ ?_ ?_
        · have d := S9 q.1 (N4.1 (Finset.mem_sigma.1 hq).1)
          have h2 := X5.1 (Finset.mem_sigma.1 hq).2
          exact ⟨((⟨q.1, Ideal.isPrime_of_prime d, d.ne_zero⟩, q.2), (v q.1 q.2 h2).choose),
            by rw [ψ, ← bc, ← map_mul, ← (v q.1 q.2 h2).choose_spec, I.2]⟩
        · intro q hq; simp only [G0, L3, bg]
          exact (v q.1 q.2 (X5.1 (Finset.mem_sigma.1 hq).2)).choose_spec.symm
        · intro q₁ _ q₂ _ w; exact Sigma.ext (Z4 (λ x : S ↦ x.1.1.1.1) w) (heq_of_eq (Z4 (λ x : S ↦ x.1.1.2) w))
        · intro x hx
          have h0 : x.1.1.1.1 ^ (x.1.1.2 + 1) * x.1.2 = I.1 := (G0.1 hx).2
          have d := U7 x.1.1.1.2.2 x.1.1.1.2.1
          have hJ_ne : x.1.2 ≠ ⊥ := λ hb ↦ l (by rw [← h0, hb, Submodule.mul_bot])
          have h5 : o = Multiset.replicate (x.1.1.2 + 1) x.1.1.1.1 + normalizedFactors x.1.2 := by
            have h1 := UniqueFactorizationMonoid.normalizedFactors_mul (ag (x.1.1.2 + 1) x.1.1.1.2.2) hJ_ne
            rw [h0] at h1
            have h3 : normalizedFactors x.1.1.1.1 = {x.1.1.1.1} := by
              have h4 := UniqueFactorizationMonoid.normalizedFactors_irreducible d.irreducible; rwa [normalize_eq] at h4
            dsimp only [o]; rw [h1, UniqueFactorizationMonoid.normalizedFactors_pow, h3, Multiset.nsmul_singleton]
          have j : x.1.1.2 + 1 ≤ o.count x.1.1.1.1 := by rw [h5, Multiset.count_add, X6]; omega
          refine ⟨⟨x.1.1.1.1, x.1.1.2⟩, Finset.mem_sigma.2 ⟨N4.2
            (Multiset.count_pos.1 (Nat.lt_of_lt_of_le (Nat.succ_pos _) j)), X5.2 (Nat.lt_of_succ_le j)⟩, ?_⟩
          exact K2 (O3 (O3 (K2 rfl) rfl) (mul_left_cancel₀ (ag _ x.1.1.1.2.2)
            (by rw [h0]; exact (v x.1.1.1.1 x.1.1.2 (Nat.lt_of_succ_le j)).choose_spec.symm)))
        · intro _ _; rfl
      simp_rw [hmap]; rw [← Finset.sum_biUnion]
      · refine E1 ?_ λ _ _ ↦ rfl
        ext x; simp only [H0, L3, G0, bg]
        exact ⟨λ _ ↦ trivial, λ _ ↦ ⟨⟨x.1.1.1.1 ^ (x.1.1.2 + 1) * x.1.2, by rw [map_mul, bc]; exact x.2⟩, rfl⟩⟩
      · intro I₁ _ I₂ _ hne; rw [Function.onFun, V4]; intro x h₁ h₂
        exact hne (K2 ((G0.1 h₁).2.symm.trans (G0.1 h₂).2))
    have z0 : (∑ x : S, Real.log (absNorm x.1.1.1.1)) =
        ∑ p ∈ n.divisorsAntidiagonal, ℓ K p.1 * (Nat.card (e p.2) : ℝ) := by
      have hpart : (∑ x : S, Real.log (absNorm x.1.1.1.1)) = ∑ p ∈ n.divisorsAntidiagonal,
          ∑ x ∈ Finset.univ.filter (λ x : S ↦ (ψ K x.1.1, absNorm x.1.2) = p), Real.log (absNorm x.1.1.1.1) := by
        rw [← Finset.sum_biUnion]
        · refine E1 ?_ λ _ _ ↦ rfl
          ext x; simp only [H0, G0, L3, bg]
          exact ⟨λ _ ↦ ⟨(ψ K x.1.1, absNorm x.1.2), S8.2 ⟨x.2, hn⟩, rfl⟩, λ _ ↦ trivial⟩
        · intro p₁ _ p₂ _ hne; rw [Function.onFun, V4]; intro x h₁ h₂
          exact hne ((G0.1 h₁).2.symm.trans (G0.1 h₂).2)
      rw [hpart]; refine E1 rfl λ p hp ↦ ?_
      have hp_eq : p.1 * p.2 = n := (S8.1 hp).1
      let : Fintype (UT p.1) := Fintype.ofFinite _; let : Fintype (e p.2) := Fintype.ofFinite _
      rw [ℓ, aW, L6, ← G5, F5]
      have hprod : (∑ u : UT p.1, Real.log (absNorm u.1.1.1) * (Finset.univ (α := e p.2).card : ℝ)) =
          ∑ q : UT p.1 × e p.2, Real.log (absNorm q.1.1.1.1) := by
        rw [Fintype.sum_prod_type]; refine E1 rfl λ u _ ↦ by simp [Z9]
      rw [hprod]
      refine Finset.sum_bij (λ x hx ↦ (⟨x.1.1, Z4 Prod.fst (G0.1 hx).2⟩,
          ⟨x.1.2, Z4 Prod.snd (G0.1 hx).2⟩))
        (λ _ _ ↦ L3 _)
        (λ _ _ _ _ h ↦ K2 (O3 (Z4 (λ q ↦ q.1.1) h) (Z4 (λ q ↦ q.2.1) h)))
        (λ ⟨⟨u, hu⟩, ⟨J, hJ⟩⟩ _ ↦ ⟨⟨(u, J), by rw [hu, hJ, hp_eq]⟩, G0.2 ⟨L3 _, O3 hu hJ⟩, rfl⟩)
        (λ _ _ ↦ rfl)
    exact hS_lhs.trans z0
  simpa only [P5, L4, Complex.ofReal_natCast] using Z4 (λ r : ℝ ↦ (r : ℂ)) hR

lemma c9 {s : ℂ} (d : 1 < s.re) :
    LSeriesSummable (λ n ↦ (ℓ K n : ℂ)) s := by
  have h : Summable (λ n ↦ (finrank ℚ K : ℝ) * ‖LSeries.term (λ n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt d).norm.mul_left _
  refine h.of_norm_bounded λ n ↦ ?_
  rw [M3, M3]
  split_ifs
  · simp
  · simp only [L9, J9 (ρ K n),
      J9 L8, ← mul_div_assoc]
    exact Z6 (e4 K n) (O1 (K0 _) _)

def ω (n : ℕ) : ℂ :=
  if n ≤ 1 then 0 else ((ℓ K n / Real.log n : ℝ) : ℂ)

def b9 (s : ℂ) : ℂ := LSeries (ω K) s

lemma b1 {s : ℂ} (l : 1 < s.re) :
    LSeriesSummable (ω K) s := by
  have h : Summable (λ n ↦ (1 / Real.log 2) * ‖LSeries.term (λ n ↦ (ℓ K n : ℂ)) s n‖) :=
    (c9 K l).norm.mul_left _
  refine h.of_norm_bounded λ n ↦ ?_
  rw [M3, M3]
  split_ifs with o
  · simp
  · unfold ω
    split_ifs with r
    · rw [norm_zero, zero_div]; positivity
    · have j : 2 ≤ n := by omega
      have e : 0 < Real.log 2 := M1 (by norm_num)
      have d : Real.log 2 ≤ Real.log n := M0 (by norm_num) (by exact_mod_cast j)
      simp only [L9, J9 (aS (ρ K n) (e.trans_le d).le),
        J9 (ρ K n), ← mul_div_assoc]
      refine Z6 ?_ (O1 (K0 _) _)
      rw [one_div_mul_eq_div]
      exact aq (ρ K n) e d

lemma e7 {f : ℕ → ℂ} (d : ∀ s : ℂ, 1 < s.re → LSeriesSummable f s) :
    LSeries.abscissaOfAbsConv f ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable λ y hy ↦ d (y : ℂ) (by simpa using hy)

lemma g1 {f : ℕ → ℂ} (hf : LSeriesSummable f (2 : ℂ)) :
    Tendsto (λ σ : ℝ ↦ LSeries f (σ : ℂ)) atTop (𝓝 (f 1)) := by
  let B : ℝ := ∑' n : ℕ, ‖LSeries.term f (2 : ℂ) (n + 2)‖
  have h : Summable (λ n : ℕ ↦ ‖LSeries.term f (2 : ℂ) (n + 2)‖) :=
    hf.norm.comp_injective (add_left_injective 2)
  have u : Tendsto (λ σ : ℝ ↦ B * (2 : ℝ) ^ (2 - σ)) atTop (𝓝 0) := by
    have o : Tendsto (λ σ : ℝ ↦ (2 : ℝ) ^ (2 - σ)) atTop (𝓝 0) := by
      have w : Tendsto (λ σ : ℝ ↦ rexp (-(Real.log 2 * (σ - 2)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop (M1 (by norm_num)) (tendsto_id.atTop_add aj)))
      exact w.congr λ σ ↦ by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    simpa using o.const_mul B
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall λ _ ↦ Z5 _) ?_ u)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with σ hσ
  have j : Summable (LSeries.term f (σ : ℂ)) := hf.of_re_le_re (by simpa using hσ)
  have l : LSeries f (σ : ℂ) - f 1 = ∑' n : ℕ, LSeries.term f (σ : ℂ) (n + 2) := by
    have o : LSeries f (σ : ℂ) = LSeries.term f (σ : ℂ) 0 + LSeries.term f (σ : ℂ) 1 +
        ∑' n : ℕ, LSeries.term f (σ : ℂ) (n + 2) := by
      have h1' := (j.comp_injective (add_left_injective 1)).tsum_eq_zero_add
      simp only [Function.comp_apply, bf] at h1'
      rw [LSeries, j.tsum_eq_zero_add, h1', add_assoc]
    have h0 : LSeries.term f (σ : ℂ) 0 = 0 := LSeries.term_zero f _
    have h1' : LSeries.term f (σ : ℂ) 1 = f 1 := by simp [LSeries.term]
    rw [o, h0, h1', bf, add_sub_cancel_left]
  rw [l]
  have d (n : ℕ) : ‖LSeries.term f (σ : ℂ) (n + 2)‖ ≤
      ‖LSeries.term f (2 : ℂ) (n + 2)‖ * (2 : ℝ) ^ (2 - σ) := by
    have h4 : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 n
    have r : (n + 2 : ℕ) ≠ 0 := by omega
    rw [M3, M3, ai r, ai r]
    simp only [N2, Complex.re_ofNat]
    rw [aM, ah (K9 (by positivity) _) (K9 (by positivity) _)]
    have v : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ σ * (2 : ℝ) ^ (2 - σ) := by
      have o : (2 : ℝ) ^ (σ - 2) ≤ ((n + 2 : ℕ) : ℝ) ^ (σ - 2) := Real.rpow_le_rpow (by norm_num) h4 (by linarith)
      have w : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (σ - 2) = ((n + 2 : ℕ) : ℝ) ^ σ := by
        rw [← O8 (by positivity)]; congr 1; ring
      have h3 : (2 : ℝ) ^ (σ - 2) * (2 : ℝ) ^ (2 - σ) = 1 := by
        rw [← O8 (by norm_num : (0 : ℝ) < 2)]; simp
      calc ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) = ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) * 1 := (av _).symm
        _ = ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) * ((2 : ℝ) ^ (σ - 2) * (2 : ℝ) ^ (2 - σ)) := by rw [h3]
        _ ≤ ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ (σ - 2) * (2 : ℝ) ^ (2 - σ)) := by gcongr
        _ = ((n + 2 : ℕ) : ℝ) ^ σ * (2 : ℝ) ^ (2 - σ) := by rw [← mul_assoc, w]
    calc ‖f (n + 2)‖ * ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ‖f (n + 2)‖ * (((n + 2 : ℕ) : ℝ) ^ σ * (2 : ℝ) ^ (2 - σ)) :=
          Z2 v (Z5 _)
      _ = ‖f (n + 2)‖ * (2 : ℝ) ^ (2 - σ) * ((n + 2 : ℕ) : ℝ) ^ σ := by ring
  have e : Summable (λ n ↦ ‖LSeries.term f (σ : ℂ) (n + 2)‖) :=
    (h.mul_right _).of_nonneg_of_le (λ _ ↦ Z5 _) d
  exact (norm_tsum_le_tsum_norm e).trans ((e.tsum_le_tsum d (h.mul_right _)).trans_eq tsum_mul_right)

lemma a7 {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = cexp (b9 K s) := by
  let d (n : ℕ) : ℂ := (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)
  have h4 : LSeries.abscissaOfAbsConv d ≤ 1 := e7 (λ z hz ↦ d1 K hz)
  have h5 : LSeries.abscissaOfAbsConv (ω K) ≤ 1 :=
    e7 (λ z hz ↦ b1 K hz)
  let U : Set ℂ := {z : ℂ | 1 < z.re}
  have v : Convex ℝ U := convex_halfSpace_re_gt 1
  have u : IsOpen U := isOpen_lt J3 Complex.continuous_re
  let F (z : ℂ) : ℂ := dedekindZeta K z * cexp (-b9 K z)
  have o (z : ℂ) (hz : z ∈ U) : HasDerivAt F 0 z := by
    have r : (1 : ℝ) < z.re := hz
    have hza : LSeries.abscissaOfAbsConv d < z.re := aD h4 (by exact_mod_cast r)
    have hze : LSeries.abscissaOfAbsConv (ω K) < z.re := aD h5 (by exact_mod_cast r)
    have hd_z : HasDerivAt (dedekindZeta K) (-LSeries (LSeries.logMul d) z) z :=
      LSeries_hasDerivAt hza
    have u2 : HasDerivAt (b9 K) (-LSeries (LSeries.logMul (ω K)) z) z :=
      LSeries_hasDerivAt hze
    have e : LSeries (LSeries.logMul (ω K)) z = LSeries (λ n ↦ (ℓ K n : ℂ)) z := by
      refine LSeries_congr (λ {n} hn ↦ ?_) z
      simp only [LSeries.logMul, ω]
      by_cases h1 : n ≤ 1
      · have hn1 : n = 1 := by omega
        subst hn1; simp [o2]
      · rw [ai h1]
        have hln : (Real.log n : ℝ) ≠ 0 := (M1 (by exact_mod_cast (show 1 < n by omega))).ne'
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (K0 n), P6]
        exact mul_div_cancel₀ _ (K3.2 hln)
    have l : LSeries (LSeries.logMul d) z =
        LSeries (λ n ↦ (ℓ K n : ℂ)) z * dedekindZeta K z := by
      change LSeries (LSeries.logMul d) z = LSeries (λ n ↦ (ℓ K n : ℂ)) z * LSeries d z
      rw [← LSeries_convolution' (c9 K r) (d1 K r)]
      refine LSeries_congr (λ {n} _ ↦ ?_) z
      rw [LSeries.logMul, Z9, n4 K n]
    have hd_F : HasDerivAt F
        (-LSeries (LSeries.logMul d) z * cexp (-b9 K z) +
          dedekindZeta K z * (cexp (-b9 K z) * -(-LSeries (LSeries.logMul (ω K)) z))) z :=
      hd_z.mul (u2.neg.cexp)
    have h0 : -LSeries (LSeries.logMul d) z * cexp (-b9 K z) +
        dedekindZeta K z * (cexp (-b9 K z) * -(-LSeries (LSeries.logMul (ω K)) z)) = 0 := by
      rw [l, e]; ring
    exact h0 ▸ hd_F
  have j : ∀ z ∈ U, F z = F 2 := λ z hz ↦
    u.is_const_of_deriv_eq_zero v.isPreconnected
      (λ w hw ↦ (o w hw).differentiableAt.differentiableWithinAt)
      (λ w hw ↦ (o w hw).deriv) hz (by show (1 : ℝ) < (2 : ℂ).re; norm_num)
  have z0 : Tendsto (λ σ : ℝ ↦ F (σ : ℂ)) atTop (𝓝 1) := by
    have h1 : Tendsto (λ σ : ℝ ↦ dedekindZeta K (σ : ℂ)) atTop (𝓝 (d 1)) :=
      g1 (d1 K (by norm_num))
    have ha1 : d 1 = 1 := by
      have u1 : Nat.card {I : Ideal (𝓞 K) // absNorm I = 1} = 1 := by
        rw [Nat.card_eq_one_iff_exists]
        exact ⟨⟨⊤, Ideal.absNorm_top⟩, λ ⟨I, hI⟩ ↦ K2 (Ideal.absNorm_eq_one_iff.1 hI)⟩
      dsimp only [d]; rw [u1, Nat.cast_one]
    rw [ha1] at h1
    have h2 : Tendsto (λ σ : ℝ ↦ b9 K (σ : ℂ)) atTop (𝓝 (ω K 1)) :=
      g1 (b1 K (by norm_num))
    have he1 : ω K 1 = 0 := by simp [ω]
    rw [he1] at h2
    have h3 : Tendsto (λ σ : ℝ ↦ cexp (-b9 K (σ : ℂ))) atTop (𝓝 1) := by
      have h2' : Tendsto (λ σ : ℝ ↦ -b9 K (σ : ℂ)) atTop (𝓝 0) := by simpa using h2.neg
      simpa only [Function.comp_def, Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp h2'
    simpa using h1.mul h3
  have hF2 : F 2 = 1 := by
    have hev : ∀ᶠ σ : ℝ in atTop, F (σ : ℂ) = F 2 := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
      exact j (σ : ℂ) (by simpa [U] using hσ)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono λ _ h ↦ h.symm)) z0
  have hFs : F s = 1 := (j s hs).trans hF2
  calc dedekindZeta K s
      = F s * cexp (b9 K s) := by
        dsimp only [F]; rw [mul_assoc, ← L7, bx, Complex.exp_zero, av]
    _ = cexp (b9 K s) := by rw [hFs, ad]

lemma j7 {s : ℂ} (d : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  rw [a7 K d]; exact Complex.exp_ne_zero _

lemma s4 {s : ℂ} (j : 1 < s.re) :
    -logDeriv (dedekindZeta K) s = LSeries (λ n ↦ (ℓ K n : ℂ)) s := by
  have e : LSeries.abscissaOfAbsConv (ω K) < s.re :=
    aD (e7 (λ z hz ↦ b1 K hz)) (by exact_mod_cast j)
  have h : HasDerivAt (b9 K) (-LSeries (LSeries.logMul (ω K)) s) s :=
    LSeries_hasDerivAt e
  have d : LSeries (LSeries.logMul (ω K)) s = LSeries (λ n ↦ (ℓ K n : ℂ)) s := by
    refine LSeries_congr (λ {n} hn ↦ ?_) s
    simp only [LSeries.logMul, ω]
    by_cases h1 : n ≤ 1
    · have : n = 1 := by omega
      subst this; simp [o2]
    · rw [ai h1]
      have o : (Real.log n : ℝ) ≠ 0 := (M1 (by exact_mod_cast (show 1 < n by omega))).ne'
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (K0 n), P6]
      exact mul_div_cancel₀ _ (K3.2 o)
  have l : dedekindZeta K =ᶠ[𝓝 s] (λ z ↦ cexp (b9 K z)) :=
    Filter.mem_of_superset ((isOpen_lt J3 Complex.continuous_re).mem_nhds j)
      λ z hz ↦ a7 K hz
  have r : HasDerivAt (dedekindZeta K)
      (cexp (b9 K s) * (-LSeries (λ n ↦ (ℓ K n : ℂ)) s)) s := by
    rw [← d]
    exact h.cexp.congr_of_eventuallyEq l
  rw [logDeriv_apply, r.deriv, a7 K j]
  field_simp [Complex.exp_ne_zero (b9 K s)]

def a1 : ℝ :=
  (1 / Real.log 2) * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(3 / 2 : ℝ))

lemma j0 {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    |Real.log ‖dedekindZeta K s‖| ≤ a1 * finrank ℚ K := by
  have l : 1 < s.re := by linarith
  rw [a7 K l, M7, R5]
  refine (I3 _).trans ?_
  unfold b9 LSeries
  have j : Summable (λ n : ℕ ↦ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    refine (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((3 / 2 : ℝ) : ℂ)) (by norm_num)).norm.congr λ n ↦ ?_
    rw [M3]; split_ifs with w
    · subst w; simp
    · simp only [L9, J9 L8,
        N2, S4 (K0 n), Z8]
  have v (n : ℕ) : ‖LSeries.term (ω K) s n‖ ≤
      ((1 / Real.log 2) * (finrank ℚ K : ℝ)) * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    rw [M3]
    split_ifs with h0
    · positivity
    · unfold ω
      split_ifs with r
      · rw [norm_zero, zero_div]; positivity
      · have u : 2 ≤ n := by omega
        have e : 0 < Real.log 2 := M1 (by norm_num)
        have d : Real.log 2 ≤ Real.log n := M0 (by norm_num) (by exact_mod_cast u)
        have o : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ s.re :=
          W6 (by exact_mod_cast (show 1 ≤ n by omega)) hs
        rw [L9, J9 (aS (ρ K n) (e.trans_le d).le),
          S4 (K0 n), ← Z8]
        have r : ℓ K n / Real.log n ≤ (1 / Real.log 2) * ((finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n) := by
          rw [one_div_mul_eq_div]
          exact (Z6 (e4 K n) (e.trans_le d).le).trans
            (aq (Z7 (K0 _) L8) e d)
        calc ℓ K n / Real.log n / (n : ℝ) ^ s.re
            ≤ (1 / Real.log 2) * ((finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n) / (n : ℝ) ^ (3 / 2 : ℝ) :=
              (Z6 r (O1 (K0 n) _)).trans
                (aq (by positivity) (K9 (by positivity) _) o)
          _ = ((1 / Real.log 2) * (finrank ℚ K : ℝ)) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ)) := by ring
  have h : Summable (λ n ↦ ‖LSeries.term (ω K) s n‖) :=
    (b1 K l).norm
  refine (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum v (j.mul_left _)).trans ?_)
  rw [aa, a1]; ring_nf; exact le_rfl

lemma q6 (σ t : ℝ) (hσ : 1 < σ) :
    1 ≤ ‖dedekindZeta K (σ : ℂ)‖ ^ 3 *
      ‖dedekindZeta K ((σ : ℂ) + (t : ℂ) * I)‖ ^ 4 *
      ‖dedekindZeta K ((σ : ℂ) + 2 * (t : ℂ) * I)‖ := by
  have j : 1 < ((σ : ℂ)).re := by simpa using hσ
  have h : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
  have u : 1 < ((σ : ℂ) + 2 * (t : ℂ) * I).re := by simpa using hσ
  rw [a7 K j, a7 K h,
    a7 K u, M7, M7, M7,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← N7, ← N7]
  refine Real.one_le_exp ?_
  have r (z : ℂ) (hz : 1 < z.re) : (b9 K z).re = ∑' n : ℕ, (LSeries.term (ω K) z n).re :=
    Complex.re_tsum (b1 K hz)
  rw [r _ j, r _ h, r _ u]
  have e (z : ℂ) (hz : 1 < z.re) : Summable (λ n : ℕ ↦ (LSeries.term (ω K) z n).re) :=
    Complex.reCLM.summable (b1 K hz)
  rw [Nat.cast_ofNat, Nat.cast_ofNat, ← aa, ← aa,
    ← ((e _ j).mul_left 3).tsum_add ((e _ h).mul_left 4),
    ← (((e _ j).mul_left 3).add ((e _ h).mul_left 4)).tsum_add (e _ u)]
  refine bi λ n ↦ ?_
  by_cases h1 : n ≤ 1
  · by_cases l : n = 0
    · subst l; simp [LSeries.term]
    · simp [LSeries.term_of_ne_zero l, ω, h1]
  · have v : n ≠ 0 := by omega
    have o : (0 : ℝ) < n := O0.2 (J7 v)
    have w : 0 < Real.log n := M1 (by exact_mod_cast (show 1 < n by omega))
    let c : ℝ := ℓ K n / Real.log n
    have hc : 0 ≤ c := aS (ρ K n) w.le
    have d (y : ℝ) : (LSeries.term (ω K) ((σ : ℂ) + (y : ℂ) * I) n).re =
        c * (n : ℝ) ^ (-σ) * Real.cos (y * Real.log n) := by
      rw [LSeries.term_of_ne_zero v, ω, ai h1, Z8, ← Complex.cpow_neg,
        K7 (L1.2 v), ← Complex.ofReal_natCast,
        ← Complex.ofReal_log o.le]
      have h4 : cexp ((Real.log n : ℂ) * -((σ : ℂ) + (y : ℂ) * I)) =
          ((n : ℝ) ^ (-σ) : ℝ) * cexp (-(y * Real.log n : ℝ) * I) := by
        rw [Real.rpow_def_of_pos o, Complex.ofReal_exp, ← L7]
        congr 1; push_cast; ring
      rw [h4, ← mul_assoc, ← L4, Complex.mul_re, N2, Complex.ofReal_im,
        aC, aO, show -(y * Real.log n : ℝ) * I = ((-(y * Real.log n) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have l := d 0
    have h1' := d t
    have h2 := d (2 * t)
    simp only [Complex.ofReal_zero, aC, aL, Real.cos_zero, av] at l
    simp only [L4, Complex.ofReal_ofNat] at h2
    rw [l, h1', h2]
    have h5 : 3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * t * Real.log n) =
        2 * (1 + Real.cos (t * Real.log n)) ^ 2 := by
      rw [show 2 * t * Real.log n = 2 * (t * Real.log n) by ring, Real.cos_two_mul]; ring
    have h3 : 3 * (c * (n : ℝ) ^ (-σ)) + 4 * (c * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)) +
        c * (n : ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n) =
        c * (n : ℝ) ^ (-σ) * (2 * (1 + Real.cos (t * Real.log n)) ^ 2) := by
      rw [← h5]; ring
    rw [h3]
    exact Z7 (Z7 hc (O1 o.le _)) (by positivity)

lemma r3 {f : ℂ → ℂ} {t : ℝ}
    (j : (λ x : ℝ ↦ f (1 + x)) =O[𝓝[>] 0] (λ x : ℝ ↦ (x : ℂ)⁻¹))
    (hd : DifferentiableAt ℂ f (1 + I * t))
    (w : ContinuousAt f (1 + 2 * I * t))
    (d : ∀ x : ℝ, 0 < x → 1 ≤ ‖f (1 + x)‖ ^ 3 * ‖f (1 + x + I * t)‖ ^ 4 * ‖f (1 + x + 2 * I * t)‖) :
    f (1 + I * t) ≠ 0 := by
  intro hz
  have h1 : (λ x : ℝ ↦ f (1 + x + I * t)) =O[𝓝[>] 0] (λ x : ℝ ↦ (x : ℂ)) := by
    have ht : Tendsto (λ x : ℝ ↦ (1 : ℂ) + (x : ℂ) + I * (t : ℂ)) (𝓝[>] 0) (𝓝 (1 + I * t)) := by
      have : Tendsto (λ x : ℝ ↦ (1 : ℂ) + (x : ℂ) + I * (t : ℂ)) (𝓝 0) (𝓝 (1 + I * t)) := by
        simpa using ((tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto 0)).add aj)
      exact this.mono_left nhdsWithin_le_nhds
    have o := hd.hasDerivAt.isBigO_sub.comp_tendsto ht
    refine o.congr (λ x ↦ by simp [hz]) (λ x ↦ by dsimp only [Function.comp_def]; ring)
  have h2 : (λ x : ℝ ↦ f (1 + x + 2 * I * t)) =O[𝓝[>] 0] (λ _ : ℝ ↦ (1 : ℂ)) := by
    have h : Tendsto (λ x : ℝ ↦ f (1 + x + 2 * I * t)) (𝓝[>] 0) (𝓝 (f (1 + 2 * I * t))) := by
      refine w.tendsto.comp ?_
      have : Tendsto (λ x : ℝ ↦ (1 : ℂ) + (x : ℂ) + 2 * I * (t : ℂ)) (𝓝 0) (𝓝 (1 + 2 * I * t)) := by
        simpa using ((tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto 0)).add aj)
      exact this.mono_left nhdsWithin_le_nhds
    exact h.isBigO_one ℂ
  have n : (λ x : ℝ ↦ f (1 + x) ^ 3 * f (1 + x + I * t) ^ 4 * f (1 + x + 2 * I * t)) =O[𝓝[>] 0]
      (λ x : ℝ ↦ ((x : ℂ)⁻¹) ^ 3 * (x : ℂ) ^ 4 * 1) :=
    ((j.pow 3).mul (h1.pow 4)).mul h2
  have hmul' : (λ x : ℝ ↦ ‖f (1 + x)‖ ^ 3 * ‖f (1 + x + I * t)‖ ^ 4 * ‖f (1 + x + 2 * I * t)‖) =O[𝓝[>] 0]
      (λ x : ℝ ↦ x) := by
    have l := n.norm_norm
    refine l.congr' (Eventually.of_forall λ x ↦ by simp only [ac, bv]) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [av, ac, bv, bw, L9, J9 hx.le]
    field_simp [hx.ne']
  have e : Tendsto (λ x : ℝ ↦ ‖f (1 + x)‖ ^ 3 * ‖f (1 + x + I * t)‖ ^ 4 * ‖f (1 + x + 2 * I * t)‖)
      (𝓝[>] 0) (𝓝 0) :=
    hmul'.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  have v : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖f (1 + x)‖ ^ 3 * ‖f (1 + x + I * t)‖ ^ 4 * ‖f (1 + x + 2 * I * t)‖ < 1 :=
    e.eventually (Iio_mem_nhds bp)
  have u : ∀ᶠ x : ℝ in 𝓝[>] 0, (0 : ℝ) < x := self_mem_nhdsWithin
  obtain ⟨x, r, h0⟩ := (u.and v).exists
  linarith [d x r]

end DedekindLogDeriv

section ExplicitFormulaGRH

open Complex NumberField NumberField.InfinitePlace Set Filter Asymptotics MeasureTheory Metric
open scoped Topology NumberField ComplexConjugate Real

section RegularZeta
variable (K : Type) [Field K] [NumberField K]

lemma C0 : Γ K 0 = 0 := by
  have h := Fintype.card_pos (α := IP K)
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at h
  have e : Gammaℝ 0 = 0 := by simp [Gammaℝ_def]
  have j : Gammaℂ 0 = 0 := by simp [Gammaℂ_def]
  by_cases d : nrRealPlaces K = 0
  · have l : nrComplexPlaces K ≠ 0 := by omega
    simp [Γ, e, j, d, l]
  · simp [Γ, e, d]

def n5 : ℂ → ℂ := dslope (λ s ↦ (Γ K s)⁻¹) 0

lemma C7 : Differentiable ℂ (n5 K) :=
  differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 (m0 K).differentiableOn)

lemma o5 (s : ℂ) : s * n5 K s = (Γ K s)⁻¹ := by
  simpa [n5, C0, smul_eq_mul] using sub_smul_dslope (λ z ↦ (Γ K z)⁻¹) 0 s

def a6 (s : ℂ) : ℂ := n5 K s * (a9 K).xi s

lemma f9 : Differentiable ℂ (a6 K) :=
  (C7 K).mul (a9 K).entire

def j8 (s : ℂ) : ℂ := a6 K s / (s - 1)

lemma o6 {s : ℂ} (d : s ≠ 1) : a6 K s = (s - 1) * j8 K s := by
  unfold j8; field_simp [bb.2 d]

lemma j6 : ERH.IsDedekindZeta K (j8 K) := by
  refine ⟨(f9 K).differentiableOn.div (differentiable_id.sub_const _).differentiableOn
    (λ s d ↦ bb.2 d), λ s d ↦ ?_⟩
  have hs' : s ≠ 1 := λ e ↦ by simp [e] at d
  rw [j8, a6, (a9 K).series s d, div_eq_iff (bb.2 hs')]
  calc _ = (s * n5 K s) * Γ K s * ((s - 1) * dedekindZeta K s) := by ring
    _ = _ := by rw [o5, aG (f0 K (by linarith))]; ring

lemma z7 : a6 K 1 ≠ 0 := by
  have h := o5 K 1; rw [ad] at h
  rw [a6, h]
  exact ae (br (f0 K (by norm_num))) (g5 K)

lemma f1 (r : EH K) {s : ℂ} (hs : 1 / 2 < s.re) :
    a6 K s ≠ 0 := by
  by_cases he : s = 1
  · exact he ▸ z7 K
  rw [o6 K he]
  refine ae (bb.2 he) ?_
  have d := j6 K
  rcases lt_trichotomy s.re 1 with h | h | h
  · exact λ hz ↦ hs.ne' (r _ d s (by linarith) h hz)
  · have o : s = 1 + I * s.im := by conv_lhs => rw [← re_add_im s, h, ofReal_one, Z9]
    have l : s.im ≠ 0 := λ hz ↦ he (by simpa [hz] using o)
    rw [o]
    refine r3 ?_
      (d.1.differentiableAt (isOpen_compl_singleton.mem_nhds (by simp [l])))
      (d.1.differentiableAt (isOpen_compl_singleton.mem_nhds (by simp [l]))).continuousAt ?_
    · have w : Tendsto (λ x : ℝ ↦ a6 K (1 + x)) (𝓝[>] 0) (𝓝 (a6 K 1)) :=
        ((f9 K 1).continuousAt.tendsto).comp
          ((by simpa [Pi.add_def] using (continuous_const.add Complex.continuous_ofReal).tendsto (0 : ℝ) :
            Tendsto (λ x : ℝ ↦ (1 : ℂ) + x) (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds)
      have e : ∀ᶠ x : ℝ in 𝓝[>] 0, (x : ℂ) ≠ 0 :=
        eventually_nhdsWithin_of_forall λ x hx ↦ ofReal_ne_zero.2 (mem_Ioi.1 hx).ne'
      have j : (λ x : ℝ ↦ j8 K (1 + x)) =O[𝓝[>] 0] (λ x : ℝ ↦ (1 : ℂ) / (x : ℂ)) := by
        refine (isBigO_mul_iff_isBigO_div e).1 ((w.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl)
        filter_upwards [e] with x hx
        rw [o6 K (by simpa using hx : (1 : ℂ) + x ≠ 1)]; simp
      simpa only [bo] using j
    · intro x hx
      have n := q6 K (1 + x) s.im (by linarith)
      push_cast at n
      have v : 1 < (1 + (x : ℂ)).re := by simp [hx]
      have h2 : 1 < (1 + (x : ℂ) + (s.im : ℂ) * I).re := by simpa using hx
      have u : 1 < (1 + (x : ℂ) + 2 * (s.im : ℂ) * I).re := by simpa [mul_re] using hx
      rw [show (1 : ℂ) + (x : ℂ) + I * (s.im : ℂ) = 1 + x + (s.im : ℂ) * I by ring,
        show (1 : ℂ) + (x : ℂ) + 2 * I * (s.im : ℂ) = 1 + x + 2 * (s.im : ℂ) * I by ring]
      simpa only [d.2 _ v, d.2 _ h2, d.2 _ u] using n
  · rw [d.2 s h]; exact j7 K h

lemma B1 {s : ℂ} (d : s ≠ 1) (h : a6 K s ≠ 0) :
    -logDeriv (j8 K) s = 1 / (s - 1) - logDeriv (a6 K) s := by
  have j := f9 K s
  change -logDeriv (λ w : ℂ ↦ a6 K w / (w - 1)) s = _
  rw [logDeriv_div (g := λ w : ℂ ↦ w - 1) s h (bb.2 d) j (differentiableAt_id.sub_const 1)]
  have e : logDeriv (λ w : ℂ ↦ w - 1) s = 1 / (s - 1) :=
    Z4 (λ v : ℂ ↦ v / (s - 1)) ((hasDerivAt_id s).sub_const 1).deriv
  rw [e]; ring

end RegularZeta

lemma p5 (s : ℂ) : ‖Gammaℝ (conj s)‖ = ‖Gammaℝ s‖ := by
  simp only [Gammaℝ_def, ac, I4 Real.pi_pos]
  rw [show conj s / 2 = conj (s / 2) by rw [map_div₀, map_ofNat], Gamma_conj, norm_conj]; simp

lemma w9 (s : ℂ) : ‖Gammaℂ (conj s)‖ = ‖Gammaℂ s‖ := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one, ← Gammaℝ_mul_Gammaℝ_add_one, show conj s + 1 = conj (s + 1) by simp]
  simp only [ac, p5]

lemma x0 {s : ℂ} (d : s.re = -(1 / 2 : ℝ)) :
    ‖Gammaℝ (1 - s)‖ = ‖Gammaℝ s‖ * (‖s‖ / (2 * π)) ∧
    ‖Gammaℂ (1 - s)‖ = ‖Gammaℂ s‖ * (‖s‖ / (2 * π)) * (‖s + 1‖ / (2 * π)) := by
  have j : 1 - s = conj (s + 2) := by apply Complex.ext <;> simp [d]; ring
  have e : s ≠ 0 := λ h ↦ by simp [h] at d
  have l : s + 1 ≠ 0 := λ h ↦ by have := Z4 re h; norm_num [d] at this
  rw [j, p5, w9, Gammaℝ_add_two e,
    show s + 2 = s + 1 + 1 by ring, Gammaℂ_add_one l, Gammaℂ_add_one e]
  simp only [ac, aJ, norm_ofNat, U8 Real.pi_pos.le]
  constructor <;> ring

lemma r4 (K : Type) [Field K] [NumberField K] {s : ℂ} (d : s.re = -(1 / 2 : ℝ)) :
    ‖Γ K (1 - s)‖ = ‖Γ K s‖ * (discr K).natAbs *
      (‖s‖ / (2 * π)) ^ nrRealPlaces K *
      (‖s‖ / (2 * π) * (‖s + 1‖ / (2 * π))) ^ nrComplexPlaces K := by
  obtain ⟨j, e⟩ := x0 d
  simp only [Γ, ac, bv, j, e, aQ, norm_exp, mul_re, ofReal_re,
    ofReal_im, al, aO, sub_re, one_re, d]
  have h : 0 < ((discr K).natAbs : ℝ) := by exact_mod_cast Q1.2 (I5 K)
  rw [show (1 - -(1 / 2 : ℝ)) * (Real.log (discr K).natAbs / 2) =
    (-(1 / 2 : ℝ)) * (Real.log (discr K).natAbs / 2) + Real.log (discr K).natAbs by ring,
    N7, W9 h]; ring

lemma C1 (K : Type) [Field K] [NumberField K] {s : ℂ} (d : s.re = -(1 / 2 : ℝ)) :
    ‖a6 K s‖ = ‖s - 1‖ * ‖dedekindZeta K (1 - s)‖ * (discr K).natAbs *
      (‖s‖ / (2 * π)) ^ nrRealPlaces K *
      (‖s‖ / (2 * π) * (‖s + 1‖ / (2 * π))) ^ nrComplexPlaces K := by
  have j : 1 < (1 - s).re := by rw [sub_re, one_re, d]; norm_num
  have l : Γ K s ≠ 0 := λ hz ↦ by
    have H := r4 K d
    rw [hz, norm_zero, aC, aC, aC, norm_eq_zero] at H
    exact f0 K (zero_lt_one.trans j) H
  have e := (a9 K).reflect s
  rw [(a9 K).series _ j] at e
  have n : a6 K s = (s - 1) * dedekindZeta K (1 - s) * Γ K (1 - s) / Γ K s := by
    rw [a6, ← e]
    have h := o5 K s
    field_simp [l] at h ⊢
    linear_combination (s - 1) * dedekindZeta K (1 - s) * Γ K (1 - s) * h
  rw [n, aJ, ac, ac, r4 K d]
  field_simp [norm_ne_zero_iff.2 l]

lemma y3 (K : Type) [Field K] [NumberField K] {s : ℂ}
    (n : s.re = -(1 / 2 : ℝ) ∨ s.re = 7 / 2) :
    ‖a6 K s‖ ≤ rexp (a1 * finrank ℚ K) *
      (discr K).natAbs * ‖s + 2‖ ^ (finrank ℚ K + 1) := by
  let B := rexp (a1 * finrank ℚ K)
  have r {w : ℂ} (hw : 3 / 2 ≤ w.re) : ‖dedekindZeta K w‖ ≤ B :=
    (Real.log_le_iff_le_exp (norm_pos_iff.2 (j7 K (by linarith)))).1
      ((ao _).trans (j0 K hw))
  let d := ‖s + 2‖
  have hD : 1 ≤ ((discr K).natAbs : ℝ) := by
    exact_mod_cast N1.2 (P4.2 (I5 K))
  have j (a : ℝ) : ‖s + (a : ℂ)‖ ^ 2 = (s.re + a) ^ 2 + s.im ^ 2 := by
    rw [V1, S7]; simp [pow_two]
  have hd : 1 ≤ d := by
    have h := I3 (s + 2); simp only [add_re, re_ofNat] at h
    rcases n with h' | h' <;> dsimp [d] <;> linarith [(ao _).trans h]
  have u : ‖s - 1‖ ≤ d := by
    apply (sq_le_sq₀ (Z5 _) (Z5 _)).1
    have h := j (-1); simp only [ofReal_neg, ofReal_one, ← sub_eq_add_neg] at h
    have h' := j 2; norm_num only [ofReal_ofNat] at h'
    change ‖s - 1‖ ^ 2 ≤ ‖s + 2‖ ^ 2; rw [h, h']
    rcases n with e | e <;> norm_num [e]
  rcases n with h | h
  · have l (a : ℝ) (ha : a = 0 ∨ a = 1) : ‖s + (a : ℂ)‖ / (2 * π) ≤ d := by
      have h' : ‖s + (a : ℂ)‖ ≤ d := by
        apply (sq_le_sq₀ (Z5 _) (Z5 _)).1
        have o := j a; have h2 := j 2; norm_num only [ofReal_ofNat] at h2
        change ‖s + (a : ℂ)‖ ^ 2 ≤ ‖s + 2‖ ^ 2; rw [o, h2, h]
        rcases ha with rfl | rfl <;> norm_num
      exact (bd (Z5 _) (by linarith [U0])).trans h'
    have o : ‖s‖ / (2 * π) ≤ d := by simpa using l 0 (Or.inl rfl)
    have h1 : ‖s + 1‖ / (2 * π) ≤ d := by simpa using l 1 (Or.inr rfl)
    rw [C1 K h]; change _ ≤ B * _ * d ^ _
    rw [← card_add_two_mul_card_eq_rank, bn, pow_add, pow_mul, pow_two]
    calc _ ≤ d * B * (discr K).natAbs * d ^ nrRealPlaces K * ((d * d) ^ nrComplexPlaces K) := by
          gcongr; exact r (by simp [h]; norm_num)
      _ = _ := by ring
  · have v : s ≠ 1 := λ e ↦ by norm_num [e] at h
    rw [o6 K v, (j6 K).2 s (by linarith), ac]; change _ ≤ B * _ * d ^ _
    have hp : d ≤ d ^ (finrank ℚ K + 1) := by
      simpa using pow_le_pow_right₀ hd (show 1 ≤ finrank ℚ K + 1 by omega)
    calc _ ≤ d ^ (finrank ℚ K + 1) * B :=
          aA (u.trans hp) (r (by linarith)) (Z5 _) (by positivity)
      _ ≤ _ := by
          have := Z2 hD (J8 (a1 * finrank ℚ K)).le
          nlinarith [Z3 this (bu (Z5 (s + 2)) (finrank ℚ K + 1))]

lemma z8 {z : ℂ} (d : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Gamma_eq_integral d, GammaIntegral, Real.Gamma_eq_integral d]
  refine (I1 _).trans (le_of_eq (H7 J5 λ x hx ↦ ?_))
  rw [ac, U8 (J8 _).le, I4 hx]; simp

lemma C2 (z : ℂ) : ‖sin z‖ ≤ rexp |z.im| := by
  rw [Complex.sin, aJ, ac, norm_I, av, Complex.norm_ofNat]
  refine (az (by norm_num : (0 : ℝ) < 2)).2 ((norm_sub_le ..).trans ?_)
  simp only [norm_exp, mul_I_re, neg_im, neg_neg]
  linarith [M5.2 (ao z.im), M5.2 (neg_le_abs z.im)]

lemma z9 :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 7 / 2 →
      1 ≤ |z.im| → ‖(Gamma z)⁻¹‖ ≤ C * rexp (π * |z.im|) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 6)).exists_bound_of_continuousOn
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono λ x hx ↦ aI bp hx.1)
  refine ⟨max 1 B, aU .., λ z ha hb ht ↦ ?_⟩
  have d (k : ℕ) : ‖Gamma ((k : ℂ) - z)‖ ≤ ‖Gamma ((k + 1 : ℂ) - z)‖ := by
    have hk : 1 ≤ ‖(k : ℂ) - z‖ := ht.trans (by simpa using abs_im_le_norm ((k : ℂ) - z))
    have l : (k : ℂ) - z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    rw [show (k + 1 : ℂ) - z = ((k : ℂ) - z) + 1 by ring, Gamma_add_one _ l, ac]
    simpa using Z3 hk (Z5 (Gamma ((k : ℂ) - z)))
  have hj : ‖Gamma (1 - z)‖ ≤ ‖Gamma (5 - z)‖ := by
    have r := d 1; have v := d 2; have n := d 3; have o := d 4
    norm_num at r v n o; exact r.trans (v.trans (n.trans o))
  have u : (5 - z).re ∈ Icc (1 : ℝ) 6 := by simp only [sub_re, re_ofNat, mem_Icc]; constructor <;> linarith
  have hg := (z8 (z := 5 - z) (by linarith [u.1])).trans ((ao _).trans (hB _ u))
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have w : sin (π * z) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]; intro k h
    have j := Z4 Complex.im h; simp at j; norm_num [j] at ht
  have h := Complex.Gamma_mul_Gamma_one_sub z
  have l := (mul_ne_zero_iff.1 (h ▸ div_ne_zero hπ w)).1
  have j : (Gamma z)⁻¹ = Gamma (1 - z) * sin (π * z) / π := by
    have he' := (eq_div_iff w).1 h
    field_simp [hπ, l]; rw [Z9 (π : ℂ) z] at he'; linear_combination -he'
  have e := C2 (π * z)
  simp [abs_of_pos Real.pi_pos] at e
  rw [j, aJ, ac, U8 Real.pi_pos.le]
  exact (bd (by positivity) (by linarith [U0])).trans
    (aA (hj.trans (hg.trans (aX ..))) e (Z5 _) (by positivity))

def θ (f : ℂ → ℂ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 7 / 2 → 2 ≤ |z.im| →
    ‖f z‖ ≤ rexp (A * (1 + |z.im|))

lemma θ.bdd {f : ℂ → ℂ} (C : ℝ)
    (h : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 7 / 2 → 2 ≤ |z.im| → ‖f z‖ ≤ C) : θ f :=
  ⟨|C|, af _, λ z ha hb ht ↦ (h _ ha hb ht).trans (by
    linarith [N3 (|C| * (1 + |z.im|)), ao C, Z7 (af C) (af z.im)])⟩

lemma θ.mul {f g : ℂ → ℂ} (d : θ f) (e : θ g) :
    θ (λ z ↦ f z * g z) := by
  obtain ⟨A, j, d⟩ := d; obtain ⟨B, h, e⟩ := e
  refine ⟨A + B, by positivity, λ z ha hb ht ↦ ?_⟩
  rw [ac, add_mul, N7]
  exact aA (d _ ha hb ht) (e _ ha hb ht) (Z5 _) (J8 _).le

lemma θ.add {f g : ℂ → ℂ} (d : θ f) (e : θ g) :
    θ (λ z ↦ f z + g z) := by
  obtain ⟨A, l, d⟩ := d; obtain ⟨B, j, e⟩ := e
  refine ⟨max A B + 1, by positivity, λ z ha hb ht ↦ ?_⟩
  let u := 1 + |z.im|
  have r : 1 ≤ u := by dsimp [u]; linarith
  have h : 2 ≤ rexp u := by linarith [N3 u]
  change _ ≤ rexp ((max A B + 1) * u); rw [add_mul, ad, N7]
  have n := (d _ ha hb ht).trans (M5.2 (Z3 (aU A B) (by linarith : 0 ≤ u)))
  have o := (e _ ha hb ht).trans (M5.2 (Z3 (aX A B) (by linarith : 0 ≤ u)))
  linarith [norm_add_le (f z) (g z), Z2 h (J8 (max A B * u)).le]

lemma θ.pow {f : ℂ → ℂ} (d : θ f) (n : ℕ) : θ (λ z ↦ f z ^ n) := by
  induction n with
  | zero => exact θ.bdd 1 (by simp)
  | succ n ih => simpa only [bn] using ih.mul d

lemma t2 (j : ℝ) (l : j ∈ Icc (0 : ℝ) 1) : θ (λ z ↦ (Gammaℝ (z + j))⁻¹) := by
  obtain ⟨C, r, h⟩ := z9
  let D := π ^ (3 : ℝ) * C
  have n : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D + π, by positivity, λ z ha hb ht ↦ ?_⟩
  let w := z + (j : ℂ)
  have d : -(1 / 2 : ℝ) ≤ w.re ∧ w.re ≤ 9 / 2 := by simp only [w, add_re, ofReal_re]; constructor <;> linarith [l.1, l.2]
  have e : w.im = z.im := by simp [w]
  have o := h (w / 2) (by rw [div_ofNat_re]; linarith [d.1]) (by rw [div_ofNat_re]; linarith [d.2])
    (by rw [div_ofNat_im, e, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]; linarith)
  change ‖(Gammaℝ w)⁻¹‖ ≤ _
  rw [Gammaℝ_def, mul_inv_rev, ac, bw, bw, I4 Real.pi_pos,
    div_ofNat_re, neg_re, neg_div, S4 Real.pi_pos.le, inv_inv]
  rw [bw, div_ofNat_im, e, abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at o
  calc _ ≤ (C * rexp (π * (|z.im| / 2))) * π ^ (3 : ℝ) := by
        gcongr; · linarith [U0]
        · linarith [d.2]
    _ = D * rexp (π * (|z.im| / 2)) := by ring
    _ ≤ rexp (D * (1 + |z.im|)) * rexp (π * (1 + |z.im|)) := by
        gcongr
        · linarith [N3 (D * (1 + |z.im|)), Z7 n (af z.im)]
        · linarith
    _ = _ := by rw [← N7, add_mul]

lemma s5 (K : Type) [Field K] [NumberField K] : θ (a6 K) := by
  let P := c2 K
  obtain ⟨M, w⟩ := o4 K (-(1 / 2)) (7 / 2)
  have v : θ P.Λ₀ := θ.bdd M (λ z ha hb _ ↦ w z ha hb)
  have e (a : ℂ) : θ (λ _ ↦ a) := θ.bdd ‖a‖ (by simp)
  have n : θ (λ z ↦ z) := ⟨4, by norm_num, λ z ha hb _ ↦ (norm_le_abs_re_add_abs_im _).trans (by
    have h : |z.re| ≤ 4 := aR.2 ⟨by linarith, by linarith⟩
    linarith [N3 (4 * (1 + |z.im|))])⟩
  have r : θ (a9 K).xi := by
    change θ (λ s ↦ s * (s - 1) * P.Λ₀ s + P.f₀)
    simpa only [sub_eq_add_neg] using ((n.mul (n.add (e (-1)))).mul v).add (e P.f₀)
  let d := Real.log (discr K).natAbs / 2
  have l : θ (λ z : ℂ ↦ (cexp (z * (d : ℂ)))⁻¹) :=
    θ.bdd (rexp (4 * |d|)) λ z ha hb _ ↦ by
      rw [← Complex.exp_neg, norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, al, aO]
      exact M5.2 ((neg_le_abs _).trans (by rw [abs_mul]; gcongr; exact aR.2 ⟨by linarith, by linarith⟩))
  have o : θ (λ z ↦ (Gammaℝ z)⁻¹) := by simpa using t2 0 (by norm_num)
  have hC : θ (λ z ↦ (Gammaℂ z)⁻¹) := by
    simpa only [ofReal_one, Gammaℝ_mul_Gammaℝ_add_one, ← mul_inv] using o.mul (t2 1 (by norm_num))
  have j : θ (λ z ↦ (Γ K z)⁻¹) := by
    simpa only [Γ, mul_inv, inv_pow, d] using (l.mul (o.pow (nrRealPlaces K))).mul (hC.pow (nrComplexPlaces K))
  obtain ⟨A, hA, h⟩ := j
  refine θ.mul (f := n5 K) (g := (a9 K).xi) ⟨A, hA, λ z ha hb ht ↦ ?_⟩ r
  have h1 : 1 ≤ ‖z‖ := by linarith [abs_im_le_norm z]
  have u := Z4 norm (o5 K z); rw [ac] at u
  exact (show ‖n5 K z‖ ≤ ‖z‖ * ‖n5 K z‖ by simpa using Z3 h1 (Z5 _)).trans
    (u ▸ h z ha hb ht)

lemma y4 (K : Type) [Field K] [NumberField K] {s : ℂ}
    (u : -(1 / 2 : ℝ) ≤ s.re) (hb : s.re ≤ 7 / 2) :
    ‖a6 K s‖ ≤ rexp (a1 * finrank ℚ K) *
      (discr K).natAbs * ‖s + 2‖ ^ (finrank ℚ K + 1) := by
  let n := finrank ℚ K + 1
  let F := λ z : ℂ ↦ a6 K z / (z + 2) ^ n
  have d (z : ℂ) (hz : -(1 / 2 : ℝ) ≤ z.re) : 1 ≤ ‖z + 2‖ := by
    have h := (ao _).trans (I3 (z + 2)); simp only [add_re, re_ofNat] at h; linarith
  have o (z : ℂ) (hz : -(1 / 2 : ℝ) ≤ z.re) : DifferentiableAt ℂ F z :=
    (f9 K z).div (by fun_prop) (ag n (norm_ne_zero_iff.1 (by linarith [d z hz])))
  have v : DiffContOnCl ℂ F (re ⁻¹' Ioo (-(1 / 2 : ℝ)) (7 / 2)) :=
    ⟨λ z hz ↦ (o z hz.1.le).differentiableWithinAt, by
      rw [closure_preimage_re, closure_Ioo (by norm_num)]
      exact λ z hz ↦ (o z hz.1).continuousAt.continuousWithinAt⟩
  obtain ⟨A, r, w⟩ := s5 K
  have e (z : ℂ) (hz : z.re = -(1 / 2 : ℝ) ∨ z.re = 7 / 2) :
      ‖F z‖ ≤ rexp (a1 * finrank ℚ K) * (discr K).natAbs := by
    have l : -(1 / 2 : ℝ) ≤ z.re := by rcases hz with h | h <;> norm_num [h]
    rw [show ‖F z‖ = ‖a6 K z‖ / ‖z + 2‖ ^ n by simp [F], az (aP (by linarith [d z l]) _)]
    exact y3 K hz
  have h := PhragmenLindelof.vertical_strip v (C := rexp (a1 * finrank ℚ K) * (discr K).natAbs)
    (by
      refine ⟨1 / 2, by linarith [U0], 3 * A, IsBigO.of_bound 1 ?_⟩
      rw [eventually_inf_principal, eventually_comap]
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht z he hz
      change |z.im| = t at he; subst t
      have j := d z hz.1.le
      change ‖a6 K z / (z + 2) ^ n‖ ≤ 1 * ‖rexp _‖
      rw [aJ, bv, J9 (J8 _).le, ad]
      refine ((bd (Z5 _) (one_le_pow₀ j)).trans (w z hz.1.le hz.2.le ht)).trans (M5.2 ?_)
      have h' := N3 (1 / 2 * |z.im|)
      nlinarith [Z2 h' r, Z7 r (af z.im)])
    (λ z h ↦ e z (Or.inl h)) (λ z h ↦ e z (Or.inr h)) u hb
  change ‖a6 K s / (s + 2) ^ n‖ ≤ _ at h
  rwa [aJ, bv, az (aP (by linarith [d s u]) _)] at h

lemma B2 {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (v : 0 < R) (o : r < R) (hf : DifferentiableOn ℂ f (ball z₀ R))
    (l : ∀ w ∈ ball z₀ R, (f w).re ≤ M) (u : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have h : z - z₀ ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; exact aD u o
  set g : ℂ → ℂ := λ w ↦ f (z₀ + w) - f z₀
  have e : DifferentiableOn ℂ g (ball (0 : ℂ) R) :=
    (hf.comp ((differentiableOn_const z₀).fun_add differentiableOn_id) λ w hw ↦ by
      simpa [mem_ball, dist_eq_norm] using hw).sub (differentiableOn_const (f z₀))
  have hε : ∀ ε : ℝ, 0 < ε → ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := λ ε hε0 ↦ by
    have hA : 0 ≤ M - (f z₀).re := bh.2 (l z₀ (mem_ball_self v))
    have hM' : 0 < M - (f z₀).re + ε := by linarith
    have j : MapsTo g (ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := λ w hw ↦ by
      have hw' : z₀ + w ∈ ball z₀ R := by
        rw [mem_ball, dist_zero_right] at hw; rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hw
      show (f (z₀ + w) - f z₀).re ≤ _; rw [sub_re]; linarith [l (z₀ + w) hw']
    have n := Complex.borelCaratheodory_zero hM' e j v h (by simp [g])
    rw [show g (z - z₀) = f z - f z₀ by simp [g]] at n
    refine n.trans ?_
    have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
      rw [ah (by linarith) (by linarith)]; nlinarith [Z5 (z - z₀)]
    have h2 := Z2 h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
    linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
        2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
      show 2 * (M - (f z₀).re + ε) * (r / (R - r)) = (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
  by_contra hlt; push Not at hlt
  set d : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have h4 : 0 ≤ r := le_trans (Z5 (z - z₀)) u
  have h3 : 0 ≤ 2 * r / (R - r) := aS (by linarith) (by linarith)
  set ε : ℝ := d / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by dsimp [ε, d]; positivity
  have h0 : (2 * r / (R - r)) * ε ≤ d / 2 := by
    dsimp only [ε]; rw [mul_div_assoc', ah (by positivity) bC]; nlinarith [show 0 < d by linarith]
  linarith [hε ε hε0, show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
    (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]

lemma s6 {h : ℂ → ℂ} {d : ℂ} {r : ℝ} (hr : 0 < r)
    (u : DifferentiableOn ℂ h (ball d r)) (j : ∀ z ∈ ball d r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L d = 0 ∧ (∀ z ∈ ball d r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ ball d r, cexp (L z) = h z / h d) := by
  have hH : DifferentiableOn ℂ (λ z ↦ deriv h z / h z) (ball d r) := (u.deriv isOpen_ball).div u j
  obtain ⟨L, n, e⟩ := hH.isExactOn_ball.with_val_at d 0
  refine ⟨L, n, e, λ z hz ↦ ?_⟩
  set q : ℂ → ℂ := λ w ↦ h w * cexp (-L w)
  have o : ∀ w ∈ ball d r, HasDerivAt q 0 w := λ w hw ↦ by
    have l := (u.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    refine (l.mul (e w hw).neg.cexp).congr_deriv ?_
    have h2 := j w hw; field_simp [h2]; ring
  have h1 : q z = q d :=
    (convex_ball d r).is_const_of_fderivWithin_eq_zero
      (λ w hw ↦ ((o w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
      (λ w hw ↦ by rw [fderivWithin_of_isOpen isOpen_ball hw, ((o w hw).hasFDerivAt.restrictScalars ℝ).fderiv]; simp)
      hz (mem_ball_self hr)
  have h0 := j d (mem_ball_self hr)
  have v : h z = h d * cexp (L z) := by
    calc h z = q z * cexp (L z) := by dsimp [q]; rw [mul_assoc, ← L7, bx, Complex.exp_zero, av]
      _ = h d * cexp (L z) := by rw [h1]; simp [q, n]
  rw [v, mul_div_cancel_left₀ _ h0]

lemma t5 {h : ℂ → ℂ} {c z : ℂ} {M R e : ℝ}
    (u : 0 < e) (r : 0 < R) (hz : dist z c ≤ R - 2 * e)
    (hd : DifferentiableOn ℂ h (ball c R)) (hn : ∀ w ∈ ball c R, h w ≠ 0)
    (hM : ∀ w ∈ ball c R, Real.log ‖h w / h c‖ ≤ M) :
    ‖deriv h z / h z‖ ≤ 2 * R * M / e ^ 2 := by
  obtain ⟨L, v, hL, h2⟩ := s6 r hd hn
  have n : DifferentiableOn ℂ L (ball c R) := λ w hw ↦ (hL w hw).differentiableAt.differentiableWithinAt
  have o (w : ℂ) (hw : w ∈ ball c R) : (L w).re ≤ M := by
    simpa only [← h2 w hw, M7, R5] using hM w hw
  have h1 : 0 ≤ M := by simpa only [v, zero_re] using o c (mem_ball_self r)
  have d : closedBall z e ⊆ ball c R := λ w hw ↦ by
    rw [mem_ball]; linarith [dist_triangle w z c, mem_closedBall.1 hw]
  have j (w : ℂ) (hw : w ∈ sphere z e) : ‖L w‖ ≤ 2 * R * M / e := by
    have hw' : ‖w - c‖ ≤ R - e := by rw [← dist_eq_norm]; linarith [dist_triangle w z c, mem_sphere.1 hw]
    have l := B2 r (by linarith : R - e < R) n o hw'
    rw [v, aO, zero_re, aO, sub_sub_cancel] at l
    exact l.trans (by rw [aM]; exact Z6 (Z3 (by linarith) h1) u.le)
  have l := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le u (n.diffContOnCl_ball d) j
  rw [(hL _ (d (mem_closedBall_self u.le))).deriv] at l
  simpa only [div_div, pow_two] using l

def v6 (K : Type) [Field K] [NumberField K] (t : ℝ) : ℝ :=
  2 * a1 * finrank ℚ K + Real.log (discr K).natAbs + (finrank ℚ K + 1 : ℝ) * Real.log (|t| + 6)

lemma u7 (K : Type) [Field K] [NumberField K]
    (o : EH K) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ∀ w ∈ ball (2 + (t : ℂ) * I) (3 / 2 - δ / 2),
      Real.log ‖a6 K w / a6 K (2 + (t : ℂ) * I)‖ ≤ v6 K t := by
  let c : ℂ := 2 + (t : ℂ) * I
  have d : c.re = 2 := by simp [c]
  have r : c.im = t := by simp [c]
  intro w hw
  have hh : ‖w - c‖ < 3 / 2 - δ / 2 := by simpa only [c, ← dist_eq_norm] using mem_ball.1 hw
  have j := I3 (w - c); rw [sub_re, d] at j
  have u : 1 / 2 < w.re := by linarith [(aR.1 j).1]
  have h0 : w.re ≤ 7 / 2 := by linarith [(aR.1 j).2]
  have h4 := y4 K (s := w) (by linarith) h0
  have e := norm_pos_iff.2 (f1 K o u)
  have n := norm_pos_iff.2 (f1 K o (s := c) (by rw [d]; norm_num))
  have hn : ‖w + 2‖ ≤ |t| + 6 := by
    have h1 := norm_add_le (w - c) (c + 2); rw [show w - c + (c + 2) = w + 2 by ring] at h1
    have v := norm_le_abs_re_add_abs_im (c + 2)
    simp only [add_re, re_ofNat, d, add_im, im_ofNat, aL, r] at v; norm_num at v; linarith
  have hD : (0 : ℝ) < (discr K).natAbs := by exact_mod_cast Q1.2 (I5 K)
  have l := M0 e (h4.trans (Z2 (pow_le_pow_left₀ (Z5 _) hn _) (by positivity)))
  have ht : 0 < |t| + 6 := by positivity
  rw [T0 (am (J8 _) hD).ne' (aP ht _).ne',
    T0 (J8 _).ne' hD.ne', R5, R4] at l
  have h3 : 1 ≤ ‖c - 1‖ := by have h := I3 (c - 1); norm_num [sub_re, d] at h; exact h
  have h5 := j0 K (s := c) (by rw [d]; norm_num)
  have u1 : -(a1 * finrank ℚ K) ≤ Real.log ‖a6 K c‖ := by
    rw [o6 K (λ he ↦ by simp [he] at d), (j6 K).2 c (by rw [d]; norm_num), ac,
      T0 (by linarith) (norm_ne_zero_iff.2 (j7 K (by rw [d]; norm_num)))]
    linarith [(aR.1 h5).1, L2 h3]
  change Real.log ‖a6 K w / a6 K c‖ ≤ _
  rw [aJ, W8 e.ne' n.ne']
  simp only [Nat.cast_add, Nat.cast_one] at l; dsimp [v6]; linarith

lemma u8 (K : Type) [Field K] [NumberField K]
    (d : EH K) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (s : ℂ) (v : 1 / 2 + δ ≤ s.re) (hr : s.re ≤ 2) :
    ‖logDeriv (a6 K) s‖ ≤ 48 * v6 K s.im / δ ^ 2 := by
  let c : ℂ := 2 + (s.im : ℂ) * I
  have j : c.re = 2 := by simp [c]
  have u : c.im = s.im := by simp [c]
  have h : 0 < 3 / 2 - δ / 2 := by linarith
  have r : dist s c ≤ (3 / 2 - δ / 2) - 2 * (δ / 4) := by
    rw [dist_eq_norm, show s - c = ((s.re - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [j, u],
      norm_real, Q2, abs_of_nonpos (by linarith)]; linarith
  have l (w : ℂ) (hw : w ∈ ball c (3 / 2 - δ / 2)) : a6 K w ≠ 0 := by
    apply f1 K d
    have n := I3 (w - c); rw [sub_re, j, ← dist_eq_norm] at n
    linarith [mem_ball.1 hw, (aR.1 n).1]
  have o := u7 K d hδ s.im
  have e := o c (mem_ball_self h)
  change Real.log ‖a6 K c / a6 K c‖ ≤ _ at e
  rw [bl (l c (mem_ball_self h)), norm_one, W7] at e
  refine (t5 (by linarith : 0 < δ / 4) h r (f9 K).differentiableOn l o).trans ?_
  rw [ah (by positivity) (by positivity)]
  nlinarith [Z7 (Z7 hδ.le (ak δ)) e]

lemma A0 (K : Type) [Field K] [NumberField K] (t : ℝ) :
    v6 K t ≤ (2 * |a1| + 12) * (Real.log (discr K).natAbs + finrank ℚ K) * (1 + |t|) := by
  have h : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast P2 (R := ℚ) (M := K)
  have d : 0 ≤ Real.log (discr K).natAbs := L2
    (by exact_mod_cast N1.2 (P4.2 (I5 K)))
  have e := O2 (show 0 < |t| + 6 by positivity)
  let n : ℝ := finrank ℚ K
  let D := Real.log (discr K).natAbs
  change 2 * a1 * n + D + (n + 1) * Real.log (|t| + 6) ≤ (2 * |a1| + 12) * (D + n) * (1 + |t|)
  calc _ ≤ 2 * |a1| * n + D + (2 * n) * (|t| + 6) := by
        have j : 0 ≤ Real.log (|t| + 6) := L2 (by linarith [af t])
        gcongr <;> first | exact ao _ | linarith
    _ ≤ (2 * |a1| + 12) * (D + n) * (1 + |t|) := by
        nlinarith only [d, af a1, Z7 (af a1) d,
          Z7 d (af t), Z7 (by linarith : 0 ≤ n) (af t),
          Z7 (Z7 (af a1) (by linarith : 0 ≤ D + n)) (af t)]

def e5 (x : ℝ) : ℂ := (Ioc 0 1).indicator (λ t : ℝ ↦ (1 - (t : ℂ)) ^ 2) x
def b7 (s : ℂ) : ℂ := 2 / (s * (s + 1) * (s + 2))
def e6 (x : ℝ) : ℂ := (Ioc 0 1).indicator (λ t : ℝ ↦ (1 - (t : ℂ)) ^ 3 / (3 * t)) x
def b8 (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, f n * (1 - (n : ℝ) / N) ^ 2

lemma v7 (f : ℕ → ℝ) (d : ∀ n, 0 ≤ f n) {x : ℕ} (j : 0 < x) :
    ∑ n ∈ Finset.Icc 1 x, f n ≤ 4 * b8 f (2 * x) := by
  have hx' : 0 < (x : ℝ) := by exact_mod_cast j
  calc _ ≤ ∑ n ∈ Finset.Icc 1 x, 4 * (f n * (1 - (n : ℝ) / (2 * x)) ^ 2) := E2 λ n l ↦ by
        have hn' : (n : ℝ) ≤ x := by exact_mod_cast (Y1.1 l).2
        have h : (n : ℝ) / (2 * x) ≤ 1 / 2 := (az (by positivity)).2 (by linarith)
        have e := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 0 ≤ 1 - (n : ℝ) / (2 * x))).2 (by linarith)
        nlinarith [Z2 e (d n)]
    _ ≤ ∑ n ∈ Finset.Icc 1 (2 * x), 4 * (f n * (1 - (n : ℝ) / (2 * x)) ^ 2) :=
        E3 (G7 (by omega)) (λ n _ _ ↦ by have := d n; positivity)
    _ = _ := by simp [b8, F4]

lemma u9 {s : ℂ} (r : 0 < s.re) : HasMellin e5 s (b7 s) := by
  have j := hasMellin_one_Ioc r
  have n := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
  have o := hasMellin_cpow_Ioc 2 (s := s) (by norm_num; linarith)
  have e := hasMellin_const_smul n.1 (2 : ℂ)
  have d := hasMellin_sub j.1 e.1
  have h := hasMellin_add d.1 o.1
  rw [d.2, j.2, e.2, n.2, o.2] at h
  convert h using 1 <;> first | rfl | skip
  · funext t; by_cases l : t ∈ Ioc (0 : ℝ) 1
    · simp [e5, l, smul_eq_mul]; ring
    · simp [e5, l]
  · have w : s ≠ 0 := I2 r
    have v : s + 1 ≠ 0 := I2 (by simp; linarith)
    have u : s + 2 ≠ 0 := I2 (by simp; linarith)
    simp only [b7, smul_eq_mul]; field_simp; ring

lemma i8 : VerticalIntegrable b7 2 := by
  let z (y : ℝ) := (2 : ℂ) + (y : ℂ) * I
  have l (y : ℝ) : (z y).re = 2 := by simp [z]
  have j (y : ℝ) (k : ℕ) : z y + k ≠ 0 := I2 (by simp [l]; positivity)
  refine integrable_inv_one_add_sq.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall λ t ↦ ?_)
  · unfold b7
    refine Continuous.div J3 (by fun_prop) λ y ↦
      ae (ae (I2 (by simp)) (by simpa [z] using j y 1)) (by simpa [z] using j y 2)
  · change ‖2 / (z t * (z t + 1) * (z t + 2))‖ ≤ _
    have h (k : ℕ) : ‖z t + k‖ ^ 2 = (2 + (k : ℝ)) ^ 2 + t ^ 2 := by simp [V1, S7, z]; ring
    have w : ‖z t‖ ^ 2 = 4 + t ^ 2 := by convert h 0 using 1 <;> norm_num
    have o := h 1; have r := h 2; norm_num at o r
    have d : ‖z t‖ ≤ ‖z t + 1‖ := (sq_le_sq₀ (Z5 _) (Z5 _)).1 (by linarith)
    have e : 2 ≤ ‖z t + 2‖ := (sq_le_sq₀ (by norm_num) (Z5 _)).1 (by nlinarith [ak t])
    have n : 0 < ‖z t‖ := norm_pos_iff.2 (I2 (by rw [l]; norm_num))
    have u := n.trans_le d
    have v : 0 < ‖z t + 2‖ := aI (by norm_num : (0 : ℝ) < 2) e
    rw [aJ, norm_ofNat, ac, ac, ← bo, ah (by positivity) (by positivity), ad]
    calc _ ≤ (‖z t‖ * ‖z t‖) * 2 := by nlinarith
      _ ≤ _ := aA (Z2 d n.le) e (by norm_num) (by positivity)

lemma D6 {x : ℝ} (d : 0 < x) : mellinInv 2 b7 x = e5 x := by
  have e (t : ℝ) : mellin e5 ((2 : ℝ) + (t : ℂ) * I) = b7 ((2 : ℝ) + (t : ℂ) * I) := (u9 (by simp)).2
  have l : VerticalIntegrable (mellin e5) 2 := i8.congr (.of_forall λ t ↦ (e t).symm)
  have j : ContinuousAt e5 x := by
    refine (show Continuous (λ t : ℝ ↦ ((max (1 - t) 0 : ℝ) : ℂ) ^ 2) by fun_prop).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds d] with t n
    by_cases h : t ≤ 1
    · simp [e5, n, h]
    · simp [e5, h, max_eq_right (sub_nonpos.2 (le_of_not_ge h))]
  simpa only [mellinInv, e] using mellinInv_mellin_eq 2 e5 d (u9 (by norm_num : 0 < ((2 : ℝ) : ℂ).re)).1 l j

lemma w2 {s : ℂ} (w : 1 < s.re) : HasMellin e6 s (b7 s / (s - 1)) := by
  have v := hasMellin_cpow_Ioc (-1) (s := s) (by simp; linarith)
  have e := hasMellin_one_Ioc (zero_lt_one.trans w)
  have o := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
  have u := hasMellin_cpow_Ioc 2 (s := s) (by norm_num; linarith)
  have n := hasMellin_const_smul v.1 (1 / 3 : ℂ)
  have j := hasMellin_sub n.1 e.1
  have r := hasMellin_add j.1 o.1
  have l := hasMellin_const_smul u.1 (1 / 3 : ℂ)
  have h := hasMellin_sub r.1 l.1
  rw [r.2, j.2, n.2, v.2, e.2, o.2, l.2, u.2] at h
  convert h using 1 <;> first | rfl | skip
  · funext x; by_cases d : x ∈ Ioc (0 : ℝ) 1
    · have h3 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 d.1.ne'
      simp [e6, d, smul_eq_mul, cpow_neg]; field_simp; ring
    · simp [e6, d]
  · have h0' : s ≠ 0 := I2 (by linarith)
    have h1' : s + 1 ≠ 0 := I2 (by simp; linarith)
    have h2' : s + 2 ≠ 0 := I2 (by simp; linarith)
    have hm' : s - 1 ≠ 0 := I2 (by simp; linarith)
    simp only [b7, smul_eq_mul, ← sub_eq_add_neg]; field_simp; ring

lemma A1 {x : ℝ} (d : 0 < x) : mellinInv 2 (λ s ↦ b7 s / (s - 1)) x = e6 x := by
  let z (t : ℝ) := (2 : ℂ) + (t : ℂ) * I
  have j (t : ℝ) : (z t).re = 2 := by simp [z]
  have e (t : ℝ) : mellin e6 (z t) = b7 (z t) / (z t - 1) := (w2 (by rw [j]; norm_num)).2
  have n : VerticalIntegrable (mellin e6) 2 := by
    have u : AEStronglyMeasurable (λ t : ℝ ↦ b7 (z t) / (z t - 1)) volume := by
      simp only [Z8]
      exact i8.1.mul (show Measurable (λ t : ℝ ↦ (z t - 1)⁻¹) by dsimp [z]; fun_prop).aestronglyMeasurable
    refine i8.norm.mono' (u.congr (Eventually.of_forall λ t ↦ (e t).symm)) (Eventually.of_forall λ t ↦ ?_)
    change ‖mellin e6 (z t)‖ ≤ ‖b7 (z t)‖
    rw [e, aJ]
    exact bd (Z5 _) (by have h := I3 (z t - 1); norm_num [j] at h; exact h)
  have l : ContinuousAt e6 x := by
    refine (ContinuousAt.div (by fun_prop) (by fun_prop)
      (ae (by norm_num) (ofReal_ne_zero.2 d.ne')) :
      ContinuousAt (λ t : ℝ ↦ ((max (1 - t) 0 : ℝ) : ℂ) ^ 3 / (3 * t)) x).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds d] with t o
    by_cases h : t ≤ 1
    · simp [e6, o, h]
    · simp [e6, h, max_eq_right (sub_nonpos.2 (le_of_not_ge h))]
  have r (t : ℝ) : mellin e6 ((2 : ℂ) + (t : ℂ) * I) = _ := e t
  simpa only [mellinInv, r, z, ofReal_ofNat] using mellinInv_mellin_eq 2 e6 d
    (w2 (by norm_num : 1 < ((2 : ℝ) : ℂ).re)).1 n l

lemma x1 (f : ℕ → ℝ) (hf : LSeriesSummable (λ n ↦ (f n : ℂ)) 2) {N : ℕ} (w : 0 < N) :
    (b8 f N : ℂ) = (1 / (2 * π) : ℝ) • ∫ t : ℝ,
      let s := (2 : ℂ) + (t : ℂ) * I
      LSeries (λ n ↦ (f n : ℂ)) s * ((N : ℂ) ^ s * b7 s) := by
  let z (t : ℝ) := (2 : ℂ) + (t : ℂ) * I
  let g (n : ℕ) := (f n : ℂ)
  let K (t : ℝ) := (N : ℂ) ^ (z t) * b7 (z t)
  have hN' : (0 : ℝ) < N := by exact_mod_cast w
  have j (t : ℝ) : (z t).re = 2 := by simp [z]
  have r : Continuous z := by dsimp [z]; fun_prop
  have hK : Integrable K := by
    refine (i8.norm.const_mul ((N : ℝ) ^ 2)).mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall λ t ↦ ?_)
    · dsimp only [K, b7]
      refine (r.const_cpow (.inl (by exact_mod_cast w.ne' : (N : ℂ) ≠ 0))).mul
        (Continuous.div J3 (by dsimp [z]; fun_prop) λ t ↦ ?_)
      refine ae (ae (I2 (by rw [j]; norm_num)) ?_) ?_ <;>
        exact I2 (by norm_num [j])
    · change ‖(N : ℂ) ^ (z t) * b7 (z t)‖ ≤ (N : ℝ) ^ 2 * ‖b7 (z t)‖
      rw [ac, norm_natCast_cpow_of_pos w, j, Real.rpow_two]
  let F (n : ℕ) (t : ℝ) := LSeries.term g (z t) n * K t
  have l (n : ℕ) (t : ℝ) : ‖F n t‖ = ‖LSeries.term g 2 n‖ * ‖K t‖ := by
    simp only [F, ac, M3, j, re_ofNat]
  have hi (n : ℕ) : Integrable (F n) := by
    refine (hK.norm.const_mul ‖LSeries.term g 2 n‖).mono' (AEStronglyMeasurable.mul ?_ hK.1)
      (Eventually.of_forall λ t ↦ (l n t).le)
    by_cases d : n = 0
    · simp [d]; exact aestronglyMeasurable_const
    · refine Continuous.aestronglyMeasurable ?_
      simp only [LSeries.term_of_ne_zero d]
      exact Continuous.div J3 (r.const_cpow (.inl (by exact_mod_cast d : (n : ℂ) ≠ 0)))
        λ _ ↦ cpow_ne_zero_iff.2 (.inl (by exact_mod_cast d))
  have hs : Summable (λ n ↦ ∫ t, ‖F n t‖) := by simp_rw [l, H6]; exact hf.norm.mul_right _
  let A := (1 / (2 * π) : ℝ)
  have e (n : ℕ) : A • (∫ t, F n t) = g n * e5 ((n : ℝ) / N) := by
    by_cases d : n = 0
    · subst n; simp [F, e5]
    have hn' : (0 : ℝ) < n := by exact_mod_cast J7 d
    rw [← D6 (aY hn' hN'), mellinInv, mul_smul_comm]
    change A • _ = A • (g n * _); rw [← H6]; congr 1
    refine integral_congr_ae (Eventually.of_forall λ t ↦ ?_)
    change LSeries.term g (z t) n * ((N : ℂ) ^ z t * _) = g n * (((((n : ℝ) / N : ℝ) : ℂ) ^ (-z t)) * _)
    rw [LSeries.term_of_ne_zero d, ofReal_div, div_cpow_ofReal_nonneg hn'.le hN'.le]
    simp only [ofReal_natCast, cpow_neg, Z8, inv_inv, z, ofReal_ofNat]; ring
  have o := integral_tsum_of_summable_integral_norm hi hs
  have ht (t : ℝ) : ∑' n, F n t = LSeries g (z t) * K t := tsum_mul_right
  simp_rw [ht] at o
  change _ = A • ∫ t, LSeries g (z t) * K t
  simp only [T7] at e ⊢
  rw [← o, ← aa, show (λ n ↦ (A : ℂ) * ∫ t, F n t) = (λ n ↦ g n * e5 ((n : ℝ) / N)) from funext e,
    tsum_eq_sum (s := Finset.Icc 1 N)]
  · simp only [b8, ofReal_sum, ofReal_mul, ofReal_pow, ofReal_sub, ofReal_one, ofReal_div, ofReal_natCast]
    refine E1 rfl λ n d ↦ ?_
    have hn' := Y1.1 d
    have v : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h0 : (n : ℝ) ≤ N := by exact_mod_cast hn'.2
    simp [g, e5, aY v hN', (div_le_one hN').2 h0]
  · intro n d
    have u : (n : ℝ) / N ∉ Ioc 0 1 := λ h ↦ d (Y1.2 ⟨by
      have : (0 : ℝ) < n := (div_pos_iff_of_pos_right hN').1 h.1; exact_mod_cast this,
      by exact_mod_cast (div_le_one hN').1 h.2⟩)
    simp [e5, u]

lemma y5 {f : ℂ → ℂ} {a b C : ℝ} (d : a ≤ b)
    (o : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ f z)
    (e : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖f z‖ ≤ C * (1 + z.im ^ 2)⁻¹) :
    (∫ t : ℝ, f ((b : ℂ) + (t : ℂ) * I)) = ∫ t : ℝ, f ((a : ℂ) + (t : ℂ) * I) := by
  let H (t : ℝ) := ∫ u in a..b, f ((u : ℂ) + (t : ℂ) * I)
  let V (u T : ℝ) := ∫ t in -T..T, f ((u : ℂ) + (t : ℂ) * I)
  have l (T : ℝ) : H (-T) - H T + I * V b T - I * V a T = 0 := by
    let z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * I
    let w : ℂ := (b : ℂ) + (T : ℂ) * I
    have j := integral_boundary_rect_eq_zero_of_differentiableOn f z w λ v h ↦
      (o v (by simpa [z, w, inf_eq_left.2 d, sup_eq_right.2 d] using h.1.1)
        (by simpa [z, w, inf_eq_left.2 d, sup_eq_right.2 d] using h.1.2)).differentiableWithinAt
    simpa [z, w, H, V, smul_eq_mul] using j
  have hi (u : ℝ) (hu : u ∈ Icc a b) : Integrable (λ t : ℝ ↦ f ((u : ℂ) + (t : ℂ) * I)) :=
    (integrable_inv_one_add_sq.const_mul C).mono'
      (continuous_iff_continuousAt.2 λ t ↦ (o _ (by simpa using hu.1) (by simpa using hu.2)).continuousAt.comp
        (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall λ t ↦ by simpa using e ((u : ℂ) + (t : ℂ) * I) (by simpa using hu.1) (by simpa using hu.2))
  have r (T : ℝ) : ‖H T‖ ≤ C * (1 + T ^ 2)⁻¹ * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const λ u hu ↦ by
      rw [uIoc_of_le d] at hu
      simpa using e ((u : ℂ) + (T : ℂ) * I) (by simpa using hu.1.le) (by simpa using hu.2)
  have n : Tendsto (λ T : ℝ ↦ C * (1 + T ^ 2)⁻¹ * |b - a|) atTop (𝓝 0) := by
    have j : Tendsto (λ T : ℝ ↦ (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (λ T : ℝ ↦ by linarith : ∀ T : ℝ, T ^ 2 ≤ 1 + T ^ 2)
        (tendsto_pow_atTop (by decide : 2 ≠ 0)))
    simpa using (j.const_mul C).mul_const |b - a|
  have hp : Tendsto H atTop (𝓝 0) := squeeze_zero_norm r n
  have hm : Tendsto (λ T : ℝ ↦ H (-T)) atTop (𝓝 0) := squeeze_zero_norm (λ T ↦ by simpa using r (-T)) n
  have h (u : ℝ) (hu : u ∈ Icc a b) : Tendsto (V u) atTop (𝓝 (∫ t : ℝ, f ((u : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (hi u hu) tendsto_neg_atTop_atBot tendsto_id
  have j := ((hm.sub hp).add ((h b ⟨d, le_rfl⟩).const_mul I)).sub ((h a ⟨le_rfl, d⟩).const_mul I)
  simpa [sub_eq_zero, I_ne_zero] using tendsto_nhds_unique (j.congr l) aj

lemma C3 (s : ℂ) (n : 1 / 2 ≤ s.re) : ‖b7 s‖ ≤ 54 / (1 + |s.im|) ^ 3 := by
  have d (k : ℕ) : 1 + |s.im| ≤ 3 * ‖s + k‖ := by
    have o := (ao _).trans (I3 (s + k))
    have l := abs_im_le_norm (s + k)
    simp only [add_re, natCast_re, add_im, natCast_im, aL] at *; linarith [K0 (α := ℝ) k]
  have e := d 0; have h := d 1; have j := d 2; norm_num at e h j
  rw [b7, aJ, norm_ofNat, ac, ac,
    ah (by have := af s.im; exact am (am (by linarith) (by linarith)) (by linarith)) (by positivity)]
  nlinarith only [aA (aA e h (by positivity) (by positivity)) j (by positivity) (by positivity)]

def b0 (K : Type) [Field K] [NumberField K] (δ : ℝ) : ℝ :=
  2592 * (2 * |a1| + 12) * (Real.log (discr K).natAbs + finrank ℚ K) / δ ^ 2

def m8 (K : Type) [Field K] [NumberField K] (y : ℝ) (s : ℂ) : ℂ :=
  -logDeriv (a6 K) s * ((y : ℂ) ^ s * b7 s)

lemma r5 (K : Type) [Field K] [NumberField K]
    (h : EH K) {δ y : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (d : 0 < y) (s : ℂ) (l : 1 / 2 + δ ≤ s.re) (o : s.re ≤ 2) :
    ‖m8 K y s‖ ≤ (y ^ s.re * b0 K δ) * (1 + s.im ^ 2)⁻¹ := by
  let B := (2 * |a1| + 12) * (Real.log (discr K).natAbs + finrank ℚ K)
  have u : 0 ≤ Real.log (discr K).natAbs := L2
    (by exact_mod_cast N1.2 (P4.2 (I5 K)))
  have r : 0 ≤ B := by dsimp [B]; positivity
  have e := (u8 K h hδ hδ' s l o).trans
    (Z6 (Z2 (A0 K s.im) (by norm_num : (0 : ℝ) ≤ 48)) (ak δ))
  have j := C3 s (by linarith)
  have n : 0 < 1 + |s.im| := by positivity
  rw [m8, ac, norm_neg, ac, I4 d]
  calc _ ≤ (48 * (B * (1 + |s.im|)) / δ ^ 2) * (y ^ s.re * (54 / (1 + |s.im|) ^ 3)) :=
        aA e (Z2 j (O1 d.le _)) (by positivity) (by positivity)
    _ = y ^ s.re * b0 K δ / (1 + |s.im|) ^ 2 := by dsimp [B, b0]; field_simp; ring
    _ ≤ _ := by
        rw [← Z8]
        exact aq (by dsimp [b0]; positivity) (by positivity) (by nlinarith [sq_abs s.im, af s.im])

lemma B3 (K : Type) [Field K] [NumberField K]
    (e : EH K) {y : ℝ} (h : 0 < y) {s : ℂ} (l : 1 / 2 < s.re) :
    DifferentiableAt ℂ (m8 K y) s := by
  have d := f9 K
  have j := (d.deriv s).div (d s) (f1 K e l)
  unfold m8 b7 logDeriv
  refine j.neg.mul ((DifferentiableAt.const_cpow differentiableAt_id (Or.inl (ofReal_ne_zero.2 h.ne'))).mul
    (DifferentiableAt.div (by fun_prop) (by fun_prop) ?_))
  refine ae (ae (I2 (by linarith)) ?_) ?_ <;>
    exact I2 (by simp only [add_re, one_re, re_ofNat]; linarith)

lemma l0 (K : Type) [Field K] [NumberField K]
    (l : EH K) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    {N : ℕ} (hN : 1 ≤ N) :
    b8 (ℓ K) N ≤ (N : ℝ) / 3 + (N : ℝ) ^ (1 / 2 + δ) * b0 K δ ∧
    |b8 (ℓ K) N - (N : ℝ) / 3| ≤ 1 + (N : ℝ) ^ (1 / 2 + δ) * b0 K δ := by
  let y : ℝ := N
  have hy : 1 ≤ y := by dsimp [y]; exact_mod_cast hN
  have hy' : 0 < y := by linarith
  let σ := 1 / 2 + δ
  let z (u t : ℝ) : ℂ := (u : ℂ) + (t : ℂ) * I
  have d (u t : ℝ) : (z u t).re = u := by simp [z]
  have u1 (u t : ℝ) : (z u t).im = t := by simp [z]
  let F := m8 K y
  have hert : 0 ≤ b0 K δ := by
    have hd : 0 ≤ Real.log (discr K).natAbs := L2
      (by exact_mod_cast N1.2 (P4.2 (I5 K)))
    dsimp [b0]; positivity
  have j (s : ℂ) (h : σ ≤ s.re) : DifferentiableAt ℂ F s := B3 K l hy' (by dsimp [σ] at h; linarith)
  have h2 (u t : ℝ) (hu : u ∈ Icc σ 2) : ‖F (z u t)‖ ≤ y ^ u * b0 K δ * (1 + t ^ 2)⁻¹ := by
    simpa only [d, u1] using r5 K l hδ hδ' hy' (z u t) (by rw [d]; exact hu.1) (by rw [d]; exact hu.2)
  have hσ : σ ≤ 2 := by dsimp [σ]; linarith
  have v (u : ℝ) (hu : u ∈ Icc σ 2) : Integrable (λ t ↦ F (z u t)) :=
    (integrable_inv_one_add_sq.const_mul (y ^ u * b0 K δ)).mono'
      (continuous_iff_continuousAt.2 λ t ↦ (j _ (by rw [d]; exact hu.1)).continuousAt.comp
        (by dsimp [z]; fun_prop)).aestronglyMeasurable
      (.of_forall λ t ↦ h2 u t hu)
  have h0 : (∫ t, F (z 2 t)) = ∫ t, F (z σ t) :=
    y5 (C := y ^ (2 : ℝ) * b0 K δ) hσ (λ s hl _ ↦ j s hl)
      λ s hl hr ↦ (r5 K l hδ hδ' hy' s hl hr).trans (by gcongr)
  let P (t : ℝ) := (y : ℂ) ^ (z 2 t) * (b7 (z 2 t) / (z 2 t - 1))
  have hP : Integrable P := by
    have u2 : AEStronglyMeasurable (λ t : ℝ ↦ b7 (z 2 t) / (z 2 t - 1)) volume := by
      simp only [Z8]
      exact i8.1.mul (show Measurable (λ t : ℝ ↦ (z 2 t - 1)⁻¹) by dsimp [z]; fun_prop).aestronglyMeasurable
    refine (i8.norm.const_mul (y ^ 2)).mono'
      (AEStronglyMeasurable.mul
        ((show Continuous (z 2) by dsimp [z]; fun_prop).const_cpow (.inl (ofReal_ne_zero.2 hy'.ne'))).aestronglyMeasurable u2)
      (Eventually.of_forall λ t ↦ ?_)
    have hn := I3 (z 2 t - 1); norm_num [d] at hn
    change ‖(y : ℂ) ^ z 2 t * (b7 (z 2 t) / (z 2 t - 1))‖ ≤ y ^ 2 * ‖b7 (z 2 t)‖
    rw [ac, aJ, I4 hy', d, Real.rpow_two]
    exact Z2 (bd (Z5 _) hn) (ak _)
  let A := (1 / (2 * π) : ℝ)
  have h1 : A • (∫ t, P t) = e6 y⁻¹ := by
    simpa only [mellinInv, ofReal_inv, inv_cpow_ofReal_nonneg hy'.le, cpow_neg, inv_inv, ofReal_ofNat,
      smul_eq_mul, P, z, A] using A1 (bI.2 hy')
  have z0 (t : ℝ) : LSeries (λ n ↦ (ℓ K n : ℂ)) (z 2 t) * ((y : ℂ) ^ z 2 t * b7 (z 2 t)) =
      P t + F (z 2 t) := by
    let s := z 2 t
    have hs : 1 < s.re := by change 1 < (z 2 t).re; rw [d]; norm_num
    have o : j8 K =ᶠ[𝓝 s] dedekindZeta K :=
      Filter.mem_of_superset ((isOpen_Ioi.preimage continuous_re).mem_nhds hs) λ w hw ↦ (j6 K).2 w hw
    rw [← s4 K hs, ← (logDeriv_congr_nhds o).eq_of_nhds,
      B1 K (λ h ↦ by change s = 1 at h; simp [h] at hs) (f1 K l (by linarith))]
    dsimp [P, F, m8]; ring
  have o := x1 (ℓ K) (c9 K (by norm_num)) hN
  change _ = A • ∫ t, LSeries _ (z 2 t) * ((y : ℂ) ^ z 2 t * b7 (z 2 t)) at o
  simp_rw [z0] at o
  rw [integral_add hP (v 2 ⟨hσ, le_rfl⟩), smul_add, h1, h0] at o
  have hm := Z4 Complex.re o; rw [add_re, ofReal_re] at hm
  have hv : 0 < y⁻¹ := bI.2 hy'
  have hv' : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
  have r : (e6 y⁻¹).re = (1 - y⁻¹) ^ 3 * y / 3 := by
    have h5 : e6 y⁻¹ = ((((1 - y⁻¹) ^ 3 * y / 3 : ℝ)) : ℂ) := by
      simp [e6, show y⁻¹ ∈ Ioc 0 1 from ⟨hv, hv'⟩, Z8, inv_inv]; ring
    rw [h5, ofReal_re]
  have hp_hi : (e6 y⁻¹).re ≤ y / 3 := by
    rw [r]
    have h3 : (1 - y⁻¹) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith [Z3 h3 hy'.le]
  have hp_lo : y / 3 - 1 ≤ (e6 y⁻¹).re := by
    rw [r]
    have h4 : (1 - y⁻¹) ^ 3 * y / 3 = y / 3 - 1 + y⁻¹ * (1 - y⁻¹ / 3) := by field_simp [hy'.ne']; ring
    rw [h4]; nlinarith [Z7 hv.le (by linarith : 0 ≤ 1 - y⁻¹ / 3)]
  have hb : ‖∫ t, F (z σ t)‖ ≤ y ^ σ * b0 K δ * π := by
    refine (I1 _).trans ?_
    rw [← integral_univ_inv_one_add_sq, ← H6]
    exact integral_mono (v σ ⟨le_rfl, hσ⟩).norm (integrable_inv_one_add_sq.const_mul _) (λ t ↦ h2 σ t ⟨le_rfl, hσ⟩)
  have hh := I3 (A • (∫ t, F (z σ t)))
  rw [norm_smul, J9 (by dsimp [A]; positivity)] at hh
  have hh' := hh.trans (Z2 hb (by dsimp [A]; positivity))
  have e : A * (y ^ σ * b0 K δ * π) = y ^ σ * b0 K δ / 2 := by dsimp [A]; field_simp
  rw [e] at hh'
  have hE0 : 0 ≤ y ^ σ * b0 K δ := by positivity
  rw [aR] at hh' ⊢
  exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩

lemma p6 : ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] [NumberField K], EH K →
    ∀ x : ℕ, 4 ≤ Real.log x →
      ∑ n ∈ Finset.Icc 1 x, ℓ K n ≤ (8 / 3 : ℝ) * x +
        C * √x * (Real.log x) ^ 2 * (Real.log (discr K).natAbs + finrank ℚ K) := by
  let B := 2592 * (2 * |a1| + 12)
  refine ⟨32 * rexp 1 * B, by dsimp [B]; positivity, λ K _ _ hRH x w ↦ ?_⟩
  have o : 0 < x := J7 λ h ↦ by subst h; norm_num at w
  have hx' : (0 : ℝ) < x := by exact_mod_cast o
  let y : ℝ := 2 * x
  have u : 0 < y := by dsimp [y]; positivity
  have v : Real.log y = Real.log 2 + Real.log x := T0 (by norm_num) hx'.ne'
  have h0 : 4 ≤ Real.log y := by linarith [L2 (by norm_num : (1 : ℝ) ≤ 2)]
  have hlog' : 0 < Real.log y := by linarith
  let δ := 1 / Real.log y
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 / 4 := by dsimp [δ]; rw [ah hlog' (by norm_num)]; linarith
  have j := (l0 K hRH hδ hδ' (N := 2 * x) (by omega)).1
  have hb := v7 _ (ρ K) o
  push_cast at j; change _ ≤ y / 3 + y ^ (1 / 2 + δ) * b0 K δ at j
  have r : y ^ (1 / 2 + δ) = √y * rexp 1 := by
    rw [O8 u, ← T5, Real.rpow_def_of_pos u]; dsimp [δ]; rw [mul_one_div_cancel hlog'.ne']
  have hd : 0 ≤ Real.log (discr K).natAbs + finrank ℚ K := by
    have := L2 (show 1 ≤ ((discr K).natAbs : ℝ) by
      exact_mod_cast N1.2 (P4.2 (I5 K)))
    positivity
  have hE : b0 K δ = B * (Real.log (discr K).natAbs + finrank ℚ K) * (Real.log y) ^ 2 := by
    dsimp [b0, B, δ]; simp only [Z8, ad, ← inv_pow, inv_inv]
  have l : √y ≤ 2 * √x := by
    rw [show y = 2 * (x : ℝ) from rfl, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    gcongr; exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have e : (Real.log y) ^ 2 ≤ (2 * Real.log x) ^ 2 := by
    gcongr; linarith [O2 (by norm_num : 0 < (2 : ℝ))]
  rw [r, hE] at j
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have d := aA (Z3 l (J8 1).le)
    (Z2 e (Z7 hB hd)) (by positivity) (by positivity)
  dsimp [y] at j d; linarith only [hb, j, d]

end ExplicitFormulaGRH

section KummerBrunHooley

section Kummer
open Polynomial IntermediateField NumberField Ideal MulAction
open scoped NumberField Pointwise Classical

abbrev ο (a : ℤ) (k : ℕ) := (X ^ k - C (a : ℚ)).SplittingField
def κ (a : ℤ) (k : ℕ) : ℕ := finrank ℚ (ο a k)

instance kfSplit (a : ℤ) (k : ℕ) : IsSplittingField ℚ (ο a k) (X ^ k - C (a : ℚ)) :=
  Polynomial.IsSplittingField.splittingField _

variable {a : ℤ} {k : ℕ}

lemma r6 (d : k ≠ 0) : (X ^ k - C (a : ℚ)) ≠ 0 :=
  Polynomial.X_pow_sub_C_ne_zero (J7 d) _

lemma f2 (d : k ≠ 0) {x : ο a k} :
    x ∈ (X ^ k - C (a : ℚ)).rootSet (ο a k) ↔ x ^ k = a := by
  rw [J1 (r6 d)]; simp [sub_eq_zero]

lemma v0 (d : a ≠ 0) (e : k ≠ 0) :
    Fintype.card ((X ^ k - C (a : ℚ)).rootSet (ο a k)) = k := by
  rw [J0 (I7 _ (by exact_mod_cast e) (by exact_mod_cast d))
    (IsSplittingField.splits (ο a k) _), I9]

lemma j5 (e : a ≠ 0) (d : k ≠ 0) : ∃ α : ο a k, α ^ k = a := by
  have : Nonempty ((X ^ k - C (a : ℚ)).rootSet (ο a k)) := by
    rw [← Fintype.card_pos_iff, v0 e d]; exact J7 d
  obtain ⟨⟨α, hα⟩⟩ := this; exact ⟨α, (f2 d).1 hα⟩

lemma h7 (e : a ≠ 0) (d : k ≠ 0) : ∃ ζ : ο a k, IsPrimitiveRoot ζ k := by
  have : NeZero k := ⟨d⟩
  obtain ⟨α, hα⟩ := j5 e d
  have hα0 : α ≠ 0 := λ h ↦ by rw [h, aF d] at hα; exact e (by exact_mod_cast hα.symm)
  let f : (X ^ k - C (a : ℚ)).rootSet (ο a k) → rootsOfUnity k (ο a k) := λ r ↦
    ⟨Units.mk0 (r.1 / α) (div_ne_zero (λ n ↦ by
      have := (f2 d).1 r.2; rw [n, aF d] at this; exact e (by exact_mod_cast this.symm)) hα0), by
      rw [mem_rootsOfUnity']; simp [bs, (f2 d).1 r.2, hα, e]⟩
  have l : Function.Injective f := λ r s hrs ↦ by
    have := Z4 (λ u : rootsOfUnity k (ο a k) ↦ ((u : (ο a k)ˣ) : ο a k)) hrs
    simp only [f, Units.val_mk0] at this; exact K2 ((div_left_inj' hα0).1 this)
  have j : k ≤ Nat.card (rootsOfUnity k (ο a k)) := by
    have := Nat.card_le_card_of_injective f l; rwa [L6, v0 e d] at this
  exact (HasEnoughRootsOfUnity.of_card_le j).prim

lemma m2 (d : k ≠ 0) {ζ : ο a k} (hζ : IsPrimitiveRoot ζ k) :
    finrank ℚ ℚ⟮ζ⟯ = k.totient := by
  have : NeZero k := ⟨d⟩
  have : IsCyclotomicExtension {k} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact IsCyclotomicExtension.finrank ℚ⟮ζ⟯ (cyclotomic.irreducible_rat (J7 d))

lemma g7 (j : k ≠ 0) {ζ x y : ο a k} (hζ : IsPrimitiveRoot ζ k) (d : y ≠ 0) (h : x ^ k = y ^ k) :
    x / y ∈ ℚ⟮ζ⟯ := by
  have : NeZero k := ⟨j⟩
  obtain ⟨i, -, e⟩ := hζ.eq_pow_of_pow_eq_one (ξ := x / y) (by rw [bs, h, bl (ag _ d)])
  rw [← e]; exact pow_mem (I6 ℚ ζ) _

lemma n6 (l : a ≠ 0) (j : k ≠ 0) {ζ α : ο a k} (hζ : IsPrimitiveRoot ζ k) (hα : α ^ k = a) :
    ℚ⟮ζ⟯⟮α⟯ = ⊤ := by
  have hα0 : α ≠ 0 := λ h ↦ by rw [h, aF j] at hα; exact l (by exact_mod_cast hα.symm)
  rw [← restrictScalars_eq_top_iff (K := ℚ), eq_top_iff]
  have d := (isSplittingField_iff_intermediateField (K := ℚ) (L := ο a k) (p := X ^ k - C (a : ℚ))).1 inferInstance
  rw [← d.2, adjoin_le_iff]
  intro r hr; rw [f2 j] at hr
  have e : r / α ∈ ℚ⟮ζ⟯ := g7 j hζ hα0 (by rw [hr, hα])
  rw [show r = (r / α) * α by field_simp]
  exact mul_mem (IntermediateField.algebraMap_mem (ℚ⟮ζ⟯⟮α⟯) ⟨r / α, e⟩) (I6 _ α)

lemma p7 (e : a ≠ 0) (d : k ≠ 0) {ζ α : ο a k} (hζ : IsPrimitiveRoot ζ k) (hα : α ^ k = a) :
    κ a k = k.totient * (minpoly ℚ⟮ζ⟯ α).natDegree := by
  unfold κ
  rw [← Module.finrank_mul_finrank ℚ ℚ⟮ζ⟯ (ο a k), m2 d hζ,
    ← finrank_top', ← n6 e d hζ hα, adjoin.finrank (Algebra.IsIntegral.isIntegral α)]

lemma m9 {ζ α : ο a k} {e : ℕ} (d : 0 < e) (h : α ^ e ∈ ℚ⟮ζ⟯) :
    (minpoly ℚ⟮ζ⟯ α).natDegree ≤ e := by
  have j : (X ^ e - C (⟨α ^ e, h⟩ : ℚ⟮ζ⟯)) ≠ 0 := X_pow_sub_C_ne_zero d _
  have := minpoly.degree_le_of_ne_zero ℚ⟮ζ⟯ α j (by simp)
  rw [degree_X_pow_sub_C d, degree_eq_natDegree (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α))] at this
  exact_mod_cast this

set_option synthInstance.maxHeartbeats 80000 in
lemma q2 (ha : a ≠ 0) (hk : k ≠ 0) {ζ α : ο a k} (hζ : IsPrimitiveRoot ζ k) (hα : α ^ k = a) :
    α ^ (minpoly ℚ⟮ζ⟯ α).natDegree ∈ ℚ⟮ζ⟯ := by
  set F := ℚ⟮ζ⟯; set f := minpoly F α; set d := f.natDegree
  have hα0 : α ≠ 0 := λ h ↦ by rw [h, aF hk] at hα; exact ha (by exact_mod_cast hα.symm)
  have u : (f.map (algebraMap F (ο a k))).Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral α)).map _
  have o : f ∣ (X ^ k - C (a : ℚ)).map (algebraMap ℚ F) := minpoly.dvd F α (by simp [hα])
  have l : ((X ^ k - C (a : ℚ)).map (algebraMap ℚ F)).map (algebraMap F (ο a k)) |>.Splits := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]; exact SplittingField.splits _
  have j : (f.map (algebraMap F (ο a k))).Splits :=
    l.of_dvd (Polynomial.map_ne_zero (Polynomial.map_ne_zero (r6 hk))) (Polynomial.map_dvd _ o)
  set P := (f.map (algebraMap F (ο a k))).roots.prod
  have h3 : ∀ r ∈ (f.map (algebraMap F (ο a k))).roots, r ^ k = a := λ r hr ↦ by
    have h1 : (f.map (algebraMap F (ο a k))).IsRoot r := (mem_roots u.ne_zero).1 hr
    obtain ⟨g, hg⟩ := o
    have h2 : ((X ^ k - C (a : ℚ)).map (algebraMap ℚ F)).map (algebraMap F (ο a k)) |>.IsRoot r := by
      rw [hg, Polynomial.map_mul]; exact root_mul_right_of_isRoot _ h1
    simpa [sub_eq_zero] using h2
  have v : Multiset.card (f.map (algebraMap F (ο a k))).roots = d := by
    rw [← j.natDegree_eq_card_roots, natDegree_map]
  have n : P ^ k = (α ^ d) ^ k := by
    have hP' : P ^ k = ((f.map (algebraMap F (ο a k))).roots.map (λ r ↦ r ^ k)).prod := by
      rw [Multiset.prod_map_pow, Multiset.map_id']
    rw [hP', Multiset.map_congr rfl h3, Multiset.map_const', Y7, v, ← pow_mul, Z9, pow_mul, hα]
  have w : P ∈ F := by
    have e := j.coeff_zero_eq_prod_roots_of_monic u
    rw [natDegree_map, coeff_map] at e
    have : P = algebraMap F (ο a k) ((-1) ^ d * f.coeff 0) := by
      rw [map_mul, e, bc, map_neg, bG, ← mul_assoc, ← aQ, neg_one_mul, neg_neg, one_pow, ad]
    rw [this]; exact ((-1) ^ d * f.coeff 0 : F).2
  have hq : P / α ^ d ∈ F := g7 hk hζ (ag _ hα0) n
  have h5 : P / α ^ d ≠ 0 := λ e ↦ by
    rcases div_eq_zero_iff.1 e with e | e
    · rw [e, aF hk] at n; exact ag _ (ag _ hα0) n.symm
    · exact ag _ hα0 e
  have h4 : P ≠ 0 := left_ne_zero_of_mul (by rwa [Z8] at h5)
  rw [show α ^ d = P / (P / α ^ d) by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h4]]
  exact div_mem w hq

lemma q3 (l : a ≠ 0) (o : k ≠ 0) {ζ α : ο a k} (hζ : IsPrimitiveRoot ζ k) (hα : α ^ k = a) :
    (minpoly ℚ⟮ζ⟯ α).natDegree ∣ k := by
  set d := (minpoly ℚ⟮ζ⟯ α).natDegree
  have e : 0 < d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  have hα0 : α ≠ 0 := λ h ↦ by rw [h, aF o] at hα; exact l (by exact_mod_cast hα.symm)
  set g := Nat.gcd d k
  have j : α ^ g ∈ ℚ⟮ζ⟯ := by
    have r : α ^ (g : ℤ) = (α ^ d) ^ (Nat.gcdA d k) * (α ^ k) ^ (Nat.gcdB d k) := by
      rw [show g = Nat.gcd d k from rfl, Nat.gcd_eq_gcd_ab, zpow_add₀ hα0, zpow_mul, zpow_mul]; simp
    rw [← zpow_natCast, r]
    exact mul_mem (zpow_mem (q2 l o hζ hα) _) (zpow_mem (by rw [hα]; exact intCast_mem _ a) _)
  have n : g = d := le_antisymm (Nat.gcd_le_left _ e) (m9 (U1 _ e) j)
  rw [← n]; exact Nat.gcd_dvd_right _ _

lemma r7 {q : ℕ} (e : q ≠ 0) {b : ℚ} (h : b ^ q = (a : ℚ)) : ∃ c : ℤ, c ^ q = a := by
  have d : b.den = 1 := by
    have := Z4 Rat.den h; rw [Rat.den_pow, Rat.den_intCast] at this
    exact (Nat.pow_eq_one.1 this).resolve_right e
  exact ⟨b.num, by have : (b.num : ℚ) = b := Rat.coe_int_num_of_den_eq_one d; exact_mod_cast (this ▸ h)⟩

lemma n9 {q : ℕ} (c : ℤ) (h : c ^ q = a) (j : 1 < a.natAbs) : q ≤ a.natAbs := by
  have d : a.natAbs = c.natAbs ^ q := by rw [← h, Int.natAbs_pow]
  have e : 2 ≤ c.natAbs := by
    by_contra! hlt
    have : c.natAbs ^ q ≤ 1 := by
      interval_cases c.natAbs
      · rcases N5 q with rfl | hq
        · simp
        · simp [aF hq.ne']
      · simp
    omega
  rw [d]; exact Nat.lt_two_pow_self.le.trans (V7 e q)

lemma x2 {q : ℕ} (h : q.Prime) (r : a ≠ 0) (w : ∀ d : ℤ, a ≠ d ^ q) :
    κ a q = q * (q - 1) := by
  obtain ⟨α, hα⟩ := j5 r h.ne_zero
  obtain ⟨ζ, hζ⟩ := h7 r h.ne_zero
  have l := p7 r h.ne_zero hζ hα; rw [Nat.totient_prime h] at l
  have u := X_pow_sub_C_irreducible_of_prime h λ b (hb : b ^ q = (a : ℚ)) ↦ by
    obtain ⟨d, n⟩ := r7 h.ne_zero hb; exact w d n.symm
  have o : minpoly ℚ α = X ^ q - C (a : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic u (by simp [hα]) (I8 _ h.ne_zero)).symm
  have j := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  rw [o, I9] at j; change q ∣ κ a q at j; rw [l] at j
  have n := (h.dvd_mul.1 j).resolve_left λ e ↦ by
    have := K5 (Nat.sub_pos_of_lt h.one_lt) e; have := h.two_le; omega
  have v := m9 (ζ := ζ) (α := α) h.pos (by rw [hα]; exact intCast_mem _ a)
  have he := le_antisymm v (K5 (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)) n)
  rw [l, he, Nat.mul_comm]

lemma v8 {p k : ℕ} (e : p.Prime) (w : 0 < k)
    (v : (a : ZMod p) ≠ 0) (o : k ∣ p - 1) (hw : (a : ZMod p) ^ ((p - 1) / k) = 1) :
    (X ^ k - C (a : ZMod p)).Splits := by
  let : Fact p.Prime := ⟨e⟩
  obtain ⟨g, h⟩ := isCyclic_iff_exists_orderOf_eq_natCard.1 (ZMod.isCyclic_units_prime e)
  rw [L6, ZMod.card_units] at h
  have hg' : IsPrimitiveRoot (g : ZMod p) (p - 1) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.iff_orderOf.2 h)
  have : NeZero (p - 1) := ⟨by have := e.one_lt; omega⟩
  obtain ⟨j, -, r⟩ := hg'.eq_pow_of_pow_eq_one (M9 v)
  have n : k ∣ j := by
    have d : p - 1 ∣ j * ((p - 1) / k) := hg'.dvd_of_pow_eq_one _ (by rw [pow_mul, r, hw])
    have l := O7 (K5 (by have := e.one_lt; omega) o) w
    conv_lhs at d => rw [← J6 o]
    exact Nat.dvd_of_mul_dvd_mul_right l d
  obtain ⟨t, u⟩ := n
  have hu := IsPrimitiveRoot.iff_orderOf.2
    (orderOf_pow_orderOf_div (orderOf_pos g).ne' (show k ∣ orderOf g by rwa [h]))
  exact X_pow_sub_C_splits_of_isPrimitiveRoot (IsPrimitiveRoot.coe_units_iff.2 hu) (α := (g : ZMod p) ^ t)
    (by rw [← pow_mul, Nat.mul_comm, ← u, r])

lemma C4 {p k : ℕ} (r : p.Prime) (l : 0 < k)
    (ha : (a : ZMod p) ≠ 0) (hd : k ∣ p - 1) (hw : (a : ZMod p) ^ ((p - 1) / k) = 1)
    (P : Ideal (𝓞 (ο a k))) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∀ g : stabilizer Gal(ο a k / ℚ) P, g.val = 1 := by
  let : Fact p.Prime := ⟨r⟩
  let K := ο a k; let R := 𝓞 K; let F := R ⧸ P
  let : Field F := Ideal.Quotient.field P
  let : CharP F p := ringChar.of_eq (by rw [Ideal.ringChar_quot, ← (inferInstance : P.LiesOver (Ideal.span {(p : ℤ)})).over]; simp)
  let i : ZMod p →+* F := ZMod.castHom (by simp) F
  let φ := Ideal.Quotient.mk P
  let f (S : Type) [CommRing S] : S[X] := X ^ k - C (a : S)
  have d {S T : Type} [CommRing S] [CommRing T] (j : S →+* T) : (f S).map j = f T := by simp [f]
  have h (S : Type) [CommRing S] [Nontrivial S] : (f S).Monic := I8 _ l.ne'
  have e {S : Type} [CommRing S] [IsDomain S] (x : S) : x ∈ (f S).roots ↔ x ^ k = (a : S) := by
    rw [Polynomial.mem_roots (h S).ne_zero]; simp only [f, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  have h3 : (f R).Splits := by
    apply Splits.of_splits_map_of_injective (i := algebraMap R K) (FaithfulSMul.algebraMap_injective R K)
    · rw [d, ← d (algebraMap ℚ K)]; exact IsSplittingField.splits K _
    · rw [d]; intro x hx; have he := (e x).1 hx
      exact ⟨⟨x, f ℤ, h ℤ, by change aeval x (X ^ k - C a) = 0; simp [he]⟩, rfl⟩
  have h2 : (f (ZMod p)).Splits := v8 r l ha hd hw
  have h1 : (k : ZMod p) ≠ 0 := by
    rw [ne_eq, T8]; intro hh
    have hP := r.one_lt; have := K5 (by omega : 0 < p - 1) hd; have := K5 l hh; omega
  have w : (f F).Separable := I7 _ (by simpa using (_root_.map_ne_zero i).2 h1)
    (by simpa using (_root_.map_ne_zero i).2 ha)
  have o : ((f R).roots.map φ).Nodup := by
    rw [← h3.roots_map_of_ne_zero (φ := φ) (by rw [d]; exact (h F).ne_zero), d]; exact nodup_roots w
  intro g; apply Polynomial.Gal.ext; intro x hx
  have n := (f2 l.ne').1 hx
  let u : R := ⟨x, f ℤ, h ℤ, by change aeval x (X ^ k - C a) = 0; simp [n]⟩
  have hu : u ^ k = (a : R) := K2 (by
    change algebraMap R K (u ^ k) = algebraMap R K (a : R)
    exact (bc _ u k).trans (n.trans (bk (algebraMap R K) a).symm))
  have h4 : (g.val • u) ^ k = (a : R) := by rw [← smul_pow', hu]; exact bk ((MulSemiringAction.toRingAut _ _) g.val) _
  obtain ⟨v, hv⟩ := h2.mem_range_of_isRoot (i := i) (h _).ne_zero (x := φ u) (by
    rw [d]; exact isRoot_of_mem_roots ((e _).2 (by rw [← bc, hu]; simp)))
  let τ := Ideal.Quotient.stabilizerHom P (Ideal.span {(p : ℤ)}) Gal(K / ℚ) g
  have h0 : τ (φ u) = φ u := by rw [← hv]; exact DFunLike.congr_fun (Subsingleton.elim (τ.toRingHom.comp i) i) v
  exact Z4 (λ v : R ↦ (v : K)) (Multiset.inj_on_of_nodup_map o _ ((e _).2 h4) _ ((e _).2 hu) h0)

lemma n0 (K : Type) [Field K] [NumberField K]
    (p : ℕ) (d : p.Prime) (S : Prop)
    (v : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), S ↔ absNorm P.val = p)
    (hu : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.val.ramificationIdx ℤ = 1) :
    ℓ K p = if S then (finrank ℚ K : ℝ) * Real.log p else 0 := by
  have : Fact p.Prime := ⟨d⟩
  let B := (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)
  let T := {u : b6 K × ℕ // ψ K u = p}
  have o (u : T) : absNorm u.1.1.1 = p ∧ u.1.2 + 1 = 1 := d.pow_eq_iff.1 u.2
  let r (u : T) : B := ⟨u.1.1.1, u.1.1.2.1, by
    obtain ⟨p', hp', h0, j, w⟩ := c1 K u.1.1
    rw [(o u).1] at j
    have l : p' = p := (d.pow_eq_iff.1 j.symm).1
    exact l ▸ h0⟩
  have hn (P : B) : P.val ≠ ⊥ :=
    Ideal.absNorm_eq_zero_iff.not.1 ((Ideal.pow_inertiaDeg p P.val) ▸ ag _ d.ne_zero)
  by_cases hs : S
  · let e : T ≃ B := {
      toFun := r
      invFun := λ P ↦ ⟨(⟨P.val, P.2.1, hn P⟩, 0), by change absNorm P.val ^ (0 + 1) = p; simpa using (v P).1 hs⟩
      left_inv := λ u ↦ K2 (O3 rfl (Nat.add_right_cancel ((o u).2 : u.1.2 + 1 = 0 + 1)).symm)
      right_inv := λ _ ↦ rfl }
    have n : Nat.card B = finrank ℚ K := by
      let : Fintype B := inferInstanceAs (Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)))
      have h := sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
      have w (P : B) : P.val.inertiaDeg ℤ = 1 :=
        (d.pow_eq_iff.1 ((Ideal.pow_inertiaDeg p P.val).trans ((v P).1 hs))).2
      simpa only [hu, w, av, E9, G5, smul_eq_mul, RingOfIntegers.rank,
        L6] using h
    rw [aE hs, ℓ]
    change (∑' u : T, Real.log (absNorm u.1.1.1)) = _
    simp only [(o _).1, tsum_const, ax, Nat.card_congr e, n]
  · have : IsEmpty T := ⟨λ u ↦ hs ((v (r u)).2 (o u).1)⟩
    rw [ai hs]; exact tsum_empty

lemma i4 {p k : ℕ} (e : p.Prime) (o : 0 < k)
    (n : (a : ZMod p) ≠ 0) (w : k ∣ p - 1) (hw : (a : ZMod p) ^ ((p - 1) / k) = 1) :
    letI := NumberField.of_module_finite ℚ (ο a k)
    ℓ (ο a k) p = κ a k * Real.log p := by
  let K := ο a k
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : Fact p.Prime := ⟨e⟩
  let : IsGalois ℚ K := IsGalois.of_separable_splitting_field (p := X ^ k - C (a : ℚ))
    (I7 _ (by exact_mod_cast o.ne') (by exact_mod_cast (show a ≠ 0 by rintro rfl; simp at n)))
  let I := Ideal.span {(p : ℤ)}
  have d (P : I.primesOver (𝓞 K)) : P.1.ramificationIdx ℤ = 1 ∧ P.1.inertiaDeg ℤ = 1 := by
    have r : P.1 ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.1 ((Ideal.pow_inertiaDeg p P.1) ▸ ag _ e.ne_zero)
    let : P.1.IsMaximal := P.2.1.isMaximal r
    let : P.1.LiesOver I := P.2.2
    have j := C4 e o n w hw P.1
    have u : Subsingleton (stabilizer Gal(K / ℚ) P.1) := ⟨λ g h ↦ K2 ((j g).trans (j h).symm)⟩
    have l : Nat.card (stabilizer Gal(K / ℚ) P.1) = 1 := Nat.card_unique
    rw [Ideal.card_stabilizer_eq I, Ideal.ramificationIdxIn_eq_ramificationIdx I P.1 Gal(K / ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg I P.1 Gal(K / ℚ)] at l
    exact ⟨Nat.eq_one_of_mul_eq_one_right l, Nat.eq_one_of_mul_eq_one_left l⟩
  have v := n0 K p e True
    (λ P ↦ by rw [true_iff, ← Ideal.pow_inertiaDeg p P.1, (d P).2, pow_one]) (λ P ↦ (d P).1)
  change ℓ K p = (finrank ℚ K : ℝ) * Real.log p
  simpa only [if_true] using v

lemma v1 (E L : Type) [Field E] [Field L] [NumberField E]
    [NumberField L] [Algebra E L] (u : 𝓞 L) {q : ℕ} (r : 0 < q) (ha : a ≠ 0) (d : u ^ q = (a : 𝓞 L))
    (j : Algebra.adjoin E {algebraMap (𝓞 L) L u} = ⊤) :
    (differentIdeal (𝓞 E) (𝓞 L)).absNorm ≤ (q * a.natAbs) ^ (finrank ℚ L) := by
  let f := X ^ q - C (a : 𝓞 E)
  have he : aeval u f = 0 := by simp [f, d]
  obtain ⟨g, w⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral (R := 𝓞 E) u) he
  let D := differentIdeal (𝓞 E) (𝓞 L)
  have v : aeval u f.derivative ∈ D := by
    rw [w, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, aC, aL]
    exact D.mul_mem_right _ (aeval_derivative_mem_differentIdeal (𝓞 E) E L u j)
  have o : ((q : 𝓞 L) * a) ∈ D := by
    have h := D.mul_mem_right u v
    have n : aeval u f.derivative = (q : 𝓞 L) * u ^ (q - 1) := by simp [f, derivative_X_pow]
    rwa [n, mul_assoc, ← bn, Nat.sub_add_cancel r, d] at h
  have l : ((q * a.natAbs : ℕ) : 𝓞 L) ∈ D := by
    rw [R6]
    cases a.natAbs_eq with
    | inl h => exact (show (a : 𝓞 L) = (a.natAbs : 𝓞 L) by simpa only [Int.cast_natCast] using Z4 (λ z : ℤ ↦ (z : 𝓞 L)) h) ▸ o
    | inr h =>
      rw [show (a.natAbs : 𝓞 L) = -(a : 𝓞 L) by simpa only [Int.cast_natCast, Int.cast_neg] using Z4 (λ z : ℤ ↦ (z : 𝓞 L)) (by omega : (a.natAbs : ℤ) = -a), mul_neg]
      exact D.neg_mem o
  have e := absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem D).2 l)
  rw [absNorm_span_natCast, RingOfIntegers.rank] at e
  exact K5 (aP (am r (Q1.2 ha)) _) e

lemma v2 (e : a ≠ 0) {q : ℕ} (d : q.Prime) :
    letI := NumberField.of_module_finite ℚ (ο a q)
    (NumberField.discr (ο a q)).natAbs ≤ (q ^ 2 * a.natAbs) ^ κ a q := by
  let K := ο a q
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : Fact q.Prime := ⟨d⟩; let : NeZero q := ⟨d.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := h7 e d.ne_zero
  obtain ⟨α, hα⟩ := j5 e d.ne_zero
  let E := ℚ⟮ζ⟯
  let : IsCyclotomicExtension {q} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let u : 𝓞 K := ⟨α, X ^ q - C a, I8 _ d.ne_zero, by change aeval α (X ^ q - C a) = 0; simp [hα]⟩
  have l : u ^ q = (a : 𝓞 K) := K2 (by
    change algebraMap (𝓞 K) K (u ^ q) = algebraMap (𝓞 K) K (a : 𝓞 K)
    exact (bc _ u q).trans (hα.trans (bk (algebraMap (𝓞 K) K) a).symm))
  have H := v1 E K u d.pos e l
    (Algebra.adjoin_eq_top_of_intermediateField (λ x _ ↦ IsAlgebraic.of_finite _ _) (n6 e d.ne_zero hζ hα))
  have j : (NumberField.discr E).natAbs = q ^ (q - 2) := by rw [IsCyclotomicExtension.Rat.discr_prime q E]; simp [Int.natAbs_mul]
  have h : (q - 2) * finrank E K ≤ κ a q := by
    change _ ≤ finrank ℚ K; rw [← Module.finrank_mul_finrank ℚ E K]
    refine Nat.mul_le_mul_right _ ?_
    change q - 2 ≤ finrank ℚ ℚ⟮ζ⟯; rw [m2 d.ne_zero hζ, Nat.totient_prime d]; omega
  change (NumberField.discr K).natAbs ≤ _
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) K (𝓞 K), j, ← pow_mul]
  calc _ ≤ (q * a.natAbs) ^ κ a q * q ^ κ a q := Nat.mul_le_mul H (S6 d.pos h)
    _ = _ := by rw [← aQ]; ring

end Kummer

section BrunTitchmarsh
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def d4 (q x : ℕ) : ℕ := ((range (x + 1)).filter λ p ↦ p.Prime ∧ p ≡ 1 [MOD q]).card

lemma x3 (D : ℕ) : Real.log (D + 1 : ℕ) ≤ ∑ m ∈ Icc 1 D, (m : ℝ)⁻¹ := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by ext k; simp only [mem_Icc, mem_insert]; omega,
      E7 (by simp)]
    have d : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have e : Real.log (n + 1 + 1 : ℕ) - Real.log (n + 1 : ℕ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← W8 (by positivity) d.ne']
      refine (O2 (by positivity)).trans_eq ?_
      push_cast; field_simp [d.ne']; ring
    linarith

lemma o7 {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / d.totient = ∑ e ∈ d.divisors, (e.totient : ℝ)⁻¹ := by
  have j : d ≠ 0 := hd.ne_zero
  have h3 : (d.totient : ℝ) ≠ 0 := L1.2 (Q6.2 (J7 j)).ne'
  have n : (d : ℝ) = ∑ e ∈ d.divisors, (e.totient : ℝ) := by exact_mod_cast (Nat.sum_totient d).symm
  rw [n, sum_div]
  have r : ∑ e ∈ d.divisors, (e.totient : ℝ) / d.totient = ∑ e ∈ d.divisors, ((d / e).totient : ℝ)⁻¹ := by
    refine E1 rfl λ e he ↦ ?_
    have l : e ∣ d := K4 he
    have w : e.Coprime (d / e) := by
      have : Squarefree (e * (d / e)) := by rwa [J6 l]
      exact (K8.1 this).1
    have v : d.totient = e.totient * (d / e).totient := by
      conv_lhs => rw [← J6 l]; exact X7 w
    have h0 : (e.totient : ℝ) ≠ 0 := L1.2 (Q6.2 (O9 he)).ne'
    have o : ((d / e).totient : ℝ) ≠ 0 :=
      L1.2 (Q6.2 (O7 (K5 (J7 j) l) (O9 he))).ne'
    rw [v, R6]; field_simp [h0, o]
  rw [r]
  exact sum_bij (λ e _ ↦ d / e)
    (λ e he ↦ Q3.2 ⟨Q8 (K4 he), j⟩)
    (λ e₁ he₁ e₂ he₂ h ↦ by
      have n := J6 (K4 he₁)
      have r := J6 (K4 he₂)
      have u : 0 < d / e₁ := O7 (K5 (J7 j) (K4 he₁)) (O9 he₁)
      exact T2 u (by rw [n, h, r]))
    (λ e he ↦ ⟨d / e, Q3.2 ⟨Q8 (K4 he), j⟩,
      Nat.div_div_self (K4 he) j⟩)
    (λ _ _ ↦ rfl)

lemma q7 {e m : ℕ} (hm : Squarefree m) (j : e ∣ m) :
    ∑ d ∈ m.divisors.filter (e ∣ ·), (μ d : ℝ) = if m = e then (μ e : ℝ) else 0 := by
  have r : m ≠ 0 := hm.ne_zero
  have l : e ≠ 0 := ne_zero_of_dvd_ne_zero r j
  have h3 : e.Coprime (m / e) := (K8.1 (by rwa [J6 j] : Squarefree (e * (m / e)))).1
  have h0 : ∑ d ∈ m.divisors.filter (e ∣ ·), (μ d : ℝ) = (μ e : ℝ) * ∑ k ∈ (m / e).divisors, (μ k : ℝ) := by
    rw [F4]
    refine sum_bij (λ d _ ↦ d / e) ?_ ?_ ?_ ?_
    · intro d hd; obtain ⟨v, o⟩ := G0.1 hd
      have n : d / e ∣ m / e := (T9 (J7 l)).1
        (by rw [J6 o, J6 j]; exact K4 v)
      exact Q3.2 ⟨n, (O7 (K5 (J7 r) j) (J7 l)).ne'⟩
    · intro d₁ hd₁ d₂ hd₂ h
      rw [← J6 (G0.1 hd₁).2, ← J6 (G0.1 hd₂).2, h]
    · intro k hk
      have h4 : k ∣ m / e := K4 hk
      refine ⟨e * k, G0.2 ⟨Q3.2 ⟨?_, r⟩, be e k⟩, R2 k (J7 l)⟩
      calc e * k ∣ e * (m / e) := Nat.mul_dvd_mul_left e h4
        _ = m := J6 j
    · intro d hd
      obtain ⟨v, o⟩ := G0.1 hd
      have n : d / e ∣ m / e := (T9 (J7 l)).1
        (by rw [J6 o, J6 j]; exact K4 v)
      have h5 : e.Coprime (d / e) := h3.coprime_dvd_right n
      conv_lhs => rw [← J6 o]
      rw [isMultiplicative_moebius.map_mul_of_coprime h5, Int.cast_mul]
  rw [h0]
  have w : (∑ k ∈ (m / e).divisors, (μ k : ℤ)) = if m / e = 1 then 1 else 0 := by
    have h := Z4 (λ f : ArithmeticFunction ℤ ↦ f (m / e)) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    have h1 : (∑ x ∈ (m / e).divisorsAntidiagonal, μ x.1 * (zeta x.2 : ℤ)) = ∑ k ∈ (m / e).divisors, μ k := by
      rw [← Nat.sum_divisorsAntidiagonal (f := λ x _ ↦ μ x)]
      exact E1 rfl λ x hx ↦ by simp [(Nat.ne_zero_of_mem_divisorsAntidiagonal hx).2]
    exact h1.symm.trans h
  have u : (∑ k ∈ (m / e).divisors, (μ k : ℝ)) = if m / e = 1 then 1 else 0 := by
    have := Z4 (λ z : ℤ ↦ (z : ℝ)) w
    simpa only [Int.cast_sum, apply_ite Int.cast, Int.cast_one, Int.cast_zero] using this
  rw [u]
  have h2 : m / e = 1 ↔ m = e := ⟨λ h ↦ by rw [← J6 j, h, av], λ h ↦ by subst h; exact Nat.div_self (J7 l)⟩
  by_cases h : m = e
  · subst h; simp [Nat.div_self (J7 l)]
  · simp [h, h2.not.2 h]

lemma x4 (q L x : ℕ) (u : 0 < q) (l : 0 < L) (d : q.Coprime L) :
    |(((range (x + 1)).filter λ n ↦ n ≡ 1 [MOD q] ∧ L ∣ n).card : ℝ) - (x : ℝ) / ((q : ℝ) * L)| ≤ 2 := by
  have h := (Nat.chineseRemainder d 1 0).prop
  set c := (Nat.chineseRemainder d 1 0 : ℕ)
  have v : (range (x + 1)).filter (λ n ↦ n ≡ 1 [MOD q] ∧ L ∣ n) = (range (x + 1)).filter (· ≡ c [MOD q * L]) := by
    ext n; simp only [G0]
    exact ⟨λ ⟨o, j, h3⟩ ↦ ⟨o, Nat.chineseRemainder_modEq_unique d j (Nat.modEq_zero_iff_dvd.2 h3)⟩,
      λ ⟨o, j⟩ ↦ ⟨o, (j.of_mul_right L).trans h.1, Nat.modEq_zero_iff_dvd.1 ((j.of_mul_left q).trans h.2)⟩⟩
  rw [v, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (Nat.mul_pos u l)]
  set r := (x + 1) / (q * L)
  set D : ℝ := (q : ℝ) * L
  have h4 : (1 : ℝ) ≤ D := by dsimp [D]; exact_mod_cast Nat.mul_pos u l
  have w : 0 < D := by linarith
  have e : ((x + 1 : ℕ) : ℝ) = D * r + (((x + 1) % (q * L) : ℕ) : ℝ) := by
    dsimp [D, r]; exact_mod_cast (Nat.div_add_mod (x + 1) (q * L)).symm
  have h0 : (((x + 1) % (q * L) : ℕ) : ℝ) < D := by dsimp [D]; exact_mod_cast Nat.mod_lt (x + 1) (Nat.mul_pos u l)
  have u1 : (r : ℝ) - 1 ≤ (x : ℝ) / D := by rw [ay w]; push_cast at e; nlinarith [K0 (α := ℝ) ((x + 1) % (q * L))]
  have h5 : (x : ℝ) / D ≤ r + 1 := by rw [az w]; push_cast at e; nlinarith [K0 (α := ℝ) ((x + 1) % (q * L))]
  rw [aR]; split_ifs <;> push_cast <;> constructor <;> linarith

lemma y6 {q x : ℕ} (hq : q.Prime) (hqx : (q : ℝ) < x) :
    (d4 q x : ℝ) ≤ 14 * x / (q * Real.log ((x : ℝ) / q)) := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hx0 : (0 : ℝ) < x := by linarith
  set t : ℝ := (x : ℝ) / q
  have ht1 : 1 < t := (one_lt_div hq0).2 hqx
  have hlogt : 0 < Real.log t := M1 ht1
  set z : ℝ := √t
  have hz1 : 1 < z := by rw [show z = √t from rfl, Real.lt_sqrt bq]; norm_num; exact ht1
  set D : ℕ := ⌊√z⌋₊
  have hD1 : 1 ≤ D := U5 (by simpa using Real.one_le_sqrt.2 hz1.le)
  have hD_le : (D : ℝ) ≤ √z := U6 (X3 z)
  have hDsq : (D : ℝ) ^ 2 ≤ z := by
    calc (D : ℝ) ^ 2 ≤ (√z) ^ 2 := by gcongr
      _ = z := N6 (by linarith)
  set 𝒟 : Finset ℕ := (Icc 1 D).filter λ d ↦ Squarefree d ∧ ¬ q ∣ d
  have h1D : 1 ∈ 𝒟 := G0.2 ⟨mem_Icc.2 ⟨le_rfl, hD1⟩, bt, λ h ↦ hq.one_lt.ne' (Nat.dvd_one.1 h)⟩
  have h𝒟_pos : ∀ d ∈ 𝒟, 0 < d := λ d hd ↦ (mem_Icc.1 (G0.1 hd).1).1
  have h𝒟_cop : ∀ d ∈ 𝒟, q.Coprime d := λ d hd ↦ hq.coprime_iff_not_dvd.2 (G0.1 hd).2.2
  set S : ℝ := ∑ d ∈ 𝒟, (d.totient : ℝ)⁻¹
  have hS_lo : Real.log t / 8 ≤ S := by
    have hlogD : Real.log t / 4 ≤ Real.log (D + 1 : ℕ) := by
      have hlt : √z < (D + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one (√z)
      have h1 := M0 (P7.2 (by linarith)) hlt.le
      rwa [W2 (by linarith), W2 (by linarith), div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h1
    have hcop_harm : (1 / 2 : ℝ) * ∑ m ∈ Icc 1 D, (m : ℝ)⁻¹ ≤ ∑ m ∈ (Icc 1 D).filter (λ m ↦ ¬ q ∣ m), (m : ℝ)⁻¹ := by
      have hsplit := G8 (Icc 1 D) (λ m ↦ q ∣ m) (f := λ m ↦ (m : ℝ)⁻¹)
      have hdvd_le : ∑ m ∈ (Icc 1 D).filter (λ m ↦ q ∣ m), (m : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ * ∑ m ∈ Icc 1 D, (m : ℝ)⁻¹ := by
        rw [F4]
        have hmap : ∑ m ∈ (Icc 1 D).filter (λ m ↦ q ∣ m), (m : ℝ)⁻¹ =
            ∑ k ∈ ((Icc 1 D).filter (λ m ↦ q ∣ m)).image (· / q), (q : ℝ)⁻¹ * (k : ℝ)⁻¹ := by
          rw [F1]
          · refine E1 rfl λ m v ↦ ?_
            have hqm := (G0.1 v).2
            rw [← mul_inv, ← R6, J6 hqm]
          · intro m₁ hm₁ m₂ hm₂ h
            dsimp only at h
            rw [← J6 (G0.1 hm₁).2, ← J6 (G0.1 hm₂).2, h]
        rw [hmap]
        refine E3 (λ k hk ↦ ?_) (λ _ _ _ ↦ by positivity)
        obtain ⟨m, v, rfl⟩ := mem_image.1 hk
        obtain ⟨h4, hqm⟩ := G0.1 v
        exact mem_Icc.2 ⟨O7 (K5 (mem_Icc.1 h4).1 hqm) hq.pos, (Nat.div_le_self m q).trans (mem_Icc.1 h4).2⟩
      have hq2 : (q : ℝ)⁻¹ ≤ 1 / 2 := by rw [bo]; exact bB bC (by exact_mod_cast hq.two_le)
      have hH0 : 0 ≤ ∑ m ∈ Icc 1 D, (m : ℝ)⁻¹ := E4 λ _ _ ↦ by positivity
      nlinarith
    have hharm_le_S : ∑ m ∈ (Icc 1 D).filter (λ m ↦ ¬ q ∣ m), (m : ℝ)⁻¹ ≤ S := by
      let rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
      have hmaps : ∀ m ∈ (Icc 1 D).filter (λ m ↦ ¬ q ∣ m), rad m ∈ 𝒟 := λ m v ↦ by
        obtain ⟨h4, hqm⟩ := G0.1 v
        have hm0 : m ≠ 0 := by have := (mem_Icc.1 h4).1; omega
        have hrdvd : rad m ∣ m := Q5 m
        refine G0.2 ⟨mem_Icc.2 ⟨R8 hrdvd (mem_Icc.1 h4).1,
          (K5 (mem_Icc.1 h4).1 hrdvd).trans (mem_Icc.1 h4).2⟩, ?_, λ h ↦ hqm (h.trans hrdvd)⟩
        have hsq : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := λ T hT ↦ by
          induction T using Finset.induction with
          | empty => simp
          | insert p s hps ih =>
            rw [F7 hps]
            refine K8.2 ⟨Nat.Coprime.prod_right λ r hr ↦
              (T3 (hT p (H4 _ _)) (hT r (H5 hr))).2 (λ h ↦ hps (h ▸ hr)),
              (hT p (H4 _ _)).squarefree, ih λ r hr ↦ hT r (H5 hr)⟩
        exact hsq m.primeFactors λ p hp ↦ K1 hp
      rw [← sum_fiberwise_of_maps_to hmaps]
      refine E2 λ d hd ↦ ?_
      have u1 : Squarefree d := (G0.1 hd).2.1
      have z0 : d ≠ 0 := u1.ne_zero
      have hdtot : (d : ℝ) / d.totient = ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
        have hp_prod : d = ∏ p ∈ d.primeFactors, p := (K6 u1).symm
        have htot_prod : d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
          have h := W5 d; rw [← hp_prod] at h
          exact T2 (J7 z0) (by rw [h, Z9])
        have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod, ← hp_prod]
        rw [htot_prod, hd_prod, Nat.cast_prod, ← prod_div_distrib]
        refine F6 rfl λ p hp ↦ ?_
        have hpp := K1 hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        rw [Z0 hpp.one_le, Nat.cast_one]; field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      have hgeom : ∏ p ∈ d.primeFactors, (∑ k ∈ range (D + 1), ((p : ℝ)⁻¹) ^ k) ≤ (d : ℝ) / d.totient := by
        rw [hdtot]
        refine prod_le_prod (λ _ _ ↦ E4 λ _ _ ↦ by positivity) λ p hp ↦ ?_
        have hpp := K1 hp
        have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hpp.one_lt)
        rw [geom_sum_eq hp1.ne]
        have hden : (p : ℝ)⁻¹ - 1 < 0 := by linarith
        rw [show ((p : ℝ)⁻¹ ^ (D + 1) - 1) / ((p : ℝ)⁻¹ - 1) = (1 - (p : ℝ)⁻¹ ^ (D + 1)) / (1 - (p : ℝ)⁻¹) by
          field_simp [hden.ne, (show 1 - (p : ℝ)⁻¹ ≠ 0 by linarith)]; ring, Z8]
        exact mul_le_of_le_one_left (aB.2 (by linarith)) (by linarith [bu (aB.2 (K0 (α := ℝ) p)) (D + 1)])
      let fib := ((Icc 1 D).filter (λ m ↦ ¬ q ∣ m)).filter (λ m ↦ rad m = d)
      let G : Finset (d.primeFactors → ℕ) := Fintype.piFinset λ _ : d.primeFactors ↦ range (D + 1)
      have hprod_sum : (∏ p ∈ d.primeFactors, ∑ k ∈ range (D + 1), ((p : ℝ)⁻¹) ^ k) =
          ∑ f ∈ G, ∏ p : d.primeFactors, ((p.1 : ℝ)⁻¹) ^ (f p) := by
        rw [← Finset.prod_coe_sort d.primeFactors]
        exact Finset.prod_univ_sum (t := λ _ : d.primeFactors ↦ range (D + 1)) (f := λ p k ↦ ((p.1 : ℝ)⁻¹) ^ k)
      let emb (m : ℕ) : d.primeFactors → ℕ := λ p ↦ (m / d).factorization p.1
      have hemb_eq (m : ℕ) (v : m ∈ fib) : m = d * ∏ p : d.primeFactors, p.1 ^ emb m p := by
        have hrad : rad m = d := (G0.1 v).2
        have h4 := (G0.1 (G0.1 v).1).1
        have hm0 : m ≠ 0 := by have := (mem_Icc.1 h4).1; omega
        have u : d ∣ m := hrad ▸ Q5 m
        have hmd0 : m / d ≠ 0 := (O7 (K5 (J7 hm0) u) (J7 z0)).ne'
        have hpf : (m / d).primeFactors ⊆ d.primeFactors := by
          intro p hp; have hpm : p ∈ m.primeFactors := Nat.primeFactors_mono (Q8 u) hm0 hp
          have hpd : p ∣ d := hrad ▸ H3 _ hpm
          exact L0.2 ⟨K1 hp, hpd, z0⟩
        conv_lhs => rw [← J6 u, ← Nat.prod_factorization_pow_eq_self hmd0]
        congr 1; rw [Finsupp.prod, Nat.support_factorization]
        have hrhs : (∏ p : d.primeFactors, p.1 ^ emb m p) = ∏ p ∈ d.primeFactors, p ^ (m / d).factorization p :=
          Finset.prod_coe_sort d.primeFactors (λ p ↦ p ^ (m / d).factorization p)
        rw [hrhs]
        exact prod_subset hpf λ p _ hnp ↦ by rw [Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization]), pow_zero]
      have hfib_le : ∑ m ∈ fib, (m : ℝ)⁻¹ ≤ (d : ℝ)⁻¹ * ∑ f ∈ G, ∏ p : d.primeFactors, ((p.1 : ℝ)⁻¹) ^ (f p) := by
        rw [F4]
        have him : ∑ m ∈ fib, (m : ℝ)⁻¹ = ∑ f ∈ fib.image emb, (d : ℝ)⁻¹ * ∏ p : d.primeFactors, ((p.1 : ℝ)⁻¹) ^ (f p) := by
          rw [F1]
          · refine E1 rfl λ m v ↦ ?_
            conv_lhs => rw [hemb_eq m v]
            simp [Nat.cast_prod, prod_inv_distrib, inv_pow, Z9]
          · intro m₁ hm₁ m₂ hm₂ h; rw [hemb_eq m₁ hm₁, hemb_eq m₂ hm₂, h]
        rw [him]
        refine E3 (λ f hf ↦ ?_) (λ _ _ _ ↦ by positivity)
        obtain ⟨m, v, rfl⟩ := mem_image.1 hf
        refine Fintype.mem_piFinset.2 λ p ↦ mem_range.2 ?_
        have h4 := (G0.1 (G0.1 v).1).1
        have hmd_le : m / d ≤ D := (Nat.div_le_self m d).trans (mem_Icc.1 h4).2
        have hpp := K1 p.2
        have hmd0 : m / d ≠ 0 := by
          have u : d ∣ m := (G0.1 v).2 ▸ Q5 m
          exact (O7 (K5 (mem_Icc.1 h4).1 u) (J7 z0)).ne'
        have hpow : p.1 ^ emb m p ≤ m / d := K5 (J7 hmd0) (Nat.ordProj_dvd _ _)
        have h2v : emb m p < 2 ^ emb m p := Nat.lt_two_pow_self
        have h2p : 2 ^ emb m p ≤ p.1 ^ emb m p := V7 hpp.two_le _
        omega
      calc ∑ m ∈ fib, (m : ℝ)⁻¹ ≤ (d : ℝ)⁻¹ * ((d : ℝ) / d.totient) := hfib_le.trans (Z2 (hprod_sum ▸ hgeom) (by positivity))
        _ = (d.totient : ℝ)⁻¹ := by field_simp [L1.2 z0]
    linarith [x3 D]
  have w : 0 < S := by linarith
  let o (d : ℕ) : ℝ := (μ d : ℝ) * d / S * ∑ m ∈ 𝒟.filter (d ∣ ·), (m.totient : ℝ)⁻¹
  have hlam1 : o 1 = 1 := by
    have h0 : 𝒟.filter (1 ∣ ·) = 𝒟 := filter_true_of_mem λ _ _ ↦ one_dvd _
    simp only [o, moebius_apply_one, Int.cast_one, Nat.cast_one, av, h0]
    exact one_div_mul_cancel w.ne'
  have hlam_abs : ∀ d ∈ 𝒟, |o d| ≤ 1 := λ d hd ↦ by
    have u1 : Squarefree d := (G0.1 hd).2.1
    have z0 : d ≠ 0 := u1.ne_zero
    have hμ1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    have hsum_nn : 0 ≤ ∑ m ∈ 𝒟.filter (d ∣ ·), (m.totient : ℝ)⁻¹ := E4 λ _ _ ↦ by positivity
    let R := (𝒟.filter (d ∣ ·)).image (· / d)
    have hfactor : ∑ m ∈ 𝒟.filter (d ∣ ·), (m.totient : ℝ)⁻¹ = (d.totient : ℝ)⁻¹ * ∑ r ∈ R, (r.totient : ℝ)⁻¹ := by
      rw [F4, F1]
      · refine E1 rfl λ m v ↦ ?_
        obtain ⟨v𝒟, u⟩ := G0.1 v
        have u2 : d.Coprime (m / d) := (K8.1 (by rw [J6 u]; exact (G0.1 v𝒟).2.1)).1
        conv_lhs => rw [← J6 u, X7 u2, R6, mul_inv]
      · intro m₁ hm₁ m₂ hm₂ h
        dsimp only at h
        rw [← J6 (G0.1 hm₁).2, ← J6 (G0.1 hm₂).2, h]
    have hleS : (d : ℝ) * ∑ m ∈ 𝒟.filter (d ∣ ·), (m.totient : ℝ)⁻¹ ≤ S := by
      rw [hfactor, ← mul_assoc, ← Z8, o7 u1, sum_mul_sum, ← sum_product']
      have him : ∑ p ∈ d.divisors ×ˢ R, (p.1.totient : ℝ)⁻¹ * (p.2.totient : ℝ)⁻¹ =
          ∑ n ∈ (d.divisors ×ˢ R).image (λ p ↦ p.1 * p.2), (n.totient : ℝ)⁻¹ := by
        rw [F1]
        · refine E1 rfl λ p hp ↦ ?_
          obtain ⟨he, hr⟩ := G2.1 hp
          obtain ⟨m, v, hm_eq⟩ := mem_image.1 hr
          obtain ⟨v𝒟, u⟩ := G0.1 v
          have u2 : p.1.Coprime (m / d) :=
            ((K8.1 (by rw [J6 u]; exact (G0.1 v𝒟).2.1)).1).coprime_dvd_left (K4 he)
          rw [← hm_eq, X7 u2, R6, mul_inv]
        · intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          obtain ⟨he₁, hr₁⟩ := G2.1 hp₁; obtain ⟨he₂, hr₂⟩ := G2.1 hp₂
          obtain ⟨m₁, hm₁, hm₁_eq⟩ := mem_image.1 hr₁; obtain ⟨m₂, hm₂, hm₂_eq⟩ := mem_image.1 hr₂
          have hc₁ : d.Coprime p₁.2 := hm₁_eq ▸ (K8.1 (by rw [J6 (G0.1 hm₁).2]; exact (G0.1 (G0.1 hm₁).1).2.1)).1
          have hc₂ : d.Coprime p₂.2 := hm₂_eq ▸ (K8.1 (by rw [J6 (G0.1 hm₂).2]; exact (G0.1 (G0.1 hm₂).1).2.1)).1
          have hg₁ : Nat.gcd (p₁.1 * p₁.2) d = p₁.1 := by
            rw [Nat.coprime_comm.1 hc₁ |>.gcd_mul_right_cancel, Nat.gcd_eq_left (K4 he₁)]
          have hg₂ : Nat.gcd (p₂.1 * p₂.2) d = p₂.1 := by
            rw [Nat.coprime_comm.1 hc₂ |>.gcd_mul_right_cancel, Nat.gcd_eq_left (K4 he₂)]
          have h1 : p₁.1 = p₂.1 := by rw [← hg₁, heq, hg₂]
          exact O3 h1 (Y2 (O9 he₁) (by rw [← h1] at heq; exact heq))
      rw [him]
      refine E3 (λ n hn ↦ ?_) (λ _ _ _ ↦ by positivity)
      obtain ⟨⟨e, r⟩, hp, rfl⟩ := mem_image.1 hn
      obtain ⟨he, hr⟩ := G2.1 hp
      obtain ⟨m, v, rfl⟩ := mem_image.1 hr
      obtain ⟨v𝒟, u⟩ := G0.1 v
      have hm_sq : Squarefree m := (G0.1 v𝒟).2.1
      have u2 : e.Coprime (m / d) :=
        ((K8.1 (by rw [J6 u]; exact hm_sq)).1).coprime_dvd_left (K4 he)
      have hed : e ≤ d := K5 (J7 z0) (K4 he)
      have hle : e * (m / d) ≤ m := by calc e * (m / d) ≤ d * (m / d) := Nat.mul_le_mul_right _ hed
        _ = m := J6 u
      have hpos : 0 < e * (m / d) := Nat.mul_pos (O9 he) (O7 (K5 (h𝒟_pos m v𝒟) u) (h𝒟_pos d hd))
      refine G0.2 ⟨mem_Icc.2 ⟨hpos, hle.trans (mem_Icc.1 (G0.1 v𝒟).1).2⟩,
        K8.2 ⟨u2, u1.squarefree_of_dvd (K4 he), hm_sq.squarefree_of_dvd (Q8 u)⟩,
        λ hqer ↦ (hq.dvd_mul.1 hqer).elim (λ h ↦ (G0.1 hd).2.2 (h.trans (K4 he)))
          (λ h ↦ (G0.1 v𝒟).2.2 (h.trans (Q8 u)))⟩
    have hnorm : |o d| = |(μ d : ℝ)| * ((d : ℝ) * (∑ m ∈ 𝒟.filter (d ∣ ·), (m.totient : ℝ)⁻¹)) / S := by
      dsimp [o]; rw [abs_mul, abs_div, abs_mul, abs_of_pos w, show |(d : ℝ)| = d from bm (K0 d),
        bm hsum_nn]; ring
    rw [hnorm, div_le_one w]
    calc |(μ d : ℝ)| * ((d : ℝ) * ∑ m ∈ 𝒟.filter (d ∣ ·), (m.totient : ℝ)⁻¹)
        ≤ 1 * S := aA hμ1 hleS (by positivity) bq
      _ = S := ad S
  have hdiag : ∑ j ∈ 𝒟, ∑ l ∈ 𝒟, o j * o l / (Nat.lcm j l : ℝ) = S⁻¹ := by
    have hlcm (j l : ℕ) (h₁ : j ∈ 𝒟) (h₂ : l ∈ 𝒟) :
        (Nat.lcm j l : ℝ)⁻¹ = ∑ e ∈ 𝒟, if e ∣ j ∧ e ∣ l then (e.totient : ℝ) / ((j : ℝ) * l) else 0 := by
      have h10 : (j : ℝ) ≠ 0 := L1.2 (h𝒟_pos j h₁).ne'
      have h20 : (l : ℝ) ≠ 0 := L1.2 (h𝒟_pos l h₂).ne'
      have hg : (Nat.gcd j l : ℝ) * Nat.lcm j l = (j : ℝ) * l := by exact_mod_cast Nat.gcd_mul_lcm j l
      have hl0 : (Nat.lcm j l : ℝ) ≠ 0 := L1.2 (Nat.lcm_ne_zero (h𝒟_pos j h₁).ne' (h𝒟_pos l h₂).ne')
      have hinv : (Nat.lcm j l : ℝ)⁻¹ = (Nat.gcd j l : ℝ) / ((j : ℝ) * l) := by
        rw [inv_eq_one_div, div_eq_div_iff hl0 (ae h10 h20)]; linarith
      rw [hinv, show (Nat.gcd j l : ℝ) = ∑ e ∈ (Nat.gcd j l).divisors, (e.totient : ℝ) by exact_mod_cast (Nat.sum_totient _).symm, sum_div]
      rw [← E5]
      refine E1 ?_ λ _ _ ↦ rfl
      ext e; simp only [G0, Q3, Nat.dvd_gcd_iff]
      refine ⟨λ ⟨⟨h5, he2⟩, _⟩ ↦ ⟨?_, h5, he2⟩, λ ⟨he𝒟, h5, he2⟩ ↦ ⟨⟨h5, he2⟩, (U1 l (h𝒟_pos j h₁)).ne'⟩⟩
      exact G0.2 ⟨mem_Icc.2 ⟨R8 h5 (h𝒟_pos j h₁),
        (K5 (h𝒟_pos j h₁) h5).trans (mem_Icc.1 (G0.1 h₁).1).2⟩,
        (G0.1 h₁).2.1.squarefree_of_dvd h5, λ h ↦ (G0.1 h₁).2.2 (h.trans h5)⟩
    have hstep1 : ∑ j ∈ 𝒟, ∑ l ∈ 𝒟, o j * o l / (Nat.lcm j l : ℝ) =
        ∑ e ∈ 𝒟, (e.totient : ℝ) * (∑ d ∈ 𝒟.filter (e ∣ ·), o d / d) ^ 2 := by
      have hre : ∑ j ∈ 𝒟, ∑ l ∈ 𝒟, o j * o l / (Nat.lcm j l : ℝ) =
          ∑ j ∈ 𝒟, ∑ l ∈ 𝒟, ∑ e ∈ 𝒟, if e ∣ j ∧ e ∣ l then (e.totient : ℝ) * (o j / j) * (o l / l) else 0 := by
        refine E1 rfl λ j h₁ ↦ E1 rfl λ l h₂ ↦ ?_
        rw [Z8, hlcm j l h₁ h₂, F4]
        refine E1 rfl λ e _ ↦ by split_ifs <;> ring
      rw [hre]
      trans ∑ j ∈ 𝒟, ∑ e ∈ 𝒟, ∑ l ∈ 𝒟, if e ∣ j ∧ e ∣ l then (e.totient : ℝ) * (o j / j) * (o l / l) else 0
      · exact E1 rfl λ _ _ ↦ F0
      rw [F0]
      refine E1 rfl λ e _ ↦ ?_
      rw [sq, sum_mul_sum, F4, E5 (s := 𝒟)]
      refine E1 rfl λ j _ ↦ ?_
      by_cases h5 : e ∣ j
      · rw [aE h5, F4, E5 (s := 𝒟)]; refine E1 rfl λ l _ ↦ by by_cases he2 : e ∣ l <;> simp [h5, he2, mul_assoc]
      · simp [h5]
    have hinner : ∀ e ∈ 𝒟, ∑ d ∈ 𝒟.filter (e ∣ ·), o d / d = (μ e : ℝ) / (S * e.totient) := λ e he ↦ by
      have h1 : ∑ d ∈ 𝒟.filter (e ∣ ·), o d / d =
          S⁻¹ * ∑ d ∈ 𝒟.filter (e ∣ ·), ∑ m ∈ 𝒟, if d ∣ m then (μ d : ℝ) * (m.totient : ℝ)⁻¹ else 0 := by
        rw [F4]; refine E1 rfl λ d hd ↦ ?_
        have z0 : (d : ℝ) ≠ 0 := L1.2 (h𝒟_pos d (G0.1 hd).1).ne'
        have hrewrite : o d / d = S⁻¹ * ((μ d : ℝ) * ∑ m ∈ 𝒟.filter (d ∣ ·), (m.totient : ℝ)⁻¹) := by
          dsimp [o]; field_simp [z0, w.ne']
        rw [hrewrite]; congr 1; rw [← E5 (s := 𝒟), F4]
      rw [h1, F0]
      have h2 : ∑ m ∈ 𝒟, ∑ d ∈ 𝒟.filter (e ∣ ·), (if d ∣ m then (μ d : ℝ) * (m.totient : ℝ)⁻¹ else 0) =
          (μ e : ℝ) * (e.totient : ℝ)⁻¹ := by
        have h3 : ∀ m ∈ 𝒟, (∑ d ∈ 𝒟.filter (e ∣ ·), if d ∣ m then (μ d : ℝ) * (m.totient : ℝ)⁻¹ else 0) =
            if m = e then (μ e : ℝ) * (e.totient : ℝ)⁻¹ else 0 := λ m v ↦ by
          by_cases hem : e ∣ m
          · have h0 : (𝒟.filter (e ∣ ·)).filter (· ∣ m) = m.divisors.filter (e ∣ ·) := by
              ext d; simp only [G0, Q3]
              refine ⟨λ ⟨⟨_, hed⟩, u⟩ ↦ ⟨⟨u, (h𝒟_pos m v).ne'⟩, hed⟩, λ ⟨⟨u, _⟩, hed⟩ ↦ ⟨⟨?_, hed⟩, u⟩⟩
              exact G0.2 ⟨mem_Icc.2 ⟨R8 u (h𝒟_pos m v),
                (K5 (h𝒟_pos m v) u).trans (mem_Icc.1 (G0.1 v).1).2⟩,
                (G0.1 v).2.1.squarefree_of_dvd u, λ h ↦ (G0.1 v).2.2 (h.trans u)⟩
            rw [← E5, h0, ← F5, q7 (G0.1 v).2.1 hem]
            split_ifs with hme
            · subst hme; rfl
            · ring
          · rw [ai (λ h : m = e ↦ hem (h ▸ dvd_rfl))]
            refine sum_eq_zero λ d hd ↦ ai λ u ↦ hem ((G0.1 hd).2.trans u)
        rw [E1 rfl h3, G9 𝒟 e, aE he]
      rw [h2]; ring
    rw [hstep1]
    have hsq : ∑ e ∈ 𝒟, (e.totient : ℝ) * (∑ d ∈ 𝒟.filter (e ∣ ·), o d / d) ^ 2 = S⁻¹ ^ 2 * S := by
      rw [F4]; refine E1 rfl λ e he ↦ ?_
      rw [hinner e he]
      have hμ2 : (μ e : ℝ) ^ 2 = 1 := by
        rw [moebius_apply_of_squarefree (G0.1 he).2.1]; push_cast; rw [← pow_mul, Z9, pow_mul]; norm_num
      have he0 : (e.totient : ℝ) ≠ 0 := L1.2 (Q6.2 (h𝒟_pos e he)).ne'
      field_simp [w.ne', he0]; rw [hμ2]
    rw [hsq, sq, mul_assoc, aG w.ne', av]
  set A := (range (x + 1)).filter (· ≡ 1 [MOD q])
  have hsieve_lo : (d4 q x : ℝ) ≤ (D : ℝ) + ∑ n ∈ A, (∑ d ∈ 𝒟.filter (· ∣ n), o d) ^ 2 := by
    let Pset := (range (x + 1)).filter λ p ↦ p.Prime ∧ p ≡ 1 [MOD q]
    have hsub : Pset ⊆ Icc 1 D ∪ A.filter (λ n ↦ n.Prime ∧ D < n) := λ p hp ↦ by
      obtain ⟨hpx, hpp, hp1⟩ := G0.1 hp
      rw [mem_union]; by_cases hle : p ≤ D
      · exact Or.inl (mem_Icc.2 ⟨hpp.pos, hle⟩)
      · exact Or.inr (G0.2 ⟨G0.2 ⟨hpx, hp1⟩, hpp, by omega⟩)
    have hcard : (Pset.card : ℝ) ≤ (D : ℝ) + ((A.filter (λ n ↦ n.Prime ∧ D < n)).card : ℝ) := by
      have h1 := (G3 hsub).trans (G4 _ _)
      rw [X1, Nat.add_sub_cancel] at h1; exact_mod_cast h1
    refine hcard.trans (add_le_add le_rfl ?_)
    have h1 : ((A.filter (λ n ↦ n.Prime ∧ D < n)).card : ℝ) =
        ∑ n ∈ A.filter (λ n ↦ n.Prime ∧ D < n), (∑ d ∈ 𝒟.filter (· ∣ n), o d) ^ 2 := by
      rw [← av ((A.filter (λ n ↦ n.Prime ∧ D < n)).card : ℝ), ← ax, ← E9]
      refine E1 rfl λ n hn ↦ ?_
      obtain ⟨-, hnp, hnD⟩ := G0.1 hn
      have h0 : 𝒟.filter (· ∣ n) = {1} := by
        ext d; simp only [G0, mem_singleton]
        refine ⟨λ ⟨hd𝒟, hdn⟩ ↦ (hnp.eq_one_or_self_of_dvd d hdn).resolve_right (by
          have := (mem_Icc.1 (G0.1 hd𝒟).1).2; omega), λ h ↦ h ▸ ⟨h1D, one_dvd n⟩⟩
      rw [h0, E8, hlam1]; norm_num
    rw [h1]
    exact E3 (G6 _ _) λ _ _ _ ↦ ak _
  have hexpand : ∑ n ∈ A, (∑ d ∈ 𝒟.filter (· ∣ n), o d) ^ 2 =
      ∑ j ∈ 𝒟, ∑ l ∈ 𝒟, o j * o l * (((range (x + 1)).filter λ n ↦ n ≡ 1 [MOD q] ∧ Nat.lcm j l ∣ n).card : ℝ) := by
    have hsq : ∀ n ∈ A, (∑ d ∈ 𝒟.filter (· ∣ n), o d) ^ 2 =
        ∑ j ∈ 𝒟, ∑ l ∈ 𝒟, if Nat.lcm j l ∣ n then o j * o l else 0 := λ n _ ↦ by
      rw [sq, sum_mul_sum, E5 (s := 𝒟)]
      refine E1 rfl λ j _ ↦ ?_
      by_cases h1 : j ∣ n
      · rw [aE h1, E5 (s := 𝒟)]; refine E1 rfl λ l _ ↦ by
          by_cases h2 : l ∣ n <;> simp [h1, h2, Nat.lcm_dvd_iff]
      · simp [h1, Nat.lcm_dvd_iff]
    rw [E1 rfl hsq]
    trans ∑ j ∈ 𝒟, ∑ n ∈ A, ∑ l ∈ 𝒟, if Nat.lcm j l ∣ n then o j * o l else 0
    · exact F0
    refine E1 rfl λ j _ ↦ ?_
    rw [F0]
    refine E1 rfl λ l _ ↦ ?_
    have h0 : A.filter (Nat.lcm j l ∣ ·) = (range (x + 1)).filter λ n ↦ n ≡ 1 [MOD q] ∧ Nat.lcm j l ∣ n := by
      ext n; simp only [A, G0]; tauto
    rw [← E5, h0, E9, ax, Z9]
  have hmain_err : ∑ j ∈ 𝒟, ∑ l ∈ 𝒟, o j * o l *
      (((range (x + 1)).filter λ n ↦ n ≡ 1 [MOD q] ∧ Nat.lcm j l ∣ n).card : ℝ) ≤
      (x : ℝ) / (q * S) + 2 * (D : ℝ) ^ 2 := by
    let err (j l : ℕ) : ℝ :=
      (((range (x + 1)).filter λ n ↦ n ≡ 1 [MOD q] ∧ Nat.lcm j l ∣ n).card : ℝ) - (x : ℝ) / ((q : ℝ) * Nat.lcm j l)
    have hsplit : ∑ j ∈ 𝒟, ∑ l ∈ 𝒟, o j * o l *
        (((range (x + 1)).filter λ n ↦ n ≡ 1 [MOD q] ∧ Nat.lcm j l ∣ n).card : ℝ) =
        (x : ℝ) / q * (∑ j ∈ 𝒟, ∑ l ∈ 𝒟, o j * o l / (Nat.lcm j l : ℝ)) +
        ∑ j ∈ 𝒟, ∑ l ∈ 𝒟, o j * o l * err j l := by
      rw [F4]; simp_rw [F4, ← F2]
      refine E1 rfl λ j _ ↦ E1 rfl λ l _ ↦ ?_
      dsimp [err]; ring
    rw [hsplit, hdiag, ← Z8, div_div]
    refine add_le_add le_rfl ?_
    have hcardD : (𝒟.card : ℝ) ≤ D := by
      have hsub : 𝒟 ⊆ Icc 1 D := G6 _ _
      have h := G3 hsub; rw [X1, Nat.add_sub_cancel] at h; exact_mod_cast h
    calc ∑ j ∈ 𝒟, ∑ l ∈ 𝒟, o j * o l * err j l
        ≤ ∑ _d₁ ∈ 𝒟, ∑ _d₂ ∈ 𝒟, (2 : ℝ) := E2 λ j h₁ ↦ E2 λ l h₂ ↦ by
          have hlpos : 0 < Nat.lcm j l := J7 (Nat.lcm_ne_zero (h𝒟_pos j h₁).ne' (h𝒟_pos l h₂).ne')
          have u2 : q.Coprime (Nat.lcm j l) :=
            hq.coprime_iff_not_dvd.2 λ h ↦ (hq.dvd_mul.1 (h.trans (Nat.lcm_dvd_mul j l))).elim
              (G0.1 h₁).2.2 (G0.1 h₂).2.2
          have he := x4 q (Nat.lcm j l) x hq.pos hlpos u2
          have h1 := hlam_abs j h₁; have h2 := hlam_abs l h₂
          have hprod : |o j * o l * err j l| ≤ 2 := by
            rw [abs_mul, abs_mul]
            calc |o j| * |o l| * |err j l| ≤ 1 * 1 * 2 :=
                  aA (aA h1 h2 (af _) bq) he (af _) (by norm_num)
              _ = 2 := by ring
          exact (ao _).trans hprod
      _ = 2 * (𝒟.card : ℝ) ^ 2 := by simp [sq]; ring
      _ ≤ 2 * (D : ℝ) ^ 2 := by gcongr
  have h1 : (x : ℝ) / (q * S) ≤ 8 * x / (q * Real.log t) := by
    have : (q : ℝ) * (Real.log t / 8) ≤ q * S := Z2 hS_lo hq0.le
    calc (x : ℝ) / (q * S) ≤ (x : ℝ) / (q * (Real.log t / 8)) := aq hx0.le (by positivity) this
      _ = 8 * x / (q * Real.log t) := by field_simp
  have h2 : (D : ℝ) + 2 * (D : ℝ) ^ 2 ≤ 6 * x / (q * Real.log t) := by
    have hDleZ : (D : ℝ) ≤ z := hD_le.trans (Real.sqrt_le_self_iff.2 (Or.inr hz1.le))
    have hlogz : Real.log t ≤ 2 * z := by
      have := O2 (by linarith : 0 < z)
      have hlt2 : Real.log t = 2 * Real.log z := by rw [show z = √t from rfl, W2 (by linarith)]; ring
      linarith
    have h3z : 3 * z * Real.log t ≤ 6 * t := by
      have hzz : z * z = t := Q7 (by linarith)
      nlinarith [Z2 hlogz (show 0 ≤ 3 * z by linarith)]
    calc (D : ℝ) + 2 * (D : ℝ) ^ 2 ≤ 3 * z := by linarith
      _ ≤ 6 * t / Real.log t := (ay hlogt).2 h3z
      _ = 6 * x / (q * Real.log t) := by dsimp [t]; field_simp [hq0.ne', hlogt.ne']
  calc (d4 q x : ℝ) ≤ (D : ℝ) + ((x : ℝ) / (q * S) + 2 * (D : ℝ) ^ 2) := hsieve_lo.trans (by rw [hexpand]; linarith)
    _ ≤ 8 * x / (q * Real.log t) + 6 * x / (q * Real.log t) := by linarith
    _ = 14 * x / (q * Real.log t) := by rw [← add_div]; ring

end BrunTitchmarsh

section HooleyAssembly
open Finset Filter Real NumberField
open scoped Classical Topology

lemma r8 (a : ℤ) (v : 1 < a.natAbs) (M : ℕ) (S : Finset ℕ)
    (r : ∀ p ∈ S, p.Prime ∧ ∃ m ∈ Icc 1 M, (a : ZMod p) ^ m = 1) :
    2 ^ S.card ≤ (2 * a.natAbs) ^ (M * M) := by
  let N := ∏ m ∈ Icc 1 M, (a ^ m - 1).natAbs
  have e : 0 < N := Finset.prod_pos λ m d ↦ Q1.2 λ he ↦ by
    have n := Z4 Int.natAbs (sub_eq_zero.1 he); rw [Int.natAbs_pow] at n
    exact (one_lt_pow₀ v (by have := (mem_Icc.1 d).1; omega)).ne' n
  have w : S ⊆ N.primeFactors := λ p hp ↦ by
    obtain ⟨l, m, d, h⟩ := r p hp
    refine L0.2 ⟨l, dvd_trans ?_ (H3 _ d), e.ne'⟩
    have u : ((a ^ m - 1 : ℤ) : ZMod p) = 0 := by push_cast; rw [h, sub_self]
    exact_mod_cast (Int.natAbs_dvd_natAbs.2 ((O5 _ _).1 u))
  calc 2 ^ S.card = ∏ _ ∈ S, 2 := by simp
    _ ≤ ∏ p ∈ S, p := prod_le_prod' λ p hp ↦ (r p hp).1.two_le
    _ ≤ ∏ p ∈ N.primeFactors, p := prod_le_prod_of_subset_of_one_le' w λ p hp _ ↦ (L0.1 hp).1.one_le
    _ ≤ N := K5 e (Q5 N)
    _ ≤ ∏ _ ∈ Icc 1 M, (2 * a.natAbs) ^ M := prod_le_prod' λ m d ↦ by
        obtain ⟨o, j⟩ := mem_Icc.1 d
        have h0 : 1 ≤ a.natAbs ^ m := Nat.one_le_pow _ _ (by omega)
        calc _ ≤ a.natAbs ^ m + 1 := by simpa [Int.natAbs_pow] using Int.natAbs_sub_le (a ^ m) 1
          _ ≤ 2 ^ m * a.natAbs ^ m := by
              have ht : 2 ≤ (2 : ℕ) ^ m := by simpa using S6 (by decide : 0 < 2) o
              nlinarith
          _ = (2 * a.natAbs) ^ m := (aQ ..).symm
          _ ≤ _ := S6 (by omega) j
    _ = _ := by simp [← pow_mul]

def d3 (a : ℤ) (x : ℕ) : Finset ℕ :=
  x.primesLE.filter λ p ↦ ∃ q : NP, √(x : ℝ) * (log x) ^ 2 < q.val ∧ q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1

lemma x5 (a : ℤ) (r : 1 < a.natAbs) {x : ℕ} (w : 1 < x) :
    ((d3 a x).card : ℝ) * log 2 ≤ (x : ℝ) / (log x) ^ 4 * log (2 * (a.natAbs : ℝ)) := by
  let M := ⌊√(x : ℝ) / (log x) ^ 2⌋₊
  have hx' : 1 < (x : ℝ) := by exact_mod_cast w
  have hl := log_pos hx'
  have e := P7.2 (zero_lt_one.trans hx')
  have v := r8 a r M (d3 a x) λ p h ↦ by
    obtain ⟨h, q, hq, j, he⟩ := G0.1 h
    obtain ⟨u, d⟩ := Nat.mem_primesLE.1 h
    let m := (p - 1) / q.val
    refine ⟨d, m, mem_Icc.2 ⟨O7 (K5 (Nat.sub_pos_of_lt d.one_lt) j) q.2.pos, U5 ?_⟩, he⟩
    have l : (m : ℝ) * q.val ≤ x := by exact_mod_cast (W3 j).le.trans ((Nat.sub_le _ _).trans u)
    have n := (Z2 hq.le (K0 m)).trans l
    refine (ay (sq_pos_of_pos hl)).2 (le_of_mul_le_mul_right (a := √(x : ℝ)) ?_ e)
    calc (m : ℝ) * (log x) ^ 2 * √(x : ℝ) = (m : ℝ) * (√(x : ℝ) * (log x) ^ 2) := by ring
      _ ≤ _ := n
      _ = √(x : ℝ) * √(x : ℝ) := (Q7 (by positivity)).symm
  have hf' : (2 : ℝ) ^ (d3 a x).card ≤ (2 * (a.natAbs : ℝ)) ^ (M * M) := by exact_mod_cast v
  have o := M0 (by positivity) hf'; rw [R4, R4] at o
  have ha' : 1 < (a.natAbs : ℝ) := by exact_mod_cast r
  refine o.trans (Z3 ?_ (L2 (by linarith)))
  rw [R6]
  calc (M : ℝ) * M ≤ (√(x : ℝ) / (log x) ^ 2) * (√(x : ℝ) / (log x) ^ 2) :=
        mul_self_le_mul_self (K0 _) (U6 (by positivity))
    _ = _ := by rw [div_mul_div_comm, Q7 (by positivity)]; ring

lemma l1 : ∀ᶠ x : ℕ in atTop, (x : ℝ) * (log 2 / 2) ≤ (x.primeCounting : ℝ) * log x := by
  have e : Tendsto (λ n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (aj (x := (1 : ℝ)))
  filter_upwards [e.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < log 2 / 4 by positivity)), eventually_gt_atTop 1] with x hb d
  have hx' : 1 < (x : ℝ) := by exact_mod_cast d
  have h := (az (M1 hx')).1 (Chebyshev.pi_ge x)
  change ‖log ((x : ℝ) + 1)‖ ≤ (log 2 / 4) * ‖(x : ℝ) + 1‖ at hb
  rw [Q2, Q2, bm (show 0 ≤ (x : ℝ) + 1 by positivity)] at hb
  nlinarith [(ao _).trans hb, Z7 (bh.2 hx'.le) (L2 (by norm_num : 1 ≤ (2 : ℝ)))]

lemma A2 (a : ℤ) (ha : 1 < a.natAbs) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ((d3 a x).card : ℝ) / x.primeCounting < ε := by
  let A := log (2 * (a.natAbs : ℝ)); let c := log 2 / 2
  have j : 0 < c := by dsimp [c]; positivity
  have h : Tendsto (λ n : ℕ ↦ A / (log (n : ℝ)) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (Real.tendsto_log_atTop.comp ab))
  filter_upwards [l1, eventually_gt_atTop 1,
    h.eventually_lt_const (am (am hε j) (M1 (by norm_num : 1 < (2 : ℝ))))] with x r l u
  have hx' : 1 < (x : ℝ) := by exact_mod_cast l
  have e := M1 hx'
  have o : 0 < (x.primeCounting : ℝ) := by
    by_contra! hn; exact (am (zero_lt_one.trans hx') j).not_ge (r.trans (mul_nonpos_of_nonpos_of_nonneg hn e.le))
  rw [div_lt_iff₀ o]
  refine (mul_lt_mul_iff_left₀ (am e (M1 (by norm_num : 1 < (2 : ℝ))))).1 ?_
  have v := (div_lt_iff₀ (aP e 3)).1 u
  have w := (ay (aP e 4)).1 (show ((d3 a x).card : ℝ) * log 2 ≤ ((x : ℝ) * A) / (log x) ^ 4 by
    simpa only [aM] using x5 a ha l)
  have ht' := bF v (zero_lt_one.trans hx')
  have d : ((d3 a x).card : ℝ) * log 2 * log x < (x : ℝ) * c * ε * log 2 :=
    (mul_lt_mul_iff_left₀ (aP e 3)).1 (by nlinarith only [w, ht'])
  have hp' := Z3 r (show 0 ≤ ε * log 2 by positivity)
  dsimp [c] at d; nlinarith only [d, hp']

def c8 (a : ℤ) (q x : ℕ) : Finset ℕ :=
  x.primesLE.filter λ p ↦ √(x : ℝ) < p ∧ (a : ZMod p) ≠ 0 ∧ q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1

lemma t6 (a : ℤ) (h2 : 1 < a.natAbs) (h1 : HH a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x q : ℕ, 4 ≤ log x → a.natAbs ≤ x → q.Prime → a.natAbs < q → q ≤ x →
      ((c8 a q x).card : ℝ) * log x ≤ (16 / 3 : ℝ) * x / ((q : ℝ) * (q - 1)) + C * √(x : ℝ) * (log x) ^ 3 := by
  obtain ⟨B, hB, l⟩ := p6
  refine ⟨8 * B, by positivity, λ x q hx hax hq hqbig hqx ↦ ?_⟩
  let K := ο a q
  let : NumberField K := NumberField.of_module_finite ℚ K
  let n : ℝ := finrank ℚ K
  have e : 0 < n := by dsimp [n]; exact_mod_cast P2 (R := ℚ) (M := K)
  have u : a ≠ 0 := by omega
  have hψ := l K (h1 q hq.squarefree) x hx
  have h0 : n = (q : ℝ) * (q - 1) := by
    change (κ a q : ℝ) = _
    rw [x2 hq u (λ d hd ↦ by have := n9 d hd.symm h2; omega),
      R6, Z0 hq.one_lt.le, Nat.cast_one]
  have hd := v2 u hq
  have r : (0 : ℝ) < (discr K).natAbs := by exact_mod_cast Q1.2 (I5 K)
  have v : (0 : ℝ) < x := by exact_mod_cast hq.pos.trans_le hqx
  have hD : log (discr K).natAbs ≤ 3 * n * log x := by
    have h : ((discr K).natAbs : ℝ) ≤ ((x : ℝ) ^ 3) ^ κ a q := by
      refine (show ((discr K).natAbs : ℝ) ≤ ((q : ℝ) ^ 2 * a.natAbs) ^ κ a q by exact_mod_cast hd).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ _; rw [bn (x : ℝ) 2]; gcongr
    have H := log_le_log r h; rw [log_pow, log_pow] at H; change _ ≤ n * (3 * log x) at H; linarith
  let S := c8 a q x
  have w : (S.card : ℝ) * (n * log x / 2) ≤ ∑ p ∈ Icc 1 x, ℓ K p := by
    rw [← ax, ← E9]
    refine (E2 (g := λ p ↦ ℓ K p) λ p hp ↦ ?_).trans
      (E3 (λ p hp ↦ by have h := Nat.mem_primesLE.1 (G0.1 hp).1; exact mem_Icc.2 ⟨h.2.pos, h.1⟩)
        (λ p _ _ ↦ ρ K p))
    obtain ⟨h, hs, ha', hd', hw⟩ := G0.1 hp
    have H := i4 (Nat.mem_primesLE.1 h).2 hq.pos ha' hd' hw
    change ℓ K p = n * log p at H; rw [H]
    have j := log_le_log (sqrt_pos.2 v) hs.le; rw [log_sqrt v.le] at j
    nlinarith [Z2 j e.le]
  have j := w.trans hψ
  have hE : log (discr K).natAbs + n ≤ 4 * n * log x := by nlinarith [Z2 hx e.le]
  have o := Z2 hE (show 0 ≤ B * √(x : ℝ) * (log x) ^ 2 by positivity)
  rw [← h0]; refine (mul_le_mul_iff_left₀ e).1 ?_
  rw [add_mul, div_mul_cancel₀ _ e.ne']
  change (S.card : ℝ) * (n * log x / 2) ≤ 8 / 3 * (x : ℝ) + B * √(x : ℝ) * (log x) ^ 2 * (log (discr K).natAbs + n) at j
  change (S.card : ℝ) * log x * n ≤ _; linarith only [j, o]

lemma r9 {B : ℝ} (o : 2 ≤ B) :
    ∑ q ∈ (Ioc ⌊B⌋₊ ⌊2 * B⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ ≤ 2 * log 4 / log B := by
  have e : 0 < B := by linarith
  have h : 0 < log B := M1 (by linarith)
  set Q := (Ioc ⌊B⌋₊ ⌊2 * B⌋₊).filter Nat.Prime
  have j : ∀ q ∈ Q, B < q := λ q d ↦ (Nat.floor_lt e.le).1 (mem_Ioc.1 (G0.1 d).1).1
  have l : (Q.card : ℝ) * log B ≤ 2 * B * log 4 := by
    have hθ : ∑ q ∈ Q, log q ≤ Chebyshev.theta (2 * B) := by
      rw [Chebyshev.theta]
      exact E3 (λ q d ↦ by
        simp only [Q, G0, mem_Ioc] at d ⊢; exact ⟨⟨by omega, d.1.2⟩, d.2⟩) (λ q _ _ ↦ Real.log_natCast_nonneg q)
    have n : (Q.card : ℝ) * log B ≤ ∑ q ∈ Q, log q := by
      rw [← ax, ← E9]; exact E2 λ q d ↦ M0 e (j q d).le
    linarith [Chebyshev.theta_le_log4_mul_x (x := 2 * B) (by linarith)]
  calc ∑ q ∈ Q, (q : ℝ)⁻¹ ≤ ∑ _q ∈ Q, B⁻¹ := E2 λ q d ↦ bB e (j q d).le
    _ = Q.card * B⁻¹ := by rw [E9, ax]
    _ ≤ 2 * log 4 / log B := by
        rw [ay h]
        calc (Q.card : ℝ) * B⁻¹ * log B = (Q.card * log B) * B⁻¹ := by ring
          _ ≤ (2 * B * log 4) * B⁻¹ := by gcongr
          _ = 2 * log 4 := by field_simp

lemma v9 {A : ℝ} (l : 2 ≤ A) (J : ℕ) :
    ∑ q ∈ (Ioc ⌊A⌋₊ ⌊A * 2 ^ J⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ ≤ J * (2 * log 4 / log A) := by
  have e : 0 < log A := M1 (by linarith)
  induction J with
  | zero => simp
  | succ J ih =>
    have h : A ≤ A * 2 ^ J := bH (by linarith) (one_le_pow₀ (by norm_num))
    rw [E5, ← sum_Ioc_consecutive _ (Nat.floor_mono h) (Nat.floor_mono (by
      rw [bn]; nlinarith [aP (show (0 : ℝ) < 2 by norm_num) J])), ← E5, ← E5]
    have d := r9 (B := A * 2 ^ J) (by linarith)
    rw [show 2 * (A * 2 ^ J) = A * 2 ^ (J + 1) by ring] at d
    have j : 2 * log 4 / log (A * 2 ^ J) ≤ 2 * log 4 / log A :=
      aq (by positivity) e (M0 (by linarith) h)
    push_cast; linarith

def c0 (x : ℝ) : ℝ := √x / (log x) ^ 5
def n1 (x : ℝ) : ℝ := √x * (log x) ^ 2
def o8 (x : ℝ) : Finset ℕ := (Ioc ⌊c0 x⌋₊ ⌊n1 x⌋₊).filter Nat.Prime

lemma D4 {x : ℕ} (hx : 4096 ≤ log x) :
    ∑ q ∈ o8 x, (d4 q x : ℝ) ≤ 21504 * (x : ℝ) * log (log x) / (log x) ^ 2 := by
  let L := log (x : ℝ); let l := log L
  have d : 0 < L := by linarith
  have e : 0 < (x : ℝ) := O0.2 (J7 λ h ↦ by subst h; norm_num at hx)
  have hl1 : 1 ≤ l := by rw [← log_exp 1]; exact log_le_log (exp_pos _) (by linarith [exp_one_lt_d9])
  have h5 : l ≤ L / 32 := by
    have he := log_le_rpow_div d.le (by norm_num : (0 : ℝ) < 1 / 2); rw [← sqrt_eq_rpow] at he
    have hs : 64 ≤ √L := (le_sqrt (by norm_num) d.le).2 (by linarith)
    dsimp [l]; nlinarith [N6 d.le]
  have u2 : L / 4 ≤ log (c0 x) := by
    rw [c0, log_div (sqrt_pos.2 e).ne' (aP d _).ne', log_sqrt e.le, log_pow]
    change L / 4 ≤ L / 2 - 5 * l; linarith
  have hA : 2 ≤ c0 x :=
    (log_le_log_iff (by norm_num) (aY (sqrt_pos.2 e) (aP d _))).1
      (by change log 2 ≤ log (c0 x); linarith [log_two_lt_d9])
  let J := ⌈7 * l / log 2⌉₊
  have u := log_two_gt_d9
  have h1 : 7 * l / log 2 ≤ (J : ℝ) := Nat.le_ceil _
  have hc : n1 x ≤ c0 x * 2 ^ J := by
    have h0 : L ^ 7 ≤ (2 : ℝ) ^ J := by
      rw [← Real.rpow_natCast L, Real.rpow_def_of_pos d, ← Real.rpow_natCast 2, Real.rpow_def_of_pos (by norm_num), M5]
      rw [az (by linarith)] at h1; change l * 7 ≤ log 2 * J; linarith
    change √(x : ℝ) * L ^ 2 ≤ √(x : ℝ) / L ^ 5 * 2 ^ J
    rw [aM, ay (aP d 5)]
    calc _ = √(x : ℝ) * L ^ 7 := by ring
      _ ≤ _ := Z2 h0 (sqrt_nonneg _)
  have hJ : (J : ℝ) ≤ 16 * l := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 7 * l / log 2 by positivity)
    have h' : 7 * l / log 2 ≤ 15 * l := by rw [az (by linarith)]; nlinarith [Z7 (by linarith : 0 ≤ l) (bh.2 u.le)]
    change (⌈7 * l / log 2⌉₊ : ℝ) ≤ _; linarith
  have w : ∑ q ∈ o8 x, (q : ℝ)⁻¹ ≤ 384 * l / L := by
    refine (E3 (λ q n ↦ by
      simp only [o8, G0, mem_Ioc] at n ⊢; exact ⟨⟨n.1.1, n.1.2.trans (Nat.floor_mono hc)⟩, n.2⟩) (λ _ _ _ ↦ by positivity)).trans
      ((v9 hA J).trans ?_)
    calc _ ≤ (16 * l) * (2 * 3 / (L / 4)) := by
          have h4 := O2 (by norm_num : (0 : ℝ) < 4)
          have : 0 < log (c0 x) := by linarith
          have : 0 < log 4 := by positivity
          gcongr; first | positivity | linarith
      _ = _ := by ring
  have r (q : ℕ) (n : q ∈ o8 x) : (d4 q x : ℝ) ≤ 56 * (x : ℝ) / L * (q : ℝ)⁻¹ := by
    obtain ⟨h2, v⟩ := G0.1 n
    have j : 0 < (q : ℝ) := by exact_mod_cast v.pos
    have h3 : (q : ℝ) ≤ n1 x := (Nat.le_floor_iff (by dsimp [n1]; positivity)).1 (mem_Ioc.1 h2).2
    have o := log_le_log j h3
    rw [n1, log_mul (sqrt_pos.2 e).ne' (aP d _).ne', log_pow, log_sqrt e.le] at o
    have z0 : L / 4 ≤ log ((x : ℝ) / q) := by
      rw [log_div e.ne' j.ne']; change log (q : ℝ) ≤ L / 2 + 2 * l at o; change L / 4 ≤ L - log (q : ℝ); linarith
    have u1 : (q : ℝ) < x := (one_lt_div j).1 ((log_pos_iff (by positivity)).1 (by linarith : 0 < log ((x : ℝ) / q)))
    refine (y6 v u1).trans ?_
    calc _ ≤ 14 * (x : ℝ) / ((q : ℝ) * (L / 4)) := by gcongr
      _ = _ := by field_simp; ring
  refine (E2 r).trans ?_
  rw [← F4]
  refine (Z2 w (by positivity : 0 ≤ 56 * (x : ℝ) / L)).trans ?_
  change _ ≤ 21504 * (x : ℝ) * l / L ^ 2; apply le_of_eq; ring

def p0 (x : ℕ) (P : Finset NP) : Finset ℕ :=
  (Nat.primesLE ⌊c0 x⌋₊).filter λ q ↦ q ∉ P.image Subtype.val

def B7 (q : ℕ) : ℝ := 1 / ((q : ℝ) * (q - 1))

lemma A3 : Summable B7 := by
  refine ((Real.summable_nat_pow_inv.2 (by decide : 1 < 2)).mul_left 2).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 2] with q hq
  have h : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have d : 0 < (q : ℝ) - 1 := by linarith
  rw [B7, J9 (by positivity), ← Z8, ah (by positivity) (by positivity)]
  nlinarith [Z7 (bh.2 h) (by linarith : 0 ≤ (q : ℝ))]

lemma y7 {a : ℤ} (h0 : 1 < a.natAbs)
    (u : HH a) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ P : Finset NP in atTop, ∀ᶠ x : ℕ in atTop,
      (∑ q ∈ p0 x P, ((c8 a q x).card : ℝ)) * log x < η * x := by
  obtain ⟨C, hC, j⟩ := t6 a h0 u
  obtain ⟨T, hT⟩ := summable_iff_vanishing_norm.1 A3 (η / 12) (by positivity)
  filter_upwards [eventually_ge_atTop ((T ∪ Finset.range (a.natAbs + 1)).subtype Nat.Prime)] with P hP
  have ht := Real.tendsto_log_atTop.comp (ab (R := ℝ))
  have r : Tendsto (λ x : ℕ ↦ C / (log x) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht)
  filter_upwards [ht.eventually_ge_atTop 4, eventually_ge_atTop a.natAbs,
    eventually_ge_atTop 2, r.eventually_lt_const (show 0 < η / 2 by positivity)] with x hx ha hx2 herr
  change 4 ≤ log (x : ℝ) at hx
  let Q := p0 x P
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hL : 0 < log x := by linarith
  have e : 0 ≤ c0 x := by dsimp [c0]; positivity
  have hcut' : c0 x ≤ x :=
    (bd (sqrt_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ log x))).trans (sqrt_le_self_iff.2 (Or.inr hx'))
  have l (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ q ≤ x := by
    have h := Nat.mem_primesLE.1 (G0.1 hq).1
    exact ⟨h.2, by exact_mod_cast ((Nat.le_floor_iff e).1 h.1).trans hcut'⟩
  have o : Disjoint Q T := V4.2 λ q hq ht' ↦
    (G0.1 hq).2 (mem_image.2 ⟨⟨q, (l q hq).1⟩, hP (H1.2 (mem_union_left _ ht')), rfl⟩)
  have v (q : ℕ) (hq : q ∈ Q) : a.natAbs < q := by
    by_contra! hle
    exact (G0.1 hq).2 (mem_image.2 ⟨⟨q, (l q hq).1⟩,
      hP (H1.2 (mem_union_right _ (mem_range.2 (Nat.lt_succ_of_le hle)))), rfl⟩)
  have hm := (ao _).trans_lt (hT Q o)
  have hc : (Q.card : ℝ) ≤ c0 x := by
    have n := G3 (show Q ⊆ Icc 1 ⌊c0 x⌋₊ from λ q hq ↦ by
      have h := Nat.mem_primesLE.1 (G0.1 hq).1; exact mem_Icc.2 ⟨h.2.pos, h.1⟩)
    simp only [X1] at n
    exact (T6.2 (show Q.card ≤ ⌊c0 x⌋₊ by omega)).trans (U6 e)
  have hs (q : ℕ) (hq : q ∈ Q) : ((c8 a q x).card : ℝ) * log x ≤
      (16 / 3 : ℝ) * x * B7 q + C * √(x : ℝ) * (log x) ^ 3 := by
    simpa [B7, Z8] using j x q hx ha (l q hq).1 (v q hq) (l q hq).2
  rw [F5]; refine (E2 hs).trans_lt ?_
  rw [F2, ← F4, E9, ax]
  have d := Z3 hc (show 0 ≤ C * √(x : ℝ) * (log x) ^ 3 by positivity)
  have w : c0 x * (C * √(x : ℝ) * (log x) ^ 3) = (C / (log x) ^ 2) * x := by
    rw [c0]; field_simp; nlinarith only [N6 (by positivity : 0 ≤ (x : ℝ))]
  rw [w] at d
  nlinarith only [bA herr (by linarith : 0 < (x : ℝ)),
    bF hm (show 0 < (16 / 3 : ℝ) * x by positivity), d, am hη (by linarith : 0 < (x : ℝ))]

def y8 (a : ℤ) (P : Finset NP) : Set ℕ :=
  {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧ ∃ q : NP, q ∉ P ∧ q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1}

def k0 (a : ℤ) (P : Finset NP) (x : ℕ) : Finset ℕ :=
  x.primesLE.filter λ p ↦ p ∈ y8 a P

lemma A4 (a : ℤ) (P : Finset NP) (x : ℕ) :
    ((k0 a P x).card : ℝ) ≤ √(x : ℝ) + ∑ q ∈ p0 x P, ((c8 a q x).card : ℝ) +
      ∑ q ∈ o8 x, (d4 q x : ℝ) + (d3 a x).card := by
  let S := Icc 1 ⌊√(x : ℝ)⌋₊
  let A := (p0 x P).biUnion λ q ↦ c8 a q x
  let e (q : ℕ) := (range (x + 1)).filter λ p ↦ p.Prime ∧ p ≡ 1 [MOD q]
  let B := (o8 x).biUnion e
  have l : k0 a P x ⊆ S ∪ A ∪ B ∪ d3 a x := λ p v ↦ by
    obtain ⟨d, hp', w, q, u, j, hw⟩ := G0.1 v
    simp only [mem_union]
    by_cases hs : (p : ℝ) ≤ √(x : ℝ)
    · exact Or.inl (Or.inl (Or.inl (mem_Icc.2 ⟨hp'.pos, U5 hs⟩)))
    by_cases hl : (q.val : ℝ) ≤ c0 x
    · refine Or.inl (Or.inl (Or.inr (H0.2 ⟨q.val, G0.2 ⟨Nat.mem_primesLE.2 ⟨U5 hl, q.2⟩, λ h ↦ ?_⟩,
        G0.2 ⟨d, lt_of_not_ge hs, w, j, hw⟩⟩)))
      obtain ⟨r, hr, n⟩ := mem_image.1 h; exact u ((K2 n : r = q) ▸ hr)
    by_cases hu : (q.val : ℝ) ≤ n1 x
    · exact Or.inl (Or.inr (H0.2 ⟨q.val,
        G0.2 ⟨mem_Ioc.2 ⟨(Nat.floor_lt (by dsimp [c0]; positivity)).2 (lt_of_not_ge hl), U5 hu⟩, q.2⟩,
        G0.2 ⟨mem_range.2 (by have := (Nat.mem_primesLE.1 d).1; omega), hp', ((Nat.modEq_iff_dvd' hp'.one_lt.le).2 j).symm⟩⟩))
    · exact Or.inr (G0.2 ⟨d, q, lt_of_not_ge hu, j, hw⟩)
  have hU := G3 l
  have hA : A.card ≤ ∑ q ∈ p0 x P, (c8 a q x).card := card_biUnion_le
  have hB : B.card ≤ ∑ q ∈ o8 x, (e q).card := card_biUnion_le
  have hS : S.card = ⌊√(x : ℝ)⌋₊ := by simp [S]
  have h : (k0 a P x).card ≤ ⌊√(x : ℝ)⌋₊ + ∑ q ∈ p0 x P, (c8 a q x).card +
      ∑ q ∈ o8 x, (e q).card + (d3 a x).card := by
    have := G4 (S ∪ A ∪ B) (d3 a x); have := G4 (S ∪ A) B; have := G4 S A; omega
  have o (q : ℕ) : (e q).card = d4 q x := rfl
  simp_rw [o] at h
  refine (T6 (α := ℝ).2 h).trans ?_; push_cast; gcongr; exact U6 (sqrt_nonneg _)

lemma B4 (a : ℤ) (ha : 1 < a.natAbs)
    (v : HH a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ P : Finset NP in atTop, ∀ᶠ x : ℕ in atTop,
      ((k0 a P x).card : ℝ) / x.primeCounting < ε := by
  let c := log 2 / 2; have hc : 0 < c := by dsimp [c]; positivity
  let η := ε * c / 5; have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [y7 ha v η hη] with P hP
  have n := ab (R := ℝ)
  have w := Real.tendsto_log_atTop.comp n
  have hm := w.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < η / 21504 by positivity))
  have hs := n.eventually ((au (by norm_num : 0 < (1 / 2 : ℝ))).bound hη)
  filter_upwards [hP, l1, A2 a ha (ε / 4) (by positivity),
    hm, hs, w.eventually_ge_atTop 4096, eventually_ge_atTop 2] with x j hcount hlarge l hsqrt hx hx2
  change 4096 ≤ log x at hx
  have r : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have e : 0 < log x := by linarith
  have hπ : 0 < (x.primeCounting : ℝ) := by
    change (x : ℝ) * c ≤ (x.primeCounting : ℝ) * log x at hcount
    by_contra! h; exact (am r hc).not_ge (hcount.trans (mul_nonpos_of_nonpos_of_nonneg h e.le))
  rw [div_lt_iff₀ hπ] at hlarge ⊢
  change ‖log (log x)‖ ≤ η / 21504 * ‖log (x : ℝ)‖ at l
  rw [J9 e.le] at l
  have hmid' := (ao _).trans l
  change ‖log x‖ ≤ η * ‖(x : ℝ) ^ (1 / 2 : ℝ)‖ at hsqrt
  rw [← sqrt_eq_rpow, J9 (sqrt_nonneg _), J9 e.le] at hsqrt
  have hs' := Z2 hsqrt (sqrt_nonneg (x : ℝ))
  have u : √(x : ℝ) * log x ≤ η * x := by nlinarith [N6 r.le]
  have o := D4 hx
  have d : (∑ q ∈ o8 x, (d4 q x : ℝ)) * log x ≤ η * x := by
    refine (mul_le_mul_iff_left₀ e).1 ?_
    rw [ay (sq_pos_of_pos e)] at o
    nlinarith only [o, Z2 hmid' (show 0 ≤ 21504 * (x : ℝ) by positivity)]
  have hc' := Z2 hcount (show 0 ≤ ε by positivity)
  have hb := Z3 (A4 a P x) e.le
  refine (mul_lt_mul_iff_left₀ e).1 ?_
  dsimp [η, c] at u d j
  nlinarith only [hb, u, d, j, hc', bA hlarge e, am (am hε hπ) e]

theorem hooley_tail (a : ℤ) (j : 1 < a.natAbs)
    (h : HH a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ P : Finset NP in Filter.atTop, ∀ᶠ x : ℕ in Filter.atTop,
      {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧ ∃ q : NP, q ∉ P ∧ q.val ∣ p - 1 ∧
        (a : ZMod p) ^ ((p - 1) / q.val) = 1}.partialDensity {p | p.Prime} x < ε := by
  filter_upwards [B4 a j h ε hε] with P hP
  obtain ⟨N, l⟩ := eventually_atTop.1 hP
  refine eventually_atTop.2 ⟨N + 1, λ x hx ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
  have d : ({p : ℕ | p.Prime} ∩ Set.Iio (n + 1)) = (n.primesLE : Set ℕ) := by
    ext p; simp [Nat.mem_primesLE, and_comm]
  have e : (y8 a P ∩ {p : ℕ | p.Prime}) ∩ Set.Iio (n + 1) = (k0 a P n : Set ℕ) := by
    ext p; simp only [k0, Finset.mem_coe, G0, Nat.mem_primesLE, P8,
      Set.mem_Iio, R3, Nat.lt_succ_iff]; tauto
  change (y8 a P).partialDensity {p | p.Prime} (n + 1) < ε
  rw [Set.partialDensity, d, e, P9, P9, Nat.primesLE_card_eq_primeCounting]
  exact l n (by omega)

end HooleyAssembly

end KummerBrunHooley

end
end OMA_Artin

theorem OMA.solution : OMA.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_variants_part_ii_power_squarefreePart_modeq_one_R1.H2 := by
  intro a m b hab hnp hm _ _ hRH ε hε
  have hb1 : 1 < b := by
    by_contra h
    have h0 : b = 0 ∨ b = 1 := by omega
    rcases h0 with rfl | rfl
    · exact hnp 2 0 (by omega) (by norm_num)
    · exact hnp 2 1 (by omega) (by norm_num)
  have ha : 1 < ((a : ℤ)).natAbs := by
    rw [Int.natAbs_natCast, hab]; exact Nat.one_lt_pow (by omega) hb1
  simpa only [Int.cast_natCast] using OMA_Artin.hooley_tail (a : ℤ) ha hRH ε hε
