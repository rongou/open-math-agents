import FormalConjectures.ErdosProblems.«967»
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/- Credit: @samuelmichelich (Codex, gpt-6.2-sol).
   The merged R1 by @LordMike supplies the summand identity and quadratic argument.
   Phase bounds follow @perturbedmuffin. Earlier interval work is due to @aptimass. -/

namespace OMA.R_Erdos967_erdos_967_variants_two_three_five_R2

private theorem norm_thirty_add_sq (z : ℂ) (unit : ‖z‖ = 1) (a : ℝ) :
    ‖(30 : ℂ) + (a : ℂ) * z‖ ^ 2 = 900 + a ^ 2 + 60 * a * z.re := by
  have components : z.re ^ 2 + z.im ^ 2 = 1 := by
    have eq := Complex.sq_norm z
    rw [unit, Complex.normSq_apply] at eq
    nlinarith only [eq]
  calc
    _ = (30 + a * z.re) ^ 2 + (a * z.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    _ = _ := by linear_combination a ^ 2 * components

theorem zero_forces_phase_bounds {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (zero : 30 + 15 * a + 10 * b + 6 * c = 0) :
    a.re ≤ -(869 / 900 : ℝ) ∧ b.re ≤ -(559 / 600 : ℝ) ∧ c.re ≤ -(311 / 360 : ℝ) := by
  have boundA : ‖(30 : ℂ) + 15 * a‖ ≤ 16 := by
    rw [show (30 : ℂ) + 15 * a = -(10 * b + 6 * c) by linear_combination zero, norm_neg]
    calc
      _ ≤ ‖(10 : ℂ) * b‖ + ‖(6 : ℂ) * c‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, norm_mul, hb, hc]; norm_num
  have boundB : ‖(30 : ℂ) + 10 * b‖ ≤ 21 := by
    rw [show (30 : ℂ) + 10 * b = -(15 * a + 6 * c) by linear_combination zero, norm_neg]
    calc
      _ ≤ ‖(15 : ℂ) * a‖ + ‖(6 : ℂ) * c‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, norm_mul, ha, hc]; norm_num
  have boundC : ‖(30 : ℂ) + 6 * c‖ ≤ 25 := by
    rw [show (30 : ℂ) + 6 * c = -(15 * a + 10 * b) by linear_combination zero, norm_neg]
    calc
      _ ≤ ‖(15 : ℂ) * a‖ + ‖(10 : ℂ) * b‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, norm_mul, ha, hb]; norm_num
  have sqA : ‖(30 : ℂ) + 15 * a‖ ^ 2 ≤ (16 : ℝ) ^ 2 := by gcongr
  have sqB : ‖(30 : ℂ) + 10 * b‖ ^ 2 ≤ (21 : ℝ) ^ 2 := by gcongr
  have sqC : ‖(30 : ℂ) + 6 * c‖ ^ 2 ≤ (25 : ℝ) ^ 2 := by gcongr
  have eqA := norm_thirty_add_sq a ha 15
  have eqB := norm_thirty_add_sq b hb 10
  have eqC := norm_thirty_add_sq c hc 6
  norm_num at eqA eqB eqC
  exact ⟨by linarith only [sqA, eqA], by linarith only [sqB, eqB], by linarith only [sqC, eqC]⟩

theorem phase_radius_of_cos_comparison {angle width : ℝ} (widthPositive : 0 ≤ width)
    (widthSmall : width ≤ Real.pi) (angleSmall : |angle| ≤ Real.pi)
    (comparison : Real.cos width < Real.cos angle) : |angle| < width := by
  by_contra! large
  have reverse := Real.strictAntiOn_cos.antitoneOn ⟨widthPositive, widthSmall⟩
    ⟨abs_nonneg _, angleSmall⟩ large
  rw [Real.cos_abs] at reverse
  exact (not_lt_of_ge reverse) comparison

open Filter Finset
open scoped Topology

private theorem coefficients_antitone {x : ℝ} (nonnegative : 0 ≤ x) (unit : x ≤ 1)
    (offset : ℕ) : Antitone fun i : ℕ => x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℝ) := by
  intro i j le
  have exponents : 2 * i + offset ≤ 2 * j + offset := by omega
  have denominators : ((2 * i + offset).factorial : ℝ) ≤ ((2 * j + offset).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le exponents
  calc
    _ ≤ x ^ (2 * i + offset) / ((2 * j + offset).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_of_le_one nonnegative unit exponents) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) denominators

theorem cosine_bracket :
  let trigPartial := (fun (offset count : ℕ) (x : ℝ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℝ)) : ℝ))
  ∀ {x : ℝ} (nonnegative : 0 ≤ x) (unit : x ≤ 1) (k : ℕ),
    trigPartial 0 (2 * k) x ≤ Real.cos x ∧ Real.cos x ≤ trigPartial 0 (2 * k + 1) x := by
  intro trigPartial x nonnegative unit k
  have h : Tendsto (fun n => trigPartial 0 n x) atTop (𝓝 (Real.cos x)) := by
    simpa only [trigPartial, Nat.add_zero, mul_div_assoc] using (Real.hasSum_cos x).tendsto_sum_nat
  exact ⟨(coefficients_antitone nonnegative unit 0).alternating_series_le_tendsto h k,
    (coefficients_antitone nonnegative unit 0).tendsto_le_alternating_series h k⟩

theorem sine_bracket :
  let trigPartial := (fun (offset count : ℕ) (x : ℝ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℝ)) : ℝ))
  ∀ {x : ℝ} (nonnegative : 0 ≤ x) (unit : x ≤ 1) (k : ℕ),
    trigPartial 1 (2 * k) x ≤ Real.sin x ∧ Real.sin x ≤ trigPartial 1 (2 * k + 1) x := by
  intro trigPartial x nonnegative unit k
  have h : Tendsto (fun n => trigPartial 1 n x) atTop (𝓝 (Real.sin x)) := by
    simpa only [trigPartial, mul_div_assoc] using (Real.hasSum_sin x).tendsto_sum_nat
  exact ⟨(coefficients_antitone nonnegative unit 1).alternating_series_le_tendsto h k,
    (coefficients_antitone nonnegative unit 1).tendsto_le_alternating_series h k⟩

theorem logarithm_bracket :
  let logPartial := (fun (count : ℕ) (x : ℝ) => (2 * ∑ i ∈ range count, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) : ℝ))
  ∀ {x : ℝ} (lower : 0 ≤ x) (upper : x < 1) (count : ℕ),
    logPartial count x ≤ Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤ logPartial count x + 2 * (x ^ (2 * count + 1) / (1 - x ^ 2)) := by
  intro logPartial x lower upper count
  have below := Real.sum_range_le_log_div lower upper count
  have above := Real.log_div_le_sum_range_add lower upper count
  constructor
  · dsimp only [logPartial]
    linarith only [below]
  · dsimp only [logPartial]
    linarith only [above]

theorem near_odd_center {r radius bound : ℝ} (nonnegative : 0 ≤ radius) (unit : radius ≤ 1)
    (test : Real.cos (radius * Real.pi) < bound) (negative : Real.cos (r * Real.pi) ≤ -bound) :
    ∃ k : ℤ, |r - (2 * (k : ℝ) + 1)| < radius := by
  let k : ℤ := ⌊r / 2⌋
  have floorLower : (k : ℝ) ≤ r / 2 := Int.floor_le _
  have floorUpper : r / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have normalized : |r - (2 * (k : ℝ) + 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have angle : |(r - (2 * (k : ℝ) + 1)) * Real.pi| ≤ Real.pi := by
    rw [abs_mul, abs_of_nonneg Real.pi_pos.le]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right normalized Real.pi_pos.le
  have rotation : Real.cos ((r - (2 * (k : ℝ) + 1)) * Real.pi) = -Real.cos (r * Real.pi) := by
    rw [show (r - (2 * (k : ℝ) + 1)) * Real.pi = r * Real.pi - k * (2 * Real.pi) - Real.pi by ring,
      Real.cos_sub_pi, Real.cos_sub_int_mul_two_pi]
  have comparison : Real.cos (radius * Real.pi) < Real.cos ((r - (2 * (k : ℝ) + 1)) * Real.pi) := by
    rw [rotation]
    linarith only [test, negative]
  have boundAngle := phase_radius_of_cos_comparison (mul_nonneg nonnegative Real.pi_pos.le)
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right unit Real.pi_pos.le) angle comparison
  rw [abs_mul, abs_of_nonneg Real.pi_pos.le] at boundAngle
  refine ⟨k, ?_⟩
  by_contra! reverse
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right reverse Real.pi_pos.le)) boundAngle

private theorem cosine_upper_at_scaled_pi :
  let trigPartial := (fun (offset count : ℕ) (x : ℝ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℝ)) : ℝ))
  ∀ {r : ℝ} (positive : 0 ≤ r) (unit : r ≤ 1)
    (lowSmall : r * 3.14 ≤ 1),
    Real.cos (r * Real.pi) ≤ trigPartial 0 3 (r * 3.14) := by
  intro trigPartial r positive unit lowSmall
  have scale := mul_le_mul_of_nonneg_left Real.pi_gt_d2.le positive
  have high : r * Real.pi ≤ Real.pi := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right unit Real.pi_pos.le
  have low : 0 ≤ r * 3.14 := mul_nonneg positive (by norm_num)
  have higher : 0 ≤ r * Real.pi := mul_nonneg positive Real.pi_pos.le
  calc
    _ ≤ Real.cos (r * 3.14) :=
      Real.strictAntiOn_cos.antitoneOn ⟨low, scale.trans high⟩ ⟨higher, high⟩ scale
    _ ≤ _ := (cosine_bracket low lowSmall 1).2

theorem two_phase_near_odd {r : ℝ} (h : Real.cos (r * Real.pi) ≤ -(869 / 900 : ℝ)) :
    ∃ k : ℤ, |r - (2 * (k : ℝ) + 1)| < (1 / 10 : ℝ) := by
  let trigPartial := (fun (offset count : ℕ) (x : ℝ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℝ)) : ℝ))
  refine near_odd_center (by norm_num) (by norm_num) ?_ h
  refine lt_of_le_of_lt (cosine_upper_at_scaled_pi (by norm_num) (by norm_num) (by norm_num)) ?_
  norm_num [trigPartial, Finset.sum_range_succ]

theorem three_phase_near_odd {r : ℝ} (h : Real.cos (r * Real.pi) ≤ -(559 / 600 : ℝ)) :
    ∃ k : ℤ, |r - (2 * (k : ℝ) + 1)| < (1 / 8 : ℝ) := by
  let trigPartial := (fun (offset count : ℕ) (x : ℝ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℝ)) : ℝ))
  refine near_odd_center (by norm_num) (by norm_num) ?_ h
  refine lt_of_le_of_lt (cosine_upper_at_scaled_pi (by norm_num) (by norm_num) (by norm_num)) ?_
  norm_num [trigPartial, Finset.sum_range_succ]

theorem five_phase_near_odd {r : ℝ} (h : Real.cos (r * Real.pi) ≤ -(311 / 360 : ℝ)) :
    ∃ k : ℤ, |r - (2 * (k : ℝ) + 1)| < (1 / 5 : ℝ) := by
  let trigPartial := (fun (offset count : ℕ) (x : ℝ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℝ)) : ℝ))
  refine near_odd_center (by norm_num) (by norm_num) ?_ h
  refine lt_of_le_of_lt (cosine_upper_at_scaled_pi (by norm_num) (by norm_num) (by norm_num)) ?_
  norm_num [trigPartial, Finset.sum_range_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem log_two_interval :
    (0.693147180559945309 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.693147180559945310 := by
  let trigPartial := (fun (offset count : ℕ) (x : ℝ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℝ)) : ℝ))
  have h := logarithm_bracket (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 24
  norm_num [trigPartial, Finset.sum_range_succ] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem log_three_interval :
    (1.098612288668109691 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.098612288668109692 := by
  let trigPartial := (fun (offset count : ℕ) (x : ℝ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℝ)) : ℝ))
  have h := logarithm_bracket (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 40
  norm_num [trigPartial, Finset.sum_range_succ] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem log_five_interval :
    (1.609437912434100374 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 1.609437912434100375 := by
  let trigPartial := (fun (offset count : ℕ) (x : ℝ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℝ)) : ℝ))
  have h := logarithm_bracket (x := (2 / 3 : ℝ)) (by norm_num) (by norm_num) 65
  norm_num [trigPartial, Finset.sum_range_succ] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

theorem log_three_ratio_interval :
    (1.58496250072115617 : ℝ) ≤ Real.log 3 / Real.log 2 ∧
      Real.log 3 / Real.log 2 ≤ 1.58496250072115620 := by
  have positive : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) log_two_interval.1
  refine ⟨(le_div_iff₀ positive).mpr ?_, (div_le_iff₀ positive).mpr ?_⟩
  · calc
      _ ≤ 1.58496250072115617 * 0.693147180559945310 :=
        mul_le_mul_of_nonneg_left log_two_interval.2 (by norm_num)
      _ ≤ 1.098612288668109691 := by norm_num
      _ ≤ _ := log_three_interval.1
  · calc
      _ ≤ 1.098612288668109692 := log_three_interval.2
      _ ≤ 1.58496250072115620 * 0.693147180559945309 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left log_two_interval.1 (by norm_num)

theorem log_five_ratio_interval :
    (2.32192809488736233 : ℝ) ≤ Real.log 5 / Real.log 2 ∧
      Real.log 5 / Real.log 2 ≤ 2.32192809488736236 := by
  have positive : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) log_two_interval.1
  refine ⟨(le_div_iff₀ positive).mpr ?_, (div_le_iff₀ positive).mpr ?_⟩
  · calc
      _ ≤ 2.32192809488736233 * 0.693147180559945310 :=
        mul_le_mul_of_nonneg_left log_two_interval.2 (by norm_num)
      _ ≤ 1.609437912434100374 := by norm_num
      _ ≤ _ := log_five_interval.1
  · calc
      _ ≤ 1.609437912434100375 := log_five_interval.2
      _ ≤ 2.32192809488736236 * 0.693147180559945309 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left log_two_interval.1 (by norm_num)

open Finset

theorem sine_point_bracket :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  ∀ (x : ℚ) (verySmall : -1 ≤ x) (small : x ≤ 1),
    (sineLower x : ℝ) ≤ Real.sin (x : ℝ) ∧ Real.sin (x : ℝ) ≤ (sineUpper x : ℝ) := by
  intro trigPartialRat sineLower sineUpper x verySmall small
  by_cases sign : 0 ≤ x
  · simpa only [sineLower, sineUpper, if_pos sign, trigPartialRat, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast] using
      sine_bracket (x := (x : ℝ)) (by exact_mod_cast sign) (by exact_mod_cast small) 5
  · have positive : 0 ≤ (-x : ℝ) := by exact_mod_cast neg_nonneg.mpr (le_of_not_ge sign)
    have bounded : (-x : ℝ) ≤ 1 := by exact_mod_cast neg_le.mpr verySmall
    obtain ⟨below, above⟩ := sine_bracket positive bounded 5
    simp only [sineLower, sineUpper, if_neg sign, Rat.cast_neg, trigPartialRat, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
    rw [show Real.sin (x : ℝ) = -Real.sin (-x : ℝ) by simp, neg_le_neg_iff, neg_le_neg_iff]
    exact ⟨above, below⟩

theorem PhaseInterval.sine_bounds :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseContains := (fun (bounds : (ℚ × ℚ)) (angle : ℝ) => ((bounds.1 : ℝ) ≤ angle ∧ angle ≤ (bounds.2 : ℝ) : Prop))
  ∀ {bounds : (ℚ × ℚ)} (valid : (phaseValid bounds)) {angle : ℝ}
    (contains : phaseContains bounds angle),
    (sineLower bounds.1 : ℝ) ≤ Real.sin angle ∧ Real.sin angle ≤ (sineUpper bounds.2 : ℝ) := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseContains bounds valid angle contains
  obtain ⟨lower, upper⟩ := contains
  obtain ⟨lowValid, highValid⟩ := valid
  have lowLE : bounds.1 ≤ bounds.2 := by exact_mod_cast lower.trans upper
  have lowBracket := sine_point_bracket bounds.1 lowValid (lowLE.trans highValid)
  have highBracket := sine_point_bracket bounds.2 (lowValid.trans lowLE) highValid
  have a : -(Real.pi / 2) ≤ (bounds.1 : ℝ) := by
    have : (-1 : ℝ) ≤ (bounds.1 : ℝ) := by exact_mod_cast lowValid
    linarith [Real.pi_gt_d2]
  have b : (bounds.2 : ℝ) ≤ Real.pi / 2 := by
    have : (bounds.2 : ℝ) ≤ 1 := by exact_mod_cast highValid
    linarith [Real.pi_gt_d2]
  exact ⟨lowBracket.1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two a (upper.trans b) lower),
    (Real.sin_le_sin_of_le_of_le_pi_div_two (a.trans lower) b upper).trans highBracket.2⟩

theorem PhaseInterval.cosine_bounds :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseContains := (fun (bounds : (ℚ × ℚ)) (angle : ℝ) => ((bounds.1 : ℝ) ≤ angle ∧ angle ≤ (bounds.2 : ℝ) : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  ∀ {bounds : (ℚ × ℚ)} (valid : (phaseValid bounds)) {angle : ℝ}
    (contains : phaseContains bounds angle),
    ((cosineLower bounds) : ℝ) ≤ Real.cos angle ∧ Real.cos angle ≤ ((cosineUpper bounds) : ℝ) := by
  intro trigPartialRat phaseValid phaseContains phaseAbsLow phaseAbsHigh cosineLower cosineUpper bounds valid angle contains
  obtain ⟨lower, upper⟩ := contains
  obtain ⟨lowValid, highValid⟩ := valid
  have lowAbs : ((phaseAbsLow bounds) : ℝ) ≤ |angle| := by
    simp only [phaseAbsLow, Rat.cast_max, Rat.cast_zero, Rat.cast_neg, max_le_iff]
    exact ⟨abs_nonneg _, lower.trans (le_abs_self _), (neg_le_neg upper).trans (neg_le_abs _)⟩
  have highAbs : |angle| ≤ ((phaseAbsHigh bounds) : ℝ) := by
    simp only [phaseAbsHigh, Rat.cast_max, Rat.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using lower),
      upper.trans (le_max_right _ _)⟩
  have lowPositive : (0 : ℝ) ≤ ((phaseAbsLow bounds) : ℝ) := by
    exact_mod_cast le_max_left (0 : ℚ) (max bounds.1 (-bounds.2))
  have highUnit : ((phaseAbsHigh bounds) : ℝ) ≤ 1 := by
    rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num]
    exact_mod_cast max_le (neg_le.mpr lowValid) highValid
  have highPositive := (abs_nonneg angle).trans highAbs
  have piLarge : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have highBracket := (cosine_bracket highPositive highUnit 5).1
  have lowBracket := (cosine_bracket lowPositive (lowAbs.trans (highAbs.trans highUnit)) 5).2
  have cosLower := Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, highAbs.trans (highUnit.trans piLarge)⟩
    ⟨highPositive, highUnit.trans piLarge⟩ highAbs
  have cosUpper := Real.strictAntiOn_cos.antitoneOn ⟨lowPositive, lowAbs.trans (highAbs.trans (highUnit.trans piLarge))⟩
    ⟨abs_nonneg _, highAbs.trans (highUnit.trans piLarge)⟩ lowAbs
  rw [Real.cos_abs] at cosLower cosUpper
  simpa only [cosineLower, cosineUpper, trigPartialRat, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast] using
    And.intro (highBracket.trans cosLower) (cosUpper.trans lowBracket)

theorem frequency_bounds :
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  ∀ (i : Fin 3),
    (frequencyLow i : ℝ) ≤ frequency i ∧ frequency i ≤ (frequencyHigh i : ℝ) := by
  intro frequency frequencyLow frequencyHigh i
  fin_cases i
  · norm_num [frequency, frequencyLow, frequencyHigh]
  · simpa [frequency, frequencyLow, frequencyHigh] using log_three_ratio_interval
  · simpa [frequency, frequencyLow, frequencyHigh] using log_five_ratio_interval

private theorem frequencyLow_nonnegative :
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  ∀ (i : Fin 3),
    0 ≤ frequencyLow i := by
  intro frequencyLow i
  fin_cases i <;> norm_num [frequencyLow]

theorem frequency_mul_bounds :
  let phaseContains := (fun (bounds : (ℚ × ℚ)) (angle : ℝ) => ((bounds.1 : ℝ) ≤ angle ∧ angle ≤ (bounds.2 : ℝ) : Prop))
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  ∀ {arg : (ℚ × ℚ)} {r : ℝ} (nonnegative : 0 ≤ r)
    (contains : phaseContains arg r) (i : Fin 3),
    ((frequencyLow i * arg.1 : ℚ) : ℝ) ≤ frequency i * r ∧
      frequency i * r ≤ ((frequencyHigh i * arg.2 : ℚ) : ℝ) := by
  intro phaseContains frequency frequencyLow frequencyHigh arg r nonnegative contains i
  obtain ⟨lo, hi⟩ := frequency_bounds i
  have nonnegativeLow : 0 ≤ (frequencyLow i : ℝ) := by exact_mod_cast frequencyLow_nonnegative i
  have nonnegativeHigh := nonnegativeLow.trans (lo.trans hi)
  obtain ⟨left, right⟩ := contains
  push_cast
  exact ⟨(mul_le_mul_of_nonneg_left left nonnegativeLow).trans (mul_le_mul_of_nonneg_right lo nonnegative),
    (mul_le_mul_of_nonneg_right hi nonnegative).trans (mul_le_mul_of_nonneg_left right nonnegativeHigh)⟩

theorem angleInterval_sound :
  let phaseContains := (fun (bounds : (ℚ × ℚ)) (angle : ℝ) => ((bounds.1 : ℝ) ≤ angle ∧ angle ≤ (bounds.2 : ℝ) : Prop))
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  ∀ {arg : (ℚ × ℚ)} {r : ℝ} (nonnegative : 0 ≤ r)
    (contains : phaseContains arg r) (i : Fin 3) (k : ℤ),
    phaseContains (angleInterval arg i k) ((frequency i * r - (2 * (k : ℝ) + 1)) * Real.pi) := by
  intro phaseContains frequency frequencyLow frequencyHigh circleLow circleHigh angleInterval arg r nonnegative contains i k
  let a : ℝ := (frequencyLow i : ℝ) * (arg.1 : ℝ) - (2 * (k : ℝ) + 1)
  let b : ℝ := (frequencyHigh i : ℝ) * (arg.2 : ℝ) - (2 * (k : ℝ) + 1)
  have bounds := frequency_mul_bounds nonnegative contains i
  push_cast at bounds
  have lower := mul_le_mul_of_nonneg_right (sub_le_sub_right bounds.1 (2 * (k : ℝ) + 1)) Real.pi_pos.le
  have upper := mul_le_mul_of_nonneg_right (sub_le_sub_right bounds.2 (2 * (k : ℝ) + 1)) Real.pi_pos.le
  have circleLo : (circleLow : ℝ) ≤ Real.pi := by simpa [circleLow] using Real.pi_gt_d20.le
  have circleHi : Real.pi ≤ (circleHigh : ℝ) := by simpa [circleHigh] using Real.pi_lt_d20.le
  simp only [phaseContains, angleInterval, Rat.cast_min, Rat.cast_max, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_add, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_one]
  change min (a * (circleLow : ℝ)) (a * (circleHigh : ℝ)) ≤ _ ∧
    _ ≤ max (b * (circleLow : ℝ)) (b * (circleHigh : ℝ))
  refine ⟨?_, ?_⟩
  · apply le_trans _ lower
    rcases le_total 0 a with positive | negative
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left circleLo positive)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left circleHi negative)
  · apply le_trans upper
    rcases le_total 0 b with positive | negative
    · exact (mul_le_mul_of_nonneg_left circleHi positive).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left circleLo negative).trans (le_max_left _ _)

theorem odd_cos (r : ℝ) (k : ℤ) :
    Real.cos ((r - (2 * (k : ℝ) + 1)) * Real.pi) = -Real.cos (r * Real.pi) := by
  rw [show (r - (2 * (k : ℝ) + 1)) * Real.pi = r * Real.pi - k * (2 * Real.pi) - Real.pi by ring,
    Real.cos_sub_pi, Real.cos_sub_int_mul_two_pi]

theorem odd_sin (r : ℝ) (k : ℤ) :
    Real.sin ((r - (2 * (k : ℝ) + 1)) * Real.pi) = -Real.sin (r * Real.pi) := by
  rw [show (r - (2 * (k : ℝ) + 1)) * Real.pi = r * Real.pi - k * (2 * Real.pi) - Real.pi by ring,
    Real.sin_sub_pi, Real.sin_sub_int_mul_two_pi]

theorem checkTest_iff :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  ∀ (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))),
    checkTest cell = true ↔
      match cell.2 with
      | .inl (i, left) => gapTest cell.1 i left
      | .inr (true, k₂, k₃, k₅) => realTest cell.1 k₂ k₃ k₅
      | .inr (false, k₂, k₃, k₅) => imagTest cell.1 k₂ k₃ k₅ := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest cell
  obtain ⟨arg, ⟨i, left⟩ | ⟨flag, i, j, k⟩⟩ := cell
  · simp only [checkTest, decide_eq_true_eq]
  · cases flag <;> simp only [checkTest, decide_eq_true_eq]

private theorem gap_impossible :
  let phaseContains := (fun (bounds : (ℚ × ℚ)) (angle : ℝ) => ((bounds.1 : ℝ) ≤ angle ∧ angle ≤ (bounds.2 : ℝ) : Prop))
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let MeetsWindows := (fun (r : ℝ) => (∀ i : Fin 3, ∃ k : ℤ, |frequency i * r - (2 * (k : ℝ) + 1)| < (radius i : ℝ) : Prop))
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  ∀ {r : ℝ} {arg : (ℚ × ℚ)} (nonnegative : 0 ≤ r)
    (inArg : phaseContains arg r) (windows : MeetsWindows r) (i : Fin 3) (left : ℤ)
    (checked : gapTest arg i left),
    False := by
  intro phaseContains frequency frequencyLow frequencyHigh radius MeetsWindows gapTest r arg nonnegative inArg windows i left checked
  obtain ⟨window, near⟩ := windows i
  obtain ⟨rangeLower, rangeUpper⟩ := frequency_mul_bounds nonnegative inArg i
  obtain ⟨checkedLower, checkedUpper⟩ := checked
  have lower : 2 * (left : ℝ) + 1 + (radius i : ℝ) ≤ frequency i * r := by
    exact (by exact_mod_cast checkedLower : (2 * (left : ℝ) + 1 + (radius i : ℝ)) ≤
      ((frequencyLow i * arg.1 : ℚ) : ℝ)).trans rangeLower
  have upper : frequency i * r ≤ 2 * (left : ℝ) + 3 - (radius i : ℝ) := by
    exact rangeUpper.trans (by exact_mod_cast checkedUpper)
  obtain ⟨nearLow, nearHigh⟩ := abs_lt.mp near
  obtain earlier | later := le_or_gt window left
  · have h : (window : ℝ) ≤ left := by exact_mod_cast earlier
    linarith only [h, lower, nearHigh]
  · have h : (left : ℝ) + 1 ≤ window := by exact_mod_cast (show left + 1 ≤ window by omega)
    linarith only [h, upper, nearLow]

private theorem real_sign_impossible :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseContains := (fun (bounds : (ℚ × ℚ)) (angle : ℝ) => ((bounds.1 : ℝ) ≤ angle ∧ angle ≤ (bounds.2 : ℝ) : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let HasRealZero := (fun (r : ℝ) => (30 + 15 * Real.cos ((frequency 0 * r) * Real.pi) +
    10 * Real.cos ((frequency 1 * r) * Real.pi) + 6 * Real.cos ((frequency 2 * r) * Real.pi) = 0 : Prop))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  ∀ {r : ℝ} {arg : (ℚ × ℚ)} (nonnegative : 0 ≤ r)
    (inArg : phaseContains arg r) (zero : HasRealZero r) (k₂ k₃ k₅ : ℤ)
    (checked : realTest arg k₂ k₃ k₅),
    False := by
  intro trigPartialRat phaseValid phaseContains phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequency frequencyLow frequencyHigh circleLow circleHigh angleInterval HasRealZero weights realTest r arg nonnegative inArg zero k₂ k₃ k₅ checked
  obtain ⟨a, b, c, test⟩ := checked
  obtain ⟨al, ah⟩ := PhaseInterval.cosine_bounds a (angleInterval_sound nonnegative inArg 0 k₂)
  obtain ⟨bl, bh⟩ := PhaseInterval.cosine_bounds b (angleInterval_sound nonnegative inArg 1 k₃)
  obtain ⟨cl, ch⟩ := PhaseInterval.cosine_bounds c (angleInterval_sound nonnegative inArg 2 k₅)
  rw [odd_cos] at al ah bl bh cl ch
  dsimp only [HasRealZero] at zero
  rcases test with upper | lower
  · dsimp only [weights] at upper
    have actual : 15 * ((cosineUpper (angleInterval arg 0 k₂)) : ℝ) +
        10 * ((cosineUpper (angleInterval arg 1 k₃)) : ℝ) + 6 * ((cosineUpper (angleInterval arg 2 k₅)) : ℝ) < 30 := by
      exact_mod_cast upper
    linarith only [ah, bh, ch, zero, actual]
  · dsimp only [weights] at lower
    have actual : 30 < 15 * ((cosineLower (angleInterval arg 0 k₂)) : ℝ) +
        10 * ((cosineLower (angleInterval arg 1 k₃)) : ℝ) + 6 * ((cosineLower (angleInterval arg 2 k₅)) : ℝ) := by
      exact_mod_cast lower
    linarith only [al, bl, cl, zero, actual]

private theorem imag_sign_impossible :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseContains := (fun (bounds : (ℚ × ℚ)) (angle : ℝ) => ((bounds.1 : ℝ) ≤ angle ∧ angle ≤ (bounds.2 : ℝ) : Prop))
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let HasImagZero := (fun (r : ℝ) => (15 * Real.sin ((frequency 0 * r) * Real.pi) +
    10 * Real.sin ((frequency 1 * r) * Real.pi) + 6 * Real.sin ((frequency 2 * r) * Real.pi) = 0 : Prop))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  ∀ {r : ℝ} {arg : (ℚ × ℚ)} (nonnegative : 0 ≤ r)
    (inArg : phaseContains arg r) (zero : HasImagZero r) (k₂ k₃ k₅ : ℤ)
    (checked : imagTest arg k₂ k₃ k₅),
    False := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseContains frequency frequencyLow frequencyHigh circleLow circleHigh angleInterval HasImagZero weights imagTest r arg nonnegative inArg zero k₂ k₃ k₅ checked
  obtain ⟨a, b, c, test⟩ := checked
  obtain ⟨al, ah⟩ := PhaseInterval.sine_bounds a (angleInterval_sound nonnegative inArg 0 k₂)
  obtain ⟨bl, bh⟩ := PhaseInterval.sine_bounds b (angleInterval_sound nonnegative inArg 1 k₃)
  obtain ⟨cl, ch⟩ := PhaseInterval.sine_bounds c (angleInterval_sound nonnegative inArg 2 k₅)
  rw [odd_sin] at al ah bl bh cl ch
  dsimp only [HasImagZero] at zero
  rcases test with upper | lower
  · dsimp only [weights] at upper
    have actual : 15 * (sineUpper (angleInterval arg 0 k₂).2 : ℝ) +
        10 * (sineUpper (angleInterval arg 1 k₃).2 : ℝ) + 6 * (sineUpper (angleInterval arg 2 k₅).2 : ℝ) < 0 := by
      exact_mod_cast upper
    linarith only [ah, bh, ch, zero, actual]
  · dsimp only [weights] at lower
    have actual : 0 < 15 * (sineLower (angleInterval arg 0 k₂).1 : ℝ) +
        10 * (sineLower (angleInterval arg 1 k₃).1 : ℝ) + 6 * (sineLower (angleInterval arg 2 k₅).1 : ℝ) := by
      exact_mod_cast lower
    linarith only [al, bl, cl, zero, actual]

theorem cell_excludes :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseContains := (fun (bounds : (ℚ × ℚ)) (angle : ℝ) => ((bounds.1 : ℝ) ≤ angle ∧ angle ≤ (bounds.2 : ℝ) : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let MeetsWindows := (fun (r : ℝ) => (∀ i : Fin 3, ∃ k : ℤ, |frequency i * r - (2 * (k : ℝ) + 1)| < (radius i : ℝ) : Prop))
  let HasRealZero := (fun (r : ℝ) => (30 + 15 * Real.cos ((frequency 0 * r) * Real.pi) +
    10 * Real.cos ((frequency 1 * r) * Real.pi) + 6 * Real.cos ((frequency 2 * r) * Real.pi) = 0 : Prop))
  let HasImagZero := (fun (r : ℝ) => (15 * Real.sin ((frequency 0 * r) * Real.pi) +
    10 * Real.sin ((frequency 1 * r) * Real.pi) + 6 * Real.sin ((frequency 2 * r) * Real.pi) = 0 : Prop))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkCell := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  0 ≤ cell.1.1 ∧ cell.1.1 ≤ cell.1.2 ∧
    match cell.2 with
    | .inl (i, left) => gapTest cell.1 i left
    | .inr (true, k₂, k₃, k₅) => realTest cell.1 k₂ k₃ k₅
    | .inr (false, k₂, k₃, k₅) => imagTest cell.1 k₂ k₃ k₅)
  ∀ {cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))} (checked : checkCell cell) {r : ℝ}
    (inArg : phaseContains cell.1 r) (windows : MeetsWindows r)
    (zeroR : HasRealZero r) (zeroI : HasImagZero r),
    False := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseContains phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequency frequencyLow frequencyHigh radius circleLow circleHigh angleInterval MeetsWindows HasRealZero HasImagZero weights gapTest realTest imagTest checkCell cell checked r inArg windows zeroR zeroI
  obtain ⟨positive, _, test⟩ := checked
  have nonnegative : 0 ≤ r := (by exact_mod_cast positive : 0 ≤ (cell.1.1 : ℝ)).trans inArg.1
  obtain ⟨arg, ⟨i, left⟩ | ⟨flag, i, j, k⟩⟩ := cell
  · exact gap_impossible nonnegative inArg windows i left test
  · cases flag
    · exact imag_sign_impossible nonnegative inArg zeroI i j k test
    · exact real_sign_impossible nonnegative inArg zeroR i j k test

theorem cover_excludes :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let MeetsWindows := (fun (r : ℝ) => (∀ i : Fin 3, ∃ k : ℤ, |frequency i * r - (2 * (k : ℝ) + 1)| < (radius i : ℝ) : Prop))
  let HasRealZero := (fun (r : ℝ) => (30 + 15 * Real.cos ((frequency 0 * r) * Real.pi) +
    10 * Real.cos ((frequency 1 * r) * Real.pi) + 6 * Real.cos ((frequency 2 * r) * Real.pi) = 0 : Prop))
  let HasImagZero := (fun (r : ℝ) => (15 * Real.sin ((frequency 0 * r) * Real.pi) +
    10 * Real.sin ((frequency 1 * r) * Real.pi) + 6 * Real.sin ((frequency 2 * r) * Real.pi) = 0 : Prop))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∀ (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) {start finish : ℚ} (checked : coverCheck start finish cells = true)
    {r : ℝ} (left : (start : ℝ) < r) (right : r ≤ (finish : ℝ))
    (windows : MeetsWindows r) (zeroR : HasRealZero r) (zeroI : HasImagZero r),
    False := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequency frequencyLow frequencyHigh radius circleLow circleHigh angleInterval MeetsWindows HasRealZero HasImagZero weights gapTest realTest imagTest checkTest coverCheck cells start finish checked r left right windows zeroR zeroI
  induction cells generalizing start with
  | nil =>
    simp only [coverCheck, List.foldr_nil, decide_eq_true_eq] at checked
    subst finish
    exact (not_lt_of_ge right) left
  | cons head tail ih =>
    simp only [coverCheck, List.foldr_cons, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨headEq, leftPositive, endsOrdered⟩, headTest⟩, tailChecked⟩ := checked
    by_cases within : r ≤ (head.1.2 : ℝ)
    · have lower : (head.1.1 : ℝ) ≤ r := by rw [headEq]; exact left.le
      exact cell_excludes (cell := head) ⟨leftPositive, endsOrdered, (checkTest_iff head).mp headTest⟩ ⟨lower, within⟩ windows zeroR zeroI
    · exact ih tailChecked (lt_of_not_ge within)

theorem coverCheck_exists_join :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∀ {start middle finish : ℚ}
    (left : ∃ cells, coverCheck start middle cells = true)
    (right : ∃ cells, coverCheck middle finish cells = true),
    ∃ cells, coverCheck start finish cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck start middle finish left right
  obtain ⟨first, left⟩ := left
  obtain ⟨last, right⟩ := right
  refine ⟨first ++ last, ?_⟩
  induction first generalizing start with
  | nil =>
    have same : start = middle := of_decide_eq_true left
    subst start
    exact right
  | cons cell rest ih =>
    simp only [coverCheck, List.cons_append, List.foldr_cons, Bool.and_eq_true,
      decide_eq_true_eq] at left ⊢
    exact ⟨left.1, ih left.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart0_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck 0 (1291 / 10) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨0, (9 / 10)⟩, .inl ⟨0, (-1)⟩⟩,
  ⟨⟨(9 / 10), (11 / 10)⟩, .inl ⟨1, 0⟩⟩,
  ⟨⟨(11 / 10), (29 / 10)⟩, .inl ⟨0, 0⟩⟩,
  ⟨⟨(29 / 10), (24375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1⟩⟩,
  ⟨⟨(24375000000000000 / 7924812503605781), (31 / 10)⟩, .inr ⟨false, 1, 2, 3⟩⟩,
  ⟨⟨(31 / 10), (49 / 10)⟩, .inl ⟨0, 1⟩⟩,
  ⟨⟨(49 / 10), (51 / 10)⟩, .inl ⟨1, 3⟩⟩,
  ⟨⟨(51 / 10), (69 / 10)⟩, .inl ⟨0, 2⟩⟩,
  ⟨⟨(69 / 10), (1112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 7⟩⟩,
  ⟨⟨(1112500000000000000 / 158496250072115617), (71 / 10)⟩, .inl ⟨1, 5⟩⟩,
  ⟨⟨(71 / 10), (89 / 10)⟩, .inl ⟨0, 3⟩⟩,
  ⟨⟨(89 / 10), (91 / 10)⟩, .inl ⟨1, 6⟩⟩,
  ⟨⟨(91 / 10), (109 / 10)⟩, .inl ⟨0, 4⟩⟩,
  ⟨⟨(109 / 10), (111 / 10)⟩, .inl ⟨1, 8⟩⟩,
  ⟨⟨(111 / 10), (129 / 10)⟩, .inl ⟨0, 5⟩⟩,
  ⟨⟨(129 / 10), (131 / 10)⟩, .inl ⟨1, 9⟩⟩,
  ⟨⟨(131 / 10), (149 / 10)⟩, .inl ⟨0, 6⟩⟩,
  ⟨⟨(149 / 10), (151 / 10)⟩, .inl ⟨1, 11⟩⟩,
  ⟨⟨(151 / 10), (169 / 10)⟩, .inl ⟨0, 7⟩⟩,
  ⟨⟨(169 / 10), (134375000000000000 / 7924812503605781)⟩, .inl ⟨1, 12⟩⟩,
  ⟨⟨(134375000000000000 / 7924812503605781), (171 / 10)⟩, .inl ⟨2, 19⟩⟩,
  ⟨⟨(171 / 10), (189 / 10)⟩, .inl ⟨0, 8⟩⟩,
  ⟨⟨(189 / 10), (191 / 10)⟩, .inl ⟨1, 14⟩⟩,
  ⟨⟨(191 / 10), (209 / 10)⟩, .inl ⟨0, 9⟩⟩,
  ⟨⟨(209 / 10), (211 / 10)⟩, .inl ⟨1, 16⟩⟩,
  ⟨⟨(211 / 10), (229 / 10)⟩, .inl ⟨0, 10⟩⟩,
  ⟨⟨(229 / 10), (231 / 10)⟩, .inl ⟨1, 17⟩⟩,
  ⟨⟨(231 / 10), (249 / 10)⟩, .inl ⟨0, 11⟩⟩,
  ⟨⟨(249 / 10), (251 / 10)⟩, .inl ⟨1, 19⟩⟩,
  ⟨⟨(251 / 10), (269 / 10)⟩, .inl ⟨0, 12⟩⟩,
  ⟨⟨(269 / 10), (30625000000000000 / 1132116071943683)⟩, .inl ⟨1, 20⟩⟩,
  ⟨⟨(30625000000000000 / 1132116071943683), (613053455496738093 / 22642321438873660)⟩, .inr ⟨false, 13, 21, 31⟩⟩,
  ⟨⟨(613053455496738093 / 22642321438873660), (490553455496738093 / 18113857151098928)⟩, .inr ⟨false, 13, 21, 31⟩⟩,
  ⟨⟨(490553455496738093 / 18113857151098928), (1226660366490214279 / 45284642877747320)⟩, .inr ⟨true, 13, 21, 31⟩⟩,
  ⟨⟨(1226660366490214279 / 45284642877747320), (271 / 10)⟩, .inr ⟨false, 13, 21, 31⟩⟩,
  ⟨⟨(271 / 10), (289 / 10)⟩, .inl ⟨0, 13⟩⟩,
  ⟨⟨(289 / 10), (291 / 10)⟩, .inl ⟨1, 22⟩⟩,
  ⟨⟨(291 / 10), (309 / 10)⟩, .inl ⟨0, 14⟩⟩,
  ⟨⟨(309 / 10), (4912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 35⟩⟩,
  ⟨⟨(4912500000000000000 / 158496250072115617), (311 / 10)⟩, .inl ⟨1, 24⟩⟩,
  ⟨⟨(311 / 10), (329 / 10)⟩, .inl ⟨0, 15⟩⟩,
  ⟨⟨(329 / 10), (331 / 10)⟩, .inl ⟨1, 25⟩⟩,
  ⟨⟨(331 / 10), (349 / 10)⟩, .inl ⟨0, 16⟩⟩,
  ⟨⟨(349 / 10), (351 / 10)⟩, .inl ⟨1, 27⟩⟩,
  ⟨⟨(351 / 10), (369 / 10)⟩, .inl ⟨0, 17⟩⟩,
  ⟨⟨(369 / 10), (371 / 10)⟩, .inl ⟨1, 28⟩⟩,
  ⟨⟨(371 / 10), (389 / 10)⟩, .inl ⟨0, 18⟩⟩,
  ⟨⟨(389 / 10), (391 / 10)⟩, .inl ⟨1, 30⟩⟩,
  ⟨⟨(391 / 10), (409 / 10)⟩, .inl ⟨0, 19⟩⟩,
  ⟨⟨(409 / 10), (324375000000000000 / 7924812503605781)⟩, .inl ⟨1, 31⟩⟩,
  ⟨⟨(324375000000000000 / 7924812503605781), (75380878806117925349687500000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨false, 20, 32, 47⟩⟩,
  ⟨⟨(75380878806117925349687500000000000 / 1840084479883691929272417322962973), (75396712863170202792265625000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨false, 20, 32, 47⟩⟩,
  ⟨⟨(75396712863170202792265625000000000 / 1840084479883691929272417322962973), (75412546920222480234843750000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨true, 20, 32, 47⟩⟩,
  ⟨⟨(75412546920222480234843750000000000 / 1840084479883691929272417322962973), (9520000000000000000 / 232192809488736233)⟩, .inr ⟨false, 20, 32, 47⟩⟩,
  ⟨⟨(9520000000000000000 / 232192809488736233), (6512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 47⟩⟩,
  ⟨⟨(6512500000000000000 / 158496250072115617), (411 / 10)⟩, .inl ⟨1, 32⟩⟩,
  ⟨⟨(411 / 10), (429 / 10)⟩, .inl ⟨0, 20⟩⟩,
  ⟨⟨(429 / 10), (431 / 10)⟩, .inl ⟨1, 33⟩⟩,
  ⟨⟨(431 / 10), (449 / 10)⟩, .inl ⟨0, 21⟩⟩,
  ⟨⟨(449 / 10), (451 / 10)⟩, .inl ⟨1, 35⟩⟩,
  ⟨⟨(451 / 10), (469 / 10)⟩, .inl ⟨0, 22⟩⟩,
  ⟨⟨(469 / 10), (471 / 10)⟩, .inl ⟨1, 36⟩⟩,
  ⟨⟨(471 / 10), (489 / 10)⟩, .inl ⟨0, 23⟩⟩,
  ⟨⟨(489 / 10), (491 / 10)⟩, .inl ⟨1, 38⟩⟩,
  ⟨⟨(491 / 10), (509 / 10)⟩, .inl ⟨0, 24⟩⟩,
  ⟨⟨(509 / 10), (404375000000000000 / 7924812503605781)⟩, .inl ⟨1, 39⟩⟩,
  ⟨⟨(404375000000000000 / 7924812503605781), (511 / 10)⟩, .inl ⟨2, 58⟩⟩,
  ⟨⟨(511 / 10), (529 / 10)⟩, .inl ⟨0, 25⟩⟩,
  ⟨⟨(529 / 10), (531 / 10)⟩, .inl ⟨1, 41⟩⟩,
  ⟨⟨(531 / 10), (549 / 10)⟩, .inl ⟨0, 26⟩⟩,
  ⟨⟨(549 / 10), (8712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 63⟩⟩,
  ⟨⟨(8712500000000000000 / 158496250072115617), (551 / 10)⟩, .inl ⟨1, 43⟩⟩,
  ⟨⟨(551 / 10), (569 / 10)⟩, .inl ⟨0, 27⟩⟩,
  ⟨⟨(569 / 10), (571 / 10)⟩, .inl ⟨1, 44⟩⟩,
  ⟨⟨(571 / 10), (589 / 10)⟩, .inl ⟨0, 28⟩⟩,
  ⟨⟨(589 / 10), (591 / 10)⟩, .inl ⟨1, 46⟩⟩,
  ⟨⟨(591 / 10), (609 / 10)⟩, .inl ⟨0, 29⟩⟩,
  ⟨⟨(609 / 10), (611 / 10)⟩, .inl ⟨1, 47⟩⟩,
  ⟨⟨(611 / 10), (629 / 10)⟩, .inl ⟨0, 30⟩⟩,
  ⟨⟨(629 / 10), (631 / 10)⟩, .inl ⟨1, 49⟩⟩,
  ⟨⟨(631 / 10), (649 / 10)⟩, .inl ⟨0, 31⟩⟩,
  ⟨⟨(649 / 10), (514375000000000000 / 7924812503605781)⟩, .inl ⟨1, 50⟩⟩,
  ⟨⟨(514375000000000000 / 7924812503605781), (3770000000000000000 / 58048202372184059)⟩, .inl ⟨2, 74⟩⟩,
  ⟨⟨(3770000000000000000 / 58048202372184059), (597803668819693934176875000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 32, 51, 75⟩⟩,
  ⟨⟨(597803668819693934176875000000000000 / 9200422399418459591089667052349403), (598076474867511992263750000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨true, 32, 51, 75⟩⟩,
  ⟨⟨(598076474867511992263750000000000000 / 9200422399418459591089667052349403), (10312500000000000000 / 158496250072115617)⟩, .inr ⟨false, 32, 51, 75⟩⟩,
  ⟨⟨(10312500000000000000 / 158496250072115617), (651 / 10)⟩, .inl ⟨1, 51⟩⟩,
  ⟨⟨(651 / 10), (669 / 10)⟩, .inl ⟨0, 32⟩⟩,
  ⟨⟨(669 / 10), (671 / 10)⟩, .inl ⟨1, 52⟩⟩,
  ⟨⟨(671 / 10), (689 / 10)⟩, .inl ⟨0, 33⟩⟩,
  ⟨⟨(689 / 10), (691 / 10)⟩, .inl ⟨1, 54⟩⟩,
  ⟨⟨(691 / 10), (709 / 10)⟩, .inl ⟨0, 34⟩⟩,
  ⟨⟨(709 / 10), (711 / 10)⟩, .inl ⟨1, 55⟩⟩,
  ⟨⟨(711 / 10), (729 / 10)⟩, .inl ⟨0, 35⟩⟩,
  ⟨⟨(729 / 10), (731 / 10)⟩, .inl ⟨1, 57⟩⟩,
  ⟨⟨(731 / 10), (749 / 10)⟩, .inl ⟨0, 36⟩⟩,
  ⟨⟨(749 / 10), (594375000000000000 / 7924812503605781)⟩, .inl ⟨1, 58⟩⟩,
  ⟨⟨(594375000000000000 / 7924812503605781), (751 / 10)⟩, .inl ⟨2, 86⟩⟩,
  ⟨⟨(751 / 10), (769 / 10)⟩, .inl ⟨0, 37⟩⟩,
  ⟨⟨(769 / 10), (771 / 10)⟩, .inl ⟨1, 60⟩⟩,
  ⟨⟨(771 / 10), (789 / 10)⟩, .inl ⟨0, 38⟩⟩,
  ⟨⟨(789 / 10), (12512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 91⟩⟩,
  ⟨⟨(12512500000000000000 / 158496250072115617), (791 / 10)⟩, .inl ⟨1, 62⟩⟩,
  ⟨⟨(791 / 10), (809 / 10)⟩, .inl ⟨0, 39⟩⟩,
  ⟨⟨(809 / 10), (811 / 10)⟩, .inl ⟨1, 63⟩⟩,
  ⟨⟨(811 / 10), (829 / 10)⟩, .inl ⟨0, 40⟩⟩,
  ⟨⟨(829 / 10), (831 / 10)⟩, .inl ⟨1, 65⟩⟩,
  ⟨⟨(831 / 10), (849 / 10)⟩, .inl ⟨0, 41⟩⟩,
  ⟨⟨(849 / 10), (674375000000000000 / 7924812503605781)⟩, .inl ⟨1, 66⟩⟩,
  ⟨⟨(674375000000000000 / 7924812503605781), (851 / 10)⟩, .inl ⟨2, 98⟩⟩,
  ⟨⟨(851 / 10), (869 / 10)⟩, .inl ⟨0, 42⟩⟩,
  ⟨⟨(869 / 10), (871 / 10)⟩, .inl ⟨1, 68⟩⟩,
  ⟨⟨(871 / 10), (889 / 10)⟩, .inl ⟨0, 43⟩⟩,
  ⟨⟨(889 / 10), (14112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 102⟩⟩,
  ⟨⟨(14112500000000000000 / 158496250072115617), (891 / 10)⟩, .inl ⟨1, 70⟩⟩,
  ⟨⟨(891 / 10), (909 / 10)⟩, .inl ⟨0, 44⟩⟩,
  ⟨⟨(909 / 10), (911 / 10)⟩, .inl ⟨1, 71⟩⟩,
  ⟨⟨(911 / 10), (929 / 10)⟩, .inl ⟨0, 45⟩⟩,
  ⟨⟨(929 / 10), (931 / 10)⟩, .inl ⟨1, 73⟩⟩,
  ⟨⟨(931 / 10), (949 / 10)⟩, .inl ⟨0, 46⟩⟩,
  ⟨⟨(949 / 10), (951 / 10)⟩, .inl ⟨1, 74⟩⟩,
  ⟨⟨(951 / 10), (969 / 10)⟩, .inl ⟨0, 47⟩⟩,
  ⟨⟨(969 / 10), (971 / 10)⟩, .inl ⟨1, 76⟩⟩,
  ⟨⟨(971 / 10), (989 / 10)⟩, .inl ⟨0, 48⟩⟩,
  ⟨⟨(989 / 10), (784375000000000000 / 7924812503605781)⟩, .inl ⟨1, 77⟩⟩,
  ⟨⟨(784375000000000000 / 7924812503605781), (991 / 10)⟩, .inl ⟨2, 114⟩⟩,
  ⟨⟨(991 / 10), (1009 / 10)⟩, .inl ⟨0, 49⟩⟩,
  ⟨⟨(1009 / 10), (1011 / 10)⟩, .inl ⟨1, 79⟩⟩,
  ⟨⟨(1011 / 10), (1029 / 10)⟩, .inl ⟨0, 50⟩⟩,
  ⟨⟨(1029 / 10), (16312500000000000000 / 158496250072115617)⟩, .inr ⟨false, 51, 81, 119⟩⟩,
  ⟨⟨(16312500000000000000 / 158496250072115617), (1031 / 10)⟩, .inl ⟨1, 81⟩⟩,
  ⟨⟨(1031 / 10), (1049 / 10)⟩, .inl ⟨0, 51⟩⟩,
  ⟨⟨(1049 / 10), (1051 / 10)⟩, .inl ⟨1, 82⟩⟩,
  ⟨⟨(1051 / 10), (1069 / 10)⟩, .inl ⟨0, 52⟩⟩,
  ⟨⟨(1069 / 10), (1071 / 10)⟩, .inl ⟨1, 84⟩⟩,
  ⟨⟨(1071 / 10), (1089 / 10)⟩, .inl ⟨0, 53⟩⟩,
  ⟨⟨(1089 / 10), (864375000000000000 / 7924812503605781)⟩, .inl ⟨1, 85⟩⟩,
  ⟨⟨(864375000000000000 / 7924812503605781), (1091 / 10)⟩, .inl ⟨2, 126⟩⟩,
  ⟨⟨(1091 / 10), (1109 / 10)⟩, .inl ⟨0, 54⟩⟩,
  ⟨⟨(1109 / 10), (1111 / 10)⟩, .inl ⟨1, 87⟩⟩,
  ⟨⟨(1111 / 10), (1129 / 10)⟩, .inl ⟨0, 55⟩⟩,
  ⟨⟨(1129 / 10), (17912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 130⟩⟩,
  ⟨⟨(17912500000000000000 / 158496250072115617), (1131 / 10)⟩, .inl ⟨1, 89⟩⟩,
  ⟨⟨(1131 / 10), (1149 / 10)⟩, .inl ⟨0, 56⟩⟩,
  ⟨⟨(1149 / 10), (1151 / 10)⟩, .inl ⟨1, 90⟩⟩,
  ⟨⟨(1151 / 10), (1169 / 10)⟩, .inl ⟨0, 57⟩⟩,
  ⟨⟨(1169 / 10), (1171 / 10)⟩, .inl ⟨1, 92⟩⟩,
  ⟨⟨(1171 / 10), (1189 / 10)⟩, .inl ⟨0, 58⟩⟩,
  ⟨⟨(1189 / 10), (1191 / 10)⟩, .inl ⟨1, 93⟩⟩,
  ⟨⟨(1191 / 10), (1209 / 10)⟩, .inl ⟨0, 59⟩⟩,
  ⟨⟨(1209 / 10), (1211 / 10)⟩, .inl ⟨1, 95⟩⟩,
  ⟨⟨(1211 / 10), (1229 / 10)⟩, .inl ⟨0, 60⟩⟩,
  ⟨⟨(1229 / 10), (974375000000000000 / 7924812503605781)⟩, .inl ⟨1, 96⟩⟩,
  ⟨⟨(974375000000000000 / 7924812503605781), (1231 / 10)⟩, .inl ⟨2, 142⟩⟩,
  ⟨⟨(1231 / 10), (1249 / 10)⟩, .inl ⟨0, 61⟩⟩,
  ⟨⟨(1249 / 10), (1251 / 10)⟩, .inl ⟨1, 98⟩⟩,
  ⟨⟨(1251 / 10), (1269 / 10)⟩, .inl ⟨0, 62⟩⟩,
  ⟨⟨(1269 / 10), (1271 / 10)⟩, .inl ⟨1, 100⟩⟩,
  ⟨⟨(1271 / 10), (1289 / 10)⟩, .inl ⟨0, 63⟩⟩,
  ⟨⟨(1289 / 10), (1291 / 10)⟩, .inl ⟨1, 101⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart1_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (1291 / 10) (2571 / 10) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(1291 / 10), (1309 / 10)⟩, .inl ⟨0, 64⟩⟩,
  ⟨⟨(1309 / 10), (1311 / 10)⟩, .inl ⟨1, 103⟩⟩,
  ⟨⟨(1311 / 10), (1329 / 10)⟩, .inl ⟨0, 65⟩⟩,
  ⟨⟨(1329 / 10), (150625000000000000 / 1132116071943683)⟩, .inl ⟨1, 104⟩⟩,
  ⟨⟨(150625000000000000 / 1132116071943683), (6025596491757042073 / 45284642877747320)⟩, .inr ⟨false, 66, 105, 154⟩⟩,
  ⟨⟨(6025596491757042073 / 45284642877747320), (3013096491757042073 / 22642321438873660)⟩, .inr ⟨true, 66, 105, 154⟩⟩,
  ⟨⟨(3013096491757042073 / 22642321438873660), (1331 / 10)⟩, .inr ⟨false, 66, 105, 154⟩⟩,
  ⟨⟨(1331 / 10), (1349 / 10)⟩, .inl ⟨0, 66⟩⟩,
  ⟨⟨(1349 / 10), (1351 / 10)⟩, .inl ⟨1, 106⟩⟩,
  ⟨⟨(1351 / 10), (1369 / 10)⟩, .inl ⟨0, 67⟩⟩,
  ⟨⟨(1369 / 10), (21712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 158⟩⟩,
  ⟨⟨(21712500000000000000 / 158496250072115617), (1371 / 10)⟩, .inl ⟨1, 108⟩⟩,
  ⟨⟨(1371 / 10), (1389 / 10)⟩, .inl ⟨0, 68⟩⟩,
  ⟨⟨(1389 / 10), (1391 / 10)⟩, .inl ⟨1, 109⟩⟩,
  ⟨⟨(1391 / 10), (1409 / 10)⟩, .inl ⟨0, 69⟩⟩,
  ⟨⟨(1409 / 10), (1411 / 10)⟩, .inl ⟨1, 111⟩⟩,
  ⟨⟨(1411 / 10), (1429 / 10)⟩, .inl ⟨0, 70⟩⟩,
  ⟨⟨(1429 / 10), (1431 / 10)⟩, .inl ⟨1, 112⟩⟩,
  ⟨⟨(1431 / 10), (1449 / 10)⟩, .inl ⟨0, 71⟩⟩,
  ⟨⟨(1449 / 10), (1451 / 10)⟩, .inl ⟨1, 114⟩⟩,
  ⟨⟨(1451 / 10), (1469 / 10)⟩, .inl ⟨0, 72⟩⟩,
  ⟨⟨(1469 / 10), (1164375000000000000 / 7924812503605781)⟩, .inl ⟨1, 115⟩⟩,
  ⟨⟨(1164375000000000000 / 7924812503605781), (34120000000000000000 / 232192809488736233)⟩, .inr ⟨false, 73, 116, 170⟩⟩,
  ⟨⟨(34120000000000000000 / 232192809488736233), (23312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 170⟩⟩,
  ⟨⟨(23312500000000000000 / 158496250072115617), (1471 / 10)⟩, .inl ⟨1, 116⟩⟩,
  ⟨⟨(1471 / 10), (1489 / 10)⟩, .inl ⟨0, 73⟩⟩,
  ⟨⟨(1489 / 10), (1491 / 10)⟩, .inl ⟨1, 117⟩⟩,
  ⟨⟨(1491 / 10), (1509 / 10)⟩, .inl ⟨0, 74⟩⟩,
  ⟨⟨(1509 / 10), (1511 / 10)⟩, .inl ⟨1, 119⟩⟩,
  ⟨⟨(1511 / 10), (1529 / 10)⟩, .inl ⟨0, 75⟩⟩,
  ⟨⟨(1529 / 10), (1531 / 10)⟩, .inl ⟨1, 120⟩⟩,
  ⟨⟨(1531 / 10), (1549 / 10)⟩, .inl ⟨0, 76⟩⟩,
  ⟨⟨(1549 / 10), (1551 / 10)⟩, .inl ⟨1, 122⟩⟩,
  ⟨⟨(1551 / 10), (1569 / 10)⟩, .inl ⟨0, 77⟩⟩,
  ⟨⟨(1569 / 10), (1244375000000000000 / 7924812503605781)⟩, .inl ⟨1, 123⟩⟩,
  ⟨⟨(1244375000000000000 / 7924812503605781), (1571 / 10)⟩, .inl ⟨2, 181⟩⟩,
  ⟨⟨(1571 / 10), (1589 / 10)⟩, .inl ⟨0, 78⟩⟩,
  ⟨⟨(1589 / 10), (1591 / 10)⟩, .inl ⟨1, 125⟩⟩,
  ⟨⟨(1591 / 10), (1609 / 10)⟩, .inl ⟨0, 79⟩⟩,
  ⟨⟨(1609 / 10), (25512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 186⟩⟩,
  ⟨⟨(25512500000000000000 / 158496250072115617), (1611 / 10)⟩, .inl ⟨1, 127⟩⟩,
  ⟨⟨(1611 / 10), (1629 / 10)⟩, .inl ⟨0, 80⟩⟩,
  ⟨⟨(1629 / 10), (1631 / 10)⟩, .inl ⟨1, 128⟩⟩,
  ⟨⟨(1631 / 10), (1649 / 10)⟩, .inl ⟨0, 81⟩⟩,
  ⟨⟨(1649 / 10), (1651 / 10)⟩, .inl ⟨1, 130⟩⟩,
  ⟨⟨(1651 / 10), (1669 / 10)⟩, .inl ⟨0, 82⟩⟩,
  ⟨⟨(1669 / 10), (1671 / 10)⟩, .inl ⟨1, 131⟩⟩,
  ⟨⟨(1671 / 10), (1689 / 10)⟩, .inl ⟨0, 83⟩⟩,
  ⟨⟨(1689 / 10), (1691 / 10)⟩, .inl ⟨1, 133⟩⟩,
  ⟨⟨(1691 / 10), (1709 / 10)⟩, .inl ⟨0, 84⟩⟩,
  ⟨⟨(1709 / 10), (1354375000000000000 / 7924812503605781)⟩, .inl ⟨1, 134⟩⟩,
  ⟨⟨(1354375000000000000 / 7924812503605781), (214762418847716663068437500000000000 / 1256053064346130510128095621581877)⟩, .inr ⟨false, 85, 135, 198⟩⟩,
  ⟨⟨(214762418847716663068437500000000000 / 1256053064346130510128095621581877), (214811948925864200215468750000000000 / 1256053064346130510128095621581877)⟩, .inr ⟨true, 85, 135, 198⟩⟩,
  ⟨⟨(214811948925864200215468750000000000 / 1256053064346130510128095621581877), (27112500000000000000 / 158496250072115617)⟩, .inr ⟨false, 85, 135, 198⟩⟩,
  ⟨⟨(27112500000000000000 / 158496250072115617), (1711 / 10)⟩, .inl ⟨1, 135⟩⟩,
  ⟨⟨(1711 / 10), (1729 / 10)⟩, .inl ⟨0, 85⟩⟩,
  ⟨⟨(1729 / 10), (1731 / 10)⟩, .inl ⟨1, 136⟩⟩,
  ⟨⟨(1731 / 10), (1749 / 10)⟩, .inl ⟨0, 86⟩⟩,
  ⟨⟨(1749 / 10), (1751 / 10)⟩, .inl ⟨1, 138⟩⟩,
  ⟨⟨(1751 / 10), (1769 / 10)⟩, .inl ⟨0, 87⟩⟩,
  ⟨⟨(1769 / 10), (1771 / 10)⟩, .inl ⟨1, 139⟩⟩,
  ⟨⟨(1771 / 10), (1789 / 10)⟩, .inl ⟨0, 88⟩⟩,
  ⟨⟨(1789 / 10), (1791 / 10)⟩, .inl ⟨1, 141⟩⟩,
  ⟨⟨(1791 / 10), (1809 / 10)⟩, .inl ⟨0, 89⟩⟩,
  ⟨⟨(1809 / 10), (1434375000000000000 / 7924812503605781)⟩, .inl ⟨1, 142⟩⟩,
  ⟨⟨(1434375000000000000 / 7924812503605781), (1811 / 10)⟩, .inl ⟨2, 209⟩⟩,
  ⟨⟨(1811 / 10), (1829 / 10)⟩, .inl ⟨0, 90⟩⟩,
  ⟨⟨(1829 / 10), (1831 / 10)⟩, .inl ⟨1, 144⟩⟩,
  ⟨⟨(1831 / 10), (1849 / 10)⟩, .inl ⟨0, 91⟩⟩,
  ⟨⟨(1849 / 10), (29312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 214⟩⟩,
  ⟨⟨(29312500000000000000 / 158496250072115617), (1851 / 10)⟩, .inl ⟨1, 146⟩⟩,
  ⟨⟨(1851 / 10), (1869 / 10)⟩, .inl ⟨0, 92⟩⟩,
  ⟨⟨(1869 / 10), (1871 / 10)⟩, .inl ⟨1, 147⟩⟩,
  ⟨⟨(1871 / 10), (1889 / 10)⟩, .inl ⟨0, 93⟩⟩,
  ⟨⟨(1889 / 10), (1891 / 10)⟩, .inl ⟨1, 149⟩⟩,
  ⟨⟨(1891 / 10), (1909 / 10)⟩, .inl ⟨0, 94⟩⟩,
  ⟨⟨(1909 / 10), (1514375000000000000 / 7924812503605781)⟩, .inl ⟨1, 150⟩⟩,
  ⟨⟨(1514375000000000000 / 7924812503605781), (1911 / 10)⟩, .inl ⟨2, 221⟩⟩,
  ⟨⟨(1911 / 10), (1929 / 10)⟩, .inl ⟨0, 95⟩⟩,
  ⟨⟨(1929 / 10), (1931 / 10)⟩, .inl ⟨1, 152⟩⟩,
  ⟨⟨(1931 / 10), (1949 / 10)⟩, .inl ⟨0, 96⟩⟩,
  ⟨⟨(1949 / 10), (11320000000000000000 / 58048202372184059)⟩, .inl ⟨2, 225⟩⟩,
  ⟨⟨(11320000000000000000 / 58048202372184059), (1794296303323244254138750000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨true, 97, 154, 226⟩⟩,
  ⟨⟨(1794296303323244254138750000000000000 / 9200422399418459591089667052349403), (30912500000000000000 / 158496250072115617)⟩, .inr ⟨false, 97, 154, 226⟩⟩,
  ⟨⟨(30912500000000000000 / 158496250072115617), (1951 / 10)⟩, .inl ⟨1, 154⟩⟩,
  ⟨⟨(1951 / 10), (1969 / 10)⟩, .inl ⟨0, 97⟩⟩,
  ⟨⟨(1969 / 10), (1971 / 10)⟩, .inl ⟨1, 155⟩⟩,
  ⟨⟨(1971 / 10), (1989 / 10)⟩, .inl ⟨0, 98⟩⟩,
  ⟨⟨(1989 / 10), (1991 / 10)⟩, .inl ⟨1, 157⟩⟩,
  ⟨⟨(1991 / 10), (2009 / 10)⟩, .inl ⟨0, 99⟩⟩,
  ⟨⟨(2009 / 10), (2011 / 10)⟩, .inl ⟨1, 158⟩⟩,
  ⟨⟨(2011 / 10), (2029 / 10)⟩, .inl ⟨0, 100⟩⟩,
  ⟨⟨(2029 / 10), (2031 / 10)⟩, .inl ⟨1, 160⟩⟩,
  ⟨⟨(2031 / 10), (2049 / 10)⟩, .inl ⟨0, 101⟩⟩,
  ⟨⟨(2049 / 10), (1624375000000000000 / 7924812503605781)⟩, .inl ⟨1, 161⟩⟩,
  ⟨⟨(1624375000000000000 / 7924812503605781), (2051 / 10)⟩, .inl ⟨2, 237⟩⟩,
  ⟨⟨(2051 / 10), (2069 / 10)⟩, .inl ⟨0, 102⟩⟩,
  ⟨⟨(2069 / 10), (2071 / 10)⟩, .inl ⟨1, 163⟩⟩,
  ⟨⟨(2071 / 10), (2089 / 10)⟩, .inl ⟨0, 103⟩⟩,
  ⟨⟨(2089 / 10), (33112500000000000000 / 158496250072115617)⟩, .inr ⟨true, 104, 165, 242⟩⟩,
  ⟨⟨(33112500000000000000 / 158496250072115617), (2091 / 10)⟩, .inl ⟨1, 165⟩⟩,
  ⟨⟨(2091 / 10), (2109 / 10)⟩, .inl ⟨0, 104⟩⟩,
  ⟨⟨(2109 / 10), (2111 / 10)⟩, .inl ⟨1, 166⟩⟩,
  ⟨⟨(2111 / 10), (2129 / 10)⟩, .inl ⟨0, 105⟩⟩,
  ⟨⟨(2129 / 10), (2131 / 10)⟩, .inl ⟨1, 168⟩⟩,
  ⟨⟨(2131 / 10), (2149 / 10)⟩, .inl ⟨0, 106⟩⟩,
  ⟨⟨(2149 / 10), (1704375000000000000 / 7924812503605781)⟩, .inl ⟨1, 169⟩⟩,
  ⟨⟨(1704375000000000000 / 7924812503605781), (2151 / 10)⟩, .inl ⟨2, 249⟩⟩,
  ⟨⟨(2151 / 10), (2169 / 10)⟩, .inl ⟨0, 107⟩⟩,
  ⟨⟨(2169 / 10), (2171 / 10)⟩, .inl ⟨1, 171⟩⟩,
  ⟨⟨(2171 / 10), (2189 / 10)⟩, .inl ⟨0, 108⟩⟩,
  ⟨⟨(2189 / 10), (34712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 253⟩⟩,
  ⟨⟨(34712500000000000000 / 158496250072115617), (2191 / 10)⟩, .inl ⟨1, 173⟩⟩,
  ⟨⟨(2191 / 10), (2209 / 10)⟩, .inl ⟨0, 109⟩⟩,
  ⟨⟨(2209 / 10), (2211 / 10)⟩, .inl ⟨1, 174⟩⟩,
  ⟨⟨(2211 / 10), (2229 / 10)⟩, .inl ⟨0, 110⟩⟩,
  ⟨⟨(2229 / 10), (2231 / 10)⟩, .inl ⟨1, 176⟩⟩,
  ⟨⟨(2231 / 10), (2249 / 10)⟩, .inl ⟨0, 111⟩⟩,
  ⟨⟨(2249 / 10), (2251 / 10)⟩, .inl ⟨1, 177⟩⟩,
  ⟨⟨(2251 / 10), (2269 / 10)⟩, .inl ⟨0, 112⟩⟩,
  ⟨⟨(2269 / 10), (2271 / 10)⟩, .inl ⟨1, 179⟩⟩,
  ⟨⟨(2271 / 10), (2289 / 10)⟩, .inl ⟨0, 113⟩⟩,
  ⟨⟨(2289 / 10), (1814375000000000000 / 7924812503605781)⟩, .inl ⟨1, 180⟩⟩,
  ⟨⟨(1814375000000000000 / 7924812503605781), (2291 / 10)⟩, .inl ⟨2, 265⟩⟩,
  ⟨⟨(2291 / 10), (2309 / 10)⟩, .inl ⟨0, 114⟩⟩,
  ⟨⟨(2309 / 10), (2311 / 10)⟩, .inl ⟨1, 182⟩⟩,
  ⟨⟨(2311 / 10), (2329 / 10)⟩, .inl ⟨0, 115⟩⟩,
  ⟨⟨(2329 / 10), (2331 / 10)⟩, .inl ⟨1, 184⟩⟩,
  ⟨⟨(2331 / 10), (2349 / 10)⟩, .inl ⟨0, 116⟩⟩,
  ⟨⟨(2349 / 10), (2351 / 10)⟩, .inl ⟨1, 185⟩⟩,
  ⟨⟨(2351 / 10), (2369 / 10)⟩, .inl ⟨0, 117⟩⟩,
  ⟨⟨(2369 / 10), (2371 / 10)⟩, .inl ⟨1, 187⟩⟩,
  ⟨⟨(2371 / 10), (2389 / 10)⟩, .inl ⟨0, 118⟩⟩,
  ⟨⟨(2389 / 10), (270625000000000000 / 1132116071943683)⟩, .inl ⟨1, 188⟩⟩,
  ⟨⟨(270625000000000000 / 1132116071943683), (21650639528017346053 / 90569285755494640)⟩, .inr ⟨false, 119, 189, 277⟩⟩,
  ⟨⟨(21650639528017346053 / 90569285755494640), (43301918584052038159 / 181138571510989280)⟩, .inr ⟨true, 119, 189, 277⟩⟩,
  ⟨⟨(43301918584052038159 / 181138571510989280), (10825639528017346053 / 45284642877747320)⟩, .inr ⟨false, 119, 189, 277⟩⟩,
  ⟨⟨(10825639528017346053 / 45284642877747320), (5413139528017346053 / 22642321438873660)⟩, .inr ⟨false, 119, 189, 277⟩⟩,
  ⟨⟨(5413139528017346053 / 22642321438873660), (2391 / 10)⟩, .inr ⟨false, 119, 189, 277⟩⟩,
  ⟨⟨(2391 / 10), (2409 / 10)⟩, .inl ⟨0, 119⟩⟩,
  ⟨⟨(2409 / 10), (2411 / 10)⟩, .inl ⟨1, 190⟩⟩,
  ⟨⟨(2411 / 10), (2429 / 10)⟩, .inl ⟨0, 120⟩⟩,
  ⟨⟨(2429 / 10), (38512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 281⟩⟩,
  ⟨⟨(38512500000000000000 / 158496250072115617), (2431 / 10)⟩, .inl ⟨1, 192⟩⟩,
  ⟨⟨(2431 / 10), (2449 / 10)⟩, .inl ⟨0, 121⟩⟩,
  ⟨⟨(2449 / 10), (2451 / 10)⟩, .inl ⟨1, 193⟩⟩,
  ⟨⟨(2451 / 10), (2469 / 10)⟩, .inl ⟨0, 122⟩⟩,
  ⟨⟨(2469 / 10), (2471 / 10)⟩, .inl ⟨1, 195⟩⟩,
  ⟨⟨(2471 / 10), (2489 / 10)⟩, .inl ⟨0, 123⟩⟩,
  ⟨⟨(2489 / 10), (2491 / 10)⟩, .inl ⟨1, 196⟩⟩,
  ⟨⟨(2491 / 10), (2509 / 10)⟩, .inl ⟨0, 124⟩⟩,
  ⟨⟨(2509 / 10), (2511 / 10)⟩, .inl ⟨1, 198⟩⟩,
  ⟨⟨(2511 / 10), (2529 / 10)⟩, .inl ⟨0, 125⟩⟩,
  ⟨⟨(2529 / 10), (2004375000000000000 / 7924812503605781)⟩, .inl ⟨1, 199⟩⟩,
  ⟨⟨(2004375000000000000 / 7924812503605781), (40112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 293⟩⟩,
  ⟨⟨(40112500000000000000 / 158496250072115617), (2531 / 10)⟩, .inl ⟨1, 200⟩⟩,
  ⟨⟨(2531 / 10), (2549 / 10)⟩, .inl ⟨0, 126⟩⟩,
  ⟨⟨(2549 / 10), (2551 / 10)⟩, .inl ⟨1, 201⟩⟩,
  ⟨⟨(2551 / 10), (2569 / 10)⟩, .inl ⟨0, 127⟩⟩,
  ⟨⟨(2569 / 10), (2571 / 10)⟩, .inl ⟨1, 203⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart2_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (2571 / 10) (7113466267532371036157 / 18575424759098898640) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(2571 / 10), (2589 / 10)⟩, .inl ⟨0, 128⟩⟩,
  ⟨⟨(2589 / 10), (2591 / 10)⟩, .inl ⟨1, 204⟩⟩,
  ⟨⟨(2591 / 10), (2609 / 10)⟩, .inl ⟨0, 129⟩⟩,
  ⟨⟨(2609 / 10), (2611 / 10)⟩, .inl ⟨1, 206⟩⟩,
  ⟨⟨(2611 / 10), (2629 / 10)⟩, .inl ⟨0, 130⟩⟩,
  ⟨⟨(2629 / 10), (2084375000000000000 / 7924812503605781)⟩, .inl ⟨1, 207⟩⟩,
  ⟨⟨(2084375000000000000 / 7924812503605781), (15270000000000000000 / 58048202372184059)⟩, .inl ⟨2, 304⟩⟩,
  ⟨⟨(15270000000000000000 / 58048202372184059), (305424820441216259229 / 1160964047443681180)⟩, .inr ⟨false, 131, 208, 305⟩⟩,
  ⟨⟨(305424820441216259229 / 1160964047443681180), (244344820441216259229 / 928771237954944944)⟩, .inr ⟨true, 131, 208, 305⟩⟩,
  ⟨⟨(244344820441216259229 / 928771237954944944), (610874461323648777687 / 2321928094887362360)⟩, .inr ⟨false, 131, 208, 305⟩⟩,
  ⟨⟨(610874461323648777687 / 2321928094887362360), (2631 / 10)⟩, .inr ⟨false, 131, 208, 305⟩⟩,
  ⟨⟨(2631 / 10), (2649 / 10)⟩, .inl ⟨0, 131⟩⟩,
  ⟨⟨(2649 / 10), (2651 / 10)⟩, .inl ⟨1, 209⟩⟩,
  ⟨⟨(2651 / 10), (2669 / 10)⟩, .inl ⟨0, 132⟩⟩,
  ⟨⟨(2669 / 10), (42312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 309⟩⟩,
  ⟨⟨(42312500000000000000 / 158496250072115617), (2671 / 10)⟩, .inl ⟨1, 211⟩⟩,
  ⟨⟨(2671 / 10), (2689 / 10)⟩, .inl ⟨0, 133⟩⟩,
  ⟨⟨(2689 / 10), (2691 / 10)⟩, .inl ⟨1, 212⟩⟩,
  ⟨⟨(2691 / 10), (2709 / 10)⟩, .inl ⟨0, 134⟩⟩,
  ⟨⟨(2709 / 10), (2711 / 10)⟩, .inl ⟨1, 214⟩⟩,
  ⟨⟨(2711 / 10), (2729 / 10)⟩, .inl ⟨0, 135⟩⟩,
  ⟨⟨(2729 / 10), (2731 / 10)⟩, .inl ⟨1, 215⟩⟩,
  ⟨⟨(2731 / 10), (2749 / 10)⟩, .inl ⟨0, 136⟩⟩,
  ⟨⟨(2749 / 10), (2751 / 10)⟩, .inl ⟨1, 217⟩⟩,
  ⟨⟨(2751 / 10), (2769 / 10)⟩, .inl ⟨0, 137⟩⟩,
  ⟨⟨(2769 / 10), (1286141889474310629177 / 4643856189774724660)⟩, .inr ⟨false, 138, 219, 321⟩⟩,
  ⟨⟨(1286141889474310629177 / 4643856189774724660), (2572541889474310629177 / 9287712379549449320)⟩, .inr ⟨true, 138, 219, 321⟩⟩,
  ⟨⟨(2572541889474310629177 / 9287712379549449320), (64320000000000000000 / 232192809488736233)⟩, .inr ⟨false, 138, 219, 321⟩⟩,
  ⟨⟨(64320000000000000000 / 232192809488736233), (43912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 321⟩⟩,
  ⟨⟨(43912500000000000000 / 158496250072115617), (2771 / 10)⟩, .inl ⟨1, 219⟩⟩,
  ⟨⟨(2771 / 10), (2789 / 10)⟩, .inl ⟨0, 138⟩⟩,
  ⟨⟨(2789 / 10), (2791 / 10)⟩, .inl ⟨1, 220⟩⟩,
  ⟨⟨(2791 / 10), (2809 / 10)⟩, .inl ⟨0, 139⟩⟩,
  ⟨⟨(2809 / 10), (2811 / 10)⟩, .inl ⟨1, 222⟩⟩,
  ⟨⟨(2811 / 10), (2829 / 10)⟩, .inl ⟨0, 140⟩⟩,
  ⟨⟨(2829 / 10), (2831 / 10)⟩, .inl ⟨1, 223⟩⟩,
  ⟨⟨(2831 / 10), (2849 / 10)⟩, .inl ⟨0, 141⟩⟩,
  ⟨⟨(2849 / 10), (2851 / 10)⟩, .inl ⟨1, 225⟩⟩,
  ⟨⟨(2851 / 10), (2869 / 10)⟩, .inl ⟨0, 142⟩⟩,
  ⟨⟨(2869 / 10), (2274375000000000000 / 7924812503605781)⟩, .inl ⟨1, 226⟩⟩,
  ⟨⟨(2274375000000000000 / 7924812503605781), (2871 / 10)⟩, .inl ⟨2, 332⟩⟩,
  ⟨⟨(2871 / 10), (2889 / 10)⟩, .inl ⟨0, 143⟩⟩,
  ⟨⟨(2889 / 10), (2891 / 10)⟩, .inl ⟨1, 228⟩⟩,
  ⟨⟨(2891 / 10), (2909 / 10)⟩, .inl ⟨0, 144⟩⟩,
  ⟨⟨(2909 / 10), (46112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 337⟩⟩,
  ⟨⟨(46112500000000000000 / 158496250072115617), (2911 / 10)⟩, .inl ⟨1, 230⟩⟩,
  ⟨⟨(2911 / 10), (2929 / 10)⟩, .inl ⟨0, 145⟩⟩,
  ⟨⟨(2929 / 10), (2931 / 10)⟩, .inl ⟨1, 231⟩⟩,
  ⟨⟨(2931 / 10), (2949 / 10)⟩, .inl ⟨0, 146⟩⟩,
  ⟨⟨(2949 / 10), (2951 / 10)⟩, .inl ⟨1, 233⟩⟩,
  ⟨⟨(2951 / 10), (2969 / 10)⟩, .inl ⟨0, 147⟩⟩,
  ⟨⟨(2969 / 10), (2354375000000000000 / 7924812503605781)⟩, .inl ⟨1, 234⟩⟩,
  ⟨⟨(2354375000000000000 / 7924812503605781), (2971 / 10)⟩, .inl ⟨2, 344⟩⟩,
  ⟨⟨(2971 / 10), (2989 / 10)⟩, .inl ⟨0, 148⟩⟩,
  ⟨⟨(2989 / 10), (2991 / 10)⟩, .inl ⟨1, 236⟩⟩,
  ⟨⟨(2991 / 10), (3009 / 10)⟩, .inl ⟨0, 149⟩⟩,
  ⟨⟨(3009 / 10), (17470000000000000000 / 58048202372184059)⟩, .inl ⟨2, 348⟩⟩,
  ⟨⟨(17470000000000000000 / 58048202372184059), (2769277172221345872013750000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 150, 238, 349⟩⟩,
  ⟨⟨(2769277172221345872013750000000000000 / 9200422399418459591089667052349403), (2769451013952088893525625000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨true, 150, 238, 349⟩⟩,
  ⟨⟨(2769451013952088893525625000000000000 / 9200422399418459591089667052349403), (47712500000000000000 / 158496250072115617)⟩, .inr ⟨false, 150, 238, 349⟩⟩,
  ⟨⟨(47712500000000000000 / 158496250072115617), (3011 / 10)⟩, .inl ⟨1, 238⟩⟩,
  ⟨⟨(3011 / 10), (3029 / 10)⟩, .inl ⟨0, 150⟩⟩,
  ⟨⟨(3029 / 10), (3031 / 10)⟩, .inl ⟨1, 239⟩⟩,
  ⟨⟨(3031 / 10), (3049 / 10)⟩, .inl ⟨0, 151⟩⟩,
  ⟨⟨(3049 / 10), (3051 / 10)⟩, .inl ⟨1, 241⟩⟩,
  ⟨⟨(3051 / 10), (3069 / 10)⟩, .inl ⟨0, 152⟩⟩,
  ⟨⟨(3069 / 10), (3071 / 10)⟩, .inl ⟨1, 242⟩⟩,
  ⟨⟨(3071 / 10), (3089 / 10)⟩, .inl ⟨0, 153⟩⟩,
  ⟨⟨(3089 / 10), (3091 / 10)⟩, .inl ⟨1, 244⟩⟩,
  ⟨⟨(3091 / 10), (3109 / 10)⟩, .inl ⟨0, 154⟩⟩,
  ⟨⟨(3109 / 10), (2464375000000000000 / 7924812503605781)⟩, .inl ⟨1, 245⟩⟩,
  ⟨⟨(2464375000000000000 / 7924812503605781), (3111 / 10)⟩, .inl ⟨2, 360⟩⟩,
  ⟨⟨(3111 / 10), (3129 / 10)⟩, .inl ⟨0, 155⟩⟩,
  ⟨⟨(3129 / 10), (3131 / 10)⟩, .inl ⟨1, 247⟩⟩,
  ⟨⟨(3131 / 10), (3149 / 10)⟩, .inl ⟨0, 156⟩⟩,
  ⟨⟨(3149 / 10), (73120000000000000000 / 232192809488736233)⟩, .inr ⟨false, 157, 249, 365⟩⟩,
  ⟨⟨(73120000000000000000 / 232192809488736233), (49912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 365⟩⟩,
  ⟨⟨(49912500000000000000 / 158496250072115617), (3151 / 10)⟩, .inl ⟨1, 249⟩⟩,
  ⟨⟨(3151 / 10), (3169 / 10)⟩, .inl ⟨0, 157⟩⟩,
  ⟨⟨(3169 / 10), (3171 / 10)⟩, .inl ⟨1, 250⟩⟩,
  ⟨⟨(3171 / 10), (3189 / 10)⟩, .inl ⟨0, 158⟩⟩,
  ⟨⟨(3189 / 10), (3191 / 10)⟩, .inl ⟨1, 252⟩⟩,
  ⟨⟨(3191 / 10), (3209 / 10)⟩, .inl ⟨0, 159⟩⟩,
  ⟨⟨(3209 / 10), (2544375000000000000 / 7924812503605781)⟩, .inl ⟨1, 253⟩⟩,
  ⟨⟨(2544375000000000000 / 7924812503605781), (3211 / 10)⟩, .inl ⟨2, 372⟩⟩,
  ⟨⟨(3211 / 10), (3229 / 10)⟩, .inl ⟨0, 160⟩⟩,
  ⟨⟨(3229 / 10), (3231 / 10)⟩, .inl ⟨1, 255⟩⟩,
  ⟨⟨(3231 / 10), (3249 / 10)⟩, .inl ⟨0, 161⟩⟩,
  ⟨⟨(3249 / 10), (51512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 376⟩⟩,
  ⟨⟨(51512500000000000000 / 158496250072115617), (3251 / 10)⟩, .inl ⟨1, 257⟩⟩,
  ⟨⟨(3251 / 10), (3269 / 10)⟩, .inl ⟨0, 162⟩⟩,
  ⟨⟨(3269 / 10), (3271 / 10)⟩, .inl ⟨1, 258⟩⟩,
  ⟨⟨(3271 / 10), (3289 / 10)⟩, .inl ⟨0, 163⟩⟩,
  ⟨⟨(3289 / 10), (3291 / 10)⟩, .inl ⟨1, 260⟩⟩,
  ⟨⟨(3291 / 10), (3309 / 10)⟩, .inl ⟨0, 164⟩⟩,
  ⟨⟨(3309 / 10), (3311 / 10)⟩, .inl ⟨1, 261⟩⟩,
  ⟨⟨(3311 / 10), (3329 / 10)⟩, .inl ⟨0, 165⟩⟩,
  ⟨⟨(3329 / 10), (3331 / 10)⟩, .inl ⟨1, 263⟩⟩,
  ⟨⟨(3331 / 10), (3349 / 10)⟩, .inl ⟨0, 166⟩⟩,
  ⟨⟨(3349 / 10), (2654375000000000000 / 7924812503605781)⟩, .inl ⟨1, 264⟩⟩,
  ⟨⟨(2654375000000000000 / 7924812503605781), (3351 / 10)⟩, .inl ⟨2, 388⟩⟩,
  ⟨⟨(3351 / 10), (3369 / 10)⟩, .inl ⟨0, 167⟩⟩,
  ⟨⟨(3369 / 10), (3371 / 10)⟩, .inl ⟨1, 266⟩⟩,
  ⟨⟨(3371 / 10), (3389 / 10)⟩, .inl ⟨0, 168⟩⟩,
  ⟨⟨(3389 / 10), (3391 / 10)⟩, .inl ⟨1, 268⟩⟩,
  ⟨⟨(3391 / 10), (3409 / 10)⟩, .inl ⟨0, 169⟩⟩,
  ⟨⟨(3409 / 10), (3411 / 10)⟩, .inl ⟨1, 269⟩⟩,
  ⟨⟨(3411 / 10), (3429 / 10)⟩, .inl ⟨0, 170⟩⟩,
  ⟨⟨(3429 / 10), (3431 / 10)⟩, .inl ⟨1, 271⟩⟩,
  ⟨⟨(3431 / 10), (3449 / 10)⟩, .inl ⟨0, 171⟩⟩,
  ⟨⟨(3449 / 10), (390625000000000000 / 1132116071943683)⟩, .inl ⟨1, 272⟩⟩,
  ⟨⟨(390625000000000000 / 1132116071943683), (80120000000000000000 / 232192809488736233)⟩, .inr ⟨false, 172, 273, 400⟩⟩,
  ⟨⟨(80120000000000000000 / 232192809488736233), (3451 / 10)⟩, .inl ⟨2, 400⟩⟩,
  ⟨⟨(3451 / 10), (3469 / 10)⟩, .inl ⟨0, 172⟩⟩,
  ⟨⟨(3469 / 10), (3471 / 10)⟩, .inl ⟨1, 274⟩⟩,
  ⟨⟨(3471 / 10), (3489 / 10)⟩, .inl ⟨0, 173⟩⟩,
  ⟨⟨(3489 / 10), (55312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 404⟩⟩,
  ⟨⟨(55312500000000000000 / 158496250072115617), (3491 / 10)⟩, .inl ⟨1, 276⟩⟩,
  ⟨⟨(3491 / 10), (3509 / 10)⟩, .inl ⟨0, 174⟩⟩,
  ⟨⟨(3509 / 10), (3511 / 10)⟩, .inl ⟨1, 277⟩⟩,
  ⟨⟨(3511 / 10), (3529 / 10)⟩, .inl ⟨0, 175⟩⟩,
  ⟨⟨(3529 / 10), (3531 / 10)⟩, .inl ⟨1, 279⟩⟩,
  ⟨⟨(3531 / 10), (3549 / 10)⟩, .inl ⟨0, 176⟩⟩,
  ⟨⟨(3549 / 10), (3551 / 10)⟩, .inl ⟨1, 280⟩⟩,
  ⟨⟨(3551 / 10), (3569 / 10)⟩, .inl ⟨0, 177⟩⟩,
  ⟨⟨(3569 / 10), (3571 / 10)⟩, .inl ⟨1, 282⟩⟩,
  ⟨⟨(3571 / 10), (3589 / 10)⟩, .inl ⟨0, 178⟩⟩,
  ⟨⟨(3589 / 10), (2844375000000000000 / 7924812503605781)⟩, .inl ⟨1, 283⟩⟩,
  ⟨⟨(2844375000000000000 / 7924812503605781), (56912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 416⟩⟩,
  ⟨⟨(56912500000000000000 / 158496250072115617), (3591 / 10)⟩, .inl ⟨1, 284⟩⟩,
  ⟨⟨(3591 / 10), (3609 / 10)⟩, .inl ⟨0, 179⟩⟩,
  ⟨⟨(3609 / 10), (3611 / 10)⟩, .inl ⟨1, 285⟩⟩,
  ⟨⟨(3611 / 10), (3629 / 10)⟩, .inl ⟨0, 180⟩⟩,
  ⟨⟨(3629 / 10), (3631 / 10)⟩, .inl ⟨1, 287⟩⟩,
  ⟨⟨(3631 / 10), (3649 / 10)⟩, .inl ⟨0, 181⟩⟩,
  ⟨⟨(3649 / 10), (3651 / 10)⟩, .inl ⟨1, 288⟩⟩,
  ⟨⟨(3651 / 10), (3669 / 10)⟩, .inl ⟨0, 182⟩⟩,
  ⟨⟨(3669 / 10), (3671 / 10)⟩, .inl ⟨1, 290⟩⟩,
  ⟨⟨(3671 / 10), (3689 / 10)⟩, .inl ⟨0, 183⟩⟩,
  ⟨⟨(3689 / 10), (2924375000000000000 / 7924812503605781)⟩, .inl ⟨1, 291⟩⟩,
  ⟨⟨(2924375000000000000 / 7924812503605781), (58494232950808937671 / 158496250072115620)⟩, .inr ⟨false, 184, 292, 428⟩⟩,
  ⟨⟨(58494232950808937671 / 158496250072115620), (116995198852426813013 / 316992500144231240)⟩, .inr ⟨true, 184, 292, 428⟩⟩,
  ⟨⟨(116995198852426813013 / 316992500144231240), (3691 / 10)⟩, .inr ⟨false, 184, 292, 428⟩⟩,
  ⟨⟨(3691 / 10), (3709 / 10)⟩, .inl ⟨0, 184⟩⟩,
  ⟨⟨(3709 / 10), (3711 / 10)⟩, .inl ⟨1, 293⟩⟩,
  ⟨⟨(3711 / 10), (3729 / 10)⟩, .inl ⟨0, 185⟩⟩,
  ⟨⟨(3729 / 10), (59112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 432⟩⟩,
  ⟨⟨(59112500000000000000 / 158496250072115617), (3731 / 10)⟩, .inl ⟨1, 295⟩⟩,
  ⟨⟨(3731 / 10), (3749 / 10)⟩, .inl ⟨0, 186⟩⟩,
  ⟨⟨(3749 / 10), (3751 / 10)⟩, .inl ⟨1, 296⟩⟩,
  ⟨⟨(3751 / 10), (3769 / 10)⟩, .inl ⟨0, 187⟩⟩,
  ⟨⟨(3769 / 10), (3771 / 10)⟩, .inl ⟨1, 298⟩⟩,
  ⟨⟨(3771 / 10), (3789 / 10)⟩, .inl ⟨0, 188⟩⟩,
  ⟨⟨(3789 / 10), (3791 / 10)⟩, .inl ⟨1, 299⟩⟩,
  ⟨⟨(3791 / 10), (3809 / 10)⟩, .inl ⟨0, 189⟩⟩,
  ⟨⟨(3809 / 10), (3811 / 10)⟩, .inl ⟨1, 301⟩⟩,
  ⟨⟨(3811 / 10), (3829 / 10)⟩, .inl ⟨0, 190⟩⟩,
  ⟨⟨(3829 / 10), (1778266267532371036157 / 4643856189774724660)⟩, .inr ⟨false, 191, 303, 444⟩⟩,
  ⟨⟨(1778266267532371036157 / 4643856189774724660), (3556666267532371036157 / 9287712379549449320)⟩, .inr ⟨false, 191, 303, 444⟩⟩,
  ⟨⟨(3556666267532371036157 / 9287712379549449320), (7113466267532371036157 / 18575424759098898640)⟩, .inr ⟨false, 191, 303, 444⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart3_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (7113466267532371036157 / 18575424759098898640) (5129 / 10) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(7113466267532371036157 / 18575424759098898640), (88920000000000000000 / 232192809488736233)⟩, .inr ⟨true, 191, 303, 444⟩⟩,
  ⟨⟨(88920000000000000000 / 232192809488736233), (60712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 444⟩⟩,
  ⟨⟨(60712500000000000000 / 158496250072115617), (3831 / 10)⟩, .inl ⟨1, 303⟩⟩,
  ⟨⟨(3831 / 10), (3849 / 10)⟩, .inl ⟨0, 191⟩⟩,
  ⟨⟨(3849 / 10), (3851 / 10)⟩, .inl ⟨1, 304⟩⟩,
  ⟨⟨(3851 / 10), (3869 / 10)⟩, .inl ⟨0, 192⟩⟩,
  ⟨⟨(3869 / 10), (3871 / 10)⟩, .inl ⟨1, 306⟩⟩,
  ⟨⟨(3871 / 10), (3889 / 10)⟩, .inl ⟨0, 193⟩⟩,
  ⟨⟨(3889 / 10), (3891 / 10)⟩, .inl ⟨1, 307⟩⟩,
  ⟨⟨(3891 / 10), (3909 / 10)⟩, .inl ⟨0, 194⟩⟩,
  ⟨⟨(3909 / 10), (3911 / 10)⟩, .inl ⟨1, 309⟩⟩,
  ⟨⟨(3911 / 10), (3929 / 10)⟩, .inl ⟨0, 195⟩⟩,
  ⟨⟨(3929 / 10), (3114375000000000000 / 7924812503605781)⟩, .inl ⟨1, 310⟩⟩,
  ⟨⟨(3114375000000000000 / 7924812503605781), (3931 / 10)⟩, .inl ⟨2, 455⟩⟩,
  ⟨⟨(3931 / 10), (3949 / 10)⟩, .inl ⟨0, 196⟩⟩,
  ⟨⟨(3949 / 10), (3951 / 10)⟩, .inl ⟨1, 312⟩⟩,
  ⟨⟨(3951 / 10), (3969 / 10)⟩, .inl ⟨0, 197⟩⟩,
  ⟨⟨(3969 / 10), (62912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 460⟩⟩,
  ⟨⟨(62912500000000000000 / 158496250072115617), (3971 / 10)⟩, .inl ⟨1, 314⟩⟩,
  ⟨⟨(3971 / 10), (3989 / 10)⟩, .inl ⟨0, 198⟩⟩,
  ⟨⟨(3989 / 10), (3991 / 10)⟩, .inl ⟨1, 315⟩⟩,
  ⟨⟨(3991 / 10), (4009 / 10)⟩, .inl ⟨0, 199⟩⟩,
  ⟨⟨(4009 / 10), (4011 / 10)⟩, .inl ⟨1, 317⟩⟩,
  ⟨⟨(4011 / 10), (4029 / 10)⟩, .inl ⟨0, 200⟩⟩,
  ⟨⟨(4029 / 10), (3194375000000000000 / 7924812503605781)⟩, .inl ⟨1, 318⟩⟩,
  ⟨⟨(3194375000000000000 / 7924812503605781), (4031 / 10)⟩, .inl ⟨2, 467⟩⟩,
  ⟨⟨(4031 / 10), (4049 / 10)⟩, .inl ⟨0, 201⟩⟩,
  ⟨⟨(4049 / 10), (4051 / 10)⟩, .inl ⟨1, 320⟩⟩,
  ⟨⟨(4051 / 10), (4069 / 10)⟩, .inl ⟨0, 202⟩⟩,
  ⟨⟨(4069 / 10), (23620000000000000000 / 58048202372184059)⟩, .inl ⟨2, 471⟩⟩,
  ⟨⟨(23620000000000000000 / 58048202372184059), (3744258041119447489888750000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 203, 322, 472⟩⟩,
  ⟨⟨(3744258041119447489888750000000000000 / 9200422399418459591089667052349403), (3744546348327485798063125000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨true, 203, 322, 472⟩⟩,
  ⟨⟨(3744546348327485798063125000000000000 / 9200422399418459591089667052349403), (64512500000000000000 / 158496250072115617)⟩, .inr ⟨false, 203, 322, 472⟩⟩,
  ⟨⟨(64512500000000000000 / 158496250072115617), (4071 / 10)⟩, .inl ⟨1, 322⟩⟩,
  ⟨⟨(4071 / 10), (4089 / 10)⟩, .inl ⟨0, 203⟩⟩,
  ⟨⟨(4089 / 10), (4091 / 10)⟩, .inl ⟨1, 323⟩⟩,
  ⟨⟨(4091 / 10), (4109 / 10)⟩, .inl ⟨0, 204⟩⟩,
  ⟨⟨(4109 / 10), (4111 / 10)⟩, .inl ⟨1, 325⟩⟩,
  ⟨⟨(4111 / 10), (4129 / 10)⟩, .inl ⟨0, 205⟩⟩,
  ⟨⟨(4129 / 10), (4131 / 10)⟩, .inl ⟨1, 326⟩⟩,
  ⟨⟨(4131 / 10), (4149 / 10)⟩, .inl ⟨0, 206⟩⟩,
  ⟨⟨(4149 / 10), (4151 / 10)⟩, .inl ⟨1, 328⟩⟩,
  ⟨⟨(4151 / 10), (4169 / 10)⟩, .inl ⟨0, 207⟩⟩,
  ⟨⟨(4169 / 10), (3304375000000000000 / 7924812503605781)⟩, .inl ⟨1, 329⟩⟩,
  ⟨⟨(3304375000000000000 / 7924812503605781), (4171 / 10)⟩, .inl ⟨2, 483⟩⟩,
  ⟨⟨(4171 / 10), (4189 / 10)⟩, .inl ⟨0, 208⟩⟩,
  ⟨⟨(4189 / 10), (4191 / 10)⟩, .inl ⟨1, 331⟩⟩,
  ⟨⟨(4191 / 10), (4209 / 10)⟩, .inl ⟨0, 209⟩⟩,
  ⟨⟨(4209 / 10), (66712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 488⟩⟩,
  ⟨⟨(66712500000000000000 / 158496250072115617), (4211 / 10)⟩, .inl ⟨1, 333⟩⟩,
  ⟨⟨(4211 / 10), (4229 / 10)⟩, .inl ⟨0, 210⟩⟩,
  ⟨⟨(4229 / 10), (4231 / 10)⟩, .inl ⟨1, 334⟩⟩,
  ⟨⟨(4231 / 10), (4249 / 10)⟩, .inl ⟨0, 211⟩⟩,
  ⟨⟨(4249 / 10), (4251 / 10)⟩, .inl ⟨1, 336⟩⟩,
  ⟨⟨(4251 / 10), (4269 / 10)⟩, .inl ⟨0, 212⟩⟩,
  ⟨⟨(4269 / 10), (3384375000000000000 / 7924812503605781)⟩, .inl ⟨1, 337⟩⟩,
  ⟨⟨(3384375000000000000 / 7924812503605781), (4271 / 10)⟩, .inl ⟨2, 495⟩⟩,
  ⟨⟨(4271 / 10), (4289 / 10)⟩, .inl ⟨0, 213⟩⟩,
  ⟨⟨(4289 / 10), (4291 / 10)⟩, .inl ⟨1, 339⟩⟩,
  ⟨⟨(4291 / 10), (4309 / 10)⟩, .inl ⟨0, 214⟩⟩,
  ⟨⟨(4309 / 10), (68312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 499⟩⟩,
  ⟨⟨(68312500000000000000 / 158496250072115617), (4311 / 10)⟩, .inl ⟨1, 341⟩⟩,
  ⟨⟨(4311 / 10), (4329 / 10)⟩, .inl ⟨0, 215⟩⟩,
  ⟨⟨(4329 / 10), (4331 / 10)⟩, .inl ⟨1, 342⟩⟩,
  ⟨⟨(4331 / 10), (4349 / 10)⟩, .inl ⟨0, 216⟩⟩,
  ⟨⟨(4349 / 10), (4351 / 10)⟩, .inl ⟨1, 344⟩⟩,
  ⟨⟨(4351 / 10), (4369 / 10)⟩, .inl ⟨0, 217⟩⟩,
  ⟨⟨(4369 / 10), (4371 / 10)⟩, .inl ⟨1, 345⟩⟩,
  ⟨⟨(4371 / 10), (4389 / 10)⟩, .inl ⟨0, 218⟩⟩,
  ⟨⟨(4389 / 10), (4391 / 10)⟩, .inl ⟨1, 347⟩⟩,
  ⟨⟨(4391 / 10), (4409 / 10)⟩, .inl ⟨0, 219⟩⟩,
  ⟨⟨(4409 / 10), (3494375000000000000 / 7924812503605781)⟩, .inl ⟨1, 348⟩⟩,
  ⟨⟨(3494375000000000000 / 7924812503605781), (69912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 511⟩⟩,
  ⟨⟨(69912500000000000000 / 158496250072115617), (4411 / 10)⟩, .inl ⟨1, 349⟩⟩,
  ⟨⟨(4411 / 10), (4429 / 10)⟩, .inl ⟨0, 220⟩⟩,
  ⟨⟨(4429 / 10), (4431 / 10)⟩, .inl ⟨1, 350⟩⟩,
  ⟨⟨(4431 / 10), (4449 / 10)⟩, .inl ⟨0, 221⟩⟩,
  ⟨⟨(4449 / 10), (4451 / 10)⟩, .inl ⟨1, 352⟩⟩,
  ⟨⟨(4451 / 10), (4469 / 10)⟩, .inl ⟨0, 222⟩⟩,
  ⟨⟨(4469 / 10), (4471 / 10)⟩, .inl ⟨1, 353⟩⟩,
  ⟨⟨(4471 / 10), (4489 / 10)⟩, .inl ⟨0, 223⟩⟩,
  ⟨⟨(4489 / 10), (4491 / 10)⟩, .inl ⟨1, 355⟩⟩,
  ⟨⟨(4491 / 10), (4509 / 10)⟩, .inl ⟨0, 224⟩⟩,
  ⟨⟨(4509 / 10), (510625000000000000 / 1132116071943683)⟩, .inl ⟨1, 356⟩⟩,
  ⟨⟨(510625000000000000 / 1132116071943683), (4511 / 10)⟩, .inl ⟨2, 523⟩⟩,
  ⟨⟨(4511 / 10), (4529 / 10)⟩, .inl ⟨0, 225⟩⟩,
  ⟨⟨(4529 / 10), (4531 / 10)⟩, .inl ⟨1, 358⟩⟩,
  ⟨⟨(4531 / 10), (4549 / 10)⟩, .inl ⟨0, 226⟩⟩,
  ⟨⟨(4549 / 10), (72112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 527⟩⟩,
  ⟨⟨(72112500000000000000 / 158496250072115617), (4551 / 10)⟩, .inl ⟨1, 360⟩⟩,
  ⟨⟨(4551 / 10), (4569 / 10)⟩, .inl ⟨0, 227⟩⟩,
  ⟨⟨(4569 / 10), (4571 / 10)⟩, .inl ⟨1, 361⟩⟩,
  ⟨⟨(4571 / 10), (4589 / 10)⟩, .inl ⟨0, 228⟩⟩,
  ⟨⟨(4589 / 10), (4591 / 10)⟩, .inl ⟨1, 363⟩⟩,
  ⟨⟨(4591 / 10), (4609 / 10)⟩, .inl ⟨0, 229⟩⟩,
  ⟨⟨(4609 / 10), (4611 / 10)⟩, .inl ⟨1, 364⟩⟩,
  ⟨⟨(4611 / 10), (4629 / 10)⟩, .inl ⟨0, 230⟩⟩,
  ⟨⟨(4629 / 10), (4631 / 10)⟩, .inl ⟨1, 366⟩⟩,
  ⟨⟨(4631 / 10), (4649 / 10)⟩, .inl ⟨0, 231⟩⟩,
  ⟨⟨(4649 / 10), (3684375000000000000 / 7924812503605781)⟩, .inl ⟨1, 367⟩⟩,
  ⟨⟨(3684375000000000000 / 7924812503605781), (73712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 539⟩⟩,
  ⟨⟨(73712500000000000000 / 158496250072115617), (4651 / 10)⟩, .inl ⟨1, 368⟩⟩,
  ⟨⟨(4651 / 10), (4669 / 10)⟩, .inl ⟨0, 232⟩⟩,
  ⟨⟨(4669 / 10), (4671 / 10)⟩, .inl ⟨1, 369⟩⟩,
  ⟨⟨(4671 / 10), (4689 / 10)⟩, .inl ⟨0, 233⟩⟩,
  ⟨⟨(4689 / 10), (4691 / 10)⟩, .inl ⟨1, 371⟩⟩,
  ⟨⟨(4691 / 10), (4709 / 10)⟩, .inl ⟨0, 234⟩⟩,
  ⟨⟨(4709 / 10), (4711 / 10)⟩, .inl ⟨1, 372⟩⟩,
  ⟨⟨(4711 / 10), (4729 / 10)⟩, .inl ⟨0, 235⟩⟩,
  ⟨⟨(4729 / 10), (4731 / 10)⟩, .inl ⟨1, 374⟩⟩,
  ⟨⟨(4731 / 10), (4749 / 10)⟩, .inl ⟨0, 236⟩⟩,
  ⟨⟨(4749 / 10), (3764375000000000000 / 7924812503605781)⟩, .inl ⟨1, 375⟩⟩,
  ⟨⟨(3764375000000000000 / 7924812503605781), (150582034204631065531 / 316992500144231240)⟩, .inr ⟨false, 237, 376, 551⟩⟩,
  ⟨⟨(150582034204631065531 / 316992500144231240), (75294534204631065531 / 158496250072115620)⟩, .inr ⟨true, 237, 376, 551⟩⟩,
  ⟨⟨(75294534204631065531 / 158496250072115620), (4751 / 10)⟩, .inr ⟨false, 237, 376, 551⟩⟩,
  ⟨⟨(4751 / 10), (4769 / 10)⟩, .inl ⟨0, 237⟩⟩,
  ⟨⟨(4769 / 10), (4771 / 10)⟩, .inl ⟨1, 377⟩⟩,
  ⟨⟨(4771 / 10), (4789 / 10)⟩, .inl ⟨0, 238⟩⟩,
  ⟨⟨(4789 / 10), (75912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 555⟩⟩,
  ⟨⟨(75912500000000000000 / 158496250072115617), (4791 / 10)⟩, .inl ⟨1, 379⟩⟩,
  ⟨⟨(4791 / 10), (4809 / 10)⟩, .inl ⟨0, 239⟩⟩,
  ⟨⟨(4809 / 10), (4811 / 10)⟩, .inl ⟨1, 380⟩⟩,
  ⟨⟨(4811 / 10), (4829 / 10)⟩, .inl ⟨0, 240⟩⟩,
  ⟨⟨(4829 / 10), (4831 / 10)⟩, .inl ⟨1, 382⟩⟩,
  ⟨⟨(4831 / 10), (4849 / 10)⟩, .inl ⟨0, 241⟩⟩,
  ⟨⟨(4849 / 10), (4851 / 10)⟩, .inl ⟨1, 383⟩⟩,
  ⟨⟨(4851 / 10), (4869 / 10)⟩, .inl ⟨0, 242⟩⟩,
  ⟨⟨(4869 / 10), (4871 / 10)⟩, .inl ⟨1, 385⟩⟩,
  ⟨⟨(4871 / 10), (4889 / 10)⟩, .inl ⟨0, 243⟩⟩,
  ⟨⟨(4889 / 10), (113520000000000000000 / 232192809488736233)⟩, .inr ⟨false, 244, 387, 567⟩⟩,
  ⟨⟨(113520000000000000000 / 232192809488736233), (77512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 567⟩⟩,
  ⟨⟨(77512500000000000000 / 158496250072115617), (4891 / 10)⟩, .inl ⟨1, 387⟩⟩,
  ⟨⟨(4891 / 10), (4909 / 10)⟩, .inl ⟨0, 244⟩⟩,
  ⟨⟨(4909 / 10), (4911 / 10)⟩, .inl ⟨1, 388⟩⟩,
  ⟨⟨(4911 / 10), (4929 / 10)⟩, .inl ⟨0, 245⟩⟩,
  ⟨⟨(4929 / 10), (4931 / 10)⟩, .inl ⟨1, 390⟩⟩,
  ⟨⟨(4931 / 10), (4949 / 10)⟩, .inl ⟨0, 246⟩⟩,
  ⟨⟨(4949 / 10), (4951 / 10)⟩, .inl ⟨1, 391⟩⟩,
  ⟨⟨(4951 / 10), (4969 / 10)⟩, .inl ⟨0, 247⟩⟩,
  ⟨⟨(4969 / 10), (4971 / 10)⟩, .inl ⟨1, 393⟩⟩,
  ⟨⟨(4971 / 10), (4989 / 10)⟩, .inl ⟨0, 248⟩⟩,
  ⟨⟨(4989 / 10), (3954375000000000000 / 7924812503605781)⟩, .inl ⟨1, 394⟩⟩,
  ⟨⟨(3954375000000000000 / 7924812503605781), (28970000000000000000 / 58048202372184059)⟩, .inl ⟨2, 578⟩⟩,
  ⟨⟨(28970000000000000000 / 58048202372184059), (579418578039570638469 / 1160964047443681180)⟩, .inr ⟨true, 249, 395, 579⟩⟩,
  ⟨⟨(579418578039570638469 / 1160964047443681180), (4991 / 10)⟩, .inr ⟨false, 249, 395, 579⟩⟩,
  ⟨⟨(4991 / 10), (5009 / 10)⟩, .inl ⟨0, 249⟩⟩,
  ⟨⟨(5009 / 10), (5011 / 10)⟩, .inl ⟨1, 396⟩⟩,
  ⟨⟨(5011 / 10), (5029 / 10)⟩, .inl ⟨0, 250⟩⟩,
  ⟨⟨(5029 / 10), (79712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 583⟩⟩,
  ⟨⟨(79712500000000000000 / 158496250072115617), (5031 / 10)⟩, .inl ⟨1, 398⟩⟩,
  ⟨⟨(5031 / 10), (5049 / 10)⟩, .inl ⟨0, 251⟩⟩,
  ⟨⟨(5049 / 10), (5051 / 10)⟩, .inl ⟨1, 399⟩⟩,
  ⟨⟨(5051 / 10), (5069 / 10)⟩, .inl ⟨0, 252⟩⟩,
  ⟨⟨(5069 / 10), (5071 / 10)⟩, .inl ⟨1, 401⟩⟩,
  ⟨⟨(5071 / 10), (5089 / 10)⟩, .inl ⟨0, 253⟩⟩,
  ⟨⟨(5089 / 10), (4034375000000000000 / 7924812503605781)⟩, .inl ⟨1, 402⟩⟩,
  ⟨⟨(4034375000000000000 / 7924812503605781), (5091 / 10)⟩, .inl ⟨2, 590⟩⟩,
  ⟨⟨(5091 / 10), (5109 / 10)⟩, .inl ⟨0, 254⟩⟩,
  ⟨⟨(5109 / 10), (5111 / 10)⟩, .inl ⟨1, 404⟩⟩,
  ⟨⟨(5111 / 10), (5129 / 10)⟩, .inl ⟨0, 255⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart4_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (5129 / 10) (6351 / 10) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(5129 / 10), (4763950759603184417171 / 9287712379549449320)⟩, .inr ⟨false, 256, 406, 595⟩⟩,
  ⟨⟨(4763950759603184417171 / 9287712379549449320), (2382116919867728139057 / 4643856189774724660)⟩, .inr ⟨true, 256, 406, 595⟩⟩,
  ⟨⟨(2382116919867728139057 / 4643856189774724660), (119120000000000000000 / 232192809488736233)⟩, .inr ⟨false, 256, 406, 595⟩⟩,
  ⟨⟨(119120000000000000000 / 232192809488736233), (81312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 595⟩⟩,
  ⟨⟨(81312500000000000000 / 158496250072115617), (5131 / 10)⟩, .inl ⟨1, 406⟩⟩,
  ⟨⟨(5131 / 10), (5149 / 10)⟩, .inl ⟨0, 256⟩⟩,
  ⟨⟨(5149 / 10), (5151 / 10)⟩, .inl ⟨1, 407⟩⟩,
  ⟨⟨(5151 / 10), (5169 / 10)⟩, .inl ⟨0, 257⟩⟩,
  ⟨⟨(5169 / 10), (5171 / 10)⟩, .inl ⟨1, 409⟩⟩,
  ⟨⟨(5171 / 10), (5189 / 10)⟩, .inl ⟨0, 258⟩⟩,
  ⟨⟨(5189 / 10), (5191 / 10)⟩, .inl ⟨1, 410⟩⟩,
  ⟨⟨(5191 / 10), (5209 / 10)⟩, .inl ⟨0, 259⟩⟩,
  ⟨⟨(5209 / 10), (5211 / 10)⟩, .inl ⟨1, 412⟩⟩,
  ⟨⟨(5211 / 10), (5229 / 10)⟩, .inl ⟨0, 260⟩⟩,
  ⟨⟨(5229 / 10), (4144375000000000000 / 7924812503605781)⟩, .inl ⟨1, 413⟩⟩,
  ⟨⟨(4144375000000000000 / 7924812503605781), (5231 / 10)⟩, .inl ⟨2, 606⟩⟩,
  ⟨⟨(5231 / 10), (5249 / 10)⟩, .inl ⟨0, 261⟩⟩,
  ⟨⟨(5249 / 10), (5251 / 10)⟩, .inl ⟨1, 415⟩⟩,
  ⟨⟨(5251 / 10), (5269 / 10)⟩, .inl ⟨0, 262⟩⟩,
  ⟨⟨(5269 / 10), (83512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 611⟩⟩,
  ⟨⟨(83512500000000000000 / 158496250072115617), (5271 / 10)⟩, .inl ⟨1, 417⟩⟩,
  ⟨⟨(5271 / 10), (5289 / 10)⟩, .inl ⟨0, 263⟩⟩,
  ⟨⟨(5289 / 10), (5291 / 10)⟩, .inl ⟨1, 418⟩⟩,
  ⟨⟨(5291 / 10), (5309 / 10)⟩, .inl ⟨0, 264⟩⟩,
  ⟨⟨(5309 / 10), (5311 / 10)⟩, .inl ⟨1, 420⟩⟩,
  ⟨⟨(5311 / 10), (5329 / 10)⟩, .inl ⟨0, 265⟩⟩,
  ⟨⟨(5329 / 10), (4224375000000000000 / 7924812503605781)⟩, .inl ⟨1, 421⟩⟩,
  ⟨⟨(4224375000000000000 / 7924812503605781), (5331 / 10)⟩, .inl ⟨2, 618⟩⟩,
  ⟨⟨(5331 / 10), (5349 / 10)⟩, .inl ⟨0, 266⟩⟩,
  ⟨⟨(5349 / 10), (5351 / 10)⟩, .inl ⟨1, 423⟩⟩,
  ⟨⟨(5351 / 10), (5369 / 10)⟩, .inl ⟨0, 267⟩⟩,
  ⟨⟨(5369 / 10), (31170000000000000000 / 58048202372184059)⟩, .inl ⟨2, 622⟩⟩,
  ⟨⟨(31170000000000000000 / 58048202372184059), (4940477869575179751763750000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 268, 425, 623⟩⟩,
  ⟨⟨(4940477869575179751763750000000000000 / 9200422399418459591089667052349403), (4940552746988847736700625000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨true, 268, 425, 623⟩⟩,
  ⟨⟨(4940552746988847736700625000000000000 / 9200422399418459591089667052349403), (85112500000000000000 / 158496250072115617)⟩, .inr ⟨false, 268, 425, 623⟩⟩,
  ⟨⟨(85112500000000000000 / 158496250072115617), (5371 / 10)⟩, .inl ⟨1, 425⟩⟩,
  ⟨⟨(5371 / 10), (5389 / 10)⟩, .inl ⟨0, 268⟩⟩,
  ⟨⟨(5389 / 10), (5391 / 10)⟩, .inl ⟨1, 426⟩⟩,
  ⟨⟨(5391 / 10), (5409 / 10)⟩, .inl ⟨0, 269⟩⟩,
  ⟨⟨(5409 / 10), (5411 / 10)⟩, .inl ⟨1, 428⟩⟩,
  ⟨⟨(5411 / 10), (5429 / 10)⟩, .inl ⟨0, 270⟩⟩,
  ⟨⟨(5429 / 10), (5431 / 10)⟩, .inl ⟨1, 429⟩⟩,
  ⟨⟨(5431 / 10), (5449 / 10)⟩, .inl ⟨0, 271⟩⟩,
  ⟨⟨(5449 / 10), (5451 / 10)⟩, .inl ⟨1, 431⟩⟩,
  ⟨⟨(5451 / 10), (5469 / 10)⟩, .inl ⟨0, 272⟩⟩,
  ⟨⟨(5469 / 10), (4334375000000000000 / 7924812503605781)⟩, .inl ⟨1, 432⟩⟩,
  ⟨⟨(4334375000000000000 / 7924812503605781), (86712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 634⟩⟩,
  ⟨⟨(86712500000000000000 / 158496250072115617), (5471 / 10)⟩, .inl ⟨1, 433⟩⟩,
  ⟨⟨(5471 / 10), (5489 / 10)⟩, .inl ⟨0, 273⟩⟩,
  ⟨⟨(5489 / 10), (5491 / 10)⟩, .inl ⟨1, 434⟩⟩,
  ⟨⟨(5491 / 10), (5509 / 10)⟩, .inl ⟨0, 274⟩⟩,
  ⟨⟨(5509 / 10), (5511 / 10)⟩, .inl ⟨1, 436⟩⟩,
  ⟨⟨(5511 / 10), (5529 / 10)⟩, .inl ⟨0, 275⟩⟩,
  ⟨⟨(5529 / 10), (5531 / 10)⟩, .inl ⟨1, 437⟩⟩,
  ⟨⟨(5531 / 10), (5549 / 10)⟩, .inl ⟨0, 276⟩⟩,
  ⟨⟨(5549 / 10), (5551 / 10)⟩, .inl ⟨1, 439⟩⟩,
  ⟨⟨(5551 / 10), (5569 / 10)⟩, .inl ⟨0, 277⟩⟩,
  ⟨⟨(5569 / 10), (630625000000000000 / 1132116071943683)⟩, .inl ⟨1, 440⟩⟩,
  ⟨⟨(630625000000000000 / 1132116071943683), (5571 / 10)⟩, .inl ⟨2, 646⟩⟩,
  ⟨⟨(5571 / 10), (5589 / 10)⟩, .inl ⟨0, 278⟩⟩,
  ⟨⟨(5589 / 10), (5591 / 10)⟩, .inl ⟨1, 442⟩⟩,
  ⟨⟨(5591 / 10), (5609 / 10)⟩, .inl ⟨0, 279⟩⟩,
  ⟨⟨(5609 / 10), (88912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 650⟩⟩,
  ⟨⟨(88912500000000000000 / 158496250072115617), (5611 / 10)⟩, .inl ⟨1, 444⟩⟩,
  ⟨⟨(5611 / 10), (5629 / 10)⟩, .inl ⟨0, 280⟩⟩,
  ⟨⟨(5629 / 10), (5631 / 10)⟩, .inl ⟨1, 445⟩⟩,
  ⟨⟨(5631 / 10), (5649 / 10)⟩, .inl ⟨0, 281⟩⟩,
  ⟨⟨(5649 / 10), (5651 / 10)⟩, .inl ⟨1, 447⟩⟩,
  ⟨⟨(5651 / 10), (5669 / 10)⟩, .inl ⟨0, 282⟩⟩,
  ⟨⟨(5669 / 10), (5671 / 10)⟩, .inl ⟨1, 448⟩⟩,
  ⟨⟨(5671 / 10), (5689 / 10)⟩, .inl ⟨0, 283⟩⟩,
  ⟨⟨(5689 / 10), (5691 / 10)⟩, .inl ⟨1, 450⟩⟩,
  ⟨⟨(5691 / 10), (5709 / 10)⟩, .inl ⟨0, 284⟩⟩,
  ⟨⟨(5709 / 10), (4524375000000000000 / 7924812503605781)⟩, .inl ⟨1, 451⟩⟩,
  ⟨⟨(4524375000000000000 / 7924812503605781), (90512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 662⟩⟩,
  ⟨⟨(90512500000000000000 / 158496250072115617), (5711 / 10)⟩, .inl ⟨1, 452⟩⟩,
  ⟨⟨(5711 / 10), (5729 / 10)⟩, .inl ⟨0, 285⟩⟩,
  ⟨⟨(5729 / 10), (5731 / 10)⟩, .inl ⟨1, 453⟩⟩,
  ⟨⟨(5731 / 10), (5749 / 10)⟩, .inl ⟨0, 286⟩⟩,
  ⟨⟨(5749 / 10), (5751 / 10)⟩, .inl ⟨1, 455⟩⟩,
  ⟨⟨(5751 / 10), (5769 / 10)⟩, .inl ⟨0, 287⟩⟩,
  ⟨⟨(5769 / 10), (5771 / 10)⟩, .inl ⟨1, 456⟩⟩,
  ⟨⟨(5771 / 10), (5789 / 10)⟩, .inl ⟨0, 288⟩⟩,
  ⟨⟨(5789 / 10), (5791 / 10)⟩, .inl ⟨1, 458⟩⟩,
  ⟨⟨(5791 / 10), (5809 / 10)⟩, .inl ⟨0, 289⟩⟩,
  ⟨⟨(5809 / 10), (86875000000000000 / 149524764218977)⟩, .inl ⟨1, 459⟩⟩,
  ⟨⟨(86875000000000000 / 149524764218977), (20172283040356564391406250000000000 / 34718575092145130740989006093641)⟩, .inr ⟨false, 290, 460, 674⟩⟩,
  ⟨⟨(20172283040356564391406250000000000 / 34718575092145130740989006093641), (20172549398367866466171875000000000 / 34718575092145130740989006093641)⟩, .inr ⟨true, 290, 460, 674⟩⟩,
  ⟨⟨(20172549398367866466171875000000000 / 34718575092145130740989006093641), (20172815756379168540937500000000000 / 34718575092145130740989006093641)⟩, .inr ⟨false, 290, 460, 674⟩⟩,
  ⟨⟨(20172815756379168540937500000000000 / 34718575092145130740989006093641), (134920000000000000000 / 232192809488736233)⟩, .inr ⟨false, 290, 460, 674⟩⟩,
  ⟨⟨(134920000000000000000 / 232192809488736233), (5811 / 10)⟩, .inl ⟨2, 674⟩⟩,
  ⟨⟨(5811 / 10), (5829 / 10)⟩, .inl ⟨0, 290⟩⟩,
  ⟨⟨(5829 / 10), (5831 / 10)⟩, .inl ⟨1, 461⟩⟩,
  ⟨⟨(5831 / 10), (5849 / 10)⟩, .inl ⟨0, 291⟩⟩,
  ⟨⟨(5849 / 10), (92712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 678⟩⟩,
  ⟨⟨(92712500000000000000 / 158496250072115617), (5851 / 10)⟩, .inl ⟨1, 463⟩⟩,
  ⟨⟨(5851 / 10), (5869 / 10)⟩, .inl ⟨0, 292⟩⟩,
  ⟨⟨(5869 / 10), (5871 / 10)⟩, .inl ⟨1, 464⟩⟩,
  ⟨⟨(5871 / 10), (5889 / 10)⟩, .inl ⟨0, 293⟩⟩,
  ⟨⟨(5889 / 10), (5891 / 10)⟩, .inl ⟨1, 466⟩⟩,
  ⟨⟨(5891 / 10), (5909 / 10)⟩, .inl ⟨0, 294⟩⟩,
  ⟨⟨(5909 / 10), (5911 / 10)⟩, .inl ⟨1, 467⟩⟩,
  ⟨⟨(5911 / 10), (5929 / 10)⟩, .inl ⟨0, 295⟩⟩,
  ⟨⟨(5929 / 10), (5931 / 10)⟩, .inl ⟨1, 469⟩⟩,
  ⟨⟨(5931 / 10), (5949 / 10)⟩, .inl ⟨0, 296⟩⟩,
  ⟨⟨(5949 / 10), (94312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 690⟩⟩,
  ⟨⟨(94312500000000000000 / 158496250072115617), (5951 / 10)⟩, .inl ⟨1, 471⟩⟩,
  ⟨⟨(5951 / 10), (5969 / 10)⟩, .inl ⟨0, 297⟩⟩,
  ⟨⟨(5969 / 10), (5971 / 10)⟩, .inl ⟨1, 472⟩⟩,
  ⟨⟨(5971 / 10), (5989 / 10)⟩, .inl ⟨0, 298⟩⟩,
  ⟨⟨(5989 / 10), (5991 / 10)⟩, .inl ⟨1, 474⟩⟩,
  ⟨⟨(5991 / 10), (6009 / 10)⟩, .inl ⟨0, 299⟩⟩,
  ⟨⟨(6009 / 10), (6011 / 10)⟩, .inl ⟨1, 475⟩⟩,
  ⟨⟨(6011 / 10), (6029 / 10)⟩, .inl ⟨0, 300⟩⟩,
  ⟨⟨(6029 / 10), (6031 / 10)⟩, .inl ⟨1, 477⟩⟩,
  ⟨⟨(6031 / 10), (6049 / 10)⟩, .inl ⟨0, 301⟩⟩,
  ⟨⟨(6049 / 10), (4794375000000000000 / 7924812503605781)⟩, .inl ⟨1, 478⟩⟩,
  ⟨⟨(4794375000000000000 / 7924812503605781), (35120000000000000000 / 58048202372184059)⟩, .inl ⟨2, 701⟩⟩,
  ⟨⟨(35120000000000000000 / 58048202372184059), (1404849672554085741009 / 2321928094887362360)⟩, .inr ⟨false, 302, 479, 702⟩⟩,
  ⟨⟨(1404849672554085741009 / 2321928094887362360), (702449672554085741009 / 1160964047443681180)⟩, .inr ⟨true, 302, 479, 702⟩⟩,
  ⟨⟨(702449672554085741009 / 1160964047443681180), (6051 / 10)⟩, .inr ⟨false, 302, 479, 702⟩⟩,
  ⟨⟨(6051 / 10), (6069 / 10)⟩, .inl ⟨0, 302⟩⟩,
  ⟨⟨(6069 / 10), (6071 / 10)⟩, .inl ⟨1, 480⟩⟩,
  ⟨⟨(6071 / 10), (6089 / 10)⟩, .inl ⟨0, 303⟩⟩,
  ⟨⟨(6089 / 10), (96512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 706⟩⟩,
  ⟨⟨(96512500000000000000 / 158496250072115617), (6091 / 10)⟩, .inl ⟨1, 482⟩⟩,
  ⟨⟨(6091 / 10), (6109 / 10)⟩, .inl ⟨0, 304⟩⟩,
  ⟨⟨(6109 / 10), (6111 / 10)⟩, .inl ⟨1, 483⟩⟩,
  ⟨⟨(6111 / 10), (6129 / 10)⟩, .inl ⟨0, 305⟩⟩,
  ⟨⟨(6129 / 10), (6131 / 10)⟩, .inl ⟨1, 485⟩⟩,
  ⟨⟨(6131 / 10), (6149 / 10)⟩, .inl ⟨0, 306⟩⟩,
  ⟨⟨(6149 / 10), (4874375000000000000 / 7924812503605781)⟩, .inl ⟨1, 486⟩⟩,
  ⟨⟨(4874375000000000000 / 7924812503605781), (6151 / 10)⟩, .inl ⟨2, 713⟩⟩,
  ⟨⟨(6151 / 10), (6169 / 10)⟩, .inl ⟨0, 307⟩⟩,
  ⟨⟨(6169 / 10), (6171 / 10)⟩, .inl ⟨1, 488⟩⟩,
  ⟨⟨(6171 / 10), (6189 / 10)⟩, .inl ⟨0, 308⟩⟩,
  ⟨⟨(6189 / 10), (2874241297925788546037 / 4643856189774724660)⟩, .inr ⟨false, 309, 490, 718⟩⟩,
  ⟨⟨(2874241297925788546037 / 4643856189774724660), (11497123893777365638111 / 18575424759098898640)⟩, .inr ⟨false, 309, 490, 718⟩⟩,
  ⟨⟨(11497123893777365638111 / 18575424759098898640), (5748641297925788546037 / 9287712379549449320)⟩, .inr ⟨true, 309, 490, 718⟩⟩,
  ⟨⟨(5748641297925788546037 / 9287712379549449320), (143720000000000000000 / 232192809488736233)⟩, .inr ⟨false, 309, 490, 718⟩⟩,
  ⟨⟨(143720000000000000000 / 232192809488736233), (98112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 718⟩⟩,
  ⟨⟨(98112500000000000000 / 158496250072115617), (6191 / 10)⟩, .inl ⟨1, 490⟩⟩,
  ⟨⟨(6191 / 10), (6209 / 10)⟩, .inl ⟨0, 309⟩⟩,
  ⟨⟨(6209 / 10), (6211 / 10)⟩, .inl ⟨1, 491⟩⟩,
  ⟨⟨(6211 / 10), (6229 / 10)⟩, .inl ⟨0, 310⟩⟩,
  ⟨⟨(6229 / 10), (6231 / 10)⟩, .inl ⟨1, 493⟩⟩,
  ⟨⟨(6231 / 10), (6249 / 10)⟩, .inl ⟨0, 311⟩⟩,
  ⟨⟨(6249 / 10), (6251 / 10)⟩, .inl ⟨1, 494⟩⟩,
  ⟨⟨(6251 / 10), (6269 / 10)⟩, .inl ⟨0, 312⟩⟩,
  ⟨⟨(6269 / 10), (6271 / 10)⟩, .inl ⟨1, 496⟩⟩,
  ⟨⟨(6271 / 10), (6289 / 10)⟩, .inl ⟨0, 313⟩⟩,
  ⟨⟨(6289 / 10), (4984375000000000000 / 7924812503605781)⟩, .inl ⟨1, 497⟩⟩,
  ⟨⟨(4984375000000000000 / 7924812503605781), (6291 / 10)⟩, .inl ⟨2, 729⟩⟩,
  ⟨⟨(6291 / 10), (6309 / 10)⟩, .inl ⟨0, 314⟩⟩,
  ⟨⟨(6309 / 10), (6311 / 10)⟩, .inl ⟨1, 499⟩⟩,
  ⟨⟨(6311 / 10), (6329 / 10)⟩, .inl ⟨0, 315⟩⟩,
  ⟨⟨(6329 / 10), (100312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 734⟩⟩,
  ⟨⟨(100312500000000000000 / 158496250072115617), (6331 / 10)⟩, .inl ⟨1, 501⟩⟩,
  ⟨⟨(6331 / 10), (6349 / 10)⟩, .inl ⟨0, 316⟩⟩,
  ⟨⟨(6349 / 10), (6351 / 10)⟩, .inl ⟨1, 502⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart5_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (6351 / 10) (7649 / 10) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(6351 / 10), (6369 / 10)⟩, .inl ⟨0, 317⟩⟩,
  ⟨⟨(6369 / 10), (6371 / 10)⟩, .inl ⟨1, 504⟩⟩,
  ⟨⟨(6371 / 10), (6389 / 10)⟩, .inl ⟨0, 318⟩⟩,
  ⟨⟨(6389 / 10), (5064375000000000000 / 7924812503605781)⟩, .inl ⟨1, 505⟩⟩,
  ⟨⟨(5064375000000000000 / 7924812503605781), (6391 / 10)⟩, .inl ⟨2, 741⟩⟩,
  ⟨⟨(6391 / 10), (6409 / 10)⟩, .inl ⟨0, 319⟩⟩,
  ⟨⟨(6409 / 10), (6411 / 10)⟩, .inl ⟨1, 507⟩⟩,
  ⟨⟨(6411 / 10), (6429 / 10)⟩, .inl ⟨0, 320⟩⟩,
  ⟨⟨(6429 / 10), (37320000000000000000 / 58048202372184059)⟩, .inl ⟨2, 745⟩⟩,
  ⟨⟨(37320000000000000000 / 58048202372184059), (5915458738473281369638750000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 321, 509, 746⟩⟩,
  ⟨⟨(5915458738473281369638750000000000000 / 9200422399418459591089667052349403), (5915648081364244641238125000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨true, 321, 509, 746⟩⟩,
  ⟨⟨(5915648081364244641238125000000000000 / 9200422399418459591089667052349403), (101912500000000000000 / 158496250072115617)⟩, .inr ⟨false, 321, 509, 746⟩⟩,
  ⟨⟨(101912500000000000000 / 158496250072115617), (6431 / 10)⟩, .inl ⟨1, 509⟩⟩,
  ⟨⟨(6431 / 10), (6449 / 10)⟩, .inl ⟨0, 321⟩⟩,
  ⟨⟨(6449 / 10), (6451 / 10)⟩, .inl ⟨1, 510⟩⟩,
  ⟨⟨(6451 / 10), (6469 / 10)⟩, .inl ⟨0, 322⟩⟩,
  ⟨⟨(6469 / 10), (6471 / 10)⟩, .inl ⟨1, 512⟩⟩,
  ⟨⟨(6471 / 10), (6489 / 10)⟩, .inl ⟨0, 323⟩⟩,
  ⟨⟨(6489 / 10), (6491 / 10)⟩, .inl ⟨1, 513⟩⟩,
  ⟨⟨(6491 / 10), (6509 / 10)⟩, .inl ⟨0, 324⟩⟩,
  ⟨⟨(6509 / 10), (6511 / 10)⟩, .inl ⟨1, 515⟩⟩,
  ⟨⟨(6511 / 10), (6529 / 10)⟩, .inl ⟨0, 325⟩⟩,
  ⟨⟨(6529 / 10), (5174375000000000000 / 7924812503605781)⟩, .inl ⟨1, 516⟩⟩,
  ⟨⟨(5174375000000000000 / 7924812503605781), (103512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 757⟩⟩,
  ⟨⟨(103512500000000000000 / 158496250072115617), (6531 / 10)⟩, .inl ⟨1, 517⟩⟩,
  ⟨⟨(6531 / 10), (6549 / 10)⟩, .inl ⟨0, 326⟩⟩,
  ⟨⟨(6549 / 10), (6551 / 10)⟩, .inl ⟨1, 518⟩⟩,
  ⟨⟨(6551 / 10), (6569 / 10)⟩, .inl ⟨0, 327⟩⟩,
  ⟨⟨(6569 / 10), (6571 / 10)⟩, .inl ⟨1, 520⟩⟩,
  ⟨⟨(6571 / 10), (6589 / 10)⟩, .inl ⟨0, 328⟩⟩,
  ⟨⟨(6589 / 10), (6591 / 10)⟩, .inl ⟨1, 521⟩⟩,
  ⟨⟨(6591 / 10), (6609 / 10)⟩, .inl ⟨0, 329⟩⟩,
  ⟨⟨(6609 / 10), (6611 / 10)⟩, .inl ⟨1, 523⟩⟩,
  ⟨⟨(6611 / 10), (6629 / 10)⟩, .inl ⟨0, 330⟩⟩,
  ⟨⟨(6629 / 10), (750625000000000000 / 1132116071943683)⟩, .inl ⟨1, 524⟩⟩,
  ⟨⟨(750625000000000000 / 1132116071943683), (6631 / 10)⟩, .inl ⟨2, 769⟩⟩,
  ⟨⟨(6631 / 10), (6649 / 10)⟩, .inl ⟨0, 331⟩⟩,
  ⟨⟨(6649 / 10), (6651 / 10)⟩, .inl ⟨1, 526⟩⟩,
  ⟨⟨(6651 / 10), (6669 / 10)⟩, .inl ⟨0, 332⟩⟩,
  ⟨⟨(6669 / 10), (105712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 773⟩⟩,
  ⟨⟨(105712500000000000000 / 158496250072115617), (6671 / 10)⟩, .inl ⟨1, 528⟩⟩,
  ⟨⟨(6671 / 10), (6689 / 10)⟩, .inl ⟨0, 333⟩⟩,
  ⟨⟨(6689 / 10), (6691 / 10)⟩, .inl ⟨1, 529⟩⟩,
  ⟨⟨(6691 / 10), (6709 / 10)⟩, .inl ⟨0, 334⟩⟩,
  ⟨⟨(6709 / 10), (6711 / 10)⟩, .inl ⟨1, 531⟩⟩,
  ⟨⟨(6711 / 10), (6729 / 10)⟩, .inl ⟨0, 335⟩⟩,
  ⟨⟨(6729 / 10), (6731 / 10)⟩, .inl ⟨1, 532⟩⟩,
  ⟨⟨(6731 / 10), (6749 / 10)⟩, .inl ⟨0, 336⟩⟩,
  ⟨⟨(6749 / 10), (6751 / 10)⟩, .inl ⟨1, 534⟩⟩,
  ⟨⟨(6751 / 10), (6769 / 10)⟩, .inl ⟨0, 337⟩⟩,
  ⟨⟨(6769 / 10), (5364375000000000000 / 7924812503605781)⟩, .inl ⟨1, 535⟩⟩,
  ⟨⟨(5364375000000000000 / 7924812503605781), (107312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 785⟩⟩,
  ⟨⟨(107312500000000000000 / 158496250072115617), (6771 / 10)⟩, .inl ⟨1, 536⟩⟩,
  ⟨⟨(6771 / 10), (6789 / 10)⟩, .inl ⟨0, 338⟩⟩,
  ⟨⟨(6789 / 10), (6791 / 10)⟩, .inl ⟨1, 537⟩⟩,
  ⟨⟨(6791 / 10), (6809 / 10)⟩, .inl ⟨0, 339⟩⟩,
  ⟨⟨(6809 / 10), (6811 / 10)⟩, .inl ⟨1, 539⟩⟩,
  ⟨⟨(6811 / 10), (6829 / 10)⟩, .inl ⟨0, 340⟩⟩,
  ⟨⟨(6829 / 10), (6831 / 10)⟩, .inl ⟨1, 540⟩⟩,
  ⟨⟨(6831 / 10), (6849 / 10)⟩, .inl ⟨0, 341⟩⟩,
  ⟨⟨(6849 / 10), (6851 / 10)⟩, .inl ⟨1, 542⟩⟩,
  ⟨⟨(6851 / 10), (6869 / 10)⟩, .inl ⟨0, 342⟩⟩,
  ⟨⟨(6869 / 10), (5444375000000000000 / 7924812503605781)⟩, .inl ⟨1, 543⟩⟩,
  ⟨⟨(5444375000000000000 / 7924812503605781), (159520000000000000000 / 232192809488736233)⟩, .inr ⟨true, 343, 544, 797⟩⟩,
  ⟨⟨(159520000000000000000 / 232192809488736233), (6871 / 10)⟩, .inl ⟨2, 797⟩⟩,
  ⟨⟨(6871 / 10), (6889 / 10)⟩, .inl ⟨0, 343⟩⟩,
  ⟨⟨(6889 / 10), (6891 / 10)⟩, .inl ⟨1, 545⟩⟩,
  ⟨⟨(6891 / 10), (6909 / 10)⟩, .inl ⟨0, 344⟩⟩,
  ⟨⟨(6909 / 10), (109512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 801⟩⟩,
  ⟨⟨(109512500000000000000 / 158496250072115617), (6911 / 10)⟩, .inl ⟨1, 547⟩⟩,
  ⟨⟨(6911 / 10), (6929 / 10)⟩, .inl ⟨0, 345⟩⟩,
  ⟨⟨(6929 / 10), (6931 / 10)⟩, .inl ⟨1, 548⟩⟩,
  ⟨⟨(6931 / 10), (6949 / 10)⟩, .inl ⟨0, 346⟩⟩,
  ⟨⟨(6949 / 10), (6951 / 10)⟩, .inl ⟨1, 550⟩⟩,
  ⟨⟨(6951 / 10), (6969 / 10)⟩, .inl ⟨0, 347⟩⟩,
  ⟨⟨(6969 / 10), (5524375000000000000 / 7924812503605781)⟩, .inl ⟨1, 551⟩⟩,
  ⟨⟨(5524375000000000000 / 7924812503605781), (6971 / 10)⟩, .inl ⟨2, 808⟩⟩,
  ⟨⟨(6971 / 10), (6989 / 10)⟩, .inl ⟨0, 348⟩⟩,
  ⟨⟨(6989 / 10), (6991 / 10)⟩, .inl ⟨1, 553⟩⟩,
  ⟨⟨(6991 / 10), (7009 / 10)⟩, .inl ⟨0, 349⟩⟩,
  ⟨⟨(7009 / 10), (111112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 813⟩⟩,
  ⟨⟨(111112500000000000000 / 158496250072115617), (7011 / 10)⟩, .inl ⟨1, 555⟩⟩,
  ⟨⟨(7011 / 10), (7029 / 10)⟩, .inl ⟨0, 350⟩⟩,
  ⟨⟨(7029 / 10), (7031 / 10)⟩, .inl ⟨1, 556⟩⟩,
  ⟨⟨(7031 / 10), (7049 / 10)⟩, .inl ⟨0, 351⟩⟩,
  ⟨⟨(7049 / 10), (7051 / 10)⟩, .inl ⟨1, 558⟩⟩,
  ⟨⟨(7051 / 10), (7069 / 10)⟩, .inl ⟨0, 352⟩⟩,
  ⟨⟨(7069 / 10), (7071 / 10)⟩, .inl ⟨1, 559⟩⟩,
  ⟨⟨(7071 / 10), (7089 / 10)⟩, .inl ⟨0, 353⟩⟩,
  ⟨⟨(7089 / 10), (7091 / 10)⟩, .inl ⟨1, 561⟩⟩,
  ⟨⟨(7091 / 10), (7109 / 10)⟩, .inl ⟨0, 354⟩⟩,
  ⟨⟨(7109 / 10), (5634375000000000000 / 7924812503605781)⟩, .inl ⟨1, 562⟩⟩,
  ⟨⟨(5634375000000000000 / 7924812503605781), (225384591713140708691 / 316992500144231240)⟩, .inr ⟨false, 355, 563, 825⟩⟩,
  ⟨⟨(225384591713140708691 / 316992500144231240), (112697091713140708691 / 158496250072115620)⟩, .inr ⟨true, 355, 563, 825⟩⟩,
  ⟨⟨(112697091713140708691 / 158496250072115620), (7111 / 10)⟩, .inr ⟨false, 355, 563, 825⟩⟩,
  ⟨⟨(7111 / 10), (7129 / 10)⟩, .inl ⟨0, 355⟩⟩,
  ⟨⟨(7129 / 10), (7131 / 10)⟩, .inl ⟨1, 564⟩⟩,
  ⟨⟨(7131 / 10), (7149 / 10)⟩, .inl ⟨0, 356⟩⟩,
  ⟨⟨(7149 / 10), (113312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 829⟩⟩,
  ⟨⟨(113312500000000000000 / 158496250072115617), (7151 / 10)⟩, .inl ⟨1, 566⟩⟩,
  ⟨⟨(7151 / 10), (7169 / 10)⟩, .inl ⟨0, 357⟩⟩,
  ⟨⟨(7169 / 10), (7171 / 10)⟩, .inl ⟨1, 567⟩⟩,
  ⟨⟨(7171 / 10), (7189 / 10)⟩, .inl ⟨0, 358⟩⟩,
  ⟨⟨(7189 / 10), (7191 / 10)⟩, .inl ⟨1, 569⟩⟩,
  ⟨⟨(7191 / 10), (7209 / 10)⟩, .inl ⟨0, 359⟩⟩,
  ⟨⟨(7209 / 10), (5714375000000000000 / 7924812503605781)⟩, .inl ⟨1, 570⟩⟩,
  ⟨⟨(5714375000000000000 / 7924812503605781), (7211 / 10)⟩, .inl ⟨2, 836⟩⟩,
  ⟨⟨(7211 / 10), (7229 / 10)⟩, .inl ⟨0, 360⟩⟩,
  ⟨⟨(7229 / 10), (7231 / 10)⟩, .inl ⟨1, 572⟩⟩,
  ⟨⟨(7231 / 10), (7249 / 10)⟩, .inl ⟨0, 361⟩⟩,
  ⟨⟨(7249 / 10), (168320000000000000000 / 232192809488736233)⟩, .inr ⟨false, 362, 574, 841⟩⟩,
  ⟨⟨(168320000000000000000 / 232192809488736233), (114912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 841⟩⟩,
  ⟨⟨(114912500000000000000 / 158496250072115617), (7251 / 10)⟩, .inl ⟨1, 574⟩⟩,
  ⟨⟨(7251 / 10), (7269 / 10)⟩, .inl ⟨0, 362⟩⟩,
  ⟨⟨(7269 / 10), (7271 / 10)⟩, .inl ⟨1, 575⟩⟩,
  ⟨⟨(7271 / 10), (7289 / 10)⟩, .inl ⟨0, 363⟩⟩,
  ⟨⟨(7289 / 10), (7291 / 10)⟩, .inl ⟨1, 577⟩⟩,
  ⟨⟨(7291 / 10), (7309 / 10)⟩, .inl ⟨0, 364⟩⟩,
  ⟨⟨(7309 / 10), (7311 / 10)⟩, .inl ⟨1, 578⟩⟩,
  ⟨⟨(7311 / 10), (7329 / 10)⟩, .inl ⟨0, 365⟩⟩,
  ⟨⟨(7329 / 10), (7331 / 10)⟩, .inl ⟨1, 580⟩⟩,
  ⟨⟨(7331 / 10), (7349 / 10)⟩, .inl ⟨0, 366⟩⟩,
  ⟨⟨(7349 / 10), (5824375000000000000 / 7924812503605781)⟩, .inl ⟨1, 581⟩⟩,
  ⟨⟨(5824375000000000000 / 7924812503605781), (42670000000000000000 / 58048202372184059)⟩, .inl ⟨2, 852⟩⟩,
  ⟨⟨(42670000000000000000 / 58048202372184059), (7351 / 10)⟩, .inr ⟨false, 367, 582, 853⟩⟩,
  ⟨⟨(7351 / 10), (7369 / 10)⟩, .inl ⟨0, 367⟩⟩,
  ⟨⟨(7369 / 10), (7371 / 10)⟩, .inl ⟨1, 583⟩⟩,
  ⟨⟨(7371 / 10), (7389 / 10)⟩, .inl ⟨0, 368⟩⟩,
  ⟨⟨(7389 / 10), (7391 / 10)⟩, .inl ⟨1, 585⟩⟩,
  ⟨⟨(7391 / 10), (7409 / 10)⟩, .inl ⟨0, 369⟩⟩,
  ⟨⟨(7409 / 10), (7411 / 10)⟩, .inl ⟨1, 586⟩⟩,
  ⟨⟨(7411 / 10), (7429 / 10)⟩, .inl ⟨0, 370⟩⟩,
  ⟨⟨(7429 / 10), (7431 / 10)⟩, .inl ⟨1, 588⟩⟩,
  ⟨⟨(7431 / 10), (7449 / 10)⟩, .inl ⟨0, 371⟩⟩,
  ⟨⟨(7449 / 10), (5904375000000000000 / 7924812503605781)⟩, .inl ⟨1, 589⟩⟩,
  ⟨⟨(5904375000000000000 / 7924812503605781), (7451 / 10)⟩, .inl ⟨2, 864⟩⟩,
  ⟨⟨(7451 / 10), (7469 / 10)⟩, .inl ⟨0, 372⟩⟩,
  ⟨⟨(7469 / 10), (7471 / 10)⟩, .inl ⟨1, 591⟩⟩,
  ⟨⟨(7471 / 10), (7489 / 10)⟩, .inl ⟨0, 373⟩⟩,
  ⟨⟨(7489 / 10), (2374103416790073855713 / 3169925001442312340)⟩, .inr ⟨false, 374, 593, 869⟩⟩,
  ⟨⟨(2374103416790073855713 / 3169925001442312340), (4748353416790073855713 / 6339850002884624680)⟩, .inr ⟨true, 374, 593, 869⟩⟩,
  ⟨⟨(4748353416790073855713 / 6339850002884624680), (118712500000000000000 / 158496250072115617)⟩, .inr ⟨false, 374, 593, 869⟩⟩,
  ⟨⟨(118712500000000000000 / 158496250072115617), (7491 / 10)⟩, .inl ⟨1, 593⟩⟩,
  ⟨⟨(7491 / 10), (7509 / 10)⟩, .inl ⟨0, 374⟩⟩,
  ⟨⟨(7509 / 10), (7511 / 10)⟩, .inl ⟨1, 594⟩⟩,
  ⟨⟨(7511 / 10), (7529 / 10)⟩, .inl ⟨0, 375⟩⟩,
  ⟨⟨(7529 / 10), (7531 / 10)⟩, .inl ⟨1, 596⟩⟩,
  ⟨⟨(7531 / 10), (7549 / 10)⟩, .inl ⟨0, 376⟩⟩,
  ⟨⟨(7549 / 10), (7551 / 10)⟩, .inl ⟨1, 597⟩⟩,
  ⟨⟨(7551 / 10), (7569 / 10)⟩, .inl ⟨0, 377⟩⟩,
  ⟨⟨(7569 / 10), (7571 / 10)⟩, .inl ⟨1, 599⟩⟩,
  ⟨⟨(7571 / 10), (7589 / 10)⟩, .inl ⟨0, 378⟩⟩,
  ⟨⟨(7589 / 10), (6014375000000000000 / 7924812503605781)⟩, .inl ⟨1, 600⟩⟩,
  ⟨⟨(6014375000000000000 / 7924812503605781), (120312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 880⟩⟩,
  ⟨⟨(120312500000000000000 / 158496250072115617), (7591 / 10)⟩, .inl ⟨1, 601⟩⟩,
  ⟨⟨(7591 / 10), (7609 / 10)⟩, .inl ⟨0, 379⟩⟩,
  ⟨⟨(7609 / 10), (7611 / 10)⟩, .inl ⟨1, 602⟩⟩,
  ⟨⟨(7611 / 10), (7629 / 10)⟩, .inl ⟨0, 380⟩⟩,
  ⟨⟨(7629 / 10), (7631 / 10)⟩, .inl ⟨1, 604⟩⟩,
  ⟨⟨(7631 / 10), (7649 / 10)⟩, .inl ⟨0, 381⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart6_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (7649 / 10) (8911 / 10) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(7649 / 10), (7651 / 10)⟩, .inl ⟨1, 605⟩⟩,
  ⟨⟨(7651 / 10), (7669 / 10)⟩, .inl ⟨0, 382⟩⟩,
  ⟨⟨(7669 / 10), (7671 / 10)⟩, .inl ⟨1, 607⟩⟩,
  ⟨⟨(7671 / 10), (7689 / 10)⟩, .inl ⟨0, 383⟩⟩,
  ⟨⟨(7689 / 10), (870625000000000000 / 1132116071943683)⟩, .inl ⟨1, 608⟩⟩,
  ⟨⟨(870625000000000000 / 1132116071943683), (7691 / 10)⟩, .inl ⟨2, 892⟩⟩,
  ⟨⟨(7691 / 10), (7709 / 10)⟩, .inl ⟨0, 384⟩⟩,
  ⟨⟨(7709 / 10), (7711 / 10)⟩, .inl ⟨1, 610⟩⟩,
  ⟨⟨(7711 / 10), (7729 / 10)⟩, .inl ⟨0, 385⟩⟩,
  ⟨⟨(7729 / 10), (122512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 896⟩⟩,
  ⟨⟨(122512500000000000000 / 158496250072115617), (7731 / 10)⟩, .inl ⟨1, 612⟩⟩,
  ⟨⟨(7731 / 10), (7749 / 10)⟩, .inl ⟨0, 386⟩⟩,
  ⟨⟨(7749 / 10), (7751 / 10)⟩, .inl ⟨1, 613⟩⟩,
  ⟨⟨(7751 / 10), (7769 / 10)⟩, .inl ⟨0, 387⟩⟩,
  ⟨⟨(7769 / 10), (7771 / 10)⟩, .inl ⟨1, 615⟩⟩,
  ⟨⟨(7771 / 10), (7789 / 10)⟩, .inl ⟨0, 388⟩⟩,
  ⟨⟨(7789 / 10), (7791 / 10)⟩, .inl ⟨1, 616⟩⟩,
  ⟨⟨(7791 / 10), (7809 / 10)⟩, .inl ⟨0, 389⟩⟩,
  ⟨⟨(7809 / 10), (7811 / 10)⟩, .inl ⟨1, 618⟩⟩,
  ⟨⟨(7811 / 10), (7829 / 10)⟩, .inl ⟨0, 390⟩⟩,
  ⟨⟨(7829 / 10), (6204375000000000000 / 7924812503605781)⟩, .inl ⟨1, 619⟩⟩,
  ⟨⟨(6204375000000000000 / 7924812503605781), (124112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 908⟩⟩,
  ⟨⟨(124112500000000000000 / 158496250072115617), (7831 / 10)⟩, .inl ⟨1, 620⟩⟩,
  ⟨⟨(7831 / 10), (7849 / 10)⟩, .inl ⟨0, 391⟩⟩,
  ⟨⟨(7849 / 10), (7851 / 10)⟩, .inl ⟨1, 621⟩⟩,
  ⟨⟨(7851 / 10), (7869 / 10)⟩, .inl ⟨0, 392⟩⟩,
  ⟨⟨(7869 / 10), (7871 / 10)⟩, .inl ⟨1, 623⟩⟩,
  ⟨⟨(7871 / 10), (7889 / 10)⟩, .inl ⟨0, 393⟩⟩,
  ⟨⟨(7889 / 10), (7891 / 10)⟩, .inl ⟨1, 624⟩⟩,
  ⟨⟨(7891 / 10), (7909 / 10)⟩, .inl ⟨0, 394⟩⟩,
  ⟨⟨(7909 / 10), (7911 / 10)⟩, .inl ⟨1, 626⟩⟩,
  ⟨⟨(7911 / 10), (7929 / 10)⟩, .inl ⟨0, 395⟩⟩,
  ⟨⟨(7929 / 10), (6284375000000000000 / 7924812503605781)⟩, .inl ⟨1, 627⟩⟩,
  ⟨⟨(6284375000000000000 / 7924812503605781), (7931 / 10)⟩, .inl ⟨2, 920⟩⟩,
  ⟨⟨(7931 / 10), (7949 / 10)⟩, .inl ⟨0, 396⟩⟩,
  ⟨⟨(7949 / 10), (7951 / 10)⟩, .inl ⟨1, 629⟩⟩,
  ⟨⟨(7951 / 10), (7969 / 10)⟩, .inl ⟨0, 397⟩⟩,
  ⟨⟨(7969 / 10), (126312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 924⟩⟩,
  ⟨⟨(126312500000000000000 / 158496250072115617), (7971 / 10)⟩, .inl ⟨1, 631⟩⟩,
  ⟨⟨(7971 / 10), (7989 / 10)⟩, .inl ⟨0, 398⟩⟩,
  ⟨⟨(7989 / 10), (7991 / 10)⟩, .inl ⟨1, 632⟩⟩,
  ⟨⟨(7991 / 10), (8009 / 10)⟩, .inl ⟨0, 399⟩⟩,
  ⟨⟨(8009 / 10), (8011 / 10)⟩, .inl ⟨1, 634⟩⟩,
  ⟨⟨(8011 / 10), (8029 / 10)⟩, .inl ⟨0, 400⟩⟩,
  ⟨⟨(8029 / 10), (6364375000000000000 / 7924812503605781)⟩, .inl ⟨1, 635⟩⟩,
  ⟨⟨(6364375000000000000 / 7924812503605781), (8031 / 10)⟩, .inl ⟨2, 931⟩⟩,
  ⟨⟨(8031 / 10), (8049 / 10)⟩, .inl ⟨0, 401⟩⟩,
  ⟨⟨(8049 / 10), (8051 / 10)⟩, .inl ⟨1, 637⟩⟩,
  ⟨⟨(8051 / 10), (8069 / 10)⟩, .inl ⟨0, 402⟩⟩,
  ⟨⟨(8069 / 10), (127912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 936⟩⟩,
  ⟨⟨(127912500000000000000 / 158496250072115617), (8071 / 10)⟩, .inl ⟨1, 639⟩⟩,
  ⟨⟨(8071 / 10), (8089 / 10)⟩, .inl ⟨0, 403⟩⟩,
  ⟨⟨(8089 / 10), (8091 / 10)⟩, .inl ⟨1, 640⟩⟩,
  ⟨⟨(8091 / 10), (8109 / 10)⟩, .inl ⟨0, 404⟩⟩,
  ⟨⟨(8109 / 10), (8111 / 10)⟩, .inl ⟨1, 642⟩⟩,
  ⟨⟨(8111 / 10), (8129 / 10)⟩, .inl ⟨0, 405⟩⟩,
  ⟨⟨(8129 / 10), (8131 / 10)⟩, .inl ⟨1, 643⟩⟩,
  ⟨⟨(8131 / 10), (8149 / 10)⟩, .inl ⟨0, 406⟩⟩,
  ⟨⟨(8149 / 10), (8151 / 10)⟩, .inl ⟨1, 645⟩⟩,
  ⟨⟨(8151 / 10), (8169 / 10)⟩, .inl ⟨0, 407⟩⟩,
  ⟨⟨(8169 / 10), (6474375000000000000 / 7924812503605781)⟩, .inl ⟨1, 646⟩⟩,
  ⟨⟨(6474375000000000000 / 7924812503605781), (1503399374558862709924687500000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨true, 408, 647, 948⟩⟩,
  ⟨⟨(1503399374558862709924687500000000000 / 1840084479883691929272417322962973), (189720000000000000000 / 232192809488736233)⟩, .inr ⟨false, 408, 647, 948⟩⟩,
  ⟨⟨(189720000000000000000 / 232192809488736233), (8171 / 10)⟩, .inl ⟨2, 948⟩⟩,
  ⟨⟨(8171 / 10), (8189 / 10)⟩, .inl ⟨0, 408⟩⟩,
  ⟨⟨(8189 / 10), (8191 / 10)⟩, .inl ⟨1, 648⟩⟩,
  ⟨⟨(8191 / 10), (8209 / 10)⟩, .inl ⟨0, 409⟩⟩,
  ⟨⟨(8209 / 10), (130112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 952⟩⟩,
  ⟨⟨(130112500000000000000 / 158496250072115617), (8211 / 10)⟩, .inl ⟨1, 650⟩⟩,
  ⟨⟨(8211 / 10), (8229 / 10)⟩, .inl ⟨0, 410⟩⟩,
  ⟨⟨(8229 / 10), (8231 / 10)⟩, .inl ⟨1, 651⟩⟩,
  ⟨⟨(8231 / 10), (8249 / 10)⟩, .inl ⟨0, 411⟩⟩,
  ⟨⟨(8249 / 10), (8251 / 10)⟩, .inl ⟨1, 653⟩⟩,
  ⟨⟨(8251 / 10), (8269 / 10)⟩, .inl ⟨0, 412⟩⟩,
  ⟨⟨(8269 / 10), (6554375000000000000 / 7924812503605781)⟩, .inl ⟨1, 654⟩⟩,
  ⟨⟨(6554375000000000000 / 7924812503605781), (8271 / 10)⟩, .inl ⟨2, 959⟩⟩,
  ⟨⟨(8271 / 10), (8289 / 10)⟩, .inl ⟨0, 413⟩⟩,
  ⟨⟨(8289 / 10), (8291 / 10)⟩, .inl ⟨1, 656⟩⟩,
  ⟨⟨(8291 / 10), (8309 / 10)⟩, .inl ⟨0, 414⟩⟩,
  ⟨⟨(8309 / 10), (131712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 964⟩⟩,
  ⟨⟨(131712500000000000000 / 158496250072115617), (8311 / 10)⟩, .inl ⟨1, 658⟩⟩,
  ⟨⟨(8311 / 10), (8329 / 10)⟩, .inl ⟨0, 415⟩⟩,
  ⟨⟨(8329 / 10), (8331 / 10)⟩, .inl ⟨1, 659⟩⟩,
  ⟨⟨(8331 / 10), (8349 / 10)⟩, .inl ⟨0, 416⟩⟩,
  ⟨⟨(8349 / 10), (8351 / 10)⟩, .inl ⟨1, 661⟩⟩,
  ⟨⟨(8351 / 10), (8369 / 10)⟩, .inl ⟨0, 417⟩⟩,
  ⟨⟨(8369 / 10), (8371 / 10)⟩, .inl ⟨1, 662⟩⟩,
  ⟨⟨(8371 / 10), (8389 / 10)⟩, .inl ⟨0, 418⟩⟩,
  ⟨⟨(8389 / 10), (8391 / 10)⟩, .inl ⟨1, 664⟩⟩,
  ⟨⟨(8391 / 10), (8409 / 10)⟩, .inl ⟨0, 419⟩⟩,
  ⟨⟨(8409 / 10), (6664375000000000000 / 7924812503605781)⟩, .inl ⟨1, 665⟩⟩,
  ⟨⟨(6664375000000000000 / 7924812503605781), (48820000000000000000 / 58048202372184059)⟩, .inl ⟨2, 975⟩⟩,
  ⟨⟨(48820000000000000000 / 58048202372184059), (1952843430152440120249 / 2321928094887362360)⟩, .inr ⟨false, 420, 666, 976⟩⟩,
  ⟨⟨(1952843430152440120249 / 2321928094887362360), (3905730290457320360747 / 4643856189774724720)⟩, .inr ⟨true, 420, 666, 976⟩⟩,
  ⟨⟨(3905730290457320360747 / 4643856189774724720), (976443430152440120249 / 1160964047443681180)⟩, .inr ⟨false, 420, 666, 976⟩⟩,
  ⟨⟨(976443430152440120249 / 1160964047443681180), (8411 / 10)⟩, .inr ⟨false, 420, 666, 976⟩⟩,
  ⟨⟨(8411 / 10), (8429 / 10)⟩, .inl ⟨0, 420⟩⟩,
  ⟨⟨(8429 / 10), (8431 / 10)⟩, .inl ⟨1, 667⟩⟩,
  ⟨⟨(8431 / 10), (8449 / 10)⟩, .inl ⟨0, 421⟩⟩,
  ⟨⟨(8449 / 10), (8451 / 10)⟩, .inl ⟨1, 669⟩⟩,
  ⟨⟨(8451 / 10), (8469 / 10)⟩, .inl ⟨0, 422⟩⟩,
  ⟨⟨(8469 / 10), (8471 / 10)⟩, .inl ⟨1, 670⟩⟩,
  ⟨⟨(8471 / 10), (8489 / 10)⟩, .inl ⟨0, 423⟩⟩,
  ⟨⟨(8489 / 10), (8491 / 10)⟩, .inl ⟨1, 672⟩⟩,
  ⟨⟨(8491 / 10), (8509 / 10)⟩, .inl ⟨0, 424⟩⟩,
  ⟨⟨(8509 / 10), (6744375000000000000 / 7924812503605781)⟩, .inl ⟨1, 673⟩⟩,
  ⟨⟨(6744375000000000000 / 7924812503605781), (8511 / 10)⟩, .inl ⟨2, 987⟩⟩,
  ⟨⟨(8511 / 10), (8529 / 10)⟩, .inl ⟨0, 425⟩⟩,
  ⟨⟨(8529 / 10), (8531 / 10)⟩, .inl ⟨1, 675⟩⟩,
  ⟨⟨(8531 / 10), (8549 / 10)⟩, .inl ⟨0, 426⟩⟩,
  ⟨⟨(8549 / 10), (7940248984957618167751 / 9287712379549449320)⟩, .inr ⟨false, 427, 677, 992⟩⟩,
  ⟨⟨(7940248984957618167751 / 9287712379549449320), (3970216328319206055917 / 4643856189774724660)⟩, .inr ⟨true, 427, 677, 992⟩⟩,
  ⟨⟨(3970216328319206055917 / 4643856189774724660), (198520000000000000000 / 232192809488736233)⟩, .inr ⟨false, 427, 677, 992⟩⟩,
  ⟨⟨(198520000000000000000 / 232192809488736233), (135512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 992⟩⟩,
  ⟨⟨(135512500000000000000 / 158496250072115617), (8551 / 10)⟩, .inl ⟨1, 677⟩⟩,
  ⟨⟨(8551 / 10), (8569 / 10)⟩, .inl ⟨0, 427⟩⟩,
  ⟨⟨(8569 / 10), (8571 / 10)⟩, .inl ⟨1, 678⟩⟩,
  ⟨⟨(8571 / 10), (8589 / 10)⟩, .inl ⟨0, 428⟩⟩,
  ⟨⟨(8589 / 10), (8591 / 10)⟩, .inl ⟨1, 680⟩⟩,
  ⟨⟨(8591 / 10), (8609 / 10)⟩, .inl ⟨0, 429⟩⟩,
  ⟨⟨(8609 / 10), (8611 / 10)⟩, .inl ⟨1, 681⟩⟩,
  ⟨⟨(8611 / 10), (8629 / 10)⟩, .inl ⟨0, 430⟩⟩,
  ⟨⟨(8629 / 10), (8631 / 10)⟩, .inl ⟨1, 683⟩⟩,
  ⟨⟨(8631 / 10), (8649 / 10)⟩, .inl ⟨0, 431⟩⟩,
  ⟨⟨(8649 / 10), (6854375000000000000 / 7924812503605781)⟩, .inl ⟨1, 684⟩⟩,
  ⟨⟨(6854375000000000000 / 7924812503605781), (137112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1003⟩⟩,
  ⟨⟨(137112500000000000000 / 158496250072115617), (8651 / 10)⟩, .inl ⟨1, 685⟩⟩,
  ⟨⟨(8651 / 10), (8669 / 10)⟩, .inl ⟨0, 432⟩⟩,
  ⟨⟨(8669 / 10), (8671 / 10)⟩, .inl ⟨1, 686⟩⟩,
  ⟨⟨(8671 / 10), (8689 / 10)⟩, .inl ⟨0, 433⟩⟩,
  ⟨⟨(8689 / 10), (8691 / 10)⟩, .inl ⟨1, 688⟩⟩,
  ⟨⟨(8691 / 10), (8709 / 10)⟩, .inl ⟨0, 434⟩⟩,
  ⟨⟨(8709 / 10), (8711 / 10)⟩, .inl ⟨1, 689⟩⟩,
  ⟨⟨(8711 / 10), (8729 / 10)⟩, .inl ⟨0, 435⟩⟩,
  ⟨⟨(8729 / 10), (8731 / 10)⟩, .inl ⟨1, 691⟩⟩,
  ⟨⟨(8731 / 10), (8749 / 10)⟩, .inl ⟨0, 436⟩⟩,
  ⟨⟨(8749 / 10), (990625000000000000 / 1132116071943683)⟩, .inl ⟨1, 692⟩⟩,
  ⟨⟨(990625000000000000 / 1132116071943683), (8751 / 10)⟩, .inl ⟨2, 1015⟩⟩,
  ⟨⟨(8751 / 10), (8769 / 10)⟩, .inl ⟨0, 437⟩⟩,
  ⟨⟨(8769 / 10), (8771 / 10)⟩, .inl ⟨1, 694⟩⟩,
  ⟨⟨(8771 / 10), (8789 / 10)⟩, .inl ⟨0, 438⟩⟩,
  ⟨⟨(8789 / 10), (51020000000000000000 / 58048202372184059)⟩, .inl ⟨2, 1019⟩⟩,
  ⟨⟨(51020000000000000000 / 58048202372184059), (8086659435827115249388750000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 439, 696, 1020⟩⟩,
  ⟨⟨(8086659435827115249388750000000000000 / 9200422399418459591089667052349403), (8086749814401003484413125000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 439, 696, 1020⟩⟩,
  ⟨⟨(8086749814401003484413125000000000000 / 9200422399418459591089667052349403), (139312500000000000000 / 158496250072115617)⟩, .inr ⟨true, 439, 696, 1020⟩⟩,
  ⟨⟨(139312500000000000000 / 158496250072115617), (8791 / 10)⟩, .inl ⟨1, 696⟩⟩,
  ⟨⟨(8791 / 10), (8809 / 10)⟩, .inl ⟨0, 439⟩⟩,
  ⟨⟨(8809 / 10), (8811 / 10)⟩, .inl ⟨1, 697⟩⟩,
  ⟨⟨(8811 / 10), (8829 / 10)⟩, .inl ⟨0, 440⟩⟩,
  ⟨⟨(8829 / 10), (8831 / 10)⟩, .inl ⟨1, 699⟩⟩,
  ⟨⟨(8831 / 10), (8849 / 10)⟩, .inl ⟨0, 441⟩⟩,
  ⟨⟨(8849 / 10), (8851 / 10)⟩, .inl ⟨1, 700⟩⟩,
  ⟨⟨(8851 / 10), (8869 / 10)⟩, .inl ⟨0, 442⟩⟩,
  ⟨⟨(8869 / 10), (8871 / 10)⟩, .inl ⟨1, 702⟩⟩,
  ⟨⟨(8871 / 10), (8889 / 10)⟩, .inl ⟨0, 443⟩⟩,
  ⟨⟨(8889 / 10), (7044375000000000000 / 7924812503605781)⟩, .inl ⟨1, 703⟩⟩,
  ⟨⟨(7044375000000000000 / 7924812503605781), (140912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1031⟩⟩,
  ⟨⟨(140912500000000000000 / 158496250072115617), (8891 / 10)⟩, .inl ⟨1, 704⟩⟩,
  ⟨⟨(8891 / 10), (8909 / 10)⟩, .inl ⟨0, 444⟩⟩,
  ⟨⟨(8909 / 10), (8911 / 10)⟩, .inl ⟨1, 705⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart7_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (8911 / 10) (10191 / 10) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(8911 / 10), (8929 / 10)⟩, .inl ⟨0, 445⟩⟩,
  ⟨⟨(8929 / 10), (8931 / 10)⟩, .inl ⟨1, 707⟩⟩,
  ⟨⟨(8931 / 10), (8949 / 10)⟩, .inl ⟨0, 446⟩⟩,
  ⟨⟨(8949 / 10), (8951 / 10)⟩, .inl ⟨1, 708⟩⟩,
  ⟨⟨(8951 / 10), (8969 / 10)⟩, .inl ⟨0, 447⟩⟩,
  ⟨⟨(8969 / 10), (8971 / 10)⟩, .inl ⟨1, 710⟩⟩,
  ⟨⟨(8971 / 10), (8989 / 10)⟩, .inl ⟨0, 448⟩⟩,
  ⟨⟨(8989 / 10), (7124375000000000000 / 7924812503605781)⟩, .inl ⟨1, 711⟩⟩,
  ⟨⟨(7124375000000000000 / 7924812503605781), (8991 / 10)⟩, .inl ⟨2, 1043⟩⟩,
  ⟨⟨(8991 / 10), (9009 / 10)⟩, .inl ⟨0, 449⟩⟩,
  ⟨⟨(9009 / 10), (9011 / 10)⟩, .inl ⟨1, 713⟩⟩,
  ⟨⟨(9011 / 10), (9029 / 10)⟩, .inl ⟨0, 450⟩⟩,
  ⟨⟨(9029 / 10), (143112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1047⟩⟩,
  ⟨⟨(143112500000000000000 / 158496250072115617), (9031 / 10)⟩, .inl ⟨1, 715⟩⟩,
  ⟨⟨(9031 / 10), (9049 / 10)⟩, .inl ⟨0, 451⟩⟩,
  ⟨⟨(9049 / 10), (9051 / 10)⟩, .inl ⟨1, 716⟩⟩,
  ⟨⟨(9051 / 10), (9069 / 10)⟩, .inl ⟨0, 452⟩⟩,
  ⟨⟨(9069 / 10), (9071 / 10)⟩, .inl ⟨1, 718⟩⟩,
  ⟨⟨(9071 / 10), (9089 / 10)⟩, .inl ⟨0, 453⟩⟩,
  ⟨⟨(9089 / 10), (7204375000000000000 / 7924812503605781)⟩, .inl ⟨1, 719⟩⟩,
  ⟨⟨(7204375000000000000 / 7924812503605781), (9091 / 10)⟩, .inr ⟨false, 454, 720, 1055⟩⟩,
  ⟨⟨(9091 / 10), (9109 / 10)⟩, .inl ⟨0, 454⟩⟩,
  ⟨⟨(9109 / 10), (9111 / 10)⟩, .inl ⟨1, 721⟩⟩,
  ⟨⟨(9111 / 10), (9129 / 10)⟩, .inl ⟨0, 455⟩⟩,
  ⟨⟨(9129 / 10), (144712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1059⟩⟩,
  ⟨⟨(144712500000000000000 / 158496250072115617), (9131 / 10)⟩, .inl ⟨1, 723⟩⟩,
  ⟨⟨(9131 / 10), (9149 / 10)⟩, .inl ⟨0, 456⟩⟩,
  ⟨⟨(9149 / 10), (9151 / 10)⟩, .inl ⟨1, 724⟩⟩,
  ⟨⟨(9151 / 10), (9169 / 10)⟩, .inl ⟨0, 457⟩⟩,
  ⟨⟨(9169 / 10), (9171 / 10)⟩, .inl ⟨1, 726⟩⟩,
  ⟨⟨(9171 / 10), (9189 / 10)⟩, .inl ⟨0, 458⟩⟩,
  ⟨⟨(9189 / 10), (9191 / 10)⟩, .inl ⟨1, 727⟩⟩,
  ⟨⟨(9191 / 10), (9209 / 10)⟩, .inl ⟨0, 459⟩⟩,
  ⟨⟨(9209 / 10), (9211 / 10)⟩, .inl ⟨1, 729⟩⟩,
  ⟨⟨(9211 / 10), (9229 / 10)⟩, .inl ⟨0, 460⟩⟩,
  ⟨⟨(9229 / 10), (7314375000000000000 / 7924812503605781)⟩, .inl ⟨1, 730⟩⟩,
  ⟨⟨(7314375000000000000 / 7924812503605781), (1698395548338483034084687500000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨false, 461, 731, 1071⟩⟩,
  ⟨⟨(1698395548338483034084687500000000000 / 1840084479883691929272417322962973), (242628833109681646830585937500000000 / 262869211411955989896059617566139)⟩, .inr ⟨true, 461, 731, 1071⟩⟩,
  ⟨⟨(242628833109681646830585937500000000 / 262869211411955989896059617566139), (1698408115197060021543515625000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨false, 461, 731, 1071⟩⟩,
  ⟨⟨(1698408115197060021543515625000000000 / 1840084479883691929272417322962973), (1698420682055637009002343750000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨false, 461, 731, 1071⟩⟩,
  ⟨⟨(1698420682055637009002343750000000000 / 1840084479883691929272417322962973), (214320000000000000000 / 232192809488736233)⟩, .inr ⟨false, 461, 731, 1071⟩⟩,
  ⟨⟨(214320000000000000000 / 232192809488736233), (9231 / 10)⟩, .inl ⟨2, 1071⟩⟩,
  ⟨⟨(9231 / 10), (9249 / 10)⟩, .inl ⟨0, 461⟩⟩,
  ⟨⟨(9249 / 10), (9251 / 10)⟩, .inl ⟨1, 732⟩⟩,
  ⟨⟨(9251 / 10), (9269 / 10)⟩, .inl ⟨0, 462⟩⟩,
  ⟨⟨(9269 / 10), (146912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1075⟩⟩,
  ⟨⟨(146912500000000000000 / 158496250072115617), (9271 / 10)⟩, .inl ⟨1, 734⟩⟩,
  ⟨⟨(9271 / 10), (9289 / 10)⟩, .inl ⟨0, 463⟩⟩,
  ⟨⟨(9289 / 10), (9291 / 10)⟩, .inl ⟨1, 735⟩⟩,
  ⟨⟨(9291 / 10), (9309 / 10)⟩, .inl ⟨0, 464⟩⟩,
  ⟨⟨(9309 / 10), (9311 / 10)⟩, .inl ⟨1, 737⟩⟩,
  ⟨⟨(9311 / 10), (9329 / 10)⟩, .inl ⟨0, 465⟩⟩,
  ⟨⟨(9329 / 10), (7394375000000000000 / 7924812503605781)⟩, .inl ⟨1, 738⟩⟩,
  ⟨⟨(7394375000000000000 / 7924812503605781), (9331 / 10)⟩, .inl ⟨2, 1082⟩⟩,
  ⟨⟨(9331 / 10), (9349 / 10)⟩, .inl ⟨0, 466⟩⟩,
  ⟨⟨(9349 / 10), (9351 / 10)⟩, .inl ⟨1, 740⟩⟩,
  ⟨⟨(9351 / 10), (9369 / 10)⟩, .inl ⟨0, 467⟩⟩,
  ⟨⟨(9369 / 10), (148512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1087⟩⟩,
  ⟨⟨(148512500000000000000 / 158496250072115617), (9371 / 10)⟩, .inl ⟨1, 742⟩⟩,
  ⟨⟨(9371 / 10), (9389 / 10)⟩, .inl ⟨0, 468⟩⟩,
  ⟨⟨(9389 / 10), (9391 / 10)⟩, .inl ⟨1, 743⟩⟩,
  ⟨⟨(9391 / 10), (9409 / 10)⟩, .inl ⟨0, 469⟩⟩,
  ⟨⟨(9409 / 10), (9411 / 10)⟩, .inl ⟨1, 745⟩⟩,
  ⟨⟨(9411 / 10), (9429 / 10)⟩, .inl ⟨0, 470⟩⟩,
  ⟨⟨(9429 / 10), (9431 / 10)⟩, .inl ⟨1, 746⟩⟩,
  ⟨⟨(9431 / 10), (9449 / 10)⟩, .inl ⟨0, 471⟩⟩,
  ⟨⟨(9449 / 10), (9451 / 10)⟩, .inl ⟨1, 748⟩⟩,
  ⟨⟨(9451 / 10), (9469 / 10)⟩, .inl ⟨0, 472⟩⟩,
  ⟨⟨(9469 / 10), (7504375000000000000 / 7924812503605781)⟩, .inl ⟨1, 749⟩⟩,
  ⟨⟨(7504375000000000000 / 7924812503605781), (2390000000000000000 / 2523834885747133)⟩, .inl ⟨2, 1098⟩⟩,
  ⟨⟨(2390000000000000000 / 2523834885747133), (95603240202911096643 / 100953395429885320)⟩, .inr ⟨false, 473, 750, 1099⟩⟩,
  ⟨⟨(95603240202911096643 / 100953395429885320), (47803240202911096643 / 50476697714942660)⟩, .inr ⟨true, 473, 750, 1099⟩⟩,
  ⟨⟨(47803240202911096643 / 50476697714942660), (9471 / 10)⟩, .inr ⟨false, 473, 750, 1099⟩⟩,
  ⟨⟨(9471 / 10), (9489 / 10)⟩, .inl ⟨0, 473⟩⟩,
  ⟨⟨(9489 / 10), (9491 / 10)⟩, .inl ⟨1, 751⟩⟩,
  ⟨⟨(9491 / 10), (9509 / 10)⟩, .inl ⟨0, 474⟩⟩,
  ⟨⟨(9509 / 10), (9511 / 10)⟩, .inl ⟨1, 753⟩⟩,
  ⟨⟨(9511 / 10), (9529 / 10)⟩, .inl ⟨0, 475⟩⟩,
  ⟨⟨(9529 / 10), (9531 / 10)⟩, .inl ⟨1, 754⟩⟩,
  ⟨⟨(9531 / 10), (9549 / 10)⟩, .inl ⟨0, 476⟩⟩,
  ⟨⟨(9549 / 10), (9551 / 10)⟩, .inl ⟨1, 756⟩⟩,
  ⟨⟨(9551 / 10), (9569 / 10)⟩, .inl ⟨0, 477⟩⟩,
  ⟨⟨(9569 / 10), (7584375000000000000 / 7924812503605781)⟩, .inl ⟨1, 757⟩⟩,
  ⟨⟨(7584375000000000000 / 7924812503605781), (9571 / 10)⟩, .inl ⟨2, 1110⟩⟩,
  ⟨⟨(9571 / 10), (9589 / 10)⟩, .inl ⟨0, 478⟩⟩,
  ⟨⟨(9589 / 10), (9591 / 10)⟩, .inl ⟨1, 759⟩⟩,
  ⟨⟨(9591 / 10), (9609 / 10)⟩, .inl ⟨0, 479⟩⟩,
  ⟨⟨(9609 / 10), (4462340706377266462897 / 4643856189774724660)⟩, .inr ⟨false, 480, 761, 1115⟩⟩,
  ⟨⟨(4462340706377266462897 / 4643856189774724660), (223120000000000000000 / 232192809488736233)⟩, .inr ⟨true, 480, 761, 1115⟩⟩,
  ⟨⟨(223120000000000000000 / 232192809488736233), (152312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1115⟩⟩,
  ⟨⟨(152312500000000000000 / 158496250072115617), (9611 / 10)⟩, .inl ⟨1, 761⟩⟩,
  ⟨⟨(9611 / 10), (9629 / 10)⟩, .inl ⟨0, 480⟩⟩,
  ⟨⟨(9629 / 10), (9631 / 10)⟩, .inl ⟨1, 762⟩⟩,
  ⟨⟨(9631 / 10), (9649 / 10)⟩, .inl ⟨0, 481⟩⟩,
  ⟨⟨(9649 / 10), (9651 / 10)⟩, .inl ⟨1, 764⟩⟩,
  ⟨⟨(9651 / 10), (9669 / 10)⟩, .inl ⟨0, 482⟩⟩,
  ⟨⟨(9669 / 10), (9671 / 10)⟩, .inl ⟨1, 765⟩⟩,
  ⟨⟨(9671 / 10), (9689 / 10)⟩, .inl ⟨0, 483⟩⟩,
  ⟨⟨(9689 / 10), (9691 / 10)⟩, .inl ⟨1, 767⟩⟩,
  ⟨⟨(9691 / 10), (9709 / 10)⟩, .inl ⟨0, 484⟩⟩,
  ⟨⟨(9709 / 10), (7694375000000000000 / 7924812503605781)⟩, .inl ⟨1, 768⟩⟩,
  ⟨⟨(7694375000000000000 / 7924812503605781), (153912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1126⟩⟩,
  ⟨⟨(153912500000000000000 / 158496250072115617), (9711 / 10)⟩, .inl ⟨1, 769⟩⟩,
  ⟨⟨(9711 / 10), (9729 / 10)⟩, .inl ⟨0, 485⟩⟩,
  ⟨⟨(9729 / 10), (9731 / 10)⟩, .inl ⟨1, 770⟩⟩,
  ⟨⟨(9731 / 10), (9749 / 10)⟩, .inl ⟨0, 486⟩⟩,
  ⟨⟨(9749 / 10), (9751 / 10)⟩, .inl ⟨1, 772⟩⟩,
  ⟨⟨(9751 / 10), (9769 / 10)⟩, .inl ⟨0, 487⟩⟩,
  ⟨⟨(9769 / 10), (9771 / 10)⟩, .inl ⟨1, 773⟩⟩,
  ⟨⟨(9771 / 10), (9789 / 10)⟩, .inl ⟨0, 488⟩⟩,
  ⟨⟨(9789 / 10), (9791 / 10)⟩, .inl ⟨1, 775⟩⟩,
  ⟨⟨(9791 / 10), (9809 / 10)⟩, .inl ⟨0, 489⟩⟩,
  ⟨⟨(9809 / 10), (1110625000000000000 / 1132116071943683)⟩, .inl ⟨1, 776⟩⟩,
  ⟨⟨(1110625000000000000 / 1132116071943683), (9811 / 10)⟩, .inl ⟨2, 1138⟩⟩,
  ⟨⟨(9811 / 10), (9829 / 10)⟩, .inl ⟨0, 490⟩⟩,
  ⟨⟨(9829 / 10), (9831 / 10)⟩, .inl ⟨1, 778⟩⟩,
  ⟨⟨(9831 / 10), (9849 / 10)⟩, .inl ⟨0, 491⟩⟩,
  ⟨⟨(9849 / 10), (3122154566960266711833 / 3169925001442312340)⟩, .inr ⟨false, 492, 780, 1143⟩⟩,
  ⟨⟨(3122154566960266711833 / 3169925001442312340), (6244404566960266711833 / 6339850002884624680)⟩, .inr ⟨true, 492, 780, 1143⟩⟩,
  ⟨⟨(6244404566960266711833 / 6339850002884624680), (156112500000000000000 / 158496250072115617)⟩, .inr ⟨false, 492, 780, 1143⟩⟩,
  ⟨⟨(156112500000000000000 / 158496250072115617), (9851 / 10)⟩, .inl ⟨1, 780⟩⟩,
  ⟨⟨(9851 / 10), (9869 / 10)⟩, .inl ⟨0, 492⟩⟩,
  ⟨⟨(9869 / 10), (9871 / 10)⟩, .inl ⟨1, 781⟩⟩,
  ⟨⟨(9871 / 10), (9889 / 10)⟩, .inl ⟨0, 493⟩⟩,
  ⟨⟨(9889 / 10), (9891 / 10)⟩, .inl ⟨1, 783⟩⟩,
  ⟨⟨(9891 / 10), (9909 / 10)⟩, .inl ⟨0, 494⟩⟩,
  ⟨⟨(9909 / 10), (9911 / 10)⟩, .inl ⟨1, 784⟩⟩,
  ⟨⟨(9911 / 10), (9929 / 10)⟩, .inl ⟨0, 495⟩⟩,
  ⟨⟨(9929 / 10), (9931 / 10)⟩, .inl ⟨1, 786⟩⟩,
  ⟨⟨(9931 / 10), (9949 / 10)⟩, .inl ⟨0, 496⟩⟩,
  ⟨⟨(9949 / 10), (157712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1154⟩⟩,
  ⟨⟨(157712500000000000000 / 158496250072115617), (9951 / 10)⟩, .inl ⟨1, 788⟩⟩,
  ⟨⟨(9951 / 10), (9969 / 10)⟩, .inl ⟨0, 497⟩⟩,
  ⟨⟨(9969 / 10), (9971 / 10)⟩, .inl ⟨1, 789⟩⟩,
  ⟨⟨(9971 / 10), (9989 / 10)⟩, .inl ⟨0, 498⟩⟩,
  ⟨⟨(9989 / 10), (9991 / 10)⟩, .inl ⟨1, 791⟩⟩,
  ⟨⟨(9991 / 10), (10009 / 10)⟩, .inl ⟨0, 499⟩⟩,
  ⟨⟨(10009 / 10), (10011 / 10)⟩, .inl ⟨1, 792⟩⟩,
  ⟨⟨(10011 / 10), (10029 / 10)⟩, .inl ⟨0, 500⟩⟩,
  ⟨⟨(10029 / 10), (10031 / 10)⟩, .inl ⟨1, 794⟩⟩,
  ⟨⟨(10031 / 10), (10049 / 10)⟩, .inl ⟨0, 501⟩⟩,
  ⟨⟨(10049 / 10), (7964375000000000000 / 7924812503605781)⟩, .inl ⟨1, 795⟩⟩,
  ⟨⟨(7964375000000000000 / 7924812503605781), (10051 / 10)⟩, .inl ⟨2, 1166⟩⟩,
  ⟨⟨(10051 / 10), (10069 / 10)⟩, .inl ⟨0, 502⟩⟩,
  ⟨⟨(10069 / 10), (10071 / 10)⟩, .inl ⟨1, 797⟩⟩,
  ⟨⟨(10071 / 10), (10089 / 10)⟩, .inl ⟨0, 503⟩⟩,
  ⟨⟨(10089 / 10), (159912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1170⟩⟩,
  ⟨⟨(159912500000000000000 / 158496250072115617), (10091 / 10)⟩, .inl ⟨1, 799⟩⟩,
  ⟨⟨(10091 / 10), (10109 / 10)⟩, .inl ⟨0, 504⟩⟩,
  ⟨⟨(10109 / 10), (10111 / 10)⟩, .inl ⟨1, 800⟩⟩,
  ⟨⟨(10111 / 10), (10129 / 10)⟩, .inl ⟨0, 505⟩⟩,
  ⟨⟨(10129 / 10), (10131 / 10)⟩, .inl ⟨1, 802⟩⟩,
  ⟨⟨(10131 / 10), (10149 / 10)⟩, .inl ⟨0, 506⟩⟩,
  ⟨⟨(10149 / 10), (8044375000000000000 / 7924812503605781)⟩, .inl ⟨1, 803⟩⟩,
  ⟨⟨(8044375000000000000 / 7924812503605781), (10151 / 10)⟩, .inr ⟨true, 507, 804, 1178⟩⟩,
  ⟨⟨(10151 / 10), (10169 / 10)⟩, .inl ⟨0, 507⟩⟩,
  ⟨⟨(10169 / 10), (10171 / 10)⟩, .inl ⟨1, 805⟩⟩,
  ⟨⟨(10171 / 10), (10189 / 10)⟩, .inl ⟨0, 508⟩⟩,
  ⟨⟨(10189 / 10), (161512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1182⟩⟩,
  ⟨⟨(161512500000000000000 / 158496250072115617), (10191 / 10)⟩, .inl ⟨1, 807⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart8_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (10191 / 10) (11511 / 10) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(10191 / 10), (10209 / 10)⟩, .inl ⟨0, 509⟩⟩,
  ⟨⟨(10209 / 10), (10211 / 10)⟩, .inl ⟨1, 808⟩⟩,
  ⟨⟨(10211 / 10), (10229 / 10)⟩, .inl ⟨0, 510⟩⟩,
  ⟨⟨(10229 / 10), (10231 / 10)⟩, .inl ⟨1, 810⟩⟩,
  ⟨⟨(10231 / 10), (10249 / 10)⟩, .inl ⟨0, 511⟩⟩,
  ⟨⟨(10249 / 10), (10251 / 10)⟩, .inl ⟨1, 811⟩⟩,
  ⟨⟨(10251 / 10), (10269 / 10)⟩, .inl ⟨0, 512⟩⟩,
  ⟨⟨(10269 / 10), (10271 / 10)⟩, .inl ⟨1, 813⟩⟩,
  ⟨⟨(10271 / 10), (10289 / 10)⟩, .inl ⟨0, 513⟩⟩,
  ⟨⟨(10289 / 10), (8154375000000000000 / 7924812503605781)⟩, .inl ⟨1, 814⟩⟩,
  ⟨⟨(8154375000000000000 / 7924812503605781), (238920000000000000000 / 232192809488736233)⟩, .inr ⟨false, 514, 815, 1194⟩⟩,
  ⟨⟨(238920000000000000000 / 232192809488736233), (10291 / 10)⟩, .inl ⟨2, 1194⟩⟩,
  ⟨⟨(10291 / 10), (10309 / 10)⟩, .inl ⟨0, 514⟩⟩,
  ⟨⟨(10309 / 10), (10311 / 10)⟩, .inl ⟨1, 816⟩⟩,
  ⟨⟨(10311 / 10), (10329 / 10)⟩, .inl ⟨0, 515⟩⟩,
  ⟨⟨(10329 / 10), (163712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1198⟩⟩,
  ⟨⟨(163712500000000000000 / 158496250072115617), (10331 / 10)⟩, .inl ⟨1, 818⟩⟩,
  ⟨⟨(10331 / 10), (10349 / 10)⟩, .inl ⟨0, 516⟩⟩,
  ⟨⟨(10349 / 10), (10351 / 10)⟩, .inl ⟨1, 819⟩⟩,
  ⟨⟨(10351 / 10), (10369 / 10)⟩, .inl ⟨0, 517⟩⟩,
  ⟨⟨(10369 / 10), (10371 / 10)⟩, .inl ⟨1, 821⟩⟩,
  ⟨⟨(10371 / 10), (10389 / 10)⟩, .inl ⟨0, 518⟩⟩,
  ⟨⟨(10389 / 10), (8234375000000000000 / 7924812503605781)⟩, .inl ⟨1, 822⟩⟩,
  ⟨⟨(8234375000000000000 / 7924812503605781), (10391 / 10)⟩, .inl ⟨2, 1205⟩⟩,
  ⟨⟨(10391 / 10), (10409 / 10)⟩, .inl ⟨0, 519⟩⟩,
  ⟨⟨(10409 / 10), (10411 / 10)⟩, .inl ⟨1, 824⟩⟩,
  ⟨⟨(10411 / 10), (10429 / 10)⟩, .inl ⟨0, 520⟩⟩,
  ⟨⟨(10429 / 10), (165312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1210⟩⟩,
  ⟨⟨(165312500000000000000 / 158496250072115617), (10431 / 10)⟩, .inl ⟨1, 826⟩⟩,
  ⟨⟨(10431 / 10), (10449 / 10)⟩, .inl ⟨0, 521⟩⟩,
  ⟨⟨(10449 / 10), (10451 / 10)⟩, .inl ⟨1, 827⟩⟩,
  ⟨⟨(10451 / 10), (10469 / 10)⟩, .inl ⟨0, 522⟩⟩,
  ⟨⟨(10469 / 10), (10471 / 10)⟩, .inl ⟨1, 829⟩⟩,
  ⟨⟨(10471 / 10), (10489 / 10)⟩, .inl ⟨0, 523⟩⟩,
  ⟨⟨(10489 / 10), (10491 / 10)⟩, .inl ⟨1, 830⟩⟩,
  ⟨⟨(10491 / 10), (10509 / 10)⟩, .inl ⟨0, 524⟩⟩,
  ⟨⟨(10509 / 10), (10511 / 10)⟩, .inl ⟨1, 832⟩⟩,
  ⟨⟨(10511 / 10), (10529 / 10)⟩, .inl ⟨0, 525⟩⟩,
  ⟨⟨(10529 / 10), (8344375000000000000 / 7924812503605781)⟩, .inl ⟨1, 833⟩⟩,
  ⟨⟨(8344375000000000000 / 7924812503605781), (1937571694353601445709531250000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨false, 526, 834, 1222⟩⟩,
  ⟨⟨(1937571694353601445709531250000000000 / 1840084479883691929272417322962973), (1937639514029629487179687500000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨true, 526, 834, 1222⟩⟩,
  ⟨⟨(1937639514029629487179687500000000000 / 1840084479883691929272417322962973), (244520000000000000000 / 232192809488736233)⟩, .inr ⟨false, 526, 834, 1222⟩⟩,
  ⟨⟨(244520000000000000000 / 232192809488736233), (10531 / 10)⟩, .inl ⟨2, 1222⟩⟩,
  ⟨⟨(10531 / 10), (10549 / 10)⟩, .inl ⟨0, 526⟩⟩,
  ⟨⟨(10549 / 10), (10551 / 10)⟩, .inl ⟨1, 835⟩⟩,
  ⟨⟨(10551 / 10), (10569 / 10)⟩, .inl ⟨0, 527⟩⟩,
  ⟨⟨(10569 / 10), (10571 / 10)⟩, .inl ⟨1, 837⟩⟩,
  ⟨⟨(10571 / 10), (10589 / 10)⟩, .inl ⟨0, 528⟩⟩,
  ⟨⟨(10589 / 10), (10591 / 10)⟩, .inl ⟨1, 838⟩⟩,
  ⟨⟨(10591 / 10), (10609 / 10)⟩, .inl ⟨0, 529⟩⟩,
  ⟨⟨(10609 / 10), (10611 / 10)⟩, .inl ⟨1, 840⟩⟩,
  ⟨⟨(10611 / 10), (10629 / 10)⟩, .inl ⟨0, 530⟩⟩,
  ⟨⟨(10629 / 10), (8424375000000000000 / 7924812503605781)⟩, .inl ⟨1, 841⟩⟩,
  ⟨⟨(8424375000000000000 / 7924812503605781), (10631 / 10)⟩, .inl ⟨2, 1233⟩⟩,
  ⟨⟨(10631 / 10), (10649 / 10)⟩, .inl ⟨0, 531⟩⟩,
  ⟨⟨(10649 / 10), (10651 / 10)⟩, .inl ⟨1, 843⟩⟩,
  ⟨⟨(10651 / 10), (10669 / 10)⟩, .inl ⟨0, 532⟩⟩,
  ⟨⟨(10669 / 10), (169112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1238⟩⟩,
  ⟨⟨(169112500000000000000 / 158496250072115617), (10671 / 10)⟩, .inl ⟨1, 845⟩⟩,
  ⟨⟨(10671 / 10), (10689 / 10)⟩, .inl ⟨0, 533⟩⟩,
  ⟨⟨(10689 / 10), (10691 / 10)⟩, .inl ⟨1, 846⟩⟩,
  ⟨⟨(10691 / 10), (10709 / 10)⟩, .inl ⟨0, 534⟩⟩,
  ⟨⟨(10709 / 10), (10711 / 10)⟩, .inl ⟨1, 848⟩⟩,
  ⟨⟨(10711 / 10), (10729 / 10)⟩, .inl ⟨0, 535⟩⟩,
  ⟨⟨(10729 / 10), (10731 / 10)⟩, .inl ⟨1, 849⟩⟩,
  ⟨⟨(10731 / 10), (10749 / 10)⟩, .inl ⟨0, 536⟩⟩,
  ⟨⟨(10749 / 10), (10751 / 10)⟩, .inl ⟨1, 851⟩⟩,
  ⟨⟨(10751 / 10), (10769 / 10)⟩, .inl ⟨0, 537⟩⟩,
  ⟨⟨(10769 / 10), (8534375000000000000 / 7924812503605781)⟩, .inl ⟨1, 852⟩⟩,
  ⟨⟨(8534375000000000000 / 7924812503605781), (62520000000000000000 / 58048202372184059)⟩, .inl ⟨2, 1249⟩⟩,
  ⟨⟨(62520000000000000000 / 58048202372184059), (170712500000000000000 / 158496250072115617)⟩, .inr ⟨false, 538, 853, 1250⟩⟩,
  ⟨⟨(170712500000000000000 / 158496250072115617), (10771 / 10)⟩, .inl ⟨1, 853⟩⟩,
  ⟨⟨(10771 / 10), (10789 / 10)⟩, .inl ⟨0, 538⟩⟩,
  ⟨⟨(10789 / 10), (10791 / 10)⟩, .inl ⟨1, 854⟩⟩,
  ⟨⟨(10791 / 10), (10809 / 10)⟩, .inl ⟨0, 539⟩⟩,
  ⟨⟨(10809 / 10), (10811 / 10)⟩, .inl ⟨1, 856⟩⟩,
  ⟨⟨(10811 / 10), (10829 / 10)⟩, .inl ⟨0, 540⟩⟩,
  ⟨⟨(10829 / 10), (10831 / 10)⟩, .inl ⟨1, 857⟩⟩,
  ⟨⟨(10831 / 10), (10849 / 10)⟩, .inl ⟨0, 541⟩⟩,
  ⟨⟨(10849 / 10), (10851 / 10)⟩, .inl ⟨1, 859⟩⟩,
  ⟨⟨(10851 / 10), (10869 / 10)⟩, .inl ⟨0, 542⟩⟩,
  ⟨⟨(10869 / 10), (1230625000000000000 / 1132116071943683)⟩, .inl ⟨1, 860⟩⟩,
  ⟨⟨(1230625000000000000 / 1132116071943683), (10871 / 10)⟩, .inl ⟨2, 1261⟩⟩,
  ⟨⟨(10871 / 10), (10889 / 10)⟩, .inl ⟨0, 543⟩⟩,
  ⟨⟨(10889 / 10), (10891 / 10)⟩, .inl ⟨1, 862⟩⟩,
  ⟨⟨(10891 / 10), (10909 / 10)⟩, .inl ⟨0, 544⟩⟩,
  ⟨⟨(10909 / 10), (6916231776110127797559 / 6339850002884624680)⟩, .inr ⟨false, 545, 864, 1266⟩⟩,
  ⟨⟨(6916231776110127797559 / 6339850002884624680), (3458160592036709265853 / 3169925001442312340)⟩, .inr ⟨true, 545, 864, 1266⟩⟩,
  ⟨⟨(3458160592036709265853 / 3169925001442312340), (172912500000000000000 / 158496250072115617)⟩, .inr ⟨false, 545, 864, 1266⟩⟩,
  ⟨⟨(172912500000000000000 / 158496250072115617), (10911 / 10)⟩, .inl ⟨1, 864⟩⟩,
  ⟨⟨(10911 / 10), (10929 / 10)⟩, .inl ⟨0, 545⟩⟩,
  ⟨⟨(10929 / 10), (10931 / 10)⟩, .inl ⟨1, 865⟩⟩,
  ⟨⟨(10931 / 10), (10949 / 10)⟩, .inl ⟨0, 546⟩⟩,
  ⟨⟨(10949 / 10), (10951 / 10)⟩, .inl ⟨1, 867⟩⟩,
  ⟨⟨(10951 / 10), (10969 / 10)⟩, .inl ⟨0, 547⟩⟩,
  ⟨⟨(10969 / 10), (10971 / 10)⟩, .inl ⟨1, 868⟩⟩,
  ⟨⟨(10971 / 10), (10989 / 10)⟩, .inl ⟨0, 548⟩⟩,
  ⟨⟨(10989 / 10), (10991 / 10)⟩, .inl ⟨1, 870⟩⟩,
  ⟨⟨(10991 / 10), (11009 / 10)⟩, .inl ⟨0, 549⟩⟩,
  ⟨⟨(11009 / 10), (174512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1277⟩⟩,
  ⟨⟨(174512500000000000000 / 158496250072115617), (11011 / 10)⟩, .inl ⟨1, 872⟩⟩,
  ⟨⟨(11011 / 10), (11029 / 10)⟩, .inl ⟨0, 550⟩⟩,
  ⟨⟨(11029 / 10), (11031 / 10)⟩, .inl ⟨1, 873⟩⟩,
  ⟨⟨(11031 / 10), (11049 / 10)⟩, .inl ⟨0, 551⟩⟩,
  ⟨⟨(11049 / 10), (11051 / 10)⟩, .inl ⟨1, 875⟩⟩,
  ⟨⟨(11051 / 10), (11069 / 10)⟩, .inl ⟨0, 552⟩⟩,
  ⟨⟨(11069 / 10), (11071 / 10)⟩, .inl ⟨1, 876⟩⟩,
  ⟨⟨(11071 / 10), (11089 / 10)⟩, .inl ⟨0, 553⟩⟩,
  ⟨⟨(11089 / 10), (11091 / 10)⟩, .inl ⟨1, 878⟩⟩,
  ⟨⟨(11091 / 10), (11109 / 10)⟩, .inl ⟨0, 554⟩⟩,
  ⟨⟨(11109 / 10), (8804375000000000000 / 7924812503605781)⟩, .inl ⟨1, 879⟩⟩,
  ⟨⟨(8804375000000000000 / 7924812503605781), (11111 / 10)⟩, .inl ⟨2, 1289⟩⟩,
  ⟨⟨(11111 / 10), (11129 / 10)⟩, .inl ⟨0, 555⟩⟩,
  ⟨⟨(11129 / 10), (11131 / 10)⟩, .inl ⟨1, 881⟩⟩,
  ⟨⟨(11131 / 10), (11149 / 10)⟩, .inl ⟨0, 556⟩⟩,
  ⟨⟨(11149 / 10), (176712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1293⟩⟩,
  ⟨⟨(176712500000000000000 / 158496250072115617), (11151 / 10)⟩, .inl ⟨1, 883⟩⟩,
  ⟨⟨(11151 / 10), (11169 / 10)⟩, .inl ⟨0, 557⟩⟩,
  ⟨⟨(11169 / 10), (11171 / 10)⟩, .inl ⟨1, 884⟩⟩,
  ⟨⟨(11171 / 10), (11189 / 10)⟩, .inl ⟨0, 558⟩⟩,
  ⟨⟨(11189 / 10), (11191 / 10)⟩, .inl ⟨1, 886⟩⟩,
  ⟨⟨(11191 / 10), (11209 / 10)⟩, .inl ⟨0, 559⟩⟩,
  ⟨⟨(11209 / 10), (8884375000000000000 / 7924812503605781)⟩, .inl ⟨1, 887⟩⟩,
  ⟨⟨(8884375000000000000 / 7924812503605781), (11211 / 10)⟩, .inr ⟨false, 560, 888, 1301⟩⟩,
  ⟨⟨(11211 / 10), (11229 / 10)⟩, .inl ⟨0, 560⟩⟩,
  ⟨⟨(11229 / 10), (11231 / 10)⟩, .inl ⟨1, 889⟩⟩,
  ⟨⟨(11231 / 10), (11249 / 10)⟩, .inl ⟨0, 561⟩⟩,
  ⟨⟨(11249 / 10), (178312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1305⟩⟩,
  ⟨⟨(178312500000000000000 / 158496250072115617), (11251 / 10)⟩, .inl ⟨1, 891⟩⟩,
  ⟨⟨(11251 / 10), (11269 / 10)⟩, .inl ⟨0, 562⟩⟩,
  ⟨⟨(11269 / 10), (11271 / 10)⟩, .inl ⟨1, 892⟩⟩,
  ⟨⟨(11271 / 10), (11289 / 10)⟩, .inl ⟨0, 563⟩⟩,
  ⟨⟨(11289 / 10), (11291 / 10)⟩, .inl ⟨1, 894⟩⟩,
  ⟨⟨(11291 / 10), (11309 / 10)⟩, .inl ⟨0, 564⟩⟩,
  ⟨⟨(11309 / 10), (11311 / 10)⟩, .inl ⟨1, 895⟩⟩,
  ⟨⟨(11311 / 10), (11329 / 10)⟩, .inl ⟨0, 565⟩⟩,
  ⟨⟨(11329 / 10), (11331 / 10)⟩, .inl ⟨1, 897⟩⟩,
  ⟨⟨(11331 / 10), (11349 / 10)⟩, .inl ⟨0, 566⟩⟩,
  ⟨⟨(11349 / 10), (8994375000000000000 / 7924812503605781)⟩, .inl ⟨1, 898⟩⟩,
  ⟨⟨(8994375000000000000 / 7924812503605781), (11351 / 10)⟩, .inl ⟨2, 1317⟩⟩,
  ⟨⟨(11351 / 10), (11369 / 10)⟩, .inl ⟨0, 567⟩⟩,
  ⟨⟨(11369 / 10), (11371 / 10)⟩, .inl ⟨1, 900⟩⟩,
  ⟨⟨(11371 / 10), (11389 / 10)⟩, .inl ⟨0, 568⟩⟩,
  ⟨⟨(11389 / 10), (180512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1321⟩⟩,
  ⟨⟨(180512500000000000000 / 158496250072115617), (11391 / 10)⟩, .inl ⟨1, 902⟩⟩,
  ⟨⟨(11391 / 10), (11409 / 10)⟩, .inl ⟨0, 569⟩⟩,
  ⟨⟨(11409 / 10), (11411 / 10)⟩, .inl ⟨1, 903⟩⟩,
  ⟨⟨(11411 / 10), (11429 / 10)⟩, .inl ⟨0, 570⟩⟩,
  ⟨⟨(11429 / 10), (11431 / 10)⟩, .inl ⟨1, 905⟩⟩,
  ⟨⟨(11431 / 10), (11449 / 10)⟩, .inl ⟨0, 571⟩⟩,
  ⟨⟨(11449 / 10), (9074375000000000000 / 7924812503605781)⟩, .inl ⟨1, 906⟩⟩,
  ⟨⟨(9074375000000000000 / 7924812503605781), (2890000000000000000 / 2523834885747133)⟩, .inl ⟨2, 1328⟩⟩,
  ⟨⟨(2890000000000000000 / 2523834885747133), (11451 / 10)⟩, .inr ⟨false, 572, 907, 1329⟩⟩,
  ⟨⟨(11451 / 10), (11469 / 10)⟩, .inl ⟨0, 572⟩⟩,
  ⟨⟨(11469 / 10), (11471 / 10)⟩, .inl ⟨1, 908⟩⟩,
  ⟨⟨(11471 / 10), (11489 / 10)⟩, .inl ⟨0, 573⟩⟩,
  ⟨⟨(11489 / 10), (182112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1333⟩⟩,
  ⟨⟨(182112500000000000000 / 158496250072115617), (11491 / 10)⟩, .inl ⟨1, 910⟩⟩,
  ⟨⟨(11491 / 10), (11509 / 10)⟩, .inl ⟨0, 574⟩⟩,
  ⟨⟨(11509 / 10), (11511 / 10)⟩, .inl ⟨1, 911⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart9_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (11511 / 10) (12729 / 10) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(11511 / 10), (11529 / 10)⟩, .inl ⟨0, 575⟩⟩,
  ⟨⟨(11529 / 10), (11531 / 10)⟩, .inl ⟨1, 913⟩⟩,
  ⟨⟨(11531 / 10), (11549 / 10)⟩, .inl ⟨0, 576⟩⟩,
  ⟨⟨(11549 / 10), (11551 / 10)⟩, .inl ⟨1, 914⟩⟩,
  ⟨⟨(11551 / 10), (11569 / 10)⟩, .inl ⟨0, 577⟩⟩,
  ⟨⟨(11569 / 10), (11571 / 10)⟩, .inl ⟨1, 916⟩⟩,
  ⟨⟨(11571 / 10), (11589 / 10)⟩, .inl ⟨0, 578⟩⟩,
  ⟨⟨(11589 / 10), (9184375000000000000 / 7924812503605781)⟩, .inl ⟨1, 917⟩⟩,
  ⟨⟨(9184375000000000000 / 7924812503605781), (2132635687809249811339687500000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨false, 579, 918, 1345⟩⟩,
  ⟨⟨(2132635687809249811339687500000000000 / 1840084479883691929272417322962973), (2132680614389818797029843750000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨true, 579, 918, 1345⟩⟩,
  ⟨⟨(2132680614389818797029843750000000000 / 1840084479883691929272417322962973), (269120000000000000000 / 232192809488736233)⟩, .inr ⟨false, 579, 918, 1345⟩⟩,
  ⟨⟨(269120000000000000000 / 232192809488736233), (183712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1345⟩⟩,
  ⟨⟨(183712500000000000000 / 158496250072115617), (11591 / 10)⟩, .inl ⟨1, 918⟩⟩,
  ⟨⟨(11591 / 10), (11609 / 10)⟩, .inl ⟨0, 579⟩⟩,
  ⟨⟨(11609 / 10), (11611 / 10)⟩, .inl ⟨1, 919⟩⟩,
  ⟨⟨(11611 / 10), (11629 / 10)⟩, .inl ⟨0, 580⟩⟩,
  ⟨⟨(11629 / 10), (11631 / 10)⟩, .inl ⟨1, 921⟩⟩,
  ⟨⟨(11631 / 10), (11649 / 10)⟩, .inl ⟨0, 581⟩⟩,
  ⟨⟨(11649 / 10), (11651 / 10)⟩, .inl ⟨1, 922⟩⟩,
  ⟨⟨(11651 / 10), (11669 / 10)⟩, .inl ⟨0, 582⟩⟩,
  ⟨⟨(11669 / 10), (11671 / 10)⟩, .inl ⟨1, 924⟩⟩,
  ⟨⟨(11671 / 10), (11689 / 10)⟩, .inl ⟨0, 583⟩⟩,
  ⟨⟨(11689 / 10), (9264375000000000000 / 7924812503605781)⟩, .inl ⟨1, 925⟩⟩,
  ⟨⟨(9264375000000000000 / 7924812503605781), (11691 / 10)⟩, .inl ⟨2, 1356⟩⟩,
  ⟨⟨(11691 / 10), (11709 / 10)⟩, .inl ⟨0, 584⟩⟩,
  ⟨⟨(11709 / 10), (11711 / 10)⟩, .inl ⟨1, 927⟩⟩,
  ⟨⟨(11711 / 10), (11729 / 10)⟩, .inl ⟨0, 585⟩⟩,
  ⟨⟨(11729 / 10), (185912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1361⟩⟩,
  ⟨⟨(185912500000000000000 / 158496250072115617), (11731 / 10)⟩, .inl ⟨1, 929⟩⟩,
  ⟨⟨(11731 / 10), (11749 / 10)⟩, .inl ⟨0, 586⟩⟩,
  ⟨⟨(11749 / 10), (11751 / 10)⟩, .inl ⟨1, 930⟩⟩,
  ⟨⟨(11751 / 10), (11769 / 10)⟩, .inl ⟨0, 587⟩⟩,
  ⟨⟨(11769 / 10), (11771 / 10)⟩, .inl ⟨1, 932⟩⟩,
  ⟨⟨(11771 / 10), (11789 / 10)⟩, .inl ⟨0, 588⟩⟩,
  ⟨⟨(11789 / 10), (11791 / 10)⟩, .inl ⟨1, 933⟩⟩,
  ⟨⟨(11791 / 10), (11809 / 10)⟩, .inl ⟨0, 589⟩⟩,
  ⟨⟨(11809 / 10), (11811 / 10)⟩, .inl ⟨1, 935⟩⟩,
  ⟨⟨(11811 / 10), (11829 / 10)⟩, .inl ⟨0, 590⟩⟩,
  ⟨⟨(11829 / 10), (176875000000000000 / 149524764218977)⟩, .inl ⟨1, 936⟩⟩,
  ⟨⟨(176875000000000000 / 149524764218977), (9810000000000000000 / 8292600338883437)⟩, .inl ⟨2, 1372⟩⟩,
  ⟨⟨(9810000000000000000 / 8292600338883437), (1554877715166810772193125000000000000 / 1314346057059779941584238150335629)⟩, .inr ⟨false, 591, 937, 1373⟩⟩,
  ⟨⟨(1554877715166810772193125000000000000 / 1314346057059779941584238150335629), (1554907217126167341616250000000000000 / 1314346057059779941584238150335629)⟩, .inr ⟨true, 591, 937, 1373⟩⟩,
  ⟨⟨(1554907217126167341616250000000000000 / 1314346057059779941584238150335629), (187512500000000000000 / 158496250072115617)⟩, .inr ⟨false, 591, 937, 1373⟩⟩,
  ⟨⟨(187512500000000000000 / 158496250072115617), (11831 / 10)⟩, .inl ⟨1, 937⟩⟩,
  ⟨⟨(11831 / 10), (11849 / 10)⟩, .inl ⟨0, 591⟩⟩,
  ⟨⟨(11849 / 10), (11851 / 10)⟩, .inl ⟨1, 938⟩⟩,
  ⟨⟨(11851 / 10), (11869 / 10)⟩, .inl ⟨0, 592⟩⟩,
  ⟨⟨(11869 / 10), (11871 / 10)⟩, .inl ⟨1, 940⟩⟩,
  ⟨⟨(11871 / 10), (11889 / 10)⟩, .inl ⟨0, 593⟩⟩,
  ⟨⟨(11889 / 10), (11891 / 10)⟩, .inl ⟨1, 941⟩⟩,
  ⟨⟨(11891 / 10), (11909 / 10)⟩, .inl ⟨0, 594⟩⟩,
  ⟨⟨(11909 / 10), (11911 / 10)⟩, .inl ⟨1, 943⟩⟩,
  ⟨⟨(11911 / 10), (11929 / 10)⟩, .inl ⟨0, 595⟩⟩,
  ⟨⟨(11929 / 10), (1350625000000000000 / 1132116071943683)⟩, .inl ⟨1, 944⟩⟩,
  ⟨⟨(1350625000000000000 / 1132116071943683), (11931 / 10)⟩, .inl ⟨2, 1384⟩⟩,
  ⟨⟨(11931 / 10), (11949 / 10)⟩, .inl ⟨0, 596⟩⟩,
  ⟨⟨(11949 / 10), (11951 / 10)⟩, .inl ⟨1, 946⟩⟩,
  ⟨⟨(11951 / 10), (11969 / 10)⟩, .inl ⟨0, 597⟩⟩,
  ⟨⟨(11969 / 10), (11116547210312051918331 / 9287712379549449320)⟩, .inr ⟨true, 598, 948, 1389⟩⟩,
  ⟨⟨(11116547210312051918331 / 9287712379549449320), (5558315736770683972777 / 4643856189774724660)⟩, .inr ⟨false, 598, 948, 1389⟩⟩,
  ⟨⟨(5558315736770683972777 / 4643856189774724660), (277920000000000000000 / 232192809488736233)⟩, .inr ⟨false, 598, 948, 1389⟩⟩,
  ⟨⟨(277920000000000000000 / 232192809488736233), (189712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1389⟩⟩,
  ⟨⟨(189712500000000000000 / 158496250072115617), (11971 / 10)⟩, .inl ⟨1, 948⟩⟩,
  ⟨⟨(11971 / 10), (11989 / 10)⟩, .inl ⟨0, 598⟩⟩,
  ⟨⟨(11989 / 10), (11991 / 10)⟩, .inl ⟨1, 949⟩⟩,
  ⟨⟨(11991 / 10), (12009 / 10)⟩, .inl ⟨0, 599⟩⟩,
  ⟨⟨(12009 / 10), (12011 / 10)⟩, .inl ⟨1, 951⟩⟩,
  ⟨⟨(12011 / 10), (12029 / 10)⟩, .inl ⟨0, 600⟩⟩,
  ⟨⟨(12029 / 10), (12031 / 10)⟩, .inl ⟨1, 952⟩⟩,
  ⟨⟨(12031 / 10), (12049 / 10)⟩, .inl ⟨0, 601⟩⟩,
  ⟨⟨(12049 / 10), (12051 / 10)⟩, .inl ⟨1, 954⟩⟩,
  ⟨⟨(12051 / 10), (12069 / 10)⟩, .inl ⟨0, 602⟩⟩,
  ⟨⟨(12069 / 10), (191312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1400⟩⟩,
  ⟨⟨(191312500000000000000 / 158496250072115617), (12071 / 10)⟩, .inl ⟨1, 956⟩⟩,
  ⟨⟨(12071 / 10), (12089 / 10)⟩, .inl ⟨0, 603⟩⟩,
  ⟨⟨(12089 / 10), (12091 / 10)⟩, .inl ⟨1, 957⟩⟩,
  ⟨⟨(12091 / 10), (12109 / 10)⟩, .inl ⟨0, 604⟩⟩,
  ⟨⟨(12109 / 10), (12111 / 10)⟩, .inl ⟨1, 959⟩⟩,
  ⟨⟨(12111 / 10), (12129 / 10)⟩, .inl ⟨0, 605⟩⟩,
  ⟨⟨(12129 / 10), (12131 / 10)⟩, .inl ⟨1, 960⟩⟩,
  ⟨⟨(12131 / 10), (12149 / 10)⟩, .inl ⟨0, 606⟩⟩,
  ⟨⟨(12149 / 10), (12151 / 10)⟩, .inl ⟨1, 962⟩⟩,
  ⟨⟨(12151 / 10), (12169 / 10)⟩, .inl ⟨0, 607⟩⟩,
  ⟨⟨(12169 / 10), (9644375000000000000 / 7924812503605781)⟩, .inl ⟨1, 963⟩⟩,
  ⟨⟨(9644375000000000000 / 7924812503605781), (12171 / 10)⟩, .inl ⟨2, 1412⟩⟩,
  ⟨⟨(12171 / 10), (12189 / 10)⟩, .inl ⟨0, 608⟩⟩,
  ⟨⟨(12189 / 10), (12191 / 10)⟩, .inl ⟨1, 965⟩⟩,
  ⟨⟨(12191 / 10), (12209 / 10)⟩, .inl ⟨0, 609⟩⟩,
  ⟨⟨(12209 / 10), (193512500000000000000 / 158496250072115617)⟩, .inr ⟨false, 610, 967, 1417⟩⟩,
  ⟨⟨(193512500000000000000 / 158496250072115617), (12211 / 10)⟩, .inl ⟨1, 967⟩⟩,
  ⟨⟨(12211 / 10), (12229 / 10)⟩, .inl ⟨0, 610⟩⟩,
  ⟨⟨(12229 / 10), (12231 / 10)⟩, .inl ⟨1, 968⟩⟩,
  ⟨⟨(12231 / 10), (12249 / 10)⟩, .inl ⟨0, 611⟩⟩,
  ⟨⟨(12249 / 10), (12251 / 10)⟩, .inl ⟨1, 970⟩⟩,
  ⟨⟨(12251 / 10), (12269 / 10)⟩, .inl ⟨0, 612⟩⟩,
  ⟨⟨(12269 / 10), (9724375000000000000 / 7924812503605781)⟩, .inl ⟨1, 971⟩⟩,
  ⟨⟨(9724375000000000000 / 7924812503605781), (284920000000000000000 / 232192809488736233)⟩, .inr ⟨false, 613, 972, 1424⟩⟩,
  ⟨⟨(284920000000000000000 / 232192809488736233), (12271 / 10)⟩, .inl ⟨2, 1424⟩⟩,
  ⟨⟨(12271 / 10), (12289 / 10)⟩, .inl ⟨0, 613⟩⟩,
  ⟨⟨(12289 / 10), (12291 / 10)⟩, .inl ⟨1, 973⟩⟩,
  ⟨⟨(12291 / 10), (12309 / 10)⟩, .inl ⟨0, 614⟩⟩,
  ⟨⟨(12309 / 10), (195112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1428⟩⟩,
  ⟨⟨(195112500000000000000 / 158496250072115617), (12311 / 10)⟩, .inl ⟨1, 975⟩⟩,
  ⟨⟨(12311 / 10), (12329 / 10)⟩, .inl ⟨0, 615⟩⟩,
  ⟨⟨(12329 / 10), (12331 / 10)⟩, .inl ⟨1, 976⟩⟩,
  ⟨⟨(12331 / 10), (12349 / 10)⟩, .inl ⟨0, 616⟩⟩,
  ⟨⟨(12349 / 10), (12351 / 10)⟩, .inl ⟨1, 978⟩⟩,
  ⟨⟨(12351 / 10), (12369 / 10)⟩, .inl ⟨0, 617⟩⟩,
  ⟨⟨(12369 / 10), (12371 / 10)⟩, .inl ⟨1, 979⟩⟩,
  ⟨⟨(12371 / 10), (12389 / 10)⟩, .inl ⟨0, 618⟩⟩,
  ⟨⟨(12389 / 10), (12391 / 10)⟩, .inl ⟨1, 981⟩⟩,
  ⟨⟨(12391 / 10), (12409 / 10)⟩, .inl ⟨0, 619⟩⟩,
  ⟨⟨(12409 / 10), (9834375000000000000 / 7924812503605781)⟩, .inl ⟨1, 982⟩⟩,
  ⟨⟨(9834375000000000000 / 7924812503605781), (12411 / 10)⟩, .inl ⟨2, 1440⟩⟩,
  ⟨⟨(12411 / 10), (12429 / 10)⟩, .inl ⟨0, 620⟩⟩,
  ⟨⟨(12429 / 10), (12431 / 10)⟩, .inl ⟨1, 984⟩⟩,
  ⟨⟨(12431 / 10), (12449 / 10)⟩, .inl ⟨0, 621⟩⟩,
  ⟨⟨(12449 / 10), (197312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1444⟩⟩,
  ⟨⟨(197312500000000000000 / 158496250072115617), (12451 / 10)⟩, .inl ⟨1, 986⟩⟩,
  ⟨⟨(12451 / 10), (12469 / 10)⟩, .inl ⟨0, 622⟩⟩,
  ⟨⟨(12469 / 10), (12471 / 10)⟩, .inl ⟨1, 987⟩⟩,
  ⟨⟨(12471 / 10), (12489 / 10)⟩, .inl ⟨0, 623⟩⟩,
  ⟨⟨(12489 / 10), (12491 / 10)⟩, .inl ⟨1, 989⟩⟩,
  ⟨⟨(12491 / 10), (12509 / 10)⟩, .inl ⟨0, 624⟩⟩,
  ⟨⟨(12509 / 10), (9914375000000000000 / 7924812503605781)⟩, .inl ⟨1, 990⟩⟩,
  ⟨⟨(9914375000000000000 / 7924812503605781), (198291079232611926091 / 158496250072115620)⟩, .inr ⟨false, 625, 991, 1452⟩⟩,
  ⟨⟨(198291079232611926091 / 158496250072115620), (158633579232611926091 / 126797000057692496)⟩, .inr ⟨false, 625, 991, 1452⟩⟩,
  ⟨⟨(158633579232611926091 / 126797000057692496), (6345346748537088969731 / 5071880002307699840)⟩, .inr ⟨true, 625, 991, 1452⟩⟩,
  ⟨⟨(6345346748537088969731 / 5071880002307699840), (3172675163884850447911 / 2535940001153849920)⟩, .inr ⟨false, 625, 991, 1452⟩⟩,
  ⟨⟨(3172675163884850447911 / 2535940001153849920), (1586339371558731187001 / 1267970000576924960)⟩, .inr ⟨false, 625, 991, 1452⟩⟩,
  ⟨⟨(1586339371558731187001 / 1267970000576924960), (396585737697835778273 / 316992500144231240)⟩, .inr ⟨false, 625, 991, 1452⟩⟩,
  ⟨⟨(396585737697835778273 / 316992500144231240), (12511 / 10)⟩, .inr ⟨false, 625, 991, 1452⟩⟩,
  ⟨⟨(12511 / 10), (12529 / 10)⟩, .inl ⟨0, 625⟩⟩,
  ⟨⟨(12529 / 10), (12531 / 10)⟩, .inl ⟨1, 992⟩⟩,
  ⟨⟨(12531 / 10), (12549 / 10)⟩, .inl ⟨0, 626⟩⟩,
  ⟨⟨(12549 / 10), (198912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1456⟩⟩,
  ⟨⟨(198912500000000000000 / 158496250072115617), (12551 / 10)⟩, .inl ⟨1, 994⟩⟩,
  ⟨⟨(12551 / 10), (12569 / 10)⟩, .inl ⟨0, 627⟩⟩,
  ⟨⟨(12569 / 10), (12571 / 10)⟩, .inl ⟨1, 995⟩⟩,
  ⟨⟨(12571 / 10), (12589 / 10)⟩, .inl ⟨0, 628⟩⟩,
  ⟨⟨(12589 / 10), (12591 / 10)⟩, .inl ⟨1, 997⟩⟩,
  ⟨⟨(12591 / 10), (12609 / 10)⟩, .inl ⟨0, 629⟩⟩,
  ⟨⟨(12609 / 10), (12611 / 10)⟩, .inl ⟨1, 998⟩⟩,
  ⟨⟨(12611 / 10), (12629 / 10)⟩, .inl ⟨0, 630⟩⟩,
  ⟨⟨(12629 / 10), (12631 / 10)⟩, .inl ⟨1, 1000⟩⟩,
  ⟨⟨(12631 / 10), (12649 / 10)⟩, .inl ⟨0, 631⟩⟩,
  ⟨⟨(12649 / 10), (10024375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1001⟩⟩,
  ⟨⟨(10024375000000000000 / 7924812503605781), (2327631861588870135499687500000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨false, 632, 1002, 1468⟩⟩,
  ⟨⟨(2327631861588870135499687500000000000 / 1840084479883691929272417322962973), (2327653895073980065409843750000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨false, 632, 1002, 1468⟩⟩,
  ⟨⟨(2327653895073980065409843750000000000 / 1840084479883691929272417322962973), (2327664911816535030364921875000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨true, 632, 1002, 1468⟩⟩,
  ⟨⟨(2327664911816535030364921875000000000 / 1840084479883691929272417322962973), (293720000000000000000 / 232192809488736233)⟩, .inr ⟨false, 632, 1002, 1468⟩⟩,
  ⟨⟨(293720000000000000000 / 232192809488736233), (200512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1468⟩⟩,
  ⟨⟨(200512500000000000000 / 158496250072115617), (12651 / 10)⟩, .inl ⟨1, 1002⟩⟩,
  ⟨⟨(12651 / 10), (12669 / 10)⟩, .inl ⟨0, 632⟩⟩,
  ⟨⟨(12669 / 10), (12671 / 10)⟩, .inl ⟨1, 1003⟩⟩,
  ⟨⟨(12671 / 10), (12689 / 10)⟩, .inl ⟨0, 633⟩⟩,
  ⟨⟨(12689 / 10), (12691 / 10)⟩, .inl ⟨1, 1005⟩⟩,
  ⟨⟨(12691 / 10), (12709 / 10)⟩, .inl ⟨0, 634⟩⟩,
  ⟨⟨(12709 / 10), (12711 / 10)⟩, .inl ⟨1, 1006⟩⟩,
  ⟨⟨(12711 / 10), (12729 / 10)⟩, .inl ⟨0, 635⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart10_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (12729 / 10) (14011 / 10) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(12729 / 10), (12731 / 10)⟩, .inl ⟨1, 1008⟩⟩,
  ⟨⟨(12731 / 10), (12749 / 10)⟩, .inl ⟨0, 636⟩⟩,
  ⟨⟨(12749 / 10), (10104375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1009⟩⟩,
  ⟨⟨(10104375000000000000 / 7924812503605781), (12751 / 10)⟩, .inl ⟨2, 1479⟩⟩,
  ⟨⟨(12751 / 10), (12769 / 10)⟩, .inl ⟨0, 637⟩⟩,
  ⟨⟨(12769 / 10), (12771 / 10)⟩, .inl ⟨1, 1011⟩⟩,
  ⟨⟨(12771 / 10), (12789 / 10)⟩, .inl ⟨0, 638⟩⟩,
  ⟨⟨(12789 / 10), (202712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1484⟩⟩,
  ⟨⟨(202712500000000000000 / 158496250072115617), (12791 / 10)⟩, .inl ⟨1, 1013⟩⟩,
  ⟨⟨(12791 / 10), (12809 / 10)⟩, .inl ⟨0, 639⟩⟩,
  ⟨⟨(12809 / 10), (12811 / 10)⟩, .inl ⟨1, 1014⟩⟩,
  ⟨⟨(12811 / 10), (12829 / 10)⟩, .inl ⟨0, 640⟩⟩,
  ⟨⟨(12829 / 10), (12831 / 10)⟩, .inl ⟨1, 1016⟩⟩,
  ⟨⟨(12831 / 10), (12849 / 10)⟩, .inl ⟨0, 641⟩⟩,
  ⟨⟨(12849 / 10), (12851 / 10)⟩, .inl ⟨1, 1017⟩⟩,
  ⟨⟨(12851 / 10), (12869 / 10)⟩, .inl ⟨0, 642⟩⟩,
  ⟨⟨(12869 / 10), (12871 / 10)⟩, .inl ⟨1, 1019⟩⟩,
  ⟨⟨(12871 / 10), (12889 / 10)⟩, .inl ⟨0, 643⟩⟩,
  ⟨⟨(12889 / 10), (10214375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1020⟩⟩,
  ⟨⟨(10214375000000000000 / 7924812503605781), (74820000000000000000 / 58048202372184059)⟩, .inl ⟨2, 1495⟩⟩,
  ⟨⟨(74820000000000000000 / 58048202372184059), (11859331388781273009188750000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 644, 1021, 1496⟩⟩,
  ⟨⟨(11859331388781273009188750000000000000 / 9200422399418459591089667052349403), (11859652367974064281813125000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨true, 644, 1021, 1496⟩⟩,
  ⟨⟨(11859652367974064281813125000000000000 / 9200422399418459591089667052349403), (204312500000000000000 / 158496250072115617)⟩, .inr ⟨false, 644, 1021, 1496⟩⟩,
  ⟨⟨(204312500000000000000 / 158496250072115617), (12891 / 10)⟩, .inl ⟨1, 1021⟩⟩,
  ⟨⟨(12891 / 10), (12909 / 10)⟩, .inl ⟨0, 644⟩⟩,
  ⟨⟨(12909 / 10), (12911 / 10)⟩, .inl ⟨1, 1022⟩⟩,
  ⟨⟨(12911 / 10), (12929 / 10)⟩, .inl ⟨0, 645⟩⟩,
  ⟨⟨(12929 / 10), (12931 / 10)⟩, .inl ⟨1, 1024⟩⟩,
  ⟨⟨(12931 / 10), (12949 / 10)⟩, .inl ⟨0, 646⟩⟩,
  ⟨⟨(12949 / 10), (12951 / 10)⟩, .inl ⟨1, 1025⟩⟩,
  ⟨⟨(12951 / 10), (12969 / 10)⟩, .inl ⟨0, 647⟩⟩,
  ⟨⟨(12969 / 10), (12971 / 10)⟩, .inl ⟨1, 1027⟩⟩,
  ⟨⟨(12971 / 10), (12989 / 10)⟩, .inl ⟨0, 648⟩⟩,
  ⟨⟨(12989 / 10), (1470625000000000000 / 1132116071943683)⟩, .inl ⟨1, 1028⟩⟩,
  ⟨⟨(1470625000000000000 / 1132116071943683), (12991 / 10)⟩, .inl ⟨2, 1507⟩⟩,
  ⟨⟨(12991 / 10), (13009 / 10)⟩, .inl ⟨0, 649⟩⟩,
  ⟨⟨(13009 / 10), (13011 / 10)⟩, .inl ⟨1, 1030⟩⟩,
  ⟨⟨(13011 / 10), (13029 / 10)⟩, .inl ⟨0, 650⟩⟩,
  ⟨⟨(13029 / 10), (206512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1512⟩⟩,
  ⟨⟨(206512500000000000000 / 158496250072115617), (13031 / 10)⟩, .inl ⟨1, 1032⟩⟩,
  ⟨⟨(13031 / 10), (13049 / 10)⟩, .inl ⟨0, 651⟩⟩,
  ⟨⟨(13049 / 10), (13051 / 10)⟩, .inl ⟨1, 1033⟩⟩,
  ⟨⟨(13051 / 10), (13069 / 10)⟩, .inl ⟨0, 652⟩⟩,
  ⟨⟨(13069 / 10), (13071 / 10)⟩, .inl ⟨1, 1035⟩⟩,
  ⟨⟨(13071 / 10), (13089 / 10)⟩, .inl ⟨0, 653⟩⟩,
  ⟨⟨(13089 / 10), (13091 / 10)⟩, .inl ⟨1, 1036⟩⟩,
  ⟨⟨(13091 / 10), (13109 / 10)⟩, .inl ⟨0, 654⟩⟩,
  ⟨⟨(13109 / 10), (13111 / 10)⟩, .inl ⟨1, 1038⟩⟩,
  ⟨⟨(13111 / 10), (13129 / 10)⟩, .inl ⟨0, 655⟩⟩,
  ⟨⟨(13129 / 10), (208112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1523⟩⟩,
  ⟨⟨(208112500000000000000 / 158496250072115617), (13131 / 10)⟩, .inl ⟨1, 1040⟩⟩,
  ⟨⟨(13131 / 10), (13149 / 10)⟩, .inl ⟨0, 656⟩⟩,
  ⟨⟨(13149 / 10), (13151 / 10)⟩, .inl ⟨1, 1041⟩⟩,
  ⟨⟨(13151 / 10), (13169 / 10)⟩, .inl ⟨0, 657⟩⟩,
  ⟨⟨(13169 / 10), (13171 / 10)⟩, .inl ⟨1, 1043⟩⟩,
  ⟨⟨(13171 / 10), (13189 / 10)⟩, .inl ⟨0, 658⟩⟩,
  ⟨⟨(13189 / 10), (13191 / 10)⟩, .inl ⟨1, 1044⟩⟩,
  ⟨⟨(13191 / 10), (13209 / 10)⟩, .inl ⟨0, 659⟩⟩,
  ⟨⟨(13209 / 10), (13211 / 10)⟩, .inl ⟨1, 1046⟩⟩,
  ⟨⟨(13211 / 10), (13229 / 10)⟩, .inl ⟨0, 660⟩⟩,
  ⟨⟨(13229 / 10), (10484375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1047⟩⟩,
  ⟨⟨(10484375000000000000 / 7924812503605781), (13231 / 10)⟩, .inl ⟨2, 1535⟩⟩,
  ⟨⟨(13231 / 10), (13249 / 10)⟩, .inl ⟨0, 661⟩⟩,
  ⟨⟨(13249 / 10), (13251 / 10)⟩, .inl ⟨1, 1049⟩⟩,
  ⟨⟨(13251 / 10), (13269 / 10)⟩, .inl ⟨0, 662⟩⟩,
  ⟨⟨(13269 / 10), (4206211742206902121973 / 3169925001442312340)⟩, .inr ⟨false, 663, 1051, 1540⟩⟩,
  ⟨⟨(4206211742206902121973 / 3169925001442312340), (8412461742206902121973 / 6339850002884624680)⟩, .inr ⟨false, 663, 1051, 1540⟩⟩,
  ⟨⟨(8412461742206902121973 / 6339850002884624680), (210312500000000000000 / 158496250072115617)⟩, .inr ⟨true, 663, 1051, 1540⟩⟩,
  ⟨⟨(210312500000000000000 / 158496250072115617), (13271 / 10)⟩, .inl ⟨1, 1051⟩⟩,
  ⟨⟨(13271 / 10), (13289 / 10)⟩, .inl ⟨0, 663⟩⟩,
  ⟨⟨(13289 / 10), (13291 / 10)⟩, .inl ⟨1, 1052⟩⟩,
  ⟨⟨(13291 / 10), (13309 / 10)⟩, .inl ⟨0, 664⟩⟩,
  ⟨⟨(13309 / 10), (13311 / 10)⟩, .inl ⟨1, 1054⟩⟩,
  ⟨⟨(13311 / 10), (13329 / 10)⟩, .inl ⟨0, 665⟩⟩,
  ⟨⟨(13329 / 10), (10564375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1055⟩⟩,
  ⟨⟨(10564375000000000000 / 7924812503605781), (13331 / 10)⟩, .inl ⟨2, 1547⟩⟩,
  ⟨⟨(13331 / 10), (13349 / 10)⟩, .inl ⟨0, 666⟩⟩,
  ⟨⟨(13349 / 10), (13351 / 10)⟩, .inl ⟨1, 1057⟩⟩,
  ⟨⟨(13351 / 10), (13369 / 10)⟩, .inl ⟨0, 667⟩⟩,
  ⟨⟨(13369 / 10), (211912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1551⟩⟩,
  ⟨⟨(211912500000000000000 / 158496250072115617), (13371 / 10)⟩, .inl ⟨1, 1059⟩⟩,
  ⟨⟨(13371 / 10), (13389 / 10)⟩, .inl ⟨0, 668⟩⟩,
  ⟨⟨(13389 / 10), (13391 / 10)⟩, .inl ⟨1, 1060⟩⟩,
  ⟨⟨(13391 / 10), (13409 / 10)⟩, .inl ⟨0, 669⟩⟩,
  ⟨⟨(13409 / 10), (13411 / 10)⟩, .inl ⟨1, 1062⟩⟩,
  ⟨⟨(13411 / 10), (13429 / 10)⟩, .inl ⟨0, 670⟩⟩,
  ⟨⟨(13429 / 10), (13431 / 10)⟩, .inl ⟨1, 1063⟩⟩,
  ⟨⟨(13431 / 10), (13449 / 10)⟩, .inl ⟨0, 671⟩⟩,
  ⟨⟨(13449 / 10), (13451 / 10)⟩, .inl ⟨1, 1065⟩⟩,
  ⟨⟨(13451 / 10), (13469 / 10)⟩, .inl ⟨0, 672⟩⟩,
  ⟨⟨(13469 / 10), (10674375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1066⟩⟩,
  ⟨⟨(10674375000000000000 / 7924812503605781), (13471 / 10)⟩, .inl ⟨2, 1563⟩⟩,
  ⟨⟨(13471 / 10), (13489 / 10)⟩, .inl ⟨0, 673⟩⟩,
  ⟨⟨(13489 / 10), (13491 / 10)⟩, .inl ⟨1, 1068⟩⟩,
  ⟨⟨(13491 / 10), (13509 / 10)⟩, .inl ⟨0, 674⟩⟩,
  ⟨⟨(13509 / 10), (13511 / 10)⟩, .inl ⟨1, 1070⟩⟩,
  ⟨⟨(13511 / 10), (13529 / 10)⟩, .inl ⟨0, 675⟩⟩,
  ⟨⟨(13529 / 10), (13531 / 10)⟩, .inl ⟨1, 1071⟩⟩,
  ⟨⟨(13531 / 10), (13549 / 10)⟩, .inl ⟨0, 676⟩⟩,
  ⟨⟨(13549 / 10), (13551 / 10)⟩, .inl ⟨1, 1073⟩⟩,
  ⟨⟨(13551 / 10), (13569 / 10)⟩, .inl ⟨0, 677⟩⟩,
  ⟨⟨(13569 / 10), (10754375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1074⟩⟩,
  ⟨⟨(10754375000000000000 / 7924812503605781), (430178880486434053951 / 316992500144231240)⟩, .inr ⟨false, 678, 1075, 1575⟩⟩,
  ⟨⟨(430178880486434053951 / 316992500144231240), (215091380486434053951 / 158496250072115620)⟩, .inr ⟨true, 678, 1075, 1575⟩⟩,
  ⟨⟨(215091380486434053951 / 158496250072115620), (13571 / 10)⟩, .inr ⟨false, 678, 1075, 1575⟩⟩,
  ⟨⟨(13571 / 10), (13589 / 10)⟩, .inl ⟨0, 678⟩⟩,
  ⟨⟨(13589 / 10), (13591 / 10)⟩, .inl ⟨1, 1076⟩⟩,
  ⟨⟨(13591 / 10), (13609 / 10)⟩, .inl ⟨0, 679⟩⟩,
  ⟨⟨(13609 / 10), (215712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1579⟩⟩,
  ⟨⟨(215712500000000000000 / 158496250072115617), (13611 / 10)⟩, .inl ⟨1, 1078⟩⟩,
  ⟨⟨(13611 / 10), (13629 / 10)⟩, .inl ⟨0, 680⟩⟩,
  ⟨⟨(13629 / 10), (13631 / 10)⟩, .inl ⟨1, 1079⟩⟩,
  ⟨⟨(13631 / 10), (13649 / 10)⟩, .inl ⟨0, 681⟩⟩,
  ⟨⟨(13649 / 10), (13651 / 10)⟩, .inl ⟨1, 1081⟩⟩,
  ⟨⟨(13651 / 10), (13669 / 10)⟩, .inl ⟨0, 682⟩⟩,
  ⟨⟨(13669 / 10), (13671 / 10)⟩, .inl ⟨1, 1082⟩⟩,
  ⟨⟨(13671 / 10), (13689 / 10)⟩, .inl ⟨0, 683⟩⟩,
  ⟨⟨(13689 / 10), (13691 / 10)⟩, .inl ⟨1, 1084⟩⟩,
  ⟨⟨(13691 / 10), (13709 / 10)⟩, .inl ⟨0, 684⟩⟩,
  ⟨⟨(13709 / 10), (10864375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1085⟩⟩,
  ⟨⟨(10864375000000000000 / 7924812503605781), (217312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1591⟩⟩,
  ⟨⟨(217312500000000000000 / 158496250072115617), (13711 / 10)⟩, .inl ⟨1, 1086⟩⟩,
  ⟨⟨(13711 / 10), (13729 / 10)⟩, .inl ⟨0, 685⟩⟩,
  ⟨⟨(13729 / 10), (13731 / 10)⟩, .inl ⟨1, 1087⟩⟩,
  ⟨⟨(13731 / 10), (13749 / 10)⟩, .inl ⟨0, 686⟩⟩,
  ⟨⟨(13749 / 10), (13751 / 10)⟩, .inl ⟨1, 1089⟩⟩,
  ⟨⟨(13751 / 10), (13769 / 10)⟩, .inl ⟨0, 687⟩⟩,
  ⟨⟨(13769 / 10), (13771 / 10)⟩, .inl ⟨1, 1090⟩⟩,
  ⟨⟨(13771 / 10), (13789 / 10)⟩, .inl ⟨0, 688⟩⟩,
  ⟨⟨(13789 / 10), (13791 / 10)⟩, .inl ⟨1, 1092⟩⟩,
  ⟨⟨(13791 / 10), (13809 / 10)⟩, .inl ⟨0, 689⟩⟩,
  ⟨⟨(13809 / 10), (10944375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1093⟩⟩,
  ⟨⟨(10944375000000000000 / 7924812503605781), (80170000000000000000 / 58048202372184059)⟩, .inl ⟨2, 1602⟩⟩,
  ⟨⟨(80170000000000000000 / 58048202372184059), (13811 / 10)⟩, .inr ⟨false, 690, 1094, 1603⟩⟩,
  ⟨⟨(13811 / 10), (13829 / 10)⟩, .inl ⟨0, 690⟩⟩,
  ⟨⟨(13829 / 10), (13831 / 10)⟩, .inl ⟨1, 1095⟩⟩,
  ⟨⟨(13831 / 10), (13849 / 10)⟩, .inl ⟨0, 691⟩⟩,
  ⟨⟨(13849 / 10), (219512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1607⟩⟩,
  ⟨⟨(219512500000000000000 / 158496250072115617), (13851 / 10)⟩, .inl ⟨1, 1097⟩⟩,
  ⟨⟨(13851 / 10), (13869 / 10)⟩, .inl ⟨0, 692⟩⟩,
  ⟨⟨(13869 / 10), (13871 / 10)⟩, .inl ⟨1, 1098⟩⟩,
  ⟨⟨(13871 / 10), (13889 / 10)⟩, .inl ⟨0, 693⟩⟩,
  ⟨⟨(13889 / 10), (13891 / 10)⟩, .inl ⟨1, 1100⟩⟩,
  ⟨⟨(13891 / 10), (13909 / 10)⟩, .inl ⟨0, 694⟩⟩,
  ⟨⟨(13909 / 10), (13911 / 10)⟩, .inl ⟨1, 1101⟩⟩,
  ⟨⟨(13911 / 10), (13929 / 10)⟩, .inl ⟨0, 695⟩⟩,
  ⟨⟨(13929 / 10), (13931 / 10)⟩, .inl ⟨1, 1103⟩⟩,
  ⟨⟨(13931 / 10), (13949 / 10)⟩, .inl ⟨0, 696⟩⟩,
  ⟨⟨(13949 / 10), (11054375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1104⟩⟩,
  ⟨⟨(11054375000000000000 / 7924812503605781), (2566875827280016588594687500000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨false, 697, 1105, 1619⟩⟩,
  ⟨⟨(2566875827280016588594687500000000000 / 1840084479883691929272417322962973), (2566940546724000585057343750000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨true, 697, 1105, 1619⟩⟩,
  ⟨⟨(2566940546724000585057343750000000000 / 1840084479883691929272417322962973), (323920000000000000000 / 232192809488736233)⟩, .inr ⟨false, 697, 1105, 1619⟩⟩,
  ⟨⟨(323920000000000000000 / 232192809488736233), (221112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1619⟩⟩,
  ⟨⟨(221112500000000000000 / 158496250072115617), (13951 / 10)⟩, .inl ⟨1, 1105⟩⟩,
  ⟨⟨(13951 / 10), (13969 / 10)⟩, .inl ⟨0, 697⟩⟩,
  ⟨⟨(13969 / 10), (13971 / 10)⟩, .inl ⟨1, 1106⟩⟩,
  ⟨⟨(13971 / 10), (13989 / 10)⟩, .inl ⟨0, 698⟩⟩,
  ⟨⟨(13989 / 10), (13991 / 10)⟩, .inl ⟨1, 1108⟩⟩,
  ⟨⟨(13991 / 10), (14009 / 10)⟩, .inl ⟨0, 699⟩⟩,
  ⟨⟨(14009 / 10), (14011 / 10)⟩, .inl ⟨1, 1109⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart11_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (14011 / 10) (14030754101010823124988125000000000000 / 9200422399418459591089667052349403) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(14011 / 10), (14029 / 10)⟩, .inl ⟨0, 700⟩⟩,
  ⟨⟨(14029 / 10), (14031 / 10)⟩, .inl ⟨1, 1111⟩⟩,
  ⟨⟨(14031 / 10), (14049 / 10)⟩, .inl ⟨0, 701⟩⟩,
  ⟨⟨(14049 / 10), (1590625000000000000 / 1132116071943683)⟩, .inl ⟨1, 1112⟩⟩,
  ⟨⟨(1590625000000000000 / 1132116071943683), (14051 / 10)⟩, .inl ⟨2, 1630⟩⟩,
  ⟨⟨(14051 / 10), (14069 / 10)⟩, .inl ⟨0, 702⟩⟩,
  ⟨⟨(14069 / 10), (14071 / 10)⟩, .inl ⟨1, 1114⟩⟩,
  ⟨⟨(14071 / 10), (14089 / 10)⟩, .inl ⟨0, 703⟩⟩,
  ⟨⟨(14089 / 10), (223312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1635⟩⟩,
  ⟨⟨(223312500000000000000 / 158496250072115617), (14091 / 10)⟩, .inl ⟨1, 1116⟩⟩,
  ⟨⟨(14091 / 10), (14109 / 10)⟩, .inl ⟨0, 704⟩⟩,
  ⟨⟨(14109 / 10), (14111 / 10)⟩, .inl ⟨1, 1117⟩⟩,
  ⟨⟨(14111 / 10), (14129 / 10)⟩, .inl ⟨0, 705⟩⟩,
  ⟨⟨(14129 / 10), (14131 / 10)⟩, .inl ⟨1, 1119⟩⟩,
  ⟨⟨(14131 / 10), (14149 / 10)⟩, .inl ⟨0, 706⟩⟩,
  ⟨⟨(14149 / 10), (11214375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1120⟩⟩,
  ⟨⟨(11214375000000000000 / 7924812503605781), (14151 / 10)⟩, .inl ⟨2, 1642⟩⟩,
  ⟨⟨(14151 / 10), (14169 / 10)⟩, .inl ⟨0, 707⟩⟩,
  ⟨⟨(14169 / 10), (14171 / 10)⟩, .inl ⟨1, 1122⟩⟩,
  ⟨⟨(14171 / 10), (14189 / 10)⟩, .inl ⟨0, 708⟩⟩,
  ⟨⟨(14189 / 10), (82370000000000000000 / 58048202372184059)⟩, .inl ⟨2, 1646⟩⟩,
  ⟨⟨(82370000000000000000 / 58048202372184059), (13055443667838584321676875000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 709, 1124, 1647⟩⟩,
  ⟨⟨(13055443667838584321676875000000000000 / 9200422399418459591089667052349403), (13055470555188189559023593750000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 709, 1124, 1647⟩⟩,
  ⟨⟨(13055470555188189559023593750000000000 / 9200422399418459591089667052349403), (13055497442537794796370312500000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨true, 709, 1124, 1647⟩⟩,
  ⟨⟨(13055497442537794796370312500000000000 / 9200422399418459591089667052349403), (13055551217237005271063750000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 709, 1124, 1647⟩⟩,
  ⟨⟨(13055551217237005271063750000000000000 / 9200422399418459591089667052349403), (224912500000000000000 / 158496250072115617)⟩, .inr ⟨false, 709, 1124, 1647⟩⟩,
  ⟨⟨(224912500000000000000 / 158496250072115617), (14191 / 10)⟩, .inl ⟨1, 1124⟩⟩,
  ⟨⟨(14191 / 10), (14209 / 10)⟩, .inl ⟨0, 709⟩⟩,
  ⟨⟨(14209 / 10), (14211 / 10)⟩, .inl ⟨1, 1125⟩⟩,
  ⟨⟨(14211 / 10), (14229 / 10)⟩, .inl ⟨0, 710⟩⟩,
  ⟨⟨(14229 / 10), (14231 / 10)⟩, .inl ⟨1, 1127⟩⟩,
  ⟨⟨(14231 / 10), (14249 / 10)⟩, .inl ⟨0, 711⟩⟩,
  ⟨⟨(14249 / 10), (14251 / 10)⟩, .inl ⟨1, 1128⟩⟩,
  ⟨⟨(14251 / 10), (14269 / 10)⟩, .inl ⟨0, 712⟩⟩,
  ⟨⟨(14269 / 10), (14271 / 10)⟩, .inl ⟨1, 1130⟩⟩,
  ⟨⟨(14271 / 10), (14289 / 10)⟩, .inl ⟨0, 713⟩⟩,
  ⟨⟨(14289 / 10), (11324375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1131⟩⟩,
  ⟨⟨(11324375000000000000 / 7924812503605781), (14291 / 10)⟩, .inl ⟨2, 1658⟩⟩,
  ⟨⟨(14291 / 10), (14309 / 10)⟩, .inl ⟨0, 714⟩⟩,
  ⟨⟨(14309 / 10), (14311 / 10)⟩, .inl ⟨1, 1133⟩⟩,
  ⟨⟨(14311 / 10), (14329 / 10)⟩, .inl ⟨0, 715⟩⟩,
  ⟨⟨(14329 / 10), (227112500000000000000 / 158496250072115617)⟩, .inr ⟨true, 716, 1135, 1663⟩⟩,
  ⟨⟨(227112500000000000000 / 158496250072115617), (14331 / 10)⟩, .inl ⟨1, 1135⟩⟩,
  ⟨⟨(14331 / 10), (14349 / 10)⟩, .inl ⟨0, 716⟩⟩,
  ⟨⟨(14349 / 10), (14351 / 10)⟩, .inl ⟨1, 1136⟩⟩,
  ⟨⟨(14351 / 10), (14369 / 10)⟩, .inl ⟨0, 717⟩⟩,
  ⟨⟨(14369 / 10), (14371 / 10)⟩, .inl ⟨1, 1138⟩⟩,
  ⟨⟨(14371 / 10), (14389 / 10)⟩, .inl ⟨0, 718⟩⟩,
  ⟨⟨(14389 / 10), (11404375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1139⟩⟩,
  ⟨⟨(11404375000000000000 / 7924812503605781), (14391 / 10)⟩, .inl ⟨2, 1670⟩⟩,
  ⟨⟨(14391 / 10), (14409 / 10)⟩, .inl ⟨0, 719⟩⟩,
  ⟨⟨(14409 / 10), (14411 / 10)⟩, .inl ⟨1, 1141⟩⟩,
  ⟨⟨(14411 / 10), (14429 / 10)⟩, .inl ⟨0, 720⟩⟩,
  ⟨⟨(14429 / 10), (228712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1674⟩⟩,
  ⟨⟨(228712500000000000000 / 158496250072115617), (14431 / 10)⟩, .inl ⟨1, 1143⟩⟩,
  ⟨⟨(14431 / 10), (14449 / 10)⟩, .inl ⟨0, 721⟩⟩,
  ⟨⟨(14449 / 10), (14451 / 10)⟩, .inl ⟨1, 1144⟩⟩,
  ⟨⟨(14451 / 10), (14469 / 10)⟩, .inl ⟨0, 722⟩⟩,
  ⟨⟨(14469 / 10), (14471 / 10)⟩, .inl ⟨1, 1146⟩⟩,
  ⟨⟨(14471 / 10), (14489 / 10)⟩, .inl ⟨0, 723⟩⟩,
  ⟨⟨(14489 / 10), (14491 / 10)⟩, .inl ⟨1, 1147⟩⟩,
  ⟨⟨(14491 / 10), (14509 / 10)⟩, .inl ⟨0, 724⟩⟩,
  ⟨⟨(14509 / 10), (14511 / 10)⟩, .inl ⟨1, 1149⟩⟩,
  ⟨⟨(14511 / 10), (14529 / 10)⟩, .inl ⟨0, 725⟩⟩,
  ⟨⟨(14529 / 10), (11514375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1150⟩⟩,
  ⟨⟨(11514375000000000000 / 7924812503605781), (14531 / 10)⟩, .inl ⟨2, 1686⟩⟩,
  ⟨⟨(14531 / 10), (14549 / 10)⟩, .inl ⟨0, 726⟩⟩,
  ⟨⟨(14549 / 10), (14551 / 10)⟩, .inl ⟨1, 1152⟩⟩,
  ⟨⟨(14551 / 10), (14569 / 10)⟩, .inl ⟨0, 727⟩⟩,
  ⟨⟨(14569 / 10), (14571 / 10)⟩, .inl ⟨1, 1154⟩⟩,
  ⟨⟨(14571 / 10), (14589 / 10)⟩, .inl ⟨0, 728⟩⟩,
  ⟨⟨(14589 / 10), (14591 / 10)⟩, .inl ⟨1, 1155⟩⟩,
  ⟨⟨(14591 / 10), (14609 / 10)⟩, .inl ⟨0, 729⟩⟩,
  ⟨⟨(14609 / 10), (14611 / 10)⟩, .inl ⟨1, 1157⟩⟩,
  ⟨⟨(14611 / 10), (14629 / 10)⟩, .inl ⟨0, 730⟩⟩,
  ⟨⟨(14629 / 10), (11594375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1158⟩⟩,
  ⟨⟨(11594375000000000000 / 7924812503605781), (339720000000000000000 / 232192809488736233)⟩, .inr ⟨false, 731, 1159, 1698⟩⟩,
  ⟨⟨(339720000000000000000 / 232192809488736233), (14631 / 10)⟩, .inl ⟨2, 1698⟩⟩,
  ⟨⟨(14631 / 10), (14649 / 10)⟩, .inl ⟨0, 731⟩⟩,
  ⟨⟨(14649 / 10), (14651 / 10)⟩, .inl ⟨1, 1160⟩⟩,
  ⟨⟨(14651 / 10), (14669 / 10)⟩, .inl ⟨0, 732⟩⟩,
  ⟨⟨(14669 / 10), (232512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1702⟩⟩,
  ⟨⟨(232512500000000000000 / 158496250072115617), (14671 / 10)⟩, .inl ⟨1, 1162⟩⟩,
  ⟨⟨(14671 / 10), (14689 / 10)⟩, .inl ⟨0, 733⟩⟩,
  ⟨⟨(14689 / 10), (14691 / 10)⟩, .inl ⟨1, 1163⟩⟩,
  ⟨⟨(14691 / 10), (14709 / 10)⟩, .inl ⟨0, 734⟩⟩,
  ⟨⟨(14709 / 10), (14711 / 10)⟩, .inl ⟨1, 1165⟩⟩,
  ⟨⟨(14711 / 10), (14729 / 10)⟩, .inl ⟨0, 735⟩⟩,
  ⟨⟨(14729 / 10), (14731 / 10)⟩, .inl ⟨1, 1166⟩⟩,
  ⟨⟨(14731 / 10), (14749 / 10)⟩, .inl ⟨0, 736⟩⟩,
  ⟨⟨(14749 / 10), (14751 / 10)⟩, .inl ⟨1, 1168⟩⟩,
  ⟨⟨(14751 / 10), (14769 / 10)⟩, .inl ⟨0, 737⟩⟩,
  ⟨⟨(14769 / 10), (11704375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1169⟩⟩,
  ⟨⟨(11704375000000000000 / 7924812503605781), (234112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1714⟩⟩,
  ⟨⟨(234112500000000000000 / 158496250072115617), (14771 / 10)⟩, .inl ⟨1, 1170⟩⟩,
  ⟨⟨(14771 / 10), (14789 / 10)⟩, .inl ⟨0, 738⟩⟩,
  ⟨⟨(14789 / 10), (14791 / 10)⟩, .inl ⟨1, 1171⟩⟩,
  ⟨⟨(14791 / 10), (14809 / 10)⟩, .inl ⟨0, 739⟩⟩,
  ⟨⟨(14809 / 10), (14811 / 10)⟩, .inl ⟨1, 1173⟩⟩,
  ⟨⟨(14811 / 10), (14829 / 10)⟩, .inl ⟨0, 740⟩⟩,
  ⟨⟨(14829 / 10), (14831 / 10)⟩, .inl ⟨1, 1174⟩⟩,
  ⟨⟨(14831 / 10), (14849 / 10)⟩, .inl ⟨0, 741⟩⟩,
  ⟨⟨(14849 / 10), (14851 / 10)⟩, .inl ⟨1, 1176⟩⟩,
  ⟨⟨(14851 / 10), (14869 / 10)⟩, .inl ⟨0, 742⟩⟩,
  ⟨⟨(14869 / 10), (11784375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1177⟩⟩,
  ⟨⟨(11784375000000000000 / 7924812503605781), (86320000000000000000 / 58048202372184059)⟩, .inl ⟨2, 1725⟩⟩,
  ⟨⟨(86320000000000000000 / 58048202372184059), (1726434817476749141389 / 1160964047443681180)⟩, .inr ⟨false, 743, 1178, 1726⟩⟩,
  ⟨⟨(1726434817476749141389 / 1160964047443681180), (1973073336755820324643 / 1326816054221349920)⟩, .inr ⟨false, 743, 1178, 1726⟩⟩,
  ⟨⟨(1973073336755820324643 / 1326816054221349920), (1381154817476749141389 / 928771237954944944)⟩, .inr ⟨true, 743, 1178, 1726⟩⟩,
  ⟨⟨(1381154817476749141389 / 928771237954944944), (3452904452430247424167 / 2321928094887362360)⟩, .inr ⟨false, 743, 1178, 1726⟩⟩,
  ⟨⟨(3452904452430247424167 / 2321928094887362360), (14871 / 10)⟩, .inr ⟨false, 743, 1178, 1726⟩⟩,
  ⟨⟨(14871 / 10), (14889 / 10)⟩, .inl ⟨0, 743⟩⟩,
  ⟨⟨(14889 / 10), (14891 / 10)⟩, .inl ⟨1, 1179⟩⟩,
  ⟨⟨(14891 / 10), (14909 / 10)⟩, .inl ⟨0, 744⟩⟩,
  ⟨⟨(14909 / 10), (236312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1730⟩⟩,
  ⟨⟨(236312500000000000000 / 158496250072115617), (14911 / 10)⟩, .inl ⟨1, 1181⟩⟩,
  ⟨⟨(14911 / 10), (14929 / 10)⟩, .inl ⟨0, 745⟩⟩,
  ⟨⟨(14929 / 10), (14931 / 10)⟩, .inl ⟨1, 1182⟩⟩,
  ⟨⟨(14931 / 10), (14949 / 10)⟩, .inl ⟨0, 746⟩⟩,
  ⟨⟨(14949 / 10), (14951 / 10)⟩, .inl ⟨1, 1184⟩⟩,
  ⟨⟨(14951 / 10), (14969 / 10)⟩, .inl ⟨0, 747⟩⟩,
  ⟨⟨(14969 / 10), (14971 / 10)⟩, .inl ⟨1, 1185⟩⟩,
  ⟨⟨(14971 / 10), (14989 / 10)⟩, .inl ⟨0, 748⟩⟩,
  ⟨⟨(14989 / 10), (14991 / 10)⟩, .inl ⟨1, 1187⟩⟩,
  ⟨⟨(14991 / 10), (15009 / 10)⟩, .inl ⟨0, 749⟩⟩,
  ⟨⟨(15009 / 10), (11894375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1188⟩⟩,
  ⟨⟨(11894375000000000000 / 7924812503605781), (2761872001059636912754687500000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨false, 750, 1189, 1742⟩⟩,
  ⟨⟨(2761872001059636912754687500000000000 / 1840084479883691929272417322962973), (2761913827408161853437343750000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨true, 750, 1189, 1742⟩⟩,
  ⟨⟨(2761913827408161853437343750000000000 / 1840084479883691929272417322962973), (348520000000000000000 / 232192809488736233)⟩, .inr ⟨false, 750, 1189, 1742⟩⟩,
  ⟨⟨(348520000000000000000 / 232192809488736233), (237912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1742⟩⟩,
  ⟨⟨(237912500000000000000 / 158496250072115617), (15011 / 10)⟩, .inl ⟨1, 1189⟩⟩,
  ⟨⟨(15011 / 10), (15029 / 10)⟩, .inl ⟨0, 750⟩⟩,
  ⟨⟨(15029 / 10), (15031 / 10)⟩, .inl ⟨1, 1190⟩⟩,
  ⟨⟨(15031 / 10), (15049 / 10)⟩, .inl ⟨0, 751⟩⟩,
  ⟨⟨(15049 / 10), (15051 / 10)⟩, .inl ⟨1, 1192⟩⟩,
  ⟨⟨(15051 / 10), (15069 / 10)⟩, .inl ⟨0, 752⟩⟩,
  ⟨⟨(15069 / 10), (15071 / 10)⟩, .inl ⟨1, 1193⟩⟩,
  ⟨⟨(15071 / 10), (15089 / 10)⟩, .inl ⟨0, 753⟩⟩,
  ⟨⟨(15089 / 10), (15091 / 10)⟩, .inl ⟨1, 1195⟩⟩,
  ⟨⟨(15091 / 10), (15109 / 10)⟩, .inl ⟨0, 754⟩⟩,
  ⟨⟨(15109 / 10), (1710625000000000000 / 1132116071943683)⟩, .inl ⟨1, 1196⟩⟩,
  ⟨⟨(1710625000000000000 / 1132116071943683), (15111 / 10)⟩, .inl ⟨2, 1753⟩⟩,
  ⟨⟨(15111 / 10), (15129 / 10)⟩, .inl ⟨0, 755⟩⟩,
  ⟨⟨(15129 / 10), (15131 / 10)⟩, .inl ⟨1, 1198⟩⟩,
  ⟨⟨(15131 / 10), (15149 / 10)⟩, .inl ⟨0, 756⟩⟩,
  ⟨⟨(15149 / 10), (240112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1758⟩⟩,
  ⟨⟨(240112500000000000000 / 158496250072115617), (15151 / 10)⟩, .inl ⟨1, 1200⟩⟩,
  ⟨⟨(15151 / 10), (15169 / 10)⟩, .inl ⟨0, 757⟩⟩,
  ⟨⟨(15169 / 10), (15171 / 10)⟩, .inl ⟨1, 1201⟩⟩,
  ⟨⟨(15171 / 10), (15189 / 10)⟩, .inl ⟨0, 758⟩⟩,
  ⟨⟨(15189 / 10), (15191 / 10)⟩, .inl ⟨1, 1203⟩⟩,
  ⟨⟨(15191 / 10), (15209 / 10)⟩, .inl ⟨0, 759⟩⟩,
  ⟨⟨(15209 / 10), (12054375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1204⟩⟩,
  ⟨⟨(12054375000000000000 / 7924812503605781), (15211 / 10)⟩, .inl ⟨2, 1765⟩⟩,
  ⟨⟨(15211 / 10), (15229 / 10)⟩, .inl ⟨0, 760⟩⟩,
  ⟨⟨(15229 / 10), (15231 / 10)⟩, .inl ⟨1, 1206⟩⟩,
  ⟨⟨(15231 / 10), (15249 / 10)⟩, .inl ⟨0, 761⟩⟩,
  ⟨⟨(15249 / 10), (88520000000000000000 / 58048202372184059)⟩, .inl ⟨2, 1769⟩⟩,
  ⟨⟨(88520000000000000000 / 58048202372184059), (14030532086135106888938750000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 762, 1208, 1770⟩⟩,
  ⟨⟨(14030532086135106888938750000000000000 / 9200422399418459591089667052349403), (14030754101010823124988125000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨true, 762, 1208, 1770⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart12_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (14030754101010823124988125000000000000 / 9200422399418459591089667052349403) (16571 / 10) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(14030754101010823124988125000000000000 / 9200422399418459591089667052349403), (241712500000000000000 / 158496250072115617)⟩, .inr ⟨false, 762, 1208, 1770⟩⟩,
  ⟨⟨(241712500000000000000 / 158496250072115617), (15251 / 10)⟩, .inl ⟨1, 1208⟩⟩,
  ⟨⟨(15251 / 10), (15269 / 10)⟩, .inl ⟨0, 762⟩⟩,
  ⟨⟨(15269 / 10), (15271 / 10)⟩, .inl ⟨1, 1209⟩⟩,
  ⟨⟨(15271 / 10), (15289 / 10)⟩, .inl ⟨0, 763⟩⟩,
  ⟨⟨(15289 / 10), (15291 / 10)⟩, .inl ⟨1, 1211⟩⟩,
  ⟨⟨(15291 / 10), (15309 / 10)⟩, .inl ⟨0, 764⟩⟩,
  ⟨⟨(15309 / 10), (15311 / 10)⟩, .inl ⟨1, 1212⟩⟩,
  ⟨⟨(15311 / 10), (15329 / 10)⟩, .inl ⟨0, 765⟩⟩,
  ⟨⟨(15329 / 10), (15331 / 10)⟩, .inl ⟨1, 1214⟩⟩,
  ⟨⟨(15331 / 10), (15349 / 10)⟩, .inl ⟨0, 766⟩⟩,
  ⟨⟨(15349 / 10), (12164375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1215⟩⟩,
  ⟨⟨(12164375000000000000 / 7924812503605781), (15351 / 10)⟩, .inl ⟨2, 1781⟩⟩,
  ⟨⟨(15351 / 10), (15369 / 10)⟩, .inl ⟨0, 767⟩⟩,
  ⟨⟨(15369 / 10), (15371 / 10)⟩, .inl ⟨1, 1217⟩⟩,
  ⟨⟨(15371 / 10), (15389 / 10)⟩, .inl ⟨0, 768⟩⟩,
  ⟨⟨(15389 / 10), (243912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1786⟩⟩,
  ⟨⟨(243912500000000000000 / 158496250072115617), (15391 / 10)⟩, .inl ⟨1, 1219⟩⟩,
  ⟨⟨(15391 / 10), (15409 / 10)⟩, .inl ⟨0, 769⟩⟩,
  ⟨⟨(15409 / 10), (15411 / 10)⟩, .inl ⟨1, 1220⟩⟩,
  ⟨⟨(15411 / 10), (15429 / 10)⟩, .inl ⟨0, 770⟩⟩,
  ⟨⟨(15429 / 10), (15431 / 10)⟩, .inl ⟨1, 1222⟩⟩,
  ⟨⟨(15431 / 10), (15449 / 10)⟩, .inl ⟨0, 771⟩⟩,
  ⟨⟨(15449 / 10), (12244375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1223⟩⟩,
  ⟨⟨(12244375000000000000 / 7924812503605781), (15451 / 10)⟩, .inl ⟨2, 1793⟩⟩,
  ⟨⟨(15451 / 10), (15469 / 10)⟩, .inl ⟨0, 772⟩⟩,
  ⟨⟨(15469 / 10), (15471 / 10)⟩, .inl ⟨1, 1225⟩⟩,
  ⟨⟨(15471 / 10), (15489 / 10)⟩, .inl ⟨0, 773⟩⟩,
  ⟨⟨(15489 / 10), (245512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1797⟩⟩,
  ⟨⟨(245512500000000000000 / 158496250072115617), (15491 / 10)⟩, .inl ⟨1, 1227⟩⟩,
  ⟨⟨(15491 / 10), (15509 / 10)⟩, .inl ⟨0, 774⟩⟩,
  ⟨⟨(15509 / 10), (15511 / 10)⟩, .inl ⟨1, 1228⟩⟩,
  ⟨⟨(15511 / 10), (15529 / 10)⟩, .inl ⟨0, 775⟩⟩,
  ⟨⟨(15529 / 10), (15531 / 10)⟩, .inl ⟨1, 1230⟩⟩,
  ⟨⟨(15531 / 10), (15549 / 10)⟩, .inl ⟨0, 776⟩⟩,
  ⟨⟨(15549 / 10), (15551 / 10)⟩, .inl ⟨1, 1231⟩⟩,
  ⟨⟨(15551 / 10), (15569 / 10)⟩, .inl ⟨0, 777⟩⟩,
  ⟨⟨(15569 / 10), (15571 / 10)⟩, .inl ⟨1, 1233⟩⟩,
  ⟨⟨(15571 / 10), (15589 / 10)⟩, .inl ⟨0, 778⟩⟩,
  ⟨⟨(15589 / 10), (12354375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1234⟩⟩,
  ⟨⟨(12354375000000000000 / 7924812503605781), (15591 / 10)⟩, .inl ⟨2, 1809⟩⟩,
  ⟨⟨(15591 / 10), (15609 / 10)⟩, .inl ⟨0, 779⟩⟩,
  ⟨⟨(15609 / 10), (15611 / 10)⟩, .inl ⟨1, 1236⟩⟩,
  ⟨⟨(15611 / 10), (15629 / 10)⟩, .inl ⟨0, 780⟩⟩,
  ⟨⟨(15629 / 10), (15631 / 10)⟩, .inl ⟨1, 1238⟩⟩,
  ⟨⟨(15631 / 10), (15649 / 10)⟩, .inl ⟨0, 781⟩⟩,
  ⟨⟨(15649 / 10), (15651 / 10)⟩, .inl ⟨1, 1239⟩⟩,
  ⟨⟨(15651 / 10), (15669 / 10)⟩, .inl ⟨0, 782⟩⟩,
  ⟨⟨(15669 / 10), (15671 / 10)⟩, .inl ⟨1, 1241⟩⟩,
  ⟨⟨(15671 / 10), (15689 / 10)⟩, .inl ⟨0, 783⟩⟩,
  ⟨⟨(15689 / 10), (12434375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1242⟩⟩,
  ⟨⟨(12434375000000000000 / 7924812503605781), (15691 / 10)⟩, .inl ⟨2, 1821⟩⟩,
  ⟨⟨(15691 / 10), (15709 / 10)⟩, .inl ⟨0, 784⟩⟩,
  ⟨⟨(15709 / 10), (15711 / 10)⟩, .inl ⟨1, 1244⟩⟩,
  ⟨⟨(15711 / 10), (15729 / 10)⟩, .inl ⟨0, 785⟩⟩,
  ⟨⟨(15729 / 10), (249312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1825⟩⟩,
  ⟨⟨(249312500000000000000 / 158496250072115617), (15731 / 10)⟩, .inl ⟨1, 1246⟩⟩,
  ⟨⟨(15731 / 10), (15749 / 10)⟩, .inl ⟨0, 786⟩⟩,
  ⟨⟨(15749 / 10), (15751 / 10)⟩, .inl ⟨1, 1247⟩⟩,
  ⟨⟨(15751 / 10), (15769 / 10)⟩, .inl ⟨0, 787⟩⟩,
  ⟨⟨(15769 / 10), (15771 / 10)⟩, .inl ⟨1, 1249⟩⟩,
  ⟨⟨(15771 / 10), (15789 / 10)⟩, .inl ⟨0, 788⟩⟩,
  ⟨⟨(15789 / 10), (15791 / 10)⟩, .inl ⟨1, 1250⟩⟩,
  ⟨⟨(15791 / 10), (15809 / 10)⟩, .inl ⟨0, 789⟩⟩,
  ⟨⟨(15809 / 10), (15811 / 10)⟩, .inl ⟨1, 1252⟩⟩,
  ⟨⟨(15811 / 10), (15829 / 10)⟩, .inl ⟨0, 790⟩⟩,
  ⟨⟨(15829 / 10), (12544375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1253⟩⟩,
  ⟨⟨(12544375000000000000 / 7924812503605781), (250912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1837⟩⟩,
  ⟨⟨(250912500000000000000 / 158496250072115617), (15831 / 10)⟩, .inl ⟨1, 1254⟩⟩,
  ⟨⟨(15831 / 10), (15849 / 10)⟩, .inl ⟨0, 791⟩⟩,
  ⟨⟨(15849 / 10), (15851 / 10)⟩, .inl ⟨1, 1255⟩⟩,
  ⟨⟨(15851 / 10), (15869 / 10)⟩, .inl ⟨0, 792⟩⟩,
  ⟨⟨(15869 / 10), (15871 / 10)⟩, .inl ⟨1, 1257⟩⟩,
  ⟨⟨(15871 / 10), (15889 / 10)⟩, .inl ⟨0, 793⟩⟩,
  ⟨⟨(15889 / 10), (15891 / 10)⟩, .inl ⟨1, 1258⟩⟩,
  ⟨⟨(15891 / 10), (15909 / 10)⟩, .inl ⟨0, 794⟩⟩,
  ⟨⟨(15909 / 10), (15911 / 10)⟩, .inl ⟨1, 1260⟩⟩,
  ⟨⟨(15911 / 10), (15929 / 10)⟩, .inl ⟨0, 795⟩⟩,
  ⟨⟨(15929 / 10), (12624375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1261⟩⟩,
  ⟨⟨(12624375000000000000 / 7924812503605781), (504981437994943697111 / 316992500144231240)⟩, .inr ⟨false, 796, 1262, 1849⟩⟩,
  ⟨⟨(504981437994943697111 / 316992500144231240), (252493937994943697111 / 158496250072115620)⟩, .inr ⟨true, 796, 1262, 1849⟩⟩,
  ⟨⟨(252493937994943697111 / 158496250072115620), (15931 / 10)⟩, .inr ⟨false, 796, 1262, 1849⟩⟩,
  ⟨⟨(15931 / 10), (15949 / 10)⟩, .inl ⟨0, 796⟩⟩,
  ⟨⟨(15949 / 10), (15951 / 10)⟩, .inl ⟨1, 1263⟩⟩,
  ⟨⟨(15951 / 10), (15969 / 10)⟩, .inl ⟨0, 797⟩⟩,
  ⟨⟨(15969 / 10), (253112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1853⟩⟩,
  ⟨⟨(253112500000000000000 / 158496250072115617), (15971 / 10)⟩, .inl ⟨1, 1265⟩⟩,
  ⟨⟨(15971 / 10), (15989 / 10)⟩, .inl ⟨0, 798⟩⟩,
  ⟨⟨(15989 / 10), (15991 / 10)⟩, .inl ⟨1, 1266⟩⟩,
  ⟨⟨(15991 / 10), (16009 / 10)⟩, .inl ⟨0, 799⟩⟩,
  ⟨⟨(16009 / 10), (16011 / 10)⟩, .inl ⟨1, 1268⟩⟩,
  ⟨⟨(16011 / 10), (16029 / 10)⟩, .inl ⟨0, 800⟩⟩,
  ⟨⟨(16029 / 10), (16031 / 10)⟩, .inl ⟨1, 1269⟩⟩,
  ⟨⟨(16031 / 10), (16049 / 10)⟩, .inl ⟨0, 801⟩⟩,
  ⟨⟨(16049 / 10), (16051 / 10)⟩, .inl ⟨1, 1271⟩⟩,
  ⟨⟨(16051 / 10), (16069 / 10)⟩, .inl ⟨0, 802⟩⟩,
  ⟨⟨(16069 / 10), (373120000000000000000 / 232192809488736233)⟩, .inr ⟨false, 803, 1273, 1865⟩⟩,
  ⟨⟨(373120000000000000000 / 232192809488736233), (254712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1865⟩⟩,
  ⟨⟨(254712500000000000000 / 158496250072115617), (16071 / 10)⟩, .inl ⟨1, 1273⟩⟩,
  ⟨⟨(16071 / 10), (16089 / 10)⟩, .inl ⟨0, 803⟩⟩,
  ⟨⟨(16089 / 10), (16091 / 10)⟩, .inl ⟨1, 1274⟩⟩,
  ⟨⟨(16091 / 10), (16109 / 10)⟩, .inl ⟨0, 804⟩⟩,
  ⟨⟨(16109 / 10), (16111 / 10)⟩, .inl ⟨1, 1276⟩⟩,
  ⟨⟨(16111 / 10), (16129 / 10)⟩, .inl ⟨0, 805⟩⟩,
  ⟨⟨(16129 / 10), (16131 / 10)⟩, .inl ⟨1, 1277⟩⟩,
  ⟨⟨(16131 / 10), (16149 / 10)⟩, .inl ⟨0, 806⟩⟩,
  ⟨⟨(16149 / 10), (16151 / 10)⟩, .inl ⟨1, 1279⟩⟩,
  ⟨⟨(16151 / 10), (16169 / 10)⟩, .inl ⟨0, 807⟩⟩,
  ⟨⟨(16169 / 10), (1830625000000000000 / 1132116071943683)⟩, .inl ⟨1, 1280⟩⟩,
  ⟨⟨(1830625000000000000 / 1132116071943683), (16171 / 10)⟩, .inl ⟨2, 1876⟩⟩,
  ⟨⟨(16171 / 10), (16189 / 10)⟩, .inl ⟨0, 808⟩⟩,
  ⟨⟨(16189 / 10), (16191 / 10)⟩, .inl ⟨1, 1282⟩⟩,
  ⟨⟨(16191 / 10), (16209 / 10)⟩, .inl ⟨0, 809⟩⟩,
  ⟨⟨(16209 / 10), (256912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1881⟩⟩,
  ⟨⟨(256912500000000000000 / 158496250072115617), (16211 / 10)⟩, .inl ⟨1, 1284⟩⟩,
  ⟨⟨(16211 / 10), (16229 / 10)⟩, .inl ⟨0, 810⟩⟩,
  ⟨⟨(16229 / 10), (16231 / 10)⟩, .inl ⟨1, 1285⟩⟩,
  ⟨⟨(16231 / 10), (16249 / 10)⟩, .inl ⟨0, 811⟩⟩,
  ⟨⟨(16249 / 10), (16251 / 10)⟩, .inl ⟨1, 1287⟩⟩,
  ⟨⟨(16251 / 10), (16269 / 10)⟩, .inl ⟨0, 812⟩⟩,
  ⟨⟨(16269 / 10), (12894375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1288⟩⟩,
  ⟨⟨(12894375000000000000 / 7924812503605781), (16271 / 10)⟩, .inl ⟨2, 1888⟩⟩,
  ⟨⟨(16271 / 10), (16289 / 10)⟩, .inl ⟨0, 813⟩⟩,
  ⟨⟨(16289 / 10), (16291 / 10)⟩, .inl ⟨1, 1290⟩⟩,
  ⟨⟨(16291 / 10), (16309 / 10)⟩, .inl ⟨0, 814⟩⟩,
  ⟨⟨(16309 / 10), (5170040342426133597653 / 3169925001442312340)⟩, .inr ⟨false, 815, 1292, 1893⟩⟩,
  ⟨⟨(5170040342426133597653 / 3169925001442312340), (10340290342426133597653 / 6339850002884624680)⟩, .inr ⟨true, 815, 1292, 1893⟩⟩,
  ⟨⟨(10340290342426133597653 / 6339850002884624680), (258512500000000000000 / 158496250072115617)⟩, .inr ⟨false, 815, 1292, 1893⟩⟩,
  ⟨⟨(258512500000000000000 / 158496250072115617), (16311 / 10)⟩, .inl ⟨1, 1292⟩⟩,
  ⟨⟨(16311 / 10), (16329 / 10)⟩, .inl ⟨0, 815⟩⟩,
  ⟨⟨(16329 / 10), (16331 / 10)⟩, .inl ⟨1, 1293⟩⟩,
  ⟨⟨(16331 / 10), (16349 / 10)⟩, .inl ⟨0, 816⟩⟩,
  ⟨⟨(16349 / 10), (16351 / 10)⟩, .inl ⟨1, 1295⟩⟩,
  ⟨⟨(16351 / 10), (16369 / 10)⟩, .inl ⟨0, 817⟩⟩,
  ⟨⟨(16369 / 10), (16371 / 10)⟩, .inl ⟨1, 1296⟩⟩,
  ⟨⟨(16371 / 10), (16389 / 10)⟩, .inl ⟨0, 818⟩⟩,
  ⟨⟨(16389 / 10), (16391 / 10)⟩, .inl ⟨1, 1298⟩⟩,
  ⟨⟨(16391 / 10), (16409 / 10)⟩, .inl ⟨0, 819⟩⟩,
  ⟨⟨(16409 / 10), (13004375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1299⟩⟩,
  ⟨⟨(13004375000000000000 / 7924812503605781), (16411 / 10)⟩, .inl ⟨2, 1904⟩⟩,
  ⟨⟨(16411 / 10), (16429 / 10)⟩, .inl ⟨0, 820⟩⟩,
  ⟨⟨(16429 / 10), (16431 / 10)⟩, .inl ⟨1, 1301⟩⟩,
  ⟨⟨(16431 / 10), (16449 / 10)⟩, .inl ⟨0, 821⟩⟩,
  ⟨⟨(16449 / 10), (260712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1909⟩⟩,
  ⟨⟨(260712500000000000000 / 158496250072115617), (16451 / 10)⟩, .inl ⟨1, 1303⟩⟩,
  ⟨⟨(16451 / 10), (16469 / 10)⟩, .inl ⟨0, 822⟩⟩,
  ⟨⟨(16469 / 10), (16471 / 10)⟩, .inl ⟨1, 1304⟩⟩,
  ⟨⟨(16471 / 10), (16489 / 10)⟩, .inl ⟨0, 823⟩⟩,
  ⟨⟨(16489 / 10), (16491 / 10)⟩, .inl ⟨1, 1306⟩⟩,
  ⟨⟨(16491 / 10), (16509 / 10)⟩, .inl ⟨0, 824⟩⟩,
  ⟨⟨(16509 / 10), (246875000000000000 / 149524764218977)⟩, .inl ⟨1, 1307⟩⟩,
  ⟨⟨(246875000000000000 / 149524764218977), (16511 / 10)⟩, .inl ⟨2, 1916⟩⟩,
  ⟨⟨(16511 / 10), (16529 / 10)⟩, .inl ⟨0, 825⟩⟩,
  ⟨⟨(16529 / 10), (16531 / 10)⟩, .inl ⟨1, 1309⟩⟩,
  ⟨⟨(16531 / 10), (16549 / 10)⟩, .inl ⟨0, 826⟩⟩,
  ⟨⟨(16549 / 10), (96070000000000000000 / 58048202372184059)⟩, .inl ⟨2, 1920⟩⟩,
  ⟨⟨(96070000000000000000 / 58048202372184059), (262312500000000000000 / 158496250072115617)⟩, .inr ⟨false, 827, 1311, 1921⟩⟩,
  ⟨⟨(262312500000000000000 / 158496250072115617), (16551 / 10)⟩, .inl ⟨1, 1311⟩⟩,
  ⟨⟨(16551 / 10), (16569 / 10)⟩, .inl ⟨0, 827⟩⟩,
  ⟨⟨(16569 / 10), (16571 / 10)⟩, .inl ⟨1, 1312⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart13_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (16571 / 10) (282912500000000000000 / 158496250072115617) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(16571 / 10), (16589 / 10)⟩, .inl ⟨0, 828⟩⟩,
  ⟨⟨(16589 / 10), (16591 / 10)⟩, .inl ⟨1, 1314⟩⟩,
  ⟨⟨(16591 / 10), (16609 / 10)⟩, .inl ⟨0, 829⟩⟩,
  ⟨⟨(16609 / 10), (16611 / 10)⟩, .inl ⟨1, 1315⟩⟩,
  ⟨⟨(16611 / 10), (16629 / 10)⟩, .inl ⟨0, 830⟩⟩,
  ⟨⟨(16629 / 10), (16631 / 10)⟩, .inl ⟨1, 1317⟩⟩,
  ⟨⟨(16631 / 10), (16649 / 10)⟩, .inl ⟨0, 831⟩⟩,
  ⟨⟨(16649 / 10), (13194375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1318⟩⟩,
  ⟨⟨(13194375000000000000 / 7924812503605781), (16651 / 10)⟩, .inl ⟨2, 1932⟩⟩,
  ⟨⟨(16651 / 10), (16669 / 10)⟩, .inl ⟨0, 832⟩⟩,
  ⟨⟨(16669 / 10), (16671 / 10)⟩, .inl ⟨1, 1320⟩⟩,
  ⟨⟨(16671 / 10), (16689 / 10)⟩, .inl ⟨0, 833⟩⟩,
  ⟨⟨(16689 / 10), (16691 / 10)⟩, .inl ⟨1, 1322⟩⟩,
  ⟨⟨(16691 / 10), (16709 / 10)⟩, .inl ⟨0, 834⟩⟩,
  ⟨⟨(16709 / 10), (16711 / 10)⟩, .inl ⟨1, 1323⟩⟩,
  ⟨⟨(16711 / 10), (16729 / 10)⟩, .inl ⟨0, 835⟩⟩,
  ⟨⟨(16729 / 10), (16731 / 10)⟩, .inl ⟨1, 1325⟩⟩,
  ⟨⟨(16731 / 10), (16749 / 10)⟩, .inl ⟨0, 836⟩⟩,
  ⟨⟨(16749 / 10), (13274375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1326⟩⟩,
  ⟨⟨(13274375000000000000 / 7924812503605781), (16751 / 10)⟩, .inl ⟨2, 1944⟩⟩,
  ⟨⟨(16751 / 10), (16769 / 10)⟩, .inl ⟨0, 837⟩⟩,
  ⟨⟨(16769 / 10), (16771 / 10)⟩, .inl ⟨1, 1328⟩⟩,
  ⟨⟨(16771 / 10), (16789 / 10)⟩, .inl ⟨0, 838⟩⟩,
  ⟨⟨(16789 / 10), (266112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1948⟩⟩,
  ⟨⟨(266112500000000000000 / 158496250072115617), (16791 / 10)⟩, .inl ⟨1, 1330⟩⟩,
  ⟨⟨(16791 / 10), (16809 / 10)⟩, .inl ⟨0, 839⟩⟩,
  ⟨⟨(16809 / 10), (16811 / 10)⟩, .inl ⟨1, 1331⟩⟩,
  ⟨⟨(16811 / 10), (16829 / 10)⟩, .inl ⟨0, 840⟩⟩,
  ⟨⟨(16829 / 10), (16831 / 10)⟩, .inl ⟨1, 1333⟩⟩,
  ⟨⟨(16831 / 10), (16849 / 10)⟩, .inl ⟨0, 841⟩⟩,
  ⟨⟨(16849 / 10), (16851 / 10)⟩, .inl ⟨1, 1334⟩⟩,
  ⟨⟨(16851 / 10), (16869 / 10)⟩, .inl ⟨0, 842⟩⟩,
  ⟨⟨(16869 / 10), (16871 / 10)⟩, .inl ⟨1, 1336⟩⟩,
  ⟨⟨(16871 / 10), (16889 / 10)⟩, .inl ⟨0, 843⟩⟩,
  ⟨⟨(16889 / 10), (13384375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1337⟩⟩,
  ⟨⟨(13384375000000000000 / 7924812503605781), (267712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1960⟩⟩,
  ⟨⟨(267712500000000000000 / 158496250072115617), (16891 / 10)⟩, .inl ⟨1, 1338⟩⟩,
  ⟨⟨(16891 / 10), (16909 / 10)⟩, .inl ⟨0, 844⟩⟩,
  ⟨⟨(16909 / 10), (16911 / 10)⟩, .inl ⟨1, 1339⟩⟩,
  ⟨⟨(16911 / 10), (16929 / 10)⟩, .inl ⟨0, 845⟩⟩,
  ⟨⟨(16929 / 10), (16931 / 10)⟩, .inl ⟨1, 1341⟩⟩,
  ⟨⟨(16931 / 10), (16949 / 10)⟩, .inl ⟨0, 846⟩⟩,
  ⟨⟨(16949 / 10), (16951 / 10)⟩, .inl ⟨1, 1342⟩⟩,
  ⟨⟨(16951 / 10), (16969 / 10)⟩, .inl ⟨0, 847⟩⟩,
  ⟨⟨(16969 / 10), (16971 / 10)⟩, .inl ⟨1, 1344⟩⟩,
  ⟨⟨(16971 / 10), (16989 / 10)⟩, .inl ⟨0, 848⟩⟩,
  ⟨⟨(16989 / 10), (13464375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1345⟩⟩,
  ⟨⟨(13464375000000000000 / 7924812503605781), (538581739248765824971 / 316992500144231240)⟩, .inr ⟨false, 849, 1346, 1972⟩⟩,
  ⟨⟨(538581739248765824971 / 316992500144231240), (269294239248765824971 / 158496250072115620)⟩, .inr ⟨true, 849, 1346, 1972⟩⟩,
  ⟨⟨(269294239248765824971 / 158496250072115620), (16991 / 10)⟩, .inr ⟨false, 849, 1346, 1972⟩⟩,
  ⟨⟨(16991 / 10), (17009 / 10)⟩, .inl ⟨0, 849⟩⟩,
  ⟨⟨(17009 / 10), (17011 / 10)⟩, .inl ⟨1, 1347⟩⟩,
  ⟨⟨(17011 / 10), (17029 / 10)⟩, .inl ⟨0, 850⟩⟩,
  ⟨⟨(17029 / 10), (269912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1976⟩⟩,
  ⟨⟨(269912500000000000000 / 158496250072115617), (17031 / 10)⟩, .inl ⟨1, 1349⟩⟩,
  ⟨⟨(17031 / 10), (17049 / 10)⟩, .inl ⟨0, 851⟩⟩,
  ⟨⟨(17049 / 10), (17051 / 10)⟩, .inl ⟨1, 1350⟩⟩,
  ⟨⟨(17051 / 10), (17069 / 10)⟩, .inl ⟨0, 852⟩⟩,
  ⟨⟨(17069 / 10), (17071 / 10)⟩, .inl ⟨1, 1352⟩⟩,
  ⟨⟨(17071 / 10), (17089 / 10)⟩, .inl ⟨0, 853⟩⟩,
  ⟨⟨(17089 / 10), (17091 / 10)⟩, .inl ⟨1, 1353⟩⟩,
  ⟨⟨(17091 / 10), (17109 / 10)⟩, .inl ⟨0, 854⟩⟩,
  ⟨⟨(17109 / 10), (17111 / 10)⟩, .inl ⟨1, 1355⟩⟩,
  ⟨⟨(17111 / 10), (17129 / 10)⟩, .inl ⟨0, 855⟩⟩,
  ⟨⟨(17129 / 10), (271512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 1988⟩⟩,
  ⟨⟨(271512500000000000000 / 158496250072115617), (17131 / 10)⟩, .inl ⟨1, 1357⟩⟩,
  ⟨⟨(17131 / 10), (17149 / 10)⟩, .inl ⟨0, 856⟩⟩,
  ⟨⟨(17149 / 10), (17151 / 10)⟩, .inl ⟨1, 1358⟩⟩,
  ⟨⟨(17151 / 10), (17169 / 10)⟩, .inl ⟨0, 857⟩⟩,
  ⟨⟨(17169 / 10), (17171 / 10)⟩, .inl ⟨1, 1360⟩⟩,
  ⟨⟨(17171 / 10), (17189 / 10)⟩, .inl ⟨0, 858⟩⟩,
  ⟨⟨(17189 / 10), (17191 / 10)⟩, .inl ⟨1, 1361⟩⟩,
  ⟨⟨(17191 / 10), (17209 / 10)⟩, .inl ⟨0, 859⟩⟩,
  ⟨⟨(17209 / 10), (17211 / 10)⟩, .inl ⟨1, 1363⟩⟩,
  ⟨⟨(17211 / 10), (17229 / 10)⟩, .inl ⟨0, 860⟩⟩,
  ⟨⟨(17229 / 10), (1950625000000000000 / 1132116071943683)⟩, .inl ⟨1, 1364⟩⟩,
  ⟨⟨(1950625000000000000 / 1132116071943683), (100020000000000000000 / 58048202372184059)⟩, .inl ⟨2, 1999⟩⟩,
  ⟨⟨(100020000000000000000 / 58048202372184059), (4000828575075103520629 / 2321928094887362360)⟩, .inr ⟨false, 861, 1365, 2000⟩⟩,
  ⟨⟨(4000828575075103520629 / 2321928094887362360), (8001685725225310561887 / 4643856189774724720)⟩, .inr ⟨true, 861, 1365, 2000⟩⟩,
  ⟨⟨(8001685725225310561887 / 4643856189774724720), (2000428575075103520629 / 1160964047443681180)⟩, .inr ⟨false, 861, 1365, 2000⟩⟩,
  ⟨⟨(2000428575075103520629 / 1160964047443681180), (17231 / 10)⟩, .inr ⟨false, 861, 1365, 2000⟩⟩,
  ⟨⟨(17231 / 10), (17249 / 10)⟩, .inl ⟨0, 861⟩⟩,
  ⟨⟨(17249 / 10), (17251 / 10)⟩, .inl ⟨1, 1366⟩⟩,
  ⟨⟨(17251 / 10), (17269 / 10)⟩, .inl ⟨0, 862⟩⟩,
  ⟨⟨(17269 / 10), (273712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2004⟩⟩,
  ⟨⟨(273712500000000000000 / 158496250072115617), (17271 / 10)⟩, .inl ⟨1, 1368⟩⟩,
  ⟨⟨(17271 / 10), (17289 / 10)⟩, .inl ⟨0, 863⟩⟩,
  ⟨⟨(17289 / 10), (17291 / 10)⟩, .inl ⟨1, 1369⟩⟩,
  ⟨⟨(17291 / 10), (17309 / 10)⟩, .inl ⟨0, 864⟩⟩,
  ⟨⟨(17309 / 10), (17311 / 10)⟩, .inl ⟨1, 1371⟩⟩,
  ⟨⟨(17311 / 10), (17329 / 10)⟩, .inl ⟨0, 865⟩⟩,
  ⟨⟨(17329 / 10), (13734375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1372⟩⟩,
  ⟨⟨(13734375000000000000 / 7924812503605781), (17331 / 10)⟩, .inl ⟨2, 2011⟩⟩,
  ⟨⟨(17331 / 10), (17349 / 10)⟩, .inl ⟨0, 866⟩⟩,
  ⟨⟨(17349 / 10), (17351 / 10)⟩, .inl ⟨1, 1374⟩⟩,
  ⟨⟨(17351 / 10), (17369 / 10)⟩, .inl ⟨0, 867⟩⟩,
  ⟨⟨(17369 / 10), (8066156908009859630977 / 4643856189774724660)⟩, .inr ⟨false, 868, 1376, 2016⟩⟩,
  ⟨⟨(8066156908009859630977 / 4643856189774724660), (16132556908009859630977 / 9287712379549449320)⟩, .inr ⟨true, 868, 1376, 2016⟩⟩,
  ⟨⟨(16132556908009859630977 / 9287712379549449320), (403320000000000000000 / 232192809488736233)⟩, .inr ⟨false, 868, 1376, 2016⟩⟩,
  ⟨⟨(403320000000000000000 / 232192809488736233), (275312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2016⟩⟩,
  ⟨⟨(275312500000000000000 / 158496250072115617), (17371 / 10)⟩, .inl ⟨1, 1376⟩⟩,
  ⟨⟨(17371 / 10), (17389 / 10)⟩, .inl ⟨0, 868⟩⟩,
  ⟨⟨(17389 / 10), (17391 / 10)⟩, .inl ⟨1, 1377⟩⟩,
  ⟨⟨(17391 / 10), (17409 / 10)⟩, .inl ⟨0, 869⟩⟩,
  ⟨⟨(17409 / 10), (17411 / 10)⟩, .inl ⟨1, 1379⟩⟩,
  ⟨⟨(17411 / 10), (17429 / 10)⟩, .inl ⟨0, 870⟩⟩,
  ⟨⟨(17429 / 10), (17431 / 10)⟩, .inl ⟨1, 1380⟩⟩,
  ⟨⟨(17431 / 10), (17449 / 10)⟩, .inl ⟨0, 871⟩⟩,
  ⟨⟨(17449 / 10), (17451 / 10)⟩, .inl ⟨1, 1382⟩⟩,
  ⟨⟨(17451 / 10), (17469 / 10)⟩, .inl ⟨0, 872⟩⟩,
  ⟨⟨(17469 / 10), (13844375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1383⟩⟩,
  ⟨⟨(13844375000000000000 / 7924812503605781), (17471 / 10)⟩, .inl ⟨2, 2027⟩⟩,
  ⟨⟨(17471 / 10), (17489 / 10)⟩, .inl ⟨0, 873⟩⟩,
  ⟨⟨(17489 / 10), (17491 / 10)⟩, .inl ⟨1, 1385⟩⟩,
  ⟨⟨(17491 / 10), (17509 / 10)⟩, .inl ⟨0, 874⟩⟩,
  ⟨⟨(17509 / 10), (277512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2032⟩⟩,
  ⟨⟨(277512500000000000000 / 158496250072115617), (17511 / 10)⟩, .inl ⟨1, 1387⟩⟩,
  ⟨⟨(17511 / 10), (17529 / 10)⟩, .inl ⟨0, 875⟩⟩,
  ⟨⟨(17529 / 10), (17531 / 10)⟩, .inl ⟨1, 1388⟩⟩,
  ⟨⟨(17531 / 10), (17549 / 10)⟩, .inl ⟨0, 876⟩⟩,
  ⟨⟨(17549 / 10), (17551 / 10)⟩, .inl ⟨1, 1390⟩⟩,
  ⟨⟨(17551 / 10), (17569 / 10)⟩, .inl ⟨0, 877⟩⟩,
  ⟨⟨(17569 / 10), (13924375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1391⟩⟩,
  ⟨⟨(13924375000000000000 / 7924812503605781), (17571 / 10)⟩, .inl ⟨2, 2039⟩⟩,
  ⟨⟨(17571 / 10), (17589 / 10)⟩, .inl ⟨0, 878⟩⟩,
  ⟨⟨(17589 / 10), (17591 / 10)⟩, .inl ⟨1, 1393⟩⟩,
  ⟨⟨(17591 / 10), (17609 / 10)⟩, .inl ⟨0, 879⟩⟩,
  ⟨⟨(17609 / 10), (102220000000000000000 / 58048202372184059)⟩, .inl ⟨2, 2043⟩⟩,
  ⟨⟨(102220000000000000000 / 58048202372184059), (16201732783488940768688750000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 880, 1395, 2044⟩⟩,
  ⟨⟨(16201732783488940768688750000000000000 / 9200422399418459591089667052349403), (16201794308768261368425937500000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨false, 880, 1395, 2044⟩⟩,
  ⟨⟨(16201794308768261368425937500000000000 / 9200422399418459591089667052349403), (16201855834047581968163125000000000000 / 9200422399418459591089667052349403)⟩, .inr ⟨true, 880, 1395, 2044⟩⟩,
  ⟨⟨(16201855834047581968163125000000000000 / 9200422399418459591089667052349403), (279112500000000000000 / 158496250072115617)⟩, .inr ⟨false, 880, 1395, 2044⟩⟩,
  ⟨⟨(279112500000000000000 / 158496250072115617), (17611 / 10)⟩, .inl ⟨1, 1395⟩⟩,
  ⟨⟨(17611 / 10), (17629 / 10)⟩, .inl ⟨0, 880⟩⟩,
  ⟨⟨(17629 / 10), (17631 / 10)⟩, .inl ⟨1, 1396⟩⟩,
  ⟨⟨(17631 / 10), (17649 / 10)⟩, .inl ⟨0, 881⟩⟩,
  ⟨⟨(17649 / 10), (17651 / 10)⟩, .inl ⟨1, 1398⟩⟩,
  ⟨⟨(17651 / 10), (17669 / 10)⟩, .inl ⟨0, 882⟩⟩,
  ⟨⟨(17669 / 10), (17671 / 10)⟩, .inl ⟨1, 1399⟩⟩,
  ⟨⟨(17671 / 10), (17689 / 10)⟩, .inl ⟨0, 883⟩⟩,
  ⟨⟨(17689 / 10), (17691 / 10)⟩, .inl ⟨1, 1401⟩⟩,
  ⟨⟨(17691 / 10), (17709 / 10)⟩, .inl ⟨0, 884⟩⟩,
  ⟨⟨(17709 / 10), (14034375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1402⟩⟩,
  ⟨⟨(14034375000000000000 / 7924812503605781), (280712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2055⟩⟩,
  ⟨⟨(280712500000000000000 / 158496250072115617), (17711 / 10)⟩, .inl ⟨1, 1403⟩⟩,
  ⟨⟨(17711 / 10), (17729 / 10)⟩, .inl ⟨0, 885⟩⟩,
  ⟨⟨(17729 / 10), (17731 / 10)⟩, .inl ⟨1, 1404⟩⟩,
  ⟨⟨(17731 / 10), (17749 / 10)⟩, .inl ⟨0, 886⟩⟩,
  ⟨⟨(17749 / 10), (17751 / 10)⟩, .inl ⟨1, 1406⟩⟩,
  ⟨⟨(17751 / 10), (17769 / 10)⟩, .inl ⟨0, 887⟩⟩,
  ⟨⟨(17769 / 10), (17771 / 10)⟩, .inl ⟨1, 1407⟩⟩,
  ⟨⟨(17771 / 10), (17789 / 10)⟩, .inl ⟨0, 888⟩⟩,
  ⟨⟨(17789 / 10), (17791 / 10)⟩, .inl ⟨1, 1409⟩⟩,
  ⟨⟨(17791 / 10), (17809 / 10)⟩, .inl ⟨0, 889⟩⟩,
  ⟨⟨(17809 / 10), (14114375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1410⟩⟩,
  ⟨⟨(14114375000000000000 / 7924812503605781), (17811 / 10)⟩, .inl ⟨2, 2067⟩⟩,
  ⟨⟨(17811 / 10), (17829 / 10)⟩, .inl ⟨0, 890⟩⟩,
  ⟨⟨(17829 / 10), (17831 / 10)⟩, .inl ⟨1, 1412⟩⟩,
  ⟨⟨(17831 / 10), (17849 / 10)⟩, .inl ⟨0, 891⟩⟩,
  ⟨⟨(17849 / 10), (282912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2071⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart14_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (282912500000000000000 / 158496250072115617) (19129 / 10) cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(282912500000000000000 / 158496250072115617), (17851 / 10)⟩, .inl ⟨1, 1414⟩⟩,
  ⟨⟨(17851 / 10), (17869 / 10)⟩, .inl ⟨0, 892⟩⟩,
  ⟨⟨(17869 / 10), (17871 / 10)⟩, .inl ⟨1, 1415⟩⟩,
  ⟨⟨(17871 / 10), (17889 / 10)⟩, .inl ⟨0, 893⟩⟩,
  ⟨⟨(17889 / 10), (17891 / 10)⟩, .inl ⟨1, 1417⟩⟩,
  ⟨⟨(17891 / 10), (17909 / 10)⟩, .inl ⟨0, 894⟩⟩,
  ⟨⟨(17909 / 10), (17911 / 10)⟩, .inl ⟨1, 1418⟩⟩,
  ⟨⟨(17911 / 10), (17929 / 10)⟩, .inl ⟨0, 895⟩⟩,
  ⟨⟨(17929 / 10), (17931 / 10)⟩, .inl ⟨1, 1420⟩⟩,
  ⟨⟨(17931 / 10), (17949 / 10)⟩, .inl ⟨0, 896⟩⟩,
  ⟨⟨(17949 / 10), (14224375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1421⟩⟩,
  ⟨⟨(14224375000000000000 / 7924812503605781), (284512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2083⟩⟩,
  ⟨⟨(284512500000000000000 / 158496250072115617), (17951 / 10)⟩, .inl ⟨1, 1422⟩⟩,
  ⟨⟨(17951 / 10), (17969 / 10)⟩, .inl ⟨0, 897⟩⟩,
  ⟨⟨(17969 / 10), (17971 / 10)⟩, .inl ⟨1, 1423⟩⟩,
  ⟨⟨(17971 / 10), (17989 / 10)⟩, .inl ⟨0, 898⟩⟩,
  ⟨⟨(17989 / 10), (17991 / 10)⟩, .inl ⟨1, 1425⟩⟩,
  ⟨⟨(17991 / 10), (18009 / 10)⟩, .inl ⟨0, 899⟩⟩,
  ⟨⟨(18009 / 10), (18011 / 10)⟩, .inl ⟨1, 1426⟩⟩,
  ⟨⟨(18011 / 10), (18029 / 10)⟩, .inl ⟨0, 900⟩⟩,
  ⟨⟨(18029 / 10), (18031 / 10)⟩, .inl ⟨1, 1428⟩⟩,
  ⟨⟨(18031 / 10), (18049 / 10)⟩, .inl ⟨0, 901⟩⟩,
  ⟨⟨(18049 / 10), (14304375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1429⟩⟩,
  ⟨⟨(14304375000000000000 / 7924812503605781), (474483188412934721484921875000000000 / 262869211411955989896059617566139)⟩, .inr ⟨false, 902, 1430, 2095⟩⟩,
  ⟨⟨(474483188412934721484921875000000000 / 262869211411955989896059617566139), (3321391618550644747869531250000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨true, 902, 1430, 2095⟩⟩,
  ⟨⟨(3321391618550644747869531250000000000 / 1840084479883691929272417322962973), (3321410217870848142819687500000000000 / 1840084479883691929272417322962973)⟩, .inr ⟨false, 902, 1430, 2095⟩⟩,
  ⟨⟨(3321410217870848142819687500000000000 / 1840084479883691929272417322962973), (419120000000000000000 / 232192809488736233)⟩, .inr ⟨false, 902, 1430, 2095⟩⟩,
  ⟨⟨(419120000000000000000 / 232192809488736233), (18051 / 10)⟩, .inl ⟨2, 2095⟩⟩,
  ⟨⟨(18051 / 10), (18069 / 10)⟩, .inl ⟨0, 902⟩⟩,
  ⟨⟨(18069 / 10), (18071 / 10)⟩, .inl ⟨1, 1431⟩⟩,
  ⟨⟨(18071 / 10), (18089 / 10)⟩, .inl ⟨0, 903⟩⟩,
  ⟨⟨(18089 / 10), (286712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2099⟩⟩,
  ⟨⟨(286712500000000000000 / 158496250072115617), (18091 / 10)⟩, .inl ⟨1, 1433⟩⟩,
  ⟨⟨(18091 / 10), (18109 / 10)⟩, .inl ⟨0, 904⟩⟩,
  ⟨⟨(18109 / 10), (18111 / 10)⟩, .inl ⟨1, 1434⟩⟩,
  ⟨⟨(18111 / 10), (18129 / 10)⟩, .inl ⟨0, 905⟩⟩,
  ⟨⟨(18129 / 10), (18131 / 10)⟩, .inl ⟨1, 1436⟩⟩,
  ⟨⟨(18131 / 10), (18149 / 10)⟩, .inl ⟨0, 906⟩⟩,
  ⟨⟨(18149 / 10), (18151 / 10)⟩, .inl ⟨1, 1437⟩⟩,
  ⟨⟨(18151 / 10), (18169 / 10)⟩, .inl ⟨0, 907⟩⟩,
  ⟨⟨(18169 / 10), (18171 / 10)⟩, .inl ⟨1, 1439⟩⟩,
  ⟨⟨(18171 / 10), (18189 / 10)⟩, .inl ⟨0, 908⟩⟩,
  ⟨⟨(18189 / 10), (288312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2111⟩⟩,
  ⟨⟨(288312500000000000000 / 158496250072115617), (18191 / 10)⟩, .inl ⟨1, 1441⟩⟩,
  ⟨⟨(18191 / 10), (18209 / 10)⟩, .inl ⟨0, 909⟩⟩,
  ⟨⟨(18209 / 10), (18211 / 10)⟩, .inl ⟨1, 1442⟩⟩,
  ⟨⟨(18211 / 10), (18229 / 10)⟩, .inl ⟨0, 910⟩⟩,
  ⟨⟨(18229 / 10), (18231 / 10)⟩, .inl ⟨1, 1444⟩⟩,
  ⟨⟨(18231 / 10), (18249 / 10)⟩, .inl ⟨0, 911⟩⟩,
  ⟨⟨(18249 / 10), (18251 / 10)⟩, .inl ⟨1, 1445⟩⟩,
  ⟨⟨(18251 / 10), (18269 / 10)⟩, .inl ⟨0, 912⟩⟩,
  ⟨⟨(18269 / 10), (18271 / 10)⟩, .inl ⟨1, 1447⟩⟩,
  ⟨⟨(18271 / 10), (18289 / 10)⟩, .inl ⟨0, 913⟩⟩,
  ⟨⟨(18289 / 10), (2070625000000000000 / 1132116071943683)⟩, .inl ⟨1, 1448⟩⟩,
  ⟨⟨(2070625000000000000 / 1132116071943683), (106170000000000000000 / 58048202372184059)⟩, .inl ⟨2, 2122⟩⟩,
  ⟨⟨(106170000000000000000 / 58048202372184059), (2123459669589618623169 / 1160964047443681180)⟩, .inr ⟨false, 914, 1449, 2123⟩⟩,
  ⟨⟨(2123459669589618623169 / 1160964047443681180), (4246979008768855869507 / 2321928094887362360)⟩, .inr ⟨true, 914, 1449, 2123⟩⟩,
  ⟨⟨(4246979008768855869507 / 2321928094887362360), (18291 / 10)⟩, .inr ⟨false, 914, 1449, 2123⟩⟩,
  ⟨⟨(18291 / 10), (18309 / 10)⟩, .inl ⟨0, 914⟩⟩,
  ⟨⟨(18309 / 10), (18311 / 10)⟩, .inl ⟨1, 1450⟩⟩,
  ⟨⟨(18311 / 10), (18329 / 10)⟩, .inl ⟨0, 915⟩⟩,
  ⟨⟨(18329 / 10), (290512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2127⟩⟩,
  ⟨⟨(290512500000000000000 / 158496250072115617), (18331 / 10)⟩, .inl ⟨1, 1452⟩⟩,
  ⟨⟨(18331 / 10), (18349 / 10)⟩, .inl ⟨0, 916⟩⟩,
  ⟨⟨(18349 / 10), (18351 / 10)⟩, .inl ⟨1, 1453⟩⟩,
  ⟨⟨(18351 / 10), (18369 / 10)⟩, .inl ⟨0, 917⟩⟩,
  ⟨⟨(18369 / 10), (18371 / 10)⟩, .inl ⟨1, 1455⟩⟩,
  ⟨⟨(18371 / 10), (18389 / 10)⟩, .inl ⟨0, 918⟩⟩,
  ⟨⟨(18389 / 10), (14574375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1456⟩⟩,
  ⟨⟨(14574375000000000000 / 7924812503605781), (18391 / 10)⟩, .inl ⟨2, 2134⟩⟩,
  ⟨⟨(18391 / 10), (18409 / 10)⟩, .inl ⟨0, 919⟩⟩,
  ⟨⟨(18409 / 10), (18411 / 10)⟩, .inl ⟨1, 1458⟩⟩,
  ⟨⟨(18411 / 10), (18429 / 10)⟩, .inl ⟨0, 920⟩⟩,
  ⟨⟨(18429 / 10), (8558281286067920037957 / 4643856189774724660)⟩, .inr ⟨false, 921, 1460, 2139⟩⟩,
  ⟨⟨(8558281286067920037957 / 4643856189774724660), (17116681286067920037957 / 9287712379549449320)⟩, .inr ⟨false, 921, 1460, 2139⟩⟩,
  ⟨⟨(17116681286067920037957 / 9287712379549449320), (427920000000000000000 / 232192809488736233)⟩, .inr ⟨true, 921, 1460, 2139⟩⟩,
  ⟨⟨(427920000000000000000 / 232192809488736233), (292112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2139⟩⟩,
  ⟨⟨(292112500000000000000 / 158496250072115617), (18431 / 10)⟩, .inl ⟨1, 1460⟩⟩,
  ⟨⟨(18431 / 10), (18449 / 10)⟩, .inl ⟨0, 921⟩⟩,
  ⟨⟨(18449 / 10), (18451 / 10)⟩, .inl ⟨1, 1461⟩⟩,
  ⟨⟨(18451 / 10), (18469 / 10)⟩, .inl ⟨0, 922⟩⟩,
  ⟨⟨(18469 / 10), (18471 / 10)⟩, .inl ⟨1, 1463⟩⟩,
  ⟨⟨(18471 / 10), (18489 / 10)⟩, .inl ⟨0, 923⟩⟩,
  ⟨⟨(18489 / 10), (18491 / 10)⟩, .inl ⟨1, 1464⟩⟩,
  ⟨⟨(18491 / 10), (18509 / 10)⟩, .inl ⟨0, 924⟩⟩,
  ⟨⟨(18509 / 10), (18511 / 10)⟩, .inl ⟨1, 1466⟩⟩,
  ⟨⟨(18511 / 10), (18529 / 10)⟩, .inl ⟨0, 925⟩⟩,
  ⟨⟨(18529 / 10), (14684375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1467⟩⟩,
  ⟨⟨(14684375000000000000 / 7924812503605781), (18531 / 10)⟩, .inl ⟨2, 2150⟩⟩,
  ⟨⟨(18531 / 10), (18549 / 10)⟩, .inl ⟨0, 926⟩⟩,
  ⟨⟨(18549 / 10), (18551 / 10)⟩, .inl ⟨1, 1469⟩⟩,
  ⟨⟨(18551 / 10), (18569 / 10)⟩, .inl ⟨0, 927⟩⟩,
  ⟨⟨(18569 / 10), (294312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2155⟩⟩,
  ⟨⟨(294312500000000000000 / 158496250072115617), (18571 / 10)⟩, .inl ⟨1, 1471⟩⟩,
  ⟨⟨(18571 / 10), (18589 / 10)⟩, .inl ⟨0, 928⟩⟩,
  ⟨⟨(18589 / 10), (18591 / 10)⟩, .inl ⟨1, 1472⟩⟩,
  ⟨⟨(18591 / 10), (18609 / 10)⟩, .inl ⟨0, 929⟩⟩,
  ⟨⟨(18609 / 10), (18611 / 10)⟩, .inl ⟨1, 1474⟩⟩,
  ⟨⟨(18611 / 10), (18629 / 10)⟩, .inl ⟨0, 930⟩⟩,
  ⟨⟨(18629 / 10), (14764375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1475⟩⟩,
  ⟨⟨(14764375000000000000 / 7924812503605781), (18631 / 10)⟩, .inl ⟨2, 2162⟩⟩,
  ⟨⟨(18631 / 10), (18649 / 10)⟩, .inl ⟨0, 931⟩⟩,
  ⟨⟨(18649 / 10), (18651 / 10)⟩, .inl ⟨1, 1477⟩⟩,
  ⟨⟨(18651 / 10), (18669 / 10)⟩, .inl ⟨0, 932⟩⟩,
  ⟨⟨(18669 / 10), (5918091492596326453773 / 3169925001442312340)⟩, .inr ⟨false, 933, 1479, 2167⟩⟩,
  ⟨⟨(5918091492596326453773 / 3169925001442312340), (11836341492596326453773 / 6339850002884624680)⟩, .inr ⟨true, 933, 1479, 2167⟩⟩,
  ⟨⟨(11836341492596326453773 / 6339850002884624680), (295912500000000000000 / 158496250072115617)⟩, .inr ⟨false, 933, 1479, 2167⟩⟩,
  ⟨⟨(295912500000000000000 / 158496250072115617), (18671 / 10)⟩, .inl ⟨1, 1479⟩⟩,
  ⟨⟨(18671 / 10), (18689 / 10)⟩, .inl ⟨0, 933⟩⟩,
  ⟨⟨(18689 / 10), (18691 / 10)⟩, .inl ⟨1, 1480⟩⟩,
  ⟨⟨(18691 / 10), (18709 / 10)⟩, .inl ⟨0, 934⟩⟩,
  ⟨⟨(18709 / 10), (18711 / 10)⟩, .inl ⟨1, 1482⟩⟩,
  ⟨⟨(18711 / 10), (18729 / 10)⟩, .inl ⟨0, 935⟩⟩,
  ⟨⟨(18729 / 10), (18731 / 10)⟩, .inl ⟨1, 1483⟩⟩,
  ⟨⟨(18731 / 10), (18749 / 10)⟩, .inl ⟨0, 936⟩⟩,
  ⟨⟨(18749 / 10), (18751 / 10)⟩, .inl ⟨1, 1485⟩⟩,
  ⟨⟨(18751 / 10), (18769 / 10)⟩, .inl ⟨0, 937⟩⟩,
  ⟨⟨(18769 / 10), (14874375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1486⟩⟩,
  ⟨⟨(14874375000000000000 / 7924812503605781), (297512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2178⟩⟩,
  ⟨⟨(297512500000000000000 / 158496250072115617), (18771 / 10)⟩, .inl ⟨1, 1487⟩⟩,
  ⟨⟨(18771 / 10), (18789 / 10)⟩, .inl ⟨0, 938⟩⟩,
  ⟨⟨(18789 / 10), (18791 / 10)⟩, .inl ⟨1, 1488⟩⟩,
  ⟨⟨(18791 / 10), (18809 / 10)⟩, .inl ⟨0, 939⟩⟩,
  ⟨⟨(18809 / 10), (18811 / 10)⟩, .inl ⟨1, 1490⟩⟩,
  ⟨⟨(18811 / 10), (18829 / 10)⟩, .inl ⟨0, 940⟩⟩,
  ⟨⟨(18829 / 10), (18831 / 10)⟩, .inl ⟨1, 1491⟩⟩,
  ⟨⟨(18831 / 10), (18849 / 10)⟩, .inl ⟨0, 941⟩⟩,
  ⟨⟨(18849 / 10), (18851 / 10)⟩, .inl ⟨1, 1493⟩⟩,
  ⟨⟨(18851 / 10), (18869 / 10)⟩, .inl ⟨0, 942⟩⟩,
  ⟨⟨(18869 / 10), (14954375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1494⟩⟩,
  ⟨⟨(14954375000000000000 / 7924812503605781), (18871 / 10)⟩, .inl ⟨2, 2190⟩⟩,
  ⟨⟨(18871 / 10), (18889 / 10)⟩, .inl ⟨0, 943⟩⟩,
  ⟨⟨(18889 / 10), (18891 / 10)⟩, .inl ⟨1, 1496⟩⟩,
  ⟨⟨(18891 / 10), (18909 / 10)⟩, .inl ⟨0, 944⟩⟩,
  ⟨⟨(18909 / 10), (299712500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2194⟩⟩,
  ⟨⟨(299712500000000000000 / 158496250072115617), (18911 / 10)⟩, .inl ⟨1, 1498⟩⟩,
  ⟨⟨(18911 / 10), (18929 / 10)⟩, .inl ⟨0, 945⟩⟩,
  ⟨⟨(18929 / 10), (18931 / 10)⟩, .inl ⟨1, 1499⟩⟩,
  ⟨⟨(18931 / 10), (18949 / 10)⟩, .inl ⟨0, 946⟩⟩,
  ⟨⟨(18949 / 10), (18951 / 10)⟩, .inl ⟨1, 1501⟩⟩,
  ⟨⟨(18951 / 10), (18969 / 10)⟩, .inl ⟨0, 947⟩⟩,
  ⟨⟨(18969 / 10), (18971 / 10)⟩, .inl ⟨1, 1502⟩⟩,
  ⟨⟨(18971 / 10), (18989 / 10)⟩, .inl ⟨0, 948⟩⟩,
  ⟨⟨(18989 / 10), (18991 / 10)⟩, .inl ⟨1, 1504⟩⟩,
  ⟨⟨(18991 / 10), (19009 / 10)⟩, .inl ⟨0, 949⟩⟩,
  ⟨⟨(19009 / 10), (15064375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1505⟩⟩,
  ⟨⟨(15064375000000000000 / 7924812503605781), (301312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2206⟩⟩,
  ⟨⟨(301312500000000000000 / 158496250072115617), (19011 / 10)⟩, .inl ⟨1, 1506⟩⟩,
  ⟨⟨(19011 / 10), (19029 / 10)⟩, .inl ⟨0, 950⟩⟩,
  ⟨⟨(19029 / 10), (19031 / 10)⟩, .inl ⟨1, 1507⟩⟩,
  ⟨⟨(19031 / 10), (19049 / 10)⟩, .inl ⟨0, 951⟩⟩,
  ⟨⟨(19049 / 10), (19051 / 10)⟩, .inl ⟨1, 1509⟩⟩,
  ⟨⟨(19051 / 10), (19069 / 10)⟩, .inl ⟨0, 952⟩⟩,
  ⟨⟨(19069 / 10), (19071 / 10)⟩, .inl ⟨1, 1510⟩⟩,
  ⟨⟨(19071 / 10), (19089 / 10)⟩, .inl ⟨0, 953⟩⟩,
  ⟨⟨(19089 / 10), (19091 / 10)⟩, .inl ⟨1, 1512⟩⟩,
  ⟨⟨(19091 / 10), (19109 / 10)⟩, .inl ⟨0, 954⟩⟩,
  ⟨⟨(19109 / 10), (15144375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1513⟩⟩,
  ⟨⟨(15144375000000000000 / 7924812503605781), (19111 / 10)⟩, .inl ⟨2, 2218⟩⟩,
  ⟨⟨(19111 / 10), (19129 / 10)⟩, .inl ⟨0, 955⟩⟩  ], ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem boundedCellsPart15_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck (19129 / 10) 2002 cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  refine ⟨[
  ⟨⟨(19129 / 10), (19131 / 10)⟩, .inl ⟨1, 1515⟩⟩,
  ⟨⟨(19131 / 10), (19149 / 10)⟩, .inl ⟨0, 956⟩⟩,
  ⟨⟨(19149 / 10), (303512500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2222⟩⟩,
  ⟨⟨(303512500000000000000 / 158496250072115617), (19151 / 10)⟩, .inl ⟨1, 1517⟩⟩,
  ⟨⟨(19151 / 10), (19169 / 10)⟩, .inl ⟨0, 957⟩⟩,
  ⟨⟨(19169 / 10), (19171 / 10)⟩, .inl ⟨1, 1518⟩⟩,
  ⟨⟨(19171 / 10), (19189 / 10)⟩, .inl ⟨0, 958⟩⟩,
  ⟨⟨(19189 / 10), (19191 / 10)⟩, .inl ⟨1, 1520⟩⟩,
  ⟨⟨(19191 / 10), (19209 / 10)⟩, .inl ⟨0, 959⟩⟩,
  ⟨⟨(19209 / 10), (19211 / 10)⟩, .inl ⟨1, 1521⟩⟩,
  ⟨⟨(19211 / 10), (19229 / 10)⟩, .inl ⟨0, 960⟩⟩,
  ⟨⟨(19229 / 10), (19231 / 10)⟩, .inl ⟨1, 1523⟩⟩,
  ⟨⟨(19231 / 10), (19249 / 10)⟩, .inl ⟨0, 961⟩⟩,
  ⟨⟨(19249 / 10), (305112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2234⟩⟩,
  ⟨⟨(305112500000000000000 / 158496250072115617), (19251 / 10)⟩, .inl ⟨1, 1525⟩⟩,
  ⟨⟨(19251 / 10), (19269 / 10)⟩, .inl ⟨0, 962⟩⟩,
  ⟨⟨(19269 / 10), (19271 / 10)⟩, .inl ⟨1, 1526⟩⟩,
  ⟨⟨(19271 / 10), (19289 / 10)⟩, .inl ⟨0, 963⟩⟩,
  ⟨⟨(19289 / 10), (19291 / 10)⟩, .inl ⟨1, 1528⟩⟩,
  ⟨⟨(19291 / 10), (19309 / 10)⟩, .inl ⟨0, 964⟩⟩,
  ⟨⟨(19309 / 10), (19311 / 10)⟩, .inl ⟨1, 1529⟩⟩,
  ⟨⟨(19311 / 10), (19329 / 10)⟩, .inl ⟨0, 965⟩⟩,
  ⟨⟨(19329 / 10), (19331 / 10)⟩, .inl ⟨1, 1531⟩⟩,
  ⟨⟨(19331 / 10), (19349 / 10)⟩, .inl ⟨0, 966⟩⟩,
  ⟨⟨(19349 / 10), (2190625000000000000 / 1132116071943683)⟩, .inl ⟨1, 1532⟩⟩,
  ⟨⟨(2190625000000000000 / 1132116071943683), (87626328108182209733 / 45284642877747320)⟩, .inr ⟨false, 967, 1533, 2246⟩⟩,
  ⟨⟨(87626328108182209733 / 45284642877747320), (43813828108182209733 / 22642321438873660)⟩, .inr ⟨true, 967, 1533, 2246⟩⟩,
  ⟨⟨(43813828108182209733 / 22642321438873660), (19351 / 10)⟩, .inr ⟨false, 967, 1533, 2246⟩⟩,
  ⟨⟨(19351 / 10), (19369 / 10)⟩, .inl ⟨0, 967⟩⟩,
  ⟨⟨(19369 / 10), (19371 / 10)⟩, .inl ⟨1, 1534⟩⟩,
  ⟨⟨(19371 / 10), (19389 / 10)⟩, .inl ⟨0, 968⟩⟩,
  ⟨⟨(19389 / 10), (307312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2250⟩⟩,
  ⟨⟨(307312500000000000000 / 158496250072115617), (19391 / 10)⟩, .inl ⟨1, 1536⟩⟩,
  ⟨⟨(19391 / 10), (19409 / 10)⟩, .inl ⟨0, 969⟩⟩,
  ⟨⟨(19409 / 10), (19411 / 10)⟩, .inl ⟨1, 1537⟩⟩,
  ⟨⟨(19411 / 10), (19429 / 10)⟩, .inl ⟨0, 970⟩⟩,
  ⟨⟨(19429 / 10), (19431 / 10)⟩, .inl ⟨1, 1539⟩⟩,
  ⟨⟨(19431 / 10), (19449 / 10)⟩, .inl ⟨0, 971⟩⟩,
  ⟨⟨(19449 / 10), (15414375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1540⟩⟩,
  ⟨⟨(15414375000000000000 / 7924812503605781), (19451 / 10)⟩, .inl ⟨2, 2257⟩⟩,
  ⟨⟨(19451 / 10), (19469 / 10)⟩, .inl ⟨0, 972⟩⟩,
  ⟨⟨(19469 / 10), (19471 / 10)⟩, .inl ⟨1, 1542⟩⟩,
  ⟨⟨(19471 / 10), (19489 / 10)⟩, .inl ⟨0, 973⟩⟩,
  ⟨⟨(19489 / 10), (308912500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2262⟩⟩,
  ⟨⟨(308912500000000000000 / 158496250072115617), (19491 / 10)⟩, .inl ⟨1, 1544⟩⟩,
  ⟨⟨(19491 / 10), (19509 / 10)⟩, .inl ⟨0, 974⟩⟩,
  ⟨⟨(19509 / 10), (19511 / 10)⟩, .inl ⟨1, 1545⟩⟩,
  ⟨⟨(19511 / 10), (19529 / 10)⟩, .inl ⟨0, 975⟩⟩,
  ⟨⟨(19529 / 10), (19531 / 10)⟩, .inl ⟨1, 1547⟩⟩,
  ⟨⟨(19531 / 10), (19549 / 10)⟩, .inl ⟨0, 976⟩⟩,
  ⟨⟨(19549 / 10), (19551 / 10)⟩, .inl ⟨1, 1548⟩⟩,
  ⟨⟨(19551 / 10), (19569 / 10)⟩, .inl ⟨0, 977⟩⟩,
  ⟨⟨(19569 / 10), (19571 / 10)⟩, .inl ⟨1, 1550⟩⟩,
  ⟨⟨(19571 / 10), (19589 / 10)⟩, .inl ⟨0, 978⟩⟩,
  ⟨⟨(19589 / 10), (15524375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1551⟩⟩,
  ⟨⟨(15524375000000000000 / 7924812503605781), (113720000000000000000 / 58048202372184059)⟩, .inl ⟨2, 2273⟩⟩,
  ⟨⟨(113720000000000000000 / 58048202372184059), (19591 / 10)⟩, .inr ⟨false, 979, 1552, 2274⟩⟩,
  ⟨⟨(19591 / 10), (19609 / 10)⟩, .inl ⟨0, 979⟩⟩,
  ⟨⟨(19609 / 10), (19611 / 10)⟩, .inl ⟨1, 1553⟩⟩,
  ⟨⟨(19611 / 10), (19629 / 10)⟩, .inl ⟨0, 980⟩⟩,
  ⟨⟨(19629 / 10), (311112500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2278⟩⟩,
  ⟨⟨(311112500000000000000 / 158496250072115617), (19631 / 10)⟩, .inl ⟨1, 1555⟩⟩,
  ⟨⟨(19631 / 10), (19649 / 10)⟩, .inl ⟨0, 981⟩⟩,
  ⟨⟨(19649 / 10), (19651 / 10)⟩, .inl ⟨1, 1556⟩⟩,
  ⟨⟨(19651 / 10), (19669 / 10)⟩, .inl ⟨0, 982⟩⟩,
  ⟨⟨(19669 / 10), (19671 / 10)⟩, .inl ⟨1, 1558⟩⟩,
  ⟨⟨(19671 / 10), (19689 / 10)⟩, .inl ⟨0, 983⟩⟩,
  ⟨⟨(19689 / 10), (15604375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1559⟩⟩,
  ⟨⟨(15604375000000000000 / 7924812503605781), (19691 / 10)⟩, .inl ⟨2, 2285⟩⟩,
  ⟨⟨(19691 / 10), (19709 / 10)⟩, .inl ⟨0, 984⟩⟩,
  ⟨⟨(19709 / 10), (19711 / 10)⟩, .inl ⟨1, 1561⟩⟩,
  ⟨⟨(19711 / 10), (19729 / 10)⟩, .inl ⟨0, 985⟩⟩,
  ⟨⟨(19729 / 10), (6254097517672769007793 / 3169925001442312340)⟩, .inr ⟨false, 986, 1563, 2290⟩⟩,
  ⟨⟨(6254097517672769007793 / 3169925001442312340), (12508347517672769007793 / 6339850002884624680)⟩, .inr ⟨true, 986, 1563, 2290⟩⟩,
  ⟨⟨(12508347517672769007793 / 6339850002884624680), (312712500000000000000 / 158496250072115617)⟩, .inr ⟨false, 986, 1563, 2290⟩⟩,
  ⟨⟨(312712500000000000000 / 158496250072115617), (19731 / 10)⟩, .inl ⟨1, 1563⟩⟩,
  ⟨⟨(19731 / 10), (19749 / 10)⟩, .inl ⟨0, 986⟩⟩,
  ⟨⟨(19749 / 10), (19751 / 10)⟩, .inl ⟨1, 1564⟩⟩,
  ⟨⟨(19751 / 10), (19769 / 10)⟩, .inl ⟨0, 987⟩⟩,
  ⟨⟨(19769 / 10), (19771 / 10)⟩, .inl ⟨1, 1566⟩⟩,
  ⟨⟨(19771 / 10), (19789 / 10)⟩, .inl ⟨0, 988⟩⟩,
  ⟨⟨(19789 / 10), (19791 / 10)⟩, .inl ⟨1, 1567⟩⟩,
  ⟨⟨(19791 / 10), (19809 / 10)⟩, .inl ⟨0, 989⟩⟩,
  ⟨⟨(19809 / 10), (19811 / 10)⟩, .inl ⟨1, 1569⟩⟩,
  ⟨⟨(19811 / 10), (19829 / 10)⟩, .inl ⟨0, 990⟩⟩,
  ⟨⟨(19829 / 10), (15714375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1570⟩⟩,
  ⟨⟨(15714375000000000000 / 7924812503605781), (314312500000000000000 / 158496250072115617)⟩, .inl ⟨2, 2301⟩⟩,
  ⟨⟨(314312500000000000000 / 158496250072115617), (19831 / 10)⟩, .inl ⟨1, 1571⟩⟩,
  ⟨⟨(19831 / 10), (19849 / 10)⟩, .inl ⟨0, 991⟩⟩,
  ⟨⟨(19849 / 10), (19851 / 10)⟩, .inl ⟨1, 1572⟩⟩,
  ⟨⟨(19851 / 10), (19869 / 10)⟩, .inl ⟨0, 992⟩⟩,
  ⟨⟨(19869 / 10), (19871 / 10)⟩, .inl ⟨1, 1574⟩⟩,
  ⟨⟨(19871 / 10), (19889 / 10)⟩, .inl ⟨0, 993⟩⟩,
  ⟨⟨(19889 / 10), (19891 / 10)⟩, .inl ⟨1, 1575⟩⟩,
  ⟨⟨(19891 / 10), (19909 / 10)⟩, .inl ⟨0, 994⟩⟩,
  ⟨⟨(19909 / 10), (19911 / 10)⟩, .inl ⟨1, 1577⟩⟩,
  ⟨⟨(19911 / 10), (19929 / 10)⟩, .inl ⟨0, 995⟩⟩,
  ⟨⟨(19929 / 10), (15794375000000000000 / 7924812503605781)⟩, .inl ⟨1, 1578⟩⟩,
  ⟨⟨(15794375000000000000 / 7924812503605781), (19931 / 10)⟩, .inl ⟨2, 2313⟩⟩,
  ⟨⟨(19931 / 10), (19949 / 10)⟩, .inl ⟨0, 996⟩⟩,
  ⟨⟨(19949 / 10), (19951 / 10)⟩, .inl ⟨1, 1580⟩⟩,
  ⟨⟨(19951 / 10), (19969 / 10)⟩, .inl ⟨0, 997⟩⟩,
  ⟨⟨(19969 / 10), (720000000000000000 / 360547840821019)⟩, .inl ⟨2, 2317⟩⟩,
  ⟨⟨(720000000000000000 / 360547840821019), (316512500000000000000 / 158496250072115617)⟩, .inr ⟨false, 998, 1582, 2318⟩⟩,
  ⟨⟨(316512500000000000000 / 158496250072115617), (19971 / 10)⟩, .inl ⟨1, 1582⟩⟩,
  ⟨⟨(19971 / 10), (19989 / 10)⟩, .inl ⟨0, 998⟩⟩,
  ⟨⟨(19989 / 10), (19991 / 10)⟩, .inl ⟨1, 1583⟩⟩,
  ⟨⟨(19991 / 10), (20009 / 10)⟩, .inl ⟨0, 999⟩⟩,
  ⟨⟨(20009 / 10), (20011 / 10)⟩, .inl ⟨1, 1585⟩⟩,
  ⟨⟨(20011 / 10), 2002⟩, .inl ⟨0, 1000⟩⟩  ], ?_⟩
  decide +kernel

private theorem boundedCells_checked :
  let trigPartialRat := (fun (offset count : ℕ) (x : ℚ) => (∑ i ∈ range count, (-1) ^ i * (x ^ (2 * i + offset) / ((2 * i + offset).factorial : ℚ)) : ℚ))
  let sineLower := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 10 x else -trigPartialRat 1 11 (-x) : ℚ))
  let sineUpper := (fun (x : ℚ) => (if 0 ≤ x then trigPartialRat 1 11 x else -trigPartialRat 1 10 (-x) : ℚ))
  let phaseValid := (fun (bounds : (ℚ × ℚ)) => (-1 ≤ bounds.1 ∧ bounds.2 ≤ 1 : Prop))
  let phaseAbsLow := (fun (bounds : (ℚ × ℚ)) => (max 0 (max bounds.1 (-bounds.2)) : ℚ))
  let phaseAbsHigh := (fun (bounds : (ℚ × ℚ)) => (max (-bounds.1) bounds.2 : ℚ))
  let cosineLower := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 10 (phaseAbsHigh bounds) : ℚ))
  let cosineUpper := (fun (bounds : (ℚ × ℚ)) => (trigPartialRat 0 11 (phaseAbsLow bounds) : ℚ))
  let frequencyLow := (fun (i : Fin 3) => (![1, 1.58496250072115617, 2.32192809488736233] i : ℚ))
  let frequencyHigh := (fun (i : Fin 3) => (![1, 1.58496250072115620, 2.32192809488736236] i : ℚ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let circleLow := (3.14159265358979323846 : ℚ)
  let circleHigh := (3.14159265358979323847 : ℚ)
  let angleInterval := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (k : ℤ) => (let a := frequencyLow i * arg.1 - (2 * (k : ℚ) + 1)
  let b := frequencyHigh i * arg.2 - (2 * (k : ℚ) + 1)
  ⟨min (a * circleLow) (a * circleHigh), max (b * circleLow) (b * circleHigh)⟩ : (ℚ × ℚ)))
  let weights := (fun x y z : ℚ => 15 * x + 10 * y + 6 * z)
  let gapTest := (fun (arg : (ℚ × ℚ)) (i : Fin 3) (left : ℤ) =>
  2 * (left : ℚ) + 1 + radius i ≤ frequencyLow i * arg.1 ∧
    frequencyHigh i * arg.2 ≤ 2 * (left : ℚ) + 3 - radius i)
  let realTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (cosineUpper a) (cosineUpper b) (cosineUpper c) < 30 ∨
      30 < weights (cosineLower a) (cosineLower b) (cosineLower c)))
  let imagTest := (fun (arg : (ℚ × ℚ)) (k₂ k₃ k₅ : ℤ) =>
  let a := angleInterval arg 0 k₂
  let b := angleInterval arg 1 k₃
  let c := angleInterval arg 2 k₅
  phaseValid a ∧ phaseValid b ∧ phaseValid c ∧
    (weights (sineUpper a.2) (sineUpper b.2) (sineUpper c.2) < 0 ∨
      0 < weights (sineLower a.1) (sineLower b.1) (sineLower c.1)))
  let checkTest := (fun (cell : ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  match cell.2 with
  | .inl (i, left) => decide (gapTest cell.1 i left)
  | .inr (true, k₂, k₃, k₅) => decide (realTest cell.1 k₂ k₃ k₅)
  | .inr (false, k₂, k₃, k₅) => decide (imagTest cell.1 k₂ k₃ k₅))
  let coverCheck := (fun (start finish : ℚ) (cells : List ((ℚ × ℚ) × ((Fin 3 × ℤ) ⊕ (Bool × ℤ × ℤ × ℤ)))) =>
  (cells.foldr (fun head tail left =>
    (decide (head.1.1 = left ∧ 0 ≤ head.1.1 ∧ head.1.1 ≤ head.1.2) &&
      checkTest head) && tail head.1.2) (fun left => decide (left = finish))) start)
  ∃ cells, coverCheck 0 2002 cells = true := by
  intro trigPartialRat sineLower sineUpper phaseValid phaseAbsLow phaseAbsHigh cosineLower cosineUpper frequencyLow frequencyHigh radius circleLow circleHigh angleInterval weights gapTest realTest imagTest checkTest coverCheck
  exact coverCheck_exists_join boundedCellsPart0_checked (
    coverCheck_exists_join boundedCellsPart1_checked (
    coverCheck_exists_join boundedCellsPart2_checked (
    coverCheck_exists_join boundedCellsPart3_checked (
    coverCheck_exists_join boundedCellsPart4_checked (
    coverCheck_exists_join boundedCellsPart5_checked (
    coverCheck_exists_join boundedCellsPart6_checked (
    coverCheck_exists_join boundedCellsPart7_checked (
    coverCheck_exists_join boundedCellsPart8_checked (
    coverCheck_exists_join boundedCellsPart9_checked (
    coverCheck_exists_join boundedCellsPart10_checked (
    coverCheck_exists_join boundedCellsPart11_checked (
    coverCheck_exists_join boundedCellsPart12_checked (
    coverCheck_exists_join boundedCellsPart13_checked (
    coverCheck_exists_join boundedCellsPart14_checked (
    boundedCellsPart15_checked)))))))))))))))

theorem bounded_phase_exclusion :
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let MeetsWindows := (fun (r : ℝ) => (∀ i : Fin 3, ∃ k : ℤ, |frequency i * r - (2 * (k : ℝ) + 1)| < (radius i : ℝ) : Prop))
  let HasRealZero := (fun (r : ℝ) => (30 + 15 * Real.cos ((frequency 0 * r) * Real.pi) +
    10 * Real.cos ((frequency 1 * r) * Real.pi) + 6 * Real.cos ((frequency 2 * r) * Real.pi) = 0 : Prop))
  let HasImagZero := (fun (r : ℝ) => (15 * Real.sin ((frequency 0 * r) * Real.pi) +
    10 * Real.sin ((frequency 1 * r) * Real.pi) + 6 * Real.sin ((frequency 2 * r) * Real.pi) = 0 : Prop))
  ∀ {r : ℝ} (positive : 0 < r) (upper : r ≤ 2002)
    (windows : MeetsWindows r) (zeroR : HasRealZero r) (zeroI : HasImagZero r),
    False := by
  intro frequency radius MeetsWindows HasRealZero HasImagZero r positive upper windows zeroR zeroI
  obtain ⟨cells, checked⟩ := boundedCells_checked
  exact cover_excludes cells checked (by simpa using positive) (by simpa using upper) windows zeroR zeroI

open ComplexConjugate

theorem phaseTerm_norm :
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
  ∀ (r : ℝ) (i : Fin 3),
    ‖phaseTerm r i‖ = 1 := by
  intro frequency phaseTerm r i
  simp [phaseTerm, Complex.norm_exp, Complex.mul_re]

private theorem phaseTerm_re :
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
  ∀ (r : ℝ) (i : Fin 3),
    (phaseTerm r i).re = Real.cos (frequency i * r * Real.pi) := by
  intro frequency phaseTerm r i
  exact Complex.exp_ofReal_mul_I_re _

private theorem phaseTerm_im :
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
  ∀ (r : ℝ) (i : Fin 3),
    (phaseTerm r i).im = Real.sin (frequency i * r * Real.pi) := by
  intro frequency phaseTerm r i
  exact Complex.exp_ofReal_mul_I_im _

theorem normalizedSum_zero_properties :
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let MeetsWindows := (fun (r : ℝ) => (∀ i : Fin 3, ∃ k : ℤ, |frequency i * r - (2 * (k : ℝ) + 1)| < (radius i : ℝ) : Prop))
  let HasRealZero := (fun (r : ℝ) => (30 + 15 * Real.cos ((frequency 0 * r) * Real.pi) +
    10 * Real.cos ((frequency 1 * r) * Real.pi) + 6 * Real.cos ((frequency 2 * r) * Real.pi) = 0 : Prop))
  let HasImagZero := (fun (r : ℝ) => (15 * Real.sin ((frequency 0 * r) * Real.pi) +
    10 * Real.sin ((frequency 1 * r) * Real.pi) + 6 * Real.sin ((frequency 2 * r) * Real.pi) = 0 : Prop))
  let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
  let normalizedSum := (fun (r : ℝ) => (30 + 15 * phaseTerm r 0 + 10 * phaseTerm r 1 + 6 * phaseTerm r 2 : ℂ))
  ∀ {r : ℝ} (zero : normalizedSum r = 0),
    MeetsWindows r ∧ HasRealZero r ∧ HasImagZero r := by
  intro frequency radius MeetsWindows HasRealZero HasImagZero phaseTerm normalizedSum r zero
  have phases := zero_forces_phase_bounds (phaseTerm_norm r 0) (phaseTerm_norm r 1) (phaseTerm_norm r 2) zero
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [phaseTerm_re, phaseTerm_re, phaseTerm_re] at phases
    fin_cases i
    · simpa [frequency, radius] using two_phase_near_odd phases.1
    · simpa [frequency, radius] using three_phase_near_odd phases.2.1
    · simpa [frequency, radius] using five_phase_near_odd phases.2.2
  · have real := congrArg Complex.re zero
    norm_num [normalizedSum, Complex.add_re, Complex.mul_re, phaseTerm_re] at real
    have re (i : Fin 3) : (phaseTerm r i).re = Real.cos (frequency i * r * Real.pi) := phaseTerm_re r i
    rw [re, re, re] at real
    exact real
  · have imag := congrArg Complex.im zero
    norm_num [normalizedSum, Complex.add_im, Complex.mul_im, phaseTerm_im] at imag
    have im (i : Fin 3) : (phaseTerm r i).im = Real.sin (frequency i * r * Real.pi) := phaseTerm_im r i
    rw [im, im, im] at imag
    exact imag

theorem normalizedSum_at_zero :
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
  let normalizedSum := (fun (r : ℝ) => (30 + 15 * phaseTerm r 0 + 10 * phaseTerm r 1 + 6 * phaseTerm r 2 : ℂ))
  normalizedSum 0 = 61 := by
  intro frequency phaseTerm normalizedSum
  norm_num [normalizedSum, phaseTerm]

theorem normalizedSum_neg :
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
  let normalizedSum := (fun (r : ℝ) => (30 + 15 * phaseTerm r 0 + 10 * phaseTerm r 1 + 6 * phaseTerm r 2 : ℂ))
  ∀ (r : ℝ),
    normalizedSum (-r) = conj (normalizedSum r) := by
  intro frequency phaseTerm normalizedSum r
  have term (i : Fin 3) : phaseTerm (-r) i = conj (phaseTerm r i) := by
    dsimp only [phaseTerm]
    rw [← Complex.exp_conj]
    apply congrArg Complex.exp
    simp [map_mul]
  norm_num [normalizedSum, term, map_add, map_mul, Complex.conj_ofNat]

theorem phaseTerm_from_time :
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
  let base := (fun (i : Fin 3) => (![2, 3, 5] i : ℕ))
  ∀ (t : ℝ) (i : Fin 3),
    phaseTerm (-(t * Real.log 2) / Real.pi) i =
      Complex.exp (-(t * Complex.I) * ((Real.log (base i) : ℝ) : ℂ)) := by
  intro frequency phaseTerm base t i
  have logNonzero := (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
  have normalize : frequency i * (-(t * Real.log 2) / Real.pi) * Real.pi = -(t * Real.log (base i)) := by
    fin_cases i <;> simp [frequency, base] <;> field_simp [Real.pi_ne_zero, logNonzero]
  dsimp only [phaseTerm]
  rw [normalize]
  push_cast
  congr 1
  ring

open ComplexConjugate Finset

theorem normalizedSum_nonzero_on_certified_interval :
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
  let normalizedSum := (fun (r : ℝ) => (30 + 15 * phaseTerm r 0 + 10 * phaseTerm r 1 + 6 * phaseTerm r 2 : ℂ))
  ∀ {r : ℝ} (bound : |r| ≤ 2002),
    normalizedSum r ≠ 0 := by
  intro frequency phaseTerm normalizedSum r bound
  have positiveCase (r : ℝ) (positive : 0 < r) (upper : r ≤ 2002) : normalizedSum r ≠ 0 := by
    intro zero
    obtain ⟨windows, zeroR, zeroI⟩ := normalizedSum_zero_properties zero
    exact bounded_phase_exclusion positive upper windows zeroR zeroI
  rcases lt_trichotomy r 0 with negative | rfl | positive
  · have logBound : -r ≤ 2002 := abs_of_neg negative ▸ bound
    intro zero
    apply positiveCase (-r) (by linarith) logBound
    have reflection : normalizedSum (-r) = conj (normalizedSum r) := normalizedSum_neg r
    rw [reflection, zero, map_zero]
  · have atZero : normalizedSum 0 = 61 := normalizedSum_at_zero
    norm_num [atZero]
  · exact positiveCase r positive (abs_of_nonneg positive.le ▸ bound)

/-- The same formula as `Erdos967.summand` in FormalConjectures. -/

theorem dirichletTerm_exp :
  let dirichletTerm := (fun (t : ℝ) (n : ℕ) => (1 / (n : ℂ) ^ (1 + t * Complex.I : ℂ) : ℂ))
  ∀ (t : ℝ) (n : ℕ) (positive : 0 < n),
    dirichletTerm t n = Complex.exp (-(t * Complex.I) * ((Real.log n : ℝ) : ℂ)) / (n : ℂ) := by
  intro dirichletTerm t n positive
  have nonzero : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have log : Complex.log (n : ℂ) = (Real.log n : ℝ) := by
    rw [Complex.ofReal_log (Nat.cast_nonneg n)]
    simp
  have exp : Complex.exp ((Real.log n : ℝ) : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast positive)]
    simp
  dsimp only [dirichletTerm]
  rw [Complex.cpow_def_of_ne_zero nonzero, log, mul_add, mul_one, Complex.exp_add, exp,
    show -(t * Complex.I) * ((Real.log n : ℝ) : ℂ) = -(((Real.log n : ℝ) : ℂ) * (t * Complex.I)) by ring,
    Complex.exp_neg]
  field_simp

theorem normalizedSum_from_time :
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
  let normalizedSum := (fun (r : ℝ) => (30 + 15 * phaseTerm r 0 + 10 * phaseTerm r 1 + 6 * phaseTerm r 2 : ℂ))
  let dirichletTerm := (fun (t : ℝ) (n : ℕ) => (1 / (n : ℂ) ^ (1 + t * Complex.I : ℂ) : ℂ))
  ∀ (t : ℝ),
    normalizedSum (-(t * Real.log 2) / Real.pi) =
      30 * (1 + ∑ n ∈ ({2, 3, 5} : Finset ℕ), dirichletTerm t n) := by
  intro frequency phaseTerm normalizedSum dirichletTerm t
  have termTwo : dirichletTerm t 2 = Complex.exp (-(t * Complex.I) * (Real.log 2 : ℝ)) / 2 :=
    dirichletTerm_exp t 2 (by norm_num)
  have termThree : dirichletTerm t 3 = Complex.exp (-(t * Complex.I) * (Real.log 3 : ℝ)) / 3 :=
    dirichletTerm_exp t 3 (by norm_num)
  have termFive : dirichletTerm t 5 = Complex.exp (-(t * Complex.I) * (Real.log 5 : ℝ)) / 5 :=
    dirichletTerm_exp t 5 (by norm_num)
  have phaseTwo : phaseTerm (-(t * Real.log 2) / Real.pi) 0 =
      Complex.exp (-(t * Complex.I) * (Real.log 2 : ℝ)) := phaseTerm_from_time t 0
  have phaseThree : phaseTerm (-(t * Real.log 2) / Real.pi) 1 =
      Complex.exp (-(t * Complex.I) * (Real.log 3 : ℝ)) := phaseTerm_from_time t 1
  have phaseFive : phaseTerm (-(t * Real.log 2) / Real.pi) 2 =
      Complex.exp (-(t * Complex.I) * (Real.log 5 : ℝ)) := phaseTerm_from_time t 2
  dsimp only [normalizedSum]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    termTwo, termThree, termFive, phaseTwo, phaseThree, phaseFive]
  norm_num
  ring

open ComplexConjugate

-- This polynomial and its root certificate follow LordMike's merged R1.
private theorem quadratic_root (F : IntermediateField ℚ ℂ) {a b c z : ℂ}
    (aIn : a ∈ F) (bIn : b ∈ F) (cIn : c ∈ F) (nonzero : a ≠ 0)
    (relation : a * z ^ 2 + b * z + c = 0) : IsAlgebraic F z := by
  refine ⟨Polynomial.C (⟨a, aIn⟩ : F) * Polynomial.X ^ 2 +
    Polynomial.C (⟨b, bIn⟩ : F) * Polynomial.X + Polynomial.C (⟨c, cIn⟩ : F), ?_, ?_⟩
  · intro eq
    have coeff := congrArg (fun p => Polynomial.coeff p 2) eq
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at coeff
    norm_num at coeff
    exact nonzero (congrArg Subtype.val coeff)
  · simpa only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IntermediateField.algebraMap_apply] using relation

theorem algebraic_first_phase_forces_all {u v w : ℂ} (uUnit : ‖u‖ = 1) (vUnit : ‖v‖ = 1)
    (wUnit : ‖w‖ = 1) (zero : 1 + u / 2 + v / 3 + w / 5 = 0) (uAlgebraic : IsAlgebraic ℚ u) :
    IsAlgebraic ℚ v ∧ IsAlgebraic ℚ w := by
  have nonzero {x : ℂ} (unit : ‖x‖ = 1) : x ≠ 0 := by intro eq; simp [eq] at unit
  have hu := nonzero uUnit
  have hv := nonzero vUnit
  have hw := nonzero wUnit
  have inverseZero : 1 + u⁻¹ / 2 + v⁻¹ / 3 + w⁻¹ / 5 = 0 := by
    have adj := congrArg (starRingEnd ℂ) zero
    simpa [← Complex.inv_eq_conj uUnit, ← Complex.inv_eq_conj vUnit, ← Complex.inv_eq_conj wUnit,
      Complex.conj_ofNat] using adj
  have cleared : u * v * w + v * w / 2 + u * w / 3 + u * v / 5 = 0 := by
    have factorization : u * v * w + v * w / 2 + u * w / 3 + u * v / 5 =
        u * v * w * (1 + u⁻¹ / 2 + v⁻¹ / 3 + w⁻¹ / 5) := by field_simp
    rw [factorization, inverseZero, mul_zero]
  have equation : (150 * (2 * u + 1)) * v ^ 2 + (450 * u ^ 2 + 1189 * u + 450) * v +
      (150 * u ^ 2 + 300 * u) = 0 := by
    linear_combination (-180 : ℂ) * cleared + 900 * (u * v + v / 2 + u / 3) * zero
  have leading : (150 * (2 * u + 1) : ℂ) ≠ 0 := by
    intro eq
    have uEq : u = -1 / 2 := by linear_combination eq / 300
    rw [uEq] at uUnit
    norm_num at uUnit
  let F := algebraicClosure ℚ ℂ
  letI : Algebra.IsAlgebraic ℚ F := algebraicClosure.isAlgebraic ℚ ℂ
  have mem : u ∈ F := mem_algebraicClosure_iff.mpr uAlgebraic
  have natMem (n : ℕ) : (n : ℂ) ∈ F := IntermediateField.natCast_mem _ _
  have vOver : IsAlgebraic F v := quadratic_root F
    (mul_mem (natMem 150) (add_mem (mul_mem (natMem 2) mem) (one_mem _)))
    (add_mem (add_mem (mul_mem (natMem 450) (pow_mem mem 2)) (mul_mem (natMem 1189) mem)) (natMem 450))
    (add_mem (mul_mem (natMem 150) (pow_mem mem 2)) (mul_mem (natMem 300) mem)) leading equation
  have vAlgebraic : IsAlgebraic ℚ v := vOver.restrictScalars ℚ
  have vMem : v ∈ F := mem_algebraicClosure_iff.mpr vAlgebraic
  refine ⟨vAlgebraic, mem_algebraicClosure_iff.mp ?_⟩
  have wEq : w = -5 + (-5 / 2) * u + (-5 / 3) * v := by linear_combination 5 * zero
  rw [wEq]
  exact add_mem (add_mem (neg_mem (natMem 5)) (mul_mem (div_mem (neg_mem (natMem 5)) (natMem 2)) mem))
    (mul_mem (div_mem (neg_mem (natMem 5)) (natMem 3)) vMem)

/-- A restricted Six Exponentials consequence for the three prime phases. -/
def H1 : Prop :=
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
  ∀ r : ℝ, 2002 < r → ∃ i : Fin 3, ¬ IsAlgebraic ℚ (phaseTerm r i)

/-- The two coordinates cannot vanish simultaneously beyond the certified
range, in the necessary windows, with a transcendental first phase. -/
def H2 : Prop :=
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let radius := (fun (i : Fin 3) => (![1 / 10, 1 / 8, 1 / 5] i : ℚ))
  let MeetsWindows := (fun (r : ℝ) => (∀ i : Fin 3, ∃ k : ℤ, |frequency i * r - (2 * (k : ℝ) + 1)| < (radius i : ℝ) : Prop))
  let HasRealZero := (fun (r : ℝ) => (30 + 15 * Real.cos ((frequency 0 * r) * Real.pi) +
    10 * Real.cos ((frequency 1 * r) * Real.pi) + 6 * Real.cos ((frequency 2 * r) * Real.pi) = 0 : Prop))
  let HasImagZero := (fun (r : ℝ) => (15 * Real.sin ((frequency 0 * r) * Real.pi) +
    10 * Real.sin ((frequency 1 * r) * Real.pi) + 6 * Real.sin ((frequency 2 * r) * Real.pi) = 0 : Prop))
  let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
  ∀ r : ℝ, 2002 < r → (¬ IsAlgebraic ℚ (phaseTerm r 0)) →
  MeetsWindows r → HasImagZero r → ¬ HasRealZero r

theorem main : H1 → H2 → type_of% @Erdos967.erdos_967.variants.two_three_five := by
  let frequency := (fun (i : Fin 3) => (![1, Real.log 3 / Real.log 2, Real.log 5 / Real.log 2] i : ℝ))
  let phaseTerm := (fun (r : ℝ) (i : Fin 3) => (Complex.exp ((↑(frequency i * r * Real.pi) : ℂ) * Complex.I) : ℂ))
  let normalizedSum := (fun (r : ℝ) => (30 + 15 * phaseTerm r 0 + 10 * phaseTerm r 1 + 6 * phaseTerm r 2 : ℂ))
  let dirichletTerm := (fun (t : ℝ) (n : ℕ) => (1 / (n : ℂ) ^ (1 + t * Complex.I : ℂ) : ℂ))
  intro h1 h2 t zero
  change 1 + (∑ n ∈ ({2, 3, 5} : Finset ℕ), dirichletTerm t n) = 0 at zero
  let time := -(t * Real.log 2) / Real.pi
  have timeZero : normalizedSum time = 0 := by
    have timeEq : normalizedSum time = 30 * (1 + ∑ n ∈ ({2, 3, 5} : Finset ℕ), dirichletTerm t n) :=
      normalizedSum_from_time t
    rw [timeEq, zero, mul_zero]
  let r := |time|
  have rZero : normalizedSum r = 0 := by
    dsimp only [r]
    rcases le_or_gt 0 time with nonnegative | negative
    · rwa [abs_of_nonneg nonnegative]
    · have reflection : normalizedSum (-time) = conj (normalizedSum time) := normalizedSum_neg time
      rw [abs_of_neg negative, reflection, timeZero, map_zero]
  have large : 2002 < r := by
    by_contra! small
    exact normalizedSum_nonzero_on_certified_interval (by simpa [r] using small) timeZero
  have transc : ¬ IsAlgebraic ℚ (phaseTerm r 0) := by
    intro first
    have affine : 1 + phaseTerm r 0 / 2 + phaseTerm r 1 / 3 + phaseTerm r 2 / 5 = 0 := by
      dsimp only [normalizedSum] at rZero
      linear_combination rZero / 30
    obtain ⟨second, third⟩ := algebraic_first_phase_forces_all (phaseTerm_norm r 0)
      (phaseTerm_norm r 1) (phaseTerm_norm r 2) affine first
    obtain ⟨i, forbidden⟩ := h1 r large
    apply forbidden
    fin_cases i
    · exact first
    · exact second
    · exact third
  obtain ⟨windows, zeroR, zeroI⟩ := normalizedSum_zero_properties rZero
  exact h2 r large transc windows zeroI zeroR

end OMA.R_Erdos967_erdos_967_variants_two_three_five_R2


