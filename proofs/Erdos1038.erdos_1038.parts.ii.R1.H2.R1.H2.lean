import OMAReductions.R_Erdos1038_erdos_1038_parts_ii_R1_H2_R1
import Mathlib

/-! Tao's interval-density trial from Shouqiao Wang's proof of Erdős 1038.
Port of plby/lean-proofs @8822f7ddef30fadbd92e1c6ab4ed897af356af5e,
from ShouqiaoW/erdos @dc20752268ede5a3548e3d63ae74e45c3cfcf78c.
The bridge applies the source measure directly on the pinned support and root interval.

MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
-- Credit: @marcusbuffett

section
open scoped ENNReal Real

open MeasureTheory Set Polynomial

namespace WangTrial

noncomputable section

def H (q : ℝ) : ℝ := 2 * q / (1 + q) ^ 2

def s (q : ℝ) : ℝ := (1 - q) / (1 + q)

def A (q : ℝ) : ℝ := Real.log (H q) / Real.log q

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := by
  norm_num

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def X3 : ℝ := 2 * Real.sqrt 2

lemma seven_fifths_lt_sqrt_two : (7 / 5 : ℝ) < Real.sqrt 2 := by
  have hsqrtNonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [sqrt_two_sq]

end

end WangTrial

end

section
open Set

open scoped Interval

namespace WangTrial

noncomputable section

def X19 (x : ℝ) : ℝ :=
  x - x * Real.log |x|

theorem taoLogPrimitive_zero : X19 0 = 0 := by
  simp [X19]

theorem continuous_taoLogPrimitive : Continuous X19 := by
  have hmul : Continuous (fun x : ℝ ↦ x * Real.log x) :=
    Real.continuous_mul_log
  change Continuous (fun x : ℝ ↦ x - x * Real.log |x|)
  simpa only [Real.log_abs] using! continuous_id.sub hmul

theorem hasDerivAt_taoLogPrimitive {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt X19 (-Real.log |x|) x := by
  have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.log y)
      (Real.log x + 1) x := Real.hasDerivAt_mul_log hx
  have hderiv := (hasDerivAt_id x).sub hmul
  have hderiv' : HasDerivAt (fun y : ℝ ↦ y - y * Real.log y)
      (-Real.log x) x := by
    convert! hderiv using 1
    ring
  unfold X19
  simpa only [Real.log_abs] using! hderiv'

theorem intervalIntegral_neg_log_abs (a b : ℝ) :
    (∫ x in a..b, -Real.log |x|) =
      X19 b - X19 a := by
  rw [intervalIntegral.integral_neg]
  rw [show (fun x : ℝ ↦ Real.log |x|) = Real.log by
    funext x
    exact Real.log_abs x]
  rw [integral_log]
  simp only [X19, Real.log_abs]
  ring

theorem intervalDensityPotential_eq_primitive (a b t : ℝ) :
    (∫ s in a..b, -Real.log |t - s|) =
      X19 (b - t) - X19 (a - t) := by
  calc
    (∫ s in a..b, -Real.log |t - s|) =
        ∫ s in a..b, -Real.log |s - t| := by
      apply intervalIntegral.integral_congr
      intro s _
      change -Real.log |t - s| = -Real.log |s - t|
      rw [abs_sub_comm]
    _ = ∫ x in a - t..b - t, -Real.log |x| := by
      simpa only using!
        (intervalIntegral.integral_comp_sub_right
          (fun x : ℝ ↦ -Real.log |x|) t (a := a) (b := b))
    _ = X19 (b - t) - X19 (a - t) :=
      intervalIntegral_neg_log_abs (a - t) (b - t)

def X14 : ℝ := 953 / 1250

def X12 : ℝ := 27987 / 10000

def X26 : ℝ := 2203 / 1250

def X24 : ℝ := 17987 / 10000

def X6 : ℝ := 192829 / 1000000

def X5 : ℝ := 28 / 125

def X7 : ℝ := 31 / 200

def X2 : ℝ := 163 / 100

def X1 : ℝ := 1919 / 1000

def X4 (t : ℝ) : ℝ :=
  -Real.log t +
    X6 *
      (X19 (X3 - t) -
        X19 (X2 - t)) +
    X5 *
      (X19 (X3 - t) -
        X19 (X1 - t)) -
    X7 * Real.log |X3 - t|

theorem tao_case_three_center_interval_mem_input
    {t0 t : ℝ}
    (ht0Lower : X26 ≤ t0)
    (ht0Upper : t0 ≤ X24)
    (ht : t ∈ Icc (t0 - 1) (t0 + 1)) :
    t ∈ Icc X14 X12 := by
  unfold X26 X24
    X14 X12 at *
  constructor <;> linarith [ht.1, ht.2]

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def X8 (t : ℝ) : ℝ :=
  -1 / t + X6 *
      (Real.log |X3 - t| -
        Real.log |X2 - t|) +
    X5 *
      (Real.log |X3 - t| -
        Real.log |X1 - t|) +
    X7 / (X3 - t)

theorem hasDerivAt_taoLogPrimitive_const_sub
    {c t : ℝ} (hct : c - t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ X19 (c - x))
      (Real.log |c - t|) t := by
  have hinner : HasDerivAt (fun x : ℝ ↦ c - x) (-1) t := by
    convert! (hasDerivAt_const t c).sub (hasDerivAt_id t) using 1
    ring
  have hcomp := (hasDerivAt_taoLogPrimitive hct).comp t hinner
  convert! hcomp using 1
  ring

theorem hasDerivAt_log_abs_const_sub
    {c t : ℝ} (hct : c - t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log |c - x|)
      (-1 / (c - t)) t := by
  have hinner : HasDerivAt (fun x : ℝ ↦ c - x) (-1) t := by
    convert! (hasDerivAt_const t c).sub (hasDerivAt_id t) using 1
    ring
  have hcomp := (Real.hasDerivAt_log hct).comp t hinner
  rw [show (fun x : ℝ ↦ Real.log |c - x|) =
      fun x : ℝ ↦ Real.log (c - x) by
    funext x
    exact Real.log_abs (c - x)]
  convert! hcomp using 1
  ring

theorem hasDerivAt_taoCaseThreePotential {t : ℝ}
    (ht : t ≠ 0)
    (hM : X3 - t ≠ 0)
    (ha : X2 - t ≠ 0)
    (hb : X1 - t ≠ 0) :
    HasDerivAt X4
      (X8 t) t := by
  have hzero : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-1 / t) t := by
    convert! (Real.hasDerivAt_log ht).neg using 1
    ring
  have hA := ((hasDerivAt_taoLogPrimitive_const_sub hM).sub
    (hasDerivAt_taoLogPrimitive_const_sub ha)).const_mul X6
  have hB := ((hasDerivAt_taoLogPrimitive_const_sub hM).sub
    (hasDerivAt_taoLogPrimitive_const_sub hb)).const_mul X5
  have hC := (hasDerivAt_log_abs_const_sub hM).const_mul (-X7)
  convert! ((hzero.add hA).add hB).add hC using 1
  · funext x
    unfold X4
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · unfold X8
    ring

theorem tao_case_three_inputCeiling_lt_upperEdge :
    X12 < X3 := by
  unfold X12 X3
  nlinarith [seven_fifths_lt_sqrt_two]

theorem continuousOn_taoCaseThreePotential_input :
    ContinuousOn X4
      (Icc X14 X12) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have htPos : 0 < t := by
    unfold X14 at ht
    norm_num at ht ⊢
    linarith
  have hMPos : 0 < X3 - t :=
    sub_pos.mpr (ht.2.trans_lt tao_case_three_inputCeiling_lt_upperEdge)
  have hzero : ContinuousAt (fun x : ℝ ↦ -Real.log x) t :=
    (Real.continuousAt_log htPos.ne').neg
  have hprimM : ContinuousAt
      (fun x : ℝ ↦ X19 (X3 - x)) t :=
    continuous_taoLogPrimitive.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have hprimA : ContinuousAt
      (fun x : ℝ ↦ X19 (X2 - x)) t :=
    continuous_taoLogPrimitive.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have hprimB : ContinuousAt
      (fun x : ℝ ↦ X19 (X1 - x)) t :=
    continuous_taoLogPrimitive.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have hlogM : ContinuousAt
      (fun x : ℝ ↦ Real.log |X3 - x|) t := by
    simpa only [Real.log_abs] using!
      (Real.continuousAt_log hMPos.ne').comp
        (continuousAt_const.sub continuousAt_id)
  exact (((hzero.add ((hprimM.sub hprimA).const_mul X6)).add
    ((hprimM.sub hprimB).const_mul X5)).sub
      (hlogM.const_mul X7))

end

end WangTrial

end

section
open Finset

namespace WangTrial

noncomputable section

def X28 : Nat → Rat → Rat
  | 0, _ => 0
  | n + 1, t =>
      X28 n t + 2 * t ^ (2 * n + 1) / (2 * n + 1)

def X32 (n : Nat) (t : Rat) : Rat :=
  X28 n t + 2 * t ^ (2 * n + 1) / (1 - t ^ 2)

def X29 (n : Nat) (t : ℝ) : ℝ :=
  2 * (∑ i ∈ Finset.range n,
    t ^ (2 * i + 1) / (2 * (i : ℝ) + 1))

def atanhUpperReal (n : Nat) (t : ℝ) : ℝ :=
  X29 n t + 2 * t ^ (2 * n + 1) / (1 - t ^ 2)

theorem atanhLowerRat_cast (n : Nat) (t : Rat) :
    ((X28 n t : Rat) : ℝ) = X29 n (t : ℝ) := by
  induction n with
  | zero =>
      simp [X28, X29]
  | succ n ih =>
      rw [X28]
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_pow]
      rw [ih]
      simp [X29, Finset.sum_range_succ]
      ring

theorem atanhUpperRat_cast (n : Nat) (t : Rat) :
    ((X32 n t : Rat) : ℝ) = atanhUpperReal n (t : ℝ) := by
  simp [X32, atanhUpperReal, atanhLowerRat_cast]

theorem log_lower_bound_of_rat (r t : Rat) (n : Nat)
    (ht0 : 0 ≤ (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hr : (r : ℝ) = (1 + (t : ℝ)) / (1 - (t : ℝ))) :
    ((X28 n t : Rat) : ℝ) ≤ Real.log (r : ℝ) := by
  have h := Real.sum_range_le_log_div ht0 ht1 n
  rw [atanhLowerRat_cast]
  unfold X29
  rw [hr]
  nlinarith

theorem log_upper_bound_of_rat (r t : Rat) (n : Nat)
    (ht0 : 0 ≤ (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hr : (r : ℝ) = (1 + (t : ℝ)) / (1 - (t : ℝ))) :
    Real.log (r : ℝ) ≤ ((X32 n t : Rat) : ℝ) := by
  have h := Real.log_div_le_sum_range_add ht0 ht1 n
  rw [atanhUpperRat_cast]
  unfold atanhUpperReal X29
  rw [hr]
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  calc
    Real.log ((1 + (t : ℝ)) / (1 - (t : ℝ))) =
        2 * (1 / 2 * Real.log
          ((1 + (t : ℝ)) / (1 - (t : ℝ)))) := by ring
    _ ≤ 2 * (∑ i ∈ Finset.range n,
          (t : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) +
          (t : ℝ) ^ (2 * n + 1) / (1 - (t : ℝ) ^ 2)) := h2
    _ = 2 * ∑ i ∈ Finset.range n,
          (t : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) +
          2 * (t : ℝ) ^ (2 * n + 1) / (1 - (t : ℝ) ^ 2) := by ring

end

end WangTrial

end

section
namespace WangTrial

noncomputable section

def X18 (r : Rat) : Rat := (r - 1) / (r + 1)

def X30 (n : Nat) (r : Rat) : Rat :=
  if 1 ≤ r then
    X28 n (X18 r)
  else
    -X32 n (X18 (1 / r))

def X34 (n : Nat) (r : Rat) : Rat :=
  if 1 ≤ r then
    X32 n (X18 r)
  else
    -X28 n (X18 (1 / r))

private theorem atanhParameter_nonneg_lt_one_of_one_le
    {r : Rat} (hr : (1 : Rat) ≤ r) :
    (0 : ℝ) ≤ (X18 r : Rat) ∧
      ((X18 r : Rat) : ℝ) < 1 := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  constructor
  · rw [X18]
    norm_num only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
    exact div_nonneg (by linarith) hden.le
  · rw [X18]
    norm_num only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
    rw [div_lt_one hden]
    linarith

private theorem atanhParameter_ratio_of_one_le
    {r : Rat} (hr : (1 : Rat) ≤ r) :
    (r : ℝ) =
      (1 + ((X18 r : Rat) : ℝ)) /
        (1 - ((X18 r : Rat) : ℝ)) := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : (r : ℝ) + 1 ≠ 0 := by linarith
  rw [X18]
  norm_num only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
  field_simp [hden]
  ring

theorem logLowerRat_le_log {n : Nat} {r : Rat} (hr : (0 : Rat) < r) :
    ((X30 n r : Rat) : ℝ) ≤ Real.log (r : ℝ) := by
  by_cases h1 : (1 : Rat) ≤ r
  · rw [X30, if_pos h1]
    exact log_lower_bound_of_rat r (X18 r) n
      (atanhParameter_nonneg_lt_one_of_one_le h1).1
      (atanhParameter_nonneg_lt_one_of_one_le h1).2
      (atanhParameter_ratio_of_one_le h1)
  · rw [X30, if_neg h1]
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hinv : (1 : Rat) ≤ 1 / r := by
      rw [le_div_iff₀ hr]
      simpa using! (le_of_not_ge h1)
    have hupper := log_upper_bound_of_rat (1 / r)
      (X18 (1 / r)) n
      (atanhParameter_nonneg_lt_one_of_one_le hinv).1
      (atanhParameter_nonneg_lt_one_of_one_le hinv).2
      (atanhParameter_ratio_of_one_le hinv)
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one] at hupper ⊢
    have hlog : Real.log (1 / (r : ℝ)) = -Real.log (r : ℝ) := by
      rw [one_div, Real.log_inv]
    rw [hlog] at hupper
    linarith

theorem log_le_logUpperRat {n : Nat} {r : Rat} (hr : (0 : Rat) < r) :
    Real.log (r : ℝ) ≤ ((X34 n r : Rat) : ℝ) := by
  by_cases h1 : (1 : Rat) ≤ r
  · rw [X34, if_pos h1]
    exact log_upper_bound_of_rat r (X18 r) n
      (atanhParameter_nonneg_lt_one_of_one_le h1).1
      (atanhParameter_nonneg_lt_one_of_one_le h1).2
      (atanhParameter_ratio_of_one_le h1)
  · rw [X34, if_neg h1]
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hinv : (1 : Rat) ≤ 1 / r := by
      rw [le_div_iff₀ hr]
      simpa using! (le_of_not_ge h1)
    have hlower := log_lower_bound_of_rat (1 / r)
      (X18 (1 / r)) n
      (atanhParameter_nonneg_lt_one_of_one_le hinv).1
      (atanhParameter_nonneg_lt_one_of_one_le hinv).2
      (atanhParameter_ratio_of_one_le hinv)
    norm_num only [Rat.cast_neg, Rat.cast_div, Rat.cast_one] at hlower ⊢
    have hlog : Real.log (1 / (r : ℝ)) = -Real.log (r : ℝ) := by
      rw [one_div, Real.log_inv]
    rw [hlog] at hlower
    linarith

def X27 : Nat → Rat → Rat × Rat
  | 0, r => (0, max 1 r)
  | n + 1, r =>
      let B := X27 n r
      let m := (B.1 + B.2) / 2
      if m * m ≤ r then (m, B.2) else (B.1, m)

def X31 (n : Nat) (r : Rat) : Rat := (X27 n r).1

def X33 (n : Nat) (r : Rat) : Rat := (X27 n r).2

theorem sqrtBoundsRat_invariant (n : Nat) {r : Rat} (hr : 0 ≤ r) :
    0 ≤ (X27 n r).1 ∧
      (X27 n r).1 ≤ (X27 n r).2 ∧
      (X27 n r).1 * (X27 n r).1 ≤ r ∧
      r ≤ (X27 n r).2 * (X27 n r).2 := by
  induction n with
  | zero =>
      simp only [X27, zero_mul]
      constructor
      · exact le_rfl
      constructor
      · exact (show (0 : Rat) ≤ 1 by norm_num).trans (le_max_left 1 r)
      constructor
      · exact hr
      · by_cases hr1 : r ≤ 1
        · rw [max_eq_left hr1]
          norm_num
          exact hr1
        · have h1r : 1 ≤ r := le_of_not_ge hr1
          rw [max_eq_right h1r]
          nlinarith
  | succ n ih =>
      let B := X27 n r
      let m := (B.1 + B.2) / 2
      have hB : 0 ≤ B.1 ∧ B.1 ≤ B.2 ∧ B.1 * B.1 ≤ r ∧
          r ≤ B.2 * B.2 := by
        simpa only [B] using! ih
      have hm0 : 0 ≤ m := by
        dsimp only [m]
        nlinarith [hB.1, hB.2.1]
      have hlm : B.1 ≤ m := by
        dsimp only [m]
        nlinarith [hB.2.1]
      have hmh : m ≤ B.2 := by
        dsimp only [m]
        nlinarith [hB.2.1]
      by_cases hsq : m * m ≤ r
      · change 0 ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 *
              (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤ r ∧
          r ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).2 *
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2
        rw [if_pos hsq]
        exact ⟨hm0, hmh, hsq, hB.2.2.2⟩
      · change 0 ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2 ∧
          (if m * m ≤ r then (m, B.2) else (B.1, m)).1 *
              (if m * m ≤ r then (m, B.2) else (B.1, m)).1 ≤ r ∧
          r ≤ (if m * m ≤ r then (m, B.2) else (B.1, m)).2 *
            (if m * m ≤ r then (m, B.2) else (B.1, m)).2
        rw [if_neg hsq]
        exact ⟨hB.1, hlm, hB.2.2.1, le_of_not_ge hsq⟩

theorem sqrtLowerRat_le_sqrt {n : Nat} {r : Rat} (hr : 0 ≤ r) :
    ((X31 n r : Rat) : ℝ) ≤ Real.sqrt (r : ℝ) := by
  have hB := sqrtBoundsRat_invariant n hr
  have hlo : (0 : ℝ) ≤ ((X31 n r : Rat) : ℝ) := by
    exact_mod_cast hB.1
  have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  apply (Real.le_sqrt hlo hr').2
  have hsq : ((X31 n r : Rat) : ℝ) * ((X31 n r : Rat) : ℝ) ≤
      (r : ℝ) := by
    exact_mod_cast hB.2.2.1
  simpa only [pow_two] using! hsq

theorem sqrt_le_sqrtUpperRat {n : Nat} {r : Rat} (hr : 0 ≤ r) :
    Real.sqrt (r : ℝ) ≤ ((X33 n r : Rat) : ℝ) := by
  have hB := sqrtBoundsRat_invariant n hr
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact_mod_cast hB.1.trans hB.2.1
  · have hsq : (r : ℝ) ≤
        ((X33 n r : Rat) : ℝ) * ((X33 n r : Rat) : ℝ) := by
      exact_mod_cast hB.2.2.2
    simpa only [pow_two] using! hsq

structure X0 where
  lo : Rat
  hi : Rat
deriving DecidableEq, Repr

namespace X0

def X16 (I : X0) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def point (r : Rat) : X0 := ⟨r, r⟩

def add (I J : X0) : X0 :=
  ⟨I.lo + J.lo, I.hi + J.hi⟩

def neg (I : X0) : X0 := ⟨-I.hi, -I.lo⟩

def sub (I J : X0) : X0 := add I (neg J)

def mul (I J : X0) : X0 :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi))
      (min (I.hi * J.lo) (I.hi * J.hi)),
    max (max (I.lo * J.lo) (I.lo * J.hi))
      (max (I.hi * J.lo) (I.hi * J.hi))⟩

def inv? (I : X0) : Option X0 :=
  if 0 < I.lo ∨ I.hi < 0 then some ⟨1 / I.hi, 1 / I.lo⟩ else none

def div? (I J : X0) : Option X0 := do
  let Jinv ← inv? J
  pure (mul I Jinv)

def log? (n : Nat) (I : X0) : Option X0 :=
  if 0 < I.lo then some ⟨X30 n I.lo, X34 n I.hi⟩ else none

def sqrt? (n : Nat) (I : X0) : Option X0 :=
  if 0 ≤ I.lo then some ⟨X31 n I.lo, X33 n I.hi⟩ else none

theorem point_contains (r : Rat) : (point r).X16 (r : ℝ) := ⟨le_rfl, le_rfl⟩

theorem add_contains {I J : X0} {x y : ℝ}
    (hx : I.X16 x) (hy : J.X16 y) : (add I J).X16 (x + y) := by
  constructor <;> norm_num only [add, Rat.cast_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem neg_contains {I : X0} {x : ℝ} (hx : I.X16 x) :
    (neg I).X16 (-x) := by
  constructor <;> norm_num only [neg, Rat.cast_neg] <;> linarith [hx.1, hx.2]

theorem sub_contains {I J : X0} {x y : ℝ}
    (hx : I.X16 x) (hy : J.X16 y) : (sub I J).X16 (x - y) := by
  simpa only [sub, sub_eq_add_neg] using! add_contains hx (neg_contains hy)

private theorem mul_minmax_bounds {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hcd : c ≤ d := hy.1.trans hy.2
  rcases le_total 0 x with hx0 | hx0 <;>
    rcases le_total 0 y with hy0 | hy0
  · have hb0 : 0 ≤ b := hx0.trans hx.2
    have hd0 : 0 ≤ d := hy0.trans hy.2
    constructor
    · by_cases ha0 : 0 ≤ a
      · apply min_le_of_left_le
        apply min_le_of_left_le
        calc
          a * c ≤ a * y := mul_le_mul_of_nonneg_left hy.1 ha0
          _ ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
      · apply min_le_of_left_le
        apply min_le_of_right_le
        exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha0) hd0).trans
          (mul_nonneg hx0 hy0)
    · apply le_max_of_le_right
      apply le_max_of_le_right
      exact mul_le_mul hx.2 hy.2 hy0 hb0
  · have hb0 : 0 ≤ b := hx0.trans hx.2
    have hc0 : c ≤ 0 := hy.1.trans hy0
    constructor
    · apply min_le_of_right_le
      apply min_le_of_left_le
      calc
        b * c ≤ b * y := mul_le_mul_of_nonneg_left hy.1 hb0
        _ ≤ x * y := mul_le_mul_of_nonpos_right hx.2 hy0
    · by_cases ha0 : 0 ≤ a
      · apply le_max_of_le_left
        apply le_max_of_le_right
        calc
          x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hy0
          _ ≤ a * d := mul_le_mul_of_nonneg_left hy.2 ha0
      · apply le_max_of_le_left
        apply le_max_of_le_left
        calc
          x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hy0
          _ ≤ a * c := mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge ha0)
  · have ha0 : a ≤ 0 := hx.1.trans hx0
    have hd0 : 0 ≤ d := hy0.trans hy.2
    constructor
    · apply min_le_of_left_le
      apply min_le_of_right_le
      calc
        a * d ≤ a * y := mul_le_mul_of_nonpos_left hy.2 ha0
        _ ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
    · by_cases hb0 : 0 ≤ b
      · apply le_max_of_le_right
        apply le_max_of_le_right
        exact (mul_nonpos_of_nonpos_of_nonneg hx0 hy0).trans
          (mul_nonneg hb0 hd0)
      · apply le_max_of_le_right
        apply le_max_of_le_left
        calc
          x * y ≤ b * y := mul_le_mul_of_nonneg_right hx.2 hy0
          _ ≤ b * c := mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hb0)
  · have ha0 : a ≤ 0 := hx.1.trans hx0
    have hc0 : c ≤ 0 := hy.1.trans hy0
    constructor
    · by_cases hb0 : 0 ≤ b
      · apply min_le_of_right_le
        apply min_le_of_left_le
        exact (mul_nonpos_of_nonneg_of_nonpos hb0 hc0).trans (mul_nonneg_of_nonpos_of_nonpos hx0 hy0)
      · by_cases hd0 : 0 ≤ d
        · apply min_le_of_left_le
          apply min_le_of_right_le
          exact (mul_nonpos_of_nonpos_of_nonneg ha0 hd0).trans
            (mul_nonneg_of_nonpos_of_nonpos hx0 hy0)
        · apply min_le_of_right_le
          apply min_le_of_right_le
          calc
            b * d ≤ x * d := mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hd0)
            _ ≤ x * y := mul_le_mul_of_nonpos_left hy.2 hx0
    · apply le_max_of_le_left
      apply le_max_of_le_left
      calc
        x * y ≤ a * y := mul_le_mul_of_nonpos_right hx.1 hy0
        _ ≤ a * c := mul_le_mul_of_nonpos_left hy.1 ha0

theorem mul_contains {I J : X0} {x y : ℝ}
    (hx : I.X16 x) (hy : J.X16 y) : (mul I J).X16 (x * y) := by
  simpa only [mul, X16, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using!
    mul_minmax_bounds hx hy

theorem inv_contains {I J : X0} {x : ℝ} (hx : I.X16 x)
    (h : inv? I = some J) : J.X16 x⁻¹ := by
  by_cases hsign : 0 < I.lo ∨ I.hi < 0
  · rw [inv?, if_pos hsign] at h
    cases h
    simp only [X16]
    norm_num
    rcases hsign with hlo | hhi
    · have hlo' : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
      have hx' : 0 < x := hlo'.trans_le hx.1
      constructor
      · simpa only [one_div] using! one_div_le_one_div_of_le hx' hx.2
      · simpa only [one_div] using! one_div_le_one_div_of_le hlo' hx.1
    · have hhi' : (I.hi : ℝ) < 0 := by exact_mod_cast hhi
      have hx' : x < 0 := hx.2.trans_lt hhi'
      constructor
      · simpa only [one_div] using! one_div_le_one_div_of_neg_of_le hhi' hx.2
      · simpa only [one_div] using! one_div_le_one_div_of_neg_of_le hx' hx.1
  · simp only [inv?, if_neg hsign, reduceCtorEq] at h

theorem log_contains {n : Nat} {I J : X0} {x : ℝ}
    (hx : I.X16 x) (h : log? n I = some J) : J.X16 (Real.log x) := by
  by_cases hlo : 0 < I.lo
  · rw [log?, if_pos hlo] at h
    cases h
    change ((X30 n I.lo : Rat) : ℝ) ≤ Real.log x ∧
      Real.log x ≤ ((X34 n I.hi : Rat) : ℝ)
    have hlo' : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
    have hx' : 0 < x := hlo'.trans_le hx.1
    have hhi : (0 : Rat) < I.hi := by
      have hhi' : (0 : ℝ) < (I.hi : ℝ) := hx'.trans_le hx.2
      exact_mod_cast hhi'
    constructor
    · exact (logLowerRat_le_log (n := n) hlo).trans (Real.log_le_log hlo' hx.1)
    · exact (Real.log_le_log hx' hx.2).trans (log_le_logUpperRat (n := n) hhi)
  · simp only [log?, if_neg hlo, reduceCtorEq] at h

theorem sqrt_contains {n : Nat} {I J : X0} {x : ℝ}
    (hx : I.X16 x) (h : sqrt? n I = some J) : J.X16 (Real.sqrt x) := by
  by_cases hlo : 0 ≤ I.lo
  · rw [sqrt?, if_pos hlo] at h
    cases h
    change ((X31 n I.lo : Rat) : ℝ) ≤ Real.sqrt x ∧
      Real.sqrt x ≤ ((X33 n I.hi : Rat) : ℝ)
    have hlo' : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
    have hx0 : 0 ≤ x := hlo'.trans hx.1
    have hhi : (0 : Rat) ≤ I.hi := by
      have hhi' : (0 : ℝ) ≤ (I.hi : ℝ) := hx0.trans hx.2
      exact_mod_cast hhi'
    constructor
    · exact (sqrtLowerRat_le_sqrt (n := n) hlo).trans (Real.sqrt_le_sqrt hx.1)
    · exact (Real.sqrt_le_sqrt hx.2).trans (sqrt_le_sqrtUpperRat (n := n) hhi)
  · simp only [sqrt?, if_neg hlo, reduceCtorEq] at h

end X0

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def X11 (t : ℝ) : ℝ :=
  1 / t ^ 2 +
    X6 *
      (-1 / (X3 - t) +
        1 / (X2 - t)) +
    X5 *
      (-1 / (X3 - t) +
        1 / (X1 - t)) +
    X7 / (X3 - t) ^ 2

theorem hasDerivAt_taoCaseThreePotentialDerivative {t : ℝ}
    (ht : t ≠ 0) (hM : X3 - t ≠ 0)
    (ha : X2 - t ≠ 0)
    (hb : X1 - t ≠ 0) :
    HasDerivAt X8
      (X11 t) t := by
  have hrecip : HasDerivAt (fun x : ℝ ↦ -1 / x) (1 / t ^ 2) t := by
    convert! (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id t) ht using 1
    simp only [id_eq]
    field_simp [ht]
    ring
  have hA := ((hasDerivAt_log_abs_const_sub hM).sub
    (hasDerivAt_log_abs_const_sub ha)).const_mul X6
  have hB := ((hasDerivAt_log_abs_const_sub hM).sub
    (hasDerivAt_log_abs_const_sub hb)).const_mul X5
  have hC : HasDerivAt
      (fun x : ℝ ↦ X7 / (X3 - x))
      (X7 / (X3 - t) ^ 2) t := by
    have hden : HasDerivAt (fun x : ℝ ↦ X3 - x) (-1) t := by
      convert! (hasDerivAt_const t X3).sub (hasDerivAt_id t) using 1
      ring
    convert! (hasDerivAt_const t X7).div hden hM using 1
    field_simp [hM]
    ring
  convert! (((hrecip.add hA).add hB).add hC) using 1
  unfold X11
  ring

theorem hasDerivAt_deriv_taoCaseThreePotential {t : ℝ}
    (ht : t ≠ 0) (hM : X3 - t ≠ 0)
    (ha : X2 - t ≠ 0)
    (hb : X1 - t ≠ 0) :
    HasDerivAt (deriv X4)
      (X11 t) t := by
  have htM : t ≠ X3 := (sub_ne_zero.mp hM).symm
  have hta : t ≠ X2 := (sub_ne_zero.mp ha).symm
  have htb : t ≠ X1 := (sub_ne_zero.mp hb).symm
  have heq : Filter.EventuallyEq (nhds t)
      (deriv X4) X8 := by
    filter_upwards [eventually_ne_nhds ht, eventually_ne_nhds htM,
      eventually_ne_nhds hta, eventually_ne_nhds htb] with y hy0 hyM hya hyb
    exact (hasDerivAt_taoCaseThreePotential hy0
      (sub_ne_zero.mpr hyM.symm) (sub_ne_zero.mpr hya.symm)
      (sub_ne_zero.mpr hyb.symm)).deriv
  exact (hasDerivAt_taoCaseThreePotentialDerivative ht hM ha hb).congr_of_eventuallyEq
    heq

theorem deriv2_taoCaseThreePotential {t : ℝ}
    (ht : t ≠ 0) (hM : X3 - t ≠ 0)
    (ha : X2 - t ≠ 0)
    (hb : X1 - t ≠ 0) :
    deriv^[2] X4 t =
      X11 t := by
  rw [show deriv^[2] X4 t =
      deriv (deriv X4) t by rfl]
  exact (hasDerivAt_deriv_taoCaseThreePotential ht hM ha hb).deriv

theorem tao_case_three_inputFloor_pos :
    0 < X14 := by
  norm_num [X14]

theorem tao_case_three_inputFloor_lt_leftA :
    X14 < X2 := by
  norm_num [X14, X2]

theorem tao_case_three_leftA_lt_leftB :
    X2 < X1 := by
  norm_num [X2, X1]

theorem tao_case_three_leftA_lt_upperEdge :
    X2 < X3 := by
  unfold X2 X3
  nlinarith [seven_fifths_lt_sqrt_two]

theorem tao_case_three_leftB_lt_upperEdge :
    X1 < X3 := by
  unfold X1 X3
  nlinarith [seven_fifths_lt_sqrt_two]

theorem tao_case_three_transitionHigh_lt_inputCeiling :
    (51 / 20 : ℝ) < X12 := by
  norm_num [X12]

theorem taoCaseThreePotentialSecondDerivative_pos_of_left
    {t : ℝ} (ht : t ∈ Ioo X14 X2) :
    0 < X11 t := by
  have htPos : 0 < t := tao_case_three_inputFloor_pos.trans ht.1
  have haPos : 0 < X2 - t := sub_pos.mpr ht.2
  have hbPos : 0 < X1 - t :=
    sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_leftB)
  have hMPos : 0 < X3 - t :=
    sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_upperEdge)
  have hAinv : 0 < -1 / (X3 - t) +
      1 / (X2 - t) := by
    have hden : X2 - t < X3 - t := by
      linarith [tao_case_three_leftA_lt_upperEdge]
    have := one_div_lt_one_div_of_lt haPos hden
    rw [neg_div]
    linarith
  have hBinv : 0 < -1 / (X3 - t) +
      1 / (X1 - t) := by
    have hden : X1 - t < X3 - t := by
      linarith [tao_case_three_leftB_lt_upperEdge]
    have := one_div_lt_one_div_of_lt hbPos hden
    rw [neg_div]
    linarith
  have hfirst : 0 < 1 / t ^ 2 :=
    div_pos zero_lt_one (sq_pos_of_pos htPos)
  have hA : 0 < X6 *
      (-1 / (X3 - t) +
        1 / (X2 - t)) :=
    mul_pos (by norm_num [X6]) hAinv
  have hB : 0 < X5 *
      (-1 / (X3 - t) +
        1 / (X1 - t)) :=
    mul_pos (by norm_num [X5]) hBinv
  have hC : 0 < X7 / (X3 - t) ^ 2 :=
    div_pos (by norm_num [X7]) (sq_pos_of_pos hMPos)
  unfold X11
  linarith

theorem taoCaseThreePotential_convexOn_left :
    ConvexOn ℝ (Icc X14 X2)
      X4 := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact continuousOn_taoCaseThreePotential_input.mono fun _ ht ↦
      ⟨ht.1, ht.2.trans (by
        norm_num [X2, X12])⟩
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_taoCaseThreePotential
      (tao_case_three_inputFloor_pos.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_upperEdge)).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_leftB)).ne'
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_deriv_taoCaseThreePotential
      (tao_case_three_inputFloor_pos.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_upperEdge)).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_leftB)).ne'
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [deriv2_taoCaseThreePotential
      (tao_case_three_inputFloor_pos.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_upperEdge)).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_pos.mpr (ht.2.trans tao_case_three_leftA_lt_leftB)).ne']
    exact (taoCaseThreePotentialSecondDerivative_pos_of_left ht).le

theorem taoCaseThreePotentialDerivative_pos_of_middle
    {t : ℝ} (ht : t ∈ Ioo X2 X1) :
    0 < X8 t := by
  have haPos : 0 < X2 := by
    norm_num [X2]
  have htPos : 0 < t := haPos.trans ht.1
  have hMPos : 0 < X3 - t :=
    sub_pos.mpr (ht.2.trans tao_case_three_leftB_lt_upperEdge)
  have htaPos : 0 < t - X2 := sub_pos.mpr ht.1
  have hbtPos : 0 < X1 - t := sub_pos.mpr ht.2
  have hthreshold :
      4 * X1 - 3 * X2 < X3 := by
    unfold X2 X1 X3
    nlinarith [seven_fifths_lt_sqrt_two]
  have hratioA : (3 : ℝ) <
      (X3 - t) / (t - X2) := by
    rw [lt_div_iff₀ htaPos]
    nlinarith [ht.2, hthreshold]
  have hratioB : (4 : ℝ) <
      (X3 - t) / (X1 - t) := by
    rw [lt_div_iff₀ hbtPos]
    nlinarith [ht.1, hthreshold]
  have hlogThree : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    have hbound := logLowerRat_le_log
      (n := 3) (r := (4 : Rat)) (by norm_num)
    have hrat : (4 / 3 : ℝ) <
        ((X30 3 4 : Rat) : ℝ) := by
      norm_num [X30, X18, X28]
    exact hrat.trans_le hbound
  have hlogA : (1 : ℝ) <
      Real.log |X3 - t| -
        Real.log |X2 - t| := by
    rw [abs_of_pos hMPos,
      abs_of_neg (sub_neg.mpr ht.1)]
    rw [show -(X2 - t) =
      t - X2 by ring]
    rw [← Real.log_div hMPos.ne' htaPos.ne']
    exact hlogThree.trans
      (Real.log_lt_log (by norm_num) hratioA)
  have hlogB : (4 / 3 : ℝ) <
      Real.log |X3 - t| -
        Real.log |X1 - t| := by
    rw [abs_of_pos hMPos, abs_of_pos hbtPos]
    rw [← Real.log_div hMPos.ne' hbtPos.ne']
    exact hlogFour.trans
      (Real.log_lt_log (by norm_num) hratioB)
  have hrecip :
      -1 / X2 < -1 / t := by
    have hinv := one_div_lt_one_div_of_lt haPos ht.1
    simpa only [neg_div] using! neg_lt_neg hinv
  have hsqrtSq : (Real.sqrt 2) ^ 2 = 2 := by
    norm_num
  have hMUpper : X3 < (283 / 100 : ℝ) := by
    unfold X3
    have hsqrtNonneg := Real.sqrt_nonneg 2
    nlinarith
  have hC : (1 / 8 : ℝ) <
      X7 / (X3 - t) := by
    rw [lt_div_iff₀ hMPos]
    have htLower : (163 / 100 : ℝ) < t := by
      simpa only [X2] using! ht.1
    norm_num only [X7]
    nlinarith [htLower, hMUpper]
  have hApos : 0 < X6 := by
    norm_num [X6]
  have hBpos : 0 < X5 := by
    norm_num [X5]
  have hscaledA := mul_lt_mul_of_pos_left hlogA hApos
  have hscaledB := mul_lt_mul_of_pos_left hlogB hBpos
  have hbase : 0 <
      -1 / X2 + X6 * 1 +
        X5 * (4 / 3) + (1 / 8 : ℝ) := by
    norm_num [X2, X6, X5]
  unfold X8
  nlinarith

theorem taoCaseThreePotential_strictMonoOn_middle :
    StrictMonoOn X4
      (Icc X2 X1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact continuousOn_taoCaseThreePotential_input.mono fun _ ht ↦ by
      constructor
      · exact (by
          norm_num [X14, X2] at ht ⊢
          linarith [ht.1])
      · exact (by
          norm_num [X12, X1] at ht ⊢
          linarith [ht.2])
  · rw [interior_Icc]
    intro t ht
    rw [(hasDerivAt_taoCaseThreePotential
      (by
        have : 0 < X2 := by
          norm_num [X2]
        exact (this.trans ht.1).ne')
      (sub_pos.mpr (ht.2.trans tao_case_three_leftB_lt_upperEdge)).ne'
      (sub_neg.mpr ht.1).ne
      (sub_pos.mpr ht.2).ne').deriv]
    exact taoCaseThreePotentialDerivative_pos_of_middle ht

private theorem taoCaseThreePotentialSecondDerivative_eq_right
    {t : ℝ} :
    X11 t =
      1 / t ^ 2 -
        (X6 + X5) / (X3 - t) -
        X6 / (t - X2) -
        X5 / (t - X1) +
        X7 / (X3 - t) ^ 2 := by
  rw [X11,
    show X2 - t =
      -(t - X2) by ring,
    show X1 - t =
      -(t - X1) by ring,
    one_div_neg_eq_neg_one_div, one_div_neg_eq_neg_one_div]
  ring

theorem taoCaseThreePotentialSecondDerivative_neg_of_right_low
    {t : ℝ} (htLower : X1 < t)
    (htUpper : t ≤ (11 / 5 : ℝ)) :
    X11 t < 0 := by
  have htPos : 0 < t := by
    have : 0 < X1 := by
      norm_num [X1]
    exact this.trans htLower
  have htaPos : 0 < t - X2 :=
    sub_pos.mpr (tao_case_three_leftA_lt_leftB.trans htLower)
  have htbPos : 0 < t - X1 := sub_pos.mpr htLower
  have hMPos : 0 < X3 - t := by
    have hM : (14 / 5 : ℝ) < X3 := by
      unfold X3
      nlinarith [seven_fifths_lt_sqrt_two]
    linarith
  rw [taoCaseThreePotentialSecondDerivative_eq_right]
  have htBound : (19 / 10 : ℝ) < t := by
    norm_num [X1] at htLower ⊢
    linarith
  have htSq : (10 / 3 : ℝ) < t ^ 2 := by
    nlinarith
  have hfirst : 1 / t ^ 2 < (3 / 10 : ℝ) := by
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 10 / 3) htSq
    norm_num at h ⊢
    exact h
  have hu : (3 / 5 : ℝ) < X3 - t := by
    have hM : (14 / 5 : ℝ) < X3 := by
      unfold X3
      nlinarith [seven_fifths_lt_sqrt_two]
    linarith
  have huSq : (9 / 25 : ℝ) < (X3 - t) ^ 2 := by
    nlinarith
  have hC : X7 / (X3 - t) ^ 2 <
      (13 / 30 : ℝ) := by
    rw [div_lt_iff₀ (sq_pos_of_pos hMPos)]
    unfold X7
    nlinarith
  have htaUpper : t - X2 ≤ (57 / 100 : ℝ) := by
    unfold X2
    linarith
  have htbUpper : t - X1 ≤ (281 / 1000 : ℝ) := by
    unfold X1
    linarith
  have hA : -X6 / (t - X2) ≤
      -X6 / (57 / 100 : ℝ) := by
    have hinv := one_div_le_one_div_of_le htaPos htaUpper
    have hmul := mul_le_mul_of_nonneg_left hinv
      (show 0 ≤ X6 by norm_num [X6])
    convert! neg_le_neg hmul using 1 <;> ring
  have hB : -X5 / (t - X1) ≤
      -X5 / (281 / 1000 : ℝ) := by
    have hinv := one_div_le_one_div_of_le htbPos htbUpper
    have hmul := mul_le_mul_of_nonneg_left hinv
      (show 0 ≤ X5 by norm_num [X5])
    convert! neg_le_neg hmul using 1 <;> ring
  have hshared :
      -(X6 + X5) / (X3 - t) < 0 := by
    exact div_neg_of_neg_of_pos (by
      norm_num [X6, X5]) hMPos
  have hbase :
      (3 / 10 : ℝ) + 13 / 30 -
        X6 / (57 / 100) -
        X5 / (281 / 1000) < 0 := by
    norm_num [X6, X5]
  ring_nf at hfirst hC hA hB hshared hbase ⊢
  linarith

theorem taoCaseThreePotentialSecondDerivative_neg_of_right_high
    {t : ℝ} (htLower : (11 / 5 : ℝ) ≤ t)
    (htUpper : t < (253 / 100 : ℝ)) :
    X11 t < 0 := by
  have htPos : 0 < t := by linarith
  have htaPos : 0 < t - X2 := by
    norm_num [X2] at htLower ⊢
    linarith
  have htbPos : 0 < t - X1 := by
    norm_num [X1] at htLower ⊢
    linarith
  have hMPos : 0 < X3 - t := by
    have hM : (14 / 5 : ℝ) < X3 := by
      unfold X3
      nlinarith [seven_fifths_lt_sqrt_two]
    linarith
  rw [taoCaseThreePotentialSecondDerivative_eq_right]
  have hsqrtSq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hsqrtNonneg := Real.sqrt_nonneg 2
  have hsqrtLower : (707 / 500 : ℝ) < Real.sqrt 2 := by
    nlinarith
  have hu : (149 / 500 : ℝ) < X3 - t := by
    unfold X3
    linarith
  have huSq : (149 / 500 : ℝ) ^ 2 <
      (X3 - t) ^ 2 := by
    nlinarith
  let K : ℝ := X6 + X5
  have hKpos : 0 < K := by
    dsimp only [K]
    norm_num [X6, X5]
  have hquadBase : X7 <
      (7 / 20 : ℝ) * (149 / 500) ^ 2 +
        K * (149 / 500) := by
    dsimp only [K]
    norm_num [X6, X5, X7]
  have hquad : X7 <
      (7 / 20 : ℝ) * (X3 - t) ^ 2 +
        K * (X3 - t) := by
    have hscaledSq := mul_lt_mul_of_pos_left huSq
      (by norm_num : (0 : ℝ) < 7 / 20)
    have hscaled := mul_lt_mul_of_pos_left hu hKpos
    linarith
  have hcombined :
      X7 / (X3 - t) ^ 2 -
          K / (X3 - t) < (7 / 20 : ℝ) := by
    rw [show X7 / (X3 - t) ^ 2 -
        K / (X3 - t) =
      (X7 - K * (X3 - t)) /
        (X3 - t) ^ 2 by
          field_simp [hMPos.ne']]
    rw [div_lt_iff₀ (sq_pos_of_pos hMPos)]
    linarith
  have htSq : (121 / 25 : ℝ) ≤ t ^ 2 := by
    nlinarith
  have hfirst : 1 / t ^ 2 ≤ (25 / 121 : ℝ) := by
    have h := one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 121 / 25) htSq
    norm_num at h ⊢
    exact h
  have htaUpper : t - X2 < (9 / 10 : ℝ) := by
    unfold X2
    linarith
  have htbUpper : t - X1 < (611 / 1000 : ℝ) := by
    unfold X1
    linarith
  have hA : -X6 / (t - X2) <
      -X6 / (9 / 10 : ℝ) := by
    have hinv := one_div_lt_one_div_of_lt htaPos htaUpper
    have hmul := mul_lt_mul_of_pos_left hinv
      (show 0 < X6 by norm_num [X6])
    convert! neg_lt_neg hmul using 1 <;> ring
  have hB : -X5 / (t - X1) <
      -X5 / (611 / 1000 : ℝ) := by
    have hinv := one_div_lt_one_div_of_lt htbPos htbUpper
    have hmul := mul_lt_mul_of_pos_left hinv
      (show 0 < X5 by norm_num [X5])
    convert! neg_lt_neg hmul using 1 <;> ring
  have hbase : (25 / 121 : ℝ) + 7 / 20 -
      X6 / (9 / 10) -
      X5 / (611 / 1000) < 0 := by
    norm_num [X6, X5]
  dsimp only [K] at hcombined
  ring_nf at hcombined hfirst hA hB hbase ⊢
  linarith

theorem taoCaseThreePotentialSecondDerivative_neg_of_right
    {t : ℝ} (ht : t ∈ Ioo X1 (253 / 100 : ℝ)) :
    X11 t < 0 := by
  by_cases hsplit : t ≤ (11 / 5 : ℝ)
  · exact taoCaseThreePotentialSecondDerivative_neg_of_right_low
      ht.1 hsplit
  · exact taoCaseThreePotentialSecondDerivative_neg_of_right_high
      (le_of_not_ge hsplit) ht.2

theorem taoCaseThreePotential_concaveOn_right :
    ConcaveOn ℝ (Icc X1 (253 / 100 : ℝ))
      X4 := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
  · exact continuousOn_taoCaseThreePotential_input.mono fun _ ht ↦ by
      constructor
      · have hfloor : X14 < X1 := by
          norm_num [X14, X1]
        exact hfloor.le.trans ht.1
      · have hceiling : (253 / 100 : ℝ) < X12 := by
          norm_num [X12]
        exact ht.2.trans hceiling.le
  · rw [interior_Icc]
    intro t ht
    have hMbound : (253 / 100 : ℝ) < X3 := by
      unfold X3
      nlinarith [seven_fifths_lt_sqrt_two]
    exact (hasDerivAt_taoCaseThreePotential
      (by
        have h : 0 < X1 := by
          norm_num [X1]
        exact (h.trans ht.1).ne')
      (sub_pos.mpr (ht.2.trans hMbound)).ne'
      (sub_neg.mpr (tao_case_three_leftA_lt_leftB.trans ht.1)).ne
      (sub_neg.mpr ht.1).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have hMbound : (253 / 100 : ℝ) < X3 := by
      unfold X3
      nlinarith [seven_fifths_lt_sqrt_two]
    exact (hasDerivAt_deriv_taoCaseThreePotential
      (by
        have h : 0 < X1 := by
          norm_num [X1]
        exact (h.trans ht.1).ne')
      (sub_pos.mpr (ht.2.trans hMbound)).ne'
      (sub_neg.mpr (tao_case_three_leftA_lt_leftB.trans ht.1)).ne
      (sub_neg.mpr ht.1).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have hMbound : (253 / 100 : ℝ) < X3 := by
      unfold X3
      nlinarith [seven_fifths_lt_sqrt_two]
    rw [deriv2_taoCaseThreePotential
      (by
        have h : 0 < X1 := by
          norm_num [X1]
        exact (h.trans ht.1).ne')
      (sub_pos.mpr (ht.2.trans hMbound)).ne'
      (sub_neg.mpr (tao_case_three_leftA_lt_leftB.trans ht.1)).ne
      (sub_neg.mpr ht.1).ne]
    exact (taoCaseThreePotentialSecondDerivative_neg_of_right ht).le

theorem taoCaseThreePotentialSecondDerivative_pos_of_upper
    {t : ℝ} (ht : t ∈ Ioo (51 / 20 : ℝ)
      X12) :
    0 < X11 t := by
  have htPos : 0 < t :=
    (by norm_num : (0 : ℝ) < 51 / 20).trans ht.1
  have hMPos : 0 < X3 - t :=
    sub_pos.mpr (ht.2.trans tao_case_three_inputCeiling_lt_upperEdge)
  have htaPos : 0 < t - X2 := by
    norm_num [X2] at ht ⊢
    linarith [ht.1]
  have htbPos : 0 < t - X1 := by
    norm_num [X1] at ht ⊢
    linarith [ht.1]
  rw [taoCaseThreePotentialSecondDerivative_eq_right]
  let K : ℝ := X6 + X5
  let U : ℝ := 6961 / 25000
  have hKpos : 0 < K := by
    dsimp only [K]
    norm_num [X6, X5]
  have hUpos : 0 < U := by
    dsimp only [U]
    norm_num
  have hsqrtSq : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hsqrtNonneg := Real.sqrt_nonneg 2
  have hsqrtUpper : Real.sqrt 2 < (70711 / 50000 : ℝ) := by
    nlinarith
  have huUpper : X3 - t < U := by
    dsimp only [U]
    unfold X3
    linarith [ht.1, hsqrtUpper]
  have huSq : (X3 - t) ^ 2 < U ^ 2 := by
    nlinarith
  have hnumU : 0 < X7 - K * U := by
    dsimp only [K, U]
    norm_num [X6, X5, X7]
  have hnum : X7 - K * U <
      X7 - K * (X3 - t) := by
    nlinarith
  have hinvSq : 1 / U ^ 2 < 1 / (X3 - t) ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos hMPos) huSq
  have hcombined :
      X7 / U ^ 2 - K / U <
        X7 / (X3 - t) ^ 2 -
          K / (X3 - t) := by
    rw [show X7 / U ^ 2 - K / U =
        (X7 - K * U) / U ^ 2 by
          field_simp [hUpos.ne']
      , show X7 / (X3 - t) ^ 2 -
          K / (X3 - t) =
        (X7 - K * (X3 - t)) /
          (X3 - t) ^ 2 by
          field_simp [hMPos.ne']]
    have hfirstStep :
        (X7 - K * U) / U ^ 2 <
          (X7 - K * U) /
            (X3 - t) ^ 2 := by
      simpa only [div_eq_mul_inv, one_mul] using!
        mul_lt_mul_of_pos_left hinvSq hnumU
    have hsecondStep :
        (X7 - K * U) /
            (X3 - t) ^ 2 <
          (X7 - K * (X3 - t)) /
            (X3 - t) ^ 2 := by
      exact div_lt_div_of_pos_right hnum
        (sq_pos_of_pos hMPos)
    exact hfirstStep.trans hsecondStep
  have htSq : t ^ 2 < 8 := by
    have hMPos' : 0 < X3 := by
      unfold X3
      positivity
    have htM : t < X3 :=
      ht.2.trans tao_case_three_inputCeiling_lt_upperEdge
    have hMsq : X3 ^ 2 = 8 := by
      unfold X3
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith
  have hfirst : (1 / 8 : ℝ) < 1 / t ^ 2 := by
    have h := one_div_lt_one_div_of_lt (sq_pos_of_pos htPos) htSq
    norm_num at h ⊢
    exact h
  have htaLower : (51 / 20 : ℝ) - X2 <
      t - X2 := by linarith [ht.1]
  have htbLower : (51 / 20 : ℝ) - X1 <
      t - X1 := by linarith [ht.1]
  have hA : -X6 /
        ((51 / 20 : ℝ) - X2) <
      -X6 / (t - X2) := by
    have hinv := one_div_lt_one_div_of_lt (by
      norm_num [X2]) htaLower
    have hmul := mul_lt_mul_of_pos_left hinv
      (show 0 < X6 by norm_num [X6])
    convert! neg_lt_neg hmul using 1 <;> ring
  have hB : -X5 /
        ((51 / 20 : ℝ) - X1) <
      -X5 / (t - X1) := by
    have hinv := one_div_lt_one_div_of_lt (by
      norm_num [X1]) htbLower
    have hmul := mul_lt_mul_of_pos_left hinv
      (show 0 < X5 by norm_num [X5])
    convert! neg_lt_neg hmul using 1 <;> ring
  have hbase : 0 < (1 / 8 : ℝ) -
      X6 / ((51 / 20 : ℝ) - X2) -
      X5 / ((51 / 20 : ℝ) - X1) +
      (X7 / U ^ 2 - K / U) := by
    dsimp only [K, U]
    norm_num [X6, X5, X7,
      X2, X1]
  dsimp only [K] at hcombined ⊢
  ring_nf at hcombined hfirst hA hB hbase ⊢
  linarith

theorem taoCaseThreePotential_convexOn_upper :
    ConvexOn ℝ (Icc (51 / 20 : ℝ) X12)
      X4 := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact continuousOn_taoCaseThreePotential_input.mono fun _ ht ↦
      ⟨(by
        have h : X14 ≤ (51 / 20 : ℝ) := by
          norm_num [X14]
        exact h.trans ht.1), ht.2⟩
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_taoCaseThreePotential
      ((by norm_num : (0 : ℝ) < 51 / 20).trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans
        tao_case_three_inputCeiling_lt_upperEdge)).ne'
      (sub_neg.mpr (by
        have h : X2 < (51 / 20 : ℝ) := by
          norm_num [X2]
        exact h.trans ht.1)).ne
      (sub_neg.mpr (by
        have h : X1 < (51 / 20 : ℝ) := by
          norm_num [X1]
        exact h.trans ht.1)).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_deriv_taoCaseThreePotential
      ((by norm_num : (0 : ℝ) < 51 / 20).trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans
        tao_case_three_inputCeiling_lt_upperEdge)).ne'
      (sub_neg.mpr (by
        have h : X2 < (51 / 20 : ℝ) := by
          norm_num [X2]
        exact h.trans ht.1)).ne
      (sub_neg.mpr (by
        have h : X1 < (51 / 20 : ℝ) := by
          norm_num [X1]
        exact h.trans ht.1)).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [deriv2_taoCaseThreePotential
      ((by norm_num : (0 : ℝ) < 51 / 20).trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans
        tao_case_three_inputCeiling_lt_upperEdge)).ne'
      (sub_neg.mpr (by
        have h : X2 < (51 / 20 : ℝ) := by
          norm_num [X2]
        exact h.trans ht.1)).ne
      (sub_neg.mpr (by
        have h : X1 < (51 / 20 : ℝ) := by
          norm_num [X1]
        exact h.trans ht.1)).ne]
    exact (taoCaseThreePotentialSecondDerivative_pos_of_upper ht).le

end

end WangTrial

end

section
namespace WangTrial

noncomputable section

namespace X0

def abs? (I : X0) : Option X0 :=
  if 0 ≤ I.lo then some I
  else if I.hi ≤ 0 then some (neg I)
  else none

theorem abs_contains {I J : X0} {x : ℝ}
    (hx : I.X16 x) (h : abs? I = some J) :
    J.X16 |x| := by
  by_cases hlo : 0 ≤ I.lo
  · rw [abs?, if_pos hlo] at h
    cases h
    have hloReal : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
    rw [abs_of_nonneg (hloReal.trans hx.1)]
    exact hx
  · rw [abs?, if_neg hlo] at h
    by_cases hhi : I.hi ≤ 0
    · rw [if_pos hhi] at h
      cases h
      have hhiReal : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hhi
      rw [abs_of_nonpos (hx.2.trans hhiReal)]
      exact neg_contains hx
    · simp only [if_neg hhi, reduceCtorEq] at h

end X0

def X10
    (precision : Nat) (X : X0) : Option X0 := do
  let AX ← X0.abs? X
  let LX ← X0.log? precision AX
  pure (X0.sub X (X0.mul X LX))

theorem evalTaoLogPrimitiveInterval_contains
    {precision : Nat} {X R : X0} {x : ℝ}
    (hX : X.X16 x)
    (hEval : X10 precision X = some R) :
    R.X16 (X19 x) := by
  cases hAX : X0.abs? X with
  | none => simp [X10, hAX] at hEval
  | some AX =>
      cases hLX : X0.log? precision AX with
      | none => simp [X10, hAX, hLX] at hEval
      | some LX =>
          simp [X10, hAX, hLX] at hEval
          subst R
          have hAbs := X0.abs_contains hX hAX
          have hLog := X0.log_contains hAbs hLX
          have hMul := X0.mul_contains hX hLog
          simpa only [X19] using!
            X0.sub_contains hX hMul

def X9
    (precision : Nat) (T : X0) : Option X0 := do
  let S ← X0.sqrt? precision (X0.point 2)
  let M := X0.mul (X0.point 2) S
  let logT ← X0.log? precision T
  let FM ← X10 precision (X0.sub M T)
  let Fa ← X10 precision
    (X0.sub (X0.point (163 / 100)) T)
  let Fb ← X10 precision
    (X0.sub (X0.point (1919 / 1000)) T)
  let absM ← X0.abs? (X0.sub M T)
  let logM ← X0.log? precision absM
  pure (X0.sub
    (X0.add
      (X0.add (X0.neg logT)
        (X0.mul (X0.point (192829 / 1000000))
          (X0.sub FM Fa)))
      (X0.mul (X0.point (28 / 125))
        (X0.sub FM Fb)))
    (X0.mul (X0.point (31 / 200)) logM))

end

end WangTrial

end

section
namespace WangTrial

noncomputable section

theorem evalTaoCaseThreePotentialInterval_contains
    {precision : Nat} {T R : X0} {t : ℝ}
    (hT : T.X16 t)
    (hEval : X9 precision T = some R) :
    R.X16 (X4 t) := by
  cases hS : X0.sqrt? precision (X0.point 2) with
  | none => simp [X9, hS] at hEval
  | some S =>
      let M := X0.mul (X0.point 2) S
      cases hlogT : X0.log? precision T with
      | none =>
          simp [X9, hS, hlogT] at hEval
      | some logT =>
          cases hFM : X10 precision
              (X0.sub M T) with
          | none =>
              simp [X9, hS, M,
                hlogT, hFM] at hEval
          | some FM =>
              let XA := X0.sub (X0.point (163 / 100)) T
              cases hFa : X10 precision XA with
              | none =>
                  simp [X9, hS,
                    hlogT, XA, hFa] at hEval
              | some Fa =>
                  let XB := X0.sub
                    (X0.point (1919 / 1000)) T
                  cases hFb : X10 precision XB with
                  | none =>
                      simp [X9, hS,
                        hlogT, XA, hFa, XB, hFb] at hEval
                  | some Fb =>
                      cases hAbsM : X0.abs?
                          (X0.sub M T) with
                      | none =>
                          simp [X9, hS, M,
                            hlogT, hFM, XA, hFa, XB, hFb,
                            hAbsM] at hEval
                      | some absM =>
                          cases hLogM : X0.log? precision absM with
                          | none =>
                              simp [X9, hS,
                                M, hlogT, hFM, XA, hFa, XB, hFb,
                                hAbsM, hLogM] at hEval
                          | some logM =>
                              simp [X9, hS,
                                M, hlogT, hFM, XA, hFa, XB, hFb,
                                hAbsM, hLogM] at hEval
                              subst R
                              have hSContains := X0.sqrt_contains
                                (X0.point_contains (2 : Rat)) hS
                              have hM : M.X16 X3 := by
                                simpa only [M, X3,
                                  Rat.cast_ofNat] using!
                                  X0.mul_contains
                                    (X0.point_contains (2 : Rat))
                                    hSContains
                              have hMT := X0.sub_contains hM hT
                              have hFMContains :=
                                evalTaoLogPrimitiveInterval_contains hMT hFM
                              have hA :
                                  (X0.point (163 / 100)).X16
                                    X2 := by
                                simpa only [X2, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  X0.point_contains (163 / 100 : Rat)
                              have hB :
                                  (X0.point (1919 / 1000)).X16
                                    X1 := by
                                simpa only [X1, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  X0.point_contains
                                    (1919 / 1000 : Rat)
                              have hFaContains :=
                                evalTaoLogPrimitiveInterval_contains
                                  (X0.sub_contains hA hT) hFa
                              have hFbContains :=
                                evalTaoLogPrimitiveInterval_contains
                                  (X0.sub_contains hB hT) hFb
                              have hlogTContains :=
                                X0.log_contains hT hlogT
                              have hlogMContains := X0.log_contains
                                (X0.abs_contains hMT hAbsM) hLogM
                              have hWeightA :
                                  (X0.point
                                    (192829 / 1000000)).X16
                                      X6 := by
                                simpa only [X6, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  X0.point_contains
                                    (192829 / 1000000 : Rat)
                              have hWeightB :
                                  (X0.point (28 / 125)).X16
                                    X5 := by
                                simpa only [X5, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  X0.point_contains (28 / 125 : Rat)
                              have hWeightC :
                                  (X0.point (31 / 200)).X16
                                    X7 := by
                                simpa only [X7, Rat.cast_div,
                                  Rat.cast_ofNat] using!
                                  X0.point_contains (31 / 200 : Rat)
                              have hValue := X0.sub_contains
                                (X0.add_contains
                                  (X0.add_contains
                                    (X0.neg_contains hlogTContains)
                                    (X0.mul_contains hWeightA
                                      (X0.sub_contains hFMContains
                                        hFaContains)))
                                  (X0.mul_contains hWeightB
                                    (X0.sub_contains hFMContains
                                      hFbContains)))
                                (X0.mul_contains hWeightC
                                  hlogMContains)
                              simpa only [X4] using! hValue

theorem taoCaseThreePotential_neg_of_interval_certificate
    {precision : Nat} {T : X0} {t : ℝ}
    (hT : T.X16 t)
    (hcert : ∃ R,
      X9 precision T = some R ∧ R.hi < 0) :
    X4 t < 0 := by
  obtain ⟨R, hEval, hhi⟩ := hcert
  have hContains := evalTaoCaseThreePotentialInterval_contains hT hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

def X13
    (precision : Nat) (T : X0) : Option X0 := do
  let S ← X0.sqrt? precision (X0.point 2)
  let M := X0.mul (X0.point 2) S
  let invT ← X0.inv? T
  let MT := X0.sub M T
  let absM ← X0.abs? MT
  let logM ← X0.log? precision absM
  let absA ← X0.abs?
    (X0.sub (X0.point (163 / 100)) T)
  let logA ← X0.log? precision absA
  let absB ← X0.abs?
    (X0.sub (X0.point (1919 / 1000)) T)
  let logB ← X0.log? precision absB
  let invM ← X0.inv? MT
  pure (X0.add
    (X0.add
      (X0.add (X0.neg invT)
        (X0.mul (X0.point (192829 / 1000000))
          (X0.sub logM logA)))
      (X0.mul (X0.point (28 / 125))
        (X0.sub logM logB)))
    (X0.mul (X0.point (31 / 200)) invM))

theorem evalTaoCaseThreeDerivativeInterval_contains
    {precision : Nat} {T R : X0} {t : ℝ}
    (hT : T.X16 t)
    (hEval : X13 precision T = some R) :
    R.X16 (X8 t) := by
  cases hS : X0.sqrt? precision (X0.point 2) with
  | none => simp [X13, hS] at hEval
  | some S =>
      let M := X0.mul (X0.point 2) S
      cases hInvT : X0.inv? T with
      | none =>
          simp [X13, hS, hInvT] at hEval
      | some invT =>
          let MT := X0.sub M T
          cases hAbsM : X0.abs? MT with
          | none =>
              simp [X13, hS, M, MT,
                hInvT, hAbsM] at hEval
          | some absM =>
              cases hLogM : X0.log? precision absM with
              | none =>
                  simp [X13, hS, M, MT,
                    hInvT, hAbsM, hLogM] at hEval
              | some logM =>
                  let XA := X0.sub
                    (X0.point (163 / 100)) T
                  cases hAbsA : X0.abs? XA with
                  | none =>
                      simp [X13, hS,
                        hInvT, XA, hAbsA] at hEval
                  | some absA =>
                      cases hLogA : X0.log? precision absA with
                      | none =>
                          simp [X13, hS,
                            hInvT, XA, hAbsA,
                            hLogA] at hEval
                      | some logA =>
                          let XB := X0.sub
                            (X0.point (1919 / 1000)) T
                          cases hAbsB : X0.abs? XB with
                          | none =>
                              simp [X13,
                                hS, hInvT, XA,
                                hAbsA, XB, hAbsB] at hEval
                          | some absB =>
                              cases hLogB : X0.log? precision absB with
                              | none =>
                                  simp [X13,
                                    hS, hInvT, XA,
                                    hAbsA, XB, hAbsB,
                                    hLogB] at hEval
                              | some logB =>
                                  cases hInvM : X0.inv? MT with
                                  | none =>
                                      simp [X13,
                                        hS, M, MT, hInvT, hAbsM,
                                        XA, hAbsA, hLogA, XB, hAbsB,
                                        hLogB, hInvM] at hEval
                                  | some invM =>
                                      simp [X13,
                                        hS, M, MT, hInvT, hAbsM, hLogM,
                                        XA, hAbsA, hLogA, XB, hAbsB,
                                        hLogB, hInvM] at hEval
                                      subst R
                                      have hSContains :=
                                        X0.sqrt_contains
                                          (X0.point_contains
                                            (2 : Rat)) hS
                                      have hM : M.X16 X3 := by
                                        simpa only [M, X3,
                                          Rat.cast_ofNat] using!
                                          X0.mul_contains
                                            (X0.point_contains
                                              (2 : Rat)) hSContains
                                      have hMT := X0.sub_contains hM hT
                                      have hA :
                                          (X0.point (163 / 100)).X16
                                            X2 := by
                                        simpa only [X2,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          X0.point_contains
                                            (163 / 100 : Rat)
                                      have hB :
                                          (X0.point
                                            (1919 / 1000)).X16
                                              X1 := by
                                        simpa only [X1,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          X0.point_contains
                                            (1919 / 1000 : Rat)
                                      have hlogMContains :=
                                        X0.log_contains
                                          (X0.abs_contains hMT hAbsM)
                                          hLogM
                                      have hlogAContains :=
                                        X0.log_contains
                                          (X0.abs_contains
                                            (X0.sub_contains hA hT)
                                            hAbsA) hLogA
                                      have hlogBContains :=
                                        X0.log_contains
                                          (X0.abs_contains
                                            (X0.sub_contains hB hT)
                                            hAbsB) hLogB
                                      have hInvTContains :=
                                        X0.inv_contains hT hInvT
                                      have hInvMContains :=
                                        X0.inv_contains hMT hInvM
                                      have hWeightA :
                                          (X0.point
                                            (192829 / 1000000)).X16
                                              X6 := by
                                        simpa only [X6,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          X0.point_contains
                                            (192829 / 1000000 : Rat)
                                      have hWeightB :
                                          (X0.point (28 / 125)).X16
                                            X5 := by
                                        simpa only [X5,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          X0.point_contains
                                            (28 / 125 : Rat)
                                      have hWeightC :
                                          (X0.point (31 / 200)).X16
                                            X7 := by
                                        simpa only [X7,
                                          Rat.cast_div, Rat.cast_ofNat] using!
                                          X0.point_contains
                                            (31 / 200 : Rat)
                                      have hValue := X0.add_contains
                                        (X0.add_contains
                                          (X0.add_contains
                                            (X0.neg_contains
                                              hInvTContains)
                                            (X0.mul_contains hWeightA
                                              (X0.sub_contains
                                                hlogMContains
                                                hlogAContains)))
                                          (X0.mul_contains hWeightB
                                            (X0.sub_contains
                                              hlogMContains hlogBContains)))
                                        (X0.mul_contains hWeightC
                                          hInvMContains)
                                      simpa only [X8,
                                        neg_div, one_div, one_mul] using! hValue

def X22
    (precision : Nat) : Option X0 := do
  let S ← X0.sqrt? precision (X0.point 2)
  let M := X0.mul (X0.point 2) S
  let A0 := X0.point (163 / 100)
  let B0 := X0.point (1919 / 1000)
  let logA ← X0.log? precision A0
  let FM ← X10 precision (X0.sub M A0)
  let FB ← X10 precision (X0.sub B0 A0)
  let absM ← X0.abs? (X0.sub M A0)
  let logM ← X0.log? precision absM
  pure (X0.sub
    (X0.add
      (X0.add (X0.neg logA)
        (X0.mul (X0.point (192829 / 1000000)) FM))
      (X0.mul (X0.point (28 / 125))
        (X0.sub FM FB)))
    (X0.mul (X0.point (31 / 200)) logM))

theorem evalTaoCaseThreePotentialAtLeftA_contains
    {precision : Nat} {R : X0}
    (hEval : X22 precision = some R) :
    R.X16 (X4 X2) := by
  cases hS : X0.sqrt? precision (X0.point 2) with
  | none => simp [X22, hS] at hEval
  | some S =>
      let M := X0.mul (X0.point 2) S
      let A0 := X0.point (163 / 100)
      let B0 := X0.point (1919 / 1000)
      cases hlogA : X0.log? precision A0 with
      | none =>
          simp [X22, hS, A0, hlogA] at hEval
      | some logA =>
          cases hFM : X10 precision
              (X0.sub M A0) with
          | none =>
              simp [X22, hS, M, A0,
                hlogA, hFM] at hEval
          | some FM =>
              cases hFB : X10 precision
                  (X0.sub B0 A0) with
              | none =>
                  simp [X22, hS, A0,
                    B0, hlogA, hFB] at hEval
              | some FB =>
                  cases hAbsM : X0.abs?
                      (X0.sub M A0) with
                  | none =>
                      simp [X22, hS, M, A0,
                        B0, hlogA, hFM, hFB, hAbsM] at hEval
                  | some absM =>
                      cases hLogM : X0.log? precision absM with
                      | none =>
                          simp [X22, hS, M,
                            A0, B0, hlogA, hFM, hFB, hAbsM,
                            hLogM] at hEval
                      | some logM =>
                          simp [X22, hS, M,
                            A0, B0, hlogA, hFM, hFB, hAbsM,
                            hLogM] at hEval
                          subst R
                          have hSContains := X0.sqrt_contains
                            (X0.point_contains (2 : Rat)) hS
                          have hM : M.X16 X3 := by
                            simpa only [M, X3, Rat.cast_ofNat] using!
                              X0.mul_contains
                                (X0.point_contains (2 : Rat))
                                hSContains
                          have hA : A0.X16 X2 := by
                            simpa only [A0, X2, Rat.cast_div,
                              Rat.cast_ofNat] using! X0.point_contains
                                (163 / 100 : Rat)
                          have hB : B0.X16 X1 := by
                            simpa only [B0, X1, Rat.cast_div,
                              Rat.cast_ofNat] using! X0.point_contains
                                (1919 / 1000 : Rat)
                          have hFMContains :=
                            evalTaoLogPrimitiveInterval_contains
                              (X0.sub_contains hM hA) hFM
                          have hFBContains :=
                            evalTaoLogPrimitiveInterval_contains
                              (X0.sub_contains hB hA) hFB
                          have hlogAContains :=
                            X0.log_contains hA hlogA
                          have hlogMContains := X0.log_contains
                            (X0.abs_contains
                              (X0.sub_contains hM hA) hAbsM) hLogM
                          have hWeightA :
                              (X0.point
                                (192829 / 1000000)).X16
                                  X6 := by
                            simpa only [X6, Rat.cast_div,
                              Rat.cast_ofNat] using! X0.point_contains
                                (192829 / 1000000 : Rat)
                          have hWeightB :
                              (X0.point (28 / 125)).X16
                                X5 := by
                            simpa only [X5, Rat.cast_div,
                              Rat.cast_ofNat] using! X0.point_contains
                                (28 / 125 : Rat)
                          have hWeightC :
                              (X0.point (31 / 200)).X16
                                X7 := by
                            simpa only [X7, Rat.cast_div,
                              Rat.cast_ofNat] using! X0.point_contains
                                (31 / 200 : Rat)
                          have hValue := X0.sub_contains
                            (X0.add_contains
                              (X0.add_contains
                                (X0.neg_contains hlogAContains)
                                (X0.mul_contains hWeightA
                                  hFMContains))
                              (X0.mul_contains hWeightB
                                (X0.sub_contains hFMContains
                                  hFBContains)))
                            (X0.mul_contains hWeightC hlogMContains)
                          convert! hValue using 1
                          unfold X4
                          rw [sub_self, taoLogPrimitive_zero]
                          ring

def X21
    (precision : Nat) : Option X0 := do
  let S ← X0.sqrt? precision (X0.point 2)
  let M := X0.mul (X0.point 2) S
  let A0 := X0.point (163 / 100)
  let B0 := X0.point (1919 / 1000)
  let logB ← X0.log? precision B0
  let FM ← X10 precision (X0.sub M B0)
  let FA ← X10 precision (X0.sub A0 B0)
  let absM ← X0.abs? (X0.sub M B0)
  let logM ← X0.log? precision absM
  pure (X0.sub
    (X0.add
      (X0.add (X0.neg logB)
        (X0.mul (X0.point (192829 / 1000000))
          (X0.sub FM FA)))
      (X0.mul (X0.point (28 / 125)) FM))
    (X0.mul (X0.point (31 / 200)) logM))

theorem evalTaoCaseThreePotentialAtLeftB_contains
    {precision : Nat} {R : X0}
    (hEval : X21 precision = some R) :
    R.X16 (X4 X1) := by
  cases hS : X0.sqrt? precision (X0.point 2) with
  | none => simp [X21, hS] at hEval
  | some S =>
      let M := X0.mul (X0.point 2) S
      let A0 := X0.point (163 / 100)
      let B0 := X0.point (1919 / 1000)
      cases hlogB : X0.log? precision B0 with
      | none =>
          simp [X21, hS, B0, hlogB] at hEval
      | some logB =>
          cases hFM : X10 precision
              (X0.sub M B0) with
          | none =>
              simp [X21, hS, M, B0,
                hlogB, hFM] at hEval
          | some FM =>
              cases hFA : X10 precision
                  (X0.sub A0 B0) with
              | none =>
                  simp [X21, hS, A0,
                    B0, hlogB, hFA] at hEval
              | some FA =>
                  cases hAbsM : X0.abs?
                      (X0.sub M B0) with
                  | none =>
                      simp [X21, hS, M, A0,
                        B0, hlogB, hFM, hFA, hAbsM] at hEval
                  | some absM =>
                      cases hLogM : X0.log? precision absM with
                      | none =>
                          simp [X21, hS, M,
                            A0, B0, hlogB, hFM, hFA, hAbsM,
                            hLogM] at hEval
                      | some logM =>
                          simp [X21, hS, M,
                            A0, B0, hlogB, hFM, hFA, hAbsM,
                            hLogM] at hEval
                          subst R
                          have hSContains := X0.sqrt_contains
                            (X0.point_contains (2 : Rat)) hS
                          have hM : M.X16 X3 := by
                            simpa only [M, X3, Rat.cast_ofNat] using!
                              X0.mul_contains
                                (X0.point_contains (2 : Rat))
                                hSContains
                          have hA : A0.X16 X2 := by
                            simpa only [A0, X2, Rat.cast_div,
                              Rat.cast_ofNat] using! X0.point_contains
                                (163 / 100 : Rat)
                          have hB : B0.X16 X1 := by
                            simpa only [B0, X1, Rat.cast_div,
                              Rat.cast_ofNat] using! X0.point_contains
                                (1919 / 1000 : Rat)
                          have hFMContains :=
                            evalTaoLogPrimitiveInterval_contains
                              (X0.sub_contains hM hB) hFM
                          have hFAContains :=
                            evalTaoLogPrimitiveInterval_contains
                              (X0.sub_contains hA hB) hFA
                          have hlogBContains :=
                            X0.log_contains hB hlogB
                          have hlogMContains := X0.log_contains
                            (X0.abs_contains
                              (X0.sub_contains hM hB) hAbsM) hLogM
                          have hWeightA :
                              (X0.point
                                (192829 / 1000000)).X16
                                  X6 := by
                            simpa only [X6, Rat.cast_div,
                              Rat.cast_ofNat] using! X0.point_contains
                                (192829 / 1000000 : Rat)
                          have hWeightB :
                              (X0.point (28 / 125)).X16
                                X5 := by
                            simpa only [X5, Rat.cast_div,
                              Rat.cast_ofNat] using! X0.point_contains
                                (28 / 125 : Rat)
                          have hWeightC :
                              (X0.point (31 / 200)).X16
                                X7 := by
                            simpa only [X7, Rat.cast_div,
                              Rat.cast_ofNat] using! X0.point_contains
                                (31 / 200 : Rat)
                          have hValue := X0.sub_contains
                            (X0.add_contains
                              (X0.add_contains
                                (X0.neg_contains hlogBContains)
                                (X0.mul_contains hWeightA
                                  (X0.sub_contains hFMContains
                                    hFAContains)))
                              (X0.mul_contains hWeightB hFMContains))
                            (X0.mul_contains hWeightC hlogMContains)
                          convert! hValue using 1
                          unfold X4
                          rw [sub_self, taoLogPrimitive_zero]
                          ring

def X25
    (precision : Nat) (q x : Rat) : Option X0 := do
  let P ← X9 precision (X0.point q)
  let D ← X13 precision (X0.point q)
  pure (X0.add P
    (X0.mul D (X0.point (x - q))))

theorem evalTaoCaseThreeTangentInterval_contains
    {precision : Nat} {q x : Rat} {R : X0}
    (hEval : X25 precision q x = some R) :
    R.X16 (X4 (q : ℝ) +
      X8 (q : ℝ) * ((x : ℝ) - (q : ℝ))) := by
  cases hP : X9 precision
      (X0.point q) with
  | none => simp [X25, hP] at hEval
  | some P =>
      cases hD : X13 precision
          (X0.point q) with
      | none =>
          simp [X25, hP, hD] at hEval
      | some D =>
          simp [X25, hP, hD] at hEval
          subst R
          exact X0.add_contains
            (evalTaoCaseThreePotentialInterval_contains
              (X0.point_contains q) hP)
            (X0.mul_contains
              (evalTaoCaseThreeDerivativeInterval_contains
                (X0.point_contains q) hD)
              (by simpa only [Rat.cast_sub] using!
                X0.point_contains (x - q)))

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

theorem ConcaveOn.le_tangent_of_hasDerivAt
    {S : Set ℝ} {f : ℝ → ℝ} {q x d : ℝ}
    (hconc : ConcaveOn ℝ S f) (hq : q ∈ S) (hx : x ∈ S)
    (hderiv : HasDerivAt f d q) :
    f x ≤ f q + d * (x - q) := by
  rcases lt_trichotomy x q with hxq | rfl | hqx
  · have hs := hconc.deriv_le_slope hx hq hxq hderiv.differentiableAt
    rw [hderiv.deriv] at hs
    have hqsub : 0 < q - x := sub_pos.mpr hxq
    have hne : q - x ≠ 0 := hqsub.ne'
    have hslope : (q - x) * slope f x q = f q - f x := by
      rw [slope, vsub_eq_sub, smul_eq_mul]
      field_simp [hne]
    have hmul := mul_le_mul_of_nonneg_left hs hqsub.le
    rw [hslope] at hmul
    nlinarith
  · simp
  · have hs := hconc.slope_le_deriv hq hx hqx hderiv.differentiableAt
    rw [hderiv.deriv] at hs
    have hxsub : 0 < x - q := sub_pos.mpr hqx
    have hne : x - q ≠ 0 := hxsub.ne'
    have hslope : (x - q) * slope f q x = f x - f q := by
      rw [slope, vsub_eq_sub, smul_eq_mul]
      field_simp [hne]
    have hmul := mul_le_mul_of_nonneg_left hs hxsub.le
    rw [hslope] at hmul
    nlinarith

end

end WangTrial

end

section
open Set

namespace WangTrial

noncomputable section

def X20 : Rat := 8771 / 4000

set_option maxRecDepth 100000 in
theorem taoCaseThree_floor_certificate :
    ∃ R, X9 50
      (X0.point (953 / 1250)) = some R ∧ R.hi < 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem taoCaseThree_leftA_certificate :
    ∃ R, X22 50 = some R ∧ R.hi < 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem taoCaseThree_leftB_certificate :
    ∃ R, X21 50 = some R ∧ R.hi < 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem taoCaseThree_left_tangent_certificate :
    ∃ R, X25 50
      X20 (1919 / 1000) = some R ∧ R.hi < 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem taoCaseThree_right_tangent_certificate :
    ∃ R, X25 50
      X20 (253 / 100) = some R ∧ R.hi < 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem taoCaseThree_transition_certificate :
    ∃ R, X9 50
      ⟨253 / 100, 51 / 20⟩ = some R ∧ R.hi < 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem taoCaseThree_ceiling_certificate :
    ∃ R, X9 80
      (X0.point (27987 / 10000)) = some R ∧ R.hi < 0 := by
  decide +kernel

theorem taoCaseThreePotential_floor_neg :
    X4 X14 < 0 := by
  have hPoint := X0.point_contains (953 / 1250 : Rat)
  have hContains :
      (X0.point (953 / 1250)).X16
        X14 := by
    simpa only [X14, Rat.cast_div,
      Rat.cast_ofNat] using! hPoint
  exact taoCaseThreePotential_neg_of_interval_certificate
    hContains taoCaseThree_floor_certificate

theorem taoCaseThreePotential_leftA_neg :
    X4 X2 < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseThree_leftA_certificate
  have hContains := evalTaoCaseThreePotentialAtLeftA_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

theorem taoCaseThreePotential_leftB_neg :
    X4 X1 < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseThree_leftB_certificate
  have hContains := evalTaoCaseThreePotentialAtLeftB_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  exact hContains.2.trans_lt hhiReal

theorem taoCaseThreePotential_ceiling_neg :
    X4 X12 < 0 := by
  have hPoint := X0.point_contains (27987 / 10000 : Rat)
  have hContains :
      (X0.point (27987 / 10000)).X16
        X12 := by
    simpa only [X12, Rat.cast_div,
      Rat.cast_ofNat] using! hPoint
  exact taoCaseThreePotential_neg_of_interval_certificate
    hContains taoCaseThree_ceiling_certificate

theorem taoCaseThreePotential_neg_on_transition :
    ∀ t ∈ Icc (253 / 100 : ℝ) (51 / 20 : ℝ),
      X4 t < 0 := by
  intro t ht
  have hContains : (X0.mk (253 / 100) (51 / 20)).X16 t := by
    simpa only [X0.X16, Rat.cast_div,
      Rat.cast_ofNat] using! ht
  exact taoCaseThreePotential_neg_of_interval_certificate
    hContains taoCaseThree_transition_certificate

private theorem taoCaseThree_left_tangent_neg :
    X4 (X20 : ℝ) +
      X8 (X20 : ℝ) *
        (X1 - (X20 : ℝ)) < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseThree_left_tangent_certificate
  have hContains := evalTaoCaseThreeTangentInterval_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  have hValue := hContains.2.trans_lt hhiReal
  simpa only [X1, Rat.cast_div,
    Rat.cast_ofNat] using! hValue

private theorem taoCaseThree_right_tangent_neg :
    X4 (X20 : ℝ) +
      X8 (X20 : ℝ) *
        ((253 / 100 : ℝ) - (X20 : ℝ)) < 0 := by
  obtain ⟨R, hEval, hhi⟩ := taoCaseThree_right_tangent_certificate
  have hContains := evalTaoCaseThreeTangentInterval_contains hEval
  have hhiReal : (R.hi : ℝ) < 0 := by exact_mod_cast hhi
  simpa only [Rat.cast_div, Rat.cast_ofNat] using!
    hContains.2.trans_lt hhiReal

theorem taoCaseThreePotential_neg_on_concave_right :
    ∀ t ∈ Icc X1 (253 / 100 : ℝ),
      X4 t < 0 := by
  intro t ht
  let q : ℝ := X20
  have hqOpen : q ∈ Ioo X1 (253 / 100 : ℝ) := by
    constructor <;>
      norm_num [q, X20, X1]
  have hq : q ∈ Icc X1 (253 / 100 : ℝ) :=
    ⟨hqOpen.1.le, hqOpen.2.le⟩
  have hqPos : 0 < q := by
    norm_num [q, X20]
  have hM : X3 - q ≠ 0 := by
    have hqM : q < X3 := by
      have hqC : q < (253 / 100 : ℝ) := hqOpen.2
      have hCM : (253 / 100 : ℝ) < X3 := by
        unfold X3
        nlinarith [seven_fifths_lt_sqrt_two]
      exact hqC.trans hCM
    exact (sub_pos.mpr hqM).ne'
  have ha : X2 - q ≠ 0 := by
    have : X2 < q :=
      tao_case_three_leftA_lt_leftB.trans hqOpen.1
    exact (sub_neg.mpr this).ne
  have hb : X1 - q ≠ 0 :=
    (sub_neg.mpr hqOpen.1).ne
  have hderiv : HasDerivAt X4
      (X8 q) q :=
    hasDerivAt_taoCaseThreePotential hqPos.ne' hM ha hb
  have htangent := ConcaveOn.le_tangent_of_hasDerivAt
    taoCaseThreePotential_concaveOn_right hq ht hderiv
  by_cases hD : 0 ≤ X8 q
  · have hdelta : t - q ≤ (253 / 100 : ℝ) - q := by
      linarith [ht.2]
    have hmul := mul_le_mul_of_nonneg_left hdelta hD
    calc
      X4 t ≤
          X4 q +
            X8 q * (t - q) := htangent
      _ ≤ X4 q +
          X8 q *
            ((253 / 100 : ℝ) - q) := by linarith
      _ < 0 := by
        simpa only [q] using! taoCaseThree_right_tangent_neg
  · have hDnonpos : X8 q ≤ 0 :=
      le_of_not_ge hD
    have hdelta : X1 - q ≤ t - q := by
      linarith [ht.1]
    have hmul := mul_le_mul_of_nonpos_left hdelta hDnonpos
    calc
      X4 t ≤
          X4 q +
            X8 q * (t - q) := htangent
      _ ≤ X4 q +
          X8 q *
            (X1 - q) := by linarith
      _ < 0 := by
        simpa only [q] using! taoCaseThree_left_tangent_neg

theorem taoCaseThreePotential_neg_on_input :
    ∀ t ∈ Icc X14 X12,
      X4 t < 0 := by
  intro t ht
  by_cases hta : t ≤ X2
  · have hle := taoCaseThreePotential_convexOn_left.le_max_of_mem_Icc
      ⟨le_rfl, tao_case_three_inputFloor_lt_leftA.le⟩
      ⟨tao_case_three_inputFloor_lt_leftA.le, le_rfl⟩
      ⟨ht.1, hta⟩
    exact hle.trans_lt (max_lt taoCaseThreePotential_floor_neg
      taoCaseThreePotential_leftA_neg)
  · have hat : X2 < t := lt_of_not_ge hta
    by_cases htb : t ≤ X1
    · exact (taoCaseThreePotential_strictMonoOn_middle.monotoneOn
        ⟨hat.le, htb⟩
        ⟨tao_case_three_leftA_lt_leftB.le, le_rfl⟩ htb).trans_lt
          taoCaseThreePotential_leftB_neg
    · have hbt : X1 < t := lt_of_not_ge htb
      by_cases htc : t ≤ (253 / 100 : ℝ)
      · exact taoCaseThreePotential_neg_on_concave_right t ⟨hbt.le, htc⟩
      · have hct : (253 / 100 : ℝ) < t := lt_of_not_ge htc
        by_cases htd : t ≤ (51 / 20 : ℝ)
        · exact taoCaseThreePotential_neg_on_transition t ⟨hct.le, htd⟩
        · have hdt : (51 / 20 : ℝ) < t := lt_of_not_ge htd
          have hDneg : X4 (51 / 20 : ℝ) < 0 :=
            taoCaseThreePotential_neg_on_transition _ ⟨by norm_num, le_rfl⟩
          have hle := taoCaseThreePotential_convexOn_upper.le_max_of_mem_Icc
            ⟨le_rfl, tao_case_three_transitionHigh_lt_inputCeiling.le⟩
            ⟨tao_case_three_transitionHigh_lt_inputCeiling.le, le_rfl⟩
            ⟨hdt.le, ht.2⟩
          exact hle.trans_lt (max_lt hDneg
            taoCaseThreePotential_ceiling_neg)

end

end WangTrial

end

section
open scoped BigOperators

open MeasureTheory Set Polynomial

namespace WangTrial

noncomputable section

def X15 (ν : Measure ℝ) (t : ℝ) : ℝ :=
  -∫ x, Real.log |t - x| ∂ν

end

end WangTrial

end

section
open scoped ENNReal Real BoundedContinuousFunction

open MeasureTheory Set Filter

namespace WangTrial

noncomputable section

def logKernel (t x : ℝ) : ℝ := Real.log |x - t|

theorem integrableOn_logKernel_Icc {a b t : ℝ} (hab : a ≤ b) :
    IntegrableOn (logKernel t) (Icc a b) volume := by
  have hlog : IntervalIntegrable Real.log volume (a - t) (b - t) :=
    intervalIntegral.intervalIntegrable_log'
  have htranslate := hlog.comp_sub_right t
  have hinterval : IntervalIntegrable (logKernel t) volume a b := by
    change IntervalIntegrable (fun x ↦ Real.log |x - t|) volume a b
    simpa only [Real.log_abs, sub_add_cancel] using! htranslate
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hinterval

section FiniteRank

variable {X E ι κ : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

end FiniteRank

section CompactFiniteRank

variable {Y F : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end CompactFiniteRank

end

end WangTrial

end

section
open scoped ENNReal

open MeasureTheory Set

namespace WangTrial

noncomputable section

def X23 (A a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal A • volume.restrict (Icc a b)

def X17 : Measure ℝ :=
  Measure.dirac 0 +
    X23 X6 X2 X3 +
    X23 X5 X1 X3 +
    ENNReal.ofReal X7 • Measure.dirac X3

instance instIsFiniteMeasureTaoIntervalTrialMeasure (A a b : ℝ) :
    IsFiniteMeasure (X23 A a b) :=
  (volume.restrict (Icc a b)).smul_finite (by simp)

instance instIsFiniteMeasureTaoCaseThreeTrialMeasure :
    IsFiniteMeasure X17 := by
  letI : IsFiniteMeasure
      (ENNReal.ofReal X7 • Measure.dirac X3) :=
    (Measure.dirac X3).smul_finite (by simp)
  unfold X17
  infer_instance

theorem taoCaseThreeTrialMeasure_singleton {s : ℝ}
    (hs0 : s ≠ 0) (hsM : s ≠ X3) :
    X17 {s} = 0 := by
  simp [X17, hs0, hsM,
    X23]

theorem ae_taoIntervalTrialMeasure_mem (A a b : ℝ) :
    ∀ᵐ s ∂X23 A a b, s ∈ Icc a b := by
  exact Measure.ae_smul_measure
    (ae_restrict_mem measurableSet_Icc) _

theorem ae_taoCaseThreeTrialMeasure_mem :
    ∀ᵐ s ∂X17,
      s = 0 ∨ s ∈ Icc X2 X3 := by
  rw [X17, ae_add_measure_iff,
    ae_add_measure_iff, ae_add_measure_iff]
  constructor
  · constructor
    · constructor
      · simp
      · exact (ae_taoIntervalTrialMeasure_mem X6
          X2 X3).mono
            (fun s hs ↦ Or.inr hs)
    · exact (ae_taoIntervalTrialMeasure_mem X5
        X1 X3).mono (fun s hs ↦
          Or.inr ⟨by
            norm_num [X2, X1] at hs ⊢
            linarith, hs.2⟩)
  · apply Measure.ae_smul_measure
    refine (ae_dirac_iff (by measurability)).2 ?_
    refine Or.inr ⟨?_, le_rfl⟩
    unfold X2 X3
    nlinarith [seven_fifths_lt_sqrt_two]

theorem integrable_log_sub_taoIntervalTrialMeasure
    {A a b r : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ ↦ Real.log |x - r|)
      (X23 A a b) := by
  have hbase : Integrable (fun x : ℝ ↦ Real.log |x - r|)
      (volume.restrict (Icc a b)) := by
    simpa only [logKernel] using!
      (integrableOn_logKernel_Icc (t := r) hab)
  exact hbase.smul_measure (by simp)

theorem integrable_log_t_sub_taoIntervalTrialMeasure
    {A a b t : ℝ} (hab : a ≤ b) :
    Integrable (fun x : ℝ ↦ Real.log |t - x|)
      (X23 A a b) := by
  refine (integrable_log_sub_taoIntervalTrialMeasure
    (A := A) (r := t) hab).congr ?_
  filter_upwards [] with x
  rw [abs_sub_comm]

theorem taoTrialMeasurePotential_dirac (a t : ℝ) :
    X15 (Measure.dirac a) t =
      -Real.log |t - a| := by
  simp [X15]

theorem taoTrialMeasurePotential_interval
    {A a b t : ℝ} (hA : 0 ≤ A) (hab : a ≤ b) :
    X15 (X23 A a b) t =
      A * (∫ s in a..b, -Real.log |t - s|) := by
  unfold X15 X23
  rw [integral_smul_measure, ENNReal.toReal_ofReal hA]
  have hset :
      (∫ s, Real.log |t - s| ∂volume.restrict (Icc a b)) =
        ∫ s in a..b, Real.log |t - s| := by
    rw [intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
  rw [hset, intervalIntegral.integral_neg]
  simp only [smul_eq_mul]
  ring

theorem taoTrialMeasurePotential_add
    {nu mu : Measure ℝ} {t : ℝ}
    (hnu : Integrable (fun x : ℝ ↦ Real.log |t - x|) nu)
    (hmu : Integrable (fun x : ℝ ↦ Real.log |t - x|) mu) :
    X15 (nu + mu) t =
      X15 nu t + X15 mu t := by
  unfold X15
  rw [integral_add_measure hnu hmu]
  ring

theorem taoCaseThreeA_nonnegative : 0 ≤ X6 := by
  norm_num [X6]

theorem taoCaseThreeB_nonnegative : 0 ≤ X5 := by
  norm_num [X5]

theorem taoCaseThreeC_nonnegative : 0 ≤ X7 := by
  norm_num [X7]

theorem tao_case_three_leftA_le_upperEdge :
    X2 ≤ X3 := by
  unfold X2 X3
  nlinarith [seven_fifths_lt_sqrt_two]

theorem tao_case_three_leftB_le_upperEdge :
    X1 ≤ X3 := by
  unfold X1 X3
  nlinarith [seven_fifths_lt_sqrt_two]

theorem integrable_log_t_sub_taoCaseThreeTrialMeasure (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |t - x|)
      X17 := by
  unfold X17
  apply Integrable.add_measure
  · apply Integrable.add_measure
    · apply Integrable.add_measure
      · apply integrable_dirac
        finiteness
      · exact integrable_log_t_sub_taoIntervalTrialMeasure
          tao_case_three_leftA_le_upperEdge
    · exact integrable_log_t_sub_taoIntervalTrialMeasure
        tao_case_three_leftB_le_upperEdge
  · exact (integrable_dirac (by finiteness)).smul_measure (by simp)

theorem integrable_log_sub_taoCaseThreeTrialMeasure (r : ℝ) :
    Integrable (fun x : ℝ ↦ Real.log |x - r|)
      X17 := by
  refine (integrable_log_t_sub_taoCaseThreeTrialMeasure r).congr ?_
  filter_upwards [] with x
  rw [abs_sub_comm]

theorem taoCaseThreeTrialMeasure_potential {t : ℝ} (ht : 0 < t) :
    X15 X17 t =
      X4 t := by
  let mu0 : Measure ℝ := Measure.dirac 0
  let muA : Measure ℝ :=
    X23 X6 X2 X3
  let muB : Measure ℝ :=
    X23 X5 X1 X3
  let muC : Measure ℝ :=
    ENNReal.ofReal X7 • Measure.dirac X3
  have h0 : Integrable (fun x : ℝ ↦ Real.log |t - x|) mu0 := by
    dsimp only [mu0]
    exact integrable_dirac (by finiteness)
  have hA : Integrable (fun x : ℝ ↦ Real.log |t - x|) muA := by
    dsimp only [muA]
    exact integrable_log_t_sub_taoIntervalTrialMeasure
      tao_case_three_leftA_le_upperEdge
  have hB : Integrable (fun x : ℝ ↦ Real.log |t - x|) muB := by
    dsimp only [muB]
    exact integrable_log_t_sub_taoIntervalTrialMeasure
      tao_case_three_leftB_le_upperEdge
  have hC : Integrable (fun x : ℝ ↦ Real.log |t - x|) muC := by
    dsimp only [muC]
    exact (integrable_dirac (by finiteness)).smul_measure (by simp)
  have hCpot : X15 muC t =
      -X7 * Real.log |t - X3| := by
    dsimp only [muC]
    unfold X15
    rw [integral_smul_measure, ENNReal.toReal_ofReal
      taoCaseThreeC_nonnegative, integral_dirac]
    simp only [smul_eq_mul]
    ring
  change X15 (((mu0 + muA) + muB) + muC) t = _
  rw [taoTrialMeasurePotential_add ((h0.add_measure hA).add_measure hB) hC,
    taoTrialMeasurePotential_add (h0.add_measure hA) hB,
    taoTrialMeasurePotential_add h0 hA,
    show X15 mu0 t = -Real.log |t| by
      dsimp only [mu0]
      rw [taoTrialMeasurePotential_dirac, sub_zero],
    show X15 muA t =
        X6 *
          (∫ s in X2..X3,
            -Real.log |t - s|) by
      dsimp only [muA]
      exact taoTrialMeasurePotential_interval taoCaseThreeA_nonnegative
        tao_case_three_leftA_le_upperEdge,
    show X15 muB t =
        X5 *
          (∫ s in X1..X3,
            -Real.log |t - s|) by
      dsimp only [muB]
      exact taoTrialMeasurePotential_interval taoCaseThreeB_nonnegative
        tao_case_three_leftB_le_upperEdge,
    hCpot]
  rw [abs_of_pos ht, intervalDensityPotential_eq_primitive,
    intervalDensityPotential_eq_primitive, abs_sub_comm]
  unfold X4
  ring

end

end WangTrial

end

section
open MeasureTheory Set

namespace WangTrial

noncomputable section

theorem taoCaseThreeTrialMeasure_potential_neg
    {t0 : ℝ}
    (ht0Lower : X26 ≤ t0)
    (ht0Upper : t0 ≤ X24) :
    ∀ t ∈ Icc (t0 - 1) (t0 + 1),
      X15 X17 t < 0 := by
  intro t ht
  have hinput := tao_case_three_center_interval_mem_input
    ht0Lower ht0Upper ht
  have htPos : 0 < t :=
    tao_case_three_inputFloor_pos.trans_le hinput.1
  rw [taoCaseThreeTrialMeasure_potential htPos]
  exact taoCaseThreePotential_neg_on_input t hinput

theorem ae_taoCaseThreeTrialMeasure_source_support
    {t0 : ℝ} (ht0Upper : t0 ≤ X24) :
    ∀ᵐ s ∂X17,
      s = 0 ∨ s ∈ Ioc (t0 - 1) X3 := by
  filter_upwards [ae_taoCaseThreeTrialMeasure_mem] with s hs
  rcases hs with rfl | hs
  · exact Or.inl rfl
  · refine Or.inr ⟨?_, hs.2⟩
    have hleft : t0 - 1 < X2 := by
      unfold X24 X2 at *
      linarith
    exact hleft.trans_le hs.1

theorem taoCaseThreeTrialMeasure_singleton_on_rootInterval
    {t0 s : ℝ}
    (ht0Lower : X26 ≤ t0)
    (ht0Upper : t0 ≤ X24)
    (hs : s ∈ Icc (t0 - 1) (t0 + 1)) :
    X17 {s} = 0 := by
  apply taoCaseThreeTrialMeasure_singleton
  · have hleftPos : 0 < t0 - 1 := by
      unfold X26 at ht0Lower
      norm_num at ht0Lower ⊢
      linarith
    exact ne_of_gt (hleftPos.trans_le hs.1)
  · have hsUpper : s < X3 := by
      have hceiling : X12 < X3 :=
        tao_case_three_inputCeiling_lt_upperEdge
      unfold X24 X12 at *
      linarith [hs.2]
    exact ne_of_lt hsUpper

end

end WangTrial

end

open MeasureTheory Set WangTrial

theorem OMA.solution : OMA.R_Erdos1038_erdos_1038_parts_ii_R1_H2_R1.H2 := by
  intro a ha ha₁
  let ν := X17
  have hc : X26 ≤ a + 1 := by
    unfold X26
    linarith
  have hd : a + 1 ≤ X24 := by
    unfold X24
    linarith
  refine ⟨ν, inferInstanceAs (IsFiniteMeasure X17), ?_, ?_, ?_⟩
  · intro he
    have hpos := taoCaseThreeTrialMeasure_potential_neg hc hd (a + 1)
      (show a + 1 ∈ Icc (a + 1 - 1) (a + 1 + 1) by constructor <;> linarith)
    change X17 = 0 at he
    simp [X15, he] at hpos
  · apply MeasureTheory.ae_iff.mp
    filter_upwards [ae_taoCaseThreeTrialMeasure_source_support hd] with s hs
    change s ∈ ({0} ∪ Icc a (2 * Real.sqrt 2) : Set ℝ)
    rcases hs with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr ⟨by linarith [hs.1], hs.2⟩
  · intro t ht
    have ht' : t ∈ Icc (a + 1 - 1) (a + 1 + 1) := by constructor <;> linarith [ht.1, ht.2]
    refine ⟨taoCaseThreeTrialMeasure_singleton_on_rootInterval hc hd ht',
      integrable_log_sub_taoCaseThreeTrialMeasure t, ?_⟩
    have hneg := taoCaseThreeTrialMeasure_potential_neg hc hd t ht'
    change -(∫ s, Real.log |t - s| ∂ν) < 0 at hneg
    simp_rw [abs_sub_comm t] at hneg
    linarith
