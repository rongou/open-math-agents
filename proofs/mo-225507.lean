/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mjkang-estrella (upstream commit 667e94e2fbd2711da9792f0867670898ffdca0df).
Proof from @shubhamphal (PR #220828, commit fde0a509394a44521175f06e378107fe92feee18).
Source: https://github.com/shubhamphal/open-math-agents/blob/fde0a509394a44521175f06e378107fe92feee18/proofs/mo-225507.lean
Changes: adapted the Bessel function notation and proved the exact strip threshold.
-/

import OMAStatements.S_mo_225507
import Mathlib

open scoped Real
open Complex Filter MeasureTheory Topology OMA.S_mo_225507

namespace Mo225507

noncomputable def besselK (z : ℂ) (x : ℝ) : ℂ :=
  ∫ t : ℝ in Set.Ioi 0, (Real.exp (-x * Real.cosh t) : ℂ) * Complex.cosh (z * (t : ℂ))

def orderStrip (d : ℝ) : Set ℂ :=
  {z | -(1 / 2 : ℝ) + d < z.re ∧ z.re < (1 / 2 : ℝ) - d}

/-- Elementary inequality `cosh w ≤ exp |w|` for all `w : ℝ`. -/
private lemma cosh_le_exp_abs (w : ℝ) : Real.cosh w ≤ Real.exp |w| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp w ≤ Real.exp |w| := Real.exp_le_exp.mpr (le_abs_self w)
  have h2 : Real.exp (-w) ≤ Real.exp |w| := Real.exp_le_exp.mpr (neg_le_abs w)
  linarith

/-- Elementary inequality `exp |w| ≤ 2 * cosh w` for all `w : ℝ`. -/
private lemma exp_abs_le_two_cosh (w : ℝ) : Real.exp |w| ≤ 2 * Real.cosh w := by
  rw [Real.cosh_eq]
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw]; linarith [Real.exp_pos (-w)]
  · rw [abs_of_nonpos hw]; linarith [Real.exp_pos w]

/-- Elementary quadratic lower bound `w ^ 2 / 2 ≤ cosh w - 1` for all `w : ℝ`. -/
private lemma half_sq_le_cosh_sub_one (w : ℝ) : w ^ 2 / 2 ≤ Real.cosh w - 1 := by
  have hds : ∀ r : ℝ, HasDerivAt (fun s => Real.sinh s - s) (Real.cosh r - 1) r :=
    fun r => (Real.hasDerivAt_sinh r).sub (hasDerivAt_id' r)
  have hsinh : ∀ s : ℝ, 0 ≤ s → s ≤ Real.sinh s := fun s hs => by
    have hm : MonotoneOn (fun r => Real.sinh r - r) (Set.Icc 0 s) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
        (fun r _ => (hds r).continuousAt.continuousWithinAt)
        (fun r _ => (hds r).hasDerivWithinAt)
        (fun r _ => sub_nonneg.mpr (Real.one_le_cosh r))
    have h0 := hm (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
    simp only [Real.sinh_zero, sub_self] at h0; linarith
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r => Real.cosh r - 1 - r ^ 2 / 2)
      (Real.sinh s - s) s := fun s =>
    (((Real.hasDerivAt_cosh s).sub (hasDerivAt_const s 1)).sub
      ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by push_cast; ring)
  have hnn : ∀ u : ℝ, 0 ≤ u → u ^ 2 / 2 ≤ Real.cosh u - 1 := fun u hu => by
    have hmono : MonotoneOn (fun r => Real.cosh r - 1 - r ^ 2 / 2) (Set.Icc 0 u) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
        (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
        (fun s _ => (hderiv s).hasDerivWithinAt)
        (fun s hs => sub_nonneg.mpr (hsinh s (interior_subset hs).1))
    have h0 := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
    simp only [Real.cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at h0
    linarith
  have h := hnn |w| (abs_nonneg w)
  rwa [sq_abs, Real.cosh_abs] at h

/-- Elementary quadratic upper bound `cosh w - 1 ≤ w ^ 2` for `|w| ≤ 1`. -/
private lemma cosh_sub_one_le_sq {w : ℝ} (hw : |w| ≤ 1) : Real.cosh w - 1 ≤ w ^ 2 := by
  have hnn : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.cosh u - 1 ≤ u ^ 2 := by
    intro u hu0 hu1
    have he : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hc_le : ∀ r ∈ Set.Icc (0 : ℝ) 1, Real.cosh r ≤ 2 := by
      intro r hr
      rw [Real.cosh_eq]
      have h1 : Real.exp r ≤ 3 := le_trans (Real.exp_le_exp.mpr hr.2) he
      have h2 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr.1])
      linarith
    have hds : ∀ r : ℝ, HasDerivAt (fun s => 2 * s - Real.sinh s) (2 - Real.cosh r) r :=
      fun r => ((hasDerivAt_id' r).const_mul 2).sub (Real.hasDerivAt_sinh r) |>.congr_deriv
        (by ring)
    have hms : MonotoneOn (fun s => 2 * s - Real.sinh s) (Set.Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun r _ => (hds r).continuousAt.continuousWithinAt)
        (fun r _ => (hds r).hasDerivWithinAt)
        (fun r hr => sub_nonneg.mpr (hc_le r (interior_subset hr)))
    have hsinh_le : ∀ r ∈ Set.Icc (0 : ℝ) 1, Real.sinh r ≤ 2 * r := by
      intro r hr
      have h := hms (Set.left_mem_Icc.mpr zero_le_one) hr hr.1
      simp only [mul_zero, Real.sinh_zero, sub_self] at h; linarith
    have hdc : ∀ r : ℝ, HasDerivAt (fun s => s ^ 2 - (Real.cosh s - 1))
        (2 * r - Real.sinh r) r := fun r =>
      ((hasDerivAt_pow 2 r).sub ((Real.hasDerivAt_cosh r).sub (hasDerivAt_const r 1))).congr_deriv
        (by push_cast; ring)
    have hmc : MonotoneOn (fun s => s ^ 2 - (Real.cosh s - 1)) (Set.Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun r _ => (hdc r).continuousAt.continuousWithinAt)
        (fun r _ => (hdc r).hasDerivWithinAt)
        (fun r hr => sub_nonneg.mpr (hsinh_le r (interior_subset hr)))
    have h := hmc (Set.left_mem_Icc.mpr zero_le_one) ⟨hu0, hu1⟩ hu0
    simp only [Real.cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h
    linarith
  have h := hnn |w| (abs_nonneg w) hw
  rwa [sq_abs, Real.cosh_abs] at h

/-- Bound `‖cosh(μ * u)‖ ≤ exp(|μ.re| * |u|)` for `μ : ℂ` and `u : ℝ`. -/
private lemma norm_cosh_mul_ofReal_le (μ : ℂ) (u : ℝ) :
    ‖Complex.cosh (μ * (u : ℂ))‖ ≤ Real.exp (|μ.re| * |u|) := by
  rw [Complex.cosh]
  have h1 : ‖Complex.exp (μ * (u : ℂ))‖ ≤ Real.exp (|μ.re| * |u|) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hre : (μ * (u : ℂ)).re = μ.re * u := by simp
    rw [hre, ← abs_mul]; exact le_abs_self _
  have h2 : ‖Complex.exp (-(μ * (u : ℂ)))‖ ≤ Real.exp (|μ.re| * |u|) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hre : (-(μ * (u : ℂ))).re = -(μ.re * u) := by simp
    rw [hre, ← abs_mul]; exact neg_le_abs _
  calc ‖(Complex.exp (μ * (u : ℂ)) + Complex.exp (-(μ * (u : ℂ)))) / 2‖
      = ‖Complex.exp (μ * (u : ℂ)) + Complex.exp (-(μ * (u : ℂ)))‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (μ * (u : ℂ))‖ + ‖Complex.exp (-(μ * (u : ℂ)))‖) / 2 := by
        linarith [norm_add_le (Complex.exp (μ * (u : ℂ))) (Complex.exp (-(μ * (u : ℂ))))]
    _ ≤ Real.exp (|μ.re| * |u|) := by linarith

/-- Super-exponential dominance: for `c > 0` and any `R ≥ 0`, `exp(-c * cosh u + R * |u|)`
is integrable on `ℝ`. -/
private lemma integrable_exp_neg_cosh_add {c : ℝ} (hc : 0 < c) (R : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-c * Real.cosh u + R * |u|)) := by
  set M : ℝ := (max R 0 + 1) / (c / 2)
  have hdom : Integrable (fun u : ℝ =>
      Real.exp (2 * M * (max R 0 + 1)) * Real.exp (-|u|)) := by
    have hIoi : IntegrableOn (fun u : ℝ => Real.exp (-1 * u)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have habs : Integrable (fun u : ℝ => Real.exp (-|u|)) := by
      have hpos : IntegrableOn (fun u : ℝ => Real.exp (-|u|)) (Set.Ioi 0) :=
        hIoi.congr_fun (fun u (hu : 0 < u) => by rw [abs_of_pos hu]; ring_nf) measurableSet_Ioi
      have hIci : IntegrableOn (fun u : ℝ => Real.exp (-|u|)) (Set.Ici 0) :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr hpos
      have hIic : IntegrableOn (fun u : ℝ => Real.exp (-|u|)) (Set.Iic 0) := by
        simpa [abs_neg] using hIci.comp_neg
      have hunion : IntegrableOn (fun u : ℝ => Real.exp (-|u|)) (Set.Iic 0 ∪ Set.Ici 0) :=
        hIic.union hIci
      rwa [Set.Iic_union_Ici, integrableOn_univ] at hunion
    exact habs.const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hR : R * |u| ≤ max R 0 * |u| :=
    mul_le_mul_of_nonneg_right (le_max_left R 0) (abs_nonneg u)
  have hMprod : 0 ≤ M * (max R 0 + 1) := by positivity
  by_cases hu2 : 2 * M ≤ |u|
  · have hcosh : (c / 2) * Real.exp |u| ≤ c * Real.cosh u := by
      nlinarith [exp_abs_le_two_cosh u]
    have hsq : |u| ^ 2 / 2 ≤ Real.exp |u| := by
      have h1 := half_sq_le_cosh_sub_one |u|
      have h2 := cosh_le_exp_abs |u|
      rw [abs_abs] at h2; linarith
    have hMc : (c / 2) * M = max R 0 + 1 := by dsimp only [M]; field_simp [hc.ne']
    have hmul : M * |u| ≤ |u| ^ 2 / 2 := by nlinarith [abs_nonneg u]
    have hq : (max R 0 + 1) * |u| ≤ c * Real.cosh u :=
      le_trans (by
        calc (max R 0 + 1) * |u| = (c / 2) * (M * |u|) := by rw [← mul_assoc, hMc]
          _ ≤ (c / 2) * (|u| ^ 2 / 2) := mul_le_mul_of_nonneg_left hmul (by positivity)
          _ ≤ (c / 2) * Real.exp |u| := mul_le_mul_of_nonneg_left hsq (by positivity)) hcosh
    linarith
  · rw [not_le] at hu2
    have h1 : (max R 0 + 1) * |u| ≤ 2 * M * (max R 0 + 1) := by
      nlinarith [le_max_right R 0]
    have h2 : 0 ≤ c * Real.cosh u := mul_nonneg hc.le (Real.cosh_pos u).le
    linarith

/-- Uniform `BddAbove` property of `y ↦ y^{1/2} ‖K_μ(2 π y)‖ / ‖K_μ(2 π)‖` on `(0, ∞)`
for every `0 < δ` and every `μ ∈ orderStrip δ`. -/
private lemma besselK_ratio_bddAbove {δ : ℝ} (hδ : 0 < δ) {μ : ℂ} (hμ : μ ∈ orderStrip δ) :
    BddAbove (Set.range fun y : Set.Ioi (0 : ℝ) =>
      (y : ℝ) ^ ((1 : ℝ) / 2) * ‖besselK μ (2 * Real.pi * (y : ℝ))‖ /
        ‖besselK μ (2 * Real.pi)‖) := by
  have hre : |μ.re| ≤ 1 / 2 - δ := abs_le.mpr ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  have hdom : IntegrableOn (fun u : ℝ => Real.exp (-δ * u)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0
  set C : ℝ := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-δ * u)
  refine ⟨C / ‖besselK μ (2 * Real.pi)‖, ?_⟩
  rintro _ ⟨⟨y, hy : 0 < y⟩, rfl⟩
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hy_nn : 0 ≤ y ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hy.le _
  have hpt : ∀ u : ℝ, 0 < u →
      y ^ ((1 : ℝ) / 2) *
          ‖(Real.exp (-(2 * Real.pi * y) * Real.cosh u) : ℂ) * Complex.cosh (μ * (u : ℂ))‖ ≤
        Real.exp (-δ * u) := by
    intro u hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    set t : ℝ := 2 * Real.pi * y * Real.cosh u
    have ht : 0 < t := mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hy) (Real.cosh_pos u)
    have hsqrt_t : t ^ ((1 : ℝ) / 2) ≤ Real.exp t := by
      have hsq : (t ^ ((1 : ℝ) / 2)) ^ 2 ≤ (1 + t) ^ 2 := by
        have h1 : (t ^ ((1 : ℝ) / 2)) ^ 2 = t := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
        rw [h1]; nlinarith
      exact le_trans (le_of_sq_le_sq hsq (by linarith)) (by linarith [Real.add_one_le_exp t])
    have heu : Real.exp (u / 2) ≤ (2 * Real.pi * Real.cosh u) ^ ((1 : ℝ) / 2) := by
      have h2c : Real.exp u ≤ 2 * Real.pi * Real.cosh u := by
        have h1 := exp_abs_le_two_cosh u
        rw [abs_of_pos hu] at h1
        have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_three.le
        nlinarith [Real.cosh_pos u]
      have hsq : (Real.exp (u / 2)) ^ 2 ≤ ((2 * Real.pi * Real.cosh u) ^ ((1 : ℝ) / 2)) ^ 2 := by
        have hA : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
          rw [sq, ← Real.exp_add]; ring_nf
        have hB : ((2 * Real.pi * Real.cosh u) ^ ((1 : ℝ) / 2)) ^ 2 =
            2 * Real.pi * Real.cosh u := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rw [hA, hB]; exact h2c
      exact le_of_sq_le_sq hsq (by positivity)
    have hy_exp : y ^ ((1 : ℝ) / 2) * Real.exp (-t) ≤ Real.exp (-(u / 2)) := by
      have hprod : y ^ ((1 : ℝ) / 2) * Real.exp (u / 2) ≤ Real.exp t := by
        calc y ^ ((1 : ℝ) / 2) * Real.exp (u / 2)
            ≤ y ^ ((1 : ℝ) / 2) * (2 * Real.pi * Real.cosh u) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left heu hy_nn
          _ = t ^ ((1 : ℝ) / 2) := by
              rw [← Real.mul_rpow hy.le (by positivity)]
              congr 1; dsimp only [t]; ring
          _ ≤ Real.exp t := hsqrt_t
      have hm := mul_le_mul_of_nonneg_right hprod
        (mul_nonneg (Real.exp_pos (-t)).le (Real.exp_pos (-(u / 2))).le)
      have hL : y ^ ((1 : ℝ) / 2) * Real.exp (u / 2) *
          (Real.exp (-t) * Real.exp (-(u / 2))) = y ^ ((1 : ℝ) / 2) * Real.exp (-t) := by
        have : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination y ^ ((1 : ℝ) / 2) * Real.exp (-t) * this
      have hR : Real.exp t * (Real.exp (-t) * Real.exp (-(u / 2))) = Real.exp (-(u / 2)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    have hch : ‖Complex.cosh (μ * (u : ℂ))‖ ≤ Real.exp ((1 / 2 - δ) * u) := by
      refine le_trans (norm_cosh_mul_ofReal_le μ u) (Real.exp_le_exp.mpr ?_)
      rw [abs_of_pos hu]; exact mul_le_mul_of_nonneg_right hre hu.le
    rw [show -(2 * Real.pi * y) * Real.cosh u = -t by dsimp only [t]; ring, ← mul_assoc]
    calc y ^ ((1 : ℝ) / 2) * Real.exp (-t) * ‖Complex.cosh (μ * (u : ℂ))‖
        ≤ Real.exp (-(u / 2)) * Real.exp ((1 / 2 - δ) * u) :=
          mul_le_mul hy_exp hch (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-δ * u) := by rw [← Real.exp_add]; congr 1; ring
  have hint_norm : IntegrableOn (fun u : ℝ =>
      ‖(Real.exp (-(2 * Real.pi * y) * Real.cosh u) : ℂ) * Complex.cosh (μ * (u : ℂ))‖)
      (Set.Ioi 0) := by
    refine ((integrable_exp_neg_cosh_add (mul_pos (mul_pos two_pos Real.pi_pos) hy)
      |μ.re|).integrableOn).mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (norm_cosh_mul_ofReal_le μ u) (Real.exp_pos _).le
  calc y ^ ((1 : ℝ) / 2) * ‖besselK μ (2 * Real.pi * y)‖
      ≤ y ^ ((1 : ℝ) / 2) * ∫ u in Set.Ioi (0 : ℝ),
          ‖(Real.exp (-(2 * Real.pi * y) * Real.cosh u) : ℂ) * Complex.cosh (μ * (u : ℂ))‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hy_nn
    _ = ∫ u in Set.Ioi (0 : ℝ), y ^ ((1 : ℝ) / 2) *
          ‖(Real.exp (-(2 * Real.pi * y) * Real.cosh u) : ℂ) * Complex.cosh (μ * (u : ℂ))‖ :=
        (integral_const_mul _ _).symm
    _ ≤ C := setIntegral_mono_on (hint_norm.const_mul _) hdom measurableSet_Ioi fun u hu => hpt u hu

/-- Full-line cosine transform `f(t) = ∫_ℝ exp(-2 π cosh x) cos(t x) dx = 2 K_{i t}(2 π)`. -/
private noncomputable def besselCos (t : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-2 * Real.pi * Real.cosh x) * Real.cos (t * x)

/-- Real cosine integral formula for `K_{i t}(x)` (`x > 0`, `t : ℝ`). -/
private lemma besselK_mul_I (t : ℝ) (x : ℝ) :
    besselK ((t : ℂ) * I) x =
      ((∫ u in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh u) * Real.cos (t * u) : ℝ) : ℂ) := by
  dsimp only [besselK]
  have hcongr : (∫ u in Set.Ioi (0 : ℝ),
      (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh ((t : ℂ) * I * (u : ℂ))) =
      ∫ u in Set.Ioi (0 : ℝ),
        ((Real.exp (-x * Real.cosh u) * Real.cos (t * u) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [show (t : ℂ) * I * (u : ℂ) = ((t * u : ℝ) : ℂ) * I by push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_mul]
  rw [hcongr]; exact integral_ofReal

/-- Relation `K_{i t}(2 π) = (besselCos t / 2 : ℂ)`. -/
private lemma besselK_two_pi_mul_I (t : ℝ) :
    besselK ((t : ℂ) * I) (2 * Real.pi) = ((besselCos t / 2 : ℝ) : ℂ) := by
  rw [besselK_mul_I]
  congr 1
  let g : ℝ → ℝ := fun u => Real.exp (-2 * Real.pi * Real.cosh u) * Real.cos (t * u)
  have hg : Integrable g := by
    have hd : Integrable (fun u : ℝ => Real.exp (-2 * Real.pi * Real.cosh u)) := by
      simpa [neg_mul] using integrable_exp_neg_cosh_add (mul_pos two_pos Real.pi_pos) 0
    refine hd.mono' (by dsimp only [g]; fun_prop) (ae_of_all _ fun u => ?_)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsplit : besselCos t = (∫ u in Set.Iic (0 : ℝ), g u) + ∫ u in Set.Ioi (0 : ℝ), g u := by
    have h := (integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hg).symm
    rwa [Set.compl_Iic] at h
  have hneg : (∫ u in Set.Iic (0 : ℝ), g u) = ∫ u in Set.Ioi (0 : ℝ), g u := by
    have hc : (∫ u in Set.Iic (0 : ℝ), g (-u)) = ∫ u in Set.Ioi (-(0 : ℝ)), g u :=
      integral_comp_neg_Iic (0 : ℝ) g
    rw [neg_zero] at hc; rw [← hc]
    refine setIntegral_congr_fun measurableSet_Iic fun u _ => ?_
    dsimp only [g]; rw [Real.cosh_neg, mul_neg, Real.cos_neg]
  have h2 : (∫ u in Set.Ioi (0 : ℝ),
      Real.exp (-(2 * Real.pi) * Real.cosh u) * Real.cos (t * u)) = ∫ u in Set.Ioi (0 : ℝ), g u :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by dsimp only [g]; ring_nf
  rw [h2, hsplit, hneg]; ring

private lemma besselCos_pos_zero : 0 < besselCos 0 := by
  have hdom : Integrable (fun x : ℝ => Real.exp (-2 * Real.pi * Real.cosh x)) := by
    simpa [neg_mul] using integrable_exp_neg_cosh_add (mul_pos two_pos Real.pi_pos) 0
  have h0 : besselCos 0 = ∫ x : ℝ, Real.exp (-2 * Real.pi * Real.cosh x) := by
    dsimp only [besselCos]; simp
  rw [h0]
  have hsub : (∫ _x in Set.Icc (0 : ℝ) 1, Real.exp (-2 * Real.pi * Real.cosh 1)) ≤
      ∫ x : ℝ, Real.exp (-2 * Real.pi * Real.cosh x) := by
    refine le_trans (setIntegral_mono_on (integrableOn_const (by simp)) hdom.integrableOn
      measurableSet_Icc fun x hx => Real.exp_le_exp.mpr ?_)
      (setIntegral_le_integral hdom (ae_of_all _ fun x => (Real.exp_pos _).le))
    have hch : Real.cosh x ≤ Real.cosh 1 :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hx.1, abs_one]; exact hx.2)
    nlinarith [Real.pi_pos]
  have hpos : 0 < ∫ _x in Set.Icc (0 : ℝ) 1, Real.exp (-2 * Real.pi * Real.cosh 1) := by
    simp [Real.exp_pos]
  linarith

private lemma continuous_besselCos : Continuous besselCos := by
  have hdom : Integrable (fun x : ℝ => Real.exp (-2 * Real.pi * Real.cosh x)) := by
    simpa using integrable_exp_neg_cosh_add (mul_pos two_pos Real.pi_pos) 0
  refine MeasureTheory.continuous_of_dominated
    (fun t => (by fun_prop : AEStronglyMeasurable _ _))
    (fun t => ae_of_all _ fun x => ?_) hdom
    (ae_of_all _ fun x => by fun_prop)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- Contour-shifted real kernel `h_θ(x) = exp(-2 π cosh x cos θ) cos(2 π sinh x sin θ)`. -/
private noncomputable def shiftedKernel (θ x : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * Real.cosh x * Real.cos θ) *
    Real.cos (2 * Real.pi * Real.sinh x * Real.sin θ)

/-- Cauchy horizontal-strip identity `cosh(θ t) f(t) = ∫_ℝ h_θ(x) cos(t x) dx`
for `θ ∈ (0, π / 2)` and `t : ℝ`. -/
private lemma cosh_mul_besselCos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) (t : ℝ) :
    Real.cosh (θ * t) * besselCos t =
      ∫ x : ℝ, shiftedKernel θ x * Real.cos (t * x) := by
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hexp_shift : ∀ s : ℝ, Real.exp (θ * s) * besselCos s =
      ∫ x : ℝ, Real.exp (-2 * Real.pi * Real.cosh x * Real.cos θ) *
        Real.cos (s * x - 2 * Real.pi * Real.sinh x * Real.sin θ) := by
    intro s
    let G : ℂ → ℂ := fun z =>
      Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.cosh z + I * (s : ℂ) * z)
    have hG_diff : Differentiable ℂ G := by
      refine Differentiable.cexp ?_
      exact (differentiable_id.ccosh.const_mul _).add (differentiable_id.const_mul _)
    have hG_eval : ∀ x y : ℝ, G ((x : ℂ) + (y : ℂ) * I) =
        Complex.exp (((-2 * Real.pi * Real.cosh x * Real.cos y - s * y : ℝ) : ℂ) +
          ((s * x - 2 * Real.pi * Real.sinh x * Real.sin y : ℝ) : ℂ) * I) := by
      intro x y
      dsimp only [G]; congr 1
      rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
      push_cast
      linear_combination (s : ℂ) * (y : ℂ) * Complex.I_sq
    have hG_norm : ∀ x y : ℝ, ‖G ((x : ℂ) + (y : ℂ) * I)‖ =
        Real.exp (-2 * Real.pi * Real.cosh x * Real.cos y - s * y) := by
      intro x y
      rw [hG_eval, Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    have hint_bot : Integrable (fun x : ℝ => G (x : ℂ)) := by
      have hd : Integrable (fun x : ℝ => Real.exp (-(2 * Real.pi) * Real.cosh x)) := by
        simpa using integrable_exp_neg_cosh_add (mul_pos two_pos Real.pi_pos) 0
      refine hd.mono' (hG_diff.continuous.comp continuous_ofReal).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      have h0 := hG_norm x 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.cos_zero, mul_one] at h0
      rw [h0]; apply Real.exp_le_exp.mpr; linarith
    have hint_top : Integrable (fun x : ℝ => G ((x : ℂ) + (θ : ℂ) * I)) := by
      have hd0 : Integrable (fun x : ℝ =>
          Real.exp (-(2 * Real.pi * Real.cos θ) * Real.cosh x)) := by
        simpa using integrable_exp_neg_cosh_add (mul_pos (mul_pos two_pos Real.pi_pos) hcosθ) 0
      refine (hd0.const_mul (Real.exp (-s * θ))).mono'
        (hG_diff.continuous.comp (continuous_ofReal.add continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [hG_norm, ← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    have hvert : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..θ, G (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I))
          atTop (𝓝 0) := by
      intro sgn hsgn
      set c : ℝ := 2 * Real.pi * Real.cos θ
      have hc : 0 < c := mul_pos (mul_pos two_pos Real.pi_pos) hcosθ
      refine squeeze_zero_norm'
        (a := fun R : ℝ => θ * Real.exp (|s| * θ - (c / 2) * R)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        have hpt : ∀ y ∈ Set.uIoc (0 : ℝ) θ,
            ‖G (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (|s| * θ - (c / 2) * R) := by
          intro y hy
          rw [Set.uIoc_of_le hθ0.le] at hy
          rw [hG_norm]
          apply Real.exp_le_exp.mpr
          have hcy : Real.cos θ ≤ Real.cos y :=
            Real.cos_le_cos_of_nonneg_of_le_pi hy.1.le (by linarith [Real.pi_pos]) hy.2
          have hch : R ≤ 2 * Real.cosh (sgn * R) := by
            have h1 := exp_abs_le_two_cosh (sgn * R)
            rw [abs_mul, hsgn, one_mul, abs_of_nonneg hR] at h1
            linarith [Real.add_one_le_exp R]
          have hsy : -(s * y) ≤ |s| * θ := by
            have h1 : |s * y| ≤ |s| * θ := by
              rw [abs_mul, abs_of_pos hy.1]
              exact mul_le_mul_of_nonneg_left hy.2 (abs_nonneg s)
            linarith [neg_le_abs (s * y)]
          have hc1 : c * Real.cosh (sgn * R) ≤ 2 * Real.pi * Real.cosh (sgn * R) * Real.cos y := by
            rw [show c * Real.cosh (sgn * R) =
              (2 * Real.pi * Real.cosh (sgn * R)) * Real.cos θ by dsimp only [c]; ring]
            exact mul_le_mul_of_nonneg_left hcy (by positivity)
          have hc2 : (c / 2) * R ≤ c * Real.cosh (sgn * R) := by nlinarith
          linarith
        have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [sub_zero, abs_of_pos hθ0] at hni
        exact le_trans hni (le_of_eq (mul_comm _ _))
      · have hlin : Tendsto (fun R : ℝ => |s| * θ + -(c / 2 * R)) atTop atBot :=
          tendsto_atBot_add_const_left _ (|s| * θ)
            (tendsto_neg_atTop_atBot.comp
              (Filter.Tendsto.const_mul_atTop (show 0 < c / 2 by positivity) tendsto_id))
        have hlin' : Tendsto (fun R : ℝ => |s| * θ - (c / 2) * R) atTop atBot :=
          hlin.congr fun R => by ring
        simpa only [mul_zero, Function.comp_def] using
          (Real.tendsto_exp_atBot.comp hlin').const_mul θ
    have hrect : ∀ R : ℝ,
        (∫ x in (-R)..R, G (x : ℂ)) - (∫ x in (-R)..R, G ((x : ℂ) + (θ : ℂ) * I)) +
          I * (∫ y in (0 : ℝ)..θ, G ((R : ℂ) + (y : ℂ) * I)) -
          I * (∫ y in (0 : ℝ)..θ, G (((-R : ℝ) : ℂ) + (y : ℂ) * I)) = 0 := by
      intro R
      have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
        ((-R : ℝ) + (0 : ℝ) * I) ((R : ℝ) + (θ : ℂ) * I)
        (fun z _ => hG_diff.differentiableAt.differentiableWithinAt)
      simpa [add_comm, add_left_comm, sub_eq_add_neg] using h
    have ht_bot := MeasureTheory.intervalIntegral_tendsto_integral hint_bot
      tendsto_neg_atTop_atBot tendsto_id
    have ht_top := MeasureTheory.intervalIntegral_tendsto_integral hint_top
      tendsto_neg_atTop_atBot tendsto_id
    have ht_R : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..θ, G ((R : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by simpa using hvert 1 (by norm_num)
    have ht_nR : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..θ, G (((-R : ℝ) : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by simpa using hvert (-1) (by norm_num)
    have hlim := ((ht_bot.sub ht_top).add (ht_R.const_mul I)).sub (ht_nR.const_mul I)
    have hzero : (∫ x : ℝ, G (x : ℂ)) - (∫ x : ℝ, G ((x : ℂ) + (θ : ℂ) * I)) = 0 := by
      simpa using tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun R => (hrect R).symm)
    have hint_eq : (∫ x : ℝ, G (x : ℂ)) = ∫ x : ℝ, G ((x : ℂ) + (θ : ℂ) * I) :=
      sub_eq_zero.mp hzero
    have hre_eq : (∫ x : ℝ, (G (x : ℂ)).re) =
        ∫ x : ℝ, (G ((x : ℂ) + (θ : ℂ) * I)).re := by
      have h1 : (∫ x : ℝ, (G (x : ℂ)).re) = (∫ x : ℝ, G (x : ℂ)).re :=
        Complex.reCLM.integral_comp_comm hint_bot
      have h2 : (∫ x : ℝ, (G ((x : ℂ) + (θ : ℂ) * I)).re) =
          (∫ x : ℝ, G ((x : ℂ) + (θ : ℂ) * I)).re :=
        Complex.reCLM.integral_comp_comm hint_top
      rw [h1, h2, hint_eq]
    have hre_bot : (∫ x : ℝ, (G (x : ℂ)).re) = besselCos s := by
      dsimp only [besselCos]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      have h0 := hG_eval x 0
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h0
      rw [h0, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Real.cos_zero, Real.sin_zero]
      ring_nf
    have hre_top : (∫ x : ℝ, (G ((x : ℂ) + (θ : ℂ) * I)).re) =
        Real.exp (-θ * s) * ∫ x : ℝ, Real.exp (-2 * Real.pi * Real.cosh x * Real.cos θ) *
          Real.cos (s * x - 2 * Real.pi * Real.sinh x * Real.sin θ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [hG_eval x θ, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hre_bot, hre_top] at hre_eq
    rw [hre_eq, ← mul_assoc, ← Real.exp_add, show θ * s + -θ * s = 0 by ring,
      Real.exp_zero, one_mul]
  have heven : besselCos (-t) = besselCos t := by
    dsimp only [besselCos]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; congr 1; rw [neg_mul, Real.cos_neg]
  have hp := hexp_shift t
  have hm := hexp_shift (-t)
  rw [mul_neg, heven] at hm
  have hint_k : ∀ s : ℝ, Integrable (fun x : ℝ =>
      Real.exp (-2 * Real.pi * Real.cosh x * Real.cos θ) *
        Real.cos (s * x - 2 * Real.pi * Real.sinh x * Real.sin θ)) := by
    intro s
    have hd : Integrable (fun x : ℝ =>
        Real.exp (-(2 * Real.pi * Real.cos θ) * Real.cosh x)) := by
      simpa using integrable_exp_neg_cosh_add (mul_pos (mul_pos two_pos Real.pi_pos) hcosθ) 0
    refine hd.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      show -2 * Real.pi * Real.cosh x * Real.cos θ =
        -(2 * Real.pi * Real.cos θ) * Real.cosh x by ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsum : (Real.exp (θ * t) + Real.exp (-(θ * t))) / 2 * besselCos t =
      (1 / 2 : ℝ) * ((∫ x : ℝ, Real.exp (-2 * Real.pi * Real.cosh x * Real.cos θ) *
          Real.cos (t * x - 2 * Real.pi * Real.sinh x * Real.sin θ)) +
        ∫ x : ℝ, Real.exp (-2 * Real.pi * Real.cosh x * Real.cos θ) *
          Real.cos (-t * x - 2 * Real.pi * Real.sinh x * Real.sin θ)) := by
    linarith
  rw [Real.cosh_eq, hsum, ← integral_add (hint_k t) (hint_k (-t)), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [shiftedKernel]
  have htrig : (Real.cos (t * x - 2 * Real.pi * Real.sinh x * Real.sin θ) +
      Real.cos (-t * x - 2 * Real.pi * Real.sinh x * Real.sin θ)) / 2 =
      Real.cos (2 * Real.pi * Real.sinh x * Real.sin θ) * Real.cos (t * x) := by
    rw [show -t * x - 2 * Real.pi * Real.sinh x * Real.sin θ =
      -(t * x + 2 * Real.pi * Real.sinh x * Real.sin θ) by ring,
      Real.cos_neg, Real.cos_sub, Real.cos_add]
    ring
  linear_combination Real.exp (-2 * Real.pi * Real.cosh x * Real.cos θ) * htrig

/-- Gaussian cosine integral: for `a > 0` and `w : ℝ`,
`∫ t : ℝ, exp(-a * t²) cos(w * t) dt = √(π / a) * exp(-w² / (4 a))`. -/
private lemma integral_gaussian_cos {a : ℝ} (ha : 0 < a) (w : ℝ) :
    (∫ t : ℝ, Real.exp (-a * t ^ 2) * Real.cos (w * t)) =
      Real.sqrt (Real.pi / a) * Real.exp (-(w ^ 2) / (4 * a)) := by
  have hneg : (-(a : ℂ)).re < 0 := by simp [ha]
  have hF := integral_cexp_quadratic hneg ((w : ℂ) * I) 0
  have hint : Integrable (fun t : ℝ =>
      Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + (w : ℂ) * I * (t : ℂ) + 0)) := by
    refine (integrable_exp_neg_mul_sq ha).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr; simp [← Complex.ofReal_pow]
  have hre : (∫ t : ℝ,
      (Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + (w : ℂ) * I * (t : ℂ) + 0)).re) =
      (((Real.pi : ℂ) / - -(a : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (0 - ((w : ℂ) * I) ^ 2 / (4 * -(a : ℂ)))).re :=
    (Complex.reCLM.integral_comp_comm hint).trans (congrArg Complex.re hF)
  have hL : (∫ t : ℝ,
      (Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + (w : ℂ) * I * (t : ℂ) + 0)).re) =
      ∫ t : ℝ, Real.exp (-a * t ^ 2) * Real.cos (w * t) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [add_zero, show (w : ℂ) * I * (t : ℂ) = ((w * t : ℝ) : ℂ) * I by push_cast; ring,
      show -(a : ℂ) * (t : ℂ) ^ 2 = ((-a * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  have hpa : 0 ≤ Real.pi / a := div_nonneg Real.pi_pos.le ha.le
  have hcpow : ((Real.pi : ℂ) / - -(a : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    rw [neg_neg, ← Complex.ofReal_div,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hpa, Real.sqrt_eq_rpow]
  have hexp : Complex.exp (0 - ((w : ℂ) * I) ^ 2 / (4 * -(a : ℂ))) =
      ((Real.exp (-(w ^ 2) / (4 * a)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  have hR : (((Real.pi : ℂ) / - -(a : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (0 - ((w : ℂ) * I) ^ 2 / (4 * -(a : ℂ)))).re =
      Real.sqrt (Real.pi / a) * Real.exp (-(w ^ 2) / (4 * a)) := by
    rw [hcpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hL, hre]; exact hR

/-- Three-term linearity helper `∫ (f + (g + h)/2) = ∫ f + (∫ g + ∫ h)/2`. -/
private lemma integral_lin3 {f g h : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ x : ℝ, f x + (1 / 2 : ℝ) * (g x + h x)) =
      (∫ x : ℝ, f x) + (1 / 2 : ℝ) * ((∫ x : ℝ, g x) + ∫ x : ℝ, h x) := by
  have h1 : (∫ x : ℝ, f x + (1 / 2 : ℝ) * (g x + h x)) =
      (∫ x : ℝ, f x) + ∫ x : ℝ, (1 / 2 : ℝ) * (g x + h x) :=
    integral_add hf ((hg.add hh).const_mul (1 / 2 : ℝ))
  have h2 : (∫ x : ℝ, (1 / 2 : ℝ) * (g x + h x)) = (1 / 2 : ℝ) * ∫ x : ℝ, g x + h x :=
    integral_const_mul (1 / 2 : ℝ) (fun x => g x + h x)
  rw [h1, h2, integral_add hg hh]

/-- Gaussian-smoothed limit for `shiftedKernel θ`:
as `n → ∞` (with `ε_n = 1 / (n + 1)`), pairing `∫_ℝ h_θ(x) cos(t x) dx` against
`(2 π)⁻¹ exp(-(ε_n / 2) t²) (1 + cos(u₀ t))` converges to `h_θ(0) + h_θ(u₀)`. -/
private lemma tendsto_gaussian_pairing {θ : ℝ} (hcosθ : 0 < Real.cos θ) (u₀ : ℝ) :
    Tendsto (fun n : ℕ =>
      ∫ t : ℝ, ((2 * Real.pi)⁻¹ *
          Real.exp (-((1 / ((n + 1 : ℕ) : ℝ)) / 2) * t ^ 2) * (1 + Real.cos (u₀ * t))) *
        (∫ x : ℝ, shiftedKernel θ x * Real.cos (t * x)))
      atTop (𝓝 (shiftedKernel θ 0 + shiftedKernel θ u₀)) := by
  have hk_bound : ∀ x : ℝ, |shiftedKernel θ x| ≤
      Real.exp (-(2 * Real.pi * Real.cos θ) * Real.cosh x) := by
    intro x
    dsimp only [shiftedKernel]
    rw [abs_mul, abs_of_pos (Real.exp_pos _),
      show -2 * Real.pi * Real.cosh x * Real.cos θ =
        -(2 * Real.pi * Real.cos θ) * Real.cosh x by ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hk_le_one : ∀ x : ℝ, |shiftedKernel θ x| ≤ 1 := fun x =>
    le_trans (hk_bound x) (Real.exp_le_one_iff.mpr
      (by
        have : 0 ≤ 2 * Real.pi * Real.cos θ * Real.cosh x := by positivity
        linarith))
  have hk_int : Integrable (fun x : ℝ =>
      Real.exp (-(2 * Real.pi * Real.cos θ) * Real.cosh x)) := by
    simpa using integrable_exp_neg_cosh_add (mul_pos (mul_pos two_pos Real.pi_pos) hcosθ) 0
  have hk_even : shiftedKernel θ (-u₀) = shiftedKernel θ u₀ := by
    dsimp only [shiftedKernel]
    rw [Real.cosh_neg, Real.sinh_neg,
      show 2 * Real.pi * -Real.sinh u₀ * Real.sin θ =
        -(2 * Real.pi * Real.sinh u₀ * Real.sin θ) by ring, Real.cos_neg]
  have hk_cont : Continuous (shiftedKernel θ) := by unfold shiftedKernel; fun_prop
  have hscale : ∀ (s : ℝ) (hs : 0 < s) (c : ℝ),
      s⁻¹ * (∫ x : ℝ, shiftedKernel θ x * Real.exp (-((x - c) ^ 2) / (2 * s ^ 2))) =
        ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2) * shiftedKernel θ (s * v + c) := by
    intro s hs c
    have h1 := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun x : ℝ => shiftedKernel θ x * Real.exp (-((x - c) ^ 2) / (2 * s ^ 2))) c
    simp only [add_sub_cancel_right] at h1
    rw [← h1]
    have h2 := Measure.integral_comp_mul_left
      (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2) * shiftedKernel θ (s * v + c)) s⁻¹
    rw [inv_inv, abs_of_pos hs, smul_eq_mul] at h2
    have h2' : (∫ x : ℝ, shiftedKernel θ (x + c) * Real.exp (-(x ^ 2) / (2 * s ^ 2))) =
        s * ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2) * shiftedKernel θ (s * v + c) := by
      rw [← h2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [mul_inv_cancel_left₀ hs.ne' x, mul_comm]; congr 2
      rw [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]; ring
    rw [h2', inv_mul_cancel_left₀ hs.ne']
  have heval : ∀ n : ℕ,
      (∫ t : ℝ, ((2 * Real.pi)⁻¹ *
          Real.exp (-((1 / ((n + 1 : ℕ) : ℝ)) / 2) * t ^ 2) * (1 + Real.cos (u₀ * t))) *
        (∫ x : ℝ, shiftedKernel θ x * Real.cos (t * x))) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2) *
        (shiftedKernel θ (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + 0) +
          (shiftedKernel θ (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + (-u₀)) +
            shiftedKernel θ (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + u₀)) / 2) := by
    intro n
    set ε : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    set s : ℝ := Real.sqrt ε
    have hs : 0 < s := Real.sqrt_pos.mpr hε
    have hs2 : s ^ 2 = ε := Real.sq_sqrt hε.le
    let wt : ℝ → ℝ := fun t =>
      (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * (1 + Real.cos (u₀ * t))
    have hwt_int : Integrable wt := by
      refine ((integrable_exp_neg_mul_sq (half_pos hε)).const_mul
        (2 * (2 * Real.pi)⁻¹)).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
      dsimp only [wt]
      have h1 : 0 ≤ 1 + Real.cos (u₀ * t) := by linarith [Real.neg_one_le_cos (u₀ * t)]
      have h2 : 1 + Real.cos (u₀ * t) ≤ 2 := by linarith [Real.cos_le_one (u₀ * t)]
      rw [Real.norm_of_nonneg (by positivity)]
      calc (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * (1 + Real.cos (u₀ * t))
          ≤ (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) := by ring
    have hprod_int : Integrable (Function.uncurry fun t x : ℝ =>
        wt t * (shiftedKernel θ x * Real.cos (t * x))) := by
      refine (hwt_int.norm.mul_prod hk_int).mono'
        (by
          change AEStronglyMeasurable
            (fun p : ℝ × ℝ => wt p.1 * (shiftedKernel θ p.2 * Real.cos (p.1 * p.2))) _
          fun_prop)
        (ae_of_all _ fun ⟨t, x⟩ => ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, Real.norm_eq_abs (shiftedKernel θ x * _), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (hk_bound x))
        (norm_nonneg _)
    have hswap : (∫ t : ℝ, wt t * ∫ x : ℝ, shiftedKernel θ x * Real.cos (t * x)) =
        ∫ x : ℝ, shiftedKernel θ x * ∫ t : ℝ, wt t * Real.cos (t * x) := by
      calc (∫ t : ℝ, wt t * ∫ x : ℝ, shiftedKernel θ x * Real.cos (t * x))
          = ∫ t : ℝ, ∫ x : ℝ, wt t * (shiftedKernel θ x * Real.cos (t * x)) :=
            integral_congr_ae (ae_of_all _ fun t => (integral_const_mul _ _).symm)
        _ = ∫ x : ℝ, ∫ t : ℝ, wt t * (shiftedKernel θ x * Real.cos (t * x)) :=
            integral_integral_swap hprod_int
        _ = ∫ x : ℝ, shiftedKernel θ x * ∫ t : ℝ, wt t * Real.cos (t * x) :=
            integral_congr_ae (ae_of_all _ fun x => by
              dsimp only; rw [← integral_const_mul]
              exact integral_congr_ae (ae_of_all _ fun t => by ring))
    have hinner : ∀ x : ℝ, (∫ t : ℝ, wt t * Real.cos (t * x)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * s⁻¹ *
          (Real.exp (-((x - 0) ^ 2) / (2 * s ^ 2)) +
            (Real.exp (-((x - -u₀) ^ 2) / (2 * s ^ 2)) +
              Real.exp (-((x - u₀) ^ 2) / (2 * s ^ 2))) / 2) := by
      intro x
      have hg : ∀ w : ℝ,
          Integrable (fun t : ℝ => Real.exp (-(ε / 2) * t ^ 2) * Real.cos (w * t)) :=
        fun w => (integrable_exp_neg_mul_sq (half_pos hε)).mono' (by fun_prop)
          (ae_of_all _ fun t => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
      have hexpand : (fun t : ℝ => wt t * Real.cos (t * x)) = fun t : ℝ =>
          (2 * Real.pi)⁻¹ *
            ((Real.exp (-(ε / 2) * t ^ 2) * Real.cos (x * t)) +
              (1 / 2 : ℝ) * ((Real.exp (-(ε / 2) * t ^ 2) * Real.cos ((x + u₀) * t)) +
                (Real.exp (-(ε / 2) * t ^ 2) * Real.cos ((x - u₀) * t)))) := by
        ext t; dsimp only [wt]
        have htr : (1 + Real.cos (u₀ * t)) * Real.cos (t * x) =
            Real.cos (x * t) +
              (1 / 2 : ℝ) * (Real.cos ((x + u₀) * t) + Real.cos ((x - u₀) * t)) := by
          rw [show t * x = x * t by ring, show (x + u₀) * t = x * t + u₀ * t by ring,
            show (x - u₀) * t = x * t - u₀ * t by ring, Real.cos_add, Real.cos_sub]
          ring
        linear_combination (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * htr
      have hsplit_g : (∫ t : ℝ, (Real.exp (-(ε / 2) * t ^ 2) * Real.cos (x * t)) +
            (1 / 2 : ℝ) * ((Real.exp (-(ε / 2) * t ^ 2) * Real.cos ((x + u₀) * t)) +
              (Real.exp (-(ε / 2) * t ^ 2) * Real.cos ((x - u₀) * t)))) =
          (∫ t : ℝ, Real.exp (-(ε / 2) * t ^ 2) * Real.cos (x * t)) +
            (1 / 2 : ℝ) * ((∫ t : ℝ, Real.exp (-(ε / 2) * t ^ 2) * Real.cos ((x + u₀) * t)) +
              ∫ t : ℝ, Real.exp (-(ε / 2) * t ^ 2) * Real.cos ((x - u₀) * t)) := by
        exact integral_lin3 (hg x) (hg (x + u₀)) (hg (x - u₀))
      rw [hexpand, integral_const_mul, hsplit_g,
        integral_gaussian_cos (half_pos hε) x,
        integral_gaussian_cos (half_pos hε) (x + u₀),
        integral_gaussian_cos (half_pos hε) (x - u₀)]
      have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      have hcoeff : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / (ε / 2)) =
          (Real.sqrt (2 * Real.pi))⁻¹ * s⁻¹ := by
        rw [show Real.pi / (ε / 2) = (2 * Real.pi) / ε by ring, Real.sqrt_div h2pi.le]
        have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
          Real.mul_self_sqrt h2pi.le
        dsimp only [s]
        field_simp [h2pi.ne', (Real.sqrt_pos.mpr h2pi).ne', hs.ne']
        linarith
      rw [show 4 * (ε / 2) = 2 * s ^ 2 by rw [hs2]; ring,
        show x - 0 = x by ring, show x - -u₀ = x + u₀ by ring]
      linear_combination (Real.exp (-(x ^ 2) / (2 * s ^ 2)) +
        (Real.exp (-((x + u₀) ^ 2) / (2 * s ^ 2)) +
          Real.exp (-((x - u₀) ^ 2) / (2 * s ^ 2))) / 2) * hcoeff
    have hkx : ∀ c : ℝ,
        Integrable (fun x : ℝ => shiftedKernel θ x * Real.exp (-((x - c) ^ 2) / (2 * s ^ 2))) :=
      fun c => hk_int.mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) (hk_bound x)
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hkv : ∀ c : ℝ, Integrable (fun v : ℝ =>
        Real.exp (-(1 / 2 : ℝ) * v ^ 2) * shiftedKernel θ (s * v + c)) :=
      fun c => (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mono'
        (by fun_prop) (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (hk_le_one _))
    rw [hswap]
    have hpull : (∫ x : ℝ, shiftedKernel θ x * ∫ t : ℝ, wt t * Real.cos (t * x)) =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (s⁻¹ * (∫ x : ℝ, shiftedKernel θ x * Real.exp (-((x - 0) ^ 2) / (2 * s ^ 2))) +
            ((s⁻¹ * ∫ x : ℝ, shiftedKernel θ x * Real.exp (-((x - -u₀) ^ 2) / (2 * s ^ 2))) +
              (s⁻¹ * ∫ x : ℝ, shiftedKernel θ x * Real.exp (-((x - u₀) ^ 2) / (2 * s ^ 2)))) /
              2) := by
      have hfn : (fun x : ℝ => shiftedKernel θ x * ∫ t : ℝ, wt t * Real.cos (t * x)) =
          fun x : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ * s⁻¹) *
            (shiftedKernel θ x * Real.exp (-((x - 0) ^ 2) / (2 * s ^ 2)) +
              (1 / 2 : ℝ) * (shiftedKernel θ x * Real.exp (-((x - -u₀) ^ 2) / (2 * s ^ 2)) +
                shiftedKernel θ x * Real.exp (-((x - u₀) ^ 2) / (2 * s ^ 2)))) := by
        ext x; rw [hinner x]; ring
      have hsplit_k : (∫ x : ℝ, shiftedKernel θ x * Real.exp (-((x - 0) ^ 2) / (2 * s ^ 2)) +
            (1 / 2 : ℝ) * (shiftedKernel θ x * Real.exp (-((x - -u₀) ^ 2) / (2 * s ^ 2)) +
              shiftedKernel θ x * Real.exp (-((x - u₀) ^ 2) / (2 * s ^ 2)))) =
          (∫ x : ℝ, shiftedKernel θ x * Real.exp (-((x - 0) ^ 2) / (2 * s ^ 2))) +
            (1 / 2 : ℝ) *
              ((∫ x : ℝ, shiftedKernel θ x * Real.exp (-((x - -u₀) ^ 2) / (2 * s ^ 2))) +
                ∫ x : ℝ, shiftedKernel θ x * Real.exp (-((x - u₀) ^ 2) / (2 * s ^ 2))) := by
        exact integral_lin3 (hkx 0) (hkx (-u₀)) (hkx u₀)
      rw [hfn, integral_const_mul, hsplit_k]
      ring
    rw [hpull, hscale s hs 0, hscale s hs (-u₀), hscale s hs u₀]
    congr 1
    have hsum_v : (∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2) *
          (shiftedKernel θ (s * v + 0) +
            (shiftedKernel θ (s * v + -u₀) + shiftedKernel θ (s * v + u₀)) / 2)) =
        (∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2) * shiftedKernel θ (s * v + 0)) +
          (1 / 2 : ℝ) *
            ((∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2) * shiftedKernel θ (s * v + -u₀)) +
              ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2) * shiftedKernel θ (s * v + u₀)) := by
      have hfg : (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2) *
            (shiftedKernel θ (s * v + 0) +
              (shiftedKernel θ (s * v + -u₀) + shiftedKernel θ (s * v + u₀)) / 2)) =
          fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2) * shiftedKernel θ (s * v + 0) +
            (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) * v ^ 2) * shiftedKernel θ (s * v + -u₀) +
              Real.exp (-(1 / 2 : ℝ) * v ^ 2) * shiftedKernel θ (s * v + u₀)) := by
        ext v; ring
      rw [hfg]; exact integral_lin3 (hkv 0) (hkv (-u₀)) (hkv u₀)
    rw [hsum_v]; ring
  have hg_int : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hs_tend : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by push_cast; rfl)
  have hdct : Tendsto (fun n : ℕ =>
      ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2) *
        (shiftedKernel θ (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + 0) +
          (shiftedKernel θ (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + (-u₀)) +
            shiftedKernel θ (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + u₀)) / 2))
      atTop (𝓝 (∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2) *
        (shiftedKernel θ 0 + shiftedKernel θ u₀))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun v => 2 * Real.exp (-(1 / 2 : ℝ) * v ^ 2))
      (fun n => by fun_prop) (hg_int.const_mul 2)
      (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := hk_le_one (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + 0)
      have h2 := hk_le_one (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + (-u₀))
      have h3 := hk_le_one (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + u₀)
      have hsum : |shiftedKernel θ (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + 0) +
          (shiftedKernel θ (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + (-u₀)) +
            shiftedKernel θ (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + u₀)) / 2| ≤ 2 := by
        rw [abs_le]; constructor <;>
          linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h2).2,
            (abs_le.mp h3).1, (abs_le.mp h3).2]
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * v ^ 2)]
    · have hc : ∀ c : ℝ, Tendsto (fun n : ℕ =>
          shiftedKernel θ (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) * v + c))
          atTop (𝓝 (shiftedKernel θ c)) := fun c => by
        refine (hk_cont.tendsto c).comp ?_
        simpa using (hs_tend.mul_const v).add tendsto_const_nhds
      have hcomb := (hc 0).add (((hc (-u₀)).add (hc u₀)).div_const 2)
      rw [hk_even, show (shiftedKernel θ u₀ + shiftedKernel θ u₀) / 2 = shiftedKernel θ u₀ by ring]
        at hcomb
      exact hcomb.const_mul _
  have hlim_val : (Real.sqrt (2 * Real.pi))⁻¹ *
      (∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2) * (shiftedKernel θ 0 + shiftedKernel θ u₀)) =
      shiftedKernel θ 0 + shiftedKernel θ u₀ := by
    rw [integral_mul_const, integral_gaussian (1 / 2 : ℝ),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne', one_mul]
  rw [← hlim_val]
  exact (hdct.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr fun n => (heval n).symm

/-- Existence of a real zero `t_*` of `K_{i t}(2 π)`, proved without numerical quadrature
by comparing the Gaussian-smoothed Cauchy strip identity at `θ = 0` and `θ = π/2 - 10⁻⁵`. -/
private lemma exists_imag_zero : ∃ t₀ : ℝ, besselK ((t₀ : ℂ) * I) (2 * Real.pi) = 0 := by
  have hneg : ∃ t₁ : ℝ, besselCos t₁ < 0 := by
    by_contra hall
    have hnn : ∀ t : ℝ, 0 ≤ besselCos t := fun t => not_lt.mp (fun h => hall ⟨t, h⟩)
    set η : ℝ := (1 : ℝ) / 100000
    have hη_pos : 0 < η := by dsimp only [η]; norm_num
    set θ : ℝ := Real.pi / 2 - η
    have hθ0 : 0 < θ := by dsimp only [θ, η]; linarith [Real.pi_gt_three]
    have hθ1 : θ < Real.pi / 2 := by dsimp only [θ]; linarith
    have hcosθ_eq : Real.cos θ = Real.sin η := by dsimp only [θ]; exact Real.cos_pi_div_two_sub η
    have hsinθ_eq : Real.sin θ = Real.cos η := by dsimp only [θ]; exact Real.sin_pi_div_two_sub η
    have hcosθ_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
    have hcosθ_le : Real.cos θ ≤ η := by rw [hcosθ_eq]; exact Real.sin_le hη_pos.le
    have hsinθ_ge : (1 / 2 : ℝ) ≤ Real.sin θ := by
      rw [hsinθ_eq]
      have h1 : η ≤ Real.pi / 3 := by dsimp only [η]; linarith [Real.pi_gt_three]
      have h2 := Real.cos_le_cos_of_nonneg_of_le_pi hη_pos.le (by linarith [Real.pi_pos]) h1
      rwa [Real.cos_pi_div_three] at h2
    have hsinθ_pos : 0 < Real.sin θ := by linarith
    set a : ℝ := 1 / (2 * Real.sin θ)
    have ha_le : a ≤ 1 := by
      dsimp only [a]; rw [div_le_one (by positivity)]; linarith
    set u₀ : ℝ := Real.arsinh a
    have hsinh_u : Real.sinh u₀ = a := Real.sinh_arsinh a
    have hcosh_u : Real.cosh u₀ ≤ 2 := by
      rw [Real.cosh_arsinh]
      have ha0 : 0 ≤ a := by dsimp only [a]; positivity
      calc Real.sqrt (1 + a ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 := by norm_num
    have hcos0 : 0 < Real.cos (0 : ℝ) := by simp
    have ht0 := tendsto_gaussian_pairing hcos0 u₀
    have htθ := tendsto_gaussian_pairing hcosθ_pos u₀
    have hstep : ∀ n : ℕ,
        (∫ t : ℝ, ((2 * Real.pi)⁻¹ *
            Real.exp (-((1 / ((n + 1 : ℕ) : ℝ)) / 2) * t ^ 2) * (1 + Real.cos (u₀ * t))) *
          (∫ x : ℝ, shiftedKernel 0 x * Real.cos (t * x))) ≤
        (∫ t : ℝ, ((2 * Real.pi)⁻¹ *
            Real.exp (-((1 / ((n + 1 : ℕ) : ℝ)) / 2) * t ^ 2) * (1 + Real.cos (u₀ * t))) *
          (∫ x : ℝ, shiftedKernel θ x * Real.cos (t * x))) := by
      intro n
      set ε : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
      have hε : 0 < ε := by dsimp only [ε]; positivity
      have hf0 : ∀ t : ℝ, (∫ x : ℝ, shiftedKernel 0 x * Real.cos (t * x)) = besselCos t := by
        intro t; dsimp only [shiftedKernel, besselCos]
        simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero]
      have hfθ : ∀ t : ℝ, (∫ x : ℝ, shiftedKernel θ x * Real.cos (t * x)) =
          Real.cosh (θ * t) * besselCos t :=
        fun t => (cosh_mul_besselCos hθ0 hθ1 t).symm
      simp_rw [hf0, hfθ]
      have hfb : ∀ t : ℝ, |besselCos t| ≤ besselCos 0 := fun t => by
        have hd : Integrable (fun x : ℝ => Real.exp (-2 * Real.pi * Real.cosh x)) := by
          simpa [neg_mul] using integrable_exp_neg_cosh_add (mul_pos two_pos Real.pi_pos) 0
        calc |besselCos t| = ‖besselCos t‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x : ℝ, ‖Real.exp (-2 * Real.pi * Real.cosh x) * Real.cos (t * x)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x : ℝ, Real.exp (-2 * Real.pi * Real.cosh x) :=
              integral_mono (hd.mono' (by fun_prop) (ae_of_all _ fun x => by
                rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul,
                  abs_of_pos (Real.exp_pos _)]
                exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))) hd
                (fun x => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
          _ = besselCos 0 := by dsimp only [besselCos]; simp
      have hI1 : Integrable (fun t : ℝ =>
          ((2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * (1 + Real.cos (u₀ * t))) *
            besselCos t) := by
        refine ((integrable_exp_neg_mul_sq (half_pos hε)).const_mul
          (2 * (2 * Real.pi)⁻¹ * besselCos 0)).mono'
          ((by fun_prop : Continuous _).mul continuous_besselCos).aestronglyMeasurable
          (ae_of_all _ fun t => ?_)
        have h1 : 0 ≤ 1 + Real.cos (u₀ * t) := by linarith [Real.neg_one_le_cos (u₀ * t)]
        have h2 : 1 + Real.cos (u₀ * t) ≤ 2 := by linarith [Real.cos_le_one (u₀ * t)]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        calc (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * (1 + Real.cos (u₀ * t)) *
              |besselCos t|
            ≤ (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * 2 * besselCos 0 := by
              have hle1 : (1 + Real.cos (u₀ * t)) * |besselCos t| ≤ 2 * besselCos 0 :=
                mul_le_mul h2 (hfb t) (abs_nonneg _) two_pos.le
              have hp : 0 ≤ (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) := by positivity
              calc (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * (1 + Real.cos (u₀ * t)) *
                    |besselCos t|
                  = (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) *
                      ((1 + Real.cos (u₀ * t)) * |besselCos t|) := by ring
                _ ≤ (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * (2 * besselCos 0) :=
                    mul_le_mul_of_nonneg_left hle1 hp
                _ = _ := by ring
          _ = 2 * (2 * Real.pi)⁻¹ * besselCos 0 * Real.exp (-(ε / 2) * t ^ 2) := by ring
      have hI2 : Integrable (fun t : ℝ =>
          ((2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * (1 + Real.cos (u₀ * t))) *
            (Real.cosh (θ * t) * besselCos t)) := by
        have hkb : ∀ t : ℝ, Real.cosh (θ * t) * |besselCos t| ≤
            ∫ x : ℝ, Real.exp (-(2 * Real.pi * Real.cos θ) * Real.cosh x) := by
          intro t
          rw [abs_of_nonneg (hnn t), cosh_mul_besselCos hθ0 hθ1 t]
          have hd : Integrable (fun x : ℝ =>
              Real.exp (-(2 * Real.pi * Real.cos θ) * Real.cosh x)) := by
            simpa using
              integrable_exp_neg_cosh_add (mul_pos (mul_pos two_pos Real.pi_pos) hcosθ_pos) 0
          refine le_trans (Real.le_norm_self _) (le_trans (norm_integral_le_integral_norm _) ?_)
          refine integral_mono (hd.mono' (by unfold shiftedKernel; fun_prop)
            (ae_of_all _ fun x => ?_)) hd fun x => ?_
          · rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul]
            refine le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) ?_
            dsimp only [shiftedKernel]
            rw [abs_mul, abs_of_pos (Real.exp_pos _),
              show -2 * Real.pi * Real.cosh x * Real.cos θ =
                -(2 * Real.pi * Real.cos θ) * Real.cosh x by ring]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
          · rw [Real.norm_eq_abs, abs_mul]
            refine le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) ?_
            dsimp only [shiftedKernel]
            rw [abs_mul, abs_of_pos (Real.exp_pos _),
              show -2 * Real.pi * Real.cosh x * Real.cos θ =
                -(2 * Real.pi * Real.cos θ) * Real.cosh x by ring]
            exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
        set B : ℝ := ∫ x : ℝ, Real.exp (-(2 * Real.pi * Real.cos θ) * Real.cosh x)
        have hB : 0 ≤ B := integral_nonneg fun _ => (Real.exp_pos _).le
        refine ((integrable_exp_neg_mul_sq (half_pos hε)).const_mul
          (2 * (2 * Real.pi)⁻¹ * B)).mono'
          ((by fun_prop : Continuous _).mul
            ((by fun_prop : Continuous _).mul continuous_besselCos)).aestronglyMeasurable
          (ae_of_all _ fun t => ?_)
        have h1 : 0 ≤ 1 + Real.cos (u₀ * t) := by linarith [Real.neg_one_le_cos (u₀ * t)]
        have h2 : 1 + Real.cos (u₀ * t) ≤ 2 := by linarith [Real.cos_le_one (u₀ * t)]
        rw [Real.norm_eq_abs, abs_mul, abs_mul (Real.cosh _),
          abs_of_nonneg (by positivity), abs_of_pos (Real.cosh_pos _)]
        have hle1 : (1 + Real.cos (u₀ * t)) * (Real.cosh (θ * t) * |besselCos t|) ≤ 2 * B :=
          mul_le_mul h2 (hkb t) (by positivity) two_pos.le
        have hp : 0 ≤ (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) := by positivity
        calc (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * (1 + Real.cos (u₀ * t)) *
              (Real.cosh (θ * t) * |besselCos t|)
            = (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) *
                ((1 + Real.cos (u₀ * t)) * (Real.cosh (θ * t) * |besselCos t|)) := by ring
          _ ≤ (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * (2 * B) :=
              mul_le_mul_of_nonneg_left hle1 hp
          _ = 2 * (2 * Real.pi)⁻¹ * B * Real.exp (-(ε / 2) * t ^ 2) := by ring
      refine integral_mono hI1 hI2 fun t => ?_
      have hw : 0 ≤ (2 * Real.pi)⁻¹ * Real.exp (-(ε / 2) * t ^ 2) * (1 + Real.cos (u₀ * t)) := by
        have : 0 ≤ 1 + Real.cos (u₀ * t) := by linarith [Real.neg_one_le_cos (u₀ * t)]
        positivity
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (hnn t) (Real.one_le_cosh (θ * t))) hw
    have hineq : shiftedKernel 0 0 + shiftedKernel 0 u₀ ≤
        shiftedKernel θ 0 + shiftedKernel θ u₀ :=
      le_of_tendsto_of_tendsto ht0 htθ (Eventually.of_forall hstep)
    have harg : 2 * Real.pi * Real.sinh u₀ * Real.sin θ = Real.pi := by
      rw [hsinh_u]; dsimp only [a]; field_simp [hsinθ_pos.ne']
    have hrhs : shiftedKernel θ 0 + shiftedKernel θ u₀ < 1 / 10000 := by
      dsimp only [shiftedKernel]
      rw [Real.cosh_zero, Real.sinh_zero, harg, Real.cos_pi]
      simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, mul_neg_one]
      set A : ℝ := 2 * Real.pi * Real.cos θ
      set B : ℝ := 2 * Real.pi * Real.cosh u₀ * Real.cos θ
      have hA0 : 0 ≤ A := by positivity
      have hAB : A ≤ B := by
        dsimp only [A, B]
        nlinarith [Real.one_le_cosh u₀, Real.pi_pos]
      have hdiff : Real.exp (-A) - Real.exp (-B) ≤ B - A := by
        have h1 : 1 - Real.exp (A - B) ≤ B - A := by linarith [Real.add_one_le_exp (A - B)]
        have h2 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h3 : 0 ≤ 1 - Real.exp (A - B) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        have heq : Real.exp (-A) - Real.exp (-B) = Real.exp (-A) * (1 - Real.exp (A - B)) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        rw [heq]
        exact le_trans (mul_le_of_le_one_left h3 h2) h1
      have hBA : B - A ≤ 8 * η := by
        have : B - A = 2 * Real.pi * (Real.cosh u₀ - 1) * Real.cos θ := by dsimp only [A, B]; ring
        rw [this]
        have hcu : 0 ≤ Real.cosh u₀ - 1 := sub_nonneg.mpr (Real.one_le_cosh u₀)
        have h1 : 2 * Real.pi * (Real.cosh u₀ - 1) ≤ 8 := by
          nlinarith [Real.pi_lt_four, hcosh_u]
        calc 2 * Real.pi * (Real.cosh u₀ - 1) * Real.cos θ
            ≤ 8 * Real.cos θ := mul_le_mul_of_nonneg_right h1 hcosθ_pos.le
          _ ≤ 8 * η := mul_le_mul_of_nonneg_left hcosθ_le (by norm_num)
      have h8 : 8 * η < 1 / 10000 := by dsimp only [η]; norm_num
      have hrew : Real.exp (-2 * Real.pi * Real.cos θ) +
          -Real.exp (-2 * Real.pi * Real.cosh u₀ * Real.cos θ) =
          Real.exp (-A) - Real.exp (-B) := by
        rw [sub_eq_add_neg]; congr 1
        · congr 1; dsimp only [A]; ring
        · congr 2; dsimp only [B]; ring
      rw [hrew]; exact lt_of_le_of_lt (le_trans hdiff hBA) h8
    have hlhs : (1 / 10000 : ℝ) < shiftedKernel 0 0 + shiftedKernel 0 u₀ := by
      dsimp only [shiftedKernel]
      simp only [Real.cos_zero, mul_one, Real.cosh_zero, Real.sin_zero, mul_zero]
      have he8 : Real.exp 8 < 10000 := by
        have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hpow : (Real.exp 1) ^ 8 < (3 : ℝ) ^ 8 :=
          pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
        rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * 1 = 8 by norm_num] at hpow
        exact lt_trans hpow (by norm_num)
      have hem8 : (1 / 10000 : ℝ) < Real.exp (-8) := by
        rw [Real.exp_neg, inv_eq_one_div, one_div_lt_one_div (by norm_num) (Real.exp_pos 8)]
        exact he8
      have h2pi : Real.exp (-8) < Real.exp (-2 * Real.pi) :=
        Real.exp_lt_exp.mpr (by linarith [Real.pi_lt_four])
      have hpos_u : 0 < Real.exp (-2 * Real.pi * Real.cosh u₀) := Real.exp_pos _
      exact lt_trans (lt_trans hem8 h2pi) (lt_add_of_pos_right _ hpos_u)
    exact lt_irrefl _ (lt_trans (lt_of_lt_of_le hlhs hineq) hrhs)
  obtain ⟨t₁, ht₁⟩ := hneg
  have hmem : (0 : ℝ) ∈ Set.Icc (besselCos t₁) (besselCos 0) :=
    ⟨ht₁.le, besselCos_pos_zero.le⟩
  have hsub := intermediate_value_uIcc (f := besselCos) (a := t₁) (b := 0)
    continuous_besselCos.continuousOn
  have h0in : (0 : ℝ) ∈ Set.uIcc (besselCos t₁) (besselCos 0) :=
    Set.Icc_subset_uIcc hmem
  obtain ⟨t₀, _, ht₀⟩ := hsub h0in
  exact ⟨t₀, by rw [besselK_two_pi_mul_I, ht₀]; simp⟩

/-- Complex differentiability (entirety) of `μ ↦ besselK μ x` for every `x > 0`. -/
private lemma differentiable_besselK {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun μ : ℂ => besselK μ x) := by
  intro μ₀
  set R : ℝ := ‖μ₀‖ + 2
  let bound : ℝ → ℝ := fun u => Real.exp (-x * Real.cosh u + R * |u|)
  have hbound_int : IntegrableOn bound (Set.Ioi 0) :=
    (integrable_exp_neg_cosh_add hx R).integrableOn
  have hF_meas : ∀ᶠ μ in 𝓝 μ₀, AEStronglyMeasurable
      (fun u : ℝ => (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (μ * (u : ℂ)))
      (volume.restrict (Set.Ioi 0)) :=
    Eventually.of_forall fun μ => by fun_prop
  have hF_int : Integrable
      (fun u : ℝ => (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (μ₀ * (u : ℂ)))
      (volume.restrict (Set.Ioi 0)) := by
    refine hbound_int.mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_cosh_mul_ofReal_le μ₀ u)
      (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : |μ₀.re| ≤ R := le_trans (Complex.abs_re_le_norm μ₀) (by dsimp only [R]; linarith)
    nlinarith [abs_nonneg u]
  let F' : ℂ → ℝ → ℂ := fun μ u =>
    (Real.exp (-x * Real.cosh u) : ℂ) * (Complex.sinh (μ * (u : ℂ)) * (u : ℂ))
  have hF'_meas : AEStronglyMeasurable (F' μ₀) (volume.restrict (Set.Ioi 0)) := by
    dsimp only [F']; fun_prop
  have h_bound : ∀ᵐ u ∂volume.restrict (Set.Ioi 0),
      ∀ μ ∈ Metric.ball μ₀ 1, ‖F' μ u‖ ≤ bound u := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => ?_
    intro μ hμ
    have hμR : |μ.re| + 1 ≤ R := by
      have h1 : ‖μ‖ < ‖μ₀‖ + 1 := by
        have hd : ‖μ - μ₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hμ
        linarith [norm_sub_norm_le μ μ₀]
      linarith [Complex.abs_re_le_norm μ]
    have hsinh : ‖Complex.sinh (μ * (u : ℂ))‖ ≤ Real.exp (|μ.re| * u) := by
      rw [Complex.sinh]
      have h1 : ‖Complex.exp (μ * (u : ℂ))‖ ≤ Real.exp (|μ.re| * u) := by
        rw [Complex.norm_exp, Real.exp_le_exp]
        have : (μ * (u : ℂ)).re = μ.re * u := by simp
        rw [this]; exact le_trans (le_abs_self _) (by rw [abs_mul, abs_of_pos hu])
      have h2 : ‖Complex.exp (-(μ * (u : ℂ)))‖ ≤ Real.exp (|μ.re| * u) := by
        rw [Complex.norm_exp, Real.exp_le_exp]
        have : (-(μ * (u : ℂ))).re = -(μ.re * u) := by simp
        rw [this]; exact le_trans (neg_le_abs _) (by rw [abs_mul, abs_of_pos hu])
      calc ‖(Complex.exp (μ * (u : ℂ)) - Complex.exp (-(μ * (u : ℂ)))) / 2‖
          = ‖Complex.exp (μ * (u : ℂ)) - Complex.exp (-(μ * (u : ℂ)))‖ / 2 := by
            rw [norm_div, Complex.norm_ofNat]
        _ ≤ (‖Complex.exp (μ * (u : ℂ))‖ + ‖Complex.exp (-(μ * (u : ℂ)))‖) / 2 := by
            linarith [norm_sub_le (Complex.exp (μ * (u : ℂ))) (Complex.exp (-(μ * (u : ℂ))))]
        _ ≤ Real.exp (|μ.re| * u) := by linarith
    have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hu.le, abs_of_pos hu]
    calc Real.exp (-x * Real.cosh u) * (‖Complex.sinh (μ * (u : ℂ))‖ * u)
        ≤ Real.exp (-x * Real.cosh u) * (Real.exp (|μ.re| * u) * Real.exp u) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsinh hu_exp hu.le (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (-x * Real.cosh u + (|μ.re| + 1) * u) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-x * Real.cosh u + R * u) :=
          Real.exp_le_exp.mpr (by nlinarith)
  have h_diff : ∀ᵐ u ∂volume.restrict (Set.Ioi 0), ∀ μ ∈ Metric.ball μ₀ 1,
      HasDerivAt (fun z : ℂ => (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (z * (u : ℂ)))
        (F' μ u) μ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ μ _ => ?_
    dsimp only [F']
    exact (((hasDerivAt_id' μ).mul_const (u : ℂ)).ccosh.congr_deriv
      (by simp)).const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds μ₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int
    h_diff).2.differentiableAt

/-- Isolated zeros of `t ↦ besselK (t * I) (2 * π)` along the imaginary axis. -/
private lemma eventually_besselK_two_pi_ne_zero (t₀ : ℝ) :
    ∀ᶠ (t : ℝ) in 𝓝[≠] t₀, besselK ((t : ℂ) * I) (2 * Real.pi) ≠ 0 := by
  let g : ℂ → ℂ := fun μ => besselK μ (2 * Real.pi)
  have hdiff : Differentiable ℂ g := differentiable_besselK (mul_pos two_pos Real.pi_pos)
  have hana : AnalyticOnNhd ℂ g Set.univ := hdiff.differentiableOn.analyticOnNhd isOpen_univ
  have hne0 : g 0 ≠ 0 := by
    have h := besselK_two_pi_mul_I 0
    simp only [Complex.ofReal_zero, zero_mul] at h
    dsimp only [g]; rw [h, ne_eq, Complex.ofReal_eq_zero]
    exact (half_pos besselCos_pos_zero).ne'
  have hiso : ∀ᶠ μ in 𝓝[≠] ((t₀ : ℂ) * I), g μ ≠ 0 := by
    rcases (hana ((t₀ : ℂ) * I) (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero
      with hzero | hnz
    · exfalso
      have hall := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ ((t₀ : ℂ) * I)) hzero
      exact hne0 (hall (Set.mem_univ 0))
    · exact hnz
  have hmap : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[≠] t₀) (𝓝[≠] ((t₀ : ℂ) * I)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((Complex.continuous_ofReal.mul continuous_const).tendsto t₀).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ t₀)
      intro heq
      have := mul_right_cancel₀ Complex.I_ne_zero heq
      exact ht (Complex.ofReal_injective this)
  exact hmap.eventually (show ∀ᶠ μ in 𝓝[≠] ((t₀ : ℂ) * I), besselK μ (2 * Real.pi) ≠ 0 from hiso)

/-- For every `t₀ : ℝ`, there exists `y_* > 0` such that `besselK (t₀ * I) (2 * π * y_*) ≠ 0`. -/
private lemma exists_pos_besselK_ne_zero (t₀ : ℝ) :
    ∃ y : ℝ, 0 < y ∧ besselK ((t₀ : ℂ) * I) (2 * Real.pi * y) ≠ 0 := by
  set y : ℝ := 16 * (1 + t₀ ^ 2)
  have hy : 0 < y := by dsimp only [y]; positivity
  refine ⟨y, hy, ?_⟩
  set x : ℝ := 2 * Real.pi * y
  have hx96 : 96 * (1 + t₀ ^ 2) ≤ x := by
    dsimp only [x, y]; nlinarith [Real.pi_gt_three, sq_nonneg t₀]
  have hx : 0 < x := by linarith [sq_nonneg t₀]
  set r : ℝ := Real.sqrt x
  have hr : 0 < r := Real.sqrt_pos.mpr hx
  have hr2 : r ^ 2 = x := Real.sq_sqrt hx.le
  rw [besselK_mul_I, ne_eq, Complex.ofReal_eq_zero]
  let φ : ℝ → ℝ := fun v =>
    Real.exp (-x * (Real.cosh (v / r) - 1)) * Real.cos (t₀ * (v / r))
  have hφ_bound : ∀ v : ℝ, |φ v| ≤ Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
    intro v
    dsimp only [φ]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine le_trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)) ?_
    apply Real.exp_le_exp.mpr
    have hch := half_sq_le_cosh_sub_one (v / r)
    have hxv : x * ((v / r) ^ 2 / 2) = (1 / 2 : ℝ) * v ^ 2 := by
      rw [div_pow, hr2]; field_simp [hx.ne']
    nlinarith
  have hφ_int : IntegrableOn φ (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn.mono'
      (by dsimp only [φ]; fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v _ => by
        rw [Real.norm_eq_abs]; exact hφ_bound v)
  have hsplit : (∫ v in Set.Ioi (0 : ℝ), φ v) =
      (∫ v in Set.Ioc (0 : ℝ) 4, φ v) + ∫ v in Set.Ioi (4 : ℝ), φ v := by
    have hu : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 4 ∪ Set.Ioi (4 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 4)).symm
    rw [hu, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hφ_int.mono_set Set.Ioc_subset_Ioi_self)
      (hφ_int.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
  have hhead : (1 / 6 : ℝ) ≤ ∫ v in Set.Ioc (0 : ℝ) 4, φ v := by
    have hnn4 : ∀ v ∈ Set.Ioc (0 : ℝ) 4, 0 ≤ φ v := by
      intro v hv
      dsimp only [φ]
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
      have habs : |t₀ * (v / r)| ≤ 1 := by
        rw [abs_mul, abs_div, abs_of_pos hv.1, abs_of_pos hr, div_eq_mul_inv, ← mul_assoc,
          ← div_eq_mul_inv, div_le_one hr]
        have hsq : (|t₀| * v) ^ 2 ≤ r ^ 2 := by
          rw [mul_pow, sq_abs, hr2]
          have hv2 : v ^ 2 ≤ 16 := by nlinarith [hv.1, hv.2]
          nlinarith [sq_nonneg t₀]
        exact le_of_sq_le_sq hsq hr.le
      constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2, Real.pi_gt_three]
    have hge1 : ∀ v ∈ Set.Ioc (0 : ℝ) 1, (1 / 6 : ℝ) ≤ φ v := by
      intro v hv
      dsimp only [φ]
      have hvr : |v / r| ≤ 1 := by
        rw [abs_of_pos (div_pos hv.1 hr), div_le_one hr]
        have : (1 : ℝ) ^ 2 ≤ r ^ 2 := by rw [hr2]; nlinarith [sq_nonneg t₀]
        linarith [le_of_sq_le_sq this hr.le, hv.2]
      have hexp : (1 / 3 : ℝ) ≤ Real.exp (-x * (Real.cosh (v / r) - 1)) := by
        have hc := cosh_sub_one_le_sq hvr
        have hxv : x * (v / r) ^ 2 = v ^ 2 := by rw [div_pow, hr2]; field_simp [hx.ne']
        have hv1 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
        have he1 : Real.exp (-1) ≤ Real.exp (-x * (Real.cosh (v / r) - 1)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h3 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (by norm_num) (Real.exp_pos 1)]
          exact le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        exact le_trans h3 he1
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (t₀ * (v / r)) := by
        rw [← Real.cos_abs]
        have habs : |t₀ * (v / r)| ≤ Real.pi / 3 := by
          have h1 : |t₀ * (v / r)| ≤ 1 := by
            rw [abs_mul, abs_div, abs_of_pos hv.1, abs_of_pos hr, ← mul_div_assoc, div_le_one hr]
            have hsq : (|t₀| * v) ^ 2 ≤ r ^ 2 := by
              rw [mul_pow, sq_abs, hr2]
              have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
              nlinarith [sq_nonneg t₀]
            exact le_of_sq_le_sq hsq hr.le
          linarith [Real.pi_gt_three]
        have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [Real.pi_pos]) habs
        rwa [Real.cos_pi_div_three] at h2
      calc (1 / 6 : ℝ) = (1 / 3 : ℝ) * (1 / 2 : ℝ) := by norm_num
        _ ≤ _ := mul_le_mul hexp hcos (by norm_num) (Real.exp_pos _).le
    have hsub14 : (∫ v in Set.Ioc (0 : ℝ) 1, φ v) ≤ ∫ v in Set.Ioc (0 : ℝ) 4, φ v :=
      setIntegral_mono_set (hφ_int.mono_set Set.Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc hnn4)
        (Set.Ioc_subset_Ioc_right (by norm_num)).eventuallyLE
    have hconst : (1 / 6 : ℝ) ≤ ∫ v in Set.Ioc (0 : ℝ) 1, φ v := by
      have hc := setIntegral_mono_on (integrableOn_const (by simp))
        (hφ_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hge1
      simpa [Real.volume_Ioc] using hc
    exact le_trans hconst hsub14
  have htail : |∫ v in Set.Ioi (4 : ℝ), φ v| ≤ 1 / 100 := by
    have hexp_int : IntegrableOn (fun v : ℝ => Real.exp (-2 * v)) (Set.Ioi 4) :=
      integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 4
    have hle1 : |∫ v in Set.Ioi (4 : ℝ), φ v| ≤ ∫ v in Set.Ioi (4 : ℝ), Real.exp (-2 * v) := by
      rw [← Real.norm_eq_abs]
      refine le_trans (norm_integral_le_integral_norm _)
        (setIntegral_mono_on (hφ_int.mono_set (Set.Ioi_subset_Ioi (by norm_num))).norm
          hexp_int measurableSet_Ioi fun v (hv : 4 < v) => ?_)
      rw [Real.norm_eq_abs]
      exact le_trans (hφ_bound v) (Real.exp_le_exp.mpr (by nlinarith))
    have heval_tail : (∫ v in Set.Ioi (4 : ℝ), Real.exp (-2 * v)) = Real.exp (-8) / 2 := by
      rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 4,
        show (-2 : ℝ) * 4 = -8 by norm_num]
      ring
    have he8 : Real.exp (-8) / 2 ≤ 1 / 100 := by
      have h1 : (100 : ℝ) ≤ Real.exp 8 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hp : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ zero_le_two h2 8
        rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * 1 = 8 by norm_num] at hp
        exact le_trans (by norm_num) hp
      have h2 : Real.exp (-8) ≤ 1 / 100 := by
        rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos 8) (by norm_num)]
        exact h1
      linarith
    exact le_trans hle1 (heval_tail.symm ▸ he8)
  have hφ_pos : 0 < ∫ v in Set.Ioi (0 : ℝ), φ v := by
    rw [hsplit]; linarith [(abs_le.mp htail).1]
  have hresc : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh u) * Real.cos (t₀ * u)) =
      r⁻¹ * Real.exp (-x) * ∫ v in Set.Ioi (0 : ℝ), φ v := by
    have hmul := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => Real.exp (-x * Real.cosh u) * Real.cos (t₀ * u)) 0 (inv_pos.mpr hr)
    simp only [mul_zero, inv_inv, smul_eq_mul] at hmul
    have hmul' : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh u) * Real.cos (t₀ * u)) =
        r⁻¹ * ∫ v in Set.Ioi (0 : ℝ),
          Real.exp (-x * Real.cosh (r⁻¹ * v)) * Real.cos (t₀ * (r⁻¹ * v)) := by
      rw [hmul, inv_mul_cancel_left₀ hr.ne']
    have heq_int : (∫ v in Set.Ioi (0 : ℝ),
          Real.exp (-x * Real.cosh (r⁻¹ * v)) * Real.cos (t₀ * (r⁻¹ * v))) =
        Real.exp (-x) * ∫ v in Set.Ioi (0 : ℝ), φ v := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      dsimp only [φ]
      rw [show r⁻¹ * v = v / r by ring, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hmul', heq_int, ← mul_assoc]
  rw [hresc]
  exact (mul_pos (mul_pos (inv_pos.mpr hr) (Real.exp_pos _)) hφ_pos).ne'

end Mo225507

open Mo225507 in
theorem OMA.solution : type_of% @OMA.S_mo_225507.main := by
  intro d hd0 hd1
  constructor
  · intro h
    obtain ⟨z, y, hl, hr, _⟩ := h 0
    linarith
  · intro hd P
    obtain ⟨t₀, ht₀⟩ := Mo225507.exists_imag_zero
    obtain ⟨y₀, hy₀, hny₀⟩ := Mo225507.exists_pos_besselK_ne_zero t₀
    set c₀ : ℝ := y₀ ^ ((1 : ℝ) / 2) * ‖besselK ((t₀ : ℂ) * I) (2 * Real.pi * y₀)‖
    have hc₀ : 0 < c₀ :=
      mul_pos (Real.rpow_pos_of_pos hy₀ _) (norm_pos_iff.mpr hny₀)
    set M : ℝ := max (P.eval t₀ + 1) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hP_lt : P.eval t₀ < M := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    have hcont_P : Continuous (fun t : ℝ => P.eval t) := P.continuous
    have hcont_den : Continuous (fun t : ℝ => ‖besselK ((t : ℂ) * I) (2 * Real.pi)‖) :=
      continuous_norm.comp
        ((Mo225507.differentiable_besselK (mul_pos two_pos Real.pi_pos)).continuous.comp
          (Complex.continuous_ofReal.mul continuous_const))
    have hcont_num : Continuous (fun t : ℝ =>
        y₀ ^ ((1 : ℝ) / 2) * ‖besselK ((t : ℂ) * I) (2 * Real.pi * y₀)‖) :=
      continuous_const.mul <| continuous_norm.comp
        ((Mo225507.differentiable_besselK
          (mul_pos (mul_pos two_pos Real.pi_pos) hy₀)).continuous.comp
          (Complex.continuous_ofReal.mul continuous_const))
    have hev_P : ∀ᶠ (t : ℝ) in 𝓝[≠] t₀, P.eval t < M :=
      (tendsto_nhdsWithin_of_tendsto_nhds (hcont_P.tendsto t₀)).eventually (gt_mem_nhds hP_lt)
    have hev_num : ∀ᶠ (t : ℝ) in 𝓝[≠] t₀,
        c₀ / 2 < y₀ ^ ((1 : ℝ) / 2) * ‖besselK ((t : ℂ) * I) (2 * Real.pi * y₀)‖ :=
      (tendsto_nhdsWithin_of_tendsto_nhds (hcont_num.tendsto t₀)).eventually
        (lt_mem_nhds (half_lt_self hc₀))
    have hden0 : ‖besselK ((t₀ : ℂ) * I) (2 * Real.pi)‖ = 0 := by simp [ht₀]
    have hε_pos : 0 < (c₀ / 2) / M := div_pos (half_pos hc₀) hM_pos
    have hev_den : ∀ᶠ (t : ℝ) in 𝓝[≠] t₀, ‖besselK ((t : ℂ) * I) (2 * Real.pi)‖ < (c₀ / 2) / M := by
      have ht := hcont_den.tendsto t₀
      rw [hden0] at ht
      exact (tendsto_nhdsWithin_of_tendsto_nhds ht).eventually (gt_mem_nhds hε_pos)
    have hev_nz : ∀ᶠ (t : ℝ) in 𝓝[≠] t₀, besselK ((t : ℂ) * I) (2 * Real.pi) ≠ 0 :=
      Mo225507.eventually_besselK_two_pi_ne_zero t₀
    obtain ⟨t, htP, htnum, htden, htnz⟩ :=
      ((hev_P.and (hev_num.and (hev_den.and hev_nz)))).exists
    set μ : ℂ := (t : ℂ) * I
    have hμ_re : μ.re = 0 := by simp [μ]
    have hμ_im : μ.im = t := by simp [μ]
    have hden_pos : 0 < ‖besselK μ (2 * Real.pi)‖ := norm_pos_iff.mpr htnz
    have hratio_gt : M < y₀ ^ ((1 : ℝ) / 2) * ‖besselK μ (2 * Real.pi * y₀)‖ /
        ‖besselK μ (2 * Real.pi)‖ := by
      rw [lt_div_iff₀ hden_pos]
      have h1 : M * ‖besselK μ (2 * Real.pi)‖ < c₀ / 2 := by
        have := mul_lt_mul_of_pos_left htden hM_pos
        rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
      linarith
    refine ⟨μ, y₀, by rw [hμ_re]; linarith, by rw [hμ_re]; linarith, hy₀, htnz, ?_⟩
    rw [hμ_im, Real.sqrt_eq_rpow]
    exact htP.trans hratio_gt
