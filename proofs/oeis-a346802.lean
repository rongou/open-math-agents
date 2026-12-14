/-
SPDX-License-Identifier: Apache-2.0
Formal statement by max-otc (upstream commit 4b1f20af12a3e5885180038f02e29b53f12fd24c).
Proof from @shubhamphal (PR #240107, commit d205e17871e747144275aa85f644ceeeae079707).
Source: https://github.com/lefttosolve2/open-math-agents/blob/d205e17871e747144275aa85f644ceeeae079707/proofs/oeis-a346802.lean
Changes: added source attribution, normalized line endings, and removed three standalone dsimp only steps that make no progress under current Mathlib (errors).
-/

import OMAStatements.S_oeis_a346802
import Mathlib

namespace A346802Proof

open scoped Real Topology
open Complex MeasureTheory Filter Set

/-! ### Module 1: Iterated exponential generating functions and Cauchy formula -/

noncomputable def gC (z : ℂ) : ℂ := Complex.exp z - 1

noncomputable def gR (x : ℝ) : ℝ := Real.exp x - 1

noncomputable def F : ℕ → ℂ → ℂ
  | 0, z => Complex.exp z
  | k + 1, z => Complex.exp (F k z - 1)

lemma F_zero (k : ℕ) : F k 0 = 1 := by
  induction k with
  | zero => simp [F]
  | succ k ih => simp [F, ih]

lemma F_sub_one_eq_iter (k : ℕ) (z : ℂ) : F k z - 1 = gC^[k + 1] z := by
  induction k generalizing z with
  | zero => simp [F, gC]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih z]
    simp [F, gC]

lemma F_eq_exp_iter (k : ℕ) (z : ℂ) : F k z = Complex.exp (gC^[k] z) := by
  cases k with
  | zero => simp [F]
  | succ k =>
    simp only [F]
    rw [F_sub_one_eq_iter]

lemma differentiable_F (k : ℕ) : Differentiable ℂ (F k) := by
  induction k with
  | zero => exact Complex.differentiable_exp
  | succ k ih =>
    exact Complex.differentiable_exp.comp (ih.sub (differentiable_const 1))

lemma deriv_F_zero (z : ℂ) : deriv (F 0) z = Complex.exp z :=
  congrFun Complex.deriv_exp z

lemma deriv_F_succ (k : ℕ) (z : ℂ) : deriv (F (k + 1)) z = deriv (F k) z * F (k + 1) z := by
  have h1 : HasDerivAt (fun w => F k w - 1) (deriv (F k) z) z := by
    simpa using ((differentiable_F k z).hasDerivAt).sub_const (1 : ℂ)
  have h2 : HasDerivAt (F (k + 1)) (Complex.exp (F k z - 1) * deriv (F k) z) z :=
    h1.cexp
  simpa [F, mul_comm] using h2.deriv

lemma differentiable_deriv_F (k : ℕ) : Differentiable ℂ (deriv (F k)) := by
  induction k with
  | zero =>
    have : deriv (F 0) = Complex.exp := funext deriv_F_zero
    rw [this]; exact Complex.differentiable_exp
  | succ k ih =>
    have : deriv (F (k + 1)) = fun z => deriv (F k) z * F (k + 1) z := funext (deriv_F_succ k)
    rw [this]; exact ih.mul (differentiable_F (k + 1))

lemma deriv_F_eq_exp_sum (k : ℕ) (z : ℂ) :
    deriv (F k) z = Complex.exp (∑ j ∈ Finset.range (k + 1), gC^[j] z) := by
  induction k with
  | zero => simp [deriv_F_zero]
  | succ k ih =>
    rw [deriv_F_succ, ih, F_eq_exp_iter, ← Complex.exp_add, ← Finset.sum_range_succ]

lemma iteratedDeriv_F_zero_eq (m : ℕ) : iteratedDeriv m (F 0) 0 = 1 := by
  have h : ∀ z, iteratedDeriv m (F 0) z = Complex.exp z := by
    induction m with
    | zero => intro z; simp [F]
    | succ m ih =>
      intro z
      rw [iteratedDeriv_succ]
      have : iteratedDeriv m (F 0) = Complex.exp := funext ih
      rw [this, Complex.deriv_exp]
  simp [h 0]

lemma iteratedDeriv_F_eq_f (k m : ℕ) :
    iteratedDeriv m (F k) 0 = (OMA.S_oeis_a346802.f k m : ℂ) := by
  induction k generalizing m with
  | zero =>
    simp [OMA.S_oeis_a346802.f, iteratedDeriv_F_zero_eq]
  | succ k ihk =>
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      cases m with
      | zero =>
        simp [OMA.S_oeis_a346802.f, F_zero]
      | succ m =>
        rw [iteratedDeriv_succ']
        have hderiv : deriv (F (k + 1)) = fun z => deriv (F k) z * F (k + 1) z :=
          funext (deriv_F_succ k)
        rw [hderiv]
        have hcd1 : ContDiffAt ℂ m (deriv (F k)) 0 :=
          ((differentiable_deriv_F k).contDiff (n := (m : ℕ))).contDiffAt
        have hcd2 : ContDiffAt ℂ m (F (k + 1)) 0 :=
          ((differentiable_F (k + 1)).contDiff (n := (m : ℕ))).contDiffAt
        change iteratedDeriv m (deriv (F k) * F (k + 1)) 0 = _
        rw [iteratedDeriv_mul hcd1 hcd2]
        conv_rhs => rw [OMA.S_oeis_a346802.f]
        simp only [Nat.cast_sum, Nat.cast_mul]
        rw [Fin.sum_univ_eq_sum_range (fun i =>
          (m.choose i : ℂ) * (OMA.S_oeis_a346802.f k (i + 1) : ℂ) *
            (OMA.S_oeis_a346802.f (k + 1) (m - i) : ℂ))]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← iteratedDeriv_succ', ihk (i + 1), ihm (m - i) (by omega)]

lemma cauchy_formula_f (k m : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    ((OMA.S_oeis_a346802.f k m : ℂ) / ((m - 1).factorial : ℂ)) * (r : ℂ) ^ m =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ((r : ℂ) * Complex.exp ((θ : ℂ) * I) *
            deriv (F k) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) *
            Complex.exp (-(m : ℂ) * (θ : ℂ) * I) := by
  have hdF : Differentiable ℂ (deriv (F k)) := differentiable_deriv_F k
  have hdOn : DifferentiableOn ℂ (deriv (F k)) (Metric.closedBall (0 : ℂ) r) :=
    hdF.differentiableOn
  have hc := hdOn.circleIntegral_one_div_sub_center_pow_smul hr (m - 1)
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [hm1] at hc
  have hiter : iteratedDeriv (m - 1) (deriv (F k)) 0 = (OMA.S_oeis_a346802.f k m : ℂ) := by
    rw [← iteratedDeriv_succ', hm1, iteratedDeriv_F_eq_f]
  rw [hiter] at hc
  simp only [sub_zero, smul_eq_mul, circleIntegral, deriv_circleMap, circleMap, zero_add] at hc
  have hper : Function.Periodic (fun θ : ℝ =>
      ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * I) *
        (1 / ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ m *
          deriv (F k) ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))) (2 * Real.pi) := by
    intro θ
    have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hexp]
  have hshift :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * I) *
          (1 / ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ m *
            deriv (F k) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) =
      ∫ θ in (-Real.pi)..Real.pi,
        ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * I) *
          (1 / ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ m *
            deriv (F k) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) := by
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    have heq : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [heq, zero_add] at h
    exact h.symm
  rw [hshift] at hc
  have hrew : ∀ θ : ℝ,
      ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * I) *
        (1 / ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ m *
          deriv (F k) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) =
      (I / (r : ℂ) ^ m) *
        (((r : ℂ) * Complex.exp ((θ : ℂ) * I) *
          deriv (F k) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) *
          Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) := by
    intro θ
    have hexp_pow : (Complex.exp ((θ : ℂ) * I)) ^ m = Complex.exp ((m : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_nat_mul]; ring_nf
    have hexp_inv : (Complex.exp ((m : ℂ) * (θ : ℂ) * I))⁻¹ =
        Complex.exp (-(m : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_neg]; ring_nf
    rw [mul_pow, hexp_pow, one_div, mul_inv, hexp_inv]
    ring
  simp_rw [hrew, intervalIntegral.integral_const_mul] at hc
  have hr0 : (r : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr hr.ne')
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_cast; positivity
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  calc ((OMA.S_oeis_a346802.f k m : ℂ) / ((m - 1).factorial : ℂ)) * (r : ℂ) ^ m
      = ((r : ℂ) ^ m / (2 * Real.pi * I)) *
          ((2 * Real.pi * I / ((m - 1).factorial : ℂ)) * (OMA.S_oeis_a346802.f k m : ℂ)) := by
        field_simp
    _ = ((r : ℂ) ^ m / (2 * Real.pi * I)) *
          ((I / (r : ℂ) ^ m) *
            ∫ θ in (-Real.pi)..Real.pi,
              ((r : ℂ) * Complex.exp ((θ : ℂ) * I) *
                deriv (F k) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) *
                Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) := by
        rw [← hc]
    _ = (1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (-Real.pi)..Real.pi,
            ((r : ℂ) * Complex.exp ((θ : ℂ) * I) *
              deriv (F k) ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) *
              Complex.exp (-(m : ℂ) * (θ : ℂ) * I) := by
        have hconst : ((r : ℂ) ^ m / (2 * Real.pi * I)) * (I / (r : ℂ) ^ m) =
            1 / (2 * Real.pi : ℂ) := by field_simp
        rw [← mul_assoc, hconst]

/-! ### Module 2: Elementary Bernoulli / `Φ` estimates for `‖u‖ ≥ 8` -/

noncomputable def Phi (u : ℂ) : ℂ := (Complex.exp (u⁻¹) - 1)⁻¹

lemma norm_gC_le_gR (z : ℂ) : ‖gC z‖ ≤ gR ‖z‖ := by
  have hsum : HasSum (fun n : ℕ => z ^ (n + 1) / ((n + 1).factorial : ℂ)) (gC z) := by
    have hs := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z
    rw [← Complex.exp_eq_exp_ℂ] at hs
    have hs' := (hasSum_nat_add_iff' (f := fun n => z ^ n / (n.factorial : ℂ)) 1).mpr hs
    simpa [gC, Finset.sum_range_one] using hs'
  have hsumR : HasSum (fun n : ℕ => ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) (gR ‖z‖) := by
    have hs := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖z‖
    rw [← Real.exp_eq_exp_ℝ] at hs
    have hs' := (hasSum_nat_add_iff' (f := fun n => ‖z‖ ^ n / (n.factorial : ℝ)) 1).mpr hs
    simpa [gR, Finset.sum_range_one] using hs'
  rw [← hsum.tsum_eq, ← hsumR.tsum_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · refine hsumR.summable.congr fun n => ?_
    simp [norm_pow]
  · refine tsum_congr fun n => ?_
    simp [norm_pow]

lemma norm_gC_iter_le_gR_iter (k : ℕ) (z : ℂ) : ‖gC^[k] z‖ ≤ gR^[k] ‖z‖ := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hmono : Monotone gR := fun a b hab => sub_le_sub_right (Real.exp_le_exp.mpr hab) 1
    exact (norm_gC_le_gR _).trans (hmono (ih z))

lemma norm_exp_sub_one_ge {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    (1 / 2 : ℝ) * ‖z‖ ≤ ‖Complex.exp z - 1‖ := by
  have hb := Complex.exp_bound (x := z) (by linarith) (n := 2) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
  have h1 : Complex.exp z - (1 + z) = (Complex.exp z - 1) - z := by ring
  rw [h1] at hb
  have htri : ‖z‖ - ‖Complex.exp z - 1‖ ≤ ‖(Complex.exp z - 1) - z‖ := by
    have hsub := norm_sub_norm_le z (Complex.exp z - 1)
    rw [norm_sub_rev z (Complex.exp z - 1)] at hsub
    exact hsub
  have hbound : ‖z‖ ^ 2 * ((3 : ℝ) / 4) ≤ (1 / 2 : ℝ) * ‖z‖ := by
    nlinarith [norm_nonneg z]
  have hb' : ‖(Complex.exp z - 1) - z‖ ≤ ‖z‖ ^ 2 * ((3 : ℝ) / 4) := by
    have : ((Nat.succ 2 : ℕ) : ℝ) * ((2 : ℝ) * 2)⁻¹ = (3 : ℝ) / 4 := by norm_num
    linarith [hb]
  linarith

lemma exp_sub_one_ne_zero {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 8) :
    Complex.exp z - 1 ≠ 0 := by
  intro h
  have hge := norm_exp_sub_one_ge hz
  rw [h, norm_zero] at hge
  have : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  linarith

lemma norm_Phi_sub_approx {u : ℂ} (hu : 8 ≤ ‖u‖) :
    ‖Phi u - (u - 1 / 2 + 1 / (12 * u))‖ ≤ 1 / (2 * ‖u‖ ^ 3) := by
  set z : ℂ := u⁻¹
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith
  have hz0 : z ≠ 0 := inv_ne_zero hu0
  have hzn : ‖z‖ = ‖u‖⁻¹ := norm_inv u
  have hzle : ‖z‖ ≤ 1 / 8 := by
    rw [hzn]
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
  have hgez := norm_exp_sub_one_ge hzle
  have hnez : Complex.exp z - 1 ≠ 0 := exp_sub_one_ne_zero hz0 hzle
  have hb := Complex.exp_bound (x := z) (by linarith) (n := 5) (by decide)
  set S : ℂ := ∑ m ∈ Finset.range 5, z ^ m / (m.factorial : ℂ)
  set E : ℂ := Complex.exp z - S
  have hS : S = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
    simp only [S, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.factorial]
  have hE : ‖E‖ ≤ ‖z‖ ^ 5 * (6 / (120 * 5 : ℝ)) := by
    have hb' : ‖E‖ ≤ ‖z‖ ^ 5 * ((Nat.succ 5 : ℕ) / ((5 : ℕ).factorial * (5 : ℕ) : ℝ)) := hb
    have hcoeff : ((Nat.succ 5 : ℕ) : ℝ) / ((5 : ℕ).factorial * (5 : ℕ) : ℝ) =
        (6 / (120 * 5 : ℝ)) := by norm_num [Nat.factorial]
    rwa [hcoeff] at hb'
  have hnum_id :
      z - (Complex.exp z - 1) * (1 - z / 2 + z ^ 2 / 12) =
        -E * (1 - z / 2 + z ^ 2 / 12) + z ^ 5 / 144 - z ^ 6 / 288 := by
    have hexp : Complex.exp z = S + E := by simp [E]
    rw [hexp, hS]
    ring
  have hdiff_id :
      Phi u - (u - 1 / 2 + 1 / (12 * u)) =
        (z - (Complex.exp z - 1) * (1 - z / 2 + z ^ 2 / 12)) / (z * (Complex.exp z - 1)) := by
    have hu_eq : u = z⁻¹ := by simp [z]
    rw [Phi]
    change (Complex.exp z - 1)⁻¹ - (u - 1 / 2 + 1 / (12 * u)) = _
    rw [hu_eq]
    field_simp [hz0, hnez]
  rw [hdiff_id, norm_div, norm_mul, hnum_id]
  have hpoly : ‖(1 : ℂ) - z / 2 + z ^ 2 / 12‖ ≤ 2 := by
    calc ‖(1 : ℂ) - z / 2 + z ^ 2 / 12‖
        ≤ ‖(1 : ℂ) - z / 2‖ + ‖z ^ 2 / 12‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖z / 2‖) + ‖z ^ 2 / 12‖ := by gcongr; exact norm_sub_le _ _
      _ = 1 + ‖z‖ / 2 + ‖z‖ ^ 2 / 12 := by simp [norm_pow]
      _ ≤ 2 := by nlinarith [norm_nonneg z]
  have hnum_le : ‖-E * (1 - z / 2 + z ^ 2 / 12) + z ^ 5 / 144 - z ^ 6 / 288‖ ≤
      (1 / 4 : ℝ) * ‖z‖ ^ 5 := by
    have hzn0 : 0 ≤ ‖z‖ := norm_nonneg z
    calc ‖-E * (1 - z / 2 + z ^ 2 / 12) + z ^ 5 / 144 - z ^ 6 / 288‖
        ≤ ‖-E * (1 - z / 2 + z ^ 2 / 12) + z ^ 5 / 144‖ + ‖z ^ 6 / 288‖ := norm_sub_le _ _
      _ ≤ (‖-E * (1 - z / 2 + z ^ 2 / 12)‖ + ‖z ^ 5 / 144‖) + ‖z ^ 6 / 288‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖E‖ * ‖(1 : ℂ) - z / 2 + z ^ 2 / 12‖ + ‖z‖ ^ 5 / 144 + ‖z‖ ^ 6 / 288 := by
          simp [norm_pow]
      _ ≤ (‖z‖ ^ 5 * (6 / (120 * 5 : ℝ))) * 2 + ‖z‖ ^ 5 / 144 + ‖z‖ ^ 6 / 288 := by
          gcongr
      _ ≤ (1 / 4 : ℝ) * ‖z‖ ^ 5 := by
          have hz6 : ‖z‖ ^ 6 ≤ (1 / 8 : ℝ) * ‖z‖ ^ 5 := by
            rw [pow_succ]; nlinarith [pow_nonneg hzn0 5]
          nlinarith [pow_nonneg hzn0 5]
  have hden_ge : (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ ‖z‖ * ‖Complex.exp z - 1‖ := by
    nlinarith [norm_nonneg z]
  have hden_pos : 0 < (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    have : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    positivity
  calc ‖-E * (1 - z / 2 + z ^ 2 / 12) + z ^ 5 / 144 - z ^ 6 / 288‖ /
          (‖z‖ * ‖Complex.exp z - 1‖)
      ≤ ((1 / 4 : ℝ) * ‖z‖ ^ 5) / ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
        exact div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    _ = (1 / 2 : ℝ) * ‖z‖ ^ 3 := by
        have : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz0).ne'
        field_simp; ring
    _ = 1 / (2 * ‖u‖ ^ 3) := by
        rw [hzn, inv_pow]; ring

lemma re_Phi_le {u : ℂ} (hu : 8 ≤ ‖u‖) : (Phi u).re ≤ u.re - 3 / 7 := by
  have h := norm_Phi_sub_approx hu
  have hre : |(Phi u - (u - 1 / 2 + 1 / (12 * u))).re| ≤ 1 / (2 * ‖u‖ ^ 3) :=
    (Complex.abs_re_le_norm _).trans h
  have h12 : |(1 / (12 * u)).re| ≤ 1 / (12 * ‖u‖) := by
    calc |(1 / (12 * u)).re| ≤ ‖1 / (12 * u)‖ := Complex.abs_re_le_norm _
      _ = 1 / (12 * ‖u‖) := by simp
  have hre_eq : (Phi u - (u - 1 / 2 + 1 / (12 * u))).re =
      (Phi u).re - u.re + 1 / 2 - (1 / (12 * u)).re := by
    simp; ring
  rw [hre_eq] at hre
  have h1 : (Phi u).re - u.re + 1 / 2 - (1 / (12 * u)).re ≤ 1 / (2 * ‖u‖ ^ 3) :=
    (le_abs_self _).trans hre
  have h2 : (1 / (12 * u)).re ≤ 1 / (12 * ‖u‖) := (le_abs_self _).trans h12
  have h3 : 1 / (12 * ‖u‖) ≤ 1 / 96 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hu2 : 64 ≤ ‖u‖ ^ 2 := by nlinarith
  have hu3 : 512 ≤ ‖u‖ ^ 3 := by rw [pow_succ]; nlinarith
  have h4 : 1 / (2 * ‖u‖ ^ 3) ≤ 1 / 1024 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

lemma norm_Phi_div_sub_one_le {u : ℂ} (hu : 8 ≤ ‖u‖) :
    ‖Phi u / u - 1‖ ≤ 1 / 10 := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith
  have h := norm_Phi_sub_approx hu
  have hsub : Phi u - u = (Phi u - (u - 1 / 2 + 1 / (12 * u))) - 1 / 2 + 1 / (12 * u) := by ring
  have h1 : ‖Phi u - u‖ ≤ 1 / (2 * ‖u‖ ^ 3) + 1 / 2 + 1 / (12 * ‖u‖) := by
    rw [hsub]
    calc ‖(Phi u - (u - 1 / 2 + 1 / (12 * u))) - 1 / 2 + 1 / (12 * u)‖
        ≤ ‖(Phi u - (u - 1 / 2 + 1 / (12 * u))) - 1 / 2‖ + ‖1 / (12 * u)‖ := norm_add_le _ _
      _ ≤ (‖Phi u - (u - 1 / 2 + 1 / (12 * u))‖ + ‖(1 / 2 : ℂ)‖) + ‖1 / (12 * u)‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ 1 / (2 * ‖u‖ ^ 3) + 1 / 2 + 1 / (12 * ‖u‖) := by
          have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          have h12 : ‖1 / (12 * u)‖ = 1 / (12 * ‖u‖) := by simp
          linarith
  have h2 : Phi u / u - 1 = (Phi u - u) / u := by field_simp [hu0]
  rw [h2, norm_div]
  have hu2 : 64 ≤ ‖u‖ ^ 2 := by nlinarith
  have hu3 : 512 ≤ ‖u‖ ^ 3 := by rw [pow_succ]; nlinarith
  have h3 : 1 / (2 * ‖u‖ ^ 3) ≤ 1 / 1024 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h4 : 1 / (12 * ‖u‖) ≤ 1 / 96 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma norm_inv_add_two_log_Phi_div_le {u : ℂ} (hu : 8 ≤ ‖u‖) :
    ‖u⁻¹ + 2 * Complex.log (Phi u / u)‖ ≤ 1 / ‖u‖ ^ 2 := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith
  have hu2 : 64 ≤ ‖u‖ ^ 2 := by nlinarith
  have hu3 : 512 ≤ ‖u‖ ^ 3 := by rw [pow_succ]; nlinarith
  have hu4 : 64 * ‖u‖ ^ 2 ≤ ‖u‖ ^ 3 * ‖u‖ := by
    have : ‖u‖ ^ 3 * ‖u‖ = ‖u‖ ^ 2 * ‖u‖ ^ 2 := by ring
    rw [this]; nlinarith
  set w : ℂ := Phi u / u - 1
  have hw_le : ‖w‖ ≤ 1 / 10 := norm_Phi_div_sub_one_le hu
  have hlog := Complex.norm_log_one_add_sub_self_le (z := w) (by linarith)
  have h1w : 1 + w = Phi u / u := by simp [w]
  rw [h1w] at hlog
  have happrox := norm_Phi_sub_approx hu
  have hw_eq : w + 1 / (2 * u) = (Phi u - (u - 1 / 2 + 1 / (12 * u))) / u + 1 / (12 * u ^ 2) := by
    simp only [w]
    field_simp [hu0]
    ring
  have hw_norm : ‖w‖ ≤ 3 / (4 * ‖u‖) := by
    have : w = (w + 1 / (2 * u)) - 1 / (2 * u) := by ring
    rw [this, hw_eq]
    calc ‖(Phi u - (u - 1 / 2 + 1 / (12 * u))) / u + 1 / (12 * u ^ 2) - 1 / (2 * u)‖
        ≤ ‖(Phi u - (u - 1 / 2 + 1 / (12 * u))) / u + 1 / (12 * u ^ 2)‖ + ‖1 / (2 * u)‖ :=
          norm_sub_le _ _
      _ ≤ (‖(Phi u - (u - 1 / 2 + 1 / (12 * u))) / u‖ + ‖1 / (12 * u ^ 2)‖) + ‖1 / (2 * u)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (1 / (2 * ‖u‖ ^ 3)) / ‖u‖ + 1 / (12 * ‖u‖ ^ 2) + 1 / (2 * ‖u‖) := by
          simp only [norm_div, norm_one, norm_mul, norm_pow]
          have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h12, h2]
          gcongr
      _ ≤ 3 / (4 * ‖u‖) := by
          have hpos : 0 < ‖u‖ := by linarith
          rw [div_div]
          have hA : 1 / (2 * ‖u‖ ^ 3 * ‖u‖) ≤ 1 / (12 * ‖u‖ ^ 2) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            linarith
          have hB : 1 / (12 * ‖u‖ ^ 2) ≤ 1 / (8 * ‖u‖) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            nlinarith
          have hC : 1 / (8 * ‖u‖) + 1 / (8 * ‖u‖) + 1 / (2 * ‖u‖) = 3 / (4 * ‖u‖) := by
            field_simp; ring
          linarith
  have hsplit : u⁻¹ + 2 * Complex.log (Phi u / u) =
      2 * (Complex.log (Phi u / u) - w) + 2 * (w + 1 / (2 * u)) := by
    field_simp [hu0]; ring
  rw [hsplit]
  have hterm1 : ‖2 * (Complex.log (Phi u / u) - w)‖ ≤ 5 / (8 * ‖u‖ ^ 2) := by
    rw [norm_mul]
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2n]
    have h1m_pos : 0 ≤ (1 - ‖w‖)⁻¹ := by
      exact inv_nonneg.mpr (by linarith)
    have h1m : (1 - ‖w‖)⁻¹ ≤ (10 / 9 : ℝ) := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hw2 : ‖w‖ ^ 2 ≤ 9 / (16 * ‖u‖ ^ 2) := by
      have hsq := sq_le_sq'
        (by linarith [norm_nonneg w, show (0 : ℝ) ≤ 3 / (4 * ‖u‖) by positivity]) hw_norm
      have hr : (3 / (4 * ‖u‖)) ^ 2 = 9 / (16 * ‖u‖ ^ 2) := by ring
      linarith
    calc 2 * ‖Complex.log (Phi u / u) - w‖
        ≤ 2 * (‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2) := by gcongr
      _ = ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ := by ring
      _ ≤ (9 / (16 * ‖u‖ ^ 2)) * (10 / 9) := by gcongr
      _ = 5 / (8 * ‖u‖ ^ 2) := by ring
  have hterm2 : ‖2 * (w + 1 / (2 * u))‖ ≤ 3 / (8 * ‖u‖ ^ 2) := by
    rw [norm_mul, hw_eq]
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2n]
    calc 2 * ‖(Phi u - (u - 1 / 2 + 1 / (12 * u))) / u + 1 / (12 * u ^ 2)‖
        ≤ 2 * (‖(Phi u - (u - 1 / 2 + 1 / (12 * u))) / u‖ + ‖1 / (12 * u ^ 2)‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ 2 * ((1 / (2 * ‖u‖ ^ 3)) / ‖u‖ + 1 / (12 * ‖u‖ ^ 2)) := by
          simp only [norm_div, norm_one, norm_mul, norm_pow]
          have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
          rw [h12]
          gcongr
      _ ≤ 3 / (8 * ‖u‖ ^ 2) := by
          rw [div_div]
          have hA : 1 / (2 * ‖u‖ ^ 3 * ‖u‖) ≤ 1 / (128 * ‖u‖ ^ 2) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            linarith
          have hB : 2 * (1 / (128 * ‖u‖ ^ 2) + 1 / (12 * ‖u‖ ^ 2)) =
              (1 / 64 + 1 / 6) / ‖u‖ ^ 2 := by ring
          have hC : (1 / 64 + 1 / 6 : ℝ) / ‖u‖ ^ 2 ≤ (3 / 8 : ℝ) / ‖u‖ ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          have hD : (3 / 8 : ℝ) / ‖u‖ ^ 2 = 3 / (8 * ‖u‖ ^ 2) := by ring
          linarith
  calc ‖2 * (Complex.log (Phi u / u) - w) + 2 * (w + 1 / (2 * u))‖
      ≤ ‖2 * (Complex.log (Phi u / u) - w)‖ + ‖2 * (w + 1 / (2 * u))‖ := norm_add_le _ _
    _ ≤ 5 / (8 * ‖u‖ ^ 2) + 3 / (8 * ‖u‖ ^ 2) := add_le_add hterm1 hterm2
    _ = 1 / ‖u‖ ^ 2 := by ring

lemma telescoping_exp_sum_inv (N : ℕ) (u0 : ℂ) (hu0 : u0 ≠ 0)
    (hge : ∀ k < N, 8 ≤ ‖Phi^[k] u0‖) :
    ((Phi^[N] u0) ^ 2 / u0 ^ 2) * Complex.exp (∑ k ∈ Finset.range N, (Phi^[k] u0)⁻¹) =
      Complex.exp (∑ k ∈ Finset.range N,
        ((Phi^[k] u0)⁻¹ + 2 * Complex.log (Phi^[k + 1] u0 / Phi^[k] u0))) := by
  induction N with
  | zero =>
    simp [div_self (pow_ne_zero 2 hu0)]
  | succ N ih =>
    have hge' : ∀ k < N, 8 ≤ ‖Phi^[k] u0‖ := fun k hk => hge k (Nat.lt_succ_of_lt hk)
    have hN : 8 ≤ ‖Phi^[N] u0‖ := hge N (Nat.lt_succ_self N)
    have huN0 : Phi^[N] u0 ≠ 0 := by intro h; rw [h, norm_zero] at hN; linarith
    have hw_ne : Phi^[N + 1] u0 / Phi^[N] u0 ≠ 0 := by
      have h1 : ‖Phi (Phi^[N] u0) / Phi^[N] u0 - 1‖ ≤ 1 / 10 := norm_Phi_div_sub_one_le hN
      rw [← Function.iterate_succ_apply' Phi N u0] at h1
      intro h0
      rw [h0, zero_sub, norm_neg, norm_one] at h1
      linarith
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Complex.exp_add, Complex.exp_add,
      Complex.exp_add, ← ih hge']
    have hexp2 : Complex.exp (2 * Complex.log (Phi^[N + 1] u0 / Phi^[N] u0)) =
        (Phi^[N + 1] u0 / Phi^[N] u0) ^ 2 := by
      have h2 : (2 : ℂ) * Complex.log (Phi^[N + 1] u0 / Phi^[N] u0) =
          Complex.log (Phi^[N + 1] u0 / Phi^[N] u0) +
            Complex.log (Phi^[N + 1] u0 / Phi^[N] u0) := by
        ring
      rw [h2, Complex.exp_add, Complex.exp_log hw_ne, sq]
    rw [hexp2]
    field_simp [hu0, huN0]

lemma norm_exp_sum_inv_le (N : ℕ) (u0 : ℂ) (hu0 : u0 ≠ 0)
    (hge : ∀ k < N, 8 ≤ ‖Phi^[k] u0‖) :
    ‖Complex.exp (∑ k ∈ Finset.range N, (Phi^[k] u0)⁻¹)‖ ≤
      (‖u0‖ ^ 2 / ‖Phi^[N] u0‖ ^ 2) *
        Real.exp (∑ k ∈ Finset.range N, 1 / ‖Phi^[k] u0‖ ^ 2) := by
  have htel := telescoping_exp_sum_inv N u0 hu0 hge
  have hN_ne : Phi^[N] u0 ≠ 0 := by
    cases N with
    | zero => simpa using hu0
    | succ m =>
      have hm := hge m (Nat.lt_succ_self m)
      have h1 := norm_Phi_div_sub_one_le hm
      rw [← Function.iterate_succ_apply' Phi m u0] at h1
      intro h0
      rw [h0, zero_div, zero_sub, norm_neg, norm_one] at h1
      linarith
  have hsol : Complex.exp (∑ k ∈ Finset.range N, (Phi^[k] u0)⁻¹) =
      (u0 ^ 2 / (Phi^[N] u0) ^ 2) *
        Complex.exp (∑ k ∈ Finset.range N,
          ((Phi^[k] u0)⁻¹ + 2 * Complex.log (Phi^[k + 1] u0 / Phi^[k] u0))) := by
    rw [← htel]
    field_simp [hu0, hN_ne]
  rw [hsol, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_exp]
  gcongr
  calc (∑ k ∈ Finset.range N,
          ((Phi^[k] u0)⁻¹ + 2 * Complex.log (Phi^[k + 1] u0 / Phi^[k] u0))).re
      = ∑ k ∈ Finset.range N,
          ((Phi^[k] u0)⁻¹ + 2 * Complex.log (Phi^[k + 1] u0 / Phi^[k] u0)).re := by
        simp [Complex.re_sum]
    _ ≤ ∑ k ∈ Finset.range N, 1 / ‖Phi^[k] u0‖ ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkN : k < N := Finset.mem_range.mp hk
        have hle := norm_inv_add_two_log_Phi_div_le (hge k hkN)
        rw [← Function.iterate_succ_apply' Phi k u0] at hle
        exact (Complex.re_le_norm _).trans hle

lemma sum_Ico_inv_tele (m0 K : ℕ) (hm0 : 2 ≤ m0) (hK : m0 ≤ K) :
    ∑ j ∈ Finset.Ico m0 K, ((1 : ℝ) / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) ≤
      1 / ((m0 - 1 : ℕ) : ℝ) := by
  have heq : ∀ n : ℕ,
      ∑ j ∈ Finset.Ico m0 (m0 + n), ((1 : ℝ) / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) =
        1 / ((m0 - 1 : ℕ) : ℝ) - 1 / ((m0 + n - 1 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hle : m0 ≤ m0 + n := Nat.le_add_right m0 n
      have hsucc : m0 + (n + 1) = (m0 + n) + 1 := by omega
      rw [hsucc, Finset.sum_Ico_succ_top hle, ih]
      have h1 : m0 + n + 1 - 1 = m0 + n := by omega
      rw [h1]
      cases n with
      | zero => simp
      | succ n =>
        have h2 : m0 + (n + 1) - 1 = m0 + n := by omega
        rw [h2]; ring
  have hKeq : K = m0 + (K - m0) := by omega
  rw [hKeq, heq (K - m0)]
  have : (0 : ℝ) ≤ 1 / ((m0 + (K - m0) - 1 : ℕ) : ℝ) := by positivity
  linarith

lemma sum_inv_sq_one_side (L : ℕ) (M : ℝ) (hM : 8 ≤ M) (a : ℕ → ℝ)
    (haM : ∀ j < L, M ≤ a j) (halin : ∀ j < L, (3 / 7 : ℝ) * (j : ℝ) ≤ a j) :
    ∑ j ∈ Finset.range L, 1 / (a j) ^ 2 ≤ 6 / M := by
  set m0 : ℕ := Nat.ceil ((7 / 3 : ℝ) * M) + 1
  have hm0_ge : (7 / 3 : ℝ) * M + 1 ≤ (m0 : ℝ) := by
    simp only [m0, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil ((7 / 3 : ℝ) * M)]
  have hm0_le : (m0 : ℝ) ≤ (7 / 3 : ℝ) * M + 2 := by
    simp only [m0, Nat.cast_add, Nat.cast_one]
    have hlt : ((Nat.ceil ((7 / 3 : ℝ) * M) : ℕ) : ℝ) < (7 / 3 : ℝ) * M + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hm0_ge2 : 2 ≤ m0 := by
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (m0 : ℝ))
  have hsplit :
      ∑ j ∈ Finset.range L, 1 / (a j) ^ 2 =
        ∑ j ∈ (Finset.range L).filter (· < m0), 1 / (a j) ^ 2 +
        ∑ j ∈ (Finset.range L).filter (fun j => ¬ j < m0), 1 / (a j) ^ 2 := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have hhead : ∑ j ∈ (Finset.range L).filter (· < m0), 1 / (a j) ^ 2 ≤ 3 / M := by
    calc ∑ j ∈ (Finset.range L).filter (· < m0), 1 / (a j) ^ 2
        ≤ ∑ _j ∈ (Finset.range L).filter (· < m0), 1 / M ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjL : j < L := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) (haM j hjL) 2)
      _ = (((Finset.range L).filter (· < m0)).card : ℝ) * (1 / M ^ 2) := by
          simp [Finset.sum_const]
      _ ≤ (m0 : ℝ) * (1 / M ^ 2) := by
          gcongr
          have hsub : (Finset.range L).filter (· < m0) ⊆ Finset.range m0 := by
            intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
          exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      _ ≤ ((7 / 3 : ℝ) * M + 2) * (1 / M ^ 2) := by gcongr
      _ ≤ 3 / M := by
          have hMpos : 0 < M := by linarith
          have : ((7 / 3 : ℝ) * M + 2) * (1 / M ^ 2) = (7 / 3 + 2 / M) / M := by
            field_simp
          rw [this]
          refine div_le_div_of_nonneg_right ?_ hMpos.le
          have : 2 / M ≤ 2 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM
          linarith
  have htail : ∑ j ∈ (Finset.range L).filter (fun j => ¬ j < m0), 1 / (a j) ^ 2 ≤ 3 / M := by
    have hsub : (Finset.range L).filter (fun j => ¬ j < m0) ⊆ Finset.Ico m0 (max L m0) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_Ico]
      exact ⟨by omega, lt_of_lt_of_le hx.1 (le_max_left _ _)⟩
    calc ∑ j ∈ (Finset.range L).filter (fun j => ¬ j < m0), 1 / (a j) ^ 2
        ≤ ∑ j ∈ (Finset.range L).filter (fun j => ¬ j < m0),
            (49 / 9 : ℝ) * (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_filter, Finset.mem_range] at hj
          have hjge : m0 ≤ j := by omega
          have hj2 : 2 ≤ j := le_trans hm0_ge2 hjge
          have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          have hjm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
          have hjm1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            linarith
          have ha_ge : (3 / 7 : ℝ) * (j : ℝ) ≤ a j := halin j hj.1
          calc 1 / (a j) ^ 2
              ≤ 1 / ((3 / 7 : ℝ) * (j : ℝ)) ^ 2 :=
                one_div_le_one_div_of_le (by positivity)
                  (pow_le_pow_left₀ (by positivity) ha_ge 2)
            _ = (49 / 9 : ℝ) * (1 / (j : ℝ) ^ 2) := by ring
            _ ≤ (49 / 9 : ℝ) * (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
                gcongr
                rw [hjm1, div_sub_div _ _ hjm1_pos.ne' hjpos.ne']
                have hnum : 1 * (j : ℝ) - ((j : ℝ) - 1) * 1 = 1 := by ring
                rw [hnum]
                exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ ≤ ∑ j ∈ Finset.Ico m0 (max L m0),
            (49 / 9 : ℝ) * (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_
          rw [Finset.mem_Ico] at hj
          have hj2 : 2 ≤ j := le_trans hm0_ge2 hj.1
          have hjm1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < j - 1)
          have hle : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
          have : (1 : ℝ) / (j : ℝ) ≤ 1 / ((j - 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le hjm1_pos hle
          nlinarith
      _ = (49 / 9 : ℝ) * ∑ j ∈ Finset.Ico m0 (max L m0),
            (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ (49 / 9 : ℝ) * (1 / ((m0 - 1 : ℕ) : ℝ)) := by
          gcongr; exact sum_Ico_inv_tele m0 (max L m0) hm0_ge2 (le_max_right _ _)
      _ ≤ 3 / M := by
          have hm1 : ((m0 - 1 : ℕ) : ℝ) = (m0 : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m0), Nat.cast_one]
          rw [hm1]
          have hge : (7 / 3 : ℝ) * M ≤ (m0 : ℝ) - 1 := by linarith
          have h1 : 1 / ((m0 : ℝ) - 1) ≤ 1 / ((7 / 3 : ℝ) * M) :=
            one_div_le_one_div_of_le (by positivity) hge
          calc (49 / 9 : ℝ) * (1 / ((m0 : ℝ) - 1))
              ≤ (49 / 9 : ℝ) * (1 / ((7 / 3 : ℝ) * M)) := by gcongr
            _ = (7 / 3 : ℝ) / M := by field_simp; ring
            _ ≤ 3 / M := div_le_div_of_nonneg_right (by norm_num) (by linarith)
  have hsum : 3 / M + 3 / M = 6 / M := by ring
  linarith

lemma sum_inv_sq_le (N : ℕ) (u0 : ℂ) {M : ℝ} (hM : 8 ≤ M)
    (hgeM : ∀ k < N, M ≤ ‖Phi^[k] u0‖) :
    ∑ k ∈ Finset.range N, 1 / ‖Phi^[k] u0‖ ^ 2 ≤ 12 / M := by
  have hge8 : ∀ k < N, 8 ≤ ‖Phi^[k] u0‖ := fun k hk => le_trans hM (hgeM k hk)
  have hdec : ∀ j k, j ≤ k → k < N →
      (Phi^[k] u0).re ≤ (Phi^[j] u0).re - (3 / 7 : ℝ) * ((k - j : ℕ) : ℝ) := by
    intro j k hjk hkN
    induction k with
    | zero =>
      have hj0 : j = 0 := by omega
      subst hj0; simp
    | succ k ih =>
      by_cases hjeq : j = k + 1
      · subst hjeq; simp
      · have hjk' : j ≤ k := by omega
        have hkN' : k < N := by omega
        have hstep := re_Phi_le (hge8 k hkN')
        rw [← Function.iterate_succ_apply' Phi k u0] at hstep
        have hsub : ((k + 1 - j : ℕ) : ℝ) = ((k - j : ℕ) : ℝ) + 1 := by
          have : k + 1 - j = (k - j) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hsub]
        linarith [ih hjk' hkN']
  by_cases hneg : ∃ k < N, (Phi^[k] u0).re ≤ 0
  · classical
    set k0 : ℕ := Nat.find hneg
    have hk0_spec : k0 < N ∧ (Phi^[k0] u0).re ≤ 0 := Nat.find_spec hneg
    have hk0_min : ∀ k < k0, 0 < (Phi^[k] u0).re := by
      intro k hk
      by_contra h
      push Not at h
      exact Nat.find_min hneg hk ⟨lt_trans hk hk0_spec.1, h⟩
    have hsplit :
        ∑ k ∈ Finset.range N, 1 / ‖Phi^[k] u0‖ ^ 2 =
          ∑ k ∈ Finset.range k0, 1 / ‖Phi^[k] u0‖ ^ 2 +
          ∑ k ∈ Finset.Ico k0 N, 1 / ‖Phi^[k] u0‖ ^ 2 := by
      have h1 := Finset.sum_Ico_consecutive (f := fun k => 1 / ‖Phi^[k] u0‖ ^ 2)
        (Nat.zero_le k0) hk0_spec.1.le
      rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at h1
      exact h1.symm
    rw [hsplit]
    have hleft : ∑ k ∈ Finset.range k0, 1 / ‖Phi^[k] u0‖ ^ 2 ≤ 6 / M := by
      rcases Nat.eq_zero_or_pos k0 with hk0z | hk0p
      · rw [hk0z]; simp; positivity
      · set k1 : ℕ := k0 - 1
        have hk0eq : k0 = k1 + 1 := by omega
        rw [hk0eq]
        have hrev :
            ∑ k ∈ Finset.range (k1 + 1), 1 / ‖Phi^[k] u0‖ ^ 2 =
              ∑ j ∈ Finset.range (k1 + 1), 1 / ‖Phi^[k1 - j] u0‖ ^ 2 := by
          rw [← Finset.sum_range_reflect (fun k => 1 / ‖Phi^[k] u0‖ ^ 2) (k1 + 1)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp
        rw [hrev]
        refine sum_inv_sq_one_side (k1 + 1) M hM (fun j => ‖Phi^[k1 - j] u0‖) ?_ ?_
        · intro j hj
          exact hgeM (k1 - j) (by omega)
        · intro j hj
          have h1 := hdec (k1 - j) k1 (Nat.sub_le k1 j) (by omega)
          have h2 : 0 < (Phi^[k1] u0).re := hk0_min k1 (by omega)
          have hsub : k1 - (k1 - j) = j := by omega
          rw [hsub] at h1
          have hre : (3 / 7 : ℝ) * (j : ℝ) ≤ (Phi^[k1 - j] u0).re := by linarith
          exact hre.trans (Complex.re_le_norm _)
    have hright : ∑ k ∈ Finset.Ico k0 N, 1 / ‖Phi^[k] u0‖ ^ 2 ≤ 6 / M := by
      have hshift :
          ∑ k ∈ Finset.Ico k0 N, 1 / ‖Phi^[k] u0‖ ^ 2 =
            ∑ j ∈ Finset.range (N - k0), 1 / ‖Phi^[k0 + j] u0‖ ^ 2 := by
        rw [Finset.sum_Ico_eq_sum_range]
      rw [hshift]
      refine sum_inv_sq_one_side (N - k0) M hM (fun j => ‖Phi^[k0 + j] u0‖) ?_ ?_
      · intro j hj
        exact hgeM (k0 + j) (by omega)
      · intro j hj
        have h1 := hdec k0 (k0 + j) (Nat.le_add_right k0 j) (by omega)
        have hsub : k0 + j - k0 = j := by omega
        rw [hsub] at h1
        have hre : (3 / 7 : ℝ) * (j : ℝ) ≤ -(Phi^[k0 + j] u0).re := by linarith [hk0_spec.2]
        calc (3 / 7 : ℝ) * (j : ℝ) ≤ -(Phi^[k0 + j] u0).re := hre
          _ ≤ |(Phi^[k0 + j] u0).re| := neg_le_abs _
          _ ≤ ‖Phi^[k0 + j] u0‖ := Complex.abs_re_le_norm _
    have hsum : 6 / M + 6 / M = 12 / M := by ring
    linarith
  · push Not at hneg
    cases N with
    | zero => simp; positivity
    | succ N1 =>
      have hrev :
          ∑ k ∈ Finset.range (N1 + 1), 1 / ‖Phi^[k] u0‖ ^ 2 =
            ∑ j ∈ Finset.range (N1 + 1), 1 / ‖Phi^[N1 - j] u0‖ ^ 2 := by
        rw [← Finset.sum_range_reflect (fun k => 1 / ‖Phi^[k] u0‖ ^ 2) (N1 + 1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [hrev]
      have h1 := sum_inv_sq_one_side (N1 + 1) M hM (fun j => ‖Phi^[N1 - j] u0‖)
        (fun j hj => hgeM (N1 - j) (by omega))
        (fun j hj => by
          have hd := hdec (N1 - j) N1 (Nat.sub_le N1 j) (by omega)
          have hp : 0 < (Phi^[N1] u0).re := hneg N1 (by omega)
          have hsub : N1 - (N1 - j) = j := by omega
          rw [hsub] at hd
          exact (by linarith : (3 / 7 : ℝ) * (j : ℝ) ≤ (Phi^[N1 - j] u0).re).trans
            (Complex.re_le_norm _))
      have h612 : 6 / M ≤ 12 / M := div_le_div_of_nonneg_right (by norm_num) (by linarith)
      linarith

/-! ### Module 3: Real and circle orbit lower bounds (`‖u_k‖ ≥ 8`) -/

noncomputable def R_seq (N : ℕ) (τ : ℝ) : ℝ :=
  (N : ℝ) / 2 - (1 / 6 : ℝ) * Real.log ((N : ℝ) / 2) + τ

noncomputable def r_seq (N : ℕ) (τ : ℝ) : ℝ := (R_seq N τ)⁻¹

noncomputable def A_real (x : ℝ) : ℝ := x + (1 / 6 : ℝ) * Real.log x

lemma R_seq_ge_half {N : ℕ} (hN : 20 ≤ N) {τ : ℝ} (hτ : 10 ≤ τ) :
    (9 / 10 : ℝ) * ((N : ℝ) / 2) ≤ R_seq N τ := by
  have hN2 : (10 : ℝ) ≤ (N : ℝ) / 2 := by
    have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog : Real.log ((N : ℝ) / 2) ≤ (N : ℝ) / 6 + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N : ℝ) / 2 / 3 by linarith)
    have h2 : Real.log ((N : ℝ) / 2) = Real.log ((N : ℝ) / 2 / 3) + Real.log 3 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]
      congr 1; ring
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (3 : ℝ) by norm_num)
      linarith
    linarith
  unfold R_seq
  linarith

lemma R_seq_pos {N : ℕ} (hN : 20 ≤ N) {τ : ℝ} (hτ : 10 ≤ τ) : 0 < R_seq N τ := by
  have h1 := R_seq_ge_half hN hτ
  have h2 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

lemma Phi_ofReal_eq (x : ℝ) : Phi (x : ℂ) = (((gR x⁻¹)⁻¹ : ℝ) : ℂ) := by
  simp only [Phi, gR]
  push_cast
  rfl

lemma gR_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < gR x := by
  unfold gR
  linarith [Real.one_lt_exp_iff.mpr hx]

lemma gR_iter_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < gR^[k] x := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact gR_pos_of_pos ih

lemma Phi_iter_ofReal_eq (k : ℕ) (x : ℝ) :
    Phi^[k] (x : ℂ) = (((gR^[k] x⁻¹)⁻¹ : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [Phi_ofReal_eq, inv_inv]

lemma abs_A_real_Phi_sub {x : ℝ} (hx : 8 ≤ x) :
    |A_real ((gR x⁻¹)⁻¹) - (A_real x - 1 / 2)| ≤ 1 / (4 * x ^ 2) := by
  set y : ℝ := (gR x⁻¹)⁻¹
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := inv_pos.mpr (gR_pos_of_pos (inv_pos.mpr hx0))
  have hPhi : Phi (x : ℂ) = (y : ℂ) := Phi_ofReal_eq x
  have hnx : ‖(x : ℂ)‖ = x := by simp [Complex.norm_real, abs_of_pos hx0]
  have hx8 : 8 ≤ ‖(x : ℂ)‖ := by rw [hnx]; exact hx
  have happrox : |y - (x - 1 / 2 + 1 / (12 * x))| ≤ 1 / (2 * x ^ 3) := by
    have h := norm_Phi_sub_approx hx8
    rw [hPhi, hnx] at h
    have hcast : (y : ℂ) - ((x : ℂ) - 1 / 2 + 1 / (12 * (x : ℂ))) =
        ((y - (x - 1 / 2 + 1 / (12 * x)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real] at h
    exact h
  set t : ℝ := y / x - 1
  have ht_le : |t| ≤ 1 / 10 := by
    have h := norm_Phi_div_sub_one_le hx8
    rw [hPhi] at h
    have hcast : (y : ℂ) / (x : ℂ) - 1 = (t : ℂ) := by simp [t]
    rw [hcast, Complex.norm_real] at h
    exact h
  have ht_pos : 0 < 1 + t := by linarith [(abs_le.mp ht_le).1]
  have hlog_eq : Real.log y - Real.log x = Real.log (1 + t) := by
    have : 1 + t = y / x := by simp [t]
    rw [this, Real.log_div hy0.ne' hx0.ne']
  have hlog_err : |Real.log (1 + t) - t| ≤ t ^ 2 * (1 - |t|)⁻¹ / 2 := by
    have h := Complex.norm_log_one_add_sub_self_le (z := (t : ℂ)) (by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
    have hcl : Complex.log (1 + (t : ℂ)) = (Real.log (1 + t) : ℂ) := by
      have : (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_log ht_pos.le]
    rw [hcl] at h
    have hcast : (Real.log (1 + t) : ℂ) - (t : ℂ) = ((Real.log (1 + t) - t : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Complex.norm_real] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have ht_shift : |t + 1 / (2 * x)| ≤ 1 / (2 * x ^ 4) + 1 / (12 * x ^ 2) := by
    have hEq : t + 1 / (2 * x) = (y - (x - 1 / 2 + 1 / (12 * x))) / x + 1 / (12 * x ^ 2) := by
      simp only [t]; field_simp [hx0.ne']; ring
    rw [hEq]
    calc |(y - (x - 1 / 2 + 1 / (12 * x))) / x + 1 / (12 * x ^ 2)|
        ≤ |(y - (x - 1 / 2 + 1 / (12 * x))) / x| + |1 / (12 * x ^ 2)| := abs_add_le _ _
      _ = |y - (x - 1 / 2 + 1 / (12 * x))| / x + 1 / (12 * x ^ 2) := by
          rw [abs_div, abs_of_pos hx0, abs_of_pos (show (0 : ℝ) < 1 / (12 * x ^ 2) by positivity)]
      _ ≤ (1 / (2 * x ^ 3)) / x + 1 / (12 * x ^ 2) := by gcongr
      _ = 1 / (2 * x ^ 4) + 1 / (12 * x ^ 2) := by ring
  have ht_abs : |t| ≤ 3 / (4 * x) := by
    have h1 : |t| ≤ |t + 1 / (2 * x)| + 1 / (2 * x) := by
      have hsub := abs_sub (t + 1 / (2 * x)) (1 / (2 * x))
      have h2 : t + 1 / (2 * x) - 1 / (2 * x) = t := by ring
      rw [h2, abs_of_pos (show (0 : ℝ) < 1 / (2 * x) by positivity)] at hsub
      exact hsub
    have hx2 : 64 ≤ x ^ 2 := by nlinarith
    have hx4 : 64 * x ^ 2 ≤ x ^ 4 := by
      have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      rw [this]; nlinarith
    have hA : 1 / (2 * x ^ 4) ≤ 1 / (12 * x ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hB : 1 / (12 * x ^ 2) ≤ 1 / (8 * x) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hC : 1 / (8 * x) + 1 / (8 * x) + 1 / (2 * x) = 3 / (4 * x) := by
      field_simp; ring
    linarith
  have hmain_id : A_real y - (A_real x - 1 / 2) =
      (y - (x - 1 / 2 + 1 / (12 * x))) + (1 / 6) * (Real.log (1 + t) - t) +
        (1 / 6) * (t + 1 / (2 * x)) := by
    unfold A_real
    have : (1 / 6 : ℝ) * (1 / (2 * x)) = 1 / (12 * x) := by ring
    linarith [hlog_eq]
  rw [hmain_id]
  have h1m : (1 - |t|)⁻¹ ≤ (10 / 9 : ℝ) := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have ht2 : t ^ 2 ≤ 9 / (16 * x ^ 2) := by
    have hsq := sq_le_sq'
      (by linarith [abs_nonneg t, show (0 : ℝ) ≤ 3 / (4 * x) by positivity]) ht_abs
    have hr : (3 / (4 * x)) ^ 2 = 9 / (16 * x ^ 2) := by ring
    simpa [sq_abs, hr] using hsq
  have hterm2 : |Real.log (1 + t) - t| ≤ 5 / (16 * x ^ 2) := by
    calc |Real.log (1 + t) - t|
        ≤ t ^ 2 * (1 - |t|)⁻¹ / 2 := hlog_err
      _ ≤ (9 / (16 * x ^ 2)) * (10 / 9) / 2 := by
          gcongr
          exact inv_nonneg.mpr (by linarith)
      _ = 5 / (16 * x ^ 2) := by ring
  have hx2 : 64 ≤ x ^ 2 := by nlinarith
  have hx3 : 8 * x ^ 2 ≤ x ^ 3 := by rw [pow_succ]; nlinarith
  have hx4 : 64 * x ^ 2 ≤ x ^ 4 := by
    have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    rw [this]; nlinarith
  have hE1 : 1 / (2 * x ^ 3) ≤ 1 / (16 * x ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hE3 : 1 / (2 * x ^ 4) ≤ 1 / (128 * x ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  calc |(y - (x - 1 / 2 + 1 / (12 * x))) + (1 / 6) * (Real.log (1 + t) - t) +
          (1 / 6) * (t + 1 / (2 * x))|
      ≤ |(y - (x - 1 / 2 + 1 / (12 * x))) + (1 / 6) * (Real.log (1 + t) - t)| +
          |(1 / 6) * (t + 1 / (2 * x))| := abs_add_le _ _
    _ ≤ (|y - (x - 1 / 2 + 1 / (12 * x))| + |(1 / 6) * (Real.log (1 + t) - t)|) +
          |(1 / 6) * (t + 1 / (2 * x))| := by gcongr; exact abs_add_le _ _
    _ = |y - (x - 1 / 2 + 1 / (12 * x))| + (1 / 6) * |Real.log (1 + t) - t| +
          (1 / 6) * |t + 1 / (2 * x)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    _ ≤ 1 / (16 * x ^ 2) + (1 / 6) * (5 / (16 * x ^ 2)) +
          (1 / 6) * (1 / (128 * x ^ 2) + 1 / (12 * x ^ 2)) := by linarith
    _ ≤ 1 / (4 * x ^ 2) := by
          have : 1 / (16 * x ^ 2) + (1 / 6) * (5 / (16 * x ^ 2)) +
              (1 / 6) * (1 / (128 * x ^ 2) + 1 / (12 * x ^ 2)) =
              (1 / 16 + 5 / 96 + 1 / 768 + 1 / 72) / x ^ 2 := by ring
          rw [this]
          have hle : (1 / 16 + 5 / 96 + 1 / 768 + 1 / 72 : ℝ) / x ^ 2 ≤ (1 / 4 : ℝ) / x ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith [show (1 / 4 : ℝ) / x ^ 2 = 1 / (4 * x ^ 2) by ring]

lemma real_orbit_ge (N : ℕ) (hN : 20 ≤ N) {τ : ℝ} (hτ : 10 ≤ τ) :
    ∀ k ≤ N, 8 ≤ (gR^[k] (r_seq N τ))⁻¹ := by
  have hRpos : 0 < R_seq N τ := R_seq_pos hN hτ
  have hrpos : 0 < r_seq N τ := inv_pos.mpr hRpos
  have hA0 : (N : ℝ) / 2 + τ - 1 / 10 ≤ A_real (R_seq N τ) := by
    unfold A_real R_seq
    have hN2pos : (0 : ℝ) < (N : ℝ) / 2 := by
      have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hratio : (9 / 10 : ℝ) ≤ R_seq N τ / ((N : ℝ) / 2) := by
      rw [le_div_iff₀ hN2pos]
      exact R_seq_ge_half hN hτ
    have hlog9 : (-1 / 5 : ℝ) ≤ Real.log (9 / 10) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
      have h2 : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    have hlog_diff : Real.log (R_seq N τ) - Real.log ((N : ℝ) / 2) =
        Real.log (R_seq N τ / ((N : ℝ) / 2)) :=
      (Real.log_div hRpos.ne' hN2pos.ne').symm
    have hlog_ge : (-1 / 5 : ℝ) ≤ Real.log (R_seq N τ / ((N : ℝ) / 2)) :=
      hlog9.trans (Real.log_le_log (by norm_num) hratio)
    unfold R_seq at hlog_diff hlog_ge
    linarith
  suffices hstrong : ∀ k ≤ N,
      8 ≤ (gR^[k] (r_seq N τ))⁻¹ ∧
      A_real (R_seq N τ) - (k : ℝ) / 2 -
        (1 / 4 : ℝ) * ∑ j ∈ Finset.range k, 1 / ((gR^[j] (r_seq N τ))⁻¹) ^ 2 ≤
          A_real ((gR^[k] (r_seq N τ))⁻¹) by
    exact fun k hk => (hstrong k hk).1
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkN
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, r_seq, inv_inv, Nat.cast_zero, zero_div, sub_zero,
        Finset.range_zero, Finset.sum_empty, mul_zero, le_refl, and_true]
      have := R_seq_ge_half hN hτ
      have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    | succ k =>
      have hklt : k < k + 1 := Nat.lt_succ_self k
      have hkN' : k ≤ N := by omega
      have hprev := ih k hklt hkN'
      have hstep := abs_A_real_Phi_sub hprev.1
      have hiter_eq : (gR^[k + 1] (r_seq N τ))⁻¹ = (gR ((gR^[k] (r_seq N τ))⁻¹)⁻¹)⁻¹ := by
        rw [Function.iterate_succ_apply', inv_inv]
      rw [← hiter_eq] at hstep
      have hA_ge :
          A_real (R_seq N τ) - ((k + 1 : ℕ) : ℝ) / 2 -
            (1 / 4 : ℝ) * ∑ j ∈ Finset.range (k + 1), 1 / ((gR^[j] (r_seq N τ))⁻¹) ^ 2 ≤
              A_real ((gR^[k + 1] (r_seq N τ))⁻¹) := by
        rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        have hlow := (abs_le.mp hstep).1
        have hmul : (1 / 4 : ℝ) * (1 / ((gR^[k] (r_seq N τ))⁻¹) ^ 2) =
            1 / (4 * ((gR^[k] (r_seq N τ))⁻¹) ^ 2) := by ring
        linarith [hprev.2]
      have hsum_le : ∑ j ∈ Finset.range (k + 1), 1 / ((gR^[j] (r_seq N τ))⁻¹) ^ 2 ≤ 3 / 2 := by
        have hPhi_eq : ∀ j ∈ Finset.range (k + 1),
            ((gR^[j] (r_seq N τ))⁻¹) = ‖Phi^[j] (R_seq N τ : ℂ)‖ := by
          intro j _
          rw [Phi_iter_ofReal_eq j (R_seq N τ)]
          simp only [r_seq, Complex.norm_real]
          exact (abs_of_pos (inv_pos.mpr (gR_iter_pos j hrpos))).symm
        have hge8 : ∀ j < k + 1, 8 ≤ ‖Phi^[j] (R_seq N τ : ℂ)‖ := by
          intro j hj
          rw [← hPhi_eq j (Finset.mem_range.mpr hj)]
          by_cases hjk : j = k
          · subst hjk; exact hprev.1
          · exact (ih j (by omega) (by omega)).1
        have hs := sum_inv_sq_le (k + 1) (R_seq N τ : ℂ) (M := 8) le_rfl hge8
        have heq_s : ∑ j ∈ Finset.range (k + 1), 1 / ((gR^[j] (r_seq N τ))⁻¹) ^ 2 =
            ∑ j ∈ Finset.range (k + 1), 1 / ‖Phi^[j] (R_seq N τ : ℂ)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hPhi_eq j hj]
        rw [heq_s]; linarith
      have hA_val : 9 ≤ A_real ((gR^[k + 1] (r_seq N τ))⁻¹) := by
        have hkN_r : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        linarith
      have hA8 : A_real 8 < 9 := by
        unfold A_real
        have : Real.log 8 ≤ 8 / 2 := by
          have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
          have h2 : Real.log 8 = Real.log (2 ^ 3) := by norm_num
          rw [h2, Real.log_pow]
          have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
        linarith
      have hpos_next : 0 < (gR^[k + 1] (r_seq N τ))⁻¹ :=
        inv_pos.mpr (gR_iter_pos (k + 1) hrpos)
      have hge8_next : 8 ≤ (gR^[k + 1] (r_seq N τ))⁻¹ := by
        by_contra hlt
        push Not at hlt
        have hmono : A_real ((gR^[k + 1] (r_seq N τ))⁻¹) ≤ A_real 8 := by
          unfold A_real
          have := Real.log_le_log hpos_next hlt.le
          linarith
        linarith
      exact ⟨hge8_next, hA_ge⟩

lemma circle_orbit_ge (N : ℕ) (hN : 20 ≤ N) {τ : ℝ} (hτ : 10 ≤ τ) (θ : ℝ) :
    ∀ k ≤ N,
      (Phi^[k] ((R_seq N τ : ℂ) * Complex.exp (-(θ : ℂ) * I)))⁻¹ =
        gC^[k] ((r_seq N τ : ℂ) * Complex.exp ((θ : ℂ) * I)) ∧
      8 ≤ ‖Phi^[k] ((R_seq N τ : ℂ) * Complex.exp (-(θ : ℂ) * I))‖ := by
  have hRpos : 0 < R_seq N τ := R_seq_pos hN hτ
  have hrpos : 0 < r_seq N τ := inv_pos.mpr hRpos
  set z0 : ℂ := (r_seq N τ : ℂ) * Complex.exp ((θ : ℂ) * I)
  set u0 : ℂ := (R_seq N τ : ℂ) * Complex.exp (-(θ : ℂ) * I)
  have hz0_norm : ‖z0‖ = r_seq N τ := by
    simp [z0, Complex.norm_exp_ofReal_mul_I, abs_of_pos hrpos]
  have hu0_inv : u0⁻¹ = z0 := by
    simp only [u0, z0, r_seq, mul_inv, Complex.ofReal_inv, ← Complex.exp_neg]
    ring_nf
  have hz0_ne : z0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hz0_norm; linarith
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simpa using hu0_inv, ?_⟩
    have : ‖u0‖ = R_seq N τ := by
      have : -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
      simp [u0, this, Complex.norm_exp_ofReal_mul_I, abs_of_pos hRpos]
    simp only [Function.iterate_zero, id_eq]
    rw [this]
    have h0 := real_orbit_ge N hN hτ 0 (Nat.zero_le N)
    simpa [r_seq] using h0
  | succ k ih =>
    intro hkN
    have hprev := ih (by omega)
    have hzk_ne : gC^[k] z0 ≠ 0 := by
      rw [← hprev.1]
      have hu_ne : Phi^[k] u0 ≠ 0 := by
        intro h; rw [h, norm_zero] at hprev; linarith [hprev.2]
      exact inv_ne_zero hu_ne
    have hzk_le : ‖gC^[k] z0‖ ≤ 1 / 8 := by
      have h1 : ‖gC^[k] z0‖ = ‖Phi^[k] u0‖⁻¹ := by rw [← hprev.1, norm_inv]
      rw [h1]
      exact (inv_le_comm₀ (by linarith [hprev.2]) (by norm_num)).mpr
        (by norm_num; linarith [hprev.2])
    have hstep_inv : (Phi^[k + 1] u0)⁻¹ = gC^[k + 1] z0 := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Phi, inv_inv, hprev.1, gC]
    have hnext_ne : gC^[k + 1] z0 ≠ 0 := by
      rw [Function.iterate_succ_apply', gC]
      exact exp_sub_one_ne_zero hzk_ne hzk_le
    have hnext_le : ‖gC^[k + 1] z0‖ ≤ 1 / 8 := by
      have h1 := norm_gC_iter_le_gR_iter (k + 1) z0
      rw [hz0_norm] at h1
      have h2 := real_orbit_ge N hN hτ (k + 1) hkN
      have hpos : 0 < gR^[k + 1] (r_seq N τ) := gR_iter_pos (k + 1) hrpos
      have h3 : gR^[k + 1] (r_seq N τ) ≤ 1 / 8 := by
        have h4 := inv_anti₀ (by norm_num : (0 : ℝ) < 8) h2
        rw [inv_inv] at h4
        linarith
      exact h1.trans h3
    have hnext_ge : 8 ≤ ‖Phi^[k + 1] u0‖ := by
      have h1 : ‖Phi^[k + 1] u0‖ = ‖gC^[k + 1] z0‖⁻¹ := by
        have := congrArg norm hstep_inv
        rw [norm_inv] at this
        rw [← this, inv_inv]
      rw [h1]
      have hpos : 0 < ‖gC^[k + 1] z0‖ := norm_pos_iff.mpr hnext_ne
      exact (le_inv_comm₀ (by norm_num) hpos).mpr (by norm_num; exact hnext_le)
    exact ⟨hstep_inv, hnext_ge⟩

/-! ### Module 4: Global `L^1` dominating bound -/

lemma im_orbit_lower_bound (N : ℕ) (u0 : ℂ) (hge : ∀ k < N, 8 ≤ ‖Phi^[k] u0‖)
    (hy0 : 4 ≤ |u0.im|) :
    ∀ k ≤ N, |u0.im| / 2 ≤ |(Phi^[k] u0).im| := by
  suffices hstrong : ∀ k ≤ N,
      |u0.im| * Real.exp (-(1 / 4 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2) ≤
        |(Phi^[k] u0).im| by
    intro k hk
    have hs := sum_inv_sq_le k u0 (M := 8) le_rfl (fun j hj => hge j (lt_of_lt_of_le hj hk))
    have hexp : (1 / 2 : ℝ) ≤
        Real.exp (-(1 / 4 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2) := by
      have h1 : -(3 / 8 : ℝ) ≤ -(1 / 4 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2 := by
        linarith
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(3 / 8 : ℝ)) := by
        have := Real.add_one_le_exp (-(3 / 8 : ℝ))
        linarith
      exact h2.trans (Real.exp_le_exp.mpr h1)
    calc |u0.im| / 2 = |u0.im| * (1 / 2) := by ring
      _ ≤ |u0.im| * Real.exp (-(1 / 4 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2) := by
          gcongr
      _ ≤ |(Phi^[k] u0).im| := hstrong k hk
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hkN
    have hprev := ih (by omega)
    have hsumk := sum_inv_sq_le k u0 (M := 8) le_rfl (fun j hj => hge j (by omega))
    have hexp_half : (1 / 2 : ℝ) ≤
        Real.exp (-(1 / 4 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2) := by
      have h1 : -(3 / 8 : ℝ) ≤ -(1 / 4 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2 := by
        linarith
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(3 / 8 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(3 / 8 : ℝ))]
      exact h2.trans (Real.exp_le_exp.mpr h1)
    have hyk_ge1 : 1 ≤ |(Phi^[k] u0).im| := by
      have : 2 ≤ |u0.im| * (1 / 2) := by linarith
      have : |u0.im| * (1 / 2) ≤ |(Phi^[k] u0).im| :=
        (mul_le_mul_of_nonneg_left hexp_half (abs_nonneg _)).trans hprev
      linarith
    set uk : ℂ := Phi^[k] u0
    have huk8 : 8 ≤ ‖uk‖ := hge k (by omega)
    have happ := norm_Phi_sub_approx huk8
    have him_diff : |(Phi uk).im - uk.im| ≤ |uk.im| * (7 / (48 * ‖uk‖ ^ 2)) := by
      have hrem : |((Phi uk) - (uk - 1 / 2 + 1 / (12 * uk))).im| ≤ 1 / (2 * ‖uk‖ ^ 3) :=
        (Complex.abs_im_le_norm _).trans happ
      have h12im : (1 / (12 * uk)).im = -uk.im / (12 * ‖uk‖ ^ 2) := by
        rw [one_div, mul_inv, Complex.mul_im]
        have hre12 : ((12 : ℂ)⁻¹).re = 1 / 12 := by simp [Complex.inv_re]
        have him12 : ((12 : ℂ)⁻¹).im = 0 := by simp [Complex.inv_im]
        rw [hre12, him12, Complex.inv_im, Complex.normSq_eq_norm_sq]
        ring
      have heq : (Phi uk).im - uk.im =
          ((Phi uk) - (uk - 1 / 2 + 1 / (12 * uk))).im + (1 / (12 * uk)).im := by
        simp; ring
      rw [heq]
      have h1 : |(1 / (12 * uk)).im| = |uk.im| / (12 * ‖uk‖ ^ 2) := by
        rw [h12im, abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 12 * ‖uk‖ ^ 2 by positivity)]
      have h2 : 1 / (2 * ‖uk‖ ^ 3) ≤ |uk.im| / (16 * ‖uk‖ ^ 2) := by
        have h8 : 16 * ‖uk‖ ^ 2 ≤ 2 * ‖uk‖ ^ 3 := by rw [pow_succ]; nlinarith
        have h3 : 1 / (2 * ‖uk‖ ^ 3) ≤ 1 / (16 * ‖uk‖ ^ 2) :=
          one_div_le_one_div_of_le (by positivity) h8
        have h4 : 1 / (16 * ‖uk‖ ^ 2) ≤ |uk.im| / (16 * ‖uk‖ ^ 2) :=
          div_le_div_of_nonneg_right hyk_ge1 (by positivity)
        linarith
      calc |((Phi uk) - (uk - 1 / 2 + 1 / (12 * uk))).im + (1 / (12 * uk)).im|
          ≤ |((Phi uk) - (uk - 1 / 2 + 1 / (12 * uk))).im| + |(1 / (12 * uk)).im| := abs_add_le _ _
        _ ≤ |uk.im| / (16 * ‖uk‖ ^ 2) + |uk.im| / (12 * ‖uk‖ ^ 2) := by linarith
        _ = |uk.im| * (7 / (48 * ‖uk‖ ^ 2)) := by ring
    have hstep_im : |uk.im| * (1 - 7 / (48 * ‖uk‖ ^ 2)) ≤ |(Phi uk).im| := by
      have := abs_sub_abs_le_abs_sub uk.im (Phi uk).im
      rw [abs_sub_comm] at this
      linarith
    have hexp_step : Real.exp (-(1 / (4 * ‖uk‖ ^ 2))) ≤ 1 - 7 / (48 * ‖uk‖ ^ 2) := by
      set d : ℝ := 1 / (4 * ‖uk‖ ^ 2)
      have hd_pos : 0 < d := by positivity
      have hd_le : d ≤ 1 / 256 := by
        have : 64 ≤ ‖uk‖ ^ 2 := by nlinarith
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hb := Real.exp_bound (x := -d) (by rw [abs_neg, abs_of_pos hd_pos]; linarith)
        (n := 2) (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hb
      have h1 : Real.exp (-d) - (1 + -d) ≤ |-d| ^ 2 * ((3 : ℝ) / 4) := by
        have hcoeff : ((Nat.succ 2 : ℕ) : ℝ) * ((2 : ℝ) * 2)⁻¹ = (3 : ℝ) / 4 := by norm_num
        linarith [(abs_le.mp hb).2]
      rw [abs_neg, abs_of_pos hd_pos] at h1
      have h2 : d ^ 2 * (3 / 4 : ℝ) ≤ (5 / 48 : ℝ) * (1 / ‖uk‖ ^ 2) := by
        have : d ^ 2 * (3 / 4 : ℝ) ≤ (1 / 256) * d * (3 / 4) := by nlinarith
        have hd_eq : d = (1 / 4 : ℝ) * (1 / ‖uk‖ ^ 2) := by simp [d]; ring
        linarith [show (0 : ℝ) ≤ 1 / ‖uk‖ ^ 2 by positivity]
      have hd_eq : d = (1 / 4 : ℝ) * (1 / ‖uk‖ ^ 2) := by simp [d]; ring
      have h7 : 7 / (48 * ‖uk‖ ^ 2) = (7 / 48 : ℝ) * (1 / ‖uk‖ ^ 2) := by ring
      linarith
    rw [Function.iterate_succ_apply' Phi k u0, Finset.sum_range_succ, mul_add, Real.exp_add,
      ← mul_assoc]
    have hrew : -(1 / 4 : ℝ) * (1 / ‖uk‖ ^ 2) = -(1 / (4 * ‖uk‖ ^ 2)) := by ring
    rw [hrew]
    calc |u0.im| * Real.exp (-(1 / 4 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2) *
            Real.exp (-(1 / (4 * ‖uk‖ ^ 2)))
        ≤ |uk.im| * Real.exp (-(1 / (4 * ‖uk‖ ^ 2))) := by
          gcongr
      _ ≤ |uk.im| * (1 - 7 / (48 * ‖uk‖ ^ 2)) := by
          gcongr
      _ ≤ |(Phi uk).im| := hstep_im

lemma global_integrand_bound (n : ℕ) {τ : ℝ} (hτ : 10 ≤ τ)
    (hn20 : 20 ≤ n) (hnτ : 4 * τ ≤ (n : ℝ)) (t : ℝ)
    (ht : |t| ≤ Real.pi * (n : ℝ) / 2) :
    ‖((2 / (n : ℝ) : ℂ) *
      ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I) *
        deriv (F (n + 1)) ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I))))‖
      ≤ 600 / (1 + t ^ 2) := by
  set N : ℕ := n + 2
  set θ : ℝ := 2 * t / (n : ℝ)
  have hN20 : 20 ≤ N := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hRpos : 0 < R_seq N τ := R_seq_pos hN20 hτ
  have hrpos : 0 < r_seq N τ := inv_pos.mpr hRpos
  have hR_le_n : R_seq N τ ≤ (n : ℝ) := by
    unfold R_seq
    have hlog0 : 0 ≤ Real.log ((N : ℝ) / 2) :=
      Real.log_nonneg (by
        have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
        linarith)
    have hN_eq : (N : ℝ) = (n : ℝ) + 2 := by simp [N]
    linarith
  have hR_ge : (9 / 20 : ℝ) * (n : ℝ) ≤ R_seq N τ := by
    have h1 := R_seq_ge_half hN20 hτ
    have hN_eq : (N : ℝ) = (n : ℝ) + 2 := by simp [N]
    linarith
  set z0 : ℂ := (r_seq N τ : ℂ) * Complex.exp ((θ : ℂ) * I)
  set u0 : ℂ := (R_seq N τ : ℂ) * Complex.exp (-(θ : ℂ) * I)
  have horb := circle_orbit_ge N hN20 hτ θ
  have hderiv_eq : deriv (F (n + 1)) z0 =
      Complex.exp (∑ k ∈ Finset.range N, (Phi^[k] u0)⁻¹) := by
    rw [deriv_F_eq_exp_sum]
    have hN1 : n + 1 + 1 = N := rfl
    rw [hN1]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    exact (horb k (le_of_lt (Finset.mem_range.mp hk))).1.symm
  have hlhs_norm :
      ‖((2 / (n : ℝ) : ℂ) * (z0 * deriv (F (n + 1)) z0))‖ =
        (2 / (n : ℝ)) * r_seq N τ * ‖deriv (F (n + 1)) z0‖ := by
    rw [norm_mul, norm_mul]
    have h1 : ‖(2 / (n : ℝ) : ℂ)‖ = 2 / (n : ℝ) := by
      have : (2 / (n : ℝ) : ℂ) = ((2 / (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : ‖z0‖ = r_seq N τ := by
      simp [z0, Complex.norm_exp_ofReal_mul_I, abs_of_pos hrpos]
    rw [h1, h2]; ring
  rw [hlhs_norm]
  by_cases hθ : Real.pi / 2 ≤ |θ|
  · -- Case 1: |θ| ≥ π/2, so u0.re ≤ 0 and all u_k.re ≤ 0
    have hθ_le_pi : |θ| ≤ Real.pi := by
      simp only [θ, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hn_pos]
      rw [div_le_iff₀ hn_pos]
      linarith
    have hcos_le : Real.cos θ ≤ 0 := by
      rw [← Real.cos_abs θ]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith)
    have hu0_re : u0.re ≤ 0 := by
      have : u0.re = R_seq N τ * Real.cos θ := by
        have h : -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
        have hu0' : u0 = (R_seq N τ : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I) := by
          simp only [u0, h]
        rw [hu0', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hRpos.le hcos_le
    have huk_re : ∀ k ≤ N, (Phi^[k] u0).re ≤ 0 := by
      intro k hk
      induction k with
      | zero => simpa using hu0_re
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have h1 := re_Phi_le (horb k (by omega)).2
        linarith [ih (by omega)]
    have hderiv_le1 : ‖deriv (F (n + 1)) z0‖ ≤ 1 := by
      rw [hderiv_eq, Complex.norm_exp]
      refine Real.exp_le_one_iff.mpr ?_
      rw [Complex.re_sum]
      refine Finset.sum_nonpos fun k hk => ?_
      have hkN : k ≤ N := le_of_lt (Finset.mem_range.mp hk)
      rw [Complex.inv_re]
      exact div_nonpos_of_nonpos_of_nonneg (huk_re k hkN) (Complex.normSq_nonneg _)
    have ht2_le : 1 + t ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have hpi : Real.pi < 3.2 := by linarith [Real.pi_lt_d2]
      have htab : |t| ≤ 1.6 * (n : ℝ) := by nlinarith
      have htsq : t ^ 2 ≤ (1.6 * (n : ℝ)) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg t]) htab
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      nlinarith
    calc (2 / (n : ℝ)) * r_seq N τ * ‖deriv (F (n + 1)) z0‖
        ≤ (2 / (n : ℝ)) * r_seq N τ * 1 := by gcongr
      _ = 2 / ((n : ℝ) * R_seq N τ) := by unfold r_seq; field_simp
      _ ≤ 2 / ((n : ℝ) * ((9 / 20 : ℝ) * (n : ℝ))) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          gcongr
      _ = (40 / 9 : ℝ) / (n : ℝ) ^ 2 := by ring
      _ ≤ 600 / (1 + t ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  · -- Case 2: |θ| < π/2
    push Not at hθ
    have hge8 : ∀ k < N, 8 ≤ ‖Phi^[k] u0‖ := fun k hk => (horb k (le_of_lt hk)).2
    have hu0_norm : ‖u0‖ = R_seq N τ := by
      have h : -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
      simp [u0, h, Complex.norm_exp_ofReal_mul_I, abs_of_pos hRpos]
    have hu0_ne : u0 ≠ 0 := by intro h; rw [h, norm_zero] at hu0_norm; linarith
    have hsum_le : ∑ k ∈ Finset.range N, 1 / ‖Phi^[k] u0‖ ^ 2 ≤ 3 / 2 := by
      have := sum_inv_sq_le N u0 (M := 8) le_rfl hge8
      linarith
    have hderiv_le : ‖deriv (F (n + 1)) z0‖ ≤
        (R_seq N τ ^ 2 / ‖Phi^[N] u0‖ ^ 2) * Real.exp (3 / 2) := by
      rw [hderiv_eq]
      calc ‖Complex.exp (∑ k ∈ Finset.range N, (Phi^[k] u0)⁻¹)‖
          ≤ (‖u0‖ ^ 2 / ‖Phi^[N] u0‖ ^ 2) *
              Real.exp (∑ k ∈ Finset.range N, 1 / ‖Phi^[k] u0‖ ^ 2) :=
            norm_exp_sum_inv_le N u0 hu0_ne hge8
        _ ≤ (R_seq N τ ^ 2 / ‖Phi^[N] u0‖ ^ 2) * Real.exp (3 / 2) := by
            rw [hu0_norm]; gcongr
    have huN_sq : (1 + t ^ 2) / 32 ≤ ‖Phi^[N] u0‖ ^ 2 := by
      have huN8 : 8 ≤ ‖Phi^[N] u0‖ := (horb N le_rfl).2
      by_cases ht8 : 8 ≤ |t|
      · have hsin_ge : (2 / Real.pi) * |θ| ≤ |Real.sin θ| := by
          have h1 := Real.mul_le_sin (abs_nonneg θ) hθ.le
          have hsin_eq : Real.sin |θ| = |Real.sin θ| := by
            rcases le_total 0 θ with h0 | h0
            · rw [abs_of_nonneg h0, abs_of_nonneg
                (Real.sin_nonneg_of_nonneg_of_le_pi h0
                  (by linarith [Real.pi_pos, abs_of_nonneg h0]))]
            · rw [abs_of_nonpos h0, Real.sin_neg]
              have hnn : 0 ≤ -Real.sin θ := by
                rw [← Real.sin_neg]
                exact Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
                  (by linarith [Real.pi_pos, abs_of_nonpos h0])
              rw [abs_of_nonpos (by linarith)]
          linarith
        have hu0_im : |u0.im| = R_seq N τ * |Real.sin θ| := by
          have h : -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
          have hu0' : u0 = (R_seq N τ : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I) := by
            simp only [u0, h]
          rw [hu0', Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.exp_ofReal_mul_I_im, Real.sin_neg, abs_mul, abs_neg, abs_of_pos hRpos]
        have hy0_ge : |t| / 2 ≤ |u0.im| := by
          rw [hu0_im]
          have hθ_abs : |θ| = 2 * |t| / (n : ℝ) := by
            simp only [θ, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos hn_pos]
          have hpi : Real.pi < 3.2 := by linarith [Real.pi_lt_d2]
          have hc : (1 / 2 : ℝ) ≤ (9 / 20 : ℝ) * (4 / Real.pi) := by
            rw [mul_div_assoc', le_div_iff₀ Real.pi_pos]
            linarith
          calc |t| / 2 = (1 / 2 : ℝ) * |t| := by ring
            _ ≤ ((9 / 20 : ℝ) * (4 / Real.pi)) * |t| := by gcongr
            _ = ((9 / 20 : ℝ) * (n : ℝ)) * ((2 / Real.pi) * (2 * |t| / (n : ℝ))) := by
                field_simp; ring
            _ ≤ R_seq N τ * ((2 / Real.pi) * |θ|) := by
                rw [hθ_abs]; gcongr
            _ ≤ R_seq N τ * |Real.sin θ| := by gcongr
        have hyN := im_orbit_lower_bound N u0 hge8 (by linarith) N le_rfl
        have huN_t : |t| / 4 ≤ ‖Phi^[N] u0‖ := by
          calc |t| / 4 = (|t| / 2) / 2 := by ring
            _ ≤ |u0.im| / 2 := by gcongr
            _ ≤ |(Phi^[N] u0).im| := hyN
            _ ≤ ‖Phi^[N] u0‖ := Complex.abs_im_le_norm _
        have hsq1 : 64 ≤ ‖Phi^[N] u0‖ ^ 2 := by nlinarith
        have hsq2 : t ^ 2 / 16 ≤ ‖Phi^[N] u0‖ ^ 2 := by
          have := sq_le_sq' (by linarith [abs_nonneg t, norm_nonneg (Phi^[N] u0)]) huN_t
          have hr : (|t| / 4) ^ 2 = t ^ 2 / 16 := by rw [div_pow, sq_abs]; norm_num
          linarith
        linarith
      · push Not at ht8
        have htsq : t ^ 2 ≤ 64 := by
          have h := sq_le_sq' (by linarith [abs_nonneg t]) ht8.le
          rw [sq_abs] at h
          linarith
        have hsq1 : 64 ≤ ‖Phi^[N] u0‖ ^ 2 := by nlinarith
        linarith
    have hexp32 : Real.exp (3 / 2 : ℝ) ≤ 6 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 7 / 4 := by
        have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 2) (by decide)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hb
        have h2 := (abs_le.mp hb).2
        norm_num at h2
        linarith
      have h3 : Real.exp (3 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by nlinarith
      rw [pow_succ]; nlinarith
    have hrR : r_seq N τ * R_seq N τ ^ 2 = R_seq N τ := by
      unfold r_seq; field_simp [hRpos.ne']
    calc (2 / (n : ℝ)) * r_seq N τ * ‖deriv (F (n + 1)) z0‖
        ≤ (2 / (n : ℝ)) * r_seq N τ * ((R_seq N τ ^ 2 / ‖Phi^[N] u0‖ ^ 2) * Real.exp (3 / 2)) := by
          gcongr
      _ = (2 * (r_seq N τ * R_seq N τ ^ 2) / (n : ℝ)) * Real.exp (3 / 2) / ‖Phi^[N] u0‖ ^ 2 := by
          ring
      _ = (2 * R_seq N τ / (n : ℝ)) * Real.exp (3 / 2) / ‖Phi^[N] u0‖ ^ 2 := by rw [hrR]
      _ ≤ (2 * (n : ℝ) / (n : ℝ)) * 6 / ((1 + t ^ 2) / 32) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) huN_sq
          gcongr
      _ = 384 / (1 + t ^ 2) := by
          field_simp [hn_pos.ne']; ring
      _ ≤ 600 / (1 + t ^ 2) := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-! ### Module 5: Half-plane orbit bounds, holomorphic limit `L_lim`, and DCT convergence -/

noncomputable def w_seq (N : ℕ) (s : ℂ) : ℂ :=
  (((N : ℝ) / 2 - (1 / 6 : ℝ) * Real.log ((N : ℝ) / 2) : ℝ) : ℂ) + s

noncomputable def U_seq (N : ℕ) (s : ℂ) : ℂ := Phi^[N] (w_seq N s)

noncomputable def L_seq (N : ℕ) (s : ℂ) : ℂ := gC^[N] ((w_seq N s)⁻¹)

lemma im_orbit_upper_bound (N : ℕ) (u0 : ℂ) (hge : ∀ k < N, 8 ≤ ‖Phi^[k] u0‖) :
    ∀ k ≤ N, |(Phi^[k] u0).im| ≤ (5 / 4 : ℝ) * |u0.im| + 1 := by
  suffices hstrong : ∀ k ≤ N,
      |(Phi^[k] u0).im| + 1 ≤
        (|u0.im| + 1) * Real.exp ((1 / 8 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2) by
    intro k hk
    have hs := sum_inv_sq_le k u0 (M := 8) le_rfl (fun j hj => hge j (lt_of_lt_of_le hj hk))
    have hexp : Real.exp ((1 / 8 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2) ≤ 5 / 4 := by
      have h1 : (1 / 8 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2 ≤ 3 / 16 := by linarith
      have h2 : Real.exp (3 / 16 : ℝ) ≤ 5 / 4 := by
        have hb := Real.exp_bound (x := (3 / 16 : ℝ)) (by norm_num) (n := 2) (by decide)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hb
        have h3 := (abs_le.mp hb).2
        norm_num at h3
        linarith
      exact (Real.exp_le_exp.mpr h1).trans h2
    have h := hstrong k hk
    have hmul : (|u0.im| + 1) *
        Real.exp ((1 / 8 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2) ≤
        (|u0.im| + 1) * (5 / 4) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    linarith
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hkN
    have hprev := ih (by omega)
    set uk : ℂ := Phi^[k] u0
    have huk8 : 8 ≤ ‖uk‖ := hge k (by omega)
    have happ := norm_Phi_sub_approx huk8
    have hstep : |(Phi uk).im| + 1 ≤ (|uk.im| + 1) * (1 + 1 / (8 * ‖uk‖ ^ 2)) := by
      have hrem : |((Phi uk) - (uk - 1 / 2 + 1 / (12 * uk))).im| ≤ 1 / (2 * ‖uk‖ ^ 3) :=
        (Complex.abs_im_le_norm _).trans happ
      have h12im : (1 / (12 * uk)).im = -uk.im / (12 * ‖uk‖ ^ 2) := by
        rw [one_div, mul_inv, Complex.mul_im]
        have hre12 : ((12 : ℂ)⁻¹).re = 1 / 12 := by simp [Complex.inv_re]
        have him12 : ((12 : ℂ)⁻¹).im = 0 := by simp [Complex.inv_im]
        rw [hre12, him12, Complex.inv_im, Complex.normSq_eq_norm_sq]
        ring
      have heq : (Phi uk).im - uk.im =
          ((Phi uk) - (uk - 1 / 2 + 1 / (12 * uk))).im + (1 / (12 * uk)).im := by
        simp; ring
      have hdiff : |(Phi uk).im - uk.im| ≤ (|uk.im| + 1) / (8 * ‖uk‖ ^ 2) := by
        rw [heq]
        have h1 : |(1 / (12 * uk)).im| = |uk.im| / (12 * ‖uk‖ ^ 2) := by
          rw [h12im, abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 12 * ‖uk‖ ^ 2 by positivity)]
        have h2 : 1 / (2 * ‖uk‖ ^ 3) ≤ 1 / (16 * ‖uk‖ ^ 2) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          rw [pow_succ]; nlinarith
        have h3 : |uk.im| / (12 * ‖uk‖ ^ 2) ≤ |uk.im| / (8 * ‖uk‖ ^ 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
        have h4 : 1 / (16 * ‖uk‖ ^ 2) ≤ 1 / (8 * ‖uk‖ ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have h5 : |uk.im| / (8 * ‖uk‖ ^ 2) + 1 / (8 * ‖uk‖ ^ 2) =
            (|uk.im| + 1) / (8 * ‖uk‖ ^ 2) := by
          ring
        calc |((Phi uk) - (uk - 1 / 2 + 1 / (12 * uk))).im + (1 / (12 * uk)).im|
            ≤ |((Phi uk) - (uk - 1 / 2 + 1 / (12 * uk))).im| + |(1 / (12 * uk)).im| :=
              abs_add_le _ _
          _ ≤ 1 / (16 * ‖uk‖ ^ 2) + |uk.im| / (12 * ‖uk‖ ^ 2) := by linarith
          _ ≤ 1 / (8 * ‖uk‖ ^ 2) + |uk.im| / (8 * ‖uk‖ ^ 2) := by linarith
          _ = (|uk.im| + 1) / (8 * ‖uk‖ ^ 2) := by ring
      have htri : |(Phi uk).im| - |uk.im| ≤ |(Phi uk).im - uk.im| := abs_sub_abs_le_abs_sub _ _
      have hr : (|uk.im| + 1) * (1 + 1 / (8 * ‖uk‖ ^ 2)) =
          |uk.im| + 1 + (|uk.im| + 1) / (8 * ‖uk‖ ^ 2) := by ring
      linarith
    have hexp_s : 1 + 1 / (8 * ‖uk‖ ^ 2) ≤ Real.exp (1 / (8 * ‖uk‖ ^ 2)) := by
      linarith [Real.add_one_le_exp (1 / (8 * ‖uk‖ ^ 2))]
    rw [Function.iterate_succ_apply' Phi k u0, Finset.sum_range_succ, mul_add, Real.exp_add,
      ← mul_assoc]
    have hrew : (1 / 8 : ℝ) * (1 / ‖uk‖ ^ 2) = 1 / (8 * ‖uk‖ ^ 2) := by ring
    rw [hrew]
    calc |(Phi uk).im| + 1
        ≤ (|uk.im| + 1) * (1 + 1 / (8 * ‖uk‖ ^ 2)) := hstep
      _ ≤ (|uk.im| + 1) * Real.exp (1 / (8 * ‖uk‖ ^ 2)) := by gcongr
      _ ≤ (|u0.im| + 1) *
            Real.exp ((1 / 8 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2) *
            Real.exp (1 / (8 * ‖uk‖ ^ 2)) := by gcongr

lemma B_complex_step {u : ℂ} (hu : 8 ≤ ‖u‖) :
    |((Phi u).re + (1 / 6 : ℝ) * Real.log ‖Phi u‖) -
      (u.re + (1 / 6 : ℝ) * Real.log ‖u‖ - 1 / 2)| ≤ 1 / (4 * ‖u‖ ^ 2) := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith
  have hPhi_ne : Phi u ≠ 0 := by
    have h1 := norm_Phi_div_sub_one_le hu
    intro h0; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at h1; linarith
  have hlog : Real.log ‖Phi u‖ - Real.log ‖u‖ = (Complex.log (Phi u / u)).re := by
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hPhi_ne)
      (norm_ne_zero_iff.mpr hu0)]
  have h12 : (1 / (12 * u)).re = (1 / 12 : ℝ) * (u⁻¹).re := by
    rw [one_div, mul_inv, Complex.mul_re]
    have hre12 : ((12 : ℂ)⁻¹).re = 1 / 12 := by simp [Complex.inv_re]
    have him12 : ((12 : ℂ)⁻¹).im = 0 := by simp [Complex.inv_im]
    rw [hre12, him12]; ring
  have hid : ((Phi u).re + (1 / 6 : ℝ) * Real.log ‖Phi u‖) -
      (u.re + (1 / 6 : ℝ) * Real.log ‖u‖ - 1 / 2) =
      (Phi u - (u - 1 / 2 + 1 / (12 * u))).re +
        (1 / 12 : ℝ) * (u⁻¹ + 2 * Complex.log (Phi u / u)).re := by
    have hre1 : (Phi u - (u - 1 / 2 + 1 / (12 * u))).re =
        (Phi u).re - u.re + 1 / 2 - (1 / (12 * u)).re := by simp; ring
    have hre2 : (u⁻¹ + 2 * Complex.log (Phi u / u)).re =
        (u⁻¹).re + 2 * (Complex.log (Phi u / u)).re := by simp
    rw [hre1, hre2, h12, ← hlog]
    ring
  rw [hid]
  have h1 : |(Phi u - (u - 1 / 2 + 1 / (12 * u))).re| ≤ 1 / (2 * ‖u‖ ^ 3) :=
    (Complex.abs_re_le_norm _).trans (norm_Phi_sub_approx hu)
  have h2 : |(u⁻¹ + 2 * Complex.log (Phi u / u)).re| ≤ 1 / ‖u‖ ^ 2 :=
    (Complex.abs_re_le_norm _).trans (norm_inv_add_two_log_Phi_div_le hu)
  have h3 : 1 / (2 * ‖u‖ ^ 3) ≤ 1 / (16 * ‖u‖ ^ 2) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [pow_succ]; nlinarith
  calc |(Phi u - (u - 1 / 2 + 1 / (12 * u))).re +
          (1 / 12 : ℝ) * (u⁻¹ + 2 * Complex.log (Phi u / u)).re|
      ≤ |(Phi u - (u - 1 / 2 + 1 / (12 * u))).re| +
          |(1 / 12 : ℝ) * (u⁻¹ + 2 * Complex.log (Phi u / u)).re| := abs_add_le _ _
    _ = |(Phi u - (u - 1 / 2 + 1 / (12 * u))).re| +
          (1 / 12 : ℝ) * |(u⁻¹ + 2 * Complex.log (Phi u / u)).re| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
    _ ≤ 1 / (16 * ‖u‖ ^ 2) + (1 / 12 : ℝ) * (1 / ‖u‖ ^ 2) := by linarith
    _ ≤ 1 / (4 * ‖u‖ ^ 2) := by
        have : 1 / (16 * ‖u‖ ^ 2) + (1 / 12 : ℝ) * (1 / ‖u‖ ^ 2) = (7 / 48 : ℝ) / ‖u‖ ^ 2 := by
          ring
        rw [this]
        have hle : (7 / 48 : ℝ) / ‖u‖ ^ 2 ≤ (1 / 4 : ℝ) / ‖u‖ ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith [show (1 / 4 : ℝ) / ‖u‖ ^ 2 = 1 / (4 * ‖u‖ ^ 2) by ring]

lemma halfplane_orbit_ge (N : ℕ) (hN : 20 ≤ N) {s : ℂ} (hs : 9.5 ≤ s.re) :
    ∀ k ≤ N,
      8 ≤ ‖Phi^[k] (w_seq N s)‖ ∧
      ‖s‖ / 6 ≤ ‖Phi^[k] (w_seq N s)‖ ∧
      (Phi^[k] (w_seq N s))⁻¹ = gC^[k] ((w_seq N s)⁻¹) := by
  set u0 : ℂ := w_seq N s
  have hu0_re : u0.re = R_seq N s.re := by simp [u0, w_seq, R_seq]
  have hu0_im : u0.im = s.im := by simp [u0, w_seq]
  have hR_ge : (9 / 10 : ℝ) * ((N : ℝ) / 2) ≤ u0.re := by
    rw [hu0_re]
    have hN2 : (10 : ℝ) ≤ (N : ℝ) / 2 := by
      have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hlog : Real.log ((N : ℝ) / 2) ≤ (N : ℝ) / 6 + 1 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N : ℝ) / 2 / 3 by linarith)
      have h2 : Real.log ((N : ℝ) / 2) = Real.log ((N : ℝ) / 2 / 3) + Real.log 3 := by
        rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
      have h3 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
      linarith
    unfold R_seq; linarith
  have hge_main : ∀ k ≤ N, 8 ≤ ‖Phi^[k] u0‖ ∧ ‖s‖ / 6 ≤ ‖Phi^[k] u0‖ := by
    by_cases him : 2 * s.re < |s.im|
    · -- Subcase A: |s.im| > 2 * s.re ≥ 19, so |u_k.im| ≥ |s.im| / 2 ≥ 9.5 > 8
      have hnorm_s : ‖s‖ ≤ (3 / 2 : ℝ) * |s.im| := by
        have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        rw [abs_of_pos (by linarith)] at h1
        linarith
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hkN
        have hge_prev : ∀ j < k, 8 ≤ ‖Phi^[j] u0‖ := fun j hj => (ih j hj (by omega)).1
        have hy0 : 4 ≤ |u0.im| := by rw [hu0_im]; linarith
        have hyk := im_orbit_lower_bound k u0 hge_prev hy0 k le_rfl
        rw [hu0_im] at hyk
        have hnorm_ge : |s.im| / 2 ≤ ‖Phi^[k] u0‖ := hyk.trans (Complex.abs_im_le_norm _)
        exact ⟨by linarith, by linarith⟩
    · -- Subcase B: |s.im| ≤ 2 * s.re, so max 8 (s.re / 2) ≤ (Phi^[k] u0).re
      push Not at him
      have hnorm_s : ‖s‖ ≤ 3 * s.re := by
        have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        rw [abs_of_pos (by linarith)] at h1
        linarith
      have hB0 : (N : ℝ) / 2 + s.re - 1 / 10 ≤ u0.re + (1 / 6 : ℝ) * Real.log ‖u0‖ := by
        have hN2pos : (0 : ℝ) < (N : ℝ) / 2 := by
          have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        have hu0_pos : 0 < u0.re := by linarith
        have hratio : (9 / 10 : ℝ) ≤ ‖u0‖ / ((N : ℝ) / 2) := by
          rw [le_div_iff₀ hN2pos]
          exact hR_ge.trans (Complex.re_le_norm u0)
        have hlog9 : (-1 / 5 : ℝ) ≤ Real.log (9 / 10) := by
          have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
          have h2 : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9 : ℝ) := by
            rw [← Real.log_inv]; norm_num
          linarith
        have hlog_ge : (-1 / 5 : ℝ) ≤ Real.log ‖u0‖ - Real.log ((N : ℝ) / 2) := by
          rw [← Real.log_div (lt_of_lt_of_le hu0_pos (Complex.re_le_norm u0)).ne' hN2pos.ne']
          exact hlog9.trans (Real.log_le_log (by norm_num) hratio)
        rw [hu0_re]; unfold R_seq; linarith
      suffices hstrong : ∀ k ≤ N,
          max 8 (s.re / 2) ≤ (Phi^[k] u0).re ∧
          (u0.re + (1 / 6 : ℝ) * Real.log ‖u0‖) - (k : ℝ) / 2 -
            (1 / 4 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖Phi^[j] u0‖ ^ 2 ≤
              (Phi^[k] u0).re + (1 / 6 : ℝ) * Real.log ‖Phi^[k] u0‖ by
        intro k hk
        have hre := (hstrong k hk).1
        have h8 : 8 ≤ ‖Phi^[k] u0‖ := (le_max_left _ _).trans (hre.trans (Complex.re_le_norm _))
        have hs6 : ‖s‖ / 6 ≤ ‖Phi^[k] u0‖ := by
          have : s.re / 2 ≤ ‖Phi^[k] u0‖ :=
            (le_max_right _ _).trans (hre.trans (Complex.re_le_norm _))
          linarith
        exact ⟨h8, hs6⟩
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hkN
        cases k with
        | zero =>
          simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_div, sub_zero,
            Finset.range_zero, Finset.sum_empty, mul_zero, le_refl, and_true]
          have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hre_ge_s : s.re ≤ u0.re := by
            rw [hu0_re]; unfold R_seq
            have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N : ℝ) / 2 by linarith)
            linarith
          exact max_le (by linarith) (by linarith)
        | succ k =>
          have hprev := ih k (Nat.lt_succ_self k) (by omega)
          have hge_prev : ∀ j < k + 1, 8 ≤ ‖Phi^[j] u0‖ := by
            intro j hj
            have hre := (ih j hj (by omega)).1
            exact (le_max_left _ _).trans (hre.trans (Complex.re_le_norm _))
          have hstep := B_complex_step (hge_prev k (Nat.lt_succ_self k))
          rw [← Function.iterate_succ_apply' Phi k u0] at hstep
          have hB_ge :
              (u0.re + (1 / 6 : ℝ) * Real.log ‖u0‖) - ((k + 1 : ℕ) : ℝ) / 2 -
                (1 / 4 : ℝ) * ∑ j ∈ Finset.range (k + 1), 1 / ‖Phi^[j] u0‖ ^ 2 ≤
                  (Phi^[k + 1] u0).re + (1 / 6 : ℝ) * Real.log ‖Phi^[k + 1] u0‖ := by
            rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
            have hlow := (abs_le.mp hstep).1
            have hmul : (1 / 4 : ℝ) * (1 / ‖Phi^[k] u0‖ ^ 2) = 1 / (4 * ‖Phi^[k] u0‖ ^ 2) := by
              ring
            linarith [hprev.2]
          have hsum_le := sum_inv_sq_le (k + 1) u0 (M := 8) le_rfl hge_prev
          have hB_val : s.re - 1 / 2 ≤
              (Phi^[k + 1] u0).re + (1 / 6 : ℝ) * Real.log ‖Phi^[k + 1] u0‖ := by
            have hkN_r : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
            linarith
          have him_up := im_orbit_upper_bound (k + 1) u0 hge_prev (k + 1) le_rfl
          rw [hu0_im] at him_up
          have hre_pos : 0 < (Phi^[k + 1] u0).re := by
            have happ := norm_Phi_sub_approx (hge_prev k (Nat.lt_succ_self k))
            rw [← Function.iterate_succ_apply' Phi k u0] at happ
            have hre_diff : |(Phi^[k + 1] u0 - (Phi^[k] u0 - 1 / 2 + 1 / (12 * Phi^[k] u0))).re| ≤
                1 / (2 * ‖Phi^[k] u0‖ ^ 3) := (Complex.abs_re_le_norm _).trans happ
            have h12 : |(1 / (12 * Phi^[k] u0)).re| ≤ 1 / (12 * ‖Phi^[k] u0‖) :=
              (Complex.abs_re_le_norm _).trans (by simp)
            have hk8 : 8 ≤ ‖Phi^[k] u0‖ := hge_prev k (Nat.lt_succ_self k)
            have hk2 : 64 ≤ ‖Phi^[k] u0‖ ^ 2 := by nlinarith
            have hk3 : 512 ≤ ‖Phi^[k] u0‖ ^ 3 := by rw [pow_succ]; nlinarith
            have h1 : 1 / (2 * ‖Phi^[k] u0‖ ^ 3) ≤ 1 / 1024 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            have h2 : 1 / (12 * ‖Phi^[k] u0‖) ≤ 1 / 96 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            have hlow := (abs_le.mp hre_diff).1
            have h12l := (abs_le.mp h12).1
            have hre_eq : (Phi^[k + 1] u0 - (Phi^[k] u0 - 1 / 2 + 1 / (12 * Phi^[k] u0))).re =
                (Phi^[k + 1] u0).re - (Phi^[k] u0).re + 1 / 2 - (1 / (12 * Phi^[k] u0)).re := by
              simp; ring
            rw [hre_eq] at hlow
            have hpk : 8 ≤ (Phi^[k] u0).re := (le_max_left _ _).trans hprev.1
            linarith
          have hre_next : max 8 (s.re / 2) ≤ (Phi^[k + 1] u0).re := by
            by_contra hlt
            push Not at hlt
            have hnorm_up : ‖Phi^[k + 1] u0‖ ≤ 4 * s.re := by
              have h1 : ‖Phi^[k + 1] u0‖ ≤ |(Phi^[k + 1] u0).re| + |(Phi^[k + 1] u0).im| :=
                Complex.norm_le_abs_re_add_abs_im _
              rw [abs_of_pos hre_pos] at h1
              have hmax_le : max 8 (s.re / 2) ≤ (9 / 10 : ℝ) * s.re :=
                max_le (by linarith) (by linarith)
              linarith
            have hnorm_pos : 0 < ‖Phi^[k + 1] u0‖ := lt_of_lt_of_le hre_pos (Complex.re_le_norm _)
            by_cases hs16 : s.re ≤ 16
            · have hlog64 : Real.log ‖Phi^[k + 1] u0‖ ≤ 6 := by
                have h1 : ‖Phi^[k + 1] u0‖ ≤ 64 := by linarith
                have h2 : Real.log (64 : ℝ) = Real.log ((2 : ℝ) ^ 6) := by norm_num
                calc Real.log ‖Phi^[k + 1] u0‖ ≤ Real.log 64 := Real.log_le_log hnorm_pos h1
                  _ = 6 * Real.log 2 := by rw [h2, Real.log_pow]; ring
                  _ ≤ 6 * 1 := by
                      gcongr
                      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
                  _ = 6 := by ring
              have hmax8 : max 8 (s.re / 2) = 8 := max_eq_left (by linarith)
              linarith
            · push Not at hs16
              have hlog_big : (1 / 6 : ℝ) * Real.log ‖Phi^[k + 1] u0‖ ≤ s.re / 2 - 1 := by
                have h1 : Real.log ‖Phi^[k + 1] u0‖ ≤ Real.log (4 * s.re) :=
                  Real.log_le_log hnorm_pos hnorm_up
                have h2 : Real.log (4 * s.re) = Real.log (s.re / 4) + Real.log 16 := by
                  rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
                have h3 : Real.log (s.re / 4) ≤ s.re / 4 - 1 :=
                  Real.log_le_sub_one_of_pos (by linarith)
                have h4 : Real.log (16 : ℝ) ≤ 4 := by
                  have : Real.log (16 : ℝ) = Real.log ((2 : ℝ) ^ 4) := by norm_num
                  rw [this, Real.log_pow]
                  have h2l := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
                  norm_num; linarith
                linarith
              have hmaxs : max 8 (s.re / 2) = s.re / 2 := max_eq_right (by linarith)
              linarith
          exact ⟨hre_next, hB_ge⟩
  intro k hkN
  refine ⟨(hge_main k hkN).1, (hge_main k hkN).2, ?_⟩
  clear hge_main
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Phi, inv_inv, hprev, gC]

lemma hasDerivAt_Phi {u : ℂ} (hu : 8 ≤ ‖u‖) :
    HasDerivAt Phi ((Phi u) ^ 2 / u ^ 2 * Complex.exp (u⁻¹)) u := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith
  have hzle : ‖u⁻¹‖ ≤ 1 / 8 := by
    rw [norm_inv]
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
  have hnez : Complex.exp (u⁻¹) - 1 ≠ 0 := exp_sub_one_ne_zero (inv_ne_zero hu0) hzle
  have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu0
  have h2 : HasDerivAt (fun w : ℂ => Complex.exp (w⁻¹) - 1)
      (Complex.exp (u⁻¹) * (-(u ^ 2)⁻¹)) u := by
    simpa using h1.cexp.sub_const (1 : ℂ)
  have h3 := h2.inv hnez
  refine h3.congr_deriv ?_
  unfold Phi
  field_simp [hu0, hnez]

lemma hasDerivAt_Phi_iter (N : ℕ) (u0 : ℂ) (hu0 : u0 ≠ 0)
    (hge : ∀ k < N, 8 ≤ ‖Phi^[k] u0‖) :
    HasDerivAt (Phi^[N])
      (((Phi^[N] u0) ^ 2 / u0 ^ 2) * Complex.exp (∑ k ∈ Finset.range N, (Phi^[k] u0)⁻¹)) u0 := by
  induction N with
  | zero =>
    simp only [Function.iterate_zero, Finset.range_zero, Finset.sum_empty, Complex.exp_zero,
      mul_one, id_eq]
    rw [div_self (pow_ne_zero 2 hu0)]
    exact hasDerivAt_id u0
  | succ N ih =>
    have hge' : ∀ k < N, 8 ≤ ‖Phi^[k] u0‖ := fun k hk => hge k (Nat.lt_succ_of_lt hk)
    have hN : 8 ≤ ‖Phi^[N] u0‖ := hge N (Nat.lt_succ_self N)
    have huN0 : Phi^[N] u0 ≠ 0 := by intro h; rw [h, norm_zero] at hN; linarith
    have h1 := ih hge'
    have h2 := hasDerivAt_Phi hN
    have hcomp : HasDerivAt (Phi ∘ Phi^[N]) _ u0 := h2.comp u0 h1
    have heq_fn : Phi ∘ Phi^[N] = Phi^[N + 1] := by
      funext w; exact (Function.iterate_succ_apply' Phi N w).symm
    rw [heq_fn] at hcomp
    convert hcomp using 1
    rw [Finset.sum_range_succ, Complex.exp_add, Function.iterate_succ_apply' Phi N u0]
    field_simp [hu0, huN0]

lemma norm_deriv_Phi_iter_le (N : ℕ) (u0 : ℂ) (hu0 : u0 ≠ 0)
    (hge : ∀ k < N, 8 ≤ ‖Phi^[k] u0‖) :
    ‖deriv (Phi^[N]) u0‖ ≤ 6 := by
  have hd := (hasDerivAt_Phi_iter N u0 hu0 hge).deriv
  rw [hd, telescoping_exp_sum_inv N u0 hu0 hge, Complex.norm_exp]
  have hre : (∑ k ∈ Finset.range N,
      ((Phi^[k] u0)⁻¹ + 2 * Complex.log (Phi^[k + 1] u0 / Phi^[k] u0))).re ≤ 3 / 2 := by
    rw [Complex.re_sum]
    calc ∑ k ∈ Finset.range N,
          ((Phi^[k] u0)⁻¹ + 2 * Complex.log (Phi^[k + 1] u0 / Phi^[k] u0)).re
        ≤ ∑ k ∈ Finset.range N, 1 / ‖Phi^[k] u0‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hle := norm_inv_add_two_log_Phi_div_le (hge k (Finset.mem_range.mp hk))
          rw [← Function.iterate_succ_apply' Phi k u0] at hle
          exact (Complex.re_le_norm _).trans hle
      _ ≤ 12 / 8 := sum_inv_sq_le N u0 (M := 8) le_rfl hge
      _ = 3 / 2 := by norm_num
  have hexp32 : Real.exp (3 / 2 : ℝ) ≤ 6 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 7 / 4 := by
      have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 2) (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hb
      have h2 := (abs_le.mp hb).2; norm_num at h2; linarith
    have h3 : Real.exp (3 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by nlinarith
    rw [pow_succ]; nlinarith
  exact (Real.exp_le_exp.mpr hre).trans hexp32

lemma norm_Phi_w_succ_sub_w_le (N : ℕ) (hN : 20 ≤ N) {s : ℂ} (hs : 9.5 ≤ s.re) :
    ‖Phi (w_seq (N + 1) s) - w_seq N s‖ ≤ (10 + ‖s‖ + Real.log (N : ℝ)) / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN20r : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set w1 : ℂ := w_seq (N + 1) s
  have hw1_re : (4 / 10 : ℝ) * (N : ℝ) ≤ w1.re := by
    have hN1 : 20 ≤ N + 1 := by omega
    have h1 := R_seq_ge_half hN1 (τ := 10) le_rfl
    have hw1eq : w1.re = R_seq (N + 1) s.re := by simp [w1, w_seq, R_seq]
    rw [hw1eq]
    have hRdiff : R_seq (N + 1) 10 - 1 / 2 ≤ R_seq (N + 1) s.re := by unfold R_seq; linarith
    have hN1r : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by simp
    linarith
  have hw1_ge : (4 / 10 : ℝ) * (N : ℝ) ≤ ‖w1‖ := hw1_re.trans (Complex.re_le_norm w1)
  have hw1_8 : 8 ≤ ‖w1‖ := by linarith
  have hw1_ne : w1 ≠ 0 := by intro h; rw [h, norm_zero] at hw1_8; linarith
  have hdiff_w : w1 - w_seq N s - 1 / 2 =
      ((-(1 / 6 : ℝ) * Real.log (1 + 1 / (N : ℝ)) : ℝ) : ℂ) := by
    simp only [w1, w_seq]
    have hN1r : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by simp
    have hlog_div : Real.log (((N + 1 : ℕ) : ℝ) / 2) - Real.log ((N : ℝ) / 2) =
        Real.log (1 + 1 / (N : ℝ)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; rw [hN1r]; field_simp
    have hcast :
        ((((N + 1 : ℕ) : ℝ) / 2 - (1 / 6 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) -
        (((N : ℝ) / 2 - (1 / 6 : ℝ) * Real.log ((N : ℝ) / 2) : ℝ) : ℂ) - 1 / 2 =
        ((-(1 / 6 : ℝ) * (Real.log (((N + 1 : ℕ) : ℝ) / 2) - Real.log ((N : ℝ) / 2)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [← hlog_div, ← hcast]; ring
  have hsplit : Phi w1 - w_seq N s =
      (Phi w1 - (w1 - 1 / 2 + 1 / (12 * w1))) +
      (((1 / (6 * (N : ℝ)) - (1 / 6 : ℝ) * Real.log (1 + 1 / (N : ℝ)) : ℝ) : ℂ)) +
      (1 / (12 * w1) - 1 / (6 * (N : ℂ))) := by
    have hsub : w1 - 1 / 2 - w_seq N s =
        ((-(1 / 6 : ℝ) * Real.log (1 + 1 / (N : ℝ)) : ℝ) : ℂ) := by
      linear_combination hdiff_w
    have hcast2 : (((1 / (6 * (N : ℝ)) - (1 / 6 : ℝ) * Real.log (1 + 1 / (N : ℝ)) : ℝ) : ℂ)) =
        1 / (6 * (N : ℂ)) + ((-(1 / 6 : ℝ) * Real.log (1 + 1 / (N : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast2]
    linear_combination hsub
  rw [hsplit]
  have hT1 : ‖Phi w1 - (w1 - 1 / 2 + 1 / (12 * w1))‖ ≤ 1 / (N : ℝ) ^ 2 := by
    calc ‖Phi w1 - (w1 - 1 / 2 + 1 / (12 * w1))‖
        ≤ 1 / (2 * ‖w1‖ ^ 3) := norm_Phi_sub_approx hw1_8
      _ ≤ 1 / (N : ℝ) ^ 2 := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h2 : (4 / 10 : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤ ‖w1‖ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hw1_ge 2
            linarith [show ((4 / 10 : ℝ) * (N : ℝ)) ^ 2 = (4 / 10 : ℝ) ^ 2 * (N : ℝ) ^ 2 by ring]
          have h3 : (4 / 10 : ℝ) ^ 3 * (N : ℝ) ^ 3 ≤ ‖w1‖ ^ 3 := by
            rw [pow_succ, pow_succ, pow_succ]
            nlinarith
          have : (20 : ℝ) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by rw [pow_succ]; nlinarith
          nlinarith
  have hT2 : ‖(((1 / (6 * (N : ℝ)) - (1 / 6 : ℝ) * Real.log (1 + 1 / (N : ℝ)) : ℝ) : ℂ))‖ ≤
      1 / (N : ℝ) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hinv_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    have hlog := Complex.norm_log_one_add_sub_self_le (z := ((1 / (N : ℝ) : ℝ) : ℂ)) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hinv_pos]
      rw [div_lt_one hNpos]; linarith)
    have hcl : Complex.log (1 + ((1 / (N : ℝ) : ℝ) : ℂ)) = (Real.log (1 + 1 / (N : ℝ)) : ℂ) := by
      have : (1 : ℂ) + ((1 / (N : ℝ) : ℝ) : ℂ) = ((1 + 1 / (N : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_log (by linarith)]
    rw [hcl] at hlog
    have hcast : (Real.log (1 + 1 / (N : ℝ)) : ℂ) - ((1 / (N : ℝ) : ℝ) : ℂ) =
        ((Real.log (1 + 1 / (N : ℝ)) - 1 / (N : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hlog
    simp only [abs_of_pos hinv_pos] at hlog
    have h1m : (1 - 1 / (N : ℝ))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by
        have : 1 / (N : ℝ) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hN20r
        linarith) (by norm_num)]
      have : 1 / (N : ℝ) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hN20r
      linarith
    have hrew : |1 / (6 * (N : ℝ)) - (1 / 6 : ℝ) * Real.log (1 + 1 / (N : ℝ))| =
        (1 / 6 : ℝ) * |Real.log (1 + 1 / (N : ℝ)) - 1 / (N : ℝ)| := by
      rw [show 1 / (6 * (N : ℝ)) - (1 / 6 : ℝ) * Real.log (1 + 1 / (N : ℝ)) =
        -(1 / 6 : ℝ) * (Real.log (1 + 1 / (N : ℝ)) - 1 / (N : ℝ)) by ring,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    rw [hrew]
    calc (1 / 6 : ℝ) * |Real.log (1 + 1 / (N : ℝ)) - 1 / (N : ℝ)|
        ≤ (1 / 6 : ℝ) * ((1 / (N : ℝ)) ^ 2 * (1 - 1 / (N : ℝ))⁻¹ / 2) := by gcongr
      _ ≤ (1 / 6 : ℝ) * ((1 / (N : ℝ)) ^ 2 * 2 / 2) := by gcongr
      _ = (1 / 6 : ℝ) / (N : ℝ) ^ 2 := by ring
      _ ≤ 1 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hT3 : ‖1 / (12 * w1) - 1 / (6 * (N : ℂ))‖ ≤ (8 + ‖s‖ + Real.log (N : ℝ)) / (N : ℝ) ^ 2 := by
    have hN0c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnum_eq : 1 / (12 * w1) - 1 / (6 * (N : ℂ)) =
        (((N : ℂ) / 2 - w1)) / (6 * (N : ℂ) * w1) := by
      field_simp [hw1_ne, hN0c]; ring
    rw [hnum_eq, norm_div, norm_mul, norm_mul]
    have hdiff_c : (N : ℂ) / 2 - w1 =
        ((((1 / 6 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / 2) - 1 / 2 : ℝ) : ℂ)) - s := by
      simp only [w1, w_seq]
      push_cast; ring
    have hlog_up : 0 ≤ Real.log (((N + 1 : ℕ) : ℝ) / 2) ∧
        Real.log (((N + 1 : ℕ) : ℝ) / 2) ≤ Real.log (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / 2 := by
        have : (20 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 ≤ N + 1)
        linarith
      have h2 : ((N + 1 : ℕ) : ℝ) / 2 ≤ (N : ℝ) := by
        have : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by simp
        linarith
      exact ⟨Real.log_nonneg h1, Real.log_le_log (by positivity) h2⟩
    have hnum_le : ‖(N : ℂ) / 2 - w1‖ ≤ 1 + Real.log (N : ℝ) + ‖s‖ := by
      rw [hdiff_c]
      calc ‖((((1 / 6 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / 2) - 1 / 2 : ℝ) : ℂ)) - s‖
          ≤ ‖((((1 / 6 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / 2) - 1 / 2 : ℝ) : ℂ))‖ + ‖s‖ :=
            norm_sub_le _ _
        _ = |(1 / 6 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / 2) - 1 / 2| + ‖s‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ((1 / 6 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / 2) + 1 / 2) + ‖s‖ := by
            gcongr
            rw [abs_le]
            constructor <;> linarith [hlog_up.1]
        _ ≤ 1 + Real.log (N : ℝ) + ‖s‖ := by linarith [hlog_up.1, hlog_up.2]
    have hden_ge : (N : ℝ) ^ 2 ≤ ‖(6 : ℂ)‖ * ‖(N : ℂ)‖ * ‖w1‖ := by
      have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
      have hNc : ‖(N : ℂ)‖ = (N : ℝ) := by simp
      rw [h6, hNc]
      nlinarith
    calc ‖(N : ℂ) / 2 - w1‖ / (‖(6 : ℂ)‖ * ‖(N : ℂ)‖ * ‖w1‖)
        ≤ (1 + Real.log (N : ℝ) + ‖s‖) / (N : ℝ) ^ 2 :=
          div_le_div₀ (by linarith [hlog_up.1, hlog_up.2, norm_nonneg s]) hnum_le
            (by positivity) hden_ge
      _ ≤ (8 + ‖s‖ + Real.log (N : ℝ)) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc ‖(Phi w1 - (w1 - 1 / 2 + 1 / (12 * w1))) +
          (((1 / (6 * (N : ℝ)) - (1 / 6 : ℝ) * Real.log (1 + 1 / (N : ℝ)) : ℝ) : ℂ)) +
          (1 / (12 * w1) - 1 / (6 * (N : ℂ)))‖
      ≤ ‖(Phi w1 - (w1 - 1 / 2 + 1 / (12 * w1))) +
          (((1 / (6 * (N : ℝ)) - (1 / 6 : ℝ) * Real.log (1 + 1 / (N : ℝ)) : ℝ) : ℂ))‖ +
          ‖1 / (12 * w1) - 1 / (6 * (N : ℂ))‖ := norm_add_le _ _
    _ ≤ (‖Phi w1 - (w1 - 1 / 2 + 1 / (12 * w1))‖ +
          ‖(((1 / (6 * (N : ℝ)) - (1 / 6 : ℝ) * Real.log (1 + 1 / (N : ℝ)) : ℝ) : ℂ))‖) +
          ‖1 / (12 * w1) - 1 / (6 * (N : ℂ))‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 1 / (N : ℝ) ^ 2 + 1 / (N : ℝ) ^ 2 + (8 + ‖s‖ + Real.log (N : ℝ)) / (N : ℝ) ^ 2 := by
        linarith
    _ = (10 + ‖s‖ + Real.log (N : ℝ)) / (N : ℝ) ^ 2 := by ring

lemma norm_L_seq_succ_sub_le (N : ℕ) (hN : 20 ≤ N) {s : ℂ} (hs : 9.8 ≤ s.re)
    (hbig : 4 * (10 + ‖s‖ + Real.log (N : ℝ)) ≤ (N : ℝ) ^ 2) :
    ‖L_seq (N + 1) s - L_seq N s‖ ≤ (10 + ‖s‖ + Real.log (N : ℝ)) / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hstep_dist := norm_Phi_w_succ_sub_w_le N hN (s := s) (by linarith)
  have hdist_le : ‖Phi (w_seq (N + 1) s) - w_seq N s‖ ≤ 1 / 4 := by
    have : (10 + ‖s‖ + Real.log (N : ℝ)) / (N : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact hstep_dist.trans this
  have hball_deriv : ∀ u ∈ Metric.closedBall (w_seq N s) (1 / 4),
      DifferentiableAt ℂ (Phi^[N]) u ∧ ‖deriv (Phi^[N]) u‖ ≤ 6 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    set s' : ℂ := s + (u - w_seq N s)
    have hu_eq : u = w_seq N s' := by simp [s', w_seq]; ring
    have hs'_re : 9.5 ≤ s'.re := by
      have hre : |(u - w_seq N s).re| ≤ 1 / 4 := (Complex.abs_re_le_norm _).trans hu
      have hlow := (abs_le.mp hre).1
      simp only [s', Complex.add_re]
      linarith
    have horb := halfplane_orbit_ge N hN hs'_re
    rw [← hu_eq] at horb
    have hu0_ne : u ≠ 0 := by
      have h8 := (horb 0 (Nat.zero_le N)).1
      simp only [Function.iterate_zero, id_eq] at h8
      intro h0; rw [h0, norm_zero] at h8; linarith
    have hge8 : ∀ k < N, 8 ≤ ‖Phi^[k] u‖ := fun k hk => (horb k (le_of_lt hk)).1
    exact ⟨(hasDerivAt_Phi_iter N u hu0_ne hge8).differentiableAt,
      norm_deriv_Phi_iter_le N u hu0_ne hge8⟩
  have hU_diff : ‖U_seq (N + 1) s - U_seq N s‖ ≤
      6 * ((10 + ‖s‖ + Real.log (N : ℝ)) / (N : ℝ) ^ 2) := by
    have hU1 : U_seq (N + 1) s = Phi^[N] (Phi (w_seq (N + 1) s)) := by
      unfold U_seq; rw [Function.iterate_succ_apply]
    rw [hU1, U_seq]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hball_deriv u hu).1)
      (fun u hu => (hball_deriv u hu).2)
      (convex_closedBall (w_seq N s) (1 / 4))
      (Metric.mem_closedBall_self (by norm_num))
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist_le)
    exact hmvt.trans (mul_le_mul_of_nonneg_left hstep_dist (by norm_num))
  have horbN := halfplane_orbit_ge N hN (s := s) (by linarith) N le_rfl
  have horbN1 := halfplane_orbit_ge (N + 1) (by omega) (s := s) (by linarith) (N + 1) le_rfl
  have hLN : L_seq N s = (U_seq N s)⁻¹ := horbN.2.2.symm
  have hLN1 : L_seq (N + 1) s = (U_seq (N + 1) s)⁻¹ := horbN1.2.2.symm
  have hUN_ge : 8 ≤ ‖U_seq N s‖ := horbN.1
  have hUN1_ge : 8 ≤ ‖U_seq (N + 1) s‖ := horbN1.1
  have hUN_ne : U_seq N s ≠ 0 := by intro h; rw [h, norm_zero] at hUN_ge; linarith
  have hUN1_ne : U_seq (N + 1) s ≠ 0 := by intro h; rw [h, norm_zero] at hUN1_ge; linarith
  rw [hLN1, hLN]
  have hinv_sub : (U_seq (N + 1) s)⁻¹ - (U_seq N s)⁻¹ =
      -(U_seq (N + 1) s - U_seq N s) / (U_seq (N + 1) s * U_seq N s) := by
    field_simp [hUN_ne, hUN1_ne]; ring
  rw [hinv_sub, norm_div, norm_neg, norm_mul]
  calc ‖U_seq (N + 1) s - U_seq N s‖ / (‖U_seq (N + 1) s‖ * ‖U_seq N s‖)
      ≤ (6 * ((10 + ‖s‖ + Real.log (N : ℝ)) / (N : ℝ) ^ 2)) / (8 * 8) := by
        exact div_le_div₀ (by positivity) hU_diff (by norm_num) (by nlinarith)
    _ ≤ (10 + ‖s‖ + Real.log (N : ℝ)) / (N : ℝ) ^ 2 := by
        have hnn : 0 ≤ (10 + ‖s‖ + Real.log (N : ℝ)) / (N : ℝ) ^ 2 := by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
          positivity
        linarith

noncomputable def L_diff : ℕ → ℂ → ℂ
  | 0, s => L_seq 0 s
  | k + 1, s => L_seq (k + 1) s - L_seq k s

noncomputable def L_lim (s : ℂ) : ℂ := ∑' k, L_diff k s

lemma sum_L_diff_eq (N : ℕ) (s : ℂ) : ∑ k ∈ Finset.range (N + 1), L_diff k s = L_seq N s := by
  induction N with
  | zero => simp [L_diff]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, L_diff]; ring

def Omega : Set ℂ := {s : ℂ | 9.8 < s.re}

lemma isOpen_Omega : IsOpen Omega :=
  isOpen_lt continuous_const Complex.continuous_re

lemma hasDerivAt_L_seq_of_ne_zero (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hw : w_seq N s ≠ 0) :
    HasDerivAt (L_seq N) (-(w_seq N s)⁻¹ ^ 2 * deriv (F (N - 1)) ((w_seq N s)⁻¹)) s := by
  have hfn : L_seq N = fun w => F (N - 1) ((w_seq N w)⁻¹) - 1 := by
    funext w
    unfold L_seq
    rw [F_sub_one_eq_iter, Nat.sub_add_cancel hN]
  rw [hfn]
  have hw_deriv : HasDerivAt (w_seq N) 1 s := by
    unfold w_seq
    simpa using (hasDerivAt_id s).const_add
      ((((N : ℝ) / 2 - (1 / 6 : ℝ) * Real.log ((N : ℝ) / 2) : ℝ) : ℂ))
  have hinv : HasDerivAt (fun w => (w_seq N w)⁻¹) (-(w_seq N s)⁻¹ ^ 2) s := by
    refine (hw_deriv.inv hw).congr_deriv ?_
    field_simp [hw]
  have hF : HasDerivAt (F (N - 1)) (deriv (F (N - 1)) ((w_seq N s)⁻¹)) ((w_seq N s)⁻¹) :=
    (differentiable_F (N - 1) ((w_seq N s)⁻¹)).hasDerivAt
  have hc := (hF.comp s hinv).sub_const (1 : ℂ)
  refine hc.congr_deriv ?_
  ring

lemma hasDerivAt_L_seq (N : ℕ) (hN : 20 ≤ N) {s : ℂ} (hs : 9.5 ≤ s.re) :
    HasDerivAt (L_seq N)
      (-(w_seq N s)⁻¹ ^ 2 * Complex.exp (∑ k ∈ Finset.range N, (Phi^[k] (w_seq N s))⁻¹)) s := by
  have horb := halfplane_orbit_ge N hN hs
  have hw0_ge : 8 ≤ ‖w_seq N s‖ := by simpa using (horb 0 (Nat.zero_le N)).1
  have hw0_ne : w_seq N s ≠ 0 := by intro h; rw [h, norm_zero] at hw0_ge; linarith
  have h := hasDerivAt_L_seq_of_ne_zero N (by omega) hw0_ne
  convert h using 1
  rw [deriv_F_eq_exp_sum, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  exact (horb k (le_of_lt (Finset.mem_range.mp hk))).2.2

lemma differentiableOn_L_seq (N : ℕ) (hN : 20 ≤ N) : DifferentiableOn ℂ (L_seq N) Omega := by
  intro s hs
  have hs_re : 9.8 < s.re := hs
  exact (hasDerivAt_L_seq N hN (by linarith)).differentiableAt.differentiableWithinAt

lemma summable_bound_aux (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else (C + Real.log (k : ℝ)) / (k : ℝ) ^ 2) := by
  have hsum_rpow : Summable (fun k : ℕ => (C + 2) * ((k : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    have hs : Summable (fun k : ℕ => ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using hs.mul_left (C + 2)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsum_rpow
  · split_ifs with hk
    · exact le_rfl
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
      have hlog0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
      positivity
  · split_ifs with hk
    · positivity
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
      have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk_pos)
        have h2 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
          rw [Real.log_sqrt hk_pos.le]; ring
        linarith
      have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk1
      have hnum : C + Real.log (k : ℝ) ≤ (C + 2) * Real.sqrt (k : ℝ) := by nlinarith
      have hrpow : (k : ℝ) ^ (-(3 / 2 : ℝ)) = Real.sqrt (k : ℝ) / (k : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_rpow, show (k : ℝ) ^ (2 : ℕ) = (k : ℝ) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_sub hk_pos]
        norm_num
      rw [hrpow, mul_div_assoc']
      exact div_le_div_of_nonneg_right hnum (by positivity)

lemma tendstoLocallyUniformlyOn_L_seq :
    TendstoLocallyUniformlyOn L_seq L_lim atTop Omega := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Omega]
  intro K hK_sub hK_comp
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ s ∈ K, ‖s‖ ≤ R := by
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max R 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hR hs
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  set u : ℕ → ℝ := fun k =>
    if k = 0 then 0 else ((10 + R) + Real.log ((k - 1 : ℕ) : ℝ)) / ((k - 1 : ℕ) : ℝ) ^ 2
  have hu_sum : Summable u := by
    have hs := summable_bound_aux (10 + R) (by linarith [hR.1])
    rw [← summable_nat_add_iff 1]
    refine hs.congr fun k => ?_
    by_cases hk : k = 0
    · subst hk; simp [u]
    · simp [u, hk]
  have hev : ∀ᶠ k in atTop, ∀ s ∈ K, ‖L_diff k s‖ ≤ u k := by
    filter_upwards [Filter.eventually_ge_atTop
      (max 21 (Nat.ceil (4 * (11 + R)) + 2))] with k hk s hs
    have hk21 : 21 ≤ k := le_trans (le_max_left _ _) hk
    set N : ℕ := k - 1
    have hkeq : k = N + 1 := by omega
    have hN20 : 20 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNR : 4 * (11 + R) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (4 * (11 + R)) + 2 ≤ k := le_trans (le_max_right _ _) hk
      have h2 : Nat.ceil (4 * (11 + R)) ≤ N := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
    have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hNpos]
    have hbig : 4 * (10 + ‖s‖ + Real.log (N : ℝ)) ≤ (N : ℝ) ^ 2 := by
      have hsR : ‖s‖ ≤ R := hR.2 s hs
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
      nlinarith
    have hs_re : 9.8 ≤ s.re := le_of_lt (hK_sub hs)
    have hdiff_le := norm_L_seq_succ_sub_le N hN20 hs_re hbig
    rw [hkeq, L_diff]
    have hu_eq : u (N + 1) = (10 + R + Real.log (N : ℝ)) / (N : ℝ) ^ 2 := by
      simp [u]
    rw [hu_eq]
    have hsR : ‖s‖ ≤ R := hR.2 s hs
    exact hdiff_le.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have htsum := tendstoUniformlyOn_tsum_nat_eventually hu_sum hev
  intro v hv
  have h1 := (Filter.tendsto_add_atTop_nat 1).eventually (htsum v hv)
  refine h1.mono fun N hN s hs => ?_
  simpa [L_lim, sum_L_diff_eq] using hN s hs

lemma differentiableOn_L_lim : DifferentiableOn ℂ L_lim Omega := by
  refine tendstoLocallyUniformlyOn_L_seq.differentiableOn ?_ isOpen_Omega
  filter_upwards [Filter.eventually_ge_atTop 20] with N hN
  exact differentiableOn_L_seq N hN

lemma tendstoLocallyUniformlyOn_deriv_L_seq :
    TendstoLocallyUniformlyOn (fun N => deriv (L_seq N)) (deriv L_lim) atTop Omega := by
  refine tendstoLocallyUniformlyOn_L_seq.deriv ?_ isOpen_Omega
  filter_upwards [Filter.eventually_ge_atTop 20] with N hN
  exact differentiableOn_L_seq N hN

lemma continuousOn_deriv_L_lim : ContinuousOn (deriv L_lim) Omega := by
  have hcd : DifferentiableOn ℂ (deriv L_lim) Omega :=
    differentiableOn_L_lim.deriv isOpen_Omega
  exact hcd.continuousOn

lemma tendsto_pointwise_integrand {τ : ℝ} (hτ : 10 ≤ τ) (t : ℝ) :
    Tendsto (fun n : ℕ =>
      ((2 / (n : ℝ) : ℂ) *
        ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I) *
          deriv (F (n + 1))
            ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I)))))
      atTop (𝓝 (-deriv L_lim ((τ : ℂ) - (t : ℂ) * I))) := by
  set s0 : ℂ := (τ : ℂ) - (t : ℂ) * I
  have hs0 : s0 ∈ Omega := by
    change 9.8 < s0.re
    simp [s0]; linarith
  set s_n : ℕ → ℂ := fun n =>
    (R_seq (n + 2) τ : ℂ) * Complex.exp (-((2 * t / (n : ℝ) : ℝ) : ℂ) * I) -
      ((((n + 2 : ℕ) : ℝ) / 2 - (1 / 6 : ℝ) * Real.log (((n + 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ)
  have hR_div_half : Tendsto (fun n : ℕ => R_seq (n + 2) τ / ((n : ℝ) / 2)) atTop (𝓝 1) := by
    have hlog_div : Tendsto (fun n : ℕ => Real.log (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ) / 2)) atTop atTop := by
        have : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        refine Filter.Tendsto.atTop_div_const (by norm_num) ?_
        simpa using this.atTop_add tendsto_const_nhds
      have h3 : Tendsto (fun n : ℕ =>
          Real.log (((n + 2 : ℕ) : ℝ) / 2) / (((n + 2 : ℕ) : ℝ) / 2)) atTop (𝓝 0) :=
        h1.comp h2
      have h4 : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_atTop_nhds_zero_nat
        have hrew : (fun n : ℕ => (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ)) =ᶠ[atTop]
            (fun n : ℕ => 1 / 2 + 1 / (n : ℝ)) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hn0]
        have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 / 2 + 0)) :=
          tendsto_const_nhds.add hinv
        simpa using hlim.congr' hrew.symm
      have hprod := h3.mul h4
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hne : (((n + 2 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
      field_simp [hne]
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hrew : (fun n : ℕ => R_seq (n + 2) τ / ((n : ℝ) / 2)) =ᶠ[atTop]
        (fun n : ℕ => 1 + (2 + 2 * τ) * (1 / (n : ℝ)) -
          (1 / 3 : ℝ) * (Real.log (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      unfold R_seq; push_cast; field_simp [hn0]; ring
    have hlim : Tendsto (fun n : ℕ => 1 + (2 + 2 * τ) * (1 / (n : ℝ)) -
        (1 / 3 : ℝ) * (Real.log (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ))) atTop
        (𝓝 (1 + (2 + 2 * τ) * 0 - (1 / 3 : ℝ) * 0)) :=
      (tendsto_const_nhds.add (hinv.const_mul _)).sub (hlog_div.const_mul _)
    simpa using hlim.congr' hrew.symm
  have hs_n_tendsto : Tendsto s_n atTop (𝓝 s0) := by
    have hre : Tendsto (fun n : ℕ => (s_n n).re) atTop (𝓝 τ) := by
      have hcos_err : Tendsto (fun n : ℕ => R_seq (n + 2) τ * (Real.cos (2 * t / (n : ℝ)) - 1))
          atTop (𝓝 0) := by
        have hzero : Tendsto (fun n : ℕ => 2 * t ^ 2 * (1 / (n : ℝ))) atTop (𝓝 0) := by
          have h1 := tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 * t ^ 2)
          rw [mul_zero] at h1
          exact h1
        refine squeeze_zero_norm' ?_ hzero
        filter_upwards [Filter.eventually_ge_atTop (max 20 (Nat.ceil (4 * τ) + 1))] with n hn
        have hn20 : 20 ≤ n := le_trans (le_max_left _ _) hn
        have hnτ : 4 * τ ≤ (n : ℝ) := by
          have : Nat.ceil (4 * τ) ≤ n := by
            have := le_trans (le_max_right _ _) hn; omega
          exact (Nat.le_ceil _).trans (by exact_mod_cast this)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hRpos : 0 < R_seq (n + 2) τ := R_seq_pos (by omega) hτ
        have hRle : R_seq (n + 2) τ ≤ (n : ℝ) := by
          unfold R_seq
          have hlog0 : 0 ≤ Real.log (((n + 2 : ℕ) : ℝ) / 2) :=
            Real.log_nonneg (by
              have : (20 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 ≤ n + 2)
              linarith)
          push_cast at hlog0 ⊢; linarith
        have hcos_le : |Real.cos (2 * t / (n : ℝ)) - 1| ≤ (2 * t / (n : ℝ)) ^ 2 / 2 := by
          have h1 : 1 - Real.cos (2 * t / (n : ℝ)) = 2 * Real.sin ((2 * t / (n : ℝ)) / 2) ^ 2 := by
            have h := Real.cos_two_mul ((2 * t / (n : ℝ)) / 2)
            have h2 := Real.sin_sq_add_cos_sq ((2 * t / (n : ℝ)) / 2)
            have h3 : 2 * ((2 * t / (n : ℝ)) / 2) = 2 * t / (n : ℝ) := by ring
            rw [h3] at h; linarith
          rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one (2 * t / (n : ℝ))]), h1]
          have hsin : |Real.sin ((2 * t / (n : ℝ)) / 2)| ≤ |(2 * t / (n : ℝ)) / 2| :=
            Real.abs_sin_le_abs
          have hsq : Real.sin ((2 * t / (n : ℝ)) / 2) ^ 2 ≤ ((2 * t / (n : ℝ)) / 2) ^ 2 := by
            have ha := abs_nonneg (Real.sin ((2 * t / (n : ℝ)) / 2))
            have hb := abs_nonneg ((2 * t / (n : ℝ)) / 2)
            have h := sq_le_sq' (by linarith) hsin
            simpa [sq_abs] using h
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hRpos]
        calc R_seq (n + 2) τ * |Real.cos (2 * t / (n : ℝ)) - 1|
            ≤ (n : ℝ) * ((2 * t / (n : ℝ)) ^ 2 / 2) := by gcongr
          _ = 2 * t ^ 2 * (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
      have hre_eq : ∀ n : ℕ, (s_n n).re =
          τ + R_seq (n + 2) τ * (Real.cos (2 * t / (n : ℝ)) - 1) := by
        intro n
        have h : -((2 * t / (n : ℝ) : ℝ) : ℂ) * I = ((-(2 * t / (n : ℝ)) : ℝ) : ℂ) * I := by
          push_cast; ring
        simp only [s_n, Complex.sub_re, h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        unfold R_seq; ring
      simp_rw [hre_eq]
      simpa using tendsto_const_nhds.add hcos_err
    have him : Tendsto (fun n : ℕ => (s_n n).im) atTop (𝓝 (-t)) := by
      have him_eq : ∀ n : ℕ, (s_n n).im = -R_seq (n + 2) τ * Real.sin (2 * t / (n : ℝ)) := by
        intro n
        have h : -((2 * t / (n : ℝ) : ℝ) : ℂ) * I = ((-(2 * t / (n : ℝ)) : ℝ) : ℂ) * I := by
          push_cast; ring
        simp only [s_n, Complex.sub_im, h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg, sub_zero]
        ring
      simp_rw [him_eq]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have htheta : Tendsto (fun n : ℕ => 2 * t / (n : ℝ)) atTop (𝓝 0) := by
          have : (fun n : ℕ => 2 * t / (n : ℝ)) = (fun n : ℕ => (2 * t) * (1 / (n : ℝ))) := by
            funext n; ring
          rw [this]
          simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 * t)
        have hsin_div : Tendsto (fun n : ℕ => Real.sin (2 * t / (n : ℝ)) / (2 * t / (n : ℝ)))
            atTop (𝓝 1) := by
          have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
          have hslope : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
            simpa [div_eq_inv_mul, sub_zero] using hd.tendsto_slope_zero
          refine hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htheta ?_)
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact div_ne_zero (mul_ne_zero two_ne_zero ht0) (Nat.cast_ne_zero.mpr (by omega))
        have hprod := (hR_div_half.mul hsin_div).const_mul (-t)
        rw [mul_one, mul_one] at hprod
        refine hprod.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0, ht0]
    have hs_eq : (fun n : ℕ => ((s_n n).re : ℂ) + ((s_n n).im : ℂ) * I) = s_n := by
      funext n; exact Complex.re_add_im (s_n n)
    have hcomb : Tendsto (fun n : ℕ => ((s_n n).re : ℂ) + ((s_n n).im : ℂ) * I)
        atTop (𝓝 ((τ : ℂ) + ((-t : ℝ) : ℂ) * I)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const I)
    rw [hs_eq] at hcomb
    have hs0_eq : (τ : ℂ) + ((-t : ℝ) : ℂ) * I = s0 := by simp [s0]; ring
    rwa [hs0_eq] at hcomb
  have hderiv_lim : Tendsto (fun n : ℕ => deriv (L_seq (n + 2)) (s_n n))
      atTop (𝓝 (deriv L_lim s0)) := by
    have hball : Metric.closedBall s0 (1 / 10) ⊆ Omega := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hre : |(w - s0).re| ≤ 1 / 10 := (Complex.abs_re_le_norm _).trans hw
      have hlow := (abs_le.mp hre).1
      change 9.8 < w.re
      have hs0_re : s0.re = τ := by simp [s0]
      simp only [Complex.sub_re, hs0_re] at hlow
      linarith
    have hunif : TendstoUniformlyOn (fun N => deriv (L_seq N)) (deriv L_lim) atTop
        (Metric.closedBall s0 (1 / 10)) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Omega).mp
        tendstoLocallyUniformlyOn_deriv_L_seq _ hball (isCompact_closedBall _ _)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev_u := (Filter.tendsto_add_atTop_nat 2).eventually
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (by linarith))
    have hcont_at : ContinuousAt (deriv L_lim) s0 :=
      continuousOn_deriv_L_lim.continuousAt (isOpen_Omega.mem_nhds hs0)
    have hev_c := Metric.tendsto_nhds.mp (hcont_at.tendsto.comp hs_n_tendsto) (ε / 2) (by linarith)
    have hev_b := Metric.tendsto_nhds.mp hs_n_tendsto (1 / 10) (by norm_num)
    filter_upwards [hev_u, hev_c, hev_b] with n hnu hnc hnb
    have hmem : s_n n ∈ Metric.closedBall s0 (1 / 10) := Metric.mem_closedBall.mpr hnb.le
    have h1 : dist (deriv (L_seq (n + 2)) (s_n n)) (deriv L_lim (s_n n)) < ε / 2 := by
      rw [dist_comm]; exact hnu (s_n n) hmem
    dsimp only [Function.comp_apply] at hnc
    exact (dist_triangle _ (deriv L_lim (s_n n)) _).trans_lt (by linarith [h1, hnc])
  have hfactor : Tendsto (fun n : ℕ =>
      ((2 / (n : ℝ) : ℂ) *
        ((R_seq (n + 2) τ : ℂ) * Complex.exp (-((2 * t / (n : ℝ) : ℝ) : ℂ) * I))))
      atTop (𝓝 1) := by
    have hR : Tendsto (fun n : ℕ => ((R_seq (n + 2) τ / ((n : ℝ) / 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hR_div_half
      simpa [Function.comp_def] using h
    have hexp : Tendsto (fun n : ℕ => Complex.exp (-((2 * t / (n : ℝ) : ℝ) : ℂ) * I))
        atTop (𝓝 1) := by
      have hth : Tendsto (fun n : ℕ => -((2 * t / (n : ℝ) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
        have hthR : Tendsto (fun n : ℕ => -(2 * t / (n : ℝ))) atTop (𝓝 0) := by
          have : (fun n : ℕ => -(2 * t / (n : ℝ))) = (fun n : ℕ => (-2 * t) * (1 / (n : ℝ))) := by
            funext n; ring
          rw [this]
          have h1 := tendsto_one_div_atTop_nhds_zero_nat.const_mul (-2 * t)
          rw [mul_zero] at h1; exact h1
        have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp hthR).mul_const I
        simpa [Function.comp_def] using h1
      have h2 := Complex.continuous_exp.continuousAt.tendsto.comp hth
      simpa [Function.comp_def] using h2
    have hprod := hR.mul hexp
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn0]
  have hfinal := (hfactor.mul hderiv_lim).neg
  rw [one_mul] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 20] with n hn
  have hRpos : 0 < R_seq (n + 2) τ := R_seq_pos (by omega) hτ
  have hw_eq : w_seq (n + 2) (s_n n) =
      (R_seq (n + 2) τ : ℂ) * Complex.exp (-((2 * t / (n : ℝ) : ℝ) : ℂ) * I) := by
    simp only [w_seq, s_n]; ring
  have hw_ne : w_seq (n + 2) (s_n n) ≠ 0 := by
    rw [hw_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hRpos.ne') (Complex.exp_ne_zero _)
  have hd := (hasDerivAt_L_seq_of_ne_zero (n + 2) (by omega) hw_ne).deriv
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hd, hsub, hw_eq]
  have hinv_eq :
      ((R_seq (n + 2) τ : ℂ) * Complex.exp (-((2 * t / (n : ℝ) : ℝ) : ℂ) * I))⁻¹ =
        (r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I) := by
    simp only [r_seq, mul_inv, Complex.ofReal_inv, ← Complex.exp_neg]; ring_nf
  rw [hinv_eq]
  have hR0c : (R_seq (n + 2) τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
  have hexp0 : Complex.exp (-((2 * t / (n : ℝ) : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hprod_one :
      ((R_seq (n + 2) τ : ℂ) * Complex.exp (-((2 * t / (n : ℝ) : ℝ) : ℂ) * I)) *
        ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I)) = 1 := by
    rw [← hinv_eq, mul_inv_cancel₀ (mul_ne_zero hR0c hexp0)]
  calc -((2 / (n : ℝ) : ℂ) *
          ((R_seq (n + 2) τ : ℂ) * Complex.exp (-((2 * t / (n : ℝ) : ℝ) : ℂ) * I)) *
          (-((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I)) ^ 2 *
            deriv (F (n + 1))
              ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I))))
      = (2 / (n : ℝ) : ℂ) *
          (((R_seq (n + 2) τ : ℂ) * Complex.exp (-((2 * t / (n : ℝ) : ℝ) : ℂ) * I)) *
            ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I))) *
          ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I) *
            deriv (F (n + 1))
              ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I))) := by ring
    _ = (2 / (n : ℝ) : ℂ) *
          ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I) *
            deriv (F (n + 1))
              ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I))) := by
        rw [hprod_one, mul_one]

lemma tendsto_cauchy_integral_f {τ x : ℝ} (hτ : 10 ≤ τ) (hx : 0 < x)
    (m : ℕ → ℕ) (hm_tendsto : Tendsto (fun n : ℕ => 2 * (m n : ℝ) / (n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ =>
      ((OMA.S_oeis_a346802.f (n + 1) (m n) : ℂ) / ((m n - 1).factorial : ℂ)) *
        (r_seq (n + 2) τ : ℂ) ^ (m n))
      atTop
      (𝓝 ((1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, (-deriv L_lim ((τ : ℂ) - (t : ℂ) * I)) *
          Complex.exp (-((x * t : ℝ) : ℂ) * I))) := by
  set G : ℕ → ℝ → ℂ := fun n t =>
    if |t| ≤ Real.pi * (n : ℝ) / 2 then
      ((2 / (n : ℝ) : ℂ) *
        ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I) *
          deriv (F (n + 1))
            ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I)))) *
        Complex.exp (-(((2 * (m n : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I)
    else 0
  set G_lim : ℝ → ℂ := fun t =>
    (-deriv L_lim ((τ : ℂ) - (t : ℂ) * I)) * Complex.exp (-((x * t : ℝ) : ℂ) * I)
  have hN0 : ∃ N0 : ℕ, 20 ≤ N0 ∧ 4 * τ ≤ (N0 : ℝ) ∧ ∀ n ≥ N0, 1 ≤ m n := by
    have hm_pos : ∀ᶠ n in atTop, x / 2 < 2 * (m n : ℝ) / (n : ℝ) :=
      hm_tendsto.eventually (Ioi_mem_nhds (by linarith))
    rw [Filter.eventually_atTop] at hm_pos
    obtain ⟨N1, hN1⟩ := hm_pos
    refine ⟨max (max 20 (Nat.ceil (4 * τ) + 1)) (max N1 1), ?_, ?_, ?_⟩
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · have h1 : Nat.ceil (4 * τ) ≤ max (max 20 (Nat.ceil (4 * τ) + 1)) (max N1 1) := by
        have := le_trans (le_max_right 20 (Nat.ceil (4 * τ) + 1)) (le_max_left _ (max N1 1))
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    · intro n hn
      have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      have hn_pos : 0 < n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have hgt := hN1 n hn1
      by_contra h0
      have hm0 : m n = 0 := by omega
      rw [hm0] at hgt; simp at hgt; linarith
  obtain ⟨N0, hN0_20, hN0_τ, hN0_m⟩ := hN0
  have hDCT : Tendsto (fun n : ℕ => ∫ t : ℝ, G (n + N0) t) atTop (𝓝 (∫ t : ℝ, G_lim t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t : ℝ => 600 / (1 + t ^ 2)) ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (fun t : ℝ =>
          ((2 / ((n + N0 : ℕ) : ℝ) : ℂ) *
            ((r_seq ((n + N0) + 2) τ : ℂ) *
              Complex.exp (((2 * t / ((n + N0 : ℕ) : ℝ) : ℝ) : ℂ) * I) *
              deriv (F ((n + N0) + 1))
                ((r_seq ((n + N0) + 2) τ : ℂ) *
                  Complex.exp (((2 * t / ((n + N0 : ℕ) : ℝ) : ℝ) : ℂ) * I)))) *
            Complex.exp (-(((2 * (m (n + N0) : ℝ) / ((n + N0 : ℕ) : ℝ)) * t : ℝ) : ℂ) * I)) := by
        have hd : Continuous (deriv (F ((n + N0) + 1))) :=
          (differentiable_deriv_F ((n + N0) + 1)).continuous
        fun_prop
      have hmeas : MeasurableSet {t : ℝ | |t| ≤ Real.pi * ((n + N0 : ℕ) : ℝ) / 2} :=
        isClosed_le continuous_abs continuous_const |>.measurableSet
      exact (hcont.aestronglyMeasurable.indicator hmeas).congr
        (Filter.Eventually.of_forall fun t => by simp [G, Set.indicator])
    · simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (600 : ℝ)
    · intro n
      refine Filter.Eventually.of_forall fun t => ?_
      simp only [G]
      split_ifs with ht
      · rw [norm_mul]
        have hexp1 :
            ‖Complex.exp (-(((2 * (m (n + N0) : ℝ) / ((n + N0 : ℕ) : ℝ)) * t : ℝ) : ℂ) * I)‖ =
              1 := by
          have : -(((2 * (m (n + N0) : ℝ) / ((n + N0 : ℕ) : ℝ)) * t : ℝ) : ℂ) * I =
              ((-(2 * (m (n + N0) : ℝ) / ((n + N0 : ℕ) : ℝ) * t) : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, mul_one]
        exact global_integrand_bound (n + N0) hτ (by omega)
          (le_trans hN0_τ (by exact_mod_cast Nat.le_add_left N0 n)) t ht
      · rw [norm_zero]; positivity
    · refine Filter.Eventually.of_forall fun t => ?_
      have h1 := (tendsto_pointwise_integrand hτ t).comp (Filter.tendsto_add_atTop_nat N0)
      have h2 : Tendsto (fun n : ℕ =>
          Complex.exp (-(((2 * (m (n + N0) : ℝ) / ((n + N0 : ℕ) : ℝ)) * t : ℝ) : ℂ) * I))
          atTop (𝓝 (Complex.exp (-((x * t : ℝ) : ℂ) * I))) := by
        have hm' := (hm_tendsto.comp (Filter.tendsto_add_atTop_nat N0)).mul_const t
        have hneg := (Complex.continuous_ofReal.continuousAt.tendsto.comp hm').neg.mul_const I
        exact Complex.continuous_exp.continuousAt.tendsto.comp hneg
      have hprod := h1.mul h2
      refine hprod.congr' ?_
      have hev_t : ∀ᶠ n : ℕ in atTop, |t| ≤ Real.pi * ((n + N0 : ℕ) : ℝ) / 2 := by
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * |t| / Real.pi) + 1)] with n hn
        have h1 : 2 * |t| / Real.pi ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * |t| / Real.pi) ≤ n))
        have h2 : (n : ℝ) ≤ ((n + N0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n N0
        have h3 : 2 * |t| / Real.pi ≤ ((n + N0 : ℕ) : ℝ) := h1.trans h2
        have h4 := (div_le_iff₀ Real.pi_pos).mp h3
        linarith
      filter_upwards [hev_t] with n ht
      simp only [G, if_pos ht]; rfl
  have hshift : Tendsto (fun n : ℕ => ∫ t : ℝ, G n t) atTop (𝓝 (∫ t : ℝ, G_lim t)) :=
    (Filter.tendsto_add_atTop_iff_nat N0).mp hDCT
  have hmul := hshift.const_mul (1 / (2 * Real.pi : ℂ))
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N0] with n hn
  have hm1 : 1 ≤ m n := hN0_m n hn
  have hRpos : 0 < R_seq (n + 2) τ := R_seq_pos (by omega) hτ
  have hrpos : 0 < r_seq (n + 2) τ := inv_pos.mpr hRpos
  have hcauchy := cauchy_formula_f (n + 1) (m n) hm1 hrpos
  rw [hcauchy]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc_ne : (2 / (n : ℝ)) ≠ 0 := by positivity
  -- Convert integral over ℝ of G n to intervalIntegral over (-π * n / 2)..(π * n / 2)
  have hint_eq : ∫ t : ℝ, G n t =
      ∫ t in (-Real.pi * (n : ℝ) / 2)..(Real.pi * (n : ℝ) / 2),
        ((2 / (n : ℝ) : ℂ) *
          ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I) *
            deriv (F (n + 1))
              ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I)))) *
          Complex.exp (-(((2 * (m n : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I) := by
    set B : ℝ := Real.pi * (n : ℝ) / 2
    have hB : 0 ≤ B := by positivity
    have hset : {t : ℝ | |t| ≤ B} = Set.Icc (-B) B := by
      ext t; simp [abs_le]
    have hG_ind : G n = Set.indicator (Set.Icc (-B) B) (fun t : ℝ =>
        ((2 / (n : ℝ) : ℂ) *
          ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I) *
            deriv (F (n + 1))
              ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I)))) *
          Complex.exp (-(((2 * (m n : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I)) := by
      funext t; simp [G, B, Set.indicator, abs_le]
    rw [hG_ind, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hnegB : -B = -Real.pi * (n : ℝ) / 2 := by simp [B]; ring
    rw [hnegB]
  rw [hint_eq]
  -- Change of variables θ = (2 / n) * t
  have hsub := intervalIntegral.integral_comp_mul_left (f := fun θ : ℝ =>
      ((r_seq (n + 2) τ : ℂ) * Complex.exp ((θ : ℂ) * I) *
        deriv (F (n + 1)) ((r_seq (n + 2) τ : ℂ) * Complex.exp ((θ : ℂ) * I))) *
        Complex.exp (-(m n : ℂ) * (θ : ℂ) * I))
    (a := -Real.pi * (n : ℝ) / 2) (b := Real.pi * (n : ℝ) / 2) hc_ne
  have ha_eq : (2 / (n : ℝ)) * (-Real.pi * (n : ℝ) / 2) = -Real.pi := by
    field_simp [hn_pos.ne']
  have hb_eq : (2 / (n : ℝ)) * (Real.pi * (n : ℝ) / 2) = Real.pi := by
    field_simp [hn_pos.ne']
  rw [ha_eq, hb_eq] at hsub
  have hmul_sub :
      ∫ t in (-Real.pi * (n : ℝ) / 2)..(Real.pi * (n : ℝ) / 2),
        ((2 / (n : ℝ) : ℂ) *
          ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I) *
            deriv (F (n + 1))
              ((r_seq (n + 2) τ : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I)))) *
          Complex.exp (-(((2 * (m n : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I) =
      (2 / (n : ℝ) : ℂ) *
        ∫ t in (-Real.pi * (n : ℝ) / 2)..(Real.pi * (n : ℝ) / 2),
          ((r_seq (n + 2) τ : ℂ) * Complex.exp ((((2 / (n : ℝ)) * t : ℝ) : ℂ) * I) *
            deriv (F (n + 1))
              ((r_seq (n + 2) τ : ℂ) * Complex.exp ((((2 / (n : ℝ)) * t : ℝ) : ℂ) * I))) *
            Complex.exp (-(m n : ℂ) * (((2 / (n : ℝ)) * t : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 : (2 / (n : ℝ)) * t = 2 * t / (n : ℝ) := by ring
    have h2 : -(m n : ℂ) * (((2 / (n : ℝ)) * t : ℝ) : ℂ) * I =
        -(((2 * (m n : ℝ) / (n : ℝ)) * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [h2, h1]; ring
  rw [hmul_sub, hsub]
  rw [Complex.real_smul]
  have hinv_c : (((2 / (n : ℝ))⁻¹ : ℝ) : ℂ) = ((n : ℝ) / 2 : ℂ) := by
    rw [inv_div]; push_cast; ring
  rw [hinv_c, ← mul_assoc]
  have hone : (2 / (n : ℝ) : ℂ) * ((n : ℝ) / 2 : ℂ) = 1 := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  rw [hone, one_mul]

/-! ### Module 6: Positivity of the constant `c` and Stirling assembly -/

noncomputable def phi (x : ℝ) : ℝ :=
  (Real.exp (10 * x) / (2 * Real.pi * x)) *
    (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) * Complex.exp (-((x * t : ℝ) : ℂ) * I)).re

lemma norm_neg_deriv_L_lim_le {τ : ℝ} (hτ : 10 ≤ τ) (t : ℝ) :
    ‖-deriv L_lim ((τ : ℂ) - (t : ℂ) * I)‖ ≤ 600 / (1 + t ^ 2) := by
  have ht := (tendsto_pointwise_integrand hτ t).norm
  refine le_of_tendsto ht ?_
  filter_upwards [Filter.eventually_ge_atTop
    (max (max 20 (Nat.ceil (4 * τ) + 1)) (Nat.ceil (2 * |t| / Real.pi) + 1))] with n hn
  have hn20 : 20 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnτ : 4 * τ ≤ (n : ℝ) := by
    have h1 := le_trans (le_max_right 20 (Nat.ceil (4 * τ) + 1)) (le_trans (le_max_left _ _) hn)
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * τ) ≤ n))
  have hnt : |t| ≤ Real.pi * (n : ℝ) / 2 := by
    have h1 := le_trans (le_max_right _ _) hn
    have h2 : 2 * |t| / Real.pi ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * |t| / Real.pi) ≤ n))
    have h3 := (div_le_iff₀ Real.pi_pos).mp h2
    linarith
  exact global_integrand_bound n hτ hn20 hnτ t hnt

lemma tendsto_scaled_f {τ x : ℝ} (hτ : 10 ≤ τ) (hx : 0 < x)
    (m : ℕ → ℕ) (hm_tendsto : Tendsto (fun n : ℕ => 2 * (m n : ℝ) / (n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ =>
      ((n : ℝ) / 2) * ((OMA.S_oeis_a346802.f (n + 1) (m n) : ℝ) / ((m n).factorial : ℝ)) *
        (r_seq (n + 2) τ) ^ (m n))
      atTop
      (𝓝 ((1 / (2 * Real.pi * x)) *
        (∫ t : ℝ, (-deriv L_lim ((τ : ℂ) - (t : ℂ) * I)) *
          Complex.exp (-((x * t : ℝ) : ℂ) * I)).re)) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_cauchy_integral_f hτ hx m hm_tendsto)
  have hre_lhs : ∀ n : ℕ,
      ((((OMA.S_oeis_a346802.f (n + 1) (m n) : ℂ) / ((m n - 1).factorial : ℂ)) *
        (r_seq (n + 2) τ : ℂ) ^ (m n))).re =
      ((OMA.S_oeis_a346802.f (n + 1) (m n) : ℝ) / ((m n - 1).factorial : ℝ)) *
        (r_seq (n + 2) τ) ^ (m n) := by
    intro n
    have hcast : ((OMA.S_oeis_a346802.f (n + 1) (m n) : ℂ) / ((m n - 1).factorial : ℂ)) *
        (r_seq (n + 2) τ : ℂ) ^ (m n) =
        ((((OMA.S_oeis_a346802.f (n + 1) (m n) : ℝ) / ((m n - 1).factorial : ℝ)) *
          (r_seq (n + 2) τ) ^ (m n) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
  have hre_rhs :
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, (-deriv L_lim ((τ : ℂ) - (t : ℂ) * I)) *
          Complex.exp (-((x * t : ℝ) : ℂ) * I)).re =
      (1 / (2 * Real.pi)) *
        (∫ t : ℝ, (-deriv L_lim ((τ : ℂ) - (t : ℂ) * I)) *
          Complex.exp (-((x * t : ℝ) : ℂ) * I)).re := by
    have hcast : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre_rhs] at hc
  have hc' : Tendsto (fun n : ℕ =>
      ((OMA.S_oeis_a346802.f (n + 1) (m n) : ℝ) / ((m n - 1).factorial : ℝ)) *
        (r_seq (n + 2) τ) ^ (m n))
      atTop (𝓝 ((1 / (2 * Real.pi)) *
        (∫ t : ℝ, (-deriv L_lim ((τ : ℂ) - (t : ℂ) * I)) *
          Complex.exp (-((x * t : ℝ) : ℂ) * I)).re)) :=
    hc.congr (fun n => hre_lhs n)
  have hdiv := hc'.div hm_tendsto hx.ne'
  have hlim_eq :
      (1 / (2 * Real.pi)) *
        (∫ t : ℝ, (-deriv L_lim ((τ : ℂ) - (t : ℂ) * I)) *
          Complex.exp (-((x * t : ℝ) : ℂ) * I)).re / x =
      (1 / (2 * Real.pi * x)) *
        (∫ t : ℝ, (-deriv L_lim ((τ : ℂ) - (t : ℂ) * I)) *
          Complex.exp (-((x * t : ℝ) : ℂ) * I)).re := by ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  have hm_pos : ∀ᶠ n : ℕ in atTop, x / 2 < 2 * (m n : ℝ) / (n : ℝ) :=
    hm_tendsto.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hm_pos, Filter.eventually_ge_atTop 1] with n hgt hn1
  have hm1 : 1 ≤ m n := by
    by_contra h0
    have hm0 : m n = 0 := by omega
    rw [hm0] at hgt; simp at hgt; linarith
  have hfac : ((m n).factorial : ℝ) = (m n : ℝ) * ((m n - 1).factorial : ℝ) := by
    have : (m n).factorial = (m n) * (m n - 1).factorial := by
      cases hmn : m n with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    exact_mod_cast this
  have hmn0 : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : ((m n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [Pi.div_apply, hfac]
  field_simp [hmn0, hn0, hfac0]

lemma tendsto_floor_ratio (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => 2 * ((Nat.floor (x * (n : ℝ) / 2) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 x) := by
  have h0 : Tendsto (fun n : ℕ => x - 2 / (n : ℝ)) atTop (𝓝 x) := by
    have h1 := tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    rw [mul_zero] at h1
    have h2 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) :=
      h1.congr fun n => by ring
    simpa using tendsto_const_nhds.sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt := Nat.lt_floor_add_one (x * (n : ℝ) / 2)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hle := Nat.floor_le (show 0 ≤ x * (n : ℝ) / 2 by positivity)
    rw [div_le_iff₀ hn_pos]
    linarith

lemma phi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ phi x := by
  have ht := tendsto_scaled_f (τ := 10) le_rfl hx (fun n => Nat.floor (x * (n : ℝ) / 2))
    (tendsto_floor_ratio x hx)
  have hge0 : 0 ≤ (1 / (2 * Real.pi * x)) *
      (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
        Complex.exp (-((x * t : ℝ) : ℂ) * I)).re := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Filter.eventually_ge_atTop 20] with n hn
    have hrpos : 0 < r_seq (n + 2) 10 := inv_pos.mpr (R_seq_pos (by omega) le_rfl)
    positivity
  unfold phi
  have : Real.exp (10 * x) / (2 * Real.pi * x) = Real.exp (10 * x) * (1 / (2 * Real.pi * x)) := by
    ring
  rw [this, mul_assoc]
  exact mul_nonneg (Real.exp_pos _).le hge0

lemma continuousOn_phi : ContinuousOn phi (Set.Ioi 0) := by
  have hint_cont : Continuous (fun x : ℝ =>
      ∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) * Complex.exp (-((x * t : ℝ) : ℂ) * I)) := by
    refine continuous_of_dominated (bound := fun t : ℝ => 600 / (1 + t ^ 2)) ?_ ?_ ?_ ?_
    · intro x
      have hcont : Continuous (fun t : ℝ =>
          (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) * Complex.exp (-((x * t : ℝ) : ℂ) * I)) := by
        have h1 : Continuous (fun t : ℝ => deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) :=
          continuousOn_deriv_L_lim.comp_continuous (by fun_prop) (fun t => by
            change 9.8 < ((10 : ℂ) - (t : ℂ) * I).re; simp; norm_num)
        exact h1.neg.mul (by fun_prop)
      exact hcont.aestronglyMeasurable
    · intro x
      refine Filter.Eventually.of_forall fun t => ?_
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (-((x * t : ℝ) : ℂ) * I)‖ = 1 := by
        have : -((x * t : ℝ) : ℂ) * I = ((-(x * t) : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
      exact norm_neg_deriv_L_lim_le le_rfl t
    · simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (600 : ℝ)
    · refine Filter.Eventually.of_forall fun t => by fun_prop
  intro x hx
  have h1 : ContinuousAt (fun y : ℝ => Real.exp (10 * y) / (2 * Real.pi * y)) x := by
    have hne : 2 * Real.pi * x ≠ 0 := by
      have : 0 < x := hx; positivity
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.div
      (continuous_const.mul continuous_id).continuousAt hne
  have h2 : ContinuousAt (fun y : ℝ =>
      (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
        Complex.exp (-((y * t : ℝ) : ℂ) * I)).re) x :=
    (Complex.continuous_re.comp hint_cont).continuousAt
  exact (h1.mul h2).continuousWithinAt

lemma tendsto_r_seq_ratio_pow {τ1 τ2 x : ℝ} (hτ1 : 10 ≤ τ1) (hτ2 : 10 ≤ τ2) (_hx : 0 < x)
    (m : ℕ → ℕ) (hm : Tendsto (fun n : ℕ => 2 * (m n : ℝ) / (n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (r_seq (n + 2) τ2 / r_seq (n + 2) τ1) ^ (m n))
      atTop (𝓝 (Real.exp (-(τ2 - τ1) * x))) := by
  have hR_div : Tendsto (fun n : ℕ => R_seq (n + 2) τ1 / ((n : ℝ) / 2)) atTop (𝓝 1) := by
    have hlog_div : Tendsto (fun n : ℕ => Real.log (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ) / 2)) atTop atTop := by
        refine Filter.Tendsto.atTop_div_const (by norm_num) ?_
        simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
      have h4 : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
        have hrew : (fun n : ℕ => (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ)) =ᶠ[atTop]
            (fun n : ℕ => 1 / 2 + 1 / (n : ℝ)) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hn0]
        have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
        simpa using hlim.congr' hrew.symm
      have hprod := (h1.comp h2).mul h4
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hne : (((n + 2 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
      dsimp only [Function.comp_apply]
      field_simp [hne]
    have hrew : (fun n : ℕ => R_seq (n + 2) τ1 / ((n : ℝ) / 2)) =ᶠ[atTop]
        (fun n : ℕ => 1 + (2 + 2 * τ1) * (1 / (n : ℝ)) -
          (1 / 3 : ℝ) * (Real.log (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      unfold R_seq; push_cast; field_simp [hn0]; ring
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 + 2 * τ1))).sub
      (hlog_div.const_mul (1 / 3 : ℝ))
    simpa using hlim.congr' hrew.symm
  have hm_div_R : Tendsto (fun n : ℕ => (m n : ℝ) / R_seq (n + 2) τ1) atTop (𝓝 x) := by
    have hq := hm.div hR_div one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 20] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hR0 : R_seq (n + 2) τ1 ≠ 0 := (R_seq_pos (by omega) hτ1).ne'
    simp only [Pi.div_apply]
    field_simp [hn0, hR0]
  have hlog_lim : Tendsto (fun n : ℕ =>
      (m n : ℝ) * Real.log (1 + (τ2 - τ1) / R_seq (n + 2) τ1))
      atTop (𝓝 ((τ2 - τ1) * x)) := by
    have hR_atTop : Tendsto (fun n : ℕ => R_seq (n + 2) τ1) atTop atTop := by
      refine Filter.tendsto_atTop_mono' atTop ?_
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 9 / 20))
      filter_upwards [Filter.eventually_ge_atTop 20] with n hn
      have h1 := R_seq_ge_half (by omega : 20 ≤ n + 2) hτ1
      have : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by simp
      linarith
    have hu_zero : Tendsto (fun n : ℕ => (τ2 - τ1) / R_seq (n + 2) τ1) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hR_atTop
    have hlog_slope : Tendsto (fun u : ℝ => if u = 0 then (1 : ℝ) else Real.log (1 + u) / u)
        (𝓝 0) (𝓝 1) := by
      have hd : HasDerivAt (fun u : ℝ => Real.log (1 + u)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
      have hsl : Tendsto (fun u : ℝ => Real.log (1 + u) / u) (𝓝[≠] 0) (𝓝 1) := by
        simpa [div_eq_inv_mul, sub_zero, Real.log_one] using hd.tendsto_slope_zero
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1 := Metric.tendsto_nhds.mp hsl ε hε
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with u hu
      by_cases hu0 : u = 0
      · subst hu0; simpa using hε
      · simpa [hu0] using hu hu0
    have hprod := (hm_div_R.const_mul (τ2 - τ1)).mul (hlog_slope.comp hu_zero)
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 20] with n hn
    by_cases hτeq : τ2 - τ1 = 0
    · simp [hτeq]
    · have hR0 : R_seq (n + 2) τ1 ≠ 0 := (R_seq_pos (by omega) hτ1).ne'
      have hu0 : (τ2 - τ1) / R_seq (n + 2) τ1 ≠ 0 := div_ne_zero hτeq hR0
      simp only [Function.comp_def, if_neg hu0]
      field_simp [hR0, hτeq]
  have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp hlog_lim.neg
  have hneg_eq : -((τ2 - τ1) * x) = -(τ2 - τ1) * x := by ring
  rw [hneg_eq] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 20] with n hn
  have hR1 : 0 < R_seq (n + 2) τ1 := R_seq_pos (by omega) hτ1
  have hR2 : 0 < R_seq (n + 2) τ2 := R_seq_pos (by omega) hτ2
  have hR_rel : R_seq (n + 2) τ2 = R_seq (n + 2) τ1 + (τ2 - τ1) := by unfold R_seq; ring
  have hratio : r_seq (n + 2) τ2 / r_seq (n + 2) τ1 = (1 + (τ2 - τ1) / R_seq (n + 2) τ1)⁻¹ := by
    unfold r_seq; rw [hR_rel]; field_simp [hR1.ne', hR2.ne']
  have hpos1 : 0 < 1 + (τ2 - τ1) / R_seq (n + 2) τ1 := by
    have : 1 + (τ2 - τ1) / R_seq (n + 2) τ1 = R_seq (n + 2) τ2 / R_seq (n + 2) τ1 := by
      rw [hR_rel]; field_simp [hR1.ne']
    rw [this]; positivity
  simp only [Function.comp_def]
  rw [hratio, inv_pow, Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hpos1, mul_comm]

lemma phi_eq_of_tau {τ x : ℝ} (hτ : 10 ≤ τ) (hx : 0 < x) :
    phi x = (Real.exp (τ * x) / (2 * Real.pi * x)) *
      (∫ t : ℝ, (-deriv L_lim ((τ : ℂ) - (t : ℂ) * I)) *
        Complex.exp (-((x * t : ℝ) : ℂ) * I)).re := by
  set m : ℕ → ℕ := fun n => Nat.floor (x * (n : ℝ) / 2)
  have hm := tendsto_floor_ratio x hx
  have h10 := tendsto_scaled_f (τ := 10) le_rfl hx m hm
  have hτ_lim := tendsto_scaled_f (τ := τ) hτ hx m hm
  have hrat := tendsto_r_seq_ratio_pow le_rfl hτ hx m hm
  have hprod := h10.mul hrat
  have hprod_eq : Tendsto (fun n : ℕ =>
      ((n : ℝ) / 2) * ((OMA.S_oeis_a346802.f (n + 1) (m n) : ℝ) / ((m n).factorial : ℝ)) *
        (r_seq (n + 2) τ) ^ (m n))
      atTop (𝓝 (((1 / (2 * Real.pi * x)) *
        (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
          Complex.exp (-((x * t : ℝ) : ℂ) * I)).re) * Real.exp (-(τ - 10) * x))) := by
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 20] with n hn
    have hr10 : r_seq (n + 2) 10 ≠ 0 := (inv_pos.mpr (R_seq_pos (by omega) le_rfl)).ne'
    rw [div_pow]
    field_simp [hr10]
  have heq := tendsto_nhds_unique hτ_lim hprod_eq
  unfold phi
  have hexp_mul : Real.exp (τ * x) * Real.exp (-(τ - 10) * x) = Real.exp (10 * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (10 * x) / (2 * Real.pi * x)) *
        (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
          Complex.exp (-((x * t : ℝ) : ℂ) * I)).re
      = Real.exp (τ * x) *
          (((1 / (2 * Real.pi * x)) *
            (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
              Complex.exp (-((x * t : ℝ) : ℂ) * I)).re) * Real.exp (-(τ - 10) * x)) := by
        rw [← hexp_mul]; ring
    _ = Real.exp (τ * x) *
          ((1 / (2 * Real.pi * x)) *
            (∫ t : ℝ, (-deriv L_lim ((τ : ℂ) - (t : ℂ) * I)) *
              Complex.exp (-((x * t : ℝ) : ℂ) * I)).re) := by rw [← heq]
    _ = (Real.exp (τ * x) / (2 * Real.pi * x)) *
          (∫ t : ℝ, (-deriv L_lim ((τ : ℂ) - (t : ℂ) * I)) *
            Complex.exp (-((x * t : ℝ) : ℂ) * I)).re := by ring

lemma cauchy_geometric_limit :
    (Real.exp 1 / (2 * Real.pi)) *
      (∫ v : ℝ, ((1 : ℂ) - (v : ℂ) * I)⁻¹ ^ 2 * Complex.exp (-(v : ℂ) * I)).re = 1 := by
  set H : ℂ → ℂ := fun z => (1 - z)⁻¹ ^ 2
  have hiter : ∀ k : ℕ, ∀ z : ℂ, z ≠ 1 →
      iteratedDeriv k H z = ((k + 1).factorial : ℂ) * (1 - z)⁻¹ ^ (k + 2) := by
    intro k
    induction k with
    | zero => intro z _; simp [H]
    | succ k ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have hopen : IsOpen {w : ℂ | w ≠ 1} := isOpen_ne
      have hloc : iteratedDeriv k H =ᶠ[𝓝 z]
          (fun w : ℂ => ((k + 1).factorial : ℂ) * (1 - w)⁻¹ ^ (k + 2)) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        exact ih w hw
      rw [hloc.deriv_eq]
      have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
      have hd1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
      have hd2 : HasDerivAt (fun w : ℂ => (1 - w)⁻¹) ((1 - z)⁻¹ ^ 2) z := by
        refine (hd1.inv h1mz).congr_deriv ?_
        field_simp [h1mz]
      have hd3 : HasDerivAt (fun w : ℂ => (1 - w)⁻¹ ^ (k + 2))
          (((k + 2 : ℕ) : ℂ) * (1 - z)⁻¹ ^ (k + 1) * (1 - z)⁻¹ ^ 2) z :=
        hd2.pow (k + 2)
      have hd4 := hd3.const_mul ((k + 1).factorial : ℂ)
      rw [hd4.deriv, show k + 1 + 1 = (k + 1) + 1 by omega, Nat.factorial_succ (k + 1)]
      push_cast; ring
  have hcauchy : ∀ m : ℕ, 1 ≤ m →
      (1 : ℂ) = ((Real.exp 1 : ℂ) / (2 * Real.pi : ℂ)) *
        ∫ v : ℝ,
          if |v| ≤ Real.pi * (m : ℝ) then
            (((Real.exp (-1 / (m : ℝ)) : ℝ) : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I) /
              ((m : ℂ) ^ 2 *
                (1 - ((Real.exp (-1 / (m : ℝ)) : ℝ) : ℂ) *
                  Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I)) ^ 2)) *
              Complex.exp (-(v : ℂ) * I)
          else 0 := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm0c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set r : ℝ := Real.exp (-1 / (m : ℝ))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hm_pos)
    have hdiff : DifferentiableOn ℂ H (Metric.closedBall 0 r) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have h1z : 1 - z ≠ 0 := by
        intro h0
        have hz1 : z = 1 := by linear_combination -h0
        rw [hz1, norm_one] at hz; linarith
      have hd1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
      exact ((hd1.inv h1z).pow 2).differentiableAt.differentiableWithinAt
    have hc := hdiff.circleIntegral_one_div_sub_center_pow_smul hr_pos (m - 1)
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [hm1, hiter (m - 1) 0 (by norm_num), hm1] at hc
    simp only [sub_zero, inv_one, one_pow, mul_one, smul_eq_mul, circleIntegral, deriv_circleMap,
      circleMap, zero_add] at hc
    have hper : Function.Periodic (fun θ : ℝ =>
        ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * I) *
          (1 / ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ m * H ((r : ℂ) * Complex.exp ((θ : ℂ) * I))))
        (2 * Real.pi) := by
      intro θ
      have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
        push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [hexp]
    have hshift :
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * I) *
            (1 / ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ m *
              H ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) =
        ∫ θ in (-Real.pi)..Real.pi,
          ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * I) *
            (1 / ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ m *
              H ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) := by
      have h := hper.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
      exact h.symm
    rw [hshift] at hc
    have hrew : ∀ θ : ℝ,
        ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * I) *
          (1 / ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ m *
            H ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) =
        (I / (r : ℂ) ^ m) *
          (((r : ℂ) * Complex.exp ((θ : ℂ) * I) * H ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) *
            Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) := by
      intro θ
      have hexp_pow : (Complex.exp ((θ : ℂ) * I)) ^ m = Complex.exp ((m : ℂ) * (θ : ℂ) * I) := by
        rw [← Complex.exp_nat_mul]; ring_nf
      have hexp_inv : (Complex.exp ((m : ℂ) * (θ : ℂ) * I))⁻¹ =
          Complex.exp (-(m : ℂ) * (θ : ℂ) * I) := by
        rw [← Complex.exp_neg]; ring_nf
      rw [mul_pow, hexp_pow, one_div, mul_inv, hexp_inv]; ring
    simp_rw [hrew, intervalIntegral.integral_const_mul] at hc
    have hrm : (r : ℂ) ^ m = ((Real.exp 1 : ℝ) : ℂ)⁻¹ := by
      have hR : r ^ m = (Real.exp 1)⁻¹ := by
        simp only [r, ← Real.exp_nat_mul]
        rw [show (m : ℝ) * (-1 / (m : ℝ)) = -1 by field_simp [hm_pos.ne'], Real.exp_neg]
      exact_mod_cast hR
    have hfac : (m.factorial : ℂ) / ((m - 1).factorial : ℂ) = (m : ℂ) := by
      have : m.factorial = m * (m - 1).factorial := by
        cases m with | zero => omega | succ k => simp [Nat.factorial_succ]
      rw [this, Nat.cast_mul]
      have h0 : ((m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [h0]
    have hstep1 :
        (1 : ℂ) = ((Real.exp 1 : ℂ) / (2 * Real.pi : ℂ)) *
          ((1 / (m : ℂ)) *
            ∫ θ in (-Real.pi)..Real.pi,
              ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * H ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) *
                Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) := by
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_cast; positivity
      have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hexp0 : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos 1).ne'
      have hc2 :
          ∫ θ in (-Real.pi)..Real.pi,
            ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * H ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) *
              Complex.exp (-(m : ℂ) * (θ : ℂ) * I) =
          (2 * Real.pi : ℂ) * (m : ℂ) / (Real.exp 1 : ℂ) := by
        have hmul := congrArg (fun w => ((r : ℂ) ^ m / I) * w) hc
        rw [← mul_assoc, show ((r : ℂ) ^ m / I) * (I / (r : ℂ) ^ m) = 1 by
          rw [hrm]; field_simp [hI, hexp0], one_mul] at hmul
        rw [hmul, hrm]
        calc ((Real.exp 1 : ℂ)⁻¹ / I) *
              (2 * Real.pi * I / ((m - 1).factorial : ℂ) * (m.factorial : ℂ))
            = (2 * Real.pi : ℂ) * ((m.factorial : ℂ) / ((m - 1).factorial : ℂ)) /
                (Real.exp 1 : ℂ) := by
              field_simp [hI, hexp0]
          _ = (2 * Real.pi : ℂ) * (m : ℂ) / (Real.exp 1 : ℂ) := by rw [hfac]
      rw [hc2]
      field_simp [hpi, hm0c, hexp0]
    conv_lhs => rw [hstep1]
    congr 1
    -- Substitute θ = v / m
    have hsub := intervalIntegral.integral_comp_div
      (f := fun θ : ℝ =>
        ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * H ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) *
          Complex.exp (-(m : ℂ) * (θ : ℂ) * I))
      (a := -Real.pi * (m : ℝ)) (b := Real.pi * (m : ℝ)) (c := (m : ℝ)) hm_pos.ne'
    rw [show -Real.pi * (m : ℝ) / (m : ℝ) = -Real.pi by field_simp [hm_pos.ne'],
        show Real.pi * (m : ℝ) / (m : ℝ) = Real.pi by field_simp [hm_pos.ne']] at hsub
    set B : ℝ := Real.pi * (m : ℝ)
    have hint_eq :
        ∫ v : ℝ, (if |v| ≤ B then
            ((r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I) /
              ((m : ℂ) ^ 2 * (1 - (r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I)) ^ 2)) *
              Complex.exp (-(v : ℂ) * I) else 0) =
        ∫ v in (-B)..B,
            ((r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I) /
              ((m : ℂ) ^ 2 * (1 - (r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I)) ^ 2)) *
              Complex.exp (-(v : ℂ) * I) := by
      have hind : (fun v : ℝ => if |v| ≤ B then
            ((r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I) /
              ((m : ℂ) ^ 2 * (1 - (r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I)) ^ 2)) *
              Complex.exp (-(v : ℂ) * I) else 0) =
          Set.indicator (Set.Icc (-B) B) (fun v : ℝ =>
            ((r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I) /
              ((m : ℂ) ^ 2 * (1 - (r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I)) ^ 2)) *
              Complex.exp (-(v : ℂ) * I)) := by
        funext v; simp [Set.indicator, abs_le]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (neg_le_self (by positivity : 0 ≤ B))]
    rw [hint_eq]
    have hmul_in :
        ∫ v in (-B)..B,
          ((r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I) /
            ((m : ℂ) ^ 2 * (1 - (r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I)) ^ 2)) *
            Complex.exp (-(v : ℂ) * I) =
        (1 / (m : ℂ) ^ 2) *
          ∫ v in (-B)..B,
            ((r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I) *
              H ((r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I))) *
              Complex.exp (-(m : ℂ) * ((v / (m : ℝ) : ℝ) : ℂ) * I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => ?_
      have hv_eq : -(m : ℂ) * ((v / (m : ℝ) : ℝ) : ℂ) * I = -(v : ℂ) * I := by
        push_cast; field_simp [hm0c]
      rw [hv_eq]; simp only [H, inv_pow, div_eq_mul_inv, mul_inv]; ring
    rw [hmul_in, show -B = -Real.pi * (m : ℝ) by simp [B], hsub, Complex.real_smul,
      Complex.ofReal_natCast, ← mul_assoc]
    have hc : (1 / (m : ℂ) ^ 2) * (m : ℂ) = 1 / (m : ℂ) := by field_simp [hm0c]
    rw [hc]
  -- Apply DCT as m → ∞ (using m + 2)
  have hDCT :
      Tendsto (fun k : ℕ =>
        ∫ v : ℝ,
          if |v| ≤ Real.pi * ((k + 2 : ℕ) : ℝ) then
            (((Real.exp (-1 / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
              Complex.exp (((v / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * I) /
              (((k + 2 : ℕ) : ℂ) ^ 2 *
                (1 - ((Real.exp (-1 / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
                  Complex.exp (((v / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ^ 2)) *
              Complex.exp (-(v : ℂ) * I)
          else 0)
      atTop
      (𝓝 (∫ v : ℝ, ((1 : ℂ) - (v : ℂ) * I)⁻¹ ^ 2 * Complex.exp (-(v : ℂ) * I))) := by
    refine tendsto_integral_of_dominated_convergence (fun v : ℝ => 10 / (1 + v ^ 2)) ?_ ?_ ?_ ?_
    · intro k
      set m : ℕ := k + 2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hr_lt1 : Real.exp (-1 / (m : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hm_pos)
      have hcont : Continuous (fun v : ℝ =>
          (((Real.exp (-1 / (m : ℝ)) : ℝ) : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I) /
            ((m : ℂ) ^ 2 *
              (1 - ((Real.exp (-1 / (m : ℝ)) : ℝ) : ℂ) *
                Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I)) ^ 2)) *
            Complex.exp (-(v : ℂ) * I)) := by
        have hden_ne : ∀ v : ℝ,
            (m : ℂ) ^ 2 * (1 - ((Real.exp (-1 / (m : ℝ)) : ℝ) : ℂ) *
              Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I)) ^ 2 ≠ 0 := by
          intro v
          refine mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero 2 ?_)
          intro h0
          have h1 : ((Real.exp (-1 / (m : ℝ)) : ℝ) : ℂ) *
              Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I) = 1 := by linear_combination -h0
          have hn := congrArg norm h1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at hn
          linarith
        exact ((by fun_prop : Continuous _).div (by fun_prop) hden_ne).mul (by fun_prop)
      have hmeas : MeasurableSet {v : ℝ | |v| ≤ Real.pi * (m : ℝ)} :=
        (isClosed_le continuous_abs continuous_const).measurableSet
      exact (hcont.aestronglyMeasurable.indicator hmeas).congr
        (Filter.Eventually.of_forall fun v => by simp [Set.indicator])
    · simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (10 : ℝ)
    · intro k
      refine Filter.Eventually.of_forall fun v => ?_
      set m : ℕ := k + 2
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      split_ifs with hv
      · set r : ℝ := Real.exp (-1 / (m : ℝ))
        have hr_pos : 0 < r := Real.exp_pos _
        have hr_le1 : r ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hm_pos).le
        have hr_ge_half : (1 / 2 : ℝ) ≤ r := by
          have : -(1 / 2 : ℝ) ≤ -1 / (m : ℝ) := by
            rw [neg_div, neg_le_neg_iff]
            exact one_div_le_one_div_of_le (by norm_num) hm2
          have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
          exact (by linarith : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ))).trans
            (Real.exp_le_exp.mpr this)
        have h1mr : 1 / (2 * (m : ℝ)) ≤ 1 - r := by
          have hb := Real.exp_bound (x := -1 / (m : ℝ))
            (by rw [neg_div, abs_neg, abs_of_pos (by positivity)]
                exact (div_le_one hm_pos).mpr (by linarith)) (n := 2) (by decide)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
            Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
            Nat.factorial_two, Nat.cast_ofNat] at hb
          have h1 := (abs_le.mp hb).2
          have hcoeff : ((Nat.succ 2 : ℕ) : ℝ) / ((2 : ℝ) * 2) = (3 : ℝ) / 4 := by norm_num
          rw [neg_div, abs_neg, abs_of_pos (by positivity), hcoeff] at h1
          have hsq : (1 / (m : ℝ)) ^ 2 * (3 / 4 : ℝ) ≤ 1 / (2 * (m : ℝ)) := by
            have hle_m : (1 / (m : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) * (1 / (m : ℝ)) := by
              rw [sq]; gcongr
            have hhalf : (1 / 2 : ℝ) * (1 / (m : ℝ)) = 1 / (2 * (m : ℝ)) := by ring
            nlinarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
          have hsub_m : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by ring
          simp only [r, neg_div]
          linarith
        have hden_sq : (1 + v ^ 2) / 10 ≤
            (m : ℝ) ^ 2 * ‖(1 : ℂ) - (r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I)‖ ^ 2 := by
          have hnorm_sq :
              ‖(1 : ℂ) - (r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I)‖ ^ 2 =
              (1 - r) ^ 2 + 4 * r * Real.sin (v / (2 * (m : ℝ))) ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
              Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero,
              Complex.exp_ofReal_mul_I_im]
            have hcos : 1 - Real.cos (v / (m : ℝ)) = 2 * Real.sin (v / (2 * (m : ℝ))) ^ 2 := by
              have h1 := Real.cos_two_mul (v / (2 * (m : ℝ)))
              have h2 := Real.sin_sq_add_cos_sq (v / (2 * (m : ℝ)))
              rw [show 2 * (v / (2 * (m : ℝ))) = v / (m : ℝ) by ring] at h1
              linarith
            have hsc := Real.sin_sq_add_cos_sq (v / (m : ℝ))
            nlinarith
          rw [hnorm_sq, mul_add]
          have hpart1 : (1 / 4 : ℝ) ≤ (m : ℝ) ^ 2 * (1 - r) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) h1mr 2
            have hEq : (m : ℝ) ^ 2 * (1 / (2 * (m : ℝ))) ^ 2 = 1 / 4 := by
              field_simp [hm_pos.ne']; ring
            nlinarith
          have hpart2 : v ^ 2 / 10 ≤ (m : ℝ) ^ 2 * (4 * r * Real.sin (v / (2 * (m : ℝ))) ^ 2) := by
            set α : ℝ := v / (2 * (m : ℝ))
            have hα_le : |α| ≤ Real.pi / 2 := by
              simp only [α, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
              rw [div_le_iff₀ (by positivity)]; linarith
            have hsin_ge : (2 / Real.pi) * |α| ≤ |Real.sin α| := by
              have h1 := Real.mul_le_sin (abs_nonneg α) hα_le
              have hsin_eq : Real.sin |α| = |Real.sin α| := by
                rcases le_total 0 α with h0 | h0
                · rw [abs_of_nonneg h0, abs_of_nonneg
                    (Real.sin_nonneg_of_nonneg_of_le_pi h0
                      (by linarith [Real.pi_pos, abs_of_nonneg h0]))]
                · rw [abs_of_nonpos h0, Real.sin_neg]
                  have hnn : 0 ≤ -Real.sin α := by
                    rw [← Real.sin_neg]
                    exact Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
                      (by linarith [Real.pi_pos, abs_of_nonpos h0])
                  rw [abs_of_nonpos (by linarith)]
              linarith
            have hsin_sq : (4 / Real.pi ^ 2) * α ^ 2 ≤ Real.sin α ^ 2 := by
              have := sq_le_sq' (by linarith [abs_nonneg (Real.sin α),
                show (0 : ℝ) ≤ (2 / Real.pi) * |α| by positivity]) hsin_ge
              have hr : ((2 / Real.pi) * |α|) ^ 2 = (4 / Real.pi ^ 2) * α ^ 2 := by
                rw [mul_pow, div_pow, sq_abs]; norm_num
              simpa [sq_abs, hr] using this
            have hpi_sq : Real.pi ^ 2 ≤ 10 := by
              have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
            have hcoeff : (1 / 10 : ℝ) ≤ 2 / Real.pi ^ 2 := by
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
            calc v ^ 2 / 10 = (1 / 10 : ℝ) * v ^ 2 := by ring
              _ ≤ (2 / Real.pi ^ 2) * v ^ 2 := by gcongr
              _ = (m : ℝ) ^ 2 * (4 * (1 / 2) * ((4 / Real.pi ^ 2) * α ^ 2)) := by
                  simp only [α]; field_simp [hm_pos.ne']; ring
              _ ≤ (m : ℝ) ^ 2 * (4 * r * Real.sin α ^ 2) := by gcongr
          linarith
        rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
        have hexp1 : ‖Complex.exp (-(v : ℂ) * I)‖ = 1 := by
          have : -(v : ℂ) * I = ((-v : ℝ) : ℂ) * I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        have hexp2 : ‖Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I)‖ = 1 :=
          Complex.norm_exp_ofReal_mul_I _
        have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        have hnm : ‖(m : ℂ)‖ = (m : ℝ) := by simp
        rw [hexp1, hexp2, hnr, hnm, mul_one, mul_one]
        calc r / ((m : ℝ) ^ 2 * ‖(1 : ℂ) - (r : ℂ) * Complex.exp (((v / (m : ℝ) : ℝ) : ℂ) * I)‖ ^ 2)
            ≤ 1 / ((1 + v ^ 2) / 10) := div_le_div₀ (by positivity) hr_le1 (by positivity) hden_sq
          _ = 10 / (1 + v ^ 2) := by
              have : (0 : ℝ) < 1 + v ^ 2 := by positivity
              field_simp
      · rw [norm_zero]; positivity
    · refine Filter.Eventually.of_forall fun v => ?_
      have hnum : Tendsto (fun k : ℕ =>
          ((Real.exp (-1 / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
            Complex.exp (((v / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * I)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 2)
        have h1 : Tendsto (fun k : ℕ => ((Real.exp (-1 / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ))
            atTop (𝓝 1) := by
          have hr : Tendsto (fun k : ℕ => Real.exp (-1 / ((k + 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
            have := Real.continuous_exp.continuousAt.tendsto.comp h0.neg
            simpa [Function.comp_def, neg_div] using this
          simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
        have h2 : Tendsto (fun k : ℕ => Complex.exp (((v / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * I))
            atTop (𝓝 1) := by
          have hv0 : Tendsto (fun k : ℕ => v / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
            have := h0.const_mul v; rw [mul_zero] at this
            simpa [div_eq_mul_inv] using this
          have hvc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hv0).mul_const I
          rw [Complex.ofReal_zero, zero_mul] at hvc
          simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp hvc
        simpa using h1.mul h2
      have hden : Tendsto (fun k : ℕ =>
          ((k + 2 : ℕ) : ℂ) *
            (1 - ((Real.exp (-1 / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
              Complex.exp (((v / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * I)))
          atTop (𝓝 ((1 : ℂ) - (v : ℂ) * I)) := by
        have hexp_comb : ∀ k : ℕ,
            ((Real.exp (-1 / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
              Complex.exp (((v / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * I) =
            Complex.exp ((-1 + (v : ℂ) * I) / ((k + 2 : ℕ) : ℂ)) := by
          intro k
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring
        simp_rw [hexp_comb]
        set a0 : ℂ := -1 + (v : ℂ) * I
        have ha_ne : a0 ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp [a0] at this
        have hd : HasDerivAt Complex.exp 1 0 := by simpa using Complex.hasDerivAt_exp 0
        have hsl : Tendsto (fun z : ℂ => (Complex.exp z - 1) / z) (𝓝[≠] 0) (𝓝 1) := by
          simpa [div_eq_inv_mul, sub_zero] using hd.tendsto_slope_zero
        have hz0 : Tendsto (fun k : ℕ => a0 / ((k + 2 : ℕ) : ℂ)) atTop (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
              tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 2)
            have h2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).const_mul a0
            rw [Complex.ofReal_zero, mul_zero] at h2
            refine h2.congr fun k => ?_
            simp [div_eq_mul_inv]
          · filter_upwards with k
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            exact div_ne_zero ha_ne (Nat.cast_ne_zero.mpr (by omega))
        have hcomp := (hsl.comp hz0).const_mul (-a0)
        rw [mul_one] at hcomp
        have ha_eq : -a0 = (1 : ℂ) - (v : ℂ) * I := by simp [a0]; ring
        rw [ha_eq] at hcomp
        refine hcomp.congr fun k => ?_
        have hk0 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Function.comp_def]
        field_simp [ha_ne, hk0]; ring
      have hden_ne : ((1 : ℂ) - (v : ℂ) * I) ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 ?_
        intro h; have := congrArg Complex.re h; simp at this
      have hquot := (hnum.div (hden.pow 2) hden_ne).mul_const (Complex.exp (-(v : ℂ) * I))
      rw [one_div, ← inv_pow] at hquot
      refine hquot.congr' ?_
      have hev_v : ∀ᶠ k : ℕ in atTop, |v| ≤ Real.pi * ((k + 2 : ℕ) : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (|v| / Real.pi) + 1)] with k hk
        have h1 : |v| / Real.pi ≤ ((k + 2 : ℕ) : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (|v| / Real.pi) ≤ k + 2))
        have h2 := (div_le_iff₀ Real.pi_pos).mp h1
        linarith
      filter_upwards [hev_v] with k hv
      simp only [Pi.div_apply, if_pos hv, mul_pow]
  have hconst_lim := hDCT.const_mul ((Real.exp 1 : ℂ) / (2 * Real.pi : ℂ))
  have heq1 : ((Real.exp 1 : ℂ) / (2 * Real.pi : ℂ)) *
      ∫ v : ℝ, ((1 : ℂ) - (v : ℂ) * I)⁻¹ ^ 2 * Complex.exp (-(v : ℂ) * I) = 1 := by
    have h1 : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
    have h2 : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop
        (𝓝 (((Real.exp 1 : ℂ) / (2 * Real.pi : ℂ)) *
          ∫ v : ℝ, ((1 : ℂ) - (v : ℂ) * I)⁻¹ ^ 2 * Complex.exp (-(v : ℂ) * I))) :=
      hconst_lim.congr fun k => (hcauchy (k + 2) (by omega)).symm
    exact tendsto_nhds_unique h2 h1
  have hre := congrArg Complex.re heq1
  have hcast : ((Real.exp 1 : ℂ) / (2 * Real.pi : ℂ)) = ((Real.exp 1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.one_re] at hre
  exact hre

lemma log_div_eq_sub_of_pos_re {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (b / a) = Complex.log b - Complex.log a := by
  have ha0 : a ≠ 0 := by intro h; rw [h, Complex.zero_re] at ha; linarith
  have hb0 : b ≠ 0 := by intro h; rw [h, Complex.zero_re] at hb; linarith
  have ha_arg : |a.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have hb_arg : |b.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have ha_ne_pi : a.arg ≠ Real.pi := by
    have := (abs_lt.mp ha_arg).2; linarith [Real.pi_pos]
  have harg_inv : (a⁻¹).arg = -a.arg := by
    rw [Complex.arg_inv, if_neg ha_ne_pi]
  have hmem : b.arg + (a⁻¹).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [harg_inv]
    have ha' := abs_lt.mp ha_arg
    have hb' := abs_lt.mp hb_arg
    exact ⟨by linarith, by linarith⟩
  rw [div_eq_mul_inv, (Complex.log_mul_eq_add_log_iff hb0 (inv_ne_zero ha0)).mpr hmem,
    Complex.log_inv a ha_ne_pi, sub_eq_add_neg]

lemma norm_im_sum_log_le_pi (N : ℕ) (u : ℕ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hpos : ∀ k ≤ N, 0 < (c * u k).re) :
    |(∑ k ∈ Finset.range N, Complex.log (u (k + 1) / u k)).im| ≤ Real.pi := by
  have htele : ∑ k ∈ Finset.range N, Complex.log (u (k + 1) / u k) =
      Complex.log (c * u N) - Complex.log (c * u 0) := by
    have hcongr : ∀ k ∈ Finset.range N,
        Complex.log (u (k + 1) / u k) =
          Complex.log (c * u (k + 1)) - Complex.log (c * u k) := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      rw [← log_div_eq_sub_of_pos_re (hpos k (le_of_lt hkN)) (hpos (k + 1) hkN),
        mul_div_mul_left _ _ hc]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub (fun k => Complex.log (c * u k))]
  rw [htele, Complex.sub_im, Complex.log_im, Complex.log_im]
  have hN_arg : |(c * u N).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hpos N le_rfl))
  have h0_arg : |(c * u 0).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hpos 0 (Nat.zero_le N)))
  calc |(c * u N).arg - (c * u 0).arg|
      ≤ |(c * u N).arg| + |(c * u 0).arg| := abs_sub _ _
    _ ≤ Real.pi / 2 + Real.pi / 2 := by linarith
    _ = Real.pi := by ring

lemma norm_U_seq_sub_le {s : ℂ} (hs : 100 ≤ s.re) {N : ℕ} (hN20 : 20 ≤ N)
    (hNs : 4 * ‖s‖ ≤ (N : ℝ)) :
    ‖Phi^[N] (w_seq N s) - s‖ ≤ Real.log ‖s‖ + 2 := by
  have hs_norm : 100 ≤ ‖s‖ := hs.trans (Complex.re_le_norm s)
  have hs_pos : 0 < ‖s‖ := by linarith
  have horb := halfplane_orbit_ge N hN20 (s := s) (by linarith)
  set u : ℕ → ℂ := fun k => Phi^[k] (w_seq N s)
  have hu8 : ∀ k < N, 8 ≤ ‖u k‖ := fun k hk => (horb k (le_of_lt hk)).1
  have huM : ∀ k < N, ‖s‖ / 6 ≤ ‖u k‖ := fun k hk => (horb k (le_of_lt hk)).2.1
  have hM8 : 8 ≤ ‖s‖ / 6 := by linarith
  have hsum_sq : ∑ k ∈ Finset.range N, 1 / ‖u k‖ ^ 2 ≤ 72 / ‖s‖ := by
    have h := sum_inv_sq_le N (w_seq N s) hM8 huM
    have heq : 12 / (‖s‖ / 6) = 72 / ‖s‖ := by ring
    linarith
  have hlog_im : |(∑ k ∈ Finset.range N, Complex.log (u (k + 1) / u k)).im| ≤ Real.pi := by
    by_cases him : 2 * s.re < |s.im|
    · -- All u_k have the same sign of imaginary part as s.im!
      have him_ge : ∀ k ≤ N, |s.im| / 2 ≤ |(u k).im| := fun k hk => by
        have hy0 : 4 ≤ |(w_seq N s).im| := by simp [w_seq]; linarith
        simpa [u, w_seq] using im_orbit_lower_bound N (w_seq N s) hu8 hy0 k hk
      have hsame : ∀ k ≤ N,
          (0 < s.im → 0 < (u k).im) ∧ (s.im < 0 → (u k).im < 0) := by
        intro k hk
        induction k with
        | zero => simp [u, w_seq]
        | succ k ih =>
          have hprev := ih (by omega)
          have huk8 : 8 ≤ ‖u k‖ := hu8 k (by omega)
          have hdiff : |(u (k + 1)).im - (u k).im| ≤ |(u k).im| / 2 := by
            have happ := norm_Phi_sub_approx huk8
            have hrem : |(u (k + 1) - (u k - 1 / 2 + 1 / (12 * u k))).im| ≤ 1 / (2 * ‖u k‖ ^ 3) :=
              (Complex.abs_im_le_norm _).trans (by
                simpa [u, Function.iterate_succ_apply'] using happ)
            have h12im : |(1 / (12 * u k)).im| ≤ 1 / (12 * ‖u k‖) :=
              (Complex.abs_im_le_norm _).trans (by simp)
            have heq : (u (k + 1)).im - (u k).im =
                (u (k + 1) - (u k - 1 / 2 + 1 / (12 * u k))).im + (1 / (12 * u k)).im := by
              simp; ring
            rw [heq]
            have h1 : 1 / (2 * ‖u k‖ ^ 3) ≤ 1 := by
              have : 64 ≤ ‖u k‖ ^ 2 := by nlinarith
              have : 512 ≤ ‖u k‖ ^ 3 := by rw [pow_succ]; nlinarith
              exact (div_le_one (by positivity)).mpr (by linarith)
            have h2 : 1 / (12 * ‖u k‖) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            have hyk : 100 ≤ |(u k).im| := by
              have := him_ge k (by omega); linarith
            calc |(u (k + 1) - (u k - 1 / 2 + 1 / (12 * u k))).im + (1 / (12 * u k)).im|
                ≤ |(u (k + 1) - (u k - 1 / 2 + 1 / (12 * u k))).im| + |(1 / (12 * u k)).im| :=
                  abs_add_le _ _
              _ ≤ 2 := by linarith
              _ ≤ |(u k).im| / 2 := by linarith
          constructor
          · intro hp
            have hk_p := hprev.1 hp
            rw [abs_of_pos hk_p] at hdiff
            linarith [(abs_le.mp hdiff).1]
          · intro hn
            have hk_n := hprev.2 hn
            rw [abs_of_neg hk_n] at hdiff
            linarith [(abs_le.mp hdiff).2]
      rcases lt_or_gt_of_ne
          (show s.im ≠ 0 by intro h; rw [h, abs_zero] at him; linarith) with hneg | hpos
      · exact norm_im_sum_log_le_pi N u I Complex.I_ne_zero fun k hk => by
          simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
          linarith [(hsame k hk).2 hneg]
      · exact norm_im_sum_log_le_pi N u (-I) (neg_ne_zero.mpr Complex.I_ne_zero) fun k hk => by
          have hre : (-I * u k).re = (u k).im := by simp [Complex.mul_re]
          rw [hre]; exact (hsame k hk).1 hpos
    · -- Subcase |s.im| ≤ 2 * s.re: all (u k).re > 0!
      push Not at him
      refine norm_im_sum_log_le_pi N u 1 one_ne_zero fun k hk => ?_
      simp only [one_mul]
      -- From B_complex_step + im_orbit_upper_bound (same proof as halfplane_orbit_ge)
      -- Wait: even simpler! Show by induction on k ≤ N that 8 ≤ (u k).re?
      -- Use B_complex_step directly to rule out (u k).re ≤ 0.
      have hB_diff : ∀ j < N,
          |((u (j + 1)).re + (1 / 6 : ℝ) * Real.log ‖u (j + 1)‖) -
            ((u j).re + (1 / 6 : ℝ) * Real.log ‖u j‖ - 1 / 2)| ≤
              1 / (4 * ‖u j‖ ^ 2) := fun j hj => by
        simpa [u, Function.iterate_succ_apply'] using B_complex_step (hu8 j hj)
      have hB_tel :
          ((u 0).re + (1 / 6 : ℝ) * Real.log ‖u 0‖) - (k : ℝ) / 2 -
            (1 / 4 : ℝ) * ∑ j ∈ Finset.range k, 1 / ‖u j‖ ^ 2 ≤
            (u k).re + (1 / 6 : ℝ) * Real.log ‖u k‖ := by
        induction k with
        | zero => simp
        | succ k ih =>
          have hprev := ih (by omega)
          have hstep := (abs_le.mp (hB_diff k (by omega))).1
          rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
          have hmul : (1 / 4 : ℝ) * (1 / ‖u k‖ ^ 2) = 1 / (4 * ‖u k‖ ^ 2) := by ring
          linarith
      have hsumk : ∑ j ∈ Finset.range k, 1 / ‖u j‖ ^ 2 ≤ 3 / 2 := by
        have := sum_inv_sq_le k (w_seq N s) (M := 8) le_rfl (fun j hj => hu8 j (by omega))
        linarith
      have hN2pos : (0 : ℝ) < (N : ℝ) / 2 := by
        have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
        linarith
      have hu0_re : (u 0).re = R_seq N s.re := by simp [u, w_seq, R_seq]
      have hB0 : (N : ℝ) / 2 + s.re - 1 / 10 ≤ (u 0).re + (1 / 6 : ℝ) * Real.log ‖u 0‖ := by
        have hRge := R_seq_ge_half hN20 (by linarith : 10 ≤ s.re)
        have hratio : (9 / 10 : ℝ) ≤ ‖u 0‖ / ((N : ℝ) / 2) := by
          rw [le_div_iff₀ hN2pos]
          rw [← hu0_re] at hRge; exact hRge.trans (Complex.re_le_norm _)
        have hlog9 : (-1 / 5 : ℝ) ≤ Real.log (9 / 10) := by
          have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
          rw [show Real.log (9 / 10 : ℝ) = -Real.log (10 / 9 : ℝ) by rw [← Real.log_inv]; norm_num]
          linarith
        have hu0_pos : 0 < ‖u 0‖ := by
          have := (horb 0 (Nat.zero_le N)).1; linarith
        have hlog_ge : (-1 / 5 : ℝ) ≤ Real.log ‖u 0‖ - Real.log ((N : ℝ) / 2) := by
          rw [← Real.log_div hu0_pos.ne' hN2pos.ne']
          exact hlog9.trans (Real.log_le_log (by norm_num) hratio)
        rw [hu0_re]; unfold R_seq; linarith
      have him_up := im_orbit_upper_bound N (w_seq N s) hu8 k hk
      have hu0_im : (w_seq N s).im = s.im := by simp [w_seq]
      rw [hu0_im] at him_up
      by_contra hre_le
      push Not at hre_le
      have hnorm_le : ‖u k‖ ≤ -(u k).re + (5 / 2 : ℝ) * s.re + 1 := by
        have h1 : ‖u k‖ ≤ |(u k).re| + |(u k).im| := Complex.norm_le_abs_re_add_abs_im _
        rw [abs_of_nonpos hre_le] at h1
        linarith
      have hlog_le : Real.log ‖u k‖ ≤ -(u k).re + (5 / 2 : ℝ) * s.re := by
        have hpos_uk : 0 < ‖u k‖ := by have := (horb k hk).1; linarith
        have h1 := Real.log_le_sub_one_of_pos hpos_uk
        linarith
      have hkN_r : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      linarith
  -- Now bound ‖U_seq N s - s‖!
  have hlog_re : (∑ k ∈ Finset.range N, Complex.log (u (k + 1) / u k)).re =
      Real.log ‖u N‖ - Real.log ‖u 0‖ := by
    rw [Complex.re_sum]
    have hcongr : ∀ k ∈ Finset.range N,
        (Complex.log (u (k + 1) / u k)).re = Real.log ‖u (k + 1)‖ - Real.log ‖u k‖ := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have hne1 : ‖u (k + 1)‖ ≠ 0 := by have := (horb (k + 1) hkN).1; linarith
      have hne0 : ‖u k‖ ≠ 0 := by have := (horb k (le_of_lt hkN)).1; linarith
      rw [Complex.log_re, norm_div, Real.log_div hne1 hne0]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub (fun k => Real.log ‖u k‖)]
  have hU_sub_id : u N - s =
      (∑ k ∈ Finset.range N, (u (k + 1) - (u k - 1 / 2 + 1 / (12 * u k)))) +
      (1 / 12 : ℂ) * (∑ k ∈ Finset.range N, ((u k)⁻¹ + 2 * Complex.log (u (k + 1) / u k))) -
      (1 / 6 : ℂ) * ((∑ k ∈ Finset.range N, Complex.log (u (k + 1) / u k)) +
        (Real.log ((N : ℝ) / 2) : ℂ)) := by
    have htel : u N - u 0 = ∑ k ∈ Finset.range N, (u (k + 1) - u k) :=
      (Finset.sum_range_sub u N).symm
    have hu0_eq : u 0 = (((N : ℝ) / 2 - (1 / 6 : ℝ) * Real.log ((N : ℝ) / 2) : ℝ) : ℂ) + s := by
      simp [u, w_seq]
    have hsum_step :
        (∑ k ∈ Finset.range N, (u (k + 1) - (u k - 1 / 2 + 1 / (12 * u k)))) +
        (1 / 12 : ℂ) * (∑ k ∈ Finset.range N, ((u k)⁻¹ + 2 * Complex.log (u (k + 1) / u k))) -
        (1 / 6 : ℂ) * (∑ k ∈ Finset.range N, Complex.log (u (k + 1) / u k)) =
        (∑ k ∈ Finset.range N, (u (k + 1) - u k)) + (N : ℂ) / 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have hcongr : ∀ k ∈ Finset.range N,
          (u (k + 1) - (u k - 1 / 2 + 1 / (12 * u k))) +
          (1 / 12 : ℂ) * ((u k)⁻¹ + 2 * Complex.log (u (k + 1) / u k)) -
          (1 / 6 : ℂ) * Complex.log (u (k + 1) / u k) =
          (u (k + 1) - u k) + (1 / 2 : ℂ) := by
        intro k _; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    calc u N - s = (u N - u 0) + (u 0 - s) := by ring
      _ = (∑ k ∈ Finset.range N, (u (k + 1) - u k)) +
            (((N : ℝ) / 2 - (1 / 6 : ℝ) * Real.log ((N : ℝ) / 2) : ℝ) : ℂ) := by
          rw [htel, hu0_eq]; ring
      _ = ((∑ k ∈ Finset.range N, (u (k + 1) - u k)) + (N : ℂ) / 2) -
            (1 / 6 : ℂ) * (Real.log ((N : ℝ) / 2) : ℂ) := by push_cast; ring
      _ = _ := by rw [← hsum_step]; ring
  have hlog_u0 : |Real.log ((N : ℝ) / 2) - Real.log ‖u 0‖| ≤ 1 := by
    have hN2pos : (0 : ℝ) < (N : ℝ) / 2 := by
      have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
      linarith
    have hu0_pos : 0 < ‖u 0‖ := by have := (horb 0 (Nat.zero_le N)).1; linarith
    have hu0_ge : (9 / 10 : ℝ) * ((N : ℝ) / 2) ≤ ‖u 0‖ := by
      have h1 := R_seq_ge_half hN20 (by linarith : 10 ≤ s.re)
      have h2 : (u 0).re = R_seq N s.re := by simp [u, w_seq, R_seq]
      rw [← h2] at h1; exact h1.trans (Complex.re_le_norm _)
    have hu0_le : ‖u 0‖ ≤ (N : ℝ) := by
      have h1 : ‖u 0‖ ≤ ‖((((N : ℝ) / 2 - (1 / 6 : ℝ) * Real.log ((N : ℝ) / 2) : ℝ) : ℂ))‖ + ‖s‖ :=
        norm_add_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      have hlog0 : 0 ≤ Real.log ((N : ℝ) / 2) := Real.log_nonneg (by
        have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
        linarith)
      have hRpos := R_seq_ge_half hN20 (τ := 10) le_rfl
      have hpos_m : 0 ≤ (N : ℝ) / 2 - (1 / 6 : ℝ) * Real.log ((N : ℝ) / 2) := by
        have hN20r : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
        have := Real.log_le_sub_one_of_pos hN2pos
        linarith
      rw [abs_of_nonneg hpos_m] at h1
      linarith
    rw [← Real.log_div hN2pos.ne' hu0_pos.ne', abs_le]
    have hdiv_ge : (1 / 2 : ℝ) ≤ ((N : ℝ) / 2) / ‖u 0‖ := by
      rw [le_div_iff₀ hu0_pos]; linarith
    have hdiv_le : ((N : ℝ) / 2) / ‖u 0‖ ≤ 10 / 9 := by
      rw [div_le_iff₀ hu0_pos]; linarith
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have h3 := Real.log_le_log (by norm_num) hdiv_ge
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
      have h2 := Real.log_le_log (by positivity) hdiv_le
      linarith
  have hP1 : ‖∑ k ∈ Finset.range N, (u (k + 1) - (u k - 1 / 2 + 1 / (12 * u k)))‖ ≤ 1 / 4 := by
    calc ‖∑ k ∈ Finset.range N, (u (k + 1) - (u k - 1 / 2 + 1 / (12 * u k)))‖
        ≤ ∑ k ∈ Finset.range N, ‖u (k + 1) - (u k - 1 / 2 + 1 / (12 * u k))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, 1 / (16 * ‖u k‖ ^ 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkN := Finset.mem_range.mp hk
          have h8 := hu8 k hkN
          have huk_pos : 0 < ‖u k‖ := by linarith
          have h1 := norm_Phi_sub_approx h8
          rw [← Function.iterate_succ_apply' Phi k (w_seq N s)] at h1
          refine h1.trans (one_div_le_one_div_of_le (by positivity) ?_)
          calc 16 * ‖u k‖ ^ 2 = 2 * 8 * ‖u k‖ ^ 2 := by ring
            _ ≤ 2 * ‖u k‖ * ‖u k‖ ^ 2 := by gcongr
            _ = 2 * ‖u k‖ ^ 3 := by ring
      _ = (1 / 16 : ℝ) * ∑ k ∈ Finset.range N, 1 / ‖u k‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (1 / 16 : ℝ) * (72 / ‖s‖) := by gcongr
      _ ≤ 1 / 4 := by
          have : 72 / ‖s‖ ≤ 72 / 100 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_norm
          linarith
  have hP2 : ‖(1 / 12 : ℂ) * ∑ k ∈ Finset.range N, ((u k)⁻¹ + 2 * Complex.log (u (k + 1) / u k))‖ ≤
      1 / 4 := by
    rw [norm_mul]
    have h12 : ‖(1 / 12 : ℂ)‖ = 1 / 12 := by norm_num
    rw [h12]
    calc (1 / 12 : ℝ) * ‖∑ k ∈ Finset.range N, ((u k)⁻¹ + 2 * Complex.log (u (k + 1) / u k))‖
        ≤ (1 / 12 : ℝ) * ∑ k ∈ Finset.range N, 1 / ‖u k‖ ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          have h1 := norm_inv_add_two_log_Phi_div_le (hu8 k (Finset.mem_range.mp hk))
          simpa [u, Function.iterate_succ_apply'] using h1
      _ ≤ (1 / 12 : ℝ) * (72 / ‖s‖) := by gcongr
      _ ≤ 1 / 4 := by
          have : 72 / ‖s‖ ≤ 72 / 100 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_norm
          linarith
  have hP3_raw :
      ‖(1 / 6 : ℂ) * ((∑ k ∈ Finset.range N, Complex.log (u (k + 1) / u k)) +
        (Real.log ((N : ℝ) / 2) : ℂ))‖ ≤ (1 / 6 : ℝ) * (Real.log ‖u N‖ + 1 + Real.pi) := by
    rw [norm_mul]
    have h6 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
    rw [h6]
    gcongr
    set Z : ℂ := (∑ k ∈ Finset.range N, Complex.log (u (k + 1) / u k)) +
      (Real.log ((N : ℝ) / 2) : ℂ)
    have hZ_re : |Z.re| ≤ Real.log ‖u N‖ + 1 := by
      have h1 : Z.re = Real.log ‖u N‖ + (Real.log ((N : ℝ) / 2) - Real.log ‖u 0‖) := by
        simp only [Z, Complex.add_re, Complex.ofReal_re, hlog_re]; ring
      rw [h1]
      have hlogN_nn : 0 ≤ Real.log ‖u N‖ := Real.log_nonneg (by have := (horb N le_rfl).1; linarith)
      calc |Real.log ‖u N‖ + (Real.log ((N : ℝ) / 2) - Real.log ‖u 0‖)|
          ≤ |Real.log ‖u N‖| + |Real.log ((N : ℝ) / 2) - Real.log ‖u 0‖| := abs_add_le _ _
        _ = Real.log ‖u N‖ + |Real.log ((N : ℝ) / 2) - Real.log ‖u 0‖| := by
            rw [abs_of_nonneg hlogN_nn]
        _ ≤ Real.log ‖u N‖ + 1 := by linarith
    have hZ_im : |Z.im| ≤ Real.pi := by
      have : Z.im = (∑ k ∈ Finset.range N, Complex.log (u (k + 1) / u k)).im := by
        simp [Z]
      rw [this]; exact hlog_im
    calc ‖Z‖ ≤ |Z.re| + |Z.im| := Complex.norm_le_abs_re_add_abs_im Z
      _ ≤ Real.log ‖u N‖ + 1 + Real.pi := by linarith
  have huN_sub_raw : ‖u N - s‖ ≤ 1 / 2 + (1 / 6 : ℝ) * (Real.log ‖u N‖ + 1 + Real.pi) := by
    rw [hU_sub_id]
    calc ‖(∑ k ∈ Finset.range N, (u (k + 1) - (u k - 1 / 2 + 1 / (12 * u k)))) +
            (1 / 12 : ℂ) * (∑ k ∈ Finset.range N, ((u k)⁻¹ + 2 * Complex.log (u (k + 1) / u k))) -
            (1 / 6 : ℂ) * ((∑ k ∈ Finset.range N, Complex.log (u (k + 1) / u k)) +
              (Real.log ((N : ℝ) / 2) : ℂ))‖
        ≤ ‖(∑ k ∈ Finset.range N, (u (k + 1) - (u k - 1 / 2 + 1 / (12 * u k)))) +
            (1 / 12 : ℂ) * (∑ k ∈ Finset.range N, ((u k)⁻¹ + 2 * Complex.log (u (k + 1) / u k)))‖ +
          ‖(1 / 6 : ℂ) * ((∑ k ∈ Finset.range N, Complex.log (u (k + 1) / u k)) +
            (Real.log ((N : ℝ) / 2) : ℂ))‖ := norm_sub_le _ _
      _ ≤ (1 / 4 + 1 / 4) + (1 / 6 : ℝ) * (Real.log ‖u N‖ + 1 + Real.pi) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add hP1 hP2)
      _ = 1 / 2 + (1 / 6 : ℝ) * (Real.log ‖u N‖ + 1 + Real.pi) := by ring
  have huN_le_2s : ‖u N‖ ≤ 2 * ‖s‖ := by
    have h1 : ‖u N‖ - ‖s‖ ≤ ‖u N - s‖ := norm_sub_norm_le _ _
    have h2 : Real.log ‖u N‖ ≤ ‖u N‖ - 1 :=
      Real.log_le_sub_one_of_pos (by have := (horb N le_rfl).1; linarith)
    have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
    linarith
  have huN_sub_s : ‖u N - s‖ ≤ Real.log ‖s‖ + 2 := by
    have h1 : Real.log ‖u N‖ ≤ Real.log (2 * ‖s‖) :=
      Real.log_le_log (by have := (horb N le_rfl).1; linarith) huN_le_2s
    have h2 : Real.log (2 * ‖s‖) = Real.log 2 + Real.log ‖s‖ :=
      Real.log_mul two_ne_zero hs_pos.ne'
    have h3 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
    have hlog_nn : 0 ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
    linarith
  exact huN_sub_s

lemma norm_neg_deriv_L_lim_sub_inv_sq {s : ℂ} (hs : 100 ≤ s.re) :
    ‖-deriv L_lim s - s⁻¹ ^ 2‖ ≤ 1000 * (Real.log ‖s‖ + 3) / ‖s‖ ^ 3 := by
  have hs_norm : 100 ≤ ‖s‖ := hs.trans (Complex.re_le_norm s)
  have hs_pos : 0 < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := norm_pos_iff.mp hs_pos
  have hs_omega : s ∈ Omega := by change 9.8 < s.re; linarith
  have hlim_deriv : Tendsto (fun N : ℕ => -deriv (L_seq N) s - s⁻¹ ^ 2) atTop
      (𝓝 (-deriv L_lim s - s⁻¹ ^ 2)) := by
    have h1 : Tendsto (fun N : ℕ => deriv (L_seq N) s) atTop (𝓝 (deriv L_lim s)) := by
      have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Omega).mp
        tendstoLocallyUniformlyOn_deriv_L_seq {s} (Set.singleton_subset_iff.mpr hs_omega)
        isCompact_singleton
      exact hunif.tendsto_at (Set.mem_singleton s)
    exact h1.neg.sub tendsto_const_nhds
  refine le_of_tendsto hlim_deriv.norm ?_
  filter_upwards [Filter.eventually_ge_atTop (max 20 (Nat.ceil (4 * ‖s‖) + 1))] with N hN
  have hN20 : 20 ≤ N := le_trans (le_max_left _ _) hN
  have hNs : 4 * ‖s‖ ≤ (N : ℝ) := by
    have h1 := le_trans (le_max_right _ _) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * ‖s‖) ≤ N))
  have horb := halfplane_orbit_ge N hN20 (s := s) (by linarith)
  set u : ℕ → ℂ := fun k => Phi^[k] (w_seq N s)
  have hu8 : ∀ k < N, 8 ≤ ‖u k‖ := fun k hk => (horb k (le_of_lt hk)).1
  have huM : ∀ k < N, ‖s‖ / 6 ≤ ‖u k‖ := fun k hk => (horb k (le_of_lt hk)).2.1
  have hM8 : 8 ≤ ‖s‖ / 6 := by linarith
  have hsum_sq : ∑ k ∈ Finset.range N, 1 / ‖u k‖ ^ 2 ≤ 72 / ‖s‖ := by
    have h := sum_inv_sq_le N (w_seq N s) hM8 huM
    have heq : 12 / (‖s‖ / 6) = 72 / ‖s‖ := by ring
    linarith
  have huN_sub_s : ‖u N - s‖ ≤ Real.log ‖s‖ + 2 := norm_U_seq_sub_le hs hN20 hNs
  have hlog_le : Real.log ‖s‖ ≤ ‖s‖ / 4 + 1 := by
    have ha : Real.log ‖s‖ = Real.log (‖s‖ / 4) + Real.log 4 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
    have hb := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ‖s‖ / 4 by linarith)
    have hc : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num; linarith
    linarith
  have huN_le_2s : ‖u N‖ ≤ 2 * ‖s‖ := by
    have h1 : ‖u N‖ - ‖s‖ ≤ ‖u N - s‖ := norm_sub_norm_le _ _
    linarith
  have huN_ge_half : ‖s‖ / 2 ≤ ‖u N‖ := by
    have h1 : ‖s‖ - ‖u N‖ ≤ ‖u N - s‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    linarith
  -- Now compute -deriv (L_seq N) s using telescoping_exp_sum_inv!
  have hw0_ne : w_seq N s ≠ 0 := by
    have := (horb 0 (Nat.zero_le N)).1
    simp only [Function.iterate_zero, id_eq] at this
    intro h0; rw [h0, norm_zero] at this; linarith
  have huN_ne : u N ≠ 0 := by intro h0; rw [h0, norm_zero] at huN_ge_half; linarith
  have hd := (hasDerivAt_L_seq N hN20 (s := s) (by linarith)).deriv
  have htel := telescoping_exp_sum_inv N (w_seq N s) hw0_ne hu8
  set E : ℂ := ∑ k ∈ Finset.range N, ((u k)⁻¹ + 2 * Complex.log (u (k + 1) / u k))
  have hneg_d : -deriv (L_seq N) s = (u N)⁻¹ ^ 2 * Complex.exp E := by
    rw [hd, neg_mul, neg_neg]
    have h1 : Complex.exp (∑ k ∈ Finset.range N, (u k)⁻¹) =
        ((w_seq N s) ^ 2 / (u N) ^ 2) * Complex.exp E := by
      have htel' : ((u N) ^ 2 / (w_seq N s) ^ 2) * Complex.exp (∑ k ∈ Finset.range N, (u k)⁻¹) =
          Complex.exp E := by
        simpa [u, E, Function.iterate_succ_apply'] using htel
      rw [← htel']; field_simp [hw0_ne, huN_ne]
    rw [h1]; field_simp [hw0_ne, huN_ne]
  rw [hneg_d]
  have hE_norm : ‖E‖ ≤ 72 / ‖s‖ := by
    calc ‖E‖
        ≤ ∑ k ∈ Finset.range N, ‖(u k)⁻¹ + 2 * Complex.log (u (k + 1) / u k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, 1 / ‖u k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h1 := norm_inv_add_two_log_Phi_div_le (hu8 k (Finset.mem_range.mp hk))
          simpa [u, Function.iterate_succ_apply'] using h1
      _ ≤ 72 / ‖s‖ := hsum_sq
  have hexpE_sub : ‖Complex.exp E - 1‖ ≤ 200 / ‖s‖ := by
    have h1 : ‖Complex.exp E - 1‖ ≤ Real.exp ‖E‖ - 1 := norm_gC_le_gR E
    have hE_le1 : ‖E‖ ≤ 1 := hE_norm.trans ((div_le_one hs_pos).mpr (by linarith))
    have hb := Real.exp_bound (x := ‖E‖) (by rw [abs_of_nonneg (norm_nonneg E)]; exact hE_le1)
      (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, abs_of_nonneg (norm_nonneg E)] at hb
    have h2 := (abs_le.mp hb).2
    have hcoeff : ((Nat.succ 2 : ℕ) : ℝ) * ((2 : ℝ) * 2)⁻¹ = (3 : ℝ) / 4 := by norm_num
    have hsq : ‖E‖ ^ 2 * (3 / 4 : ℝ) ≤ ‖E‖ := by nlinarith [norm_nonneg E]
    have h3 : Real.exp ‖E‖ - 1 ≤ 2 * ‖E‖ := by linarith
    have h4 : 2 * ‖E‖ ≤ 200 / ‖s‖ := by
      calc 2 * ‖E‖ ≤ 2 * (72 / ‖s‖) := by gcongr
        _ = 144 / ‖s‖ := by ring
        _ ≤ 200 / ‖s‖ := div_le_div_of_nonneg_right (by norm_num) hs_pos.le
    linarith
  have hsplit : (u N)⁻¹ ^ 2 * Complex.exp E - s⁻¹ ^ 2 =
      (u N)⁻¹ ^ 2 * (Complex.exp E - 1) + ((u N)⁻¹ ^ 2 - s⁻¹ ^ 2) := by ring
  rw [hsplit]
  have hPartA : ‖(u N)⁻¹ ^ 2 * (Complex.exp E - 1)‖ ≤ 800 / ‖s‖ ^ 3 := by
    rw [norm_mul, norm_pow, norm_inv]
    have hinv2 : ‖u N‖⁻¹ ^ 2 ≤ 4 / ‖s‖ ^ 2 := by
      have h1 : ‖u N‖⁻¹ ≤ 2 / ‖s‖ := by
        rw [inv_le_comm₀ (by linarith) (by positivity)]
        have : (2 / ‖s‖)⁻¹ = ‖s‖ / 2 := by rw [inv_div]
        linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2; exact h2
    calc ‖u N‖⁻¹ ^ 2 * ‖Complex.exp E - 1‖
        ≤ (4 / ‖s‖ ^ 2) * (200 / ‖s‖) := by gcongr
      _ = 800 / ‖s‖ ^ 3 := by ring
  have hPartB : ‖(u N)⁻¹ ^ 2 - s⁻¹ ^ 2‖ ≤ 12 * (Real.log ‖s‖ + 2) / ‖s‖ ^ 3 := by
    have hfac : (u N)⁻¹ ^ 2 - s⁻¹ ^ 2 = (s - u N) * (s + u N) / ((u N) ^ 2 * s ^ 2) := by
      field_simp [huN_ne, hs0]; ring
    rw [hfac, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_sub_rev]
    have hsum_norm : ‖s + u N‖ ≤ 3 * ‖s‖ := by
      calc ‖s + u N‖ ≤ ‖s‖ + ‖u N‖ := norm_add_le _ _
        _ ≤ ‖s‖ + 2 * ‖s‖ := by gcongr
        _ = 3 * ‖s‖ := by ring
    have hden_ge : ‖s‖ ^ 4 / 4 ≤ ‖u N‖ ^ 2 * ‖s‖ ^ 2 := by
      have h1 : ‖s‖ ^ 2 / 4 ≤ ‖u N‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) huN_ge_half 2
        linarith [show (‖s‖ / 2) ^ 2 = ‖s‖ ^ 2 / 4 by ring]
      calc ‖s‖ ^ 4 / 4 = (‖s‖ ^ 2 / 4) * ‖s‖ ^ 2 := by ring
        _ ≤ ‖u N‖ ^ 2 * ‖s‖ ^ 2 := by gcongr
    have hlog_nn : 0 ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
    calc ‖u N - s‖ * ‖s + u N‖ / (‖u N‖ ^ 2 * ‖s‖ ^ 2)
        ≤ ((Real.log ‖s‖ + 2) * (3 * ‖s‖)) / (‖s‖ ^ 4 / 4) :=
          div_le_div₀ (by positivity) (mul_le_mul huN_sub_s hsum_norm (norm_nonneg _) (by linarith))
            (by positivity) hden_ge
      _ = 12 * (Real.log ‖s‖ + 2) / ‖s‖ ^ 3 := by field_simp [hs_pos.ne']; ring
  calc ‖(u N)⁻¹ ^ 2 * (Complex.exp E - 1) + ((u N)⁻¹ ^ 2 - s⁻¹ ^ 2)‖
      ≤ ‖(u N)⁻¹ ^ 2 * (Complex.exp E - 1)‖ + ‖(u N)⁻¹ ^ 2 - s⁻¹ ^ 2‖ := norm_add_le _ _
    _ ≤ 800 / ‖s‖ ^ 3 + 12 * (Real.log ‖s‖ + 2) / ‖s‖ ^ 3 := add_le_add hPartA hPartB
    _ ≤ 1000 * (Real.log ‖s‖ + 3) / ‖s‖ ^ 3 := by
        have hlog_nn : 0 ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma phi_pos_small : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo 0 δ, 0 < phi x := by
  refine ⟨1 / (10 ^ 10 : ℝ), by positivity, fun x hx => ?_⟩
  have hx_pos : 0 < x := hx.1
  have hx_lt : x < 1 / (10 ^ 10 : ℝ) := hx.2
  have hτ_ge : 100 ≤ 1 / x := by
    rw [le_div_iff₀ hx_pos]; linarith
  have hphi_eq := phi_eq_of_tau (τ := 1 / x) (by linarith) hx_pos
  have h1x : (1 / x) * x = 1 := by field_simp [hx_pos.ne']
  rw [h1x] at hphi_eq
  -- Change variable t = v / x in the ℝ-integral
  have hsub := Measure.integral_comp_div
    (fun v : ℝ => (-deriv L_lim (((1 / x : ℝ) : ℂ) - (v : ℂ) * I)) *
      Complex.exp (-((x * v : ℝ) : ℂ) * I)) x
  -- Actually apply integral_comp_div to g(t) = ... at a = x so t / x becomes v / x!
  have hchange :
      ∫ t : ℝ, (-deriv L_lim (((1 / x : ℝ) : ℂ) - (t : ℂ) * I)) *
        Complex.exp (-((x * t : ℝ) : ℂ) * I) =
      (1 / x : ℂ) *
        ∫ v : ℝ, (-deriv L_lim (((1 : ℂ) - (v : ℂ) * I) / (x : ℂ))) *
          Complex.exp (-(v : ℂ) * I) := by
    have hs := Measure.integral_comp_div
      (fun t : ℝ => (-deriv L_lim (((1 / x : ℝ) : ℂ) - (t : ℂ) * I)) *
        Complex.exp (-((x * t : ℝ) : ℂ) * I)) x
    -- hs : ∫ v, g (v / x) = |x| • ∫ t, g t
    rw [abs_of_pos hx_pos, Complex.real_smul] at hs
    have hlhs :
        (∫ v : ℝ, (-deriv L_lim (((1 / x : ℝ) : ℂ) - ((v / x : ℝ) : ℂ) * I)) *
          Complex.exp (-((x * (v / x) : ℝ) : ℂ) * I)) =
        ∫ v : ℝ, (-deriv L_lim (((1 : ℂ) - (v : ℂ) * I) / (x : ℂ))) *
          Complex.exp (-(v : ℂ) * I) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      have h1 : ((1 / x : ℝ) : ℂ) - ((v / x : ℝ) : ℂ) * I =
          ((1 : ℂ) - (v : ℂ) * I) / (x : ℂ) := by push_cast; ring
      have h2 : x * (v / x) = v := by field_simp [hx_pos.ne']
      dsimp only
      rw [h1, h2]
    rw [hlhs] at hs
    have hx0c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    calc ∫ t : ℝ, (-deriv L_lim (((1 / x : ℝ) : ℂ) - (t : ℂ) * I)) *
            Complex.exp (-((x * t : ℝ) : ℂ) * I)
        = (1 / x : ℂ) * ((x : ℂ) * ∫ t : ℝ, (-deriv L_lim (((1 / x : ℝ) : ℂ) - (t : ℂ) * I)) *
            Complex.exp (-((x * t : ℝ) : ℂ) * I)) := by
            rw [← mul_assoc, one_div_mul_cancel hx0c, one_mul]
      _ = (1 / x : ℂ) * ∫ v : ℝ, (-deriv L_lim (((1 : ℂ) - (v : ℂ) * I) / (x : ℂ))) *
            Complex.exp (-(v : ℂ) * I) := by rw [← hs]
  have hphi_v :
      phi x = (Real.exp 1 / (2 * Real.pi)) *
        (∫ v : ℝ, (-(1 / (x : ℂ) ^ 2) * deriv L_lim (((1 : ℂ) - (v : ℂ) * I) / (x : ℂ))) *
          Complex.exp (-(v : ℂ) * I)).re := by
    rw [hphi_eq, hchange]
    have hmul_in :
        (∫ v : ℝ, (-(1 / (x : ℂ) ^ 2) * deriv L_lim (((1 : ℂ) - (v : ℂ) * I) / (x : ℂ))) *
          Complex.exp (-(v : ℂ) * I)) =
        ((1 / x ^ 2 : ℝ) : ℂ) *
          ∫ v : ℝ, (-deriv L_lim (((1 : ℂ) - (v : ℂ) * I) / (x : ℂ))) *
            Complex.exp (-(v : ℂ) * I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      push_cast; ring
    rw [hmul_in]
    have hcast1 : (1 / x : ℂ) = ((1 / x : ℝ) : ℂ) := by push_cast; ring
    rw [hcast1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  -- Compare phi x with 1 = cauchy_geometric_limit!
  set f1 : ℝ → ℂ := fun v =>
    (-(1 / (x : ℂ) ^ 2) * deriv L_lim (((1 : ℂ) - (v : ℂ) * I) / (x : ℂ))) *
      Complex.exp (-(v : ℂ) * I)
  set f2 : ℝ → ℂ := fun v => ((1 : ℂ) - (v : ℂ) * I)⁻¹ ^ 2 * Complex.exp (-(v : ℂ) * I)
  have hf1_int : Integrable f1 := by
    have hcont : Continuous f1 := by
      have h1 : Continuous (fun v : ℝ => deriv L_lim (((1 : ℂ) - (v : ℂ) * I) / (x : ℂ))) :=
        continuousOn_deriv_L_lim.comp_continuous (by fun_prop) (fun v => by
          change 9.8 < (((1 : ℂ) - (v : ℂ) * I) / (x : ℂ)).re
          have : (((1 : ℂ) - (v : ℂ) * I) / (x : ℂ)).re = 1 / x := by
            rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
            simp
          rw [this]; linarith)
      exact ((continuous_const.mul h1).mul (by fun_prop))
    refine (integrable_inv_one_add_sq.const_mul (600 / x ^ 2)).mono' hcont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun v => ?_
    have h1 := norm_neg_deriv_L_lim_le (τ := 1 / x) (by linarith) (v / x)
    have hs_eq : ((1 / x : ℝ) : ℂ) - ((v / x : ℝ) : ℂ) * I =
        ((1 : ℂ) - (v : ℂ) * I) / (x : ℂ) := by push_cast; ring
    rw [hs_eq] at h1
    simp only [f1, norm_mul, norm_neg, norm_div, norm_one, norm_pow]
    have hexp1 : ‖Complex.exp (-(v : ℂ) * I)‖ = 1 := by
      have : -(v : ℂ) * I = ((-v : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
    rw [hexp1, hnx, mul_one]
    have h1' : ‖deriv L_lim (((1 : ℂ) - (v : ℂ) * I) / (x : ℂ))‖ ≤ 600 / (1 + (v / x) ^ 2) := by
      simpa using h1
    have hden : 1 + v ^ 2 ≤ 1 + (v / x) ^ 2 := by
      have : v ^ 2 ≤ (v / x) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        have : x ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg v]
      linarith
    calc 1 / x ^ 2 * ‖deriv L_lim (((1 : ℂ) - (v : ℂ) * I) / (x : ℂ))‖
        ≤ 1 / x ^ 2 * (600 / (1 + (v / x) ^ 2)) := by gcongr
      _ ≤ 1 / x ^ 2 * (600 / (1 + v ^ 2)) := by gcongr
      _ = 600 / x ^ 2 * (1 + v ^ 2)⁻¹ := by ring
  have hf2_int : Integrable f2 := by
    have hcont : Continuous f2 := by
      have hne : ∀ v : ℝ, (1 : ℂ) - (v : ℂ) * I ≠ 0 := fun v h => by
        have := congrArg Complex.re h; simp at this
      exact (((by fun_prop : Continuous fun v : ℝ => (1 : ℂ) - (v : ℂ) * I).inv₀ hne).pow 2).mul
        (by fun_prop)
    refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun v => ?_
    simp only [f2, norm_mul, norm_pow, norm_inv]
    have hexp1 : ‖Complex.exp (-(v : ℂ) * I)‖ = 1 := by
      have : -(v : ℂ) * I = ((-v : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hsq : ‖(1 : ℂ) - (v : ℂ) * I‖ ^ 2 = 1 + v ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [hexp1, mul_one, inv_pow, hsq]
  have hdiff_bound : ∀ v : ℝ,
      ‖f1 v - f2 v‖ ≤ (1000 * x * (Real.log (1 / x) + 4)) * (1 + v ^ 2)⁻¹ := by
    intro v
    set s : ℂ := ((1 : ℂ) - (v : ℂ) * I) / (x : ℂ)
    have hs_re : 100 ≤ s.re := by
      have : s.re = 1 / x := by
        simp only [s, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]; simp
      rw [this]; exact hτ_ge
    have hb := norm_neg_deriv_L_lim_sub_inv_sq hs_re
    have hns : ‖s‖ = Real.sqrt (1 + v ^ 2) / x := by
      simp only [s, norm_div]
      have h1 : ‖(1 : ℂ) - (v : ℂ) * I‖ = Real.sqrt (1 + v ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      have h2 : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
      rw [h1, h2]
    have hrew : f1 v - f2 v =
        (1 / (x : ℂ) ^ 2) * (-deriv L_lim s - s⁻¹ ^ 2) * Complex.exp (-(v : ℂ) * I) := by
      simp only [f1, f2, s]
      have hx0c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      have h1v : (1 : ℂ) - (v : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this
      field_simp [hx0c, h1v]
    rw [hrew, norm_mul, norm_mul, norm_div, norm_one, norm_pow]
    have hexp1 : ‖Complex.exp (-(v : ℂ) * I)‖ = 1 := by
      have : -(v : ℂ) * I = ((-v : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
    rw [hexp1, hnx, mul_one]
    have hrt_pos : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hrt_ge1 : 1 ≤ Real.sqrt (1 + v ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + v ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v])
    have hlog_split : Real.log ‖s‖ ≤ Real.sqrt (1 + v ^ 2) + Real.log (1 / x) := by
      rw [hns, div_eq_mul_inv, ← one_div, Real.log_mul hrt_pos.ne' (by positivity)]
      linarith [Real.log_le_sub_one_of_pos hrt_pos]
    have hlog_nn : 0 ≤ Real.log (1 / x) := Real.log_nonneg (by linarith)
    have hcub : ‖s‖ ^ 3 = (1 + v ^ 2) * Real.sqrt (1 + v ^ 2) / x ^ 3 := by
      rw [hns, div_pow, pow_succ, Real.sq_sqrt (by positivity)]
    calc 1 / x ^ 2 * ‖-deriv L_lim s - s⁻¹ ^ 2‖
        ≤ 1 / x ^ 2 * (1000 * (Real.log ‖s‖ + 3) / ‖s‖ ^ 3) := by gcongr
      _ = 1000 * x * (Real.log ‖s‖ + 3) / ((1 + v ^ 2) * Real.sqrt (1 + v ^ 2)) := by
          rw [hcub]; field_simp [hx_pos.ne', hrt_pos.ne']
      _ ≤ 1000 * x * ((Real.log (1 / x) + 4) * Real.sqrt (1 + v ^ 2)) /
            ((1 + v ^ 2) * Real.sqrt (1 + v ^ 2)) := by
          gcongr
          nlinarith
      _ = (1000 * x * (Real.log (1 / x) + 4)) * (1 + v ^ 2)⁻¹ := by
          field_simp [hrt_pos.ne']
  have hphi_sub_1 : |phi x - 1| ≤
      (Real.exp 1 / (2 * Real.pi)) * ((1000 * x * (Real.log (1 / x) + 4)) * Real.pi) := by
    have hdiff_eq : phi x - 1 =
        (Real.exp 1 / (2 * Real.pi)) * (∫ v : ℝ, (f1 v - f2 v)).re := by
      calc phi x - 1
          = (Real.exp 1 / (2 * Real.pi)) * (∫ v : ℝ, f1 v).re -
              (Real.exp 1 / (2 * Real.pi)) * (∫ v : ℝ, f2 v).re := by
              rw [hphi_v, cauchy_geometric_limit]
        _ = (Real.exp 1 / (2 * Real.pi)) * (∫ v : ℝ, (f1 v - f2 v)).re := by
              rw [← mul_sub, ← Complex.sub_re, ← integral_sub hf1_int hf2_int]
    rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < Real.exp 1 / (2 * Real.pi))]
    gcongr
    calc |(∫ v : ℝ, (f1 v - f2 v)).re|
        ≤ ‖∫ v : ℝ, (f1 v - f2 v)‖ := Complex.abs_re_le_norm _
      _ ≤ ∫ v : ℝ, ‖f1 v - f2 v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, (1000 * x * (Real.log (1 / x) + 4)) * (1 + v ^ 2)⁻¹ := by
          refine integral_mono (hf1_int.sub hf2_int).norm
            (integrable_inv_one_add_sq.const_mul _) hdiff_bound
      _ = (1000 * x * (Real.log (1 / x) + 4)) * ∫ v : ℝ, (1 + v ^ 2)⁻¹ := integral_const_mul _ _
      _ = (1000 * x * (Real.log (1 / x) + 4)) * Real.pi := by rw [integral_univ_inv_one_add_sq]
  have hsmall : (Real.exp 1 / (2 * Real.pi)) * ((1000 * x * (Real.log (1 / x) + 4)) * Real.pi) ≤
      1 / 2 := by
    have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hlog_rt : Real.log (1 / x) ≤ 2 / Real.sqrt x := by
      have hrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
      have h1 : Real.log (1 / x) = 2 * Real.log (1 / Real.sqrt x) := by
        rw [← Real.log_rpow (by positivity), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
          div_pow, one_pow, Real.sq_sqrt hx_pos.le]
      rw [h1]
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / Real.sqrt x by positivity)
      have h3 : 2 * (1 / Real.sqrt x) = 2 / Real.sqrt x := by ring
      linarith
    have hrt_le : Real.sqrt x ≤ 1 / (10 ^ 5 : ℝ) := by
      have : x ≤ (1 / (10 ^ 5 : ℝ)) ^ 2 := by norm_num at hx_lt ⊢; linarith
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (10 ^ 5 : ℝ))] using Real.sqrt_le_sqrt this
    have hx_rt : x * (Real.log (1 / x) + 4) ≤ 6 * Real.sqrt x := by
      have hrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      have h1 : x * (2 / Real.sqrt x) = 2 * Real.sqrt x :=
        calc x * (2 / Real.sqrt x)
            = (Real.sqrt x * Real.sqrt x) * (2 / Real.sqrt x) := by rw [hrt_sq]
          _ = 2 * Real.sqrt x := by field_simp [(Real.sqrt_pos.mpr hx_pos).ne']
      have h2 : x ≤ Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]
      nlinarith
    have hcancel : (Real.exp 1 / (2 * Real.pi)) * ((1000 * x * (Real.log (1 / x) + 4)) * Real.pi) =
        500 * Real.exp 1 * (x * (Real.log (1 / x) + 4)) := by
      field_simp [Real.pi_pos.ne']; ring
    rw [hcancel]
    have : 500 * Real.exp 1 * (x * (Real.log (1 / x) + 4)) ≤
        500 * 3 * (6 * (1 / (10 ^ 5 : ℝ))) := by
      have hnn : 0 ≤ x * (Real.log (1 / x) + 4) := by
        have : 0 ≤ Real.log (1 / x) := Real.log_nonneg (by linarith)
        positivity
      nlinarith
    norm_num at this ⊢; linarith
  linarith [(abs_le.mp hphi_sub_1).1]

lemma f_mono_left (k m : ℕ) : OMA.S_oeis_a346802.f k m ≤ OMA.S_oeis_a346802.f (k + 1) m := by
  cases m with
  | zero => cases k <;> simp [OMA.S_oeis_a346802.f]
  | succ m =>
    conv_rhs => rw [OMA.S_oeis_a346802.f]
    have hlast := Finset.single_le_sum (f := fun i : Fin (m + 1) =>
      Nat.choose m i * OMA.S_oeis_a346802.f k (i + 1) * OMA.S_oeis_a346802.f (k + 1) (m - i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last m))
    have hf0 : OMA.S_oeis_a346802.f (k + 1) 0 = 1 := by
      rw [OMA.S_oeis_a346802.f]
    simpa [hf0] using hlast

lemma f_conv_lower (k m : ℕ) :
    ∑ j ∈ Finset.Ico 1 m,
      Nat.choose m j * OMA.S_oeis_a346802.f k j * OMA.S_oeis_a346802.f k (m - j) ≤
      2 * OMA.S_oeis_a346802.f (k + 1) m := by
  cases m with
  | zero => simp
  | succ m =>
    have h1 : ∑ i ∈ Finset.range m,
        Nat.choose m i * OMA.S_oeis_a346802.f k (i + 1) * OMA.S_oeis_a346802.f k (m - i) ≤
        OMA.S_oeis_a346802.f (k + 1) (m + 1) := by
      conv_rhs => rw [OMA.S_oeis_a346802.f]
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        Nat.choose m i * OMA.S_oeis_a346802.f k (i + 1) * OMA.S_oeis_a346802.f (k + 1) (m - i)),
        Finset.sum_range_succ]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (Nat.le_add_right _ _)
      exact Nat.mul_le_mul_left _ (f_mono_left k (m - i))
    have hshift :
        ∑ j ∈ Finset.Ico 1 (m + 1),
          Nat.choose m (j - 1) * OMA.S_oeis_a346802.f k j * OMA.S_oeis_a346802.f k (m + 1 - j) =
        ∑ i ∈ Finset.range m,
          Nat.choose m i * OMA.S_oeis_a346802.f k (i + 1) * OMA.S_oeis_a346802.f k (m - i) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : 1 + i = i + 1 := by omega
      have h2 : m + 1 - (i + 1) = m - i := by omega
      rw [h1, h2]
    have hsym :
        ∑ j ∈ Finset.Ico 1 (m + 1),
          Nat.choose m j * OMA.S_oeis_a346802.f k j * OMA.S_oeis_a346802.f k (m + 1 - j) =
        ∑ j ∈ Finset.Ico 1 (m + 1),
          Nat.choose m (j - 1) * OMA.S_oeis_a346802.f k j * OMA.S_oeis_a346802.f k (m + 1 - j) := by
      refine Finset.sum_bij (fun j _ => m + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_Ico] at hj1 hj2; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨m + 1 - j, by rw [Finset.mem_Ico]; omega, by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hsub1 : m + 1 - j - 1 = m - j := by omega
        have hsub2 : m + 1 - (m + 1 - j) = j := by omega
        rw [hsub1, hsub2, Nat.choose_symm (by omega : j ≤ m)]
        ring
    have hpascal :
        ∑ j ∈ Finset.Ico 1 (m + 1),
          Nat.choose (m + 1) j * OMA.S_oeis_a346802.f k j * OMA.S_oeis_a346802.f k (m + 1 - j) =
        (∑ j ∈ Finset.Ico 1 (m + 1),
          Nat.choose m (j - 1) * OMA.S_oeis_a346802.f k j * OMA.S_oeis_a346802.f k (m + 1 - j)) +
        (∑ j ∈ Finset.Ico 1 (m + 1),
          Nat.choose m j * OMA.S_oeis_a346802.f k j * OMA.S_oeis_a346802.f k (m + 1 - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hj1 : j = (j - 1) + 1 := by omega
      have hch : Nat.choose (m + 1) j = Nat.choose m (j - 1) + Nat.choose m j := by
        conv_lhs => rw [hj1]
        rw [Nat.choose_succ_succ, show (j - 1).succ = j by omega]
      rw [hch]
      ring
    rw [hpascal, hsym, hshift]
    omega

lemma phi_conv_ineq {x ε : ℝ} (hε : 0 < ε) (hεx : ε < x / 2) :
    ∫ y in ε..(x - ε), phi y * phi (x - y) ≤ 2 * Real.exp (x / 2) * phi x := by
  have hx : 0 < x := by linarith
  -- Define step functions h_n(y) * htilde_n(y) on [ε, x - ε]
  set m_n : ℕ → ℕ := fun n => Nat.floor (x * (n : ℝ) / 2)
  set j_n : ℕ → ℝ → ℕ := fun n y => Nat.floor (y * (n : ℝ) / 2)
  set S_n : ℕ → ℕ → ℝ := fun n j =>
    ((n : ℝ) / 2) * ((OMA.S_oeis_a346802.f (n + 1) j : ℝ) / (j.factorial : ℝ)) *
      (r_seq (n + 2) 10) ^ j
  -- Step 1: Uniform bound S_n n j ≤ 1000 / ε for j ≥ ε * n / 4 and n ≥ 40
  have hS_bound : ∀ n : ℕ, 40 ≤ n → ∀ j : ℕ, 1 ≤ j →
      S_n n j ≤ 600 / (2 * (j : ℝ) / (n : ℝ)) := by
    intro n hn j hj
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrpos : 0 < r_seq (n + 2) 10 := inv_pos.mpr (R_seq_pos (by omega) le_rfl)
    have hc := cauchy_formula_f (n + 1) j hj hrpos
    have hnorm := congrArg norm hc
    have hlhs : ‖((OMA.S_oeis_a346802.f (n + 1) j : ℂ) / ((j - 1).factorial : ℂ)) *
        (r_seq (n + 2) 10 : ℂ) ^ j‖ =
        ((OMA.S_oeis_a346802.f (n + 1) j : ℝ) / ((j - 1).factorial : ℝ)) *
          (r_seq (n + 2) 10) ^ j := by
      have hcast : ((OMA.S_oeis_a346802.f (n + 1) j : ℂ) / ((j - 1).factorial : ℂ)) *
          (r_seq (n + 2) 10 : ℂ) ^ j =
          ((((OMA.S_oeis_a346802.f (n + 1) j : ℝ) / ((j - 1).factorial : ℝ)) *
            (r_seq (n + 2) 10) ^ j : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    -- Substitute θ = 2 * t / n in the integral and bound by ∫ 600/(1+t^2) = 600 * π
    have hc_ne : (2 / (n : ℝ)) ≠ 0 := by positivity
    have hsub := intervalIntegral.integral_comp_mul_left (f := fun θ : ℝ =>
        ((r_seq (n + 2) 10 : ℂ) * Complex.exp ((θ : ℂ) * I) *
          deriv (F (n + 1)) ((r_seq (n + 2) 10 : ℂ) * Complex.exp ((θ : ℂ) * I))) *
          Complex.exp (-(j : ℂ) * (θ : ℂ) * I))
      (a := -Real.pi * (n : ℝ) / 2) (b := Real.pi * (n : ℝ) / 2) hc_ne
    rw [show (2 / (n : ℝ)) * (-Real.pi * (n : ℝ) / 2) = -Real.pi by field_simp [hn_pos.ne'],
        show (2 / (n : ℝ)) * (Real.pi * (n : ℝ) / 2) = Real.pi by field_simp [hn_pos.ne']] at hsub
    have hint_le :
        ‖∫ θ in (-Real.pi)..Real.pi,
          ((r_seq (n + 2) 10 : ℂ) * Complex.exp ((θ : ℂ) * I) *
            deriv (F (n + 1)) ((r_seq (n + 2) 10 : ℂ) * Complex.exp ((θ : ℂ) * I))) *
            Complex.exp (-(j : ℂ) * (θ : ℂ) * I)‖ ≤ 600 * Real.pi := by
      have heq_I :
          ∫ θ in (-Real.pi)..Real.pi,
            ((r_seq (n + 2) 10 : ℂ) * Complex.exp ((θ : ℂ) * I) *
              deriv (F (n + 1)) ((r_seq (n + 2) 10 : ℂ) * Complex.exp ((θ : ℂ) * I))) *
              Complex.exp (-(j : ℂ) * (θ : ℂ) * I) =
          ∫ t in (-Real.pi * (n : ℝ) / 2)..(Real.pi * (n : ℝ) / 2),
            ((2 / (n : ℝ) : ℂ) *
              ((r_seq (n + 2) 10 : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I) *
                deriv (F (n + 1))
                  ((r_seq (n + 2) 10 : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I)))) *
              Complex.exp (-(j : ℂ) * ((2 * t / (n : ℝ) : ℝ) : ℂ) * I) := by
        have h2 : (((2 / (n : ℝ))⁻¹ : ℝ) : ℂ) = ((n : ℝ) / 2 : ℂ) := by
          rw [inv_div]; push_cast; ring
        have h3 : (2 / (n : ℝ) : ℂ) * ((n : ℝ) / 2 : ℂ) = 1 := by
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]
        have hcongr :
            ∫ t in (-Real.pi * (n : ℝ) / 2)..(Real.pi * (n : ℝ) / 2),
              ((2 / (n : ℝ) : ℂ) *
                ((r_seq (n + 2) 10 : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I) *
                  deriv (F (n + 1))
                    ((r_seq (n + 2) 10 : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I)))) *
                Complex.exp (-(j : ℂ) * ((2 * t / (n : ℝ) : ℝ) : ℂ) * I) =
            (2 / (n : ℝ) : ℂ) *
              ∫ t in (-Real.pi * (n : ℝ) / 2)..(Real.pi * (n : ℝ) / 2),
                ((r_seq (n + 2) 10 : ℂ) * Complex.exp ((((2 / (n : ℝ)) * t : ℝ) : ℂ) * I) *
                  deriv (F (n + 1))
                    ((r_seq (n + 2) 10 : ℂ) * Complex.exp ((((2 / (n : ℝ)) * t : ℝ) : ℂ) * I))) *
                  Complex.exp (-(j : ℂ) * (((2 / (n : ℝ)) * t : ℝ) : ℂ) * I) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [show (2 / (n : ℝ)) * t = 2 * t / (n : ℝ) by ring]; ring
        symm
        rw [hcongr, hsub, Complex.real_smul, ← mul_assoc, h2, h3, one_mul]
      rw [heq_I]
      set B : ℝ := Real.pi * (n : ℝ) / 2
      have hB : 0 ≤ B := by positivity
      have hnegB : -Real.pi * (n : ℝ) / 2 = -B := by simp [B]; ring
      rw [hnegB]
      calc ‖∫ t in (-B)..B,
              ((2 / (n : ℝ) : ℂ) *
                ((r_seq (n + 2) 10 : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I) *
                  deriv (F (n + 1))
                    ((r_seq (n + 2) 10 : ℂ) * Complex.exp (((2 * t / (n : ℝ) : ℝ) : ℂ) * I)))) *
                Complex.exp (-(j : ℂ) * ((2 * t / (n : ℝ) : ℝ) : ℂ) * I)‖
          ≤ ∫ t in (-B)..B, 600 * (1 + t ^ 2)⁻¹ := by
            refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
              ((integrable_inv_one_add_sq.const_mul 600).intervalIntegrable)
            refine Filter.Eventually.of_forall fun t ht => ?_
            rw [norm_mul]
            have hexp1 : ‖Complex.exp (-(j : ℂ) * ((2 * t / (n : ℝ) : ℝ) : ℂ) * I)‖ = 1 := by
              have : -(j : ℂ) * ((2 * t / (n : ℝ) : ℝ) : ℂ) * I =
                  ((-(j : ℝ) * (2 * t / (n : ℝ)) : ℝ) : ℂ) * I := by push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [hexp1, mul_one, ← div_eq_mul_inv]
            exact global_integrand_bound n le_rfl (by omega)
              (by exact_mod_cast (by omega : 40 ≤ n)) t (abs_le.mpr ⟨ht.1.le, ht.2⟩)
        _ ≤ ∫ t : ℝ, 600 * (1 + t ^ 2)⁻¹ := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            exact MeasureTheory.setIntegral_le_integral (integrable_inv_one_add_sq.const_mul 600)
              (Filter.Eventually.of_forall fun t => by positivity)
        _ = 600 * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
    have hnorm_le : ((OMA.S_oeis_a346802.f (n + 1) j : ℝ) / ((j - 1).factorial : ℝ)) *
        (r_seq (n + 2) 10) ^ j ≤ 300 := by
      rw [hlhs, norm_mul, norm_div, norm_one] at hnorm
      have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
        have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h2pi] at hnorm
      calc ((OMA.S_oeis_a346802.f (n + 1) j : ℝ) / ((j - 1).factorial : ℝ)) *
            (r_seq (n + 2) 10) ^ j
          ≤ 1 / (2 * Real.pi) * (600 * Real.pi) := by rw [hnorm]; gcongr
        _ = 300 := by field_simp [Real.pi_pos.ne']; ring
    have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
      have : j.factorial = j * (j - 1).factorial := by
        cases j with | zero => omega | succ k => simp [Nat.factorial_succ]
      exact_mod_cast this
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hEq_S : S_n n j =
        (((OMA.S_oeis_a346802.f (n + 1) j : ℝ) / ((j - 1).factorial : ℝ)) *
          (r_seq (n + 2) 10) ^ j) / (2 * (j : ℝ) / (n : ℝ)) := by
      simp only [S_n, hfac]
      have hfac0 : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hj_pos.ne', hn_pos.ne', hfac0]
    rw [hEq_S]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  -- Step 2: For large n, ∫_{ε}^{x-ε} S_n(j_n y) * S_n(m_n - j_n y) dy ≤ 2 * S_n'(m_n)
  have hineq_n : ∀ᶠ n : ℕ in atTop,
      ∫ y in ε..(x - ε), S_n n (j_n n y) * S_n n (m_n n - j_n n y) ≤
        2 * (((n : ℝ) / 2) *
          ((OMA.S_oeis_a346802.f (n + 2) (m_n n) : ℝ) / ((m_n n).factorial : ℝ)) *
          (r_seq (n + 2) 10) ^ (m_n n)) := by
    filter_upwards [Filter.eventually_ge_atTop (max 40 (Nat.ceil (8 / ε) + 2))] with n hn
    have hn40 : 40 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_eps : 8 / ε ≤ (n : ℝ) := by
      have h1 := le_trans (le_max_right _ _) hn
      exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (8 / ε) ≤ n))
    have hεn : 8 ≤ ε * (n : ℝ) := by linarith [(div_le_iff₀ hε).mp hn_eps]
    have hcomb := f_conv_lower (n + 1) (m_n n)
    have hcomb_r :
        (2 / (n : ℝ)) * ∑ j ∈ Finset.Ico 1 (m_n n), S_n n j * S_n n (m_n n - j) ≤
        2 * (((n : ℝ) / 2) *
          ((OMA.S_oeis_a346802.f (n + 2) (m_n n) : ℝ) / ((m_n n).factorial : ℝ)) *
          (r_seq (n + 2) 10) ^ (m_n n)) := by
      have hsum_eq :
          (2 / (n : ℝ)) * ∑ j ∈ Finset.Ico 1 (m_n n), S_n n j * S_n n (m_n n - j) =
          (((n : ℝ) / 2) * ((r_seq (n + 2) 10) ^ (m_n n) / ((m_n n).factorial : ℝ))) *
            ((∑ j ∈ Finset.Ico 1 (m_n n),
              Nat.choose (m_n n) j * OMA.S_oeis_a346802.f (n + 1) j *
                OMA.S_oeis_a346802.f (n + 1) (m_n n - j) : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m_n n := le_of_lt (Finset.mem_Ico.mp hj).2
        have hch :
            ((Nat.choose (m_n n) j : ℕ) : ℝ) * (j.factorial : ℝ) * ((m_n n - j).factorial : ℝ) =
            ((m_n n).factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
        have hpow : (r_seq (n + 2) 10) ^ j * (r_seq (n + 2) 10) ^ (m_n n - j) =
            (r_seq (n + 2) 10) ^ (m_n n) := by
          rw [← pow_add, Nat.add_sub_cancel' hjm]
        have hf1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((m_n n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf3 : ((m_n n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        simp only [S_n, Nat.cast_mul]
        have hch_div : ((Nat.choose (m_n n) j : ℕ) : ℝ) / ((m_n n).factorial : ℝ) =
            1 / ((j.factorial : ℝ) * ((m_n n - j).factorial : ℝ)) := by
          rw [div_eq_div_iff hf3 (mul_ne_zero hf1 hf2)]; linarith [hch]
        calc (2 / (n : ℝ)) *
              (((n : ℝ) / 2 * (↑(OMA.S_oeis_a346802.f (n + 1) j) / ↑j.factorial) *
                  r_seq (n + 2) 10 ^ j) *
                ((n : ℝ) / 2 *
                    (↑(OMA.S_oeis_a346802.f (n + 1) (m_n n - j)) / ↑(m_n n - j).factorial) *
                  r_seq (n + 2) 10 ^ (m_n n - j)))
            = ((n : ℝ) / 2) * ((r_seq (n + 2) 10 ^ j * r_seq (n + 2) 10 ^ (m_n n - j)) *
                (1 / ((j.factorial : ℝ) * ((m_n n - j).factorial : ℝ)))) *
                (↑(OMA.S_oeis_a346802.f (n + 1) j) *
                  ↑(OMA.S_oeis_a346802.f (n + 1) (m_n n - j))) := by
              field_simp [hn_pos.ne', hf1, hf2]
          _ = ((n : ℝ) / 2 * (r_seq (n + 2) 10 ^ (m_n n) / ↑(m_n n).factorial)) *
                (↑((m_n n).choose j) * ↑(OMA.S_oeis_a346802.f (n + 1) j) *
                  ↑(OMA.S_oeis_a346802.f (n + 1) (m_n n - j))) := by
              rw [hpow, ← hch_div]; ring
      rw [hsum_eq]
      have hcomb_cast : ((∑ j ∈ Finset.Ico 1 (m_n n),
          Nat.choose (m_n n) j * OMA.S_oeis_a346802.f (n + 1) j *
            OMA.S_oeis_a346802.f (n + 1) (m_n n - j) : ℕ) : ℝ) ≤
          2 * (OMA.S_oeis_a346802.f (n + 2) (m_n n) : ℝ) := by exact_mod_cast hcomb
      have hrpos : 0 < r_seq (n + 2) 10 := inv_pos.mpr (R_seq_pos (by omega) le_rfl)
      calc ((n : ℝ) / 2 * (r_seq (n + 2) 10 ^ (m_n n) / ↑(m_n n).factorial)) *
            ((∑ j ∈ Finset.Ico 1 (m_n n),
              Nat.choose (m_n n) j * OMA.S_oeis_a346802.f (n + 1) j *
                OMA.S_oeis_a346802.f (n + 1) (m_n n - j) : ℕ) : ℝ)
          ≤ ((n : ℝ) / 2 * (r_seq (n + 2) 10 ^ (m_n n) / ↑(m_n n).factorial)) *
              (2 * (OMA.S_oeis_a346802.f (n + 2) (m_n n) : ℝ)) := by gcongr
        _ = 2 * (((n : ℝ) / 2) *
              ((OMA.S_oeis_a346802.f (n + 2) (m_n n) : ℝ) / ((m_n n).factorial : ℝ)) *
              (r_seq (n + 2) 10) ^ (m_n n)) := by ring
    refine le_trans ?_ hcomb_r
    -- Compare the integral over [ε, x - ε] with the sum of integrals over [2j/n, 2(j+1)/n)
    have hsub_cov : Set.Ioc ε (x - ε) ⊆
        ⋃ j ∈ Finset.Ico 1 (m_n n),
          Set.Ico (2 * (j : ℝ) / (n : ℝ)) (2 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      intro y hy
      rw [Set.mem_iUnion₂]
      refine ⟨j_n n y, ?_, ?_⟩
      · rw [Finset.mem_Ico]
        have hy1 : 1 ≤ j_n n y := by
          refine Nat.le_floor ?_
          have : ε * (n : ℝ) / 2 ≤ y * (n : ℝ) / 2 := by nlinarith [hy.1]
          linarith
        have hy2 : j_n n y < m_n n := by
          have hy_nn : 0 ≤ y := le_of_lt (lt_trans hε hy.1)
          have h1 : ((j_n n y : ℕ) : ℝ) ≤ y * (n : ℝ) / 2 :=
            Nat.floor_le (by positivity)
          have h2 : x * (n : ℝ) / 2 - 1 < ((m_n n : ℕ) : ℝ) := by
            linarith [Nat.lt_floor_add_one (x * (n : ℝ) / 2)]
          have h3 : ((j_n n y : ℕ) : ℝ) < ((m_n n : ℕ) : ℝ) := by nlinarith [hy.2]
          exact_mod_cast h3
        exact ⟨hy1, hy2⟩
      · rw [Set.mem_Ico]
        have hy_nn : 0 ≤ y * (n : ℝ) / 2 := by
          have : 0 ≤ y := le_of_lt (lt_trans hε hy.1); positivity
        constructor
        · rw [div_le_iff₀ hn_pos]
          have := Nat.floor_le hy_nn; linarith
        · rw [lt_div_iff₀ hn_pos]
          have := Nat.lt_floor_add_one (y * (n : ℝ) / 2)
          push_cast; linarith
    have hS_nn : ∀ y : ℝ, 0 ≤ S_n n (j_n n y) * S_n n (m_n n - j_n n y) := fun y => by
      have hrpos : 0 < r_seq (n + 2) 10 := inv_pos.mpr (R_seq_pos (by omega) le_rfl)
      unfold S_n; positivity
    -- Bound by the sum over Finset.Ico 1 (m_n n) of indicator functions
    have hpt_le : ∀ y ∈ Set.Ioc ε (x - ε),
        S_n n (j_n n y) * S_n n (m_n n - j_n n y) ≤
          ∑ j ∈ Finset.Ico 1 (m_n n),
            Set.indicator (Set.Ico (2 * (j : ℝ) / (n : ℝ)) (2 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)))
              (fun _ => S_n n j * S_n n (m_n n - j)) y := by
      intro y hy
      obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp (hsub_cov hy)
      have hj_eq : j_n n y = j := by
        rw [Set.mem_Ico] at hyj
        have h1 : (j : ℝ) ≤ y * (n : ℝ) / 2 := by
          have := (div_le_iff₀ hn_pos).mp hyj.1; linarith
        have h2 : y * (n : ℝ) / 2 < ((j + 1 : ℕ) : ℝ) := by
          have := (lt_div_iff₀ hn_pos).mp hyj.2; push_cast at this ⊢; linarith
        have hy_nn : 0 ≤ y := le_of_lt (lt_trans hε hy.1)
        exact Nat.floor_eq_iff (by positivity) |>.mpr ⟨h1, by push_cast at h2; linarith⟩
      rw [hj_eq]
      have hsingle := Finset.single_le_sum
        (f := fun k : ℕ =>
          Set.indicator (Set.Ico (2 * (k : ℝ) / (n : ℝ)) (2 * ((k + 1 : ℕ) : ℝ) / (n : ℝ)))
          (fun _ => S_n n k * S_n n (m_n n - k)) y)
        (fun k _ => Set.indicator_nonneg (fun _ _ => by
          have hrpos : 0 < r_seq (n + 2) 10 := inv_pos.mpr (R_seq_pos (by omega) le_rfl)
          unfold S_n; positivity) y) hj
      rw [Set.indicator_of_mem hyj] at hsingle
      exact hsingle
    have hmeas_lhs : Measurable (fun y : ℝ => S_n n (j_n n y) * S_n n (m_n n - j_n n y)) := by
      have hj_meas : Measurable (j_n n) :=
        Nat.measurable_floor.comp ((measurable_id.mul measurable_const).div measurable_const)
      exact ((measurable_of_countable (S_n n)).comp hj_meas).mul
        ((measurable_of_countable (fun k => S_n n (m_n n - k))).comp hj_meas)
    have hint_rhs : IntegrableOn (fun y : ℝ => ∑ j ∈ Finset.Ico 1 (m_n n),
        Set.indicator (Set.Ico (2 * (j : ℝ) / (n : ℝ)) (2 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)))
          (fun _ => S_n n j * S_n n (m_n n - j)) y) (Set.Ioc ε (x - ε)) := by
      refine (integrable_finsetSum _ fun j _ => ?_).mono_measure Measure.restrict_le_self
      exact (integrableOn_const
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        measurableSet_Ico
    have hint_lhs : IntegrableOn (fun y : ℝ => S_n n (j_n n y) * S_n n (m_n n - j_n n y))
        (Set.Ioc ε (x - ε)) :=
      hint_rhs.mono' hmeas_lhs.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Filter.Eventually.of_forall fun y hy => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn y)]; exact hpt_le y hy))
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc ∫ y in Set.Ioc ε (x - ε), S_n n (j_n n y) * S_n n (m_n n - j_n n y)
        ≤ ∫ y in Set.Ioc ε (x - ε), ∑ j ∈ Finset.Ico 1 (m_n n),
            Set.indicator (Set.Ico (2 * (j : ℝ) / (n : ℝ)) (2 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)))
              (fun _ => S_n n j * S_n n (m_n n - j)) y := by
          refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt_le
      _ ≤ ∫ y : ℝ, ∑ j ∈ Finset.Ico 1 (m_n n),
            Set.indicator (Set.Ico (2 * (j : ℝ) / (n : ℝ)) (2 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)))
              (fun _ => S_n n j * S_n n (m_n n - j)) y := by
          refine MeasureTheory.setIntegral_le_integral ?_ ?_
          · refine integrable_finsetSum _ fun j _ => ?_
            exact (integrableOn_const
                (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator
              measurableSet_Ico
          · refine Filter.Eventually.of_forall fun y => Finset.sum_nonneg fun j _ => ?_
            exact Set.indicator_nonneg (fun _ _ => by
              have hrpos : 0 < r_seq (n + 2) 10 := inv_pos.mpr (R_seq_pos (by omega) le_rfl)
              unfold S_n; positivity) y
      _ = ∑ j ∈ Finset.Ico 1 (m_n n),
            ∫ y : ℝ,
              Set.indicator (Set.Ico (2 * (j : ℝ) / (n : ℝ)) (2 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)))
              (fun _ => S_n n j * S_n n (m_n n - j)) y := by
          refine integral_finsetSum _ fun j _ => ?_
          exact (integrableOn_const
              (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator
            measurableSet_Ico
      _ = (2 / (n : ℝ)) * ∑ j ∈ Finset.Ico 1 (m_n n), S_n n j * S_n n (m_n n - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_indicator_const _ measurableSet_Ico, Measure.real_def, Real.volume_Ico,
            ENNReal.toReal_ofReal
              (by
                push_cast; rw [sub_nonneg]
                exact div_le_div_of_nonneg_right (by linarith) hn_pos.le),
            smul_eq_mul]
          have hlen : 2 * ((j + 1 : ℕ) : ℝ) / (n : ℝ) - 2 * (j : ℝ) / (n : ℝ) = 2 / (n : ℝ) := by
            push_cast; field_simp [hn_pos.ne']; ring
          rw [hlen]
  -- Step 3: Pass to the limit n → ∞ on both sides!
  have hlhs_lim :
      Tendsto (fun n : ℕ => ∫ y in ε..(x - ε), S_n n (j_n n y) * S_n n (m_n n - j_n n y))
        atTop (𝓝 (Real.exp (-10 * x) * ∫ y in ε..(x - ε), phi y * phi (x - y))) := by
    have hN0 : ∃ N0 : ℕ, 40 ≤ N0 ∧ 8 / ε ≤ (N0 : ℝ) :=
      ⟨max 40 (Nat.ceil (8 / ε) + 1), le_max_left _ _,
        (Nat.le_ceil _).trans
          (by exact_mod_cast (by omega : Nat.ceil (8 / ε) ≤ max 40 (Nat.ceil (8 / ε) + 1)))⟩
    obtain ⟨N0, hN0_40, hN0_eps⟩ := hN0
    have hDCT :
        Tendsto (fun k : ℕ =>
          ∫ y in Set.Ioc ε (x - ε), S_n (k + N0) (j_n (k + N0) y) *
            S_n (k + N0) (m_n (k + N0) - j_n (k + N0) y))
        atTop
        (𝓝 (∫ y in Set.Ioc ε (x - ε), Real.exp (-10 * x) * (phi y * phi (x - y)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1200 / ε) ^ 2) ?_ ?_ ?_ ?_
      · intro k
        have hj_meas : Measurable (j_n (k + N0)) :=
          Nat.measurable_floor.comp ((measurable_id.mul measurable_const).div measurable_const)
        exact (((measurable_of_countable (S_n (k + N0))).comp hj_meas).mul
          ((measurable_of_countable (fun j =>
            S_n (k + N0) (m_n (k + N0) - j))).comp hj_meas)).aestronglyMeasurable
      · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      · intro k
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun y hy => ?_)
        set n : ℕ := k + N0
        have hn40 : 40 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hN0_le : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N0 ≤ n)
        have hεn : 8 ≤ ε * (n : ℝ) := by linarith [(div_le_iff₀ hε).mp (hN0_eps.trans hN0_le)]
        have hj_ge : ε / 2 ≤ 2 * ((j_n n y : ℕ) : ℝ) / (n : ℝ) := by
          have h1 := Nat.lt_floor_add_one (y * (n : ℝ) / 2)
          rw [le_div_iff₀ hn_pos]; nlinarith [hy.1]
        have hmj_ge : ε / 2 ≤ 2 * (((m_n n - j_n n y : ℕ) : ℝ)) / (n : ℝ) := by
          have h1 : ((j_n n y : ℕ) : ℝ) ≤ y * (n : ℝ) / 2 :=
            Nat.floor_le (by have : 0 ≤ y := le_of_lt (lt_trans hε hy.1); positivity)
          have h2 := Nat.lt_floor_add_one (x * (n : ℝ) / 2)
          have hlt : j_n n y < m_n n := by
            have : ((j_n n y : ℕ) : ℝ) < ((m_n n : ℕ) : ℝ) := by nlinarith [hy.2]
            exact_mod_cast this
          rw [Nat.cast_sub hlt.le, le_div_iff₀ hn_pos]; nlinarith [hy.2]
        have hj1 : 1 ≤ j_n n y := by
          have : (0 : ℝ) < ((j_n n y : ℕ) : ℝ) := by
            have := (le_div_iff₀ hn_pos).mp hj_ge; nlinarith
          exact_mod_cast this
        have hmj1 : 1 ≤ m_n n - j_n n y := by
          have : (0 : ℝ) < ((m_n n - j_n n y : ℕ) : ℝ) := by
            have := (le_div_iff₀ hn_pos).mp hmj_ge; nlinarith
          exact_mod_cast this
        have hS1 : S_n n (j_n n y) ≤ 1200 / ε :=
          (hS_bound n hn40 _ hj1).trans (by
            calc 600 / (2 * ((j_n n y : ℕ) : ℝ) / (n : ℝ)) ≤ 600 / (ε / 2) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hj_ge
              _ = 1200 / ε := by ring)
        have hS2 : S_n n (m_n n - j_n n y) ≤ 1200 / ε :=
          (hS_bound n hn40 _ hmj1).trans (by
            calc 600 / (2 * ((m_n n - j_n n y : ℕ) : ℝ) / (n : ℝ)) ≤ 600 / (ε / 2) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hmj_ge
              _ = 1200 / ε := by ring)
        have hrpos : 0 < r_seq (n + 2) 10 := inv_pos.mpr (R_seq_pos (by omega) le_rfl)
        have hnn1 : 0 ≤ S_n n (j_n n y) := by unfold S_n; positivity
        have hnn2 : 0 ≤ S_n n (m_n n - j_n n y) := by unfold S_n; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 hnn2), sq]
        exact mul_le_mul hS1 hS2 hnn2 (by positivity)
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun y hy => ?_)
        have hy_pos : 0 < y := lt_trans hε hy.1
        have hxy_pos : 0 < x - y := by linarith [hy.2]
        have h1 := (tendsto_scaled_f (τ := 10) le_rfl hy_pos (fun n => j_n n y)
          (tendsto_floor_ratio y hy_pos)).comp (Filter.tendsto_add_atTop_nat N0)
        have hmj_rat : Tendsto (fun n : ℕ => 2 * ((m_n n - j_n n y : ℕ) : ℝ) / (n : ℝ))
            atTop (𝓝 (x - y)) := by
          have hsub := (tendsto_floor_ratio x hx).sub (tendsto_floor_ratio y hy_pos)
          refine hsub.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop N0] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hN0_le : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hεn : 8 ≤ ε * (n : ℝ) := by linarith [(div_le_iff₀ hε).mp (hN0_eps.trans hN0_le)]
          have hlt : j_n n y ≤ m_n n := by
            have h1' : ((j_n n y : ℕ) : ℝ) ≤ y * (n : ℝ) / 2 := Nat.floor_le (by positivity)
            have h2' := Nat.lt_floor_add_one (x * (n : ℝ) / 2)
            have : ((j_n n y : ℕ) : ℝ) < ((m_n n : ℕ) : ℝ) := by nlinarith [hy.2]
            exact_mod_cast this.le
          rw [Nat.cast_sub hlt]; ring
        have h2 := (tendsto_scaled_f (τ := 10) le_rfl hxy_pos (fun n => m_n n - j_n n y)
          hmj_rat).comp (Filter.tendsto_add_atTop_nat N0)
        have hprod := h1.mul h2
        simp only [Complex.ofReal_ofNat] at hprod
        have hlim_eq :
            ((1 / (2 * Real.pi * y)) *
              (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
                Complex.exp (-((y * t : ℝ) : ℂ) * I)).re) *
            ((1 / (2 * Real.pi * (x - y))) *
              (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
                Complex.exp (-(((x - y) * t : ℝ) : ℂ) * I)).re) =
            Real.exp (-10 * x) * (phi y * phi (x - y)) := by
          unfold phi
          have hexp : Real.exp (-10 * x) * (Real.exp (10 * y) * Real.exp (10 * (x - y))) = 1 := by
            rw [← Real.exp_add, ← Real.exp_add, show -10 * x + (10 * y + 10 * (x - y)) = 0 by ring,
              Real.exp_zero]
          set Iy : ℝ := (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
            Complex.exp (-((y * t : ℝ) : ℂ) * I)).re
          set Ixy : ℝ := (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
            Complex.exp (-(((x - y) * t : ℝ) : ℂ) * I)).re
          calc (1 / (2 * Real.pi * y) * Iy) * (1 / (2 * Real.pi * (x - y)) * Ixy)
              = (Real.exp (-10 * x) * (Real.exp (10 * y) * Real.exp (10 * (x - y)))) *
                  ((1 / (2 * Real.pi * y) * Iy) * (1 / (2 * Real.pi * (x - y)) * Ixy)) := by
                rw [hexp, one_mul]
            _ = Real.exp (-10 * x) *
                  ((Real.exp (10 * y) / (2 * Real.pi * y) * Iy) *
                    (Real.exp (10 * (x - y)) / (2 * Real.pi * (x - y)) * Ixy)) := by ring
        rw [hlim_eq] at hprod
        exact hprod
    have hshift := (Filter.tendsto_add_atTop_iff_nat
      (f := fun n =>
        ∫ y in Set.Ioc ε (x - ε), S_n n (j_n n y) * S_n n (m_n n - j_n n y)) N0).mp hDCT
    simp_rw [intervalIntegral.integral_of_le (by linarith : ε ≤ x - ε)]
    simpa [integral_const_mul] using hshift
  -- RHS limit: shift index n → n + 1 so f (n + 2) (m_n n) = f ((n + 1) + 1) (m_n n)!
  have hrhs_lim :
      Tendsto (fun n : ℕ =>
        2 * (((n : ℝ) / 2) *
          ((OMA.S_oeis_a346802.f (n + 2) (m_n n) : ℝ) / ((m_n n).factorial : ℝ)) *
          (r_seq (n + 2) 10) ^ (m_n n)))
      atTop (𝓝 (Real.exp (-10 * x) * (2 * Real.exp (x / 2) * phi x))) := by
    -- Express r_seq (n + 2) 10 in terms of r_seq ((n + 1) + 2) 10.5!
    -- Wait: R_seq (n + 2) 10 = (n+2)/2 - (1/6)log((n+2)/2) + 10
    --       R_seq (n + 3) 9.5 = (n+3)/2 - (1/6)log((n+3)/2) + 9.5 = R_seq (n+2) 10 + O(1/n)!
    -- Actually use τ = 10.5 for (n+2) vs τ = 10 for (n+3):
    -- (r_seq (n+2) 10 / r_seq (n+3) 10)^{m_n} → exp(x/2)
    set m' : ℕ → ℕ := fun k => m_n (k - 1)
    have hm'_rat : Tendsto (fun k : ℕ => 2 * (m' k : ℝ) / (k : ℝ)) atTop (𝓝 x) := by
      have h1 := tendsto_floor_ratio x hx
      have h2 : Tendsto (fun k : ℕ => ((k - 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
        have hrew : (fun k : ℕ => ((k - 1 : ℕ) : ℝ) / (k : ℝ)) =ᶠ[atTop]
            (fun k : ℕ => 1 - 1 / (k : ℝ)) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with k hk
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Nat.cast_sub hk, Nat.cast_one]; field_simp [hk0]
        have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
        simpa using hl.congr' hrew.symm
      have hcomp := ((h1.comp (Filter.tendsto_sub_atTop_nat 1)).mul h2)
      rw [mul_one] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Function.comp_def, m', m_n]; field_simp [hk1]
    have hbase := (tendsto_scaled_f (τ := 10) le_rfl hx m' hm'_rat).comp
      (Filter.tendsto_add_atTop_nat 1)
    -- Ratio (r_seq (n+2) 10 / r_seq (n+3) 10) ^ (m_n n) → exp(x / 2)
    have hrat_shift :
        Tendsto (fun n : ℕ => (r_seq (n + 2) 10 / r_seq (n + 3) 10) ^ (m_n n))
          atTop (𝓝 (Real.exp (x / 2))) := by
      -- R_seq (n+3) 10 - R_seq (n+2) 10 = 1/2 - (1/6)*log(1 + 1/(n+2)) → 1/2
      have hdiff :
          Tendsto (fun n : ℕ => R_seq (n + 3) 10 - R_seq (n + 2) 10) atTop (𝓝 (1 / 2)) := by
        have h0 : Tendsto (fun n : ℕ => 1 + 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 2)
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h1
        have hlog0 : Tendsto (fun n : ℕ => Real.log (1 + 1 / ((n + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
          simpa [Function.comp_def, Real.log_one] using
            (Real.continuousAt_log one_ne_zero).tendsto.comp h0
        have hl := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hlog0.const_mul (1 / 6 : ℝ))
        rw [mul_zero, sub_zero] at hl
        refine hl.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        unfold R_seq
        have hlog_sub : Real.log (((n + 3 : ℕ) : ℝ) / 2) - Real.log (((n + 2 : ℕ) : ℝ) / 2) =
            Real.log (1 + 1 / ((n + 2 : ℕ) : ℝ)) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          congr 1
          have h1 : ((n + 3 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [h1]; field_simp
        have hsub : ((n + 3 : ℕ) : ℝ) / 2 - ((n + 2 : ℕ) : ℝ) / 2 = 1 / 2 := by push_cast; ring
        linarith
      have hR_atTop : Tendsto (fun n : ℕ => R_seq (n + 2) 10) atTop atTop := by
        refine Filter.tendsto_atTop_mono' atTop ?_
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 9 / 20))
        filter_upwards [Filter.eventually_ge_atTop 20] with n hn
        have h1 := R_seq_ge_half (by omega : 20 ≤ n + 2) (τ := 10) le_rfl
        have : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by simp
        linarith
      have hR_div : Tendsto (fun n : ℕ => R_seq (n + 2) 10 / ((n : ℝ) / 2)) atTop (𝓝 1) := by
        have hlog_div : Tendsto (fun n : ℕ => Real.log (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
            simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          have h2 : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ) / 2)) atTop atTop := by
            refine Filter.Tendsto.atTop_div_const (by norm_num) ?_
            simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
          have h4 : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
            have hrew : (fun n : ℕ => (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ)) =ᶠ[atTop]
                (fun n : ℕ => 1 / 2 + 1 / (n : ℝ)) := by
              filter_upwards [Filter.eventually_ge_atTop 1] with n hn
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              push_cast; field_simp [hn0]
            simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add
              tendsto_one_div_atTop_nhds_zero_nat).congr' hrew.symm
          have hprod := (h1.comp h2).mul h4
          rw [zero_mul] at hprod
          refine hprod.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hne : (((n + 2 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
          dsimp only [Function.comp_apply]
          field_simp [hne]
        have hrew : (fun n : ℕ => R_seq (n + 2) 10 / ((n : ℝ) / 2)) =ᶠ[atTop]
            (fun n : ℕ => 1 + 22 * (1 / (n : ℝ)) -
              (1 / 3 : ℝ) * (Real.log (((n + 2 : ℕ) : ℝ) / 2) / (n : ℝ))) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          unfold R_seq; push_cast; field_simp [hn0]; ring
        have hl := ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_atTop_nhds_zero_nat.const_mul 22)).sub
          (hlog_div.const_mul (1 / 3 : ℝ))
        simpa using hl.congr' hrew.symm
      have hm_div_R : Tendsto (fun n : ℕ => (m_n n : ℝ) / R_seq (n + 2) 10) atTop (𝓝 x) := by
        have hq := (tendsto_floor_ratio x hx).div hR_div one_ne_zero
        rw [div_one] at hq
        refine hq.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 20] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hR0 : R_seq (n + 2) 10 ≠ 0 := (R_seq_pos (by omega) le_rfl).ne'
        simp only [Pi.div_apply, m_n]
        field_simp [hn0, hR0]
      have hu_zero : Tendsto (fun n : ℕ => (R_seq (n + 3) 10 - R_seq (n + 2) 10) / R_seq (n + 2) 10)
          atTop (𝓝 0) := hdiff.div_atTop hR_atTop
      have hlog_slope : Tendsto (fun u : ℝ => if u = 0 then (1 : ℝ) else Real.log (1 + u) / u)
          (𝓝 0) (𝓝 1) := by
        have hd : HasDerivAt (fun u : ℝ => Real.log (1 + u)) 1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
        have hsl : Tendsto (fun u : ℝ => Real.log (1 + u) / u) (𝓝[≠] 0) (𝓝 1) := by
          simpa [div_eq_inv_mul, sub_zero, Real.log_one] using hd.tendsto_slope_zero
        rw [Metric.tendsto_nhds]
        intro ε hε
        have h1 := Metric.tendsto_nhds.mp hsl ε hε
        rw [eventually_nhdsWithin_iff] at h1
        filter_upwards [h1] with u hu
        by_cases hu0 : u = 0
        · subst hu0; simpa using hε
        · simpa [hu0] using hu hu0
      have hlog_lim : Tendsto (fun n : ℕ =>
          (m_n n : ℝ) * Real.log (1 + (R_seq (n + 3) 10 - R_seq (n + 2) 10) / R_seq (n + 2) 10))
          atTop (𝓝 (x / 2)) := by
        have hprod := (hm_div_R.mul hdiff).mul (hlog_slope.comp hu_zero)
        rw [mul_one, show x * (1 / 2) = x / 2 by ring] at hprod
        refine hprod.congr' ?_
        have hpos_d : ∀ᶠ n : ℕ in atTop, 0 < R_seq (n + 3) 10 - R_seq (n + 2) 10 :=
          hdiff.eventually (Ioi_mem_nhds (by norm_num))
        filter_upwards [hpos_d, Filter.eventually_ge_atTop 20] with n hdp hn
        have hR0 : R_seq (n + 2) 10 ≠ 0 := (R_seq_pos (by omega) le_rfl).ne'
        have hu0 : (R_seq (n + 3) 10 - R_seq (n + 2) 10) / R_seq (n + 2) 10 ≠ 0 :=
          div_ne_zero hdp.ne' hR0
        simp only [Function.comp_def, if_neg hu0]
        field_simp [hR0, hdp.ne']
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
      refine hexp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 20] with n hn
      have hR2 : 0 < R_seq (n + 2) 10 := R_seq_pos (by omega) le_rfl
      have hR3 : 0 < R_seq (n + 3) 10 := R_seq_pos (by omega) le_rfl
      have hrat : r_seq (n + 2) 10 / r_seq (n + 3) 10 =
          1 + (R_seq (n + 3) 10 - R_seq (n + 2) 10) / R_seq (n + 2) 10 := by
        unfold r_seq; field_simp [hR2.ne', hR3.ne']; ring
      have hpos1 : 0 < 1 + (R_seq (n + 3) 10 - R_seq (n + 2) 10) / R_seq (n + 2) 10 := by
        rw [← hrat]; unfold r_seq; positivity
      simp only [Function.comp_def]
      rw [hrat, ← Real.rpow_natCast, Real.rpow_def_of_pos hpos1, mul_comm]
    have hn_rat : Tendsto (fun n : ℕ => (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hrew : (fun n : ℕ => (n : ℝ) / ((n + 1 : ℕ) : ℝ)) =ᶠ[atTop]
          (fun n : ℕ => 1 - 1 / ((n + 1 : ℕ) : ℝ)) := by
        filter_upwards with n
        have h0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [h0]; ring
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      simpa using hl.congr' hrew.symm
    have hcomb := ((hbase.mul hrat_shift).mul hn_rat).const_mul (2 : ℝ)
    simp only [Complex.ofReal_ofNat] at hcomb
    have hlim_eq :
        2 * (((1 / (2 * Real.pi * x)) *
          (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
            Complex.exp (-((x * t : ℝ) : ℂ) * I)).re) * Real.exp (x / 2) * 1) =
        Real.exp (-10 * x) * (2 * Real.exp (x / 2) * phi x) := by
      unfold phi
      have hexp : Real.exp (-10 * x) * Real.exp (10 * x) = 1 := by
        rw [← Real.exp_add, show -10 * x + 10 * x = 0 by ring, Real.exp_zero]
      set Ix : ℝ := (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
        Complex.exp (-((x * t : ℝ) : ℂ) * I)).re
      calc 2 * (1 / (2 * Real.pi * x) * Ix * Real.exp (x / 2) * 1)
          = (Real.exp (-10 * x) * Real.exp (10 * x)) *
              (2 * (1 / (2 * Real.pi * x) * Ix * Real.exp (x / 2) * 1)) := by
            rw [hexp, one_mul]
        _ = Real.exp (-10 * x) *
              (2 * Real.exp (x / 2) * (Real.exp (10 * x) / (2 * Real.pi * x) * Ix)) := by
            ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 20] with n hn
    have hr3 : r_seq (n + 3) 10 ≠ 0 := (inv_pos.mpr (R_seq_pos (by omega) le_rfl)).ne'
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_def, m', Nat.add_sub_cancel, div_pow]
    field_simp [hr3, hn1]
  have hle_lim := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hineq_n
  exact le_of_mul_le_mul_left hle_lim (Real.exp_pos (-10 * x))

lemma phi_pos_all {x : ℝ} (hx : 0 < x) : 0 < phi x := by
  obtain ⟨δ, hδ, hsmall⟩ := phi_pos_small
  have hdouble : ∀ r : ℝ, 0 < r → (∀ y ∈ Set.Ioo 0 r, 0 < phi y) →
      ∀ y ∈ Set.Ioo 0 (2 * r), 0 < phi y := by
    intro r hr hpos y hy
    by_cases hyr : y < r
    · exact hpos y ⟨hy.1, hyr⟩
    · push Not at hyr
      set ε : ℝ := y - r + (2 * r - y) / 4
      have hε_pos : 0 < ε := by simp only [ε]; linarith [hy.2]
      have hε_lt : ε < y / 2 := by simp only [ε]; linarith [hy.2]
      have hineq := phi_conv_ineq hε_pos hε_lt
      have hint_pos : 0 < ∫ z in ε..(y - ε), phi z * phi (y - z) := by
        have hcont : ContinuousOn (fun z => phi z * phi (y - z)) (Set.Icc ε (y - ε)) := by
          refine ContinuousOn.mul ?_ ?_
          · exact continuousOn_phi.mono fun z hz => lt_of_lt_of_le hε_pos hz.1
          · exact continuousOn_phi.comp (continuous_const.sub continuous_id).continuousOn
              fun z hz => by show 0 < y - z; linarith [hz.2]
        have hpos_on : ∀ z ∈ Set.Icc ε (y - ε), 0 < phi z * phi (y - z) := by
          intro z hz
          have hz_in : z ∈ Set.Ioo 0 r :=
            ⟨by linarith [hz.1], by simp only [ε] at hz; linarith [hz.2, hy.2]⟩
          have hyz_in : y - z ∈ Set.Ioo 0 r :=
            ⟨by linarith [hz.2], by simp only [ε] at hz; linarith [hz.1, hy.2]⟩
          exact mul_pos (hpos z hz_in) (hpos (y - z) hyz_in)
        have hmin_exists := isCompact_Icc.exists_isMinOn
          (Set.nonempty_Icc.mpr (by linarith : ε ≤ y - ε)) hcont
        obtain ⟨z0, hz0_mem, hz0_min⟩ := hmin_exists
        have hc_pos : 0 < phi z0 * phi (y - z0) := hpos_on z0 hz0_mem
        calc 0 < ((y - ε) - ε) * (phi z0 * phi (y - z0)) := mul_pos (by linarith) hc_pos
          _ = ∫ _z in ε..(y - ε), phi z0 * phi (y - z0) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ z in ε..(y - ε), phi z * phi (y - z) := by
              refine intervalIntegral.integral_mono_on (by linarith)
                intervalIntegrable_const (hcont.intervalIntegrable_of_Icc (by linarith))
                fun z hz => hz0_min hz
      have : 0 < 2 * Real.exp (y / 2) * phi y := lt_of_lt_of_le hint_pos hineq
      exact pos_of_mul_pos_right this (by positivity)
  have hpow : ∀ k : ℕ, ∀ y ∈ Set.Ioo 0 ((2 : ℝ) ^ k * δ), 0 < phi y := by
    intro k
    induction k with
    | zero => simpa using hsmall
    | succ k ih =>
      have := hdouble ((2 : ℝ) ^ k * δ) (by positivity) ih
      simpa [pow_succ, mul_assoc, mul_comm (2 : ℝ)] using this
  obtain ⟨k, hk⟩ : ∃ k : ℕ, x < (2 : ℝ) ^ k * δ := by
    obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
    refine ⟨k, ?_⟩
    have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : x < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
    nlinarith
  exact hpow k x ⟨hx, hk⟩

/-! ### Stirling assembly and main theorem -/

lemma tendsto_R_pow_asymp :
    Tendsto (fun n : ℕ =>
      (R_seq (n + 2) 10 / ((n : ℝ) / 2)) ^ n * ((n : ℝ) ^ (1 / 3 : ℝ)))
      atTop (𝓝 (Real.exp 22 * (2 : ℝ) ^ (1 / 3 : ℝ))) := by
  -- log((R_seq(n+2,10)/(n/2))^n * n^(1/3)) → 22 + (1/3)*log 2
  -- → 22 + (1/3)*log 2!
  have hlog_lim :
      Tendsto (fun n : ℕ =>
        (n : ℝ) * Real.log (R_seq (n + 2) 10 / ((n : ℝ) / 2)) + (1 / 3 : ℝ) * Real.log (n : ℝ))
      atTop (𝓝 (22 + (1 / 3 : ℝ) * Real.log 2)) := by
    set u : ℕ → ℝ := fun n => (22 - (1 / 3 : ℝ) * Real.log (((n + 2 : ℕ) : ℝ) / 2)) / (n : ℝ)
    have hrew_R : ∀ n : ℕ, 1 ≤ n → R_seq (n + 2) 10 / ((n : ℝ) / 2) = 1 + u n := by
      intro n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [u, R_seq]; push_cast; field_simp [hn0]; ring
    have hlog_err : Tendsto (fun n : ℕ => (n : ℝ) * (Real.log (1 + u n) - u n)) atTop (𝓝 0) := by
      have hu_bound : ∀ᶠ n : ℕ in atTop, |u n| ≤ (22 + Real.log (n : ℝ)) / (n : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 20] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlog0 : 0 ≤ Real.log (((n + 2 : ℕ) : ℝ) / 2) :=
          Real.log_nonneg (by
            have : (20 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 ≤ n + 2)
            linarith)
        have hlog_le : Real.log (((n + 2 : ℕ) : ℝ) / 2) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by positivity)
            (by push_cast; linarith [show (20 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
        simp only [u, abs_div, abs_of_pos hn_pos]
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        rw [abs_le]; constructor <;> linarith
      have hu_half : ∀ᶠ n : ℕ in atTop, |u n| ≤ 1 / 2 := by
        have hzero : Tendsto (fun n : ℕ => (22 + Real.log (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
            simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
            h1.comp tendsto_natCast_atTop_atTop
          have h3 : Tendsto (fun n : ℕ => (22 : ℝ) * (1 / (n : ℝ))) atTop (𝓝 0) := by
            simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (22 : ℝ)
          have hsum := h3.add h2
          rw [add_zero] at hsum
          exact hsum.congr fun n => by ring
        filter_upwards [hu_bound, hzero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
          with n hb hz
        exact hb.trans hz.le
      have hsq_zero : Tendsto (fun n : ℕ => (n : ℝ) * ((22 + Real.log (n : ℝ)) / (n : ℝ)) ^ 2)
          atTop (𝓝 0) := by
        have hsqrt :
            Tendsto (fun n : ℕ => (22 + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
          have hlog_u : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
            simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
            have hcomp := (hlog_u.comp (Real.tendsto_sqrt_atTop.comp
              (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul (2 : ℝ)
            rw [mul_zero] at hcomp
            refine hcomp.congr' ?_
            filter_upwards [Filter.eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hsq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
              rw [← Real.sq_sqrt hn_pos.le, Real.log_pow]; norm_num
            dsimp only [Function.comp_apply]
            rw [hsq]; ring
          have h3 : Tendsto (fun n : ℕ => (22 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
          simpa [add_div] using h3.add h2
        have hsq := hsqrt.pow 2
        rw [zero_pow (by norm_num)] at hsq
        refine hsq.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        rw [div_pow, div_pow, Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne']
      refine squeeze_zero_norm' ?_ hsq_zero
      filter_upwards [hu_bound, hu_half, Filter.eventually_ge_atTop 20] with n hb hh hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_c := Complex.norm_log_one_add_sub_self_le (z := (u n : ℂ)) (by
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
      have hpos1 : 0 < 1 + u n := by linarith [(abs_le.mp hh).1]
      have hcl : Complex.log (1 + (u n : ℂ)) = (Real.log (1 + u n) : ℂ) := by
        have : (1 : ℂ) + (u n : ℂ) = ((1 + u n : ℝ) : ℂ) := by push_cast; ring
        rw [this, ← Complex.ofReal_log hpos1.le]
      rw [hcl] at hlog_c
      have hcast : (Real.log (1 + u n) : ℂ) - (u n : ℂ) = ((Real.log (1 + u n) - u n : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hlog_c
      have h1m : (1 - |u n|)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn_pos]
      calc (n : ℝ) * |Real.log (1 + u n) - u n|
          ≤ (n : ℝ) * (|u n| ^ 2 * (1 - |u n|)⁻¹ / 2) := by gcongr
        _ ≤ (n : ℝ) * (|u n| ^ 2 * 2 / 2) := by gcongr
        _ = (n : ℝ) * |u n| ^ 2 := by ring
        _ ≤ (n : ℝ) * ((22 + Real.log (n : ℝ)) / (n : ℝ)) ^ 2 := by
            gcongr
    have hlog_n_diff : Tendsto (fun n : ℕ =>
        Real.log (n : ℝ) - Real.log (((n + 2 : ℕ) : ℝ) / 2)) atTop (𝓝 (Real.log 2)) := by
      have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (((n + 2 : ℕ) : ℝ) / 2)) atTop (𝓝 2) := by
        have hrew : (fun n : ℕ => (n : ℝ) / (((n + 2 : ℕ) : ℝ) / 2)) =ᶠ[atTop]
            (fun n : ℕ => 2 * (1 - 2 / ((n + 2 : ℕ) : ℝ))) := by
          filter_upwards with n
          have h0 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [h0]; ring
        have hl := ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 2)).const_mul
            (2 : ℝ))).const_mul (2 : ℝ)
        have hl' : Tendsto (fun n : ℕ => 2 * (1 - 2 / ((n + 2 : ℕ) : ℝ))) atTop (𝓝 2) := by
          simpa [Function.comp_def, div_eq_mul_inv] using hl
        exact hl'.congr' hrew.symm
      have hcomp := (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hratio
      refine hcomp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      simp only [Function.comp_def]
      exact Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (by positivity)
    have hcomb := (tendsto_const_nhds (x := (22 : ℝ)).add (hlog_n_diff.const_mul (1 / 3 : ℝ))).add
      hlog_err
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hrew_R n hn]
    have hnu : (n : ℝ) * u n = 22 - (1 / 3 : ℝ) * Real.log (((n + 2 : ℕ) : ℝ) / 2) := by
      simp only [u]; field_simp [hn0]
    linarith
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
  have hrhs : Real.exp (22 + (1 / 3 : ℝ) * Real.log 2) = Real.exp 22 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
  rw [hrhs] at hexp
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 20] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hRpos : 0 < R_seq (n + 2) 10 := R_seq_pos (by omega) le_rfl
  simp only [Function.comp_def]
  rw [Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos hn_pos, mul_comm (Real.log _) (n : ℝ), mul_comm (Real.log _) (1 / 3 : ℝ)]

theorem main_proof :
    ∃ c : ℝ, 0 < c ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (OMA.S_oeis_a346802.a n : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ (2 * (n : ℝ) - 5 / 6) / (Real.exp n * 2 ^ n)) := by
  set c : ℝ := Real.sqrt (2 * Real.pi) * Real.exp 2 * (2 : ℝ) ^ (1 / 3 : ℝ) * (2 * phi 2)
  have hc_pos : 0 < c := by
    have hphi2 : 0 < phi 2 := phi_pos_all (by norm_num)
    positivity
  refine ⟨c, hc_pos, ?_⟩
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · -- Show a(n) / (c * n^(2n - 5/6) / (e^n * 2^n)) → 1
    -- Factor a(n) / (n^(2n - 5/6) / (e^n * 2^n)) as:
    --   [a(n) / (n-1)! * r_n^n] * [stirlingSeq n * √2] * [(R_n / (n/2))^n * n^(1/3)]
    have h1 := tendsto_scaled_f (τ := 10) le_rfl (x := 2) (by norm_num) (fun n => n) (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0])
    simp only [Complex.ofReal_ofNat] at h1
    have h1_val :
        (1 / (2 * Real.pi * 2)) *
          (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
            Complex.exp (-((2 * t : ℝ) : ℂ) * I)).re =
        Real.exp (-20) * phi 2 := by
      unfold phi
      have hexp : Real.exp (-20) * Real.exp (10 * 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      set I2 : ℝ := (∫ t : ℝ, (-deriv L_lim ((10 : ℂ) - (t : ℂ) * I)) *
        Complex.exp (-((2 * t : ℝ) : ℂ) * I)).re
      calc 1 / (2 * Real.pi * 2) * I2
          = (Real.exp (-20) * Real.exp (10 * 2)) * (1 / (2 * Real.pi * 2) * I2) := by
            rw [hexp, one_mul]
        _ = Real.exp (-20) * (Real.exp (10 * 2) / (2 * Real.pi * 2) * I2) := by ring
    rw [h1_val] at h1
    have h2 : Tendsto (fun n : ℕ => Real.sqrt 2 * Stirling.stirlingSeq n) atTop
        (𝓝 (Real.sqrt (2 * Real.pi))) := by
      have h := Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2)
      rwa [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    have h3 := tendsto_R_pow_asymp
    have hprod := ((h1.const_mul 2).mul h2).mul h3
    have hlim_eq :
        2 * (Real.exp (-20) * phi 2) * Real.sqrt (2 * Real.pi) *
          (Real.exp 22 * (2 : ℝ) ^ (1 / 3 : ℝ)) = c := by
      simp only [c]
      have hexp : Real.exp (-20) * Real.exp 22 = Real.exp 2 := by
        rw [← Real.exp_add]; norm_num
      calc 2 * (Real.exp (-20) * phi 2) * Real.sqrt (2 * Real.pi) *
            (Real.exp 22 * (2 : ℝ) ^ (1 / 3 : ℝ))
          = Real.sqrt (2 * Real.pi) * (Real.exp (-20) * Real.exp 22) *
              (2 : ℝ) ^ (1 / 3 : ℝ) * (2 * phi 2) := by ring
        _ = Real.sqrt (2 * Real.pi) * Real.exp 2 * (2 : ℝ) ^ (1 / 3 : ℝ) * (2 * phi 2) := by
            rw [hexp]
    rw [hlim_eq] at hprod
    have hdiv := hprod.div_const c
    rw [div_self hc_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 20] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hRpos : 0 < R_seq (n + 2) 10 := R_seq_pos (by omega) le_rfl
    have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hexp_n : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
    have hrpow_eq : (n : ℝ) ^ (2 * (n : ℝ) - 5 / 6) =
        (n : ℝ) ^ n * (n : ℝ) ^ n * Real.sqrt (n : ℝ) / ((n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) n,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
        show (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) by
          rw [Real.rpow_one],
        ← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
      congr 1; ring
    simp only [Pi.div_apply, OMA.S_oeis_a346802.a, Stirling.stirlingSeq, r_seq]
    rw [hrpow_eq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [div_pow, inv_pow]
    rw [hexp_n]
    have hsq2 : (2 : ℝ) ≠ 0 := by norm_num
    have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hrtn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hnp_ne : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n hn_pos.ne'
    have h2p_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n hsq2
    have hRp_ne : R_seq (n + 2) 10 ^ n ≠ 0 := pow_ne_zero n hRpos.ne'
    have hexp_ne : Real.exp (n : ℝ) ≠ 0 := (Real.exp_pos _).ne'
    have hn13_ne : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hc_pos.ne', hn_pos.ne', hfac0, hrt2_ne, hrtn_ne, hnp_ne, h2p_ne, hRp_ne, hexp_ne,
      hn13_ne]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity

end A346802Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a346802.main :=
  A346802Proof.main_proof
