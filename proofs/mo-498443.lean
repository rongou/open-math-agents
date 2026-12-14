/-
SPDX-License-Identifier: Apache-2.0
Formal statement by TannerHurst (upstream commit 8977aef39a2f3dc2eeb6756faa19c9a23b8e1d9c).
Proof from @xor2k (PR #249101, commit 5d9c3dfdf1be3f35e5421c5eb42db278cc447dcb).
Source: https://github.com/lefttosolve2/open-math-agents/blob/5d9c3dfdf1be3f35e5421c5eb42db278cc447dcb/proofs/mo-498443.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_498443

/-!
The q89 has q7 decay on the real axis. This is the obstruction in
Kamynin and Ostrovskii's Corollary 5 (Siberian Mathematical Journal 23, 344–357).
A compound Poisson convolution turns the signed q7 kernel into a probability density.
-/

open MeasureTheory Complex Filter
open scoped MeasureTheory Topology
open OMA.S_mo_498443

namespace OMA.Mo498443

private theorem q0 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (n : ℕ) :
    IsFiniteMeasure (convPow ρ n) := by
  induction n with
  | zero => rw [convPow]; infer_instance
  | succ n ih =>
    let := ih
    rw [convPow]
    infer_instance

private theorem q1 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (n : ℕ) (t : ℝ) :
    charFun (convPow ρ n) t = charFun ρ t ^ n := by
  induction n with
  | zero => simp [convPow]
  | succ n ih =>
    let := q0 ρ n
    rw [convPow, charFun_conv, ih, pow_succ]

private theorem q2 (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
    (charFun ρ t).re = ∫ x, Real.cos (t * x) ∂ρ := by
  rw [charFun_apply_real, ← RCLike.re_eq_complex_re, ← integral_re]
  · simp [← ofReal_mul, exp_ofReal_mul_I_re]
  · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simp [norm_exp, mul_re]

/-- The cosine doubling formula bounds the defect of a characteristic function at twice the frequency. -/
private theorem q3 (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
    1 - (charFun ρ (2 * t)).re ≤ 4 * (1 - (charFun ρ t).re) := by
  have intCos (s : ℝ) : Integrable (fun x : ℝ => Real.cos (s * x)) ρ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (s * x))
  have hi (s : ℝ) : Integrable (fun x : ℝ => 1 - Real.cos (s * x)) ρ :=
    (integrable_const (1 : ℝ)).sub (intCos s)
  have he (s : ℝ) : (∫ x, 1 - Real.cos (s * x) ∂ρ) = 1 - (charFun ρ s).re := by
    rw [integral_sub (integrable_const (1 : ℝ)) (intCos s), q2]
    simp
  rw [← he, ← he, ← integral_const_mul]
  apply integral_mono (hi _) ((hi _).const_mul _)
  intro x
  dsimp
  rw [mul_assoc, Real.cos_two_mul]
  nlinarith [sq_nonneg (Real.cos (t * x) - 1)]

private theorem q4 (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
    1 - ‖charFun ρ (2 * t)‖ ^ 2 ≤ 4 * (1 - ‖charFun ρ t‖ ^ 2) := by
  let σ : Measure ℝ := ρ.map ((-1 : ℝ) * ·)
  let : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map (by fun_prop)
  have hs (s : ℝ) : (charFun (ρ.conv σ) s).re = ‖charFun ρ s‖ ^ 2 := by
    rw [charFun_conv, show charFun σ s = _ from charFun_map_mul (-1) s, neg_one_mul,
      charFun_neg, Complex.mul_conj, ofReal_re, normSq_eq_norm_sq]
  simpa only [hs] using q3 (ρ.conv σ) t

/-- At sufficiently high convolution roots the modulus at a fixed nonzero value is close to one.
The eighth power then absorbs the factor four in the doubling estimate. -/
private theorem q5 {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν) (t : ℝ) :
    ‖charFun ν t‖ ^ 8 ≤ ‖charFun ν (2 * t)‖ := by
  by_cases h : ‖charFun ν t‖ = 0
  · simp [h]
  have hpos : 0 < ‖charFun ν t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, 0 < n ∧ (7 / 8 : ℝ) ^ n < ‖charFun ν t‖ ^ 2 := by
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (7 / 8 : ℝ) by norm_num) (by norm_num)).eventually_lt_const
      (pow_pos hpos 2)
    exact (H.and (eventually_gt_atTop 0)).exists.imp fun n hn => ⟨hn.2, hn.1⟩
  obtain ⟨ρ, hρ, rfl⟩ := hν.2 n hn
  let := hρ
  simp only [q1, norm_pow] at hn' ⊢
  let a := ‖charFun ρ t‖ ^ 2
  have ha : 7 / 8 ≤ a := by
    by_contra! hlt
    have hle := pow_le_pow_left₀ (pow_nonneg (norm_nonneg (charFun ρ t)) 2) hlt.le n
    rw [← pow_mul, mul_comm 2, pow_mul] at hle
    exact (not_le_of_gt hn') hle
  have ha1 : a ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one t)
  have hgeom : 4 ≤ 1 + a + a^2 + a^3 + a^4 + a^5 + a^6 + a^7 := by
    have aux (k : ℕ) : (7 / 8 : ℝ) ^ k ≤ a ^ k := pow_le_pow_left₀ (by norm_num) ha k
    linarith [aux 1, aux 2, aux 3, aux 4, aux 5, aux 6, aux 7,
      show 4 ≤ 1 + (7 / 8 : ℝ) + (7 / 8)^2 + (7 / 8)^3 + (7 / 8)^4 +
        (7 / 8)^5 + (7 / 8)^6 + (7 / 8)^7 by norm_num]
  have ha8 : a ^ 8 ≤ ‖charFun ρ (2 * t)‖ ^ 2 := by
    have H := mul_le_mul_of_nonneg_right hgeom (sub_nonneg.mpr ha1)
    have E : (1 + a + a^2 + a^3 + a^4 + a^5 + a^6 + a^7) * (1 - a) = 1 - a^8 := by ring
    rw [E] at H
    linarith [(q4 ρ t).trans H]
  have ha8' : ‖charFun ρ t‖ ^ 8 ≤ ‖charFun ρ (2 * t)‖ := by
    apply (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    simpa only [a, ← pow_mul, mul_comm 2 8] using ha8
  rw [← pow_mul, mul_comm n 8, pow_mul]
  exact pow_le_pow_left₀ (by positivity) ha8' n

private theorem q6 {μ : Measure ℝ} [IsProbabilityMeasure μ] (a : ℝ) (ha : 0 < a)
    (hμ : ∀ t : ℝ, ‖charFun μ t‖ ≤ Real.exp (-a * t ^ 4)) :
    ¬ IsQuasiInfinitelyDivisible μ := by
  intro ⟨ν₁, ν₂, hν₁, hν₂, he⟩
  let := hν₁.1
  let := hν₂.1
  have hc : ContinuousAt (fun t => ‖charFun ν₂ t‖) (0 : ℝ) :=
    continuous_charFun.norm.continuousAt
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let t := δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : dist t 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; dsimp [t]; linarith
  have hb : 0 < ‖charFun ν₂ t‖ := by
    have H := hdist ht'
    simp only [charFun_zero, probReal_univ, ofReal_one, norm_one, Real.dist_eq] at H
    linarith [(abs_lt.mp H).1]
  have hpow (n : ℕ) :
      ‖charFun ν₂ t‖ ^ (8^n : ℕ) ≤ ‖charFun ν₂ ((2:ℝ)^n * t)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (8 : ℕ), pow_mul, pow_succ (2 : ℝ), mul_right_comm, mul_comm _ (2 : ℝ)]
      exact (pow_le_pow_left₀ (by positivity) ih 8).trans (q5 hν₂ _)
  have hupper (s : ℝ) : ‖charFun ν₂ s‖ ≤ Real.exp (-a * s ^ 4) := by
    rw [← he, charFun_conv, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one s)).trans (hμ s)
  have hbound (n : ℕ) : (2 : ℝ)^n ≤ -Real.log ‖charFun ν₂ t‖ / (a * t^4) := by
    have H := (hpow n).trans (hupper ((2:ℝ)^n * t))
    rw [← Real.exp_log hb, ← Real.exp_nat_mul, Real.exp_le_exp] at H
    push_cast at H
    rw [mul_pow, ← pow_mul, mul_comm n 4, pow_mul] at H
    norm_num at H
    apply (le_div_iff₀ (by positivity)).2
    rw [show (16:ℝ)^n = 8^n * 2^n by rw [← mul_pow]; norm_num] at H
    have hp : (0 : ℝ) < 8^n := by positivity
    apply le_of_mul_le_mul_left _ hp
    linarith only [H]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (-Real.log ‖charFun ν₂ t‖ / (a * t^4))
    (by norm_num : (1:ℝ) < 2)
  exact (not_lt_of_ge (hbound n)) hn


open scoped FourierTransform ComplexConjugate
open Real

private noncomputable def q7 (z : ℂ) : ℂ := Complex.exp (-z ^ 4)

private noncomputable def q8 (y : ℝ) (x : ℝ) : ℂ :=
  q7 ((x : ℂ) + y * I)

private noncomputable def q9 (r : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-((2 * π * r : ℝ) : ℂ) * I * z) * q7 z

private theorem q10 (x y b : ℝ) (hy : |y| ≤ b) :
    ‖q8 y x‖ ≤ Real.exp (-x^2 + (6*b^2+1)^2/4) := by
  rw [q8, q7, Complex.norm_exp, Real.exp_le_exp]
  have hyy : y^2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have E : (((x : ℂ) + (y : ℂ) * I) ^ 4).re = x^4 - 6*x^2*y^2 + y^4 := by
    rw [add_pow]
    norm_num [Finset.sum_range_succ, pow_succ, mul_re, mul_im, Nat.choose]
    ring
  rw [neg_re, E]
  have H := mul_le_mul_of_nonneg_left hyy (show 0 ≤ 6*x^2 by positivity)
  have hh : 0 ≤ (y^2)^2 := sq_nonneg _
  nlinarith only [H, hh, sq_nonneg (x^2 - (6*b^2+1)/2)]

private theorem q11 (r x y b : ℝ) (hy : |y| ≤ b) :
    ‖q9 r ((x : ℂ) + y * I)‖ ≤
      Real.exp ((6*b^2+1)^2/4 + |2*π*r| * b) * Real.exp (-x^2) := by
  rw [q9, norm_mul, Complex.norm_exp]
  have E : (-((2 * π * r : ℝ) : ℂ) * I * ((x : ℂ) + y * I)).re = 2*π*r*y := by
    simp [mul_re, mul_im, add_re, add_im]
  rw [E]
  have H : 2*π*r*y ≤ |2*π*r| * b := by
    calc
      _ ≤ |(2*π*r)*y| := le_abs_self _
      _ = |2*π*r| * |y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  calc
    _ ≤ Real.exp (|2*π*r| * b) * Real.exp (-x^2 + (6*b^2+1)^2/4) :=
      mul_le_mul (Real.exp_le_exp.mpr H) (q10 x y b hy)
        (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private theorem q12 (y : ℝ) : Integrable (q8 y) := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).const_mul
    (Real.exp ((6*(|y|)^2+1)^2/4))).mono' ?_ (ae_of_all _ fun x => ?_)
  · unfold q8 q7
    fun_prop
  · simpa only [neg_mul, one_mul, ← Real.exp_add, add_comm] using
      q10 x y |y| le_rfl

private theorem q13 (r y : ℝ) :
    Integrable (fun x : ℝ => q9 r ((x : ℂ) + y * I)) := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).const_mul
    (Real.exp ((6*(|y|)^2+1)^2/4 + |2*π*r| * |y|))).mono' ?_ (ae_of_all _ fun x => ?_)
  · unfold q9 q7
    fun_prop
  · simpa only [neg_mul, one_mul] using q11 r x y |y| le_rfl

/-- Shifting the Fourier contour is justified by Gaussian decay on every horizontal strip. -/
private theorem q14 (r y : ℝ) :
    (∫ x : ℝ, q9 r ((x : ℂ) + y * I)) = ∫ x : ℝ, q9 r x := by
  let hor (s T : ℝ) := ∫ x : ℝ in -T..T, q9 r ((x : ℂ) + s * I)
  let ver (T : ℝ) := ∫ s : ℝ in (0 : ℝ)..y, q9 r ((T : ℂ) + s * I)
  have HH (s : ℝ) : Tendsto (hor s) atTop (𝓝 (∫ x : ℝ, q9 r ((x : ℂ) + s * I))) :=
    intervalIntegral_tendsto_integral (q13 r s) tendsto_neg_atTop_atBot tendsto_id
  have HV (ε : ℝ) (hε : ε^2 = 1) : Tendsto (fun T => ver (ε*T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B := Real.exp ((6*|y|^2+1)^2/4 + |2*π*r| * |y|)
    have hk : Tendsto (fun T : ℝ => Real.exp (-T^2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hk.const_mul B).mul_const |y|) (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun T => ?_)
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * Real.exp (-T^2)) ?_).trans
    · simp
    · intro s hs
      have hs' : |s| ≤ |y| := by
        simpa using Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hs)
      simpa only [B, ofReal_mul, mul_pow, hε, one_mul] using q11 r (ε*T) s |y| hs'
  have HVp : Tendsto ver atTop (𝓝 0) := by simpa using HV 1 (by norm_num)
  have HVn : Tendsto (fun T => ver (-T)) atTop (𝓝 0) := by simpa using HV (-1) (by norm_num)
  have Eq (T : ℝ) : hor y T = hor 0 T + I * ver T - I * ver (-T) := by
    have H := integral_boundary_rect_eq_zero_of_differentiableOn (q9 r) (-(T : ℂ))
      ((T : ℂ) + y*I) (by
        apply Differentiable.differentiableOn
        unfold q9 q7
        fun_prop)
    simp only [neg_im, ofReal_im, neg_zero, ofReal_zero, zero_mul, add_zero, neg_re,
      ofReal_re, add_re, mul_re, I_re, mul_zero, I_im, sub_zero, add_im, mul_im,
      mul_one, zero_add, smul_eq_mul, ofReal_neg] at H
    simpa [hor, ver] using (show (∫ x : ℝ in -T..T, q9 r (x+y*I)) =
      (∫ x : ℝ in -T..T, q9 r x) + I * ver T - I * ver (-T) by
        unfold ver
        push_cast
        linear_combination -H)
  have H := ((HH 0).add (HVp.const_mul I)).sub (HVn.const_mul I)
  simp only [mul_zero, add_zero, sub_zero, ofReal_zero, zero_mul] at H
  exact tendsto_nhds_unique (HH y) (H.congr fun T => (Eq T).symm)

private theorem q15 (y r : ℝ) :
    𝓕 (q8 y) r = (Real.exp (-(2*π*r*y)) : ℂ) * 𝓕 (q8 0) r := by
  have h := q14 r y
  have E (x : ℝ) :
      q9 r ((x : ℂ) + y*I) =
        (Real.exp (2*π*r*y) : ℂ) *
          (Complex.exp (↑(-2*π*x*r) * I) * q8 y x) := by
    rw [q9, ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    simp [I_sq]
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  simp_rw [E, integral_const_mul] at h
  have H0 : (∫ x : ℝ, q9 r x) =
      ∫ x : ℝ, Complex.exp (↑(-2*π*x*r)*I) * q8 0 x := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [q9, q8, ofReal_zero, zero_mul, add_zero]
    congr 2
    push_cast
    ring
  rw [H0] at h
  rw [← h, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one,
    one_mul]


private theorem q16 : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have hp : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  have hn : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Iic 0) := by
    refine (integrableOn_exp_Iic 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx, neg_neg]
  rw [← integrableOn_univ, ← Set.Ioi_union_Iic (a := (0 : ℝ))]
  exact hp.union hn

private noncomputable def q17 : ℝ → ℂ := 𝓕 (q8 0)

private theorem q18 : Continuous q17 := by
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (q12 0)

private theorem q19 (x : ℝ) : ((q17 x).re : ℂ) = q17 x := by
  have H : conj (q17 x) = q17 x := by
    rw [q17, Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
    simp_rw [smul_eq_mul, map_mul, ← exp_conj]
    rw [← integral_neg_eq_self]
    apply integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [q8, q7, ofReal_zero, zero_mul, add_zero, ofReal_neg,
      map_mul, conj_ofReal, conj_I, neg_mul, mul_neg, neg_neg]
    norm_num [neg_pow, ← ofReal_ofNat]
    rw [← ofReal_pow, ← ofReal_neg, ← ofReal_exp, conj_ofReal]
  apply Complex.ext
  · simp
  · have H' := congrArg Complex.im H
    simpa using (show 0 = (q17 x).im by simp at H'; linarith)

private noncomputable def q20 (x : ℝ) : ℝ := (q17 x).re

private theorem q21 (s : ℝ) :
    ∃ B > 0, ∀ x : ℝ, ‖q17 x‖ ≤ B * Real.exp (-s * |x|) := by
  let b := s / (2 * π)
  let B := Real.exp ((6*b^2+1)^2/4) * Real.sqrt π
  refine ⟨B, by dsimp [B]; positivity, fun x => ?_⟩
  let y := if 0 ≤ x then -b else b
  have Y : y^2 = b^2 := by dsimp [y]; split <;> simp
  have Z : 2 * π * x * y = -s * |x| := by
    dsimp [y, b]
    split_ifs with h
    · rw [abs_of_nonneg h]
      field_simp [Real.pi_ne_zero]
    · rw [abs_of_neg (lt_of_not_ge h)]
      field_simp [Real.pi_ne_zero]
  have h := q15 y x
  have he : q17 x = (Real.exp (2*π*x*y) : ℂ) * 𝓕 (q8 y) x := by
    rw [h, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one,
      one_mul, q17]
  have hB : ‖𝓕 (q8 y) x‖ ≤ B := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    calc
      _ ≤ ∫ t : ℝ, Real.exp ((6*b^2+1)^2/4) * Real.exp (-t^2) := by
        apply norm_integral_le_of_norm_le
        · simpa only [neg_mul, one_mul] using
            (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
              (Real.exp ((6*b^2+1)^2/4))
        · filter_upwards with t
          simp only [smul_eq_mul, norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im,
            I_re, I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero, one_mul, ← Real.exp_add]
          simpa only [sq_abs, Y, add_comm] using q10 t y |y| le_rfl
      _ = B := by
        rw [integral_const_mul]
        congr 1
        simpa only [neg_mul, one_mul, div_one] using (integral_gaussian (1:ℝ))

  rw [he, Z, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _)

private theorem q22 (s : ℝ) :
    Integrable (fun x : ℝ => (Real.exp (s*x) : ℂ) * q17 x) := by
  obtain ⟨B, hB, h⟩ := q21 (|s|+1)
  apply (q16.const_mul B).mono'
    ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
      q18.aestronglyMeasurable)
  filter_upwards with x
  change ‖(Real.exp (s*x) : ℂ) * q17 x‖ ≤ _
  have hs : s*x ≤ |s| * |x| := by rw [← abs_mul]; exact le_abs_self _
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (s*x) * (B * Real.exp (-(|s|+1)*|x|)) :=
      mul_le_mul_of_nonneg_left (h _) (Real.exp_nonneg _)
    _ = B * Real.exp (s*x - (|s|+1)*|x|) := by rw [← mul_left_comm, ← Real.exp_add, neg_mul, ← sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hs])) hB.le

private theorem q23 (y : ℝ) :
    Integrable (𝓕 (q8 y)) := by
  have h := q22 (-(2*π*y))
  convert h using 1
  ext x
  rw [q15, q17]
  congr 2
  ring_nf

private theorem q24 (y : ℝ) : Continuous (q8 y) := by
  unfold q8 q7
  fun_prop

private theorem q25 (f : ℝ → ℂ) :
    𝓕⁻ f 0 = ∫ x, f x := by
  simp [Real.fourier_real_eq_integral_exp_smul, fourierInv_eq_fourier_neg]

/-- Every exponential tilt of the signed q7 kernel has positive total mass. -/
private theorem q26 (s : ℝ) :
    (∫ x, Real.exp (s*x) * q20 x) = Real.exp (-(s/(2*π))^4) := by
  let y := -s / (2 * π)
  have he : -(2 * π * y) = s := by dsimp [y]; field_simp [Real.pi_ne_zero]
  have H := congrFun ((q24 y).fourierInv_fourier_eq
    (q12 y) (q23 y)) 0
  rw [q25] at H
  simp_rw [q15 y, show ∀ x, -(2*π*x*y) = s*x by
    intro x; rw [← he]; ring] at H
  have HR : (fun x => Real.exp (s*x) * q20 x) =
      fun x => ((Real.exp (s*x) : ℂ) * q17 x).re := by
    funext x
    simp only [q20, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  change (∫ x, (Real.exp (s*x) : ℂ) * q17 x) = _ at H
  rw [HR, ← RCLike.re_eq_complex_re, integral_re (q22 s),
    RCLike.re_eq_complex_re, H, q8, q7]
  rw [show (((0 : ℝ) : ℂ) + (y : ℂ)*I)^4 = ((y^4 : ℝ) : ℂ) by
    simp [mul_pow, show I ^ 4 = 1 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, I_sq]; norm_num]]
  rw [← ofReal_neg, ← ofReal_exp, ofReal_re]
  congr 1
  dsimp [y]
  ring


/-- The derivative of the piecewise quadratic convex function used to build the jump density. -/
private noncomputable def q27 (r x : ℝ) : ℝ := max (-1) (min 1 (x/r))

private noncomputable def q28 (r x : ℝ) : ℝ :=
  q27 r x * x - r * (q27 r x)^2 / 2

private theorem q29 (r x : ℝ) : |q27 r x| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem q30 (r x : ℝ) (hr : 0 < r) :
    |q27 r x| ≤ |x|/r := by
  rw [show |x|/r = |x/r| by rw [abs_div, abs_of_pos hr]]
  unfold q27
  rcases le_or_gt (x/r) (-1) with h | h
  · rw [min_eq_right (h.trans (by norm_num)), max_eq_left h, abs_neg, abs_one]
    exact (by linarith : 1 ≤ -(x/r)).trans (neg_le_abs _)
  rcases le_or_gt (x/r) 1 with h' | h'
  · rw [min_eq_right h', max_eq_right h.le]
  · rw [min_eq_left h'.le, max_eq_right (by norm_num), abs_one]
    exact h'.le.trans (le_abs_self _)

private theorem q31 {r x : ℝ} (hr : 0 < r) (h : r ≤ x) :
    q27 r x = 1 := by
  unfold q27
  rw [min_eq_left ((le_div_iff₀ hr).2 (by simpa using h)), max_eq_right (by norm_num)]

private theorem q32 {r x : ℝ} (hr : 0 < r) (h : x ≤ -r) :
    q27 r x = -1 := by
  have H : x/r ≤ -1 := (div_le_iff₀ hr).2 (by simpa using h)
  unfold q27
  rw [min_eq_right (H.trans (by norm_num)), max_eq_left H]

private theorem q33 (r x s : ℝ) (hr : 0 < r) (hs : |s| ≤ 1) :
    s*x - r*s^2/2 ≤ q28 r x := by
  rcases abs_le.mp hs with ⟨hsl, hsu⟩
  rcases le_or_gt x (-r) with h | h
  · unfold q28
    rw [q32 hr h]
    nlinarith only [mul_nonneg (show 0 ≤ s+1 by linarith) (show 0 ≤ -r-x by linarith),
      mul_nonneg hr.le (sq_nonneg (s+1))]
  rcases le_or_gt r x with h' | h'
  · unfold q28
    rw [q31 hr h']
    nlinarith only [mul_nonneg (show 0 ≤ 1-s by linarith) (show 0 ≤ x-r by linarith),
      mul_nonneg hr.le (sq_nonneg (s-1))]
  have hl : -1 ≤ x/r := (le_div_iff₀ hr).2 (by linarith)
  have hu : x/r ≤ 1 := (div_le_iff₀ hr).2 (by linarith)
  unfold q28 q27
  rw [min_eq_right hu, max_eq_right hl]
  have E : (x/r)*x - r*(x/r)^2/2 - (s*x - r*s^2/2) = r*(x/r-s)^2/2 := by
    field_simp
    ring
  linarith [show 0 ≤ r*(x/r-s)^2/2 by positivity]

private theorem q34 (r x : ℝ) (hr : 0 < r) : 0 ≤ q28 r x := by
  simpa using q33 r x 0 hr (by norm_num)

private theorem q35 (r x : ℝ) (hr : 0 < r) : q28 r x ≤ |x|^2/r := by
  unfold q28
  calc
    _ ≤ q27 r x * x := sub_le_self _ (by positivity)
    _ ≤ |q27 r x| * |x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ _ := by
      simpa only [div_mul_eq_mul_div, ← sq] using
        mul_le_mul_of_nonneg_right (q30 r x hr) (abs_nonneg x)

private theorem q36 (r x y : ℝ) (hr : 0 < r) :
    |q27 r (x-y) - q27 r x| ≤ |y|/r := by
  have h : LipschitzWith 1 (fun t : ℝ => max (-1) (min 1 t)) :=
    (LipschitzWith.id.const_min 1).const_max (-1)
  have H := h.dist_le_mul ((x-y)/r) (x/r)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at H
  exact H.trans_eq (by rw [← sub_div, sub_sub_cancel_left, abs_div, abs_neg, abs_of_pos hr])

private theorem q37 (r x y : ℝ) (hr : 0 < r) :
    0 ≤ q28 r (x-y) - q28 r x + q27 r x*y ∧
    q28 r (x-y) - q28 r x + q27 r x*y ≤ y^2/r := by
  constructor
  · have H := q33 r (x-y) (q27 r x) hr (q29 r x)
    unfold q28 at *
    linarith only [H]
  · have H := q33 r x (q27 r (x-y)) hr (q29 r (x-y))
    have L := q36 r x y hr
    calc
      _ ≤ (q27 r (x-y) - q27 r x) * (-y) := by
        unfold q28 at *
        linarith only [H]
      _ ≤ |q27 r (x-y) - q27 r x| * |y| := by
        rw [← abs_neg y, ← abs_mul]; exact le_abs_self _
      _ ≤ _ := by
        simpa only [div_mul_eq_mul_div, ← sq, sq_abs] using
          mul_le_mul_of_nonneg_right L (abs_nonneg y)

private theorem q38 (r x y : ℝ) (hr : 0 < r)
    (h : r + |y| ≤ |x|) :
    q28 r (x-y) - q28 r x + q27 r x*y = 0 := by
  have H := abs_le.mp (le_refl |y|)
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    unfold q28
    rw [q31 hr (show r ≤ x-y by linarith),
      q31 hr (show r ≤ x by linarith [abs_nonneg y])]
    ring
  · rw [abs_of_neg hx] at h
    unfold q28
    rw [q32 hr (show x-y ≤ -r by linarith),
      q32 hr (show x ≤ -r by linarith [abs_nonneg y])]
    ring

private theorem q39 (r x : ℝ) (hr : 0 < r) :
    |x| - r/2 ≤ q28 r x := by
  rcases le_or_gt 0 x with h | h
  · simpa [abs_of_nonneg h] using q33 r x 1 hr (by norm_num)
  · simpa [abs_of_neg h] using q33 r x (-1) hr (by norm_num)


private noncomputable def q40 (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => max 16 (d 0)
  | n + 1 => max (4 * q40 d n) (d (n+1))

private theorem q41 (d : ℕ → ℝ) (n : ℕ) : d n ≤ q40 d n := by
  cases n <;> apply le_max_right

private theorem q42 (d : ℕ → ℝ) (n : ℕ) : 16 ≤ q40 d n := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    exact (by linarith : (16 : ℝ) ≤ 4 * q40 d n).trans (le_max_left _ _)

private theorem q43 (d : ℕ → ℝ) (n : ℕ) :
    4 * q40 d n ≤ q40 d (n+1) := le_max_left _ _

private theorem q44 (d : ℕ → ℝ) : Monotone (q40 d) := by
  apply monotone_nat_of_le_succ
  intro n
  linarith [q42 d n, q43 d n]

private theorem q45 (d : ℕ → ℝ) (n k : ℕ) :
    q40 d n * (2:ℝ)^k ≤ q40 d (k+n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show k+1+n = k+n+1 by omega]
    have H := q43 d (k+n)
    have h := q42 d (k+n)
    linarith

private theorem q46 (d : ℕ → ℝ) (n : ℕ) :
    Summable (fun k : ℕ => 1 / q40 d (k+n)) ∧
    (∑' k : ℕ, 1 / q40 d (k+n)) ≤ 2 / q40 d n := by
  have H (k : ℕ) : 1 / q40 d (k+n) ≤ (2 / q40 d n) / 2 / 2^k := by
    have hp : 0 < q40 d n := by have := q42 d n; positivity
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity :
      0 < q40 d n * (2:ℝ)^k) (q45 d n k)
    rw [show (2 / q40 d n) / 2 = 1 / q40 d n by rw [div_div]; field_simp,
      div_div]
    exact this

  have S := (summable_geometric_two' (2 / q40 d n)).of_nonneg_of_le
    (fun k => by have := q42 d (k+n); positivity) H
  exact ⟨S, (S.tsum_le_tsum H (summable_geometric_two' _)).trans_eq (tsum_geometric_two' _)⟩

private noncomputable def q47 (d : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, q28 (q40 d k) x

private noncomputable def q48 (d : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, q27 (q40 d k) x

private theorem q49 (d : ℕ → ℝ) (x : ℝ) :
    Summable (fun k : ℕ => q28 (q40 d k) x) := by
  have S := (q46 d 0).1.mul_left (|x|^2)
  simp only [Nat.add_zero, mul_one_div] at S
  exact S.of_nonneg_of_le
    (fun k => q34 _ _ (by have := q42 d k; positivity))
    (fun k => q35 _ _ (by have := q42 d k; positivity))

private theorem q50 (d : ℕ → ℝ) (x : ℝ) :
    Summable (fun k : ℕ => q27 (q40 d k) x) := by
  have S := (q46 d 0).1.mul_left |x|
  simp only [Nat.add_zero, mul_one_div] at S
  exact S.of_norm_bounded (fun k => q30 _ _ (by have := q42 d k; positivity))

private theorem q51 (d : ℕ → ℝ) : Measurable (q47 d) := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter ℕ)
    (f := fun n x => ∑ k ∈ Finset.range n, q28 (q40 d k) x) (g := q47 d) ?_ ?_
  · intro n
    apply Finset.measurable_sum
    intro k _
    unfold q28 q27
    fun_prop
  · rw [tendsto_pi_nhds]
    intro x
    exact (q49 d x).hasSum.tendsto_sum_nat

private theorem q52 (d : ℕ → ℝ) (x : ℝ) : 0 ≤ q47 d x := by
  exact tsum_nonneg fun k => q34 _ _ (by have := q42 d k; positivity)

private theorem q53 (d : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    n * |x| - (∑ k ∈ Finset.range n, q40 d k / 2) ≤ q47 d x := by
  have h := (q49 d x).sum_le_tsum (Finset.range n)
    (fun k _ => q34 _ _ (by have := q42 d k; positivity))
  apply le_trans _ h
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range n)
      (fun k _ => q39 (q40 d k) x (by have := q42 d k; positivity))

private theorem q54 (d : ℕ → ℝ) (x : ℝ) (n : ℕ)
    (h : |x| < q40 d (n+1) / 2) : |q48 d x| ≤ (n:ℝ)+2 := by
  unfold q48
  rw [← (q50 d x).sum_add_tsum_nat_add (n+1)]
  refine (abs_add_le ..).trans ?_
  have hsum : |∑ k ∈ Finset.range (n+1), q27 (q40 d k) x| ≤ (n:ℝ)+1 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.range (n+1))
      (fun k _ => q29 (q40 d k) x)
  have htail : |∑' k : ℕ, q27 (q40 d (k+(n+1))) x| ≤ 1 := by
    have si := (q46 d (n+1)).1.mul_left |x|
    have hc (k : ℕ) : ‖q27 (q40 d (k+(n+1))) x‖ ≤
        |x| * (1/q40 d (k+(n+1))) := by
      simpa only [Real.norm_eq_abs, mul_one_div] using
        q30 _ x (by have := q42 d (k+(n+1)); positivity)
    have hs := si.of_norm_bounded hc
    exact (norm_tsum_le_tsum_norm hs.norm).trans
      ((hs.norm.tsum_le_tsum hc si).trans (by
        rw [tsum_mul_left]
        apply (mul_le_mul_of_nonneg_left (q46 d (n+1)).2 (abs_nonneg x)).trans
        have hp : 0 < q40 d (n+1) := by have := q42 d (n+1); positivity
        rw [← mul_div_assoc, div_le_iff₀ hp]
        linarith))
  linarith only [hsum, htail]

/-- The first `n` summands are affine between the two arguments.
Only the tail contributes to the tangent error. -/
private theorem q55 (d : ℕ → ℝ) (x y : ℝ) (n : ℕ)
    (h : ∀ k < n, q40 d k + |y| ≤ |x|) :
    0 ≤ q47 d (x-y) - q47 d x + q48 d x*y ∧
    q47 d (x-y) - q47 d x + q48 d x*y ≤ 2*y^2 / q40 d n := by
  let f (k : ℕ) := q28 (q40 d k) (x-y) - q28 (q40 d k) x + q27 (q40 d k) x*y
  have S : Summable f := ((q49 d (x-y)).sub (q49 d x)).add
    ((q50 d x).mul_right y)
  have E : q47 d (x-y) - q47 d x + q48 d x*y = ∑' k, f k := by
    rw [q47, q47, q48, ← tsum_mul_right,
      ← (q49 d (x-y)).tsum_sub (q49 d x),
      ← ((q49 d (x-y)).sub (q49 d x)).tsum_add
        ((q50 d x).mul_right y)]
  have hp (k : ℕ) : 0 < q40 d k := by have := q42 d k; positivity
  have T (k : ℕ) := q37 (q40 d k) x y (hp k)
  rw [E]
  refine ⟨tsum_nonneg (fun k => (T k).1), ?_⟩
  have H : (∑ k ∈ Finset.range n, f k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact q38 _ _ _ (hp k) (h k (Finset.mem_range.mp hk))
  rw [← S.sum_add_tsum_nat_add n, H, zero_add]
  have Si := (q46 d n).1.mul_left (y^2)
  refine ((summable_nat_add_iff n).mpr S).tsum_le_tsum (fun k => ?_) Si |>.trans ?_
  · simpa only [mul_one_div] using (T (k+n)).2
  rw [tsum_mul_left]
  convert mul_le_mul_of_nonneg_left (q46 d n).2 (sq_nonneg y) using 1
  ring

private theorem q56 (d : ℕ → ℝ) (x : ℝ) :
    ∃ n : ℕ, |x| < q40 d (n+1)/2 ∧ (n = 0 ∨ q40 d n/2 ≤ |x|) := by
  have H : ∃ n : ℕ, |x| < q40 d (n+1)/2 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1:ℝ) < 2)
    refine ⟨n, ?_⟩
    have H := q45 d 0 (n+1)
    rw [Nat.add_zero, pow_succ] at H
    have HM := mul_le_mul_of_nonneg_right (q42 d 0) (show 0 ≤ (2:ℝ)^n * 2 by positivity)
    linarith only [HM.trans H, hn, (show 0 ≤ (2:ℝ)^n by positivity)]
  refine ⟨Nat.find H, Nat.find_spec H, ?_⟩
  by_cases hn : Nat.find H = 0
  · exact Or.inl hn
  · refine Or.inr (le_of_not_gt ?_)
    intro ht
    have eq : Nat.find H - 1 + 1 = Nat.find H := by omega
    have hbad : |x| < q40 d (Nat.find H - 1 + 1)/2 := eq.symm ▸ ht
    have := Nat.find_min H (m := Nat.find H - 1) (by omega)
    exact this hbad

private theorem q57 (d : ℕ → ℝ) (x y : ℝ) (n : ℕ)
    (h : n = 0 ∨ q40 d n / 2 ≤ |x|) :
    0 ≤ 1 - Real.exp (-(q47 d (x-y) - q47 d x + q48 d x*y)) ∧
    1 - Real.exp (-(q47 d (x-y) - q47 d x + q48 d x*y)) ≤
      2*y^2 / q40 d n := by
  let u := q47 d (x-y) - q47 d x + q48 d x*y
  have ru := q42 d n
  have hr : 0 < q40 d n := by positivity
  have hu : 0 ≤ u := (q55 d x y 0 (by omega)).1
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  by_cases hy : |y| ≤ q40 d n / 4
  · have H (k : ℕ) (hk : k < n) : q40 d k + |y| ≤ |x| := by
      rcases n with _ | n
      · omega
      have hb := h.resolve_left (by omega)
      have := q44 d (show k ≤ n by omega)
      linarith [q43 d n]
    have hu' := (q55 d x y n H).2
    exact (by linarith [Real.add_one_le_exp (-u)] : 1 - Real.exp (-u) ≤ u).trans hu'
  · have hyy := mul_le_mul_of_nonneg_left (le_of_not_ge hy) (abs_nonneg y)
    have hyy' := mul_le_mul_of_nonneg_right (le_of_not_ge hy) (show 0 ≤ q40 d n/4 by positivity)
    apply (sub_le_self 1 (Real.exp_nonneg _)).trans
    apply (le_div_iff₀ hr).2
    rw [one_mul]
    rw [← sq, sq_abs] at hyy
    nlinarith only [hyy, hyy', mul_nonneg (show 0 ≤ q40 d n - 16 by linarith) hr.le]


private theorem q58 {k : ℝ → ℝ} (hk : Measurable k)
    (hdec : ∀ s : ℝ, ∃ B > 0, ∀ x : ℝ, |k x| ≤ B * Real.exp (-s * |x|))
    (s : ℝ) (j : ℕ) :
    Integrable (fun x => |k x| * Real.exp (s * |x|) * |x|^j) := by
  obtain ⟨B, hB, hD⟩ := hdec (s+2)
  refine (q16.const_mul (B * (j.factorial:ℝ))).mono' (by fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hp := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) j
  have hp' : |x| ^ j ≤ Real.exp |x| * j.factorial := (div_le_iff₀ (by positivity)).mp hp
  calc
    _ ≤ (B * Real.exp (-(s+2)*|x|)) * Real.exp (s*|x|) * (Real.exp |x| * j.factorial) := by
      gcongr
      exact hD x
    _ = _ := by
      rw [show (B * Real.exp (-(s+2)*|x|)) * Real.exp (s*|x|) * (Real.exp |x| * j.factorial)
        = (B * j.factorial) * (Real.exp (-(s+2)*|x|) * Real.exp (s*|x|) * Real.exp |x|) by ring]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

private theorem q59 (s : ℝ) :
    ∃ B > 0, ∀ x : ℝ, |q20 x| ≤ B * Real.exp (-s*|x|) := by
  obtain ⟨B,hB,h⟩ := q21 s
  exact ⟨B,hB,fun x => (abs_re_le_norm _).trans (h x)⟩

private theorem q60 : Continuous q20 :=
  continuous_re.comp q18

private theorem q61 : Integrable q20 := by
  have H := q58 q60.measurable q59 0 0
  simpa only [zero_mul, Real.exp_zero, pow_zero, mul_one, ← Real.norm_eq_abs, integrable_norm_iff
    q60.aestronglyMeasurable] using H

private noncomputable def q62 (d : ℕ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-q47 d x)

private theorem q63 (d : ℕ → ℝ) : Measurable (q62 d) :=
  (q51 d).neg.exp

private theorem q64 (d : ℕ → ℝ) (s : ℝ) :
    ∃ B > 0, ∀ x : ℝ, |q62 d x| ≤ B * Real.exp (-s*|x|) := by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  let C := ∑ k ∈ Finset.range n, q40 d k / 2
  refine ⟨Real.exp C, Real.exp_pos _, fun x => ?_⟩
  rw [q62, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have H := mul_le_mul_of_nonneg_right hn.le (abs_nonneg x)
  linarith only [q53 d x n, H]

private theorem q65 (d : ℕ → ℝ) : q47 d 0 = 0 := by
  simp [q47, q28, q27]

private theorem q66 (d : ℕ → ℝ) (x : ℝ) :
    q47 d x ≤ |q48 d x| * |x| := by
  have H := (q55 d x x 0 (by omega)).1
  rw [sub_self, q65] at H
  exact (by linarith only [H] : q47 d x ≤ q48 d x*x).trans
    (by rw [← abs_mul]; exact le_abs_self _)

open scoped Convolution

private noncomputable def q67 (f g : ℝ → ℝ) : ℝ → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ] g

private theorem q68 (f g : ℝ → ℝ) (x : ℝ) :
    q67 f g x = ∫ y, f y * g (x-y) := by
  simp [q67, convolution_def]

private theorem q69 {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (q67 f g) := hf.integrable_convolution _ hg

/-- A jump density with a slowly varying logarithmic slope makes the q7 kernel convolution
positive. On each band the q40 control the tangent error relative to the tilted mass and
make the convolved density dominate the negative part of the q7 kernel. -/
private theorem q70 :
    ∃ q : ℝ → ℝ, Measurable q ∧ (∀ x, 0 ≤ q x) ∧
      (∀ s : ℝ, ∃ B > 0, ∀ x : ℝ, |q x| ≤ B * Real.exp (-s*|x|)) ∧
      (∀ x, 0 ≤ q67 q20 q x) ∧
      ∀ x, 0 ≤ q20 x + q67 q20 q x := by
  let m (n : ℕ) := Real.exp (-(((n:ℝ)+2)/(2*π))^4)
  have hm (n : ℕ) : 0 < m n := Real.exp_pos _
  let W (n : ℕ) (y : ℝ) := |q20 y| * Real.exp (((n:ℝ)+2)*|y|) * |y|^2
  have WI (n : ℕ) : Integrable (W n) :=
    q58 q60.measurable
      q59 _ 2
  let J (n : ℕ) := ∫ y, W n y
  choose B hB hDec using fun n : ℕ => q59 ((n:ℝ)+3)
  let d (n : ℕ) := max (4*J n/m n) (2 * Real.log (2 * B n / m n))
  let p := q62 d
  let L := max 1 (2 * B 0 / m 0)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let q (x : ℝ) := L * p x
  refine ⟨q, (q63 d).const_mul L, (fun x => by
    dsimp [q, p, q62]; positivity), ?_, ?_⟩
  · intro s
    obtain ⟨C, hC, HC⟩ := q64 d s
    exact ⟨L*C, by positivity, fun x => by
      simpa only [q, p, abs_mul, abs_of_pos hL, mul_assoc] using
        mul_le_mul_of_nonneg_left (HC x) hL.le⟩
  have hconv (x : ℝ) : 0 ≤ q67 q20 q x ∧
      0 ≤ q20 x + q67 q20 q x := by
    obtain ⟨n, hn, hn'⟩ := q56 d x
    let s := q48 d x
    have hs : |s| ≤ (n:ℝ)+2 := q54 d x n hn
    have hi : Integrable (fun y => Real.exp (s*y) * q20 y) := by
      have H := (q22 s).re
      simpa only [RCLike.re_eq_complex_re, re_ofReal_mul, q20] using H
    have H0 : m n ≤ (∫ y, Real.exp (s*y) * q20 y) := by
      rw [q26, Real.exp_le_exp]
      apply neg_le_neg
      have hp : 0 < 2*π := by positivity
      have A : (|s|/(2*π))^4 ≤ ((((n:ℝ)+2)/(2*π))^4) :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hs hp.le) 4
      simpa only [div_pow, pow_abs, abs_of_nonneg (pow_nonneg (abs_nonneg s) 4),
        show |s^4| = s^4 from abs_of_nonneg (by positivity)] using A
    have hq (y : ℝ) : 0 < q y := by dsimp [q, p, q62]; positivity
    have hqp (y : ℝ) : q y ≤ L := by
      exact mul_le_of_le_one_right hL.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (q52 d y)))
    have hh : Integrable (fun y => q20 y * q (x-y)) := by
      apply (q61.norm.const_mul L).mono'
        (q60.measurable.mul
          ((q63 d).const_mul L |>.comp (by fun_prop))).aestronglyMeasurable
      filter_upwards with y
      change ‖q20 y * q (x-y)‖ ≤ L * ‖q20 y‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (hq _), mul_comm L]
      exact mul_le_mul_of_nonneg_left (hqp _) (abs_nonneg _)
    have hR : 0 < q40 d n := by have := q42 d n; positivity
    have hb (y : ℝ) :
        |q x * (Real.exp (s*y) * q20 y) - q20 y * q (x-y)| ≤
          (q x * (2 / q40 d n)) * W n y := by
      let u := q47 d (x-y) - q47 d x + s*y
      have E : q (x-y) = q x * Real.exp (s*y) * Real.exp (-u) := by
        dsimp [q, p, q62]
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [u]
        ring
      rw [E, show q x * (Real.exp (s*y) * q20 y) -
        q20 y * (q x * Real.exp (s*y) * Real.exp (-u)) =
          q x * q20 y * Real.exp (s*y) * (1 - Real.exp (-u)) by ring]
      rcases q57 d x y n hn' with ⟨h0,h1⟩
      change 0 ≤ 1 - Real.exp (-u) at h0
      change 1 - Real.exp (-u) ≤ _ at h1
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hq x),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg h0]
      calc
        _ ≤ q x * |q20 y| * Real.exp (s*y) * (2*y^2/q40 d n) := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (mul_nonneg (hq x).le (abs_nonneg _)) (Real.exp_nonneg _))
        _ ≤ q x * |q20 y| * Real.exp (((n:ℝ)+2)*|y|) * (2*y^2/q40 d n) := by
          have ht : s*y ≤ ((n:ℝ)+2)*|y| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht)
              (mul_nonneg (hq x).le (abs_nonneg _))) (by positivity)
        _ = _ := by dsimp [W]; rw [sq_abs]; ring
    have hErr : q x * (∫ y, Real.exp (s*y) * q20 y) - q67 q20 q x ≤
        (q x * (2 / q40 d n))*J n := by
      rw [q68, ← integral_const_mul, ← integral_sub (hi.const_mul _) hh,
        ← integral_const_mul]
      exact integral_mono ((hi.const_mul _).sub hh) ((WI n).const_mul _) fun y =>
        (le_abs_self _).trans (hb y)
    have hJ' : (2 / q40 d n) * J n ≤ m n / 2 := by
      have H : 4*J n/m n ≤ q40 d n := (le_max_left _ _).trans (q41 d n)
      have H' := (div_le_iff₀ (hm n)).mp H
      rw [div_mul_eq_mul_div, div_le_iff₀ hR]
      nlinarith only [H']
    have hLower : q x * (m n / 2) ≤ q67 q20 q x := by
      have hA := mul_le_mul_of_nonneg_left H0 (hq x).le
      have hC := mul_le_mul_of_nonneg_left hJ' (hq x).le
      linarith only [hErr, hA, hC, show q x * ((2 / q40 d n) * J n) =
        q x * (2 / q40 d n) * J n by ring]
    have hK : |q20 x| ≤ q x * (m n / 2) := by
      have H : q47 d x ≤ ((n:ℝ)+2)*|x| :=
        (q66 d x).trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
      have HD : |q20 x| ≤ (B n * Real.exp (-|x|)) * p x := by
        refine (hDec n x).trans ?_
        dsimp [p, q62]
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (hB n).le
        linarith only [H]
      have HS : B n * Real.exp (-|x|) ≤ L * (m n / 2) := by
        rcases hn' with rfl | hh
        · calc
            _ ≤ B 0 := mul_le_of_le_one_right (hB 0).le
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
            _ ≤ _ := by
              have HE : 2 * B 0 / m 0 ≤ L := le_max_right _ _
              have H' := (div_le_iff₀ (hm 0)).mp HE
              linarith only [H']
        have hbr : 2 * Real.log (2 * B n / m n) ≤ q40 d n :=
          (le_max_right _ _).trans (q41 d n)
        have hlog : Real.log (2 * B n / m n) ≤ |x| := by linarith
        have HE := Real.exp_le_exp.mpr (neg_le_neg hlog)
        rw [Real.exp_neg (Real.log _), Real.exp_log (div_pos (mul_pos (by norm_num) (hB n)) (hm n))] at HE
        calc
          _ ≤ B n * (2 * B n / m n)⁻¹ := mul_le_mul_of_nonneg_left HE (hB n).le
          _ = m n/2 := by field_simp [(hB n).ne']
          _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
      exact HD.trans (by
        dsimp [q]
        rw [mul_right_comm L]
        exact mul_le_mul_of_nonneg_right HS (Real.exp_nonneg _))
    exact ⟨(mul_nonneg (hq x).le (by positivity)).trans hLower,
      by linarith only [hLower, hK, neg_le_abs (q20 x)]⟩
  exact ⟨fun x => (hconv x).1, fun x => (hconv x).2⟩


open scoped ENNReal
open ProbabilityTheory

private noncomputable def q71 (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

private theorem q72 {f : ℝ → ℝ} (hf : Integrable f) :
    IsFiniteMeasure (q71 f) := by
  refine ⟨?_⟩
  rw [q71, withDensity_apply _ MeasurableSet.univ]
  simpa only [Measure.restrict_univ] using hf.lintegral_lt_top

private theorem q73 {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hn : ∀ x, 0 ≤ f x) (g : ℝ → ℂ) :
    (∫ x, g x ∂q71 f) = ∫ x, (f x : ℂ) * g x := by
  rw [q71, integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), Complex.real_smul]

private theorem q74 (f : ℝ → ℝ) (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (t : ℝ) : charFun (q71 f) t =
      𝓕 (fun x => (f x : ℂ)) (-t/(2*π)) := by
  rw [charFun_apply_real, q73 hf.aemeasurable hn,
    Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem q75 {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    𝓕 (fun x => (q67 f g x : ℂ)) t =
      𝓕 (fun x => (f x : ℂ)) t * 𝓕 (fun x => (g x : ℂ)) t := by
  have E : (fun x => (q67 f g x : ℂ)) =
      (fun x => (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => (g x : ℂ)) := by
    funext x
    rw [q68, ← integral_complex_ofReal, convolution_def]
    simp [ofReal_mul]
  rw [E]
  exact Real.fourier_mul_convolution_eq hf.ofReal hg.ofReal t

private theorem q76 {f : ℝ → ℂ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (↑(-2*π*x*t)*I) * f x) := by
  refine hf.norm.mono' ((by fun_prop : Continuous (fun x : ℝ =>
    Complex.exp (↑(-2*π*x*t)*I))).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simp only [norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    zero_mul, sub_zero, Real.exp_zero, one_mul, le_refl]

private theorem q77 {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (t : ℝ) :
    𝓕 (fun x => f x + g x) t = 𝓕 f t + 𝓕 g t := by
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, mul_add]
  exact integral_add (q76 hf t) (q76 hg t)

private theorem q78 (t : ℝ) :
    𝓕 (fun x => (q20 x : ℂ)) t = q7 t := by
  have E : (fun x => (q20 x : ℂ)) = q17 :=
    funext q19
  rw [E, q17, ← neg_neg t, ← fourierInv_eq_fourier_neg]
  have H := congrFun ((q24 0).fourierInv_fourier_eq
    (q12 0) (q23 0)) (-t)
  rw [H]
  simp only [q8, ofReal_neg, ofReal_zero, zero_mul, add_zero, q7]
  congr 1
  ring

private theorem q79 {q : ℝ → ℝ} (hm : Measurable q)
    (hn : ∀ x, 0 ≤ q x)
    (hd : ∀ s : ℝ, ∃ B > 0, ∀ x, |q x| ≤ B * Real.exp (-s * |x|))
    (s : ℝ) : Integrable (fun x : ℝ => Real.exp (s*x)) (q71 q) := by
  apply (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  have H := q58 hm hd |s| 0
  refine H.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, pow_zero, mul_one]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : s*x ≤ |s| * |x| := (le_abs_self _).trans_eq (abs_mul _ _)
  gcongr

private theorem q80 (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp ((t:ℂ)*x*I)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_exp, mul_re]

private theorem q81 (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (t : ℝ) : charFun (μ + ν) t = charFun μ t + charFun ν t := by
  simp_rw [charFun_apply_real]
  exact integral_add_measure (q80 μ t) (q80 ν t)

private theorem q82 (μ : Measure ℝ) (c : ℝ≥0∞) (t : ℝ) :
    charFun (c • μ) t = (c.toReal : ℂ) * charFun μ t := by
  simp only [charFun_apply_real, integral_smul_measure, Complex.real_smul]

private theorem q83 (μ ν : Measure ℝ) [SFinite ν] :
    (μ.conv ν) Set.univ = μ Set.univ * ν Set.univ := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp [← Set.univ_prod_univ, Measure.prod_prod]

private theorem q84 (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    convPow μ n Set.univ = μ Set.univ ^ n := by
  induction n with
  | zero => simp [convPow]
  | succ n ih => rw [convPow, q83, ih, pow_succ]

/-- The convolution exponential after removing its terms of degree zero and one and
factoring out one convolution with the jump measure. -/
private noncomputable def q85 (ρ : Measure ℝ) : Measure ℝ :=
  Measure.sum (fun n : ℕ => ENNReal.ofReal ((1:ℝ) / (n+2).factorial) • convPow ρ (n+1))

private theorem q86 (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (q85 ρ) := by
  let m := ρ.real Set.univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hM : ρ Set.univ = ENNReal.ofReal m := (ENNReal.ofReal_toReal
    (measure_lt_top ρ Set.univ).ne).symm
  have hterm (n : ℕ) : 0 ≤ m^(n+1) / (n+2).factorial := by positivity
  have S : Summable (fun n : ℕ => m^(n+1) / ((n+2).factorial:ℝ)) := by
    refine Summable.of_nonneg_of_le hterm (fun n => ?_)
      (((summable_nat_add_iff 1).2 (NormedSpace.expSeries_div_hasSum_exp m).summable))
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le (by omega : n+1 ≤ n+2)
  refine ⟨?_⟩
  rw [q85, Measure.sum_apply _ MeasurableSet.univ]
  have E (n : ℕ) :
      (ENNReal.ofReal ((1:ℝ) / (n+2).factorial) • convPow ρ (n+1)) Set.univ =
        ENNReal.ofReal (m^(n+1) / ((n+2).factorial:ℝ)) := by
    rw [Measure.smul_apply, smul_eq_mul, q84, hM, ← ENNReal.ofReal_pow hm,
      ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
  simp_rw [E]
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm S]
  exact ENNReal.ofReal_lt_top

private theorem q87 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (t : ℝ) :
    charFun (q85 ρ) t =
      ∑' n : ℕ, (charFun ρ t)^(n+1) / ((n+2).factorial : ℂ) := by
  let := q86 ρ
  have hi := q80 (q85 ρ) t
  rw [charFun_apply_real, q85, integral_sum_measure hi]
  apply tsum_congr
  intro n
  rw [← charFun_apply_real, q82, ENNReal.toReal_ofReal (by positivity),
    q1, ofReal_div, ofReal_one, ofReal_natCast, one_div_mul_eq_div]

private theorem q88 (z : ℂ) :
    1 + z + z * (∑' n : ℕ, z^(n+1) / ((n+2).factorial : ℂ)) = Complex.exp z := by
  have H := NormedSpace.expSeries_div_hasSum_exp z
  rw [Complex.exp_eq_exp_ℂ, ← H.tsum_eq, ← H.summable.sum_add_tsum_nat_add 2, ← tsum_mul_left]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
  norm_num
  congr 1
  funext n
  rw [← mul_div_assoc, ← pow_succ']

private theorem q89 :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      (∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧ ∀ t : ℝ, F t = charFun μ t) ∧
        ∀ t : ℝ, ‖charFun μ t‖ ≤ Real.exp (-(1/(2*π)^4) * t^4) := by
  obtain ⟨q,hqm,hq,hd,hpq,hkq⟩ := q70
  have hqi : Integrable q := by
    have H := q58 hqm hd 0 0
    simpa only [zero_mul, Real.exp_zero, pow_zero, mul_one, ← Real.norm_eq_abs,
      integrable_norm_iff hqm.aestronglyMeasurable] using H
  let ρ := q71 q
  let : IsFiniteMeasure ρ := q72 hqi
  let p := q67 q20 q
  have hpi : Integrable p := q69 q61 hqi
  let k₁ := q71 (fun x => q20 x + p x)
  let k₂ := q71 p
  let : IsFiniteMeasure k₁ := q72 (q61.add hpi)
  let : IsFiniteMeasure k₂ := q72 hpi
  let : IsFiniteMeasure (q85 ρ) := q86 ρ
  let m := ρ.real Set.univ
  let μ : Measure ℝ := ENNReal.ofReal (Real.exp (-m)) • (k₁ + k₂.conv (q85 ρ))
  have hEven (x : ℝ) : q7 (-x : ℝ) = q7 x := by
    simp only [ofReal_neg, q7]
    congr 1
    ring
  have hformula (t : ℝ) :
      charFun μ t = q7 (t/(2*π) : ℝ) * Complex.exp (charFun ρ t - (m:ℂ)) := by
    have H₂ : charFun k₂ t = q7 (t/(2*π) : ℝ) * charFun ρ t := by
      dsimp only [k₂]
      rw [q74 _ hpi hpq, q75 q61 hqi,
        q78]
      dsimp only [ρ]
      rw [q74 _ hqi hq]
      rw [neg_div, hEven]
    have H₁ : charFun k₁ t = q7 (t/(2*π) : ℝ) + charFun k₂ t := by
      change charFun (q71 (q20 + p)) t = _
      rw [q74 _ (q61.add hpi) hkq]
      simp only [Pi.add_apply, ofReal_add]
      refine (q77 q61.ofReal hpi.ofReal
        (-t / (2 * π))).trans ?_
      change 𝓕 (fun x => (q20 x : ℂ)) (-t / (2*π)) +
        𝓕 (fun x => (p x : ℂ)) (-t / (2*π)) = _
      rw [q78]
      dsimp only [k₂]
      rw [q74 _ hpi hpq]
      rw [neg_div, hEven]
    dsimp only [μ]
    rw [q82, ENNReal.toReal_ofReal (Real.exp_nonneg _), q81,
      charFun_conv, H₁, H₂, q87]
    rw [show ∀ a b c : ℂ, a + a*b + a*b*c = a*(1+b+b*c) by intros; ring,
      q88, sub_eq_add_neg, Complex.exp_add, ofReal_exp, ofReal_neg]
    ring
  have hm : charFun μ 0 = 1 := by simp [hformula, q7, m]
  have hμ : IsProbabilityMeasure μ := by
    apply isProbabilityMeasure_iff_real.mpr
    rw [charFun_zero] at hm
    exact_mod_cast hm

  let G (z : ℂ) := complexMGF id ρ (z*I)
  have hG : Differentiable ℂ G := by
    have hM : integrableExpSet id ρ = Set.univ :=
      Set.eq_univ_of_forall (fun s => q79 hqm hq hd s)
    have hE : Differentiable ℂ (complexMGF id ρ) := by
      intro z
      exact (hasDerivAt_complexMGF (by simp [hM])).differentiableAt
    exact hE.comp (by fun_prop)
  have hGreal (t : ℝ) : G t = charFun ρ t := by
    dsimp only [G]
    rw [complexMGF, charFun_apply_real]
    congr with x
    dsimp
    congr 1
    ring
  let F (z : ℂ) := q7 (z/(2*π)) * Complex.exp (G z - (m:ℂ))
  refine ⟨μ, hμ, ⟨F, ?_, ?_, ?_⟩, ?_⟩
  · have hQ : Differentiable ℂ (fun z : ℂ => q7 (z/(2*π))) := by
      unfold q7
      fun_prop
    exact hQ.mul (hG.sub (differentiable_const _)).cexp
  · intro z
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  · intro t
    dsimp only [F]
    rw [hGreal, hformula]
    push_cast
    rfl
  · intro t
    rw [hformula, norm_mul, norm_exp, q7, norm_exp]
    have H : (charFun ρ t).re ≤ m := (re_le_norm _).trans (norm_charFun_le t)
    apply (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by
      simp only [sub_re, ofReal_re]; linarith only [H]))).trans_eq
    congr 1
    rw [← ofReal_pow, ← ofReal_neg, ofReal_re, div_pow]
    ring

end OMA.Mo498443

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498443.main) := by
  intro h
  obtain ⟨μ, hμ, he, hf⟩ := Mo498443.q89
  let := hμ
  exact Mo498443.q6 _ (by positivity : 0 < 1 / (2 * Real.pi)^4) hf (h μ he)
