/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 8b8a80abf10969387e5df6c66dad6a6a0babe5bd).
Proof from @romechenko (PR #187172, commit 8e086508416c3a1024c46be3acc6f44327ff8d2c).
Source: https://github.com/romechenko/open-math-agents/blob/8e086508416c3a1024c46be3acc6f44327ff8d2c/proofs/oeis-a279613.lean
Changes: omitted unused section instances, added source attribution, and normalized line endings.
-/

import OMAStatements.S_oeis_a279613

/-!
# Oscillatory asymptotic for A279613

The sequence is the Taylor coefficient sequence of the cube of a normalized
second-order solution. The proof matches the solution at its two conjugate
singularities, rules out vanishing connection coefficients using exact
convergence radii, and bounds the subtracted remainder by integration by parts
on the circle of convergence.
-/

section

namespace LevelSeven

open Filter
open scoped Topology

private lemma log_remainder {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |x + Real.log (1 - x)| ≤ 2 * |x| ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (lt_of_le_of_lt hx (by norm_num)) 1
  norm_num at h
  rw [← sq_abs x] at h
  refine h.trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith [mul_nonneg (sq_nonneg |x|) (show 0 ≤ 1 - 2 * |x| by linarith)]

private noncomputable def ratioLog (a : ℝ) (n : ℕ) : ℝ :=
  let x := 1 / ((n : ℝ) + 2)
  a * Real.log (1 + x) + Real.log (1 - a * x)

private lemma abs_ratioLog_le {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (n : ℕ) :
    |ratioLog a n| ≤ 4 * (1 / ((n : ℝ) + 2) ^ 2) := by
  let x := 1 / ((n : ℝ) + 2)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx₂ : x ≤ 1 / 2 := by
    dsimp [x]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hax : 0 ≤ a * x := mul_nonneg ha.le hx
  have hax₂ : a * x ≤ x := mul_le_of_le_one_left hx ha₁.le
  have hm := log_remainder (x := -x) (by simpa [abs_of_nonneg hx] using hx₂)
  have hp := log_remainder (x := a * x) (by rw [abs_of_nonneg hax]; exact hax₂.trans hx₂)
  rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hx] at hm
  rw [abs_of_nonneg hax] at hp
  calc
    |ratioLog a n| = |a * (-x + Real.log (1 + x)) + (a * x + Real.log (1 - a * x))| := by
      unfold ratioLog
      congr 1
      ring
    _ ≤ |a * (-x + Real.log (1 + x))| + |a * x + Real.log (1 - a * x)| := abs_add_le _ _
    _ ≤ a * (2 * x ^ 2) + 2 * (a * x) ^ 2 := by
      rw [abs_mul, abs_of_pos ha]
      exact add_le_add (mul_le_mul_of_nonneg_left hm ha.le) hp
    _ ≤ 2 * x ^ 2 + 2 * x ^ 2 := by
      exact add_le_add (mul_le_of_le_one_left (by positivity) ha₁.le)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hax hax₂ 2) (by norm_num))
    _ = 4 * (1 / ((n : ℝ) + 2) ^ 2) := by
      dsimp [x]
      rw [one_div_pow]
      ring

private lemma summable_ratioLog {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    Summable (ratioLog a) := by
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow).2 (by decide)
  have hs := ((summable_nat_add_iff 2).2 hp).mul_left (4 : ℝ)
  apply Summable.of_norm_bounded hs
  intro n
  simpa only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_ofNat] using abs_ratioLog_le ha ha₁ n

/-- A sequence obeying the normalized binomial coefficient ratio has a
strictly positive limit if all its terms are positive. -/
theorem tendsto_pos_of_binomial_ratio {a : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (u : ℕ → ℝ) (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, u (n + 1) =
      u n * ((1 + 1 / ((n : ℝ) + 2)) ^ a * (1 - a * (1 / ((n : ℝ) + 2))))) :
    ∃ L : ℝ, 0 < L ∧ Tendsto u atTop (𝓝 L) := by
  have hlog (n : ℕ) : Real.log (u (n + 1)) = Real.log (u n) + ratioLog a n := by
    have hm : 0 < (n : ℝ) + 2 := by positivity
    have hp : 0 < 1 + 1 / ((n : ℝ) + 2) := by positivity
    have hq : 0 < 1 - a * (1 / ((n : ℝ) + 2)) := by
      rw [mul_one_div, sub_pos, div_lt_iff₀ hm, one_mul]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hr := Real.rpow_pos_of_pos hp a
    rw [hstep n, Real.log_mul (hu n).ne' (mul_pos hr hq).ne',
      Real.log_mul hr.ne' hq.ne', Real.log_rpow hp]
    rfl
  have hprefix (n : ℕ) : Real.log (u n) =
      Real.log (u 0) + ∑ i ∈ Finset.range n, ratioLog a i := by
    induction n with
    | zero => simp
    | succ n ih => rw [hlog, ih, Finset.sum_range_succ, add_assoc]
  let limit := Real.log (u 0) + ∑' n, ratioLog a n
  have hlim : Tendsto (fun n => Real.log (u n)) atTop (𝓝 limit) := by
    rw [funext hprefix]
    exact tendsto_const_nhds.add (summable_ratioLog ha ha₁).hasSum.tendsto_sum_nat
  refine ⟨Real.exp limit, Real.exp_pos _, ?_⟩
  have hExp : Tendsto (fun n => Real.exp (Real.log (u n))) atTop (𝓝 (Real.exp limit)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlim
  simpa only [Real.exp_log (hu _)] using hExp


noncomputable def signedBinomial (a : ℝ) (n : ℕ) : ℝ := (-1) ^ n * Ring.choose a n

theorem signedBinomial_succ (a : ℝ) (n : ℕ) :
    signedBinomial a (n + 1) = signedBinomial a n * ((n : ℝ) - a) / ((n : ℝ) + 1) := by
  have h := Ring.choose_smul_choose a (n := n + 1) (k := n) (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul, Nat.cast_succ] at h
  unfold signedBinomial
  rw [pow_succ, eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)]
  linear_combination -((-1 : ℝ) ^ n) * h

theorem signedBinomial_succ_neg {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (n : ℕ) :
    signedBinomial a (n + 1) < 0 := by
  induction n with
  | zero => simpa [signedBinomial] using neg_lt_zero.mpr ha
  | succ n ih =>
    rw [signedBinomial_succ]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ih (by push_cast; linarith)) (by positivity)

/-- The coefficients of `(1 - z)^a` have a strictly negative normalized limit. -/
theorem signedBinomial_normalized_limit {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    ∃ L : ℝ, L < 0 ∧ Tendsto
      (fun n : ℕ => ((n : ℝ) + 2) ^ (a + 1) * signedBinomial a (n + 2)) atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun n => ((n : ℝ) + 2) ^ (a + 1) * -signedBinomial a (n + 2)
  have hu (n : ℕ) : 0 < u n :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (neg_pos.mpr (signedBinomial_succ_neg ha ha₁ (n + 1)))
  have hstep (n : ℕ) : u (n + 1) =
      u n * ((1 + 1 / ((n : ℝ) + 2)) ^ a * (1 - a * (1 / ((n : ℝ) + 2)))) := by
    let x : ℝ := (n : ℝ) + 2
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < 1 + 1 / x := by positivity
    have heq : x + 1 = x * (1 + 1 / x) := by field_simp [hx.ne']
    dsimp [u]
    push_cast
    rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 2 + 1 by ring]
    change (x + 1) ^ (a + 1) * -signedBinomial a (n + 2 + 1) = _
    rw [signedBinomial_succ]
    push_cast
    change (x + 1) ^ (a + 1) * -(signedBinomial a (n + 2) * (x - a) / (x + 1)) =
      x ^ (a + 1) * -signedBinomial a (n + 2) * ((1 + 1 / x) ^ a * (1 - a * (1 / x)))
    rw [heq, Real.mul_rpow hx.le hx'.le, Real.rpow_add hx', Real.rpow_one]
    field_simp [hx.ne', hx'.ne']
  obtain ⟨L, hL, hlim⟩ := tendsto_pos_of_binomial_ratio ha ha₁ u hu hstep
  refine ⟨-L, neg_lt_zero.mpr hL, ?_⟩
  simpa [u] using hlim.neg


theorem signedBinomial_normalized_limit_full {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    ∃ L : ℝ, L < 0 ∧ Tendsto
      (fun n : ℕ => (n : ℝ) ^ (a + 1) * signedBinomial a n) atTop (𝓝 L) := by
  obtain ⟨L, hL, h⟩ := signedBinomial_normalized_limit ha ha₁
  refine ⟨L, hL, (tendsto_add_atTop_iff_nat 2).mp ?_⟩
  simpa only [Nat.cast_add, Nat.cast_ofNat] using h

theorem signedBinomial_one_third_scaled :
    ∃ L : ℝ, L < 0 ∧ Tendsto
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ) * signedBinomial (1 / 3) n) atTop (𝓝 L) := by
  simpa only [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num] using
    (signedBinomial_normalized_limit_full (show (0 : ℝ) < 1 / 3 by norm_num)
      (show (1 / 3 : ℝ) < 1 by norm_num))

theorem signedBinomial_two_thirds_negligible :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ) * signedBinomial (2 / 3) n) atTop (𝓝 0) := by
  obtain ⟨L, _, h⟩ := signedBinomial_normalized_limit_full
    (show (0 : ℝ) < 2 / 3 by norm_num) (show (2 / 3 : ℝ) < 1 by norm_num)
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp tendsto_natCast_atTop_atTop
  rw [show (2 / 3 : ℝ) + 1 = (5 / 3 : ℝ) by norm_num] at h
  have ht := hs.mul h
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change (n : ℝ) ^ (-(1 / 3) : ℝ) * ((n : ℝ) ^ (5 / 3 : ℝ) * signedBinomial (2 / 3) n) =
    (n : ℝ) ^ (4 / 3 : ℝ) * signedBinomial (2 / 3) n
  rw [← mul_assoc, ← Real.rpow_add hn', show -(1 / 3 : ℝ) + 5 / 3 = 4 / 3 by norm_num]


/-- The Taylor coefficient of the fractional power used at a singularity
is the signed binomial coefficient times the inverse radius to power `n`. -/
theorem fractional_power_taylor_coefficient (a : ℝ) (ρ : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => (1 - z / ρ) ^ (a : ℂ)) 0 / (n.factorial : ℂ) =
      (signedBinomial a n : ℂ) * ρ⁻¹ ^ n := by
  let L : ℂ →L[ℂ] ℂ := (-ρ⁻¹) • ContinuousLinearMap.id ℂ ℂ
  have h : HasFPowerSeriesAt (fun z : ℂ => (1 + z) ^ (a : ℂ))
      (binomialSeries ℂ (a : ℂ)) (L 0) := by
    rw [map_zero]
    exact Complex.one_add_cpow_hasFPowerSeriesAt_zero
  obtain ⟨r, hr⟩ := h.compContinuousLinearMap (u := L)
  have hfunction : (fun z : ℂ => (1 + L z) ^ (a : ℂ)) =
      fun z : ℂ => (1 - z / ρ) ^ (a : ℂ) := by
    funext z
    congr 1
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [div_eq_mul_inv]
    ring
  change HasFPowerSeriesOnBall (fun z : ℂ => (1 + L z) ^ (a : ℂ)) _ _ _ at hr
  rw [hfunction] at hr
  have hc := hr.factorial_smul (1 : ℂ) n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hc
  have hv : ((binomialSeries ℂ (a : ℂ)).compContinuousLinearMap L n) (fun _ => 1) =
      (signedBinomial a n : ℂ) * ρ⁻¹ ^ n := by
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    change (FormalMultilinearSeries.ofScalars ℂ (fun k => Ring.choose (a : ℂ) k) n)
      (fun _ => L 1) = _
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, signedBinomial,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_choose]
    rw [show -ρ⁻¹ = (-1 : ℂ) * ρ⁻¹ by ring, mul_pow]
    ring
  rw [← hc, hv, nsmul_eq_mul]
  have hfact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hfact]


end LevelSeven

end

section

open Filter
open scoped Topology

namespace LevelSeven

private theorem analytic_zero_of_derivatives {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (h : ∀ n, iteratedDeriv n f z = 0) : f =ᶠ[𝓝 z] 0 := by
  obtain ⟨r, hr⟩ := hf.hasFPowerSeriesAt
  have hp : FormalMultilinearSeries.ofScalars ℂ
      (fun n => iteratedDeriv n f z / (n.factorial : ℂ)) = 0 := by
    ext n
    simp [FormalMultilinearSeries.ofScalars, h]
  rw [hp] at hr
  filter_upwards [Metric.eball_mem_nhds z hr.r_pos] with w hw
  have hw' : w - z ∈ Metric.eball (0 : ℂ) r := by
    simpa only [Metric.mem_eball, edist_dist, dist_eq_norm, sub_zero] using hw
  have hs := hr.hasSum hw'
  rw [show z + (w - z) = w by ring] at hs
  simpa using hs.tsum_eq.symm

/-- A solution of a second-order linear holomorphic equation at an ordinary
point vanishes locally if its value and first derivative vanish there. -/
theorem analytic_second_order_zero_of_initial_zero {a b c f : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) (hc : AnalyticAt ℂ c z)
    (hf : AnalyticAt ℂ f z) (ha₀ : a z ≠ 0)
    (heq : (a * deriv (deriv f) + b * deriv f + c * f) =ᶠ[𝓝 z] 0)
    (hf₀ : f z = 0) (hf₁ : deriv f z = 0) : f =ᶠ[𝓝 z] 0 := by
  apply analytic_zero_of_derivatives hf
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | n
    · simpa using hf₀
    · simpa using hf₁
    have hshift (k : ℕ) : iteratedDeriv k (deriv f) z = iteratedDeriv (k + 1) f z := by
      rw [iteratedDeriv_succ']
    have hshift₂ (k : ℕ) : iteratedDeriv k (deriv (deriv f)) z = iteratedDeriv (k + 2) f z := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hZero (k : ℕ) (hk : k < n + 2) : iteratedDeriv k f z = 0 := ih k hk
    have hEq := heq.iteratedDeriv_eq n
    have ha' := ha.mul hf.deriv.deriv
    have hb' := hb.mul hf.deriv
    have hc' := hc.mul hf
    rw [iteratedDeriv_add (ha'.add hb').contDiffAt hc'.contDiffAt,
      iteratedDeriv_add ha'.contDiffAt hb'.contDiffAt,
      iteratedDeriv_mul ha.contDiffAt hf.deriv.deriv.contDiffAt,
      iteratedDeriv_mul hb.contDiffAt hf.deriv.contDiffAt,
      iteratedDeriv_mul hc.contDiffAt hf.contDiffAt] at hEq
    have hA : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i a z *
        iteratedDeriv (n - i) (deriv (deriv f)) z) = a z * iteratedDeriv (n + 2) f z := by
      rw [Finset.sum_eq_single 0]
      · simp [hshift₂]
      · intro k hk hk₀
        have hk' := Finset.mem_range.mp hk
        rw [hshift₂, hZero (n - k + 2) (by omega), mul_zero]
      · intro hn
        exact (hn (Finset.mem_range.mpr (Nat.succ_pos n))).elim
    have hB : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i b z *
        iteratedDeriv (n - i) (deriv f) z) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hshift, hZero (n - i + 1) (by omega), mul_zero]
    have hC : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i c z *
        iteratedDeriv (n - i) f z) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hZero (n - i) (by omega), mul_zero]
    rw [hA, hB, hC, add_zero, add_zero] at hEq
    have hConst : iteratedDeriv n (0 : ℂ → ℂ) z = 0 := by
      change iteratedDeriv n (fun _ : ℂ => (0 : ℂ)) z = 0
      simp
    rw [hConst] at hEq
    exact (mul_eq_zero.mp hEq).resolve_left ha₀


/-- At an ordinary point, a nonzero Wronskian lets two local solutions
span all other holomorphic solutions. -/
theorem analytic_second_order_match {a b c f g y : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) (hc : AnalyticAt ℂ c z) (ha₀ : a z ≠ 0)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (hy : AnalyticAt ℂ y z)
    (heqf : (a * deriv (deriv f) + b * deriv f + c * f) =ᶠ[𝓝 z] 0)
    (heqg : (a * deriv (deriv g) + b * deriv g + c * g) =ᶠ[𝓝 z] 0)
    (heqy : (a * deriv (deriv y) + b * deriv y + c * y) =ᶠ[𝓝 z] 0)
    (hW : f z * deriv g z - deriv f z * g z ≠ 0) :
    ∃ α β : ℂ, y =ᶠ[𝓝 z] fun w => α * f w + β * g w := by
  let W := f z * deriv g z - deriv f z * g z
  let α := (y z * deriv g z - deriv y z * g z) / W
  let β := (f z * deriv y z - deriv f z * y z) / W
  let L := fun (U V T : ℂ → ℂ) => U - (fun w => α * V w) - (fun w => β * T w)
  let d := L y f g
  have hd : AnalyticAt ℂ d z :=
    (hy.sub (analyticAt_const.mul hf)).sub (analyticAt_const.mul hg)
  have hDeriv {U V T : ℂ → ℂ} (hu : AnalyticAt ℂ U z) (hv : AnalyticAt ℂ V z)
      (ht : AnalyticAt ℂ T z) : deriv (L U V T) =ᶠ[𝓝 z] L (deriv U) (deriv V) (deriv T) := by
    filter_upwards [hu.eventually_analyticAt, hv.eventually_analyticAt, ht.eventually_analyticAt] with w hU hV hT
    have hV' : AnalyticAt ℂ (fun t => α * V t) w := analyticAt_const.mul hV
    have hT' : AnalyticAt ℂ (fun t => β * T t) w := analyticAt_const.mul hT
    unfold L
    rw [deriv_sub (hU.sub hV').differentiableAt hT'.differentiableAt,
      deriv_sub hU.differentiableAt hV'.differentiableAt, deriv_const_mul_field,
      deriv_const_mul_field]
    rfl
  have hD : deriv d =ᶠ[𝓝 z] L (deriv y) (deriv f) (deriv g) := hDeriv hy hf hg
  have hD₂ : deriv (deriv d) =ᶠ[𝓝 z] L (deriv (deriv y)) (deriv (deriv f)) (deriv (deriv g)) := by
    filter_upwards [hD.eventually_nhds, hDeriv hy.deriv hf.deriv hg.deriv] with w h₁ h₂
    exact (Filter.EventuallyEq.deriv_eq h₁).trans h₂
  have hz₀ : d z = 0 := by
    dsimp [d, L, α, β]
    field_simp [show W ≠ 0 from hW]
    dsimp [W]
    ring
  have hz₁ : deriv d z = 0 := by
    rw [hD.eq_of_nhds]
    dsimp [L, α, β]
    field_simp [show W ≠ 0 from hW]
    dsimp [W]
    ring
  have hdeq : (a * deriv (deriv d) + b * deriv d + c * d) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hD, hD₂, heqf, heqg, heqy] with w h₁ h₂ ef eg ey
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at ef eg ey ⊢
    rw [h₁, h₂]
    simp only [d, L, Pi.sub_apply]
    linear_combination ey - α * ef - β * eg
  have hzero := analytic_second_order_zero_of_initial_zero ha hb hc hd ha₀ hdeq hz₀ hz₁
  refine ⟨α, β, ?_⟩
  filter_upwards [hzero] with w hw
  simp only [d, L, Pi.sub_apply, Pi.zero_apply] at hw
  linear_combination hw


end LevelSeven

end

section

open scoped PowerSeries Topology
open Filter

namespace LevelSeven

/-- The scalar Taylor coefficients of a complex analytic germ as a formal series. -/
noncomputable def analyticTaylor (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

@[simp] theorem coeff_analyticTaylor (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylor f) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk _ _

theorem analyticTaylor_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylor (f + g) = analyticTaylor f + analyticTaylor g := by
  ext n
  simp only [map_add, coeff_analyticTaylor, ← add_div]
  rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt]

theorem analyticTaylor_const_mul (c : ℂ) (f : ℂ → ℂ) :
    analyticTaylor (fun z => c * f z) = PowerSeries.C c * analyticTaylor f := by
  ext n
  simp only [coeff_analyticTaylor, PowerSeries.coeff_C_mul, iteratedDeriv_const_mul_field]
  ring

theorem analyticTaylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylor (f * g) = analyticTaylor f * analyticTaylor g := by
  ext n
  rw [coeff_analyticTaylor, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [coeff_analyticTaylor]
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hc : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hi₀ : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hi₁ : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - i)
  field_simp [hn, hi₀, hi₁]
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0) * hc

theorem analyticTaylor_deriv (f : ℂ → ℂ) :
    analyticTaylor (deriv f) = PowerSeries.derivative ℂ (analyticTaylor f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_analyticTaylor, coeff_analyticTaylor,
    ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h₁ : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h₂ : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [h₁, h₂]

theorem analyticTaylor_pow_mul (m : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    analyticTaylor (fun z => z ^ m * f z) = PowerSeries.X ^ m * analyticTaylor f := by
  ext n
  rw [coeff_analyticTaylor, PowerSeries.coeff_X_pow_mul', iteratedDeriv_fun_mul
    (show ContDiffAt ℂ n (fun z : ℂ => z ^ m) 0 by fun_prop) hf.contDiffAt]
  simp only [iteratedDeriv_fun_pow_zero]
  split_ifs with hm
  · rw [Finset.sum_eq_single m]
    · rw [if_pos rfl, coeff_analyticTaylor]
      have hf₁ : ((n - m).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hf₂ : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hc : (n.choose m : ℂ) * (m.factorial : ℂ) * ((n - m).factorial : ℂ) = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
      field_simp [hf₁, hf₂]
      linear_combination iteratedDeriv (n - m) f 0 * hc
    · intro k _ hk
      simp only [if_neg hk, Nat.cast_zero, mul_zero, zero_mul]
    · intro hbad
      exact (hbad (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).elim
  · rw [Finset.sum_eq_zero, zero_div]
    intro k hk
    have hkm : k ≠ m := fun he => hm (he ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    simp only [if_neg hkm, Nat.cast_zero, mul_zero, zero_mul]

noncomputable def analyticEuler (f : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv f z

theorem analytic_analyticEuler {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (analyticEuler f) 0 := analyticAt_id.mul hf.deriv

theorem analyticTaylor_analyticEuler {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    analyticTaylor (analyticEuler f) = PowerSeries.X * PowerSeries.derivative ℂ (analyticTaylor f) := by
  have he := analyticTaylor_pow_mul 1 hf.deriv
  simp only [pow_one, analyticTaylor_deriv] at he
  exact he

theorem powerSeries_map_derivative {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (PowerSeries.derivative R f) = PowerSeries.derivative S (PowerSeries.map φ f) := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one]

theorem powerSeries_map_X_derivative {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (PowerSeries.X * PowerSeries.derivative R f) =
      PowerSeries.X * PowerSeries.derivative S (PowerSeries.map φ f) := by
  rw [map_mul, PowerSeries.map_X, powerSeries_map_derivative]

theorem analyticTaylor_of_scalars_series {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0) :
    analyticTaylor f = PowerSeries.mk c := by
  ext n
  rw [coeff_analyticTaylor, PowerSeries.coeff_mk]
  obtain ⟨_, hr⟩ := h
  have hh := hr.factorial_smul (1 : ℂ) n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at hh
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [← hh, mul_comm, mul_div_cancel_right₀ _ hn]

theorem analytic_eq_zero_of_analyticTaylor_eq_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hzero : analyticTaylor f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr⟩ := hf.hasFPowerSeriesAt
  have hc (n : ℕ) : iteratedDeriv n f 0 / (n.factorial : ℂ) = 0 := by
    simpa only [coeff_analyticTaylor, map_zero] using
      congrArg (PowerSeries.coeff n) hzero
  have hp : FormalMultilinearSeries.ofScalars ℂ
      (fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)) = 0 := by
    ext n
    simp [FormalMultilinearSeries.ofScalars, hc]
  rw [hp] at hr
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with z hz
  have hsum := hr.hasSum hz
  simpa using hsum.tsum_eq.symm


end LevelSeven

end

section

open scoped NNReal Topology
open Filter

namespace LevelSeven

/-- A real two-step recurrence with the level-seven limiting coefficients
and explicit error bounds for the deviation from them. -/
structure LevelSevenRecurrence where
  coeff : ℕ → ℝ
  middle : ℕ → ℝ
  previous : ℕ → ℝ
  initial_ne_zero : coeff 0 ≠ 0
  previous_ne_zero : ∀ n, previous n ≠ 0
  recurrence : ∀ n, coeff (n + 2) = -(middle n * coeff (n + 1) + previous n * coeff n)
  middle_error : ∀ n, |13 - middle n| ≤ 18 / ((n : ℝ) + 2)
  previous_error : ∀ n, |49 - previous n| ≤ 131 / ((n : ℝ) + 2)

namespace LevelSevenRecurrence

private noncomputable def characteristicRoot : ℂ := ⟨-13 / 2, 3 * Real.sqrt 3 / 2⟩

private theorem characteristicRoot_sum : characteristicRoot + star characteristicRoot = -13 := by
  apply Complex.ext <;> norm_num [characteristicRoot, Complex.add_re, Complex.add_im]

private theorem characteristicRoot_product : characteristicRoot * star characteristicRoot = 49 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, characteristicRoot]
    norm_num
    nlinarith
  · norm_num [characteristicRoot, Complex.mul_im]
    ring

private theorem characteristicRoot_norm : ‖characteristicRoot‖ = 7 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : ‖characteristicRoot‖ ^ 2 = 49 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [characteristicRoot]
    nlinarith
  nlinarith [norm_nonneg characteristicRoot]

private theorem one_le_characteristicRoot_im : 1 ≤ characteristicRoot.im := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change 1 ≤ 3 * Real.sqrt 3 / 2
  nlinarith [Real.sqrt_nonneg 3]

variable (s : LevelSevenRecurrence)

noncomputable def series : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => (s.coeff n : ℂ))

noncomputable def amplitude (n : ℕ) : ℂ :=
  (s.coeff (n + 1) : ℂ) - characteristicRoot * (s.coeff n : ℂ)

private theorem amplitude_recurrence (n : ℕ) :
    s.amplitude (n + 1) = star characteristicRoot * s.amplitude n +
      ((13 - s.middle n : ℝ) : ℂ) * (s.coeff (n + 1) : ℂ) +
      ((49 - s.previous n : ℝ) : ℂ) * (s.coeff n : ℂ) := by
  have hSum := characteristicRoot_sum
  have hProd := characteristicRoot_product
  unfold amplitude
  rw [s.recurrence n]
  push_cast
  linear_combination -(s.coeff (n + 1) : ℂ) * hSum + (s.coeff n : ℂ) * hProd

private theorem abs_coeff_le_amplitude (n : ℕ) : |s.coeff n| ≤ ‖s.amplitude n‖ := by
  have hIm : (s.amplitude n).im = -(characteristicRoot.im * s.coeff n) := by
    simp [amplitude, Complex.sub_im, Complex.mul_im]
  have h := Complex.abs_im_le_norm (s.amplitude n)
  rw [hIm, abs_neg, abs_mul, abs_of_nonneg (zero_le_one.trans one_le_characteristicRoot_im)] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) one_le_characteristicRoot_im).trans h

private theorem abs_next_coeff_le_amplitude (n : ℕ) : |s.coeff (n + 1)| ≤ 8 * ‖s.amplitude n‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  have h : (s.coeff (n + 1) : ℂ) =
      s.amplitude n + characteristicRoot * (s.coeff n : ℂ) := by
    unfold amplitude
    ring
  rw [h]
  calc
    _ ≤ ‖s.amplitude n‖ + ‖characteristicRoot * (s.coeff n : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖s.amplitude n‖ + 7 * ‖s.amplitude n‖ := by
      rw [norm_mul, characteristicRoot_norm, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact s.abs_coeff_le_amplitude n
    _ = _ := by ring

/-- In coordinates adapted to the limiting recurrence, each step has norm at most
`7 + 275 / (n + 2)`. -/
theorem amplitude_step_bound (n : ℕ) :
    ‖s.amplitude (n + 1)‖ ≤ (7 + 275 / ((n : ℝ) + 2)) * ‖s.amplitude n‖ := by
  rw [s.amplitude_recurrence]
  calc
    _ ≤ ‖star characteristicRoot * s.amplitude n‖ +
        ‖((13 - s.middle n : ℝ) : ℂ) * (s.coeff (n + 1) : ℂ)‖ +
        ‖((49 - s.previous n : ℝ) : ℂ) * (s.coeff n : ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 7 * ‖s.amplitude n‖ + (18 / ((n : ℝ) + 2)) * (8 * ‖s.amplitude n‖) +
        (131 / ((n : ℝ) + 2)) * ‖s.amplitude n‖ := by
      simp only [norm_mul, norm_star, characteristicRoot_norm, Complex.norm_real, Real.norm_eq_abs]
      have h₁ : 0 ≤ 18 / ((n : ℝ) + 2) := by positivity
      have h₂ : 0 ≤ 131 / ((n : ℝ) + 2) := by positivity
      exact add_le_add (add_le_add le_rfl (mul_le_mul (s.middle_error n)
        (s.abs_next_coeff_le_amplitude n) (abs_nonneg _) h₁))
        (mul_le_mul (s.previous_error n) (s.abs_coeff_le_amplitude n) (abs_nonneg _) h₂)
    _ = _ := by ring

private theorem amplitude_reverse_bound (n : ℕ) :
    (7 - 275 / ((n : ℝ) + 2)) * ‖s.amplitude n‖ ≤ ‖s.amplitude (n + 1)‖ := by
  have h := s.amplitude_recurrence n
  have he : ‖star characteristicRoot * s.amplitude n‖ ≤ ‖s.amplitude (n + 1)‖ +
      ‖((13 - s.middle n : ℝ) : ℂ) * (s.coeff (n + 1) : ℂ)‖ +
      ‖((49 - s.previous n : ℝ) : ℂ) * (s.coeff n : ℂ)‖ := by
    have hh : star characteristicRoot * s.amplitude n = s.amplitude (n + 1) -
        ((13 - s.middle n : ℝ) : ℂ) * (s.coeff (n + 1) : ℂ) -
        ((49 - s.previous n : ℝ) : ℂ) * (s.coeff n : ℂ) := by linear_combination -h
    rw [hh]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  simp only [norm_mul, norm_star, characteristicRoot_norm, Complex.norm_real, Real.norm_eq_abs] at he
  have hb₁ := mul_le_mul (s.middle_error n) (s.abs_next_coeff_le_amplitude n) (abs_nonneg _)
    (by positivity : 0 ≤ 18 / ((n : ℝ) + 2))
  have hb₂ := mul_le_mul (s.previous_error n) (s.abs_coeff_le_amplitude n) (abs_nonneg _)
    (by positivity : 0 ≤ 131 / ((n : ℝ) + 2))
  have hupper := he.trans (add_le_add (add_le_add le_rfl hb₁) hb₂)
  calc
    (7 - 275 / ((n : ℝ) + 2)) * ‖s.amplitude n‖ =
        7 * ‖s.amplitude n‖ -
          ((18 / ((n : ℝ) + 2)) * (8 * ‖s.amplitude n‖) +
            (131 / ((n : ℝ) + 2)) * ‖s.amplitude n‖) := by ring
    _ ≤ _ := by linarith

private theorem pair_ne_zero (n : ℕ) :
    ¬ (s.coeff n = 0 ∧ s.coeff (n + 1) = 0) := by
  induction n with
  | zero => exact fun h => s.initial_ne_zero h.1
  | succ n ih =>
    rintro ⟨h₁, h₂⟩
    change s.coeff (n + 1) = 0 at h₁
    change s.coeff (n + 2) = 0 at h₂
    rw [s.recurrence n, h₁, mul_zero, zero_add, neg_eq_zero] at h₂
    exact ih ⟨(mul_eq_zero.mp h₂).resolve_left (s.previous_ne_zero n), h₁⟩

private theorem amplitude_norm_pos (n : ℕ) : 0 < ‖s.amplitude n‖ := by
  by_contra! hn
  have h := s.abs_coeff_le_amplitude n
  have h' := s.abs_next_coeff_le_amplitude n
  have h₀ : |s.coeff n| = 0 := le_antisymm (h.trans hn) (abs_nonneg _)
  have h₁ : |s.coeff (n + 1)| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  exact s.pair_ne_zero n ⟨abs_eq_zero.mp h₀, abs_eq_zero.mp h₁⟩

theorem radius_le_one_seventh : s.series.radius ≤ ((1 / 7 : ℝ≥0) : ENNReal) := by
  by_contra! hrad
  obtain ⟨r, hr, hradius⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrad
  have hr' : (1 / 7 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hR : 0 < (r : ℝ) := by linarith
  have hp : 0 < 7 * (r : ℝ) - 1 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (275 * (r : ℝ) / (7 * (r : ℝ) - 1))
  let W : ℕ → ℝ := fun n => ‖s.amplitude n‖ * (r : ℝ) ^ n
  have hmono (n : ℕ) (hn : N ≤ n) : W n ≤ W (n + 1) := by
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd : 0 < (n : ℝ) + 2 := by positivity
    have hlt : 275 * (r : ℝ) / (7 * (r : ℝ) - 1) < (n : ℝ) + 2 := by linarith
    have hbig : 1 ≤ (7 - 275 / ((n : ℝ) + 2)) * (r : ℝ) := by
      rw [sub_mul, div_mul_eq_mul_div]
      have hb : 275 * (r : ℝ) / ((n : ℝ) + 2) ≤ 7 * (r : ℝ) - 1 := by
        apply (div_le_iff₀ hd).2
        linarith [(div_lt_iff₀ hp).1 hlt]
      linarith
    calc
      W n ≤ ((7 - 275 / ((n : ℝ) + 2)) * (r : ℝ)) * W n :=
        le_mul_of_one_le_left (by dsimp [W]; positivity) hbig
      _ = ((7 - 275 / ((n : ℝ) + 2)) * ‖s.amplitude n‖) * (r : ℝ) ^ (n + 1) := by
        dsimp [W]; rw [pow_succ]; ring
      _ ≤ W (n + 1) := mul_le_mul_of_nonneg_right (s.amplitude_reverse_bound n) (by positivity)
  have hbound : ∀ n, N ≤ n → W N ≤ W n :=
    fun n hn => Nat.le_induction (m := N) (P := fun n _ => W N ≤ W n)
      le_rfl (fun k hk ih => ih.trans (hmono k hk)) n hn
  have hpos : 0 < W N := mul_pos (s.amplitude_norm_pos N) (pow_pos hR _)
  have hv : Tendsto (fun n : ℕ => |s.coeff n| * (r : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [series, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs] using
      (s.series.summable_norm_mul_pow hradius).tendsto_atTop_zero
  have hv₁ := hv.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ => (r : ℝ)⁻¹ * (|s.coeff (n + 1)| * (r : ℝ) ^ (n + 1)) +
      7 * (|s.coeff n| * (r : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, Function.comp_apply] using
      ((tendsto_const_nhds.mul hv₁).add (tendsto_const_nhds.mul hv) : Tendsto _ _ (𝓝 ((r : ℝ)⁻¹ * 0 + 7 * 0)))
  have hW : Tendsto W atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall ?_) (Eventually.of_forall ?_) hlim
    · intro n; dsimp [W]; positivity
    · intro n
      have he : ‖s.amplitude n‖ ≤ |s.coeff (n + 1)| + 7 * |s.coeff n| := by
        unfold amplitude
        simpa only [norm_mul, characteristicRoot_norm, Complex.norm_real, Real.norm_eq_abs] using
          norm_sub_le (s.coeff (n + 1) : ℂ) (characteristicRoot * (s.coeff n : ℂ))
      calc
        W n ≤ (|s.coeff (n + 1)| + 7 * |s.coeff n|) * (r : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right he (by positivity)
        _ = _ := by rw [pow_succ]; field_simp [hR.ne']
  have hlow : ∀ᶠ n in atTop, W N ≤ W n := (eventually_ge_atTop N).mono fun n hn => hbound n hn
  exact hpos.not_ge (ge_of_tendsto hW hlow)

/-- The origin solution converges on the entire open disk of radius `1/7`. -/
theorem radius_ge_one_seventh : ((1 / 7 : ℝ≥0) : ENNReal) ≤ s.series.radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  have hr' : (r : ℝ) < 1 / 7 := by exact_mod_cast hr
  have hp : 0 < 1 - 7 * (r : ℝ) := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (275 * (r : ℝ) / (1 - 7 * (r : ℝ)))
  let W : ℕ → ℝ := fun n => ‖s.amplitude n‖ * (r : ℝ) ^ n
  have hdec (n : ℕ) (hn : N ≤ n) : W (n + 1) ≤ W n := by
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd : 0 < (n : ℝ) + 2 := by positivity
    have hlt : 275 * (r : ℝ) / (1 - 7 * (r : ℝ)) < (n : ℝ) + 2 := by linarith
    have hsmall : (7 + 275 / ((n : ℝ) + 2)) * (r : ℝ) ≤ 1 := by
      rw [add_mul, div_mul_eq_mul_div]
      have hb : 275 * (r : ℝ) / ((n : ℝ) + 2) ≤ 1 - 7 * (r : ℝ) :=
        (div_le_iff₀ hd).2 <| by nlinarith [(div_lt_iff₀ hp).1 hlt]
      linarith
    change ‖s.amplitude (n + 1)‖ * (r : ℝ) ^ (n + 1) ≤ W n
    calc
      _ ≤ ((7 + 275 / ((n : ℝ) + 2)) * ‖s.amplitude n‖) * (r : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (s.amplitude_step_bound n) (by positivity)
      _ = ((7 + 275 / ((n : ℝ) + 2)) * (r : ℝ)) * W n := by dsimp [W]; rw [pow_succ]; ring
      _ ≤ W n := mul_le_of_le_one_left (by dsimp [W]; positivity) hsmall
  have hbound : ∀ n, N ≤ n → W n ≤ W N :=
    fun n hn => Nat.le_induction (m := N) (P := fun n _ => W n ≤ W N)
      le_rfl (fun k hk ih => (hdec k hk).trans ih) n hn
  apply s.series.le_radius_of_eventually_le (W N)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [series, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (s.abs_coeff_le_amplitude n) (by positivity)).trans (hbound n hn)

theorem radius_eq_one_seventh : s.series.radius = ((1 / 7 : ℝ≥0) : ENNReal) :=
  le_antisymm s.radius_le_one_seventh s.radius_ge_one_seventh



end LevelSevenRecurrence
end LevelSeven

end

section

open scoped NNReal Topology
open Filter

namespace LevelSeven

private noncomputable def middle (n : ℕ) : ℝ :=
  let k : ℝ := (n : ℝ) + 1
  (117 * k ^ 2 + 78 * k + 21) / (9 * (k + 1) ^ 2)

private noncomputable def previous (n : ℕ) : ℝ :=
  let k : ℝ := (n : ℝ) + 1
  49 * (3 * k - 1) ^ 2 / (9 * (k + 1) ^ 2)

/-- The normalized exponent-zero solution of the second-order recurrence. -/
noncomputable def frobeniusCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => -7 / 3
  | n + 2 => -(middle n * frobeniusCoeff (n + 1) + previous n * frobeniusCoeff n)

private lemma abs_middle_le (n : ℕ) : |middle n| ≤ 13 := by
  unfold middle
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

private lemma abs_previous_le (n : ℕ) : |previous n| ≤ 49 := by
  unfold previous
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

theorem abs_frobeniusCoeff_le (n : ℕ) : |frobeniusCoeff n| ≤ 17 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [frobeniusCoeff]
  | one => norm_num [frobeniusCoeff]
  | more n ih₀ ih₁ =>
    rw [frobeniusCoeff, abs_neg]
    calc
      _ ≤ |middle n * frobeniusCoeff (n + 1)| + |previous n * frobeniusCoeff n| := abs_add_le _ _
      _ ≤ 13 * 17 ^ (n + 1) + 49 * 17 ^ n := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (abs_middle_le n) ih₁ (abs_nonneg _) (by norm_num))
          (mul_le_mul (abs_previous_le n) ih₀ (abs_nonneg _) (by norm_num))
      _ ≤ 17 ^ (n + 2) := by
        rw [pow_succ (17 : ℝ) (n + 1), pow_succ (17 : ℝ) n]
        have h17 : 0 ≤ (17 : ℝ) ^ n := by positivity
        nlinarith

noncomputable def originSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => (frobeniusCoeff n : ℂ))

/-- The normalized solution series converges at least on `‖z‖ < 1/17`. -/
theorem originSeries_radius : (1 / 17 : ℝ≥0) ≤ originSeries.radius := by
  apply originSeries.le_radius_of_bound 1
  intro n
  rw [originSeries, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs]
  have h := abs_frobeniusCoeff_le n
  calc
    _ ≤ (17 : ℝ) ^ n * (1 / 17 : ℝ) ^ n := by
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ = 1 := by norm_num [← mul_pow]

private theorem middle_error_bound (n : ℕ) : |13 - middle n| ≤ 18 / ((n : ℝ) + 2) := by
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (abs_middle_le n)))]
  unfold middle
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h₁ : 0 < (n : ℝ) + 2 := by positivity
  have h₂ : 0 < (n : ℝ) + 1 + 1 := by positivity
  apply (le_div_iff₀ h₁).2
  field_simp
  nlinarith

private theorem previous_error_bound (n : ℕ) : |49 - previous n| ≤ 131 / ((n : ℝ) + 2) := by
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (abs_previous_le n)))]
  unfold previous
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h₁ : 0 < (n : ℝ) + 2 := by positivity
  have h₂ : 0 < (n : ℝ) + 1 + 1 := by positivity
  apply (le_div_iff₀ h₁).2
  field_simp
  nlinarith

private noncomputable def originRecurrence : LevelSevenRecurrence where
  coeff := frobeniusCoeff
  middle := middle
  previous := previous
  initial_ne_zero := by simp [frobeniusCoeff]
  previous_ne_zero := fun n => by
    unfold previous
    have h : 0 < 3 * ((n : ℝ) + 1) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (div_pos (mul_pos (by norm_num) (pow_pos h _)) (by positivity)).ne'
  recurrence := frobeniusCoeff.eq_3
  middle_error := middle_error_bound
  previous_error := previous_error_bound

private noncomputable def originAmplitude (n : ℕ) : ℂ := originRecurrence.amplitude n

theorem originAmplitude_step_bound (n : ℕ) :
    ‖originAmplitude (n + 1)‖ ≤ (7 + 275 / ((n : ℝ) + 2)) * ‖originAmplitude n‖ :=
  originRecurrence.amplitude_step_bound n

theorem originSeries_radius_le_one_seventh : originSeries.radius ≤ ((1 / 7 : ℝ≥0) : ENNReal) :=
  originRecurrence.radius_le_one_seventh

theorem originSeries_radius_ge_one_seventh : ((1 / 7 : ℝ≥0) : ENNReal) ≤ originSeries.radius :=
  originRecurrence.radius_ge_one_seventh

theorem originSeries_radius_eq_one_seventh : originSeries.radius = ((1 / 7 : ℝ≥0) : ENNReal) :=
  originRecurrence.radius_eq_one_seventh

theorem originSeries_has_power_series_on_disk :
    HasFPowerSeriesOnBall originSeries.sum originSeries 0 ((1 / 7 : ℝ≥0) : ENNReal) := by
  have hp : (0 : ENNReal) < ↑(1 / 7 : ℝ≥0) := by norm_num
  exact (originSeries.hasFPowerSeriesOnBall (hp.trans_le originSeries_radius_ge_one_seventh)).mono hp
    originSeries_radius_ge_one_seventh

theorem originSeries_analytic_on_disk : AnalyticOnNhd ℂ originSeries.sum (Metric.ball 0 (1 / 7)) := by
  have h := originSeries_has_power_series_on_disk.analyticOnNhd
  rw [← ENNReal.ofReal_coe_nnreal, Metric.eball_ofReal] at h
  exact h

theorem originSeries_has_power_series : HasFPowerSeriesAt originSeries.sum originSeries 0 := by
  apply (originSeries.hasFPowerSeriesOnBall ?_).hasFPowerSeriesAt
  exact (by norm_num : (0 : ENNReal) < ↑(1 / 17 : ℝ≥0)).trans_le originSeries_radius

theorem analytic_originSeries : AnalyticAt ℂ originSeries.sum 0 :=
  originSeries_has_power_series.analyticAt

theorem originSeries_sum_zero : originSeries.sum 0 = 1 := by
  change FormalMultilinearSeries.ofScalarsSum (fun n => (frobeniusCoeff n : ℂ)) (0 : ℂ) = 1
  rw [FormalMultilinearSeries.ofScalarsSum_zero]
  simp [frobeniusCoeff]

open PowerSeries

open scoped PowerSeries

noncomputable def frobeniusFormal : ℝ⟦X⟧ := mk frobeniusCoeff

private noncomputable def eulerReal (f : ℝ⟦X⟧) : ℝ⟦X⟧ := X * derivative ℝ f

@[simp] private lemma coeff_eulerReal (f : ℝ⟦X⟧) (n : ℕ) :
    coeff n (eulerReal f) = (n : ℝ) * coeff n f := by
  cases n with
  | zero => simp [eulerReal]
  | succ n =>
    rw [eulerReal, coeff_succ_X_mul, coeff_derivative, mul_comm]
    norm_cast

/-- The convergent recurrence at the origin satisfies the second-order
Euler equation coefficient by coefficient, including degrees zero and one. -/
theorem frobeniusFormal_satisfies_euler :
    let f := frobeniusFormal
    let e := eulerReal f
    let e₂ := eulerReal e
    C 9 * e₂ + X ^ 1 * (C 117 * e₂ + C 78 * e + C 21 * f) +
      X ^ 2 * (C 441 * e₂ + C 588 * e + C 196 * f) = 0 := by
  ext m
  rcases m with _ | _ | n
  all_goals simp only [map_add, map_zero, coeff_X_pow_mul', coeff_C_mul, coeff_eulerReal,
    frobeniusFormal, coeff_mk]
  all_goals try (norm_num [frobeniusCoeff]; done)
  change _ + (if 1 ≤ n + 2 then _ else _) + (if 2 ≤ n + 2 then _ else _) = 0
  rw [if_pos (by omega : 1 ≤ n + 2), if_pos (by omega : 2 ≤ n + 2),
    show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
    frobeniusCoeff.eq_3 n]
  push_cast
  unfold middle previous
  have hn : 0 < (n : ℝ) + 1 + 1 := by positivity
  field_simp [hn.ne']
  ring

theorem originSeries_taylor : analyticTaylor originSeries.sum = PowerSeries.map Complex.ofRealHom frobeniusFormal := by
  rw [analyticTaylor_of_scalars_series originSeries_has_power_series]
  ext n
  simp [PowerSeries.coeff_map, frobeniusFormal]

private noncomputable def originCombination (a b c : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (fun z => a * analyticEuler (analyticEuler f) z) +
    (fun z => b * analyticEuler f z) + (fun z => c * f z)

private theorem analytic_originCombination (a b c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (originCombination a b c f) 0 :=
  ((analyticAt_const.mul (analytic_analyticEuler (analytic_analyticEuler hf))).add
    (analyticAt_const.mul (analytic_analyticEuler hf))).add (analyticAt_const.mul hf)

private theorem analyticTaylor_originCombination (a b c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    let e := fun u : ℂ⟦X⟧ => X * derivative ℂ u
    analyticTaylor (originCombination a b c f) =
      C a * e (e (analyticTaylor f)) + C b * e (analyticTaylor f) + C c * analyticTaylor f := by
  have he := analytic_analyticEuler hf
  have he₂ := analytic_analyticEuler he
  have ha : AnalyticAt ℂ (fun z : ℂ => a * analyticEuler (analyticEuler f) z) 0 := analyticAt_const.mul he₂
  have hb : AnalyticAt ℂ (fun z : ℂ => b * analyticEuler f z) 0 := analyticAt_const.mul he
  have hc : AnalyticAt ℂ (fun z : ℂ => c * f z) 0 := analyticAt_const.mul hf
  unfold originCombination
  rw [analyticTaylor_add (ha.add hb) hc, analyticTaylor_add ha hb]
  simp only [analyticTaylor_const_mul, analyticTaylor_analyticEuler he, analyticTaylor_analyticEuler hf]

/-- The normalized exponent-zero analytic solution satisfies the level-seven
second-order Euler differential equation near the origin. -/
theorem origin_euler_equation :
    let y := originSeries.sum
    let v := analyticEuler y
    let w := analyticEuler v
    (fun z : ℂ => (49 * z ^ 2 + 13 * z + 1) * w z +
      (196 * z ^ 2 + 26 * z) / 3 * v z + (196 * z ^ 2 + 21 * z) / 9 * y z) =ᶠ[𝓝 0] 0 := by
  let f := originSeries.sum
  let g := originCombination 9 0 0 f +
    (fun z : ℂ => z ^ (1 : ℕ) * originCombination 117 78 21 f z) +
    (fun z : ℂ => z ^ (2 : ℕ) * originCombination 441 588 196 f z)
  have ha := analytic_originCombination 9 0 0 analytic_originSeries
  have hb := analytic_originCombination 117 78 21 analytic_originSeries
  have hc := analytic_originCombination 441 588 196 analytic_originSeries
  have hb' : AnalyticAt ℂ (fun z : ℂ => z ^ (1 : ℕ) * originCombination 117 78 21 f z) 0 :=
    (analyticAt_id.pow 1).mul hb
  have hc' : AnalyticAt ℂ (fun z : ℂ => z ^ (2 : ℕ) * originCombination 441 588 196 f z) 0 :=
    (analyticAt_id.pow 2).mul hc
  have hg : g =ᶠ[𝓝 0] 0 := by
    apply analytic_eq_zero_of_analyticTaylor_eq_zero ((ha.add hb').add hc')
    rw [analyticTaylor_add (ha.add hb') hc', analyticTaylor_add ha hb',
      analyticTaylor_pow_mul 1 hb, analyticTaylor_pow_mul 2 hc]
    have hMap := congrArg (PowerSeries.map Complex.ofRealHom) frobeniusFormal_satisfies_euler
    simp only [eulerReal, map_add, powerSeries_map_derivative, map_mul, map_pow, map_zero,
      PowerSeries.map_X, PowerSeries.map_C, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat] at hMap
    simp only [analyticTaylor_originCombination _ _ _ analytic_originSeries, originSeries_taylor,
      map_zero, zero_mul, add_zero]
    exact hMap
  dsimp only
  filter_upwards [hg] with z hz
  simp only [g, originCombination, f, Pi.add_apply, Pi.zero_apply, zero_mul, add_zero] at hz ⊢
  linear_combination (1 / 9 : ℂ) * hz

/-- The Euler equation holds throughout the disk that meets the two finite roots
at its boundary. -/
theorem origin_euler_equation_on_disk {z : ℂ} (hz : z ∈ Metric.ball 0 (1 / 7)) :
    let y := originSeries.sum
    let v := analyticEuler y
    let w := analyticEuler v
    (49 * z ^ 2 + 13 * z + 1) * w z + (196 * z ^ 2 + 26 * z) / 3 * v z +
      (196 * z ^ 2 + 21 * z) / 9 * y z = 0 := by
  let y := originSeries.sum
  let v := analyticEuler y
  let w := analyticEuler v
  let F := fun t : ℂ => (49 * t ^ 2 + 13 * t + 1) * w t + (196 * t ^ 2 + 26 * t) / 3 * v t +
    (196 * t ^ 2 + 21 * t) / 9 * y t
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 (1 / 7)) := by
    intro t ht
    have hy : AnalyticAt ℂ y t := originSeries_analytic_on_disk t ht
    have hv : AnalyticAt ℂ v t := analyticAt_id.mul hy.deriv
    have hw : AnalyticAt ℂ w t := analyticAt_id.mul hv.deriv
    have hA : AnalyticAt ℂ (fun x : ℂ => 49 * x ^ 2 + 13 * x + 1) t := by fun_prop
    have hB : AnalyticAt ℂ (fun x : ℂ => (196 * x ^ 2 + 26 * x) / 3) t := by fun_prop
    have hC : AnalyticAt ℂ (fun x : ℂ => (196 * x ^ 2 + 21 * x) / 9) t := by fun_prop
    exact ((hA.mul hw).add (hB.mul hv)).add (hC.mul hy)
  have hzero := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) (1 / 7)).isPreconnected
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 7)) origin_euler_equation
  exact hzero hz


end LevelSeven

end

section

open scoped NNReal PowerSeries Topology
open Filter

namespace LevelSeven

/-- The coefficients of the terms of degree one and two in the normalized
Euler equation at a root of the level-seven quadratic. -/
structure RootOperator where
  second₁ : ℂ
  first₁ : ℂ
  constant₁ : ℂ
  second₂ : ℂ
  first₂ : ℂ
  constant₂ : ℂ

namespace RootOperator

private noncomputable def indicial (s : ℝ) : ℝ := s * (s - 1 / 3)

private noncomputable def polynomial (a b c : ℂ) (x : ℝ) : ℂ :=
  a * (x : ℂ) * ((x : ℂ) - 1) + b * (x : ℂ) + c

private noncomputable def middle (p : RootOperator) (s : ℝ) (n : ℕ) : ℂ :=
  polynomial p.second₁ p.first₁ p.constant₁ ((n : ℝ) + 1 + s) /
    (indicial ((n : ℝ) + 2 + s) : ℂ)

private noncomputable def previous (p : RootOperator) (s : ℝ) (n : ℕ) : ℂ :=
  polynomial p.second₂ p.first₂ p.constant₂ ((n : ℝ) + s) /
    (indicial ((n : ℝ) + 2 + s) : ℂ)

/-- The coefficients of the analytic factor multiplying the Frobenius power. -/
noncomputable def coeff (p : RootOperator) (s : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => -(polynomial p.second₁ p.first₁ p.constant₁ s / (indicial (1 + s) : ℂ))
  | n + 2 => -(p.middle s n * p.coeff s (n + 1) + p.previous s n * p.coeff s n)

private theorem indicial_lower {m s : ℝ} (hm : 1 ≤ m) (hs : 0 ≤ s) :
    (2 / 3) * m ^ 2 ≤ indicial (m + s) := by
  unfold indicial
  nlinarith [mul_nonneg hs (show 0 ≤ 2 * m - 1 / 3 by linarith), sq_nonneg s,
    mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ m - 1 by linarith)]

private theorem indicial_pos {m s : ℝ} (hm : 1 ≤ m) (hs : 0 ≤ s) :
    0 < indicial (m + s) :=
  lt_of_lt_of_le (by positivity) (indicial_lower hm hs)

private theorem ratio_bound {a b c : ℂ} {x m s : ℝ}
    (hm : 1 ≤ m) (hx₀ : 0 ≤ x) (hxm : x ≤ m) (hs : 0 ≤ s) :
    ‖polynomial a b c x / (indicial (m + s) : ℂ)‖ ≤ 2 * (‖a‖ + ‖b‖ + ‖c‖) := by
  have hm₀ : 0 ≤ m := by linarith
  have hm₂ : 1 ≤ m ^ 2 := by nlinarith
  have h₁ : ‖(x : ℂ)‖ ≤ m := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx₀] using hxm
  have h₂ : ‖(x : ℂ) - 1‖ ≤ m := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb₀ : ‖b‖ * m ≤ ‖b‖ * m ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
  have hc₀ : ‖c‖ ≤ ‖c‖ * m ^ 2 := le_mul_of_one_le_right (norm_nonneg _) hm₂
  have hp : ‖polynomial a b c x‖ ≤ (‖a‖ + ‖b‖ + ‖c‖) * m ^ 2 := by
    unfold polynomial
    calc
      _ ≤ ‖a * (x : ℂ) * ((x : ℂ) - 1) + b * (x : ℂ)‖ + ‖c‖ := norm_add_le _ _
      _ ≤ (‖a‖ * ‖(x : ℂ)‖ * ‖(x : ℂ) - 1‖ + ‖b‖ * ‖(x : ℂ)‖) + ‖c‖ := by
        gcongr
        simpa only [norm_mul] using norm_add_le (a * (x : ℂ) * ((x : ℂ) - 1)) (b * (x : ℂ))
      _ ≤ (‖a‖ * m * m + ‖b‖ * m) + ‖c‖ := by gcongr
      _ ≤ (‖a‖ + ‖b‖ + ‖c‖) * m ^ 2 := by
        rw [add_mul, add_mul, pow_two] at ⊢
        rw [pow_two] at hb₀ hc₀
        exact add_le_add (add_le_add (by rw [mul_assoc]) hb₀) hc₀
  have hp₀ := indicial_pos hm hs
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp₀.le, div_le_iff₀ hp₀]
  refine hp.trans ?_
  calc
    _ ≤ (‖a‖ + ‖b‖ + ‖c‖) * (2 * indicial (m + s)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [indicial_lower hm hs, sq_nonneg m]
    _ = _ := by ring

private noncomputable def bound₁ (p : RootOperator) : ℝ :=
  2 * (‖p.second₁‖ + ‖p.first₁‖ + ‖p.constant₁‖)

private noncomputable def bound₂ (p : RootOperator) : ℝ :=
  2 * (‖p.second₂‖ + ‖p.first₂‖ + ‖p.constant₂‖)

noncomputable def growth (p : RootOperator) (s : ℝ) : ℝ :=
  1 + ‖p.coeff s 1‖ + p.bound₁ + p.bound₂

theorem one_le_growth (p : RootOperator) (s : ℝ) : 1 ≤ p.growth s := by
  unfold growth bound₁ bound₂
  linarith [norm_nonneg (p.coeff s 1), norm_nonneg p.second₁, norm_nonneg p.first₁,
    norm_nonneg p.constant₁, norm_nonneg p.second₂, norm_nonneg p.first₂, norm_nonneg p.constant₂]

theorem norm_coeff_le_growth_pow (p : RootOperator) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s ≤ 1 / 3) (n : ℕ) : ‖p.coeff s n‖ ≤ p.growth s ^ n := by
  have h₁ : 0 ≤ p.bound₁ := by unfold bound₁; positivity
  have h₂ : 0 ≤ p.bound₂ := by unfold bound₂; positivity
  have hK := p.one_le_growth s
  have hsum : p.bound₁ + p.bound₂ ≤ p.growth s := by
    unfold growth
    linarith [norm_nonneg (p.coeff s 1)]
  induction n using Nat.twoStepInduction with
  | zero => simp [coeff]
  | one =>
    rw [pow_one]
    unfold growth
    linarith
  | more n ih₀ ih₁ =>
    let K := p.growth s
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hb₁ : ‖p.middle s n‖ ≤ p.bound₁ :=
      ratio_bound (by linarith) (by linarith) (by linarith) hs₀
    have hb₂ : ‖p.previous s n‖ ≤ p.bound₂ :=
      ratio_bound (by linarith) (by linarith) (by linarith) hs₀
    have hrec := norm_add_le (p.middle s n * p.coeff s (n + 1)) (p.previous s n * p.coeff s n)
    rw [coeff, norm_neg]
    refine hrec.trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ p.bound₁ * K ^ (n + 1) + p.bound₂ * K ^ n :=
        add_le_add (mul_le_mul hb₁ ih₁ (norm_nonneg _) h₁) (mul_le_mul hb₂ ih₀ (norm_nonneg _) h₂)
      _ = (p.bound₁ * K + p.bound₂) * K ^ n := by rw [pow_succ]; ring
      _ ≤ (K * K) * K ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ p.bound₁ * K + p.bound₂ * K :=
            add_le_add le_rfl (le_mul_of_one_le_right h₂ hK)
          _ = (p.bound₁ + p.bound₂) * K := by ring
          _ ≤ K * K := mul_le_mul_of_nonneg_right hsum (by linarith)
      _ = K ^ (n + 2) := by rw [pow_add, pow_two]; ring

noncomputable def series (p : RootOperator) (s : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (p.coeff s)

theorem series_has_positive_radius (p : RootOperator) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s ≤ 1 / 3) : 0 < (p.series s).radius := by
  let K : ℝ≥0 := ⟨p.growth s, (zero_le_one.trans (p.one_le_growth s))⟩
  have hK : 0 < K := show 0 < p.growth s from zero_lt_one.trans_le (p.one_le_growth s)
  have hR : (↑(K⁻¹) : ENNReal) ≤ (p.series s).radius := by
    apply (p.series s).le_radius_of_bound 1
    intro n
    rw [series, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_inv]
    change ‖p.coeff s n‖ * (p.growth s)⁻¹ ^ n ≤ 1
    calc
      _ ≤ p.growth s ^ n * (p.growth s)⁻¹ ^ n := by
        exact mul_le_mul_of_nonneg_right (p.norm_coeff_le_growth_pow hs₀ hs₁ n)
          (pow_nonneg (inv_nonneg.mpr (show 0 ≤ p.growth s from hK.le)) _)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (show p.growth s ≠ 0 from ne_of_gt hK), one_pow]
  exact (by positivity : (0 : ENNReal) < ↑(K⁻¹)).trans_le hR

theorem analytic_series (p : RootOperator) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s ≤ 1 / 3) : AnalyticAt ℂ (p.series s).sum 0 :=
  ((p.series s).hasFPowerSeriesOnBall (p.series_has_positive_radius hs₀ hs₁)).analyticAt

/-- The Euler operator on the analytic factor after pulling out `z^s`. -/
noncomputable def shiftedEuler (s : ℝ) (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  PowerSeries.X * PowerSeries.derivative ℂ f + PowerSeries.C (s : ℂ) * f

private lemma coeff_shiftedEuler (s : ℝ) (f : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (shiftedEuler s f) = ((n : ℂ) + (s : ℂ)) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp [shiftedEuler]
  | succ n =>
    rw [shiftedEuler, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_C_mul, add_mul, Nat.cast_succ, mul_comm (PowerSeries.coeff (n + 1) f)]

private noncomputable def applyPolynomial (s : ℝ) (a b c : ℂ) (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  PowerSeries.C a * shiftedEuler s (shiftedEuler s f) +
    PowerSeries.C (b - a) * shiftedEuler s f + PowerSeries.C c * f

private lemma coeff_applyPolynomial (s : ℝ) (a b c : ℂ) (f : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (applyPolynomial s a b c f) =
      polynomial a b c ((n : ℝ) + s) * PowerSeries.coeff n f := by
  simp only [applyPolynomial, map_add, PowerSeries.coeff_C_mul, coeff_shiftedEuler, polynomial,
    Complex.ofReal_add, Complex.ofReal_natCast]
  ring

private lemma polynomial_indicial (s : ℝ) : polynomial 1 (2 / 3) 0 s = (indicial s : ℂ) := by
  simp only [polynomial, indicial, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- The constructed analytic factor annihilates the normalized, shifted
Euler operator as a formal power series. -/
theorem formal_equation (p : RootOperator) {s : ℝ} (hs : s = 0 ∨ s = 1 / 3) :
    let f := PowerSeries.mk (p.coeff s)
    applyPolynomial s 1 (2 / 3) 0 f +
      PowerSeries.X ^ 1 * applyPolynomial s p.second₁ p.first₁ p.constant₁ f +
      PowerSeries.X ^ 2 * applyPolynomial s p.second₂ p.first₂ p.constant₂ f = 0 := by
  have hs₀ : 0 ≤ s := by rcases hs with rfl | rfl <;> norm_num
  ext m
  rcases m with _ | _ | n
  all_goals simp only [map_add, map_zero, PowerSeries.coeff_X_pow_mul', coeff_applyPolynomial,
    polynomial_indicial, PowerSeries.coeff_mk]
  · rcases hs with rfl | rfl <;> norm_num [indicial, coeff]
  · norm_num [coeff.eq_2]
    have h : (indicial (1 + s) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (indicial_pos le_rfl hs₀).ne'
    field_simp [h]
    simp [coeff]
  · change _ + (if 1 ≤ n + 2 then _ else _) + (if 2 ≤ n + 2 then _ else _) = 0
    rw [if_pos (by omega : 1 ≤ n + 2), if_pos (by omega : 2 ≤ n + 2),
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, coeff.eq_3]
    push_cast
    unfold middle previous
    have hn : (indicial ((n : ℝ) + 2 + s) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (indicial_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs₀).ne'
    field_simp [hn]
    ring

/-- The shifted Euler operator on a holomorphic germ. -/
noncomputable def shiftedDifferential (s : ℝ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (fun z => z ^ (1 : ℕ) * deriv f z) + (fun z => (s : ℂ) * f z)

private theorem analytic_shiftedDifferential (s : ℝ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (shiftedDifferential s f) 0 :=
  ((analyticAt_id.pow 1).mul hf.deriv).add (analyticAt_const.mul hf)

private theorem analyticTaylor_shiftedDifferential (s : ℝ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    analyticTaylor (shiftedDifferential s f) = shiftedEuler s (analyticTaylor f) := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ => z ^ (1 : ℕ) * deriv f z) 0 := (analyticAt_id.pow 1).mul hf.deriv
  have h₂ : AnalyticAt ℂ (fun z : ℂ => (s : ℂ) * f z) 0 := analyticAt_const.mul hf
  unfold shiftedDifferential
  rw [analyticTaylor_add h₁ h₂,
    analyticTaylor_pow_mul 1 hf.deriv, analyticTaylor_deriv, analyticTaylor_const_mul, pow_one]
  rfl

private noncomputable def differentialPolynomial (s : ℝ) (a b c : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (fun z => a * shiftedDifferential s (shiftedDifferential s f) z) +
    (fun z => (b - a) * shiftedDifferential s f z) + (fun z => c * f z)

private theorem analytic_differentialPolynomial (s : ℝ) (a b c : ℂ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (differentialPolynomial s a b c f) 0 :=
  ((analyticAt_const.mul (analytic_shiftedDifferential s (analytic_shiftedDifferential s hf))).add
    (analyticAt_const.mul (analytic_shiftedDifferential s hf))).add (analyticAt_const.mul hf)

private theorem analyticTaylor_differentialPolynomial (s : ℝ) (a b c : ℂ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    analyticTaylor (differentialPolynomial s a b c f) = applyPolynomial s a b c (analyticTaylor f) := by
  have he := analytic_shiftedDifferential s hf
  have he₂ := analytic_shiftedDifferential s he
  have ha : AnalyticAt ℂ (fun z : ℂ => a * shiftedDifferential s (shiftedDifferential s f) z) 0 :=
    analyticAt_const.mul he₂
  have hb : AnalyticAt ℂ (fun z : ℂ => (b - a) * shiftedDifferential s f z) 0 :=
    analyticAt_const.mul he
  have hc : AnalyticAt ℂ (fun z : ℂ => c * f z) 0 := analyticAt_const.mul hf
  unfold differentialPolynomial
  rw [analyticTaylor_add (ha.add hb) hc, analyticTaylor_add ha hb]
  simp only [analyticTaylor_const_mul, analyticTaylor_shiftedDifferential s he,
    analyticTaylor_shiftedDifferential s hf, applyPolynomial]

/-- The shifted Euler equation for either convergent holomorphic factor. -/
theorem analytic_equation (p : RootOperator) {s : ℝ} (hs : s = 0 ∨ s = 1 / 3) :
    let f := (p.series s).sum
    differentialPolynomial s 1 (2 / 3) 0 f +
      (fun z => z ^ (1 : ℕ) * differentialPolynomial s p.second₁ p.first₁ p.constant₁ f z) +
      (fun z => z ^ (2 : ℕ) * differentialPolynomial s p.second₂ p.first₂ p.constant₂ f z)
      =ᶠ[𝓝 0] 0 := by
  have h₀ : 0 ≤ s := by rcases hs with rfl | rfl <;> norm_num
  have h₁ : s ≤ 1 / 3 := by rcases hs with rfl | rfl <;> norm_num
  have hf := p.analytic_series h₀ h₁
  have hfSeries := ((p.series s).hasFPowerSeriesOnBall (p.series_has_positive_radius h₀ h₁)).hasFPowerSeriesAt
  have hTaylor : analyticTaylor (p.series s).sum = PowerSeries.mk (p.coeff s) :=
    analyticTaylor_of_scalars_series hfSeries
  have ha := analytic_differentialPolynomial s 1 (2 / 3) 0 hf
  have hb := analytic_differentialPolynomial s p.second₁ p.first₁ p.constant₁ hf
  have hc := analytic_differentialPolynomial s p.second₂ p.first₂ p.constant₂ hf
  have hb' : AnalyticAt ℂ (fun z : ℂ => z ^ (1 : ℕ) *
      differentialPolynomial s p.second₁ p.first₁ p.constant₁ (p.series s).sum z) 0 :=
    (analyticAt_id.pow 1).mul hb
  have hc' : AnalyticAt ℂ (fun z : ℂ => z ^ (2 : ℕ) *
      differentialPolynomial s p.second₂ p.first₂ p.constant₂ (p.series s).sum z) 0 :=
    (analyticAt_id.pow 2).mul hc
  dsimp only
  apply analytic_eq_zero_of_analyticTaylor_eq_zero ((ha.add hb').add hc')
  rw [analyticTaylor_add (ha.add hb') hc', analyticTaylor_add ha hb',
    analyticTaylor_pow_mul 1 hb, analyticTaylor_pow_mul 2 hc]
  simp only [analyticTaylor_differentialPolynomial s _ _ _ hf, hTaylor]
  exact p.formal_equation hs


end RootOperator

noncomputable def levelQuadratic (z : ℂ) := 1 + 13 * z + 49 * z ^ 2

private noncomputable def rootScale (r : ℂ) := -9 * r ^ 2 * (98 * r + 13)

theorem rootScale_ne_zero {r : ℂ} (h : levelQuadratic r = 0) : rootScale r ≠ 0 := by
  have hr : r ≠ 0 := by
    intro he
    simp [he, levelQuadratic] at h
  have hd : 98 * r + 13 ≠ 0 := by
    have hd₂ : (98 * r + 13) ^ 2 = (-27 : ℂ) := by
      unfold levelQuadratic at h
      linear_combination 196 * h
    intro he
    norm_num [he] at hd₂
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hr)) hd

/-- The Euler operator in the local coordinate `w = 1 - z/r`, after
dividing by the leading coefficient shared by the two exponents. -/
noncomputable def atRoot (r : ℂ) : RootOperator where
  second₁ := (1323 * r ^ 3 + 117 * r ^ 2) / rootScale r
  first₁ := (2058 * r ^ 3 + 195 * r ^ 2) / rootScale r
  constant₁ := (196 * r ^ 3 + 21 * r ^ 2) / rootScale r
  second₂ := -441 * r ^ 3 / rootScale r
  first₂ := -1029 * r ^ 3 / rootScale r
  constant₂ := -196 * r ^ 3 / rootScale r

theorem atRoot_coefficients {r : ℂ} (h : levelQuadratic r = 0) (w : ℂ) :
    let z := r * (1 - w)
    let L := rootScale r
    let p := atRoot r
    9 * z * levelQuadratic z = w * L * (1 + p.second₁ * w + p.second₂ * w ^ 2) ∧
      -3 * r * (343 * z ^ 2 + 65 * z + 3) = L * (2 / 3 + p.first₁ * w + p.first₂ * w ^ 2) ∧
      7 * r ^ 2 * (28 * z + 3) = L * (p.constant₁ + p.constant₂ * w) := by
  have hL := rootScale_ne_zero h
  dsimp [atRoot]
  constructor
  · field_simp [hL]
    unfold levelQuadratic rootScale at *
    linear_combination (9 * r * (1 - w)) * h
  constructor
  · field_simp [hL]
    unfold levelQuadratic rootScale at *
    linear_combination (-27 * r) * h
  · field_simp [hL]
    ring

theorem rootSeries_analytic_both (r : ℂ) :
    AnalyticAt ℂ ((atRoot r).series 0).sum 0 ∧
      AnalyticAt ℂ ((atRoot r).series (1 / 3)).sum 0 :=
  ⟨(atRoot r).analytic_series (by norm_num) (by norm_num),
    (atRoot r).analytic_series (by norm_num) le_rfl⟩

noncomputable def eulerDifferential (f : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv f z

private theorem euler_cpow_mul {f : ℂ → ℂ} {z : ℂ} (s : ℝ)
    (hf : AnalyticAt ℂ f z) (hz : z ∈ Complex.slitPlane) :
    eulerDifferential (fun w : ℂ => w ^ (s : ℂ) * f w) z =
      z ^ (s : ℂ) * RootOperator.shiftedDifferential s f z := by
  have hz₀ : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hD := (Complex.hasStrictDerivAt_cpow_const (c := (s : ℂ)) hz).hasDerivAt.fun_mul
    hf.differentiableAt.hasDerivAt
  unfold eulerDifferential RootOperator.shiftedDifferential
  rw [hD.deriv, Complex.cpow_sub _ _ hz₀, Complex.cpow_one]
  simp only [Pi.add_apply, pow_one]
  field_simp [hz₀]
  ring

private theorem euler_euler_cpow_mul {f : ℂ → ℂ} {z : ℂ} (s : ℝ)
    (hf : AnalyticAt ℂ f z) (hz : z ∈ Complex.slitPlane) :
    eulerDifferential (eulerDifferential (fun w : ℂ => w ^ (s : ℂ) * f w)) z =
      z ^ (s : ℂ) * RootOperator.shiftedDifferential s (RootOperator.shiftedDifferential s f) z := by
  have he : AnalyticAt ℂ (RootOperator.shiftedDifferential s f) z :=
    ((analyticAt_id.pow 1).mul hf.deriv).add (analyticAt_const.mul hf)
  have heq : eulerDifferential (fun w : ℂ => w ^ (s : ℂ) * f w) =ᶠ[𝓝 z]
      (fun w : ℂ => w ^ (s : ℂ) * RootOperator.shiftedDifferential s f w) := by
    filter_upwards [hf.eventually_analyticAt, Complex.isOpen_slitPlane.mem_nhds hz] with w hw₁ hw₂
    exact euler_cpow_mul s hw₁ hw₂
  change z * deriv (eulerDifferential (fun w : ℂ => w ^ (s : ℂ) * f w)) z = _
  rw [heq.deriv_eq]
  exact euler_cpow_mul s he hz

/-- Each Frobenius power times its analytic factor solves the local
Euler equation for A279613 on the slit plane near the singularity. -/
theorem root_local_euler_equation {r : ℂ} (hr : levelQuadratic r = 0) {s : ℝ}
    (hs : s = 0 ∨ s = 1 / 3) :
    let f := ((atRoot r).series s).sum
    let y := fun w : ℂ => w ^ (s : ℂ) * f w
    (fun w : ℂ =>
      let z := r * (1 - w)
      9 * z * levelQuadratic z * (eulerDifferential (eulerDifferential y) w - eulerDifferential y w) +
        (-3 * r * (343 * z ^ 2 + 65 * z + 3)) * w * eulerDifferential y w +
        (7 * r ^ 2 * (28 * z + 3)) * w ^ 2 * y w) =ᶠ[𝓝[Complex.slitPlane] 0] 0 := by
  have h₀ : 0 ≤ s := by rcases hs with rfl | rfl <;> norm_num
  have h₁ : s ≤ 1 / 3 := by rcases hs with rfl | rfl <;> norm_num
  have ha := (atRoot r).analytic_series h₀ h₁
  have heq := (atRoot r).analytic_equation hs
  dsimp only at heq ⊢
  filter_upwards [ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    heq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hf hv hw
  change _ = (0 : ℂ)
  obtain ⟨hA, hB, hC⟩ := atRoot_coefficients hr w
  rw [hA, hB, hC, euler_euler_cpow_mul s hf hw, euler_cpow_mul s hf hw]
  simp only [RootOperator.differentialPolynomial, Pi.add_apply, Pi.zero_apply] at hv
  linear_combination (w * rootScale r * w ^ (s : ℂ)) * hv

/-- The analytic factors start at one by construction. -/
theorem RootOperator.series_sum_zero (p : RootOperator) (s : ℝ) : (p.series s).sum 0 = 1 := by
  change FormalMultilinearSeries.ofScalarsSum (p.coeff s) (0 : ℂ) = 1
  rw [FormalMultilinearSeries.ofScalarsSum_zero]
  simp [RootOperator.coeff]

/-- The local solutions of exponent zero and one third have nonzero
Euler Wronskian throughout a small punctured slit neighborhood. -/
theorem root_local_wronskian_nonzero (r : ℂ) :
    let f := ((atRoot r).series 0).sum
    let g := ((atRoot r).series (1 / 3)).sum
    let y := fun w : ℂ => w ^ (1 / 3 : ℂ) * g w
    ∀ᶠ w in 𝓝[Complex.slitPlane] 0,
      f w * eulerDifferential y w - eulerDifferential f w * y w ≠ 0 := by
  let f := ((atRoot r).series 0).sum
  let g := ((atRoot r).series (1 / 3)).sum
  let b := fun z => f z * RootOperator.shiftedDifferential (1 / 3) g z -
    eulerDifferential f z * g z
  obtain ⟨hf, hg⟩ : AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 := rootSeries_analytic_both r
  have hu : AnalyticAt ℂ (eulerDifferential f) 0 := analyticAt_id.mul hf.deriv
  have hv := RootOperator.analytic_shiftedDifferential (1 / 3) hg
  have hb : ContinuousAt b 0 := ((hf.mul hv).sub (hu.mul hg)).continuousAt
  have hb₀ : b 0 = (1 / 3 : ℂ) := by
    simp only [b, f, g, RootOperator.shiftedDifferential, eulerDifferential, Pi.add_apply,
      RootOperator.series_sum_zero, zero_pow (by decide : (1 : ℕ) ≠ 0), zero_mul,
      zero_add, sub_zero, mul_one, one_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
  have hb_ne : b 0 ≠ 0 := by rw [hb₀]; norm_num
  have hb' : ∀ᶠ z in 𝓝 (0 : ℂ), b z ≠ 0 := hb.eventually_ne hb_ne
  dsimp only
  filter_upwards [hb'.filter_mono nhdsWithin_le_nhds, hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hwB hwG hw
  have hz : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have he := euler_cpow_mul (1 / 3 : ℝ) hwG hw
  push_cast at he
  rw [he]
  change f w * (w ^ (1 / 3 : ℂ) * RootOperator.shiftedDifferential (1 / 3) g w) -
    eulerDifferential f w * (w ^ (1 / 3 : ℂ) * g w) ≠ 0
  rw [show f w * (w ^ (1 / 3 : ℂ) * RootOperator.shiftedDifferential (1 / 3) g w) -
      eulerDifferential f w * (w ^ (1 / 3 : ℂ) * g w) = w ^ (1 / 3 : ℂ) * b w by dsimp [b]; ring]
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hz)) hwB


end LevelSeven

end

section

open Filter
open scoped Topology

namespace LevelSeven

noncomputable section

def upperRoot : ℂ := ⟨-13 / 98, 3 * Real.sqrt 3 / 98⟩

private theorem upperRoot_sum : upperRoot + star upperRoot = -13 / 49 := by
  apply Complex.ext <;> norm_num [upperRoot, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im]

private theorem upperRoot_product : upperRoot * star upperRoot = 1 / 49 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, upperRoot]
    norm_num [Complex.div_re]
    nlinarith
  · norm_num [upperRoot, Complex.mul_im, Complex.div_im]
    ring

private theorem upperRoot_norm : ‖upperRoot‖ = 1 / 7 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : ‖upperRoot‖ ^ 2 = (1 / 7 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [upperRoot]
    nlinarith
  nlinarith [norm_nonneg upperRoot]

theorem levelQuadratic_factor (z : ℂ) : levelQuadratic z = 49 * (z - upperRoot) * (z - star upperRoot) := by
  unfold levelQuadratic
  linear_combination (49 * z) * upperRoot_sum - 49 * upperRoot_product

theorem upperRoot_is_root : levelQuadratic upperRoot = 0 := by
  rw [levelQuadratic_factor]
  simp

theorem levelQuadratic_conj_root {r : ℂ} (hr : levelQuadratic r = 0) :
    levelQuadratic (star r) = 0 := by
  simpa [levelQuadratic] using congrArg (star : ℂ → ℂ) hr

theorem levelQuadratic_root_norm {z : ℂ} (hz : levelQuadratic z = 0) : ‖z‖ = 1 / 7 := by
  rw [levelQuadratic_factor] at hz
  rcases (mul_eq_zero.mp hz) with h | h
  · have hh := (mul_eq_zero.mp h).resolve_left (by norm_num : (49 : ℂ) ≠ 0)
    rw [sub_eq_zero.mp hh, upperRoot_norm]
  · rw [sub_eq_zero.mp h, norm_star, upperRoot_norm]

theorem levelQuadratic_roots_eq_or_conj {z w : ℂ} (hz : levelQuadratic z = 0)
    (hw : levelQuadratic w = 0) : w = z ∨ w = star z := by
  have halves (u : ℂ) (hu : levelQuadratic u = 0) : u = upperRoot ∨ u = star upperRoot := by
    rw [levelQuadratic_factor] at hu
    rcases mul_eq_zero.mp hu with h | h
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num)))
    · exact Or.inr (sub_eq_zero.mp h)
  rcases halves z hz with h | h <;> rcases halves w hw with h' | h' <;>
    simp [h, h']

theorem levelQuadratic_normalized_factors {r : ℂ} (hr : levelQuadratic r = 0) (z : ℂ) :
    levelQuadratic z = (1 - z / r) * (1 - z / star r) := by
  have hroot : levelQuadratic upperRoot = 0 := by rw [levelQuadratic_factor]; simp
  have hcases := levelQuadratic_roots_eq_or_conj hroot hr
  have hp : r * star r = 1 / 49 := by
    rcases hcases with h | h <;> rw [h]
    · exact upperRoot_product
    · rw [star_star, mul_comm, upperRoot_product]
  have ha : r ≠ 0 := fun h => by simp [h] at hp
  have hb : star r ≠ 0 := fun h => by simp [h] at hp
  have hfactor : levelQuadratic z = 49 * (z - r) * (z - star r) := by
    rcases hcases with h | h
    · simpa only [h] using levelQuadratic_factor z
    · rw [h, star_star, levelQuadratic_factor]
      ring
  have hlinear (q : ℂ) (hq : q ≠ 0) : 1 - z / q = (q - z) / q := by field_simp [hq]
  rw [hlinear r ha, hlinear (star r) hb, div_mul_div_comm, div_eq_mul_inv, hp, hfactor]
  norm_num
  ring

theorem levelQuadratic_root_ne_conj {r : ℂ} (hr : levelQuadratic r = 0) : r ≠ star r := by
  have hroot : levelQuadratic upperRoot = 0 := by rw [levelQuadratic_factor]; simp
  have hne : upperRoot ≠ star upperRoot := by
    intro h
    have hi := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at hi
    have hp : 0 < upperRoot.im := by
      change 0 < 3 * Real.sqrt 3 / 98
      positivity
    linarith
  rcases levelQuadratic_roots_eq_or_conj hroot hr with h | h
  · simpa only [h] using hne
  · simpa only [h, star_star] using hne.symm

theorem levelQuadratic_ne_zero_on_disk {z : ℂ} (hz : z ∈ Metric.ball 0 (1 / 7)) : levelQuadratic z ≠ 0 := by
  intro h
  have hn : ‖z‖ < 1 / 7 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  exact hn.ne (levelQuadratic_root_norm h)

def rootCoordinate (r w : ℂ) := r * (1 - w)

private def rootWeightA (r w : ℂ) := 9 * rootCoordinate r w * levelQuadratic (rootCoordinate r w)
private def rootWeightB (r w : ℂ) :=
  -3 * r * (343 * rootCoordinate r w ^ 2 + 65 * rootCoordinate r w + 3)
private def rootWeightC (r w : ℂ) := 7 * r ^ 2 * (28 * rootCoordinate r w + 3)

private theorem euler_euler_sub {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    eulerDifferential (eulerDifferential f) w - eulerDifferential f w = w ^ 2 * deriv (deriv f) w := by
  have hd := (hasDerivAt_id w).fun_mul hf.deriv.differentiableAt.hasDerivAt
  have hd' : deriv (eulerDifferential f) w = deriv f w + w * deriv (deriv f) w := by
    simpa only [eulerDifferential, id_eq, one_mul] using! hd.deriv
  change w * deriv (eulerDifferential f) w - w * deriv f w = _
  rw [hd']
  ring

private theorem rootCoordinate_hasDerivAt (r w : ℂ) : HasDerivAt (rootCoordinate r) (-r) w := by
  simpa only [rootCoordinate, id_eq, mul_neg, mul_one] using!
    ((hasDerivAt_id w).const_sub (1 : ℂ)).const_mul r

private theorem rootCoordinate_deriv_comp {f : ℂ → ℂ} {r w : ℂ}
    (hf : AnalyticAt ℂ f (rootCoordinate r w)) :
    deriv (f ∘ rootCoordinate r) w = deriv f (rootCoordinate r w) * (-r) :=
  (hf.differentiableAt.hasDerivAt.comp w (rootCoordinate_hasDerivAt r w)).deriv

private theorem rootCoordinate_second_deriv_comp {f : ℂ → ℂ} {r w : ℂ}
    (hf : AnalyticAt ℂ f (rootCoordinate r w)) :
    deriv (deriv (f ∘ rootCoordinate r)) w = r ^ 2 * deriv (deriv f) (rootCoordinate r w) := by
  have hc : ContinuousAt (rootCoordinate r) w := (rootCoordinate_hasDerivAt r w).continuousAt
  have he : deriv (f ∘ rootCoordinate r) =ᶠ[𝓝 w] (fun t => deriv f (rootCoordinate r t) * (-r)) := by
    filter_upwards [hc.eventually hf.eventually_analyticAt] with t ht
    exact rootCoordinate_deriv_comp ht
  have hd := (hf.deriv.differentiableAt.hasDerivAt.comp w (rootCoordinate_hasDerivAt r w)).mul_const (-r)
  change HasDerivAt (fun t => deriv f (rootCoordinate r t) * (-r)) _ w at hd
  rw [he.deriv_eq, hd.deriv]
  ring

/-- The verified origin solution solves the same ordinary equation after
the affine coordinate change used at either singularity. -/
theorem origin_coordinate_equation {r w : ℂ}
    (hw : rootCoordinate r w ∈ Metric.ball 0 (1 / 7)) (h₀ : rootCoordinate r w ≠ 0) :
    let F := originSeries.sum ∘ rootCoordinate r
    rootWeightA r w * deriv (deriv F) w + rootWeightB r w * deriv F w + rootWeightC r w * F w = 0 := by
  let z := rootCoordinate r w
  let y := originSeries.sum
  have hy : AnalyticAt ℂ y z := originSeries_analytic_on_disk z hw
  have hEq := origin_euler_equation_on_disk hw
  have hE : analyticEuler (analyticEuler y) z = z ^ 2 * deriv (deriv y) z + z * deriv y z := by
    have h := euler_euler_sub hy
    change analyticEuler (analyticEuler y) z - z * deriv y z = _ at h
    linear_combination h
  change (49 * z ^ 2 + 13 * z + 1) * analyticEuler (analyticEuler y) z +
    (196 * z ^ 2 + 26 * z) / 3 * (z * deriv y z) + (196 * z ^ 2 + 21 * z) / 9 * y z = 0 at hEq
  rw [hE] at hEq
  dsimp only
  rw [rootCoordinate_second_deriv_comp hy, rootCoordinate_deriv_comp hy]
  change rootWeightA r w * (r ^ 2 * deriv (deriv y) z) +
    rootWeightB r w * (deriv y z * (-r)) + rootWeightC r w * y z = 0
  apply (mul_left_cancel₀ h₀)
  rw [mul_zero]
  simp only [rootWeightA, rootWeightB, rootWeightC, levelQuadratic]
  change z * (9 * z * (1 + 13 * z + 49 * z ^ 2) * (r ^ 2 * deriv (deriv y) z) +
    -3 * r * (343 * z ^ 2 + 65 * z + 3) * (deriv y z * -r) + 7 * r ^ 2 * (28 * z + 3) * y z) = 0
  linear_combination (9 * r ^ 2) * hEq

/-- The two Frobenius solutions also satisfy the ordinary equation in
the slit neighborhood. -/
theorem root_coordinate_equation {r : ℂ} (hr : levelQuadratic r = 0) {s : ℝ}
    (hs : s = 0 ∨ s = 1 / 3) :
    let F := fun w : ℂ => w ^ (s : ℂ) * ((atRoot r).series s).sum w
    ∀ᶠ w in 𝓝[Complex.slitPlane] 0,
      rootWeightA r w * deriv (deriv F) w + rootWeightB r w * deriv F w + rootWeightC r w * F w = 0 := by
  have h₀ : 0 ≤ s := by rcases hs with rfl | rfl <;> norm_num
  have h₁ : s ≤ 1 / 3 := by rcases hs with rfl | rfl <;> norm_num
  have ha := (atRoot r).analytic_series h₀ h₁
  have heq := root_local_euler_equation hr hs
  dsimp only at heq ⊢
  filter_upwards [ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, heq, self_mem_nhdsWithin] with w hf he hw
  have hp : AnalyticAt ℂ (fun t : ℂ => t ^ (s : ℂ)) w := analyticAt_id.cpow analyticAt_const hw
  have hS : AnalyticAt ℂ (fun t : ℂ => t ^ (s : ℂ) * ((atRoot r).series s).sum t) w := hp.mul hf
  have hEuler := euler_euler_sub hS
  rw [hEuler] at he
  have hw₀ : w ≠ 0 := Complex.slitPlane_ne_zero hw
  apply (mul_left_cancel₀ (pow_ne_zero 2 hw₀))
  rw [mul_zero]
  simp only [rootWeightA, rootWeightB, rootWeightC, rootCoordinate, eulerDifferential, Pi.zero_apply] at he ⊢
  linear_combination he

def regularRoot (r : ℂ) := ((atRoot r).series 0).sum
def fractionalRoot (r : ℂ) (w : ℂ) := w ^ (1 / 3 : ℂ) * ((atRoot r).series (1 / 3)).sum w

def rootLens (δ : ℝ) : Set ℂ := Metric.ball 0 δ ∩ Metric.ball 1 1

theorem rootLens_slit {δ : ℝ} {w : ℂ} (hw : w ∈ rootLens δ) : w ∈ Complex.slitPlane := by
  have hn : ‖w - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw.2
  have h := Complex.mem_slitPlane_of_norm_lt_one hn
  rwa [show (1 : ℂ) + (w - 1) = w by ring] at h

private theorem rootLens_coordinate {δ : ℝ} {r w : ℂ} (hr : levelQuadratic r = 0)
    (hδ : δ ≤ 1 / 2) (hw : w ∈ rootLens δ) :
    rootCoordinate r w ∈ Metric.ball 0 (1 / 7) ∧ rootCoordinate r w ≠ 0 := by
  have hR := levelQuadratic_root_norm hr
  have hn : ‖w - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw.2
  have hsmall : ‖w‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hw.1
  have hr₀ : r ≠ 0 := by
    intro h
    norm_num [h] at hR
  have hw₁ : w ≠ 1 := by
    intro h
    rw [h, norm_one] at hsmall
    linarith
  refine ⟨?_, mul_ne_zero hr₀ (sub_ne_zero.mpr hw₁.symm)⟩
  rw [Metric.mem_ball, dist_zero_right, rootCoordinate, norm_mul, hR, norm_sub_rev]
  nlinarith

private theorem rootLens_nonempty {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) : (rootLens δ).Nonempty := by
  refine ⟨((δ / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- At either finite root the origin solution is a linear combination of
the two verified Frobenius solutions on the overlap with the origin disk. -/
theorem origin_matches_at_root {r : ℂ} (hr : levelQuadratic r = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ α β : ℂ, Set.EqOn (originSeries.sum ∘ rootCoordinate r)
      (fun w => α * regularRoot r w + β * fractionalRoot r w) (rootLens δ) := by
  let f := regularRoot r
  let g := fractionalRoot r
  let y := originSeries.sum ∘ rootCoordinate r
  let a := rootWeightA r
  let b := rootWeightB r
  let c := rootWeightC r
  let residual := fun u : ℂ → ℂ => a * deriv (deriv u) + b * deriv u + c * u
  have hfa : AnalyticAt ℂ f 0 := (rootSeries_analytic_both r).1
  have hga := (rootSeries_analytic_both r).2
  have heqf : ∀ᶠ w in 𝓝[Complex.slitPlane] 0, residual f w = 0 := by
    have he := root_coordinate_equation hr (s := 0) (Or.inl rfl)
    simpa only [Complex.ofReal_zero, Complex.cpow_zero, one_mul, residual, Pi.add_apply,
      Pi.mul_apply, a, b, c, f, regularRoot] using he
  have heqg : ∀ᶠ w in 𝓝[Complex.slitPlane] 0, residual g w = 0 := by
    have he := root_coordinate_equation hr (s := 1 / 3) (Or.inr rfl)
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, residual,
      Pi.add_apply, Pi.mul_apply, a, b, c, g, fractionalRoot] using! he
  have hW : ∀ᶠ w in 𝓝[Complex.slitPlane] 0,
      f w * deriv g w - deriv f w * g w ≠ 0 := by
    filter_upwards [root_local_wronskian_nonzero r] with w hw hzero
    change f w * (w * deriv g w) - w * deriv f w * g w ≠ 0 at hw
    apply hw
    linear_combination w * hzero
  have hData : ∀ᶠ w in 𝓝[Complex.slitPlane] 0, AnalyticAt ℂ f w ∧ AnalyticAt ℂ g w ∧
      residual f w = 0 ∧ residual g w = 0 ∧ f w * deriv g w - deriv f w * g w ≠ 0 := by
    filter_upwards [hfa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hga.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, heqf, heqg, hW,
      self_mem_nhdsWithin] with w hf hg hF hG hW hw
    have hp : AnalyticAt ℂ (fun t : ℂ => t ^ (1 / 3 : ℂ)) w := analyticAt_id.cpow analyticAt_const hw
    exact ⟨hf, hp.mul hg, hF, hG, hW⟩
  obtain ⟨ε, hε, hεData⟩ := Metric.mem_nhdsWithin_iff.mp hData
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ₁ : δ ≤ 1 / 2 := min_le_right _ _
  have hD (w : ℂ) (hw : w ∈ rootLens δ) : AnalyticAt ℂ f w ∧ AnalyticAt ℂ g w ∧
      residual f w = 0 ∧ residual g w = 0 ∧ f w * deriv g w - deriv f w * g w ≠ 0 :=
    hεData ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, rootLens_slit hw⟩
  have hY (w : ℂ) (hw : w ∈ rootLens δ) : AnalyticAt ℂ y w ∧ residual y w = 0 ∧ a w ≠ 0 := by
    obtain ⟨hcoord, hz₀⟩ := rootLens_coordinate hr hδ₁ hw
    have hh : AnalyticAt ℂ (rootCoordinate r) w := by unfold rootCoordinate; fun_prop
    refine ⟨(originSeries_analytic_on_disk _ hcoord).comp hh, origin_coordinate_equation hcoord hz₀, ?_⟩
    exact mul_ne_zero (mul_ne_zero (by norm_num) hz₀) (levelQuadratic_ne_zero_on_disk hcoord)
  obtain ⟨w₀, hw₀⟩ := rootLens_nonempty hδ hδ₁
  obtain ⟨hf, hg, _, _, hW'⟩ := hD w₀ hw₀
  obtain ⟨hy, _, hA⟩ := hY w₀ hw₀
  have hOpen : IsOpen (rootLens δ) := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hIn : ∀ᶠ w in 𝓝 w₀, w ∈ rootLens δ := hOpen.mem_nhds hw₀
  have hF : residual f =ᶠ[𝓝 w₀] 0 := hIn.mono fun w hw => (hD w hw).2.2.1
  have hG : residual g =ᶠ[𝓝 w₀] 0 := hIn.mono fun w hw => (hD w hw).2.2.2.1
  have hyEq : residual y =ᶠ[𝓝 w₀] 0 := hIn.mono fun w hw => (hY w hw).2.1
  have ha : AnalyticAt ℂ a w₀ := by unfold a rootWeightA rootCoordinate levelQuadratic; fun_prop
  have hb : AnalyticAt ℂ b w₀ := by unfold b rootWeightB rootCoordinate; fun_prop
  have hc : AnalyticAt ℂ c w₀ := by unfold c rootWeightC rootCoordinate; fun_prop
  obtain ⟨α, β, hlocal⟩ := analytic_second_order_match ha hb hc hA hf hg hy hF hG hyEq hW'
  have hyN : AnalyticOnNhd ℂ y (rootLens δ) := fun w hw => (hY w hw).1
  have hfgN : AnalyticOnNhd ℂ (fun w => α * f w + β * g w) (rootLens δ) := by
    intro w hw
    obtain ⟨hf', hg', _⟩ := hD w hw
    exact (analyticAt_const.mul hf').add (analyticAt_const.mul hg')
  have hpre : IsPreconnected (rootLens δ) :=
    ((convex_ball (0 : ℂ) δ).inter (convex_ball (1 : ℂ) 1)).isPreconnected
  exact ⟨δ, hδ, α, β, hyN.eqOn_of_preconnected_of_eventuallyEq hfgN hpre hw₀ hlocal⟩

/-- A matching formula with a zero fractional coefficient is holomorphic
through the root itself. -/
theorem origin_extends_at_root_of_zero_fractional {r : ℂ} (hr : levelQuadratic r = 0)
    {δ : ℝ} (hδ : 0 < δ) {α : ℂ}
    (hEq : Set.EqOn (originSeries.sum ∘ rootCoordinate r)
      (fun w => α * regularRoot r w) (rootLens δ)) :
    ∃ s > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball r s) ∧
      Set.EqOn g originSeries.sum (Metric.ball r s ∩ Metric.ball 0 (1 / 7)) := by
  have hnorm := levelQuadratic_root_norm hr
  have hnorm₀ : 0 < ‖r‖ := by rw [hnorm]; norm_num
  have hr₀ : r ≠ 0 := norm_pos_iff.mp hnorm₀
  have hf : AnalyticAt ℂ (regularRoot r) 0 :=
    (atRoot r).analytic_series le_rfl (by norm_num)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  let s := ‖r‖ * min δ ε
  let q (z : ℂ) := 1 - z / r
  let g (z : ℂ) := α * regularRoot r (q z)
  have hq₀ (z : ℂ) : q z = (r - z) / r := by
    dsimp [q]
    field_simp [hr₀]
  have hq (z : ℂ) (hz : z ∈ Metric.ball r s) : ‖q z‖ < min δ ε := by
    rw [hq₀, norm_div, norm_sub_rev, div_lt_iff₀ hnorm₀, mul_comm]
    simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hqa (z : ℂ) : AnalyticAt ℂ q z := by dsimp [q]; fun_prop
  refine ⟨s, mul_pos hnorm₀ (lt_min hδ hε), g, ?_, ?_⟩
  · intro z hz
    have hmem : q z ∈ Metric.ball 0 ε := by
      simpa only [Metric.mem_ball, dist_zero_right] using (hq z hz).trans_le (min_le_right _ _)
    exact analyticAt_const.mul ((hεsub hmem).comp (hqa z))
  · intro z hz
    have hw : q z ∈ rootLens δ := by
      refine ⟨?_, ?_⟩
      · simpa only [Metric.mem_ball, dist_zero_right] using (hq z hz.1).trans_le (min_le_left _ _)
      · rw [Metric.mem_ball, dist_eq_norm, show q z - 1 = -(z / r) by dsimp [q]; ring,
          norm_neg, norm_div, div_lt_iff₀ hnorm₀, one_mul, hnorm]
        simpa only [Metric.mem_ball, dist_zero_right] using hz.2
    have he : rootCoordinate r (q z) = z := by
      unfold rootCoordinate q
      field_simp [hr₀]
      ring
    have h := hEq hw
    change originSeries.sum (rootCoordinate r (q z)) = g z at h
    rw [he] at h
    exact h.symm


end

end LevelSeven

end

section

open Complex

namespace LevelSeven

noncomputable section

def levelSevenAngle : ℝ := Real.arctan (3 * Real.sqrt 3 / 13) - Real.pi

private theorem upperRoot_inverse :
    upperRoot⁻¹ = (⟨-13 / 2, -3 * Real.sqrt 3 / 2⟩ : ℂ) := by
  have hR : ‖upperRoot‖ = 1 / 7 := levelQuadratic_root_norm upperRoot_is_root
  have h₀ : upperRoot ≠ 0 := norm_pos_iff.mp (by rw [hR]; norm_num)
  apply mul_left_cancel₀ h₀
  rw [mul_inv_cancel₀ h₀]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · norm_num [upperRoot, Complex.mul_re]
    nlinarith
  · norm_num [upperRoot, Complex.mul_im]
    ring

theorem upperRoot_normalized_inverse :
    (1 / 7 : ℂ) * upperRoot⁻¹ = exp ((levelSevenAngle : ℂ) * I) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden : Real.sqrt (1 + (3 * Real.sqrt 3 / 13) ^ 2) = 14 / 13 := by
    rw [show 1 + (3 * Real.sqrt 3 / 13) ^ 2 = (14 / 13 : ℝ) ^ 2 by nlinarith]
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 13)]
  rw [upperRoot_inverse, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  apply Complex.ext
  · simp only [levelSevenAngle, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero,
      Real.cos_sub_pi, Real.cos_arctan, hden]
    norm_num [Complex.div_re, Complex.div_im]
  · simp only [levelSevenAngle, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
      Real.sin_sub_pi, Real.sin_arctan, hden]
    norm_num [Complex.div_re, Complex.div_im]
    ring

/-- The sum of a complex oscillation and its conjugate has positive
cosine amplitude whenever its complex coefficient is nonzero. -/
theorem realPart_conjugate_oscillation (K : ℂ) (θ : ℝ) (n : ℕ) :
    let u := K * (exp ((θ : ℂ) * I)) ^ n
    (u + star u).re = 2 * ‖K‖ * Real.cos ((n : ℝ) * θ + K.arg) := by
  let u := K * (exp ((θ : ℂ) * I)) ^ n
  have hu : u = (‖K‖ : ℂ) * exp ((((n : ℝ) * θ + K.arg : ℝ) : ℂ) * I) := by
    dsimp [u]
    rw [← Complex.exp_nat_mul]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I K]
    rw [mul_assoc, ← exp_add]
    congr 1
    push_cast
    ring
  change (u + star u).re = _
  rw [hu]
  simp only [Complex.star_def, Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, add_zero, Real.exp_zero, one_mul]
  ring


end
end LevelSeven

end

section

namespace LevelSeven

open PowerSeries
open scoped PowerSeries

variable {K : Type*} [Field K] [CharZero K]

open OMA.S_oeis_a279613 (u7)

noncomputable def generating : ℚ⟦X⟧ := mk u7

noncomputable def euler (f : K⟦X⟧) : K⟦X⟧ := X * derivative K f

noncomputable def shift (a : K) (f : K⟦X⟧) : K⟦X⟧ := euler f + C a * f

noncomputable def eulerRecurrence (f : K⟦X⟧) : K⟦X⟧ :=
  let e := euler
  let e1 := shift 1
  let e2 := shift 2
  e (e (e (e f))) + X ^ 1 *
    (C 26 * e (e (e (e f))) + C 52 * e (e (e f)) + C 58 * e (e f) +
      C 32 * e f + C 7 * f) + X ^ 2 *
    (C 267 * e1 (e1 (e1 (e1 f))) + C 268 * e1 (e1 f) + C 18 * f) + X ^ 3 *
    (C 1274 * e2 (e2 (e2 (e2 f))) - C 2548 * e2 (e2 (e2 f)) +
      C 2842 * e2 (e2 f) - C 1568 * e2 f + C 343 * f) + X ^ 4 *
    (C 2401 * e2 (e2 (e2 (e2 f))))

@[simp] theorem coeff_euler (f : K⟦X⟧) (n : ℕ) : coeff n (euler f) = (n : K) * coeff n f := by
  cases n with
  | zero => simp [euler]
  | succ n =>
    rw [euler, coeff_succ_X_mul, coeff_derivative, mul_comm]
    norm_cast

@[simp] theorem coeff_shift (a : K) (f : K⟦X⟧) (n : ℕ) :
    coeff n (shift a f) = ((n : K) + a) * coeff n f := by
  simp [shift, add_mul]

omit [CharZero K] in
private lemma euler_add (f g : K⟦X⟧) : euler (f + g) = euler f + euler g := by
  simp [euler, mul_add]

omit [CharZero K] in
private lemma euler_const_mul (a : K) (f : K⟦X⟧) :
    euler (C a * f) = C a * euler f := by
  simp [euler, Derivation.leibniz, smul_eq_mul, mul_left_comm]

omit [CharZero K] in
private lemma shift_twice (a : K) (f : K⟦X⟧) :
    shift a (shift a f) = euler (euler f) + C (2 * a) * euler f + C (a ^ 2) * f := by
  simp only [shift, euler_add, euler_const_mul, map_mul, map_pow, map_ofNat]
  ring

omit [CharZero K] in
private lemma shift_three_times (a : K) (f : K⟦X⟧) :
    shift a (shift a (shift a f)) = euler (euler (euler f)) +
      C (3 * a) * euler (euler f) + C (3 * a ^ 2) * euler f + C (a ^ 3) * f := by
  change euler (shift a (shift a f)) + C a * shift a (shift a f) = _
  rw [shift_twice]
  simp only [euler_add, euler_const_mul]
  simp only [map_mul, map_pow, map_ofNat]
  ring

omit [CharZero K] in
private lemma shift_four_times (a : K) (f : K⟦X⟧) :
    shift a (shift a (shift a (shift a f))) = euler (euler (euler (euler f))) +
      C (4 * a) * euler (euler (euler f)) + C (6 * a ^ 2) * euler (euler f) +
      C (4 * a ^ 3) * euler f + C (a ^ 4) * f := by
  rw [shift_twice a (shift a (shift a f)), shift_twice a f]
  simp only [euler_add, euler_const_mul]
  simp only [map_mul, map_pow, map_ofNat]
  ring

omit [CharZero K] in
/-- Expanding the recurrence operator gives the coefficients of the symmetric cube. -/
theorem eulerRecurrence_eq_expanded (f : K⟦X⟧) :
    let t : K⟦X⟧ := X
    let e := euler
    let D := 49 * t ^ 2 + 13 * t + 1
    eulerRecurrence f = D ^ 2 * e (e (e (e f))) + 4 * t * (98 * t + 13) * D * e (e (e f)) +
      (57624 * t ^ 4 + 18130 * t ^ 3 + 1870 * t ^ 2 + 58 * t) * e (e f) +
      (76832 * t ^ 4 + 19992 * t ^ 3 + 1604 * t ^ 2 + 32 * t) * e f +
      (38416 * t ^ 4 + 8575 * t ^ 3 + 553 * t ^ 2 + 7 * t) * f := by
  simp only [eulerRecurrence, shift_four_times]
  simp only [shift_three_times]
  simp only [shift_twice]
  simp only [shift]
  norm_num only [map_ofNat, map_one]
  ring

/-- A formal solution of the fourth-order Euler equation is determined
by its constant coefficient. -/
theorem eulerRecurrence_unique {f g : K⟦X⟧} (h₀ : coeff 0 f = coeff 0 g)
    (hf : eulerRecurrence f = 0) (hg : eulerRecurrence g = 0) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simpa [hn] using h₀
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    have h₁ := ih (n - 1) (by omega)
    have h₂ := ih (n - 2) (by omega)
    have h₃ := ih (n - 3) (by omega)
    have h₄ := ih (n - 4) (by omega)
    have ha := congrArg (coeff n) hf
    have hb := congrArg (coeff n) hg
    simp only [eulerRecurrence, map_add, map_sub, map_zero, coeff_X_pow_mul', coeff_C_mul,
      coeff_euler, coeff_shift] at ha hb
    rw [h₁, h₂, h₃, h₄] at ha
    have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
    apply mul_left_cancel₀ (pow_ne_zero 4 hnK)
    linear_combination ha - hb

set_option maxHeartbeats 400000 in
/-- The fourth-order Euler equation for the exact sequence in the statement. -/
theorem generating_satisfies_euler : eulerRecurrence generating = 0 := by
  ext m
  rcases m with _ | _ | _ | _ | n
  all_goals simp only [eulerRecurrence, map_add, map_sub, map_zero, coeff_X_pow_mul',
    coeff_C_mul, coeff_euler, coeff_shift, generating, coeff_mk]
  all_goals try (norm_num [u7]; done)
  change _ + (if 1 ≤ n + 4 then _ else _) + (if 2 ≤ n + 4 then _ else _) +
    (if 3 ≤ n + 4 then _ else _) + (if 4 ≤ n + 4 then _ else _) = 0
  rw [if_pos (by omega : 1 ≤ n + 4), if_pos (by omega : 2 ≤ n + 4),
    if_pos (by omega : 3 ≤ n + 4), if_pos (by omega : 4 ≤ n + 4)]
  rw [show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
    show n + 4 - 3 = n + 1 by omega, show n + 4 - 4 = n by omega]
  push_cast
  have hrec := OMA.S_oeis_a279613.u7.eq_5 n
  have hn : ((n : ℚ) + 3 + 1) ^ 4 ≠ 0 := by positivity
  apply (eq_div_iff hn).mp at hrec
  linear_combination hrec

/-- The canonical generating series satisfies the expanded fourth-order equation. -/
theorem generating_satisfies_expanded_euler :
    let t : ℚ⟦X⟧ := X
    let e := euler
    let f := generating
    let D := 49 * t ^ 2 + 13 * t + 1
    D ^ 2 * e (e (e (e f))) + 4 * t * (98 * t + 13) * D * e (e (e f)) +
      (57624 * t ^ 4 + 18130 * t ^ 3 + 1870 * t ^ 2 + 58 * t) * e (e f) +
      (76832 * t ^ 4 + 19992 * t ^ 3 + 1604 * t ^ 2 + 32 * t) * e f +
      (38416 * t ^ 4 + 8575 * t ^ 3 + 553 * t ^ 2 + 7 * t) * f = 0 :=
  (eulerRecurrence_eq_expanded generating).symm.trans generating_satisfies_euler


end LevelSeven

end

section

open scoped LaurentSeries PowerSeries
open HahnSeries

noncomputable section

namespace LevelSeven

variable {K : Type*} [Field K]

local instance : Algebra ℤ K⸨X⸩ := Ring.toIntAlgebra _

theorem laurent_charZero [CharZero K] : CharZero K⸨X⸩ :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : K →+* K⸨X⸩)) HahnSeries.C_injective

private noncomputable def laurentEulerFun (x : K⸨X⸩) : K⸨X⸩ :=
  HahnSeries.ofSuppBddBelow (fun j : ℤ => (j : K) * x.coeff j) <| by
    refine ⟨x.order, fun j hj => ?_⟩
    contrapose! hj
    simp [HahnSeries.coeff_eq_zero_of_lt_order hj]

@[simp] private theorem coeff_laurentEulerFun (x : K⸨X⸩) (j : ℤ) :
    (laurentEulerFun x).coeff j = (j : K) * x.coeff j := rfl

private theorem laurentEulerFun_support (x : K⸨X⸩) : (laurentEulerFun x).support ⊆ x.support := by
  intro j hj
  contrapose! hj
  simp only [HahnSeries.mem_support, not_not, coeff_laurentEulerFun] at hj ⊢
  rw [hj, mul_zero]

private noncomputable def laurentEulerAdd : K⸨X⸩ →+ K⸨X⸩ where
  toFun := laurentEulerFun
  map_zero' := by ext j; simp
  map_add' x y := by
    ext j
    simp only [coeff_laurentEulerFun, HahnSeries.coeff_add, mul_add]

/-- The logarithmic derivative acts on a Laurent coefficient by its integer degree. -/
noncomputable def laurentEuler : Derivation ℤ K⸨X⸩ K⸨X⸩ where
  toFun := laurentEulerFun
  map_add' := laurentEulerAdd.map_add
  map_smul' := by
    intro r x
    rw [RingHom.id_apply]
    change laurentEulerFun ((Algebra.toModule : Module ℤ K⸨X⸩).smul r x) = _
    rw [int_smul_eq_zsmul (Algebra.toModule : Module ℤ K⸨X⸩) r x]
    exact map_zsmul (laurentEulerAdd (K := K)) r x
  map_one_eq_zero' := by
    change laurentEulerFun (1 : K⸨X⸩) = 0
    ext j
    by_cases hj : j = 0 <;> simp [coeff_laurentEulerFun, HahnSeries.coeff_one, hj]
  leibniz' x y := by
    change laurentEulerFun (x * y) = x * laurentEulerFun y + y * laurentEulerFun x
    rw [mul_comm y (laurentEulerFun x)]
    ext j
    rw [coeff_laurentEulerFun, HahnSeries.coeff_add,
      HahnSeries.coeff_mul_right' y.isPWO_support (laurentEulerFun_support y),
      HahnSeries.coeff_mul_left' x.isPWO_support (laurentEulerFun_support x),
      HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij hij
    have hsum : ij.1 + ij.2 = j := (Finset.mem_antidiagonal.mp hij).2.2
    rw [← hsum]
    simp only [coeff_laurentEulerFun, Int.cast_add]
    ring

@[simp] theorem coeff_laurentEuler (x : K⸨X⸩) (j : ℤ) :
    (laurentEuler x).coeff j = (j : K) * x.coeff j := rfl

noncomputable abbrev powerSeriesToLaurent : K⟦X⟧ →+* K⸨X⸩ := HahnSeries.ofPowerSeries ℤ K

theorem powerSeriesToLaurent_injective : Function.Injective (powerSeriesToLaurent (K := K)) :=
  HahnSeries.ofPowerSeries_injective

theorem laurentEuler_X : laurentEuler (powerSeriesToLaurent (PowerSeries.X : K⟦X⟧)) =
    powerSeriesToLaurent PowerSeries.X := by
  rw [HahnSeries.ofPowerSeries_X]
  ext j
  by_cases hj : j = 1 <;> simp [hj]

theorem laurentEuler_powerSeriesToLaurent (f : K⟦X⟧) :
    laurentEuler (powerSeriesToLaurent f) =
      powerSeriesToLaurent (PowerSeries.X * PowerSeries.derivative K f) := by
  ext j
  change (j : K) * ((f : K⸨X⸩).coeff j) =
    ((PowerSeries.X * PowerSeries.derivative K f : K⟦X⟧) : K⸨X⸩).coeff j
  cases j with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring
  | negSucc n => simp only [PowerSeries.coeff_coe, Int.negSucc_lt_zero, if_pos, mul_zero]


end LevelSeven

end

end

section

namespace LevelSeven

section Universal

variable {S : Type*} [CommRing S]

/-- The third symmetric power of a second-order differential equation. -/
theorem symmetricCube (d : Derivation ℤ S S) (p q y : S)
    (hy : d (d y) = -(p * d y) - q * y) :
    d (d (d (d (y ^ 3)))) +
      6 * p * d (d (d (y ^ 3))) +
      (4 * d p + 11 * p ^ 2 + 10 * q) * d (d (y ^ 3)) +
      (d (d p) + 7 * p * d p + 6 * p ^ 3 + 10 * d q + 30 * p * q) * d (y ^ 3) +
      (3 * d (d q) + 6 * q * d p + 15 * p * d q + 18 * p ^ 2 * q + 9 * q ^ 2) *
        y ^ 3 = 0 := by
  simp only [pow_succ, pow_zero, one_mul, Derivation.leibniz, smul_eq_mul,
    map_add, map_sub, map_neg, hy]
  ring

end Universal

section LevelSeven

variable {K : Type*} [Field K] [CharZero K]

def denominator (t : K) : K := 49 * t ^ 2 + 13 * t + 1
def secondLinear (t : K) : K := (196 * t ^ 2 + 26 * t) / 3
def secondConstant (t : K) : K := (196 * t ^ 2 + 21 * t) / 9

def fourthThree (t : K) : K := 4 * t * (98 * t + 13) * denominator t
def fourthTwo (t : K) : K := 57624 * t ^ 4 + 18130 * t ^ 3 + 1870 * t ^ 2 + 58 * t
def fourthOne (t : K) : K := 76832 * t ^ 4 + 19992 * t ^ 3 + 1604 * t ^ 2 + 32 * t
def fourthZero (t : K) : K := 38416 * t ^ 4 + 8575 * t ^ 3 + 553 * t ^ 2 + 7 * t

def ordinaryFour (t : K) : K := t ^ 4 * denominator t ^ 2
def ordinaryThree (t : K) : K :=
  2 * t ^ 3 * denominator t * (343 * t ^ 2 + 65 * t + 3)
def ordinaryTwo (t : K) : K :=
  t ^ 2 * (132055 * t ^ 4 + 49980 * t ^ 3 + 6943 * t ^ 2 + 396 * t + 7)
def ordinaryOne (t : K) : K :=
  t * (156065 * t ^ 4 + 47040 * t ^ 3 + 4809 * t ^ 2 + 168 * t + 1)

omit [CharZero K] in
/-- Convert the Euler operator `t d/dt` to ordinary derivatives. -/
theorem euler_to_ordinary (d : Derivation ℤ K K) (t y : K) (ht : d t = 1) :
    let e := fun u => t * d u
    denominator t ^ 2 * e (e (e (e y))) + fourthThree t * e (e (e y)) +
      fourthTwo t * e (e y) + fourthOne t * e y + fourthZero t * y =
      ordinaryFour t * d (d (d (d y))) + ordinaryThree t * d (d (d y)) +
      ordinaryTwo t * d (d y) + ordinaryOne t * d y + fourthZero t * y := by
  dsimp only
  simp only [Derivation.leibniz, smul_eq_mul, map_add, ht, mul_one]
  unfold fourthThree fourthTwo fourthOne ordinaryFour ordinaryThree ordinaryTwo ordinaryOne
    denominator
  ring

/-- The ordinary equation at either root of the quadratic has indicial
exponents `0`, `1/3`, `2/3`, and `1`. The three inputs below are its
coefficients at local orders two, one, and zero respectively. -/
theorem indicial_at_root (t a : K) (ht : denominator t = 0) :
    let c4 := t ^ 4 * (98 * t + 13) ^ 2
    let c3 := 2 * t ^ 3 * (98 * t + 13) * (343 * t ^ 2 + 65 * t + 3)
    c4 * (a * (a - 1) * (a - 2) * (a - 3)) +
      c3 * (a * (a - 1) * (a - 2)) + ordinaryTwo t * (a * (a - 1)) =
      c4 * a * (a - 1) * (a - 1 / 3) * (a - 2 / 3) := by
  dsimp only
  have h3 : 2 * t ^ 3 * (98 * t + 13) * (343 * t ^ 2 + 65 * t + 3) =
      4 * (t ^ 4 * (98 * t + 13) ^ 2) := by
    unfold denominator at ht
    linear_combination (6 * t ^ 3 * (98 * t + 13)) * ht
  have h2 : ordinaryTwo t = (20 / 9) * (t ^ 4 * (98 * t + 13) ^ 2) := by
    unfold ordinaryTwo denominator at *
    linear_combination (t ^ 2 * (7 + 305 * t + (20335 / 9) * t ^ 2)) * ht
  rw [h3, h2]
  ring

/-- At a root of `D` the leading coefficients of the ordinary second-order
equation give indicial roots `0` and `1/3`. -/
theorem second_indicial_at_root (t a : K) (ht : denominator t = 0) :
    3 * t * (98 * t + 13) * a * (a - 1) + (343 * t ^ 2 + 65 * t + 3) * a =
      3 * t * (98 * t + 13) * a * (a - 1 / 3) := by
  unfold denominator at ht
  linear_combination (3 * a) * ht

/-- The term of highest degree in the second-order Euler operator gives
the repeated indicial root `2/3` in the coordinate `1/t`. -/
theorem second_indicial_at_infinity (a : K) :
    49 * (-a) ^ 2 + (196 / 3) * (-a) + 196 / 9 = 49 * (a - 2 / 3) ^ 2 := by
  ring

private lemma d_int (d : Derivation ℤ K K) (k : ℕ) : d (k : K) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, map_add, ih, d.map_one_eq_zero, add_zero]

private lemma d_poly₀ (d : Derivation ℤ K K) (t : K) (ht : d t = t) :
    d (denominator t) = 98 * t ^ 2 + 13 * t := by
  simp only [denominator, pow_succ, pow_zero, one_mul, Derivation.leibniz, smul_eq_mul,
    map_add, d.map_one_eq_zero, ht]
  have h49 := d_int d 49
  have h13 := d_int d 13
  simp only [Nat.cast_ofNat] at h49 h13
  rw [h49, h13]
  ring

private lemma d_second_linear (d : Derivation ℤ K K) (t : K) (ht : d t = t) :
    d (secondLinear t) = (392 * t ^ 2 + 26 * t) / 3 := by
  unfold secondLinear
  rw [d.leibniz_div_const _ (3 : K) (d_int d 3)]
  have h196 := d_int d 196
  have h26 := d_int d 26
  simp only [Nat.cast_ofNat] at h196 h26
  simp only [pow_succ, pow_zero, one_mul, Derivation.leibniz, smul_eq_mul,
    map_add, h196, h26, ht]
  ring

private lemma d_second_constant (d : Derivation ℤ K K) (t : K) (ht : d t = t) :
    d (secondConstant t) = (392 * t ^ 2 + 21 * t) / 9 := by
  unfold secondConstant
  rw [d.leibniz_div_const _ (9 : K) (d_int d 9)]
  have h196 := d_int d 196
  have h21 := d_int d 21
  simp only [Nat.cast_ofNat] at h196 h21
  simp only [pow_succ, pow_zero, one_mul, Derivation.leibniz, smul_eq_mul,
    map_add, h196, h21, ht]
  ring

private lemma d_div_first (d : Derivation ℤ K K) (u v : K) :
    d (u / v) = (v * d u - u * d v) / v ^ 2 := by
  rw [d.leibniz_div, div_eq_mul_inv, inv_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private lemma d_div_second (d : Derivation ℤ K K) (u v : K) (hv : v ≠ 0) :
    d (d (u / v)) =
      (v ^ 2 * d (d u) - v * u * d (d v) - 2 * v * d v * d u + 2 * u * (d v) ^ 2) /
        v ^ 3 := by
  rw [d_div_first d u v, d_div_first]
  simp only [Derivation.leibniz, smul_eq_mul, map_sub, Derivation.leibniz_pow]
  push_cast
  field_simp [hv]
  ring

private lemma d_quad (d : Derivation ℤ K K) (t : K) (ht : d t = t) (a b : ℕ) :
    d ((a : K) * t ^ 2 + (b : K) * t) = (2 * a : K) * t ^ 2 + (b : K) * t := by
  simp only [pow_succ, pow_zero, one_mul, Derivation.leibniz, smul_eq_mul,
    map_add, d_int, ht, mul_zero, add_zero]
  ring

/-- The fourth-order Euler equation from the level-seven recurrence is the
third symmetric power of the displayed second-order Euler equation. -/
theorem levelSevenCube (d : Derivation ℤ K K) (t y : K) (ht : d t = t)
    (hD : denominator t ≠ 0)
    (hy : denominator t * d (d y) + secondLinear t * d y + secondConstant t * y = 0) :
    denominator t ^ 2 * d (d (d (d (y ^ 3)))) +
      fourthThree t * d (d (d (y ^ 3))) +
      fourthTwo t * d (d (y ^ 3)) +
      fourthOne t * d (y ^ 3) +
      fourthZero t * y ^ 3 = 0 := by
  let D := denominator t
  let b := secondLinear t
  let c := secondConstant t
  let p := b / D
  let q := c / D
  have hsecond : d (d y) = -(p * d y) - q * y := by
    dsimp [p, q, b, c, D]
    apply (mul_left_cancel₀ hD)
    calc
      denominator t * d (d y) = -(secondLinear t * d y) - secondConstant t * y := by
        linear_combination hy
      _ = denominator t * (-(secondLinear t / denominator t * d y) -
          secondConstant t / denominator t * y) := by field_simp [hD]
  have hp₁ := d_div_first d b D
  have hq₁ := d_div_first d c D
  have hp₂ := d_div_second d b D hD
  have hq₂ := d_div_second d c D hD
  have hd₀ : d D = 98 * t ^ 2 + 13 * t := d_poly₀ d t ht
  have hd₁ : d (d D) = 196 * t ^ 2 + 13 * t := by
    rw [hd₀]
    convert d_quad d t ht 98 13 using 1 <;> norm_num
  have hb₀ : d b = (392 * t ^ 2 + 26 * t) / 3 := d_second_linear d t ht
  have hb₁ : d (d b) = (784 * t ^ 2 + 26 * t) / 3 := by
    rw [hb₀, d.leibniz_div_const _ (3 : K) (d_int d 3)]
    change (3 : K)⁻¹ * d (392 * t ^ 2 + 26 * t) = _
    rw [show d (392 * t ^ 2 + 26 * t) = _ from d_quad d t ht 392 26]
    ring
  have hc₀ : d c = (392 * t ^ 2 + 21 * t) / 9 := d_second_constant d t ht
  have hc₁ : d (d c) = (784 * t ^ 2 + 21 * t) / 9 := by
    rw [hc₀, d.leibniz_div_const _ (9 : K) (d_int d 9)]
    change (9 : K)⁻¹ * d (392 * t ^ 2 + 21 * t) = _
    rw [show d (392 * t ^ 2 + 21 * t) = _ from d_quad d t ht 392 21]
    ring
  have hden : 49 * t ^ 2 + 13 * t + 1 ≠ 0 := hD
  have hcanon : 1 + t * 13 + t ^ 2 * 49 ≠ 0 := by
    convert hden using 1
    ring
  have h₃ : D ^ 2 * (6 * p) = fourthThree t := by
    dsimp [p, b, D, secondLinear, fourthThree]
    field_simp [hD]
    ring
  have h₂ : D ^ 2 * (4 * d p + 11 * p ^ 2 + 10 * q) = fourthTwo t := by
    change D ^ 2 * (4 * d (b / D) + 11 * p ^ 2 + 10 * q) = _
    rw [hp₁, hb₀, hd₀]
    dsimp [p, q, b, c, D, secondLinear, secondConstant, fourthTwo, denominator]
    field_simp [hden]
    ring_nf
    field_simp [hcanon]
    ring
  have h₁ : D ^ 2 * (d (d p) + 7 * p * d p + 6 * p ^ 3 + 10 * d q + 30 * p * q) =
      fourthOne t := by
    change D ^ 2 * (d (d (b / D)) + 7 * p * d (b / D) + 6 * p ^ 3 +
      10 * d (c / D) + 30 * p * q) = _
    rw [hp₂, hp₁, hq₁, hd₁, hb₁, hb₀, hc₀, hd₀]
    dsimp [p, q, b, c, D, secondLinear, secondConstant, fourthOne, denominator]
    field_simp [hden]
    ring_nf
    field_simp [hcanon]
    ring
  have h₀ : D ^ 2 * (3 * d (d q) + 6 * q * d p + 15 * p * d q + 18 * p ^ 2 * q + 9 * q ^ 2) =
      fourthZero t := by
    change D ^ 2 * (3 * d (d (c / D)) + 6 * q * d (b / D) + 15 * p * d (c / D) +
      18 * p ^ 2 * q + 9 * q ^ 2) = _
    rw [hq₂, hp₁, hq₁, hd₁, hc₁, hb₀, hc₀, hd₀]
    dsimp [p, q, b, c, D, secondLinear, secondConstant, fourthZero, denominator]
    field_simp [hden]
    ring_nf
    field_simp [hcanon]
    ring
  have H := symmetricCube d p q y hsecond
  calc
    _ = D ^ 2 * (d (d (d (d (y ^ 3)))) +
      6 * p * d (d (d (y ^ 3))) +
      (4 * d p + 11 * p ^ 2 + 10 * q) * d (d (y ^ 3)) +
      (d (d p) + 7 * p * d p + 6 * p ^ 3 + 10 * d q + 30 * p * q) * d (y ^ 3) +
      (3 * d (d q) + 6 * q * d p + 15 * p * d q + 18 * p ^ 2 * q + 9 * q ^ 2) *
        y ^ 3) := by
        rw [← h₃, ← h₂, ← h₁, ← h₀]
        rw [show denominator t = D from rfl]
        ring
    _ = 0 := mul_eq_zero_of_right _ H

end LevelSeven

end LevelSeven

end

section

open scoped PowerSeries LaurentSeries
open PowerSeries

noncomputable section

namespace LevelSeven

local instance : Algebra ℤ ℂ⸨X⸩ := Ring.toIntAlgebra _
local instance : CharZero ℂ⸨X⸩ := laurent_charZero

private noncomputable def originFormal : ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom frobeniusFormal

private theorem mul_map_derivative_laurent (f : ℂ⟦X⟧) :
    powerSeriesToLaurent X * powerSeriesToLaurent (derivative ℂ f) =
      laurentEuler (powerSeriesToLaurent f) := by
  rw [← map_mul, ← laurentEuler_powerSeriesToLaurent]

private theorem originFormal_scaled_equation :
    let f := originFormal
    let e := euler f
    let e₂ := euler e
    C 9 * e₂ + X ^ 1 * (C 117 * e₂ + C 78 * e + C 21 * f) +
      X ^ 2 * (C 441 * e₂ + C 588 * e + C 196 * f) = 0 := by
  have hm := congrArg (PowerSeries.map Complex.ofRealHom) frobeniusFormal_satisfies_euler
  -- These two local definitions only express the same Euler operator over different fields.
  change PowerSeries.map Complex.ofRealHom
      (let f := frobeniusFormal
       let e := euler f
       let e₂ := euler e
       C 9 * e₂ + X ^ 1 * (C 117 * e₂ + C 78 * e + C 21 * f) +
         X ^ 2 * (C 441 * e₂ + C 588 * e + C 196 * f)) = _ at hm
  simp only [euler, map_add, map_mul, map_zero, map_pow, powerSeries_map_derivative,
    PowerSeries.map_X, PowerSeries.map_C, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat] at hm
  exact hm

private theorem laurentOrigin_equation :
    let t := powerSeriesToLaurent (X : ℂ⟦X⟧)
    let y := powerSeriesToLaurent originFormal
    denominator t * laurentEuler (laurentEuler y) + secondLinear t * laurentEuler y +
      secondConstant t * y = 0 := by
  have hm := congrArg (powerSeriesToLaurent (K := ℂ)) originFormal_scaled_equation
  simp only [euler, map_add, map_mul, map_pow, map_zero, map_ofNat,
    mul_map_derivative_laurent] at hm
  dsimp only [denominator, secondLinear, secondConstant]
  linear_combination (1 / 9 : ℂ⸨X⸩) * hm

private theorem denominator_laurentX_ne_zero : denominator (powerSeriesToLaurent (X : ℂ⟦X⟧)) ≠ 0 := by
  have h : denominator (powerSeriesToLaurent (X : ℂ⟦X⟧)) =
      powerSeriesToLaurent (49 * X ^ 2 + 13 * X + 1 : ℂ⟦X⟧) := by
    simp only [denominator, map_add, map_mul, map_pow, map_ofNat, map_one]
  rw [h]
  intro h₀
  have hp : (49 * X ^ 2 + 13 * X + 1 : ℂ⟦X⟧) = 0 :=
    powerSeriesToLaurent_injective (h₀.trans powerSeriesToLaurent.map_zero.symm)
  have hc := congrArg PowerSeries.constantCoeff hp
  norm_num at hc

set_option maxHeartbeats 1000000 in
private theorem originFormal_cube_equation : eulerRecurrence (originFormal ^ 3) = 0 := by
  let t : ℂ⸨X⸩ := powerSeriesToLaurent (X : ℂ⟦X⟧)
  let y : ℂ⸨X⸩ := powerSeriesToLaurent originFormal
  have ht : laurentEuler t = t := laurentEuler_X
  have hD : denominator t ≠ 0 := denominator_laurentX_ne_zero
  have hy : denominator t * laurentEuler (laurentEuler y) + secondLinear t * laurentEuler y +
      secondConstant t * y = 0 := laurentOrigin_equation
  have hCube := levelSevenCube (K := ℂ⸨X⸩) (laurentEuler (K := ℂ)) t y ht hD hy
  apply powerSeriesToLaurent_injective
  rw [eulerRecurrence_eq_expanded, map_zero]
  simp only [euler, map_add, map_mul, map_pow, map_ofNat, map_one, mul_map_derivative_laurent]
  exact hCube

private noncomputable def generatingComplex : ℂ⟦X⟧ := PowerSeries.map (algebraMap ℚ ℂ) generating

private theorem generatingComplex_equation : eulerRecurrence generatingComplex = 0 := by
  rw [eulerRecurrence_eq_expanded]
  have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) generating_satisfies_expanded_euler
  simp only [euler, map_add, map_mul, map_pow, map_zero, map_ofNat, map_one, PowerSeries.map_X,
    powerSeries_map_derivative] at h
  exact h

/-- The cube of the formal Taylor series at the origin is precisely the
power series of the sequence in the statement. -/
theorem originFormal_cube_eq_generating : originFormal ^ 3 = generatingComplex := by
  apply eulerRecurrence_unique _ originFormal_cube_equation generatingComplex_equation
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [originFormal, generatingComplex, frobeniusFormal, generating, PowerSeries.coeff_map,
    frobeniusCoeff, OMA.S_oeis_a279613.u7]

/-- The Taylor coefficients of the cube of the holomorphic solution at the
origin are the exact coefficients in A279613's recurrence. -/
theorem origin_cube_taylor : analyticTaylor (fun z => (originSeries.sum z) ^ (3 : ℕ)) =
    PowerSeries.map (algebraMap ℚ ℂ) generating := by
  change analyticTaylor (originSeries.sum ^ (3 : ℕ)) = _
  rw [pow_succ, pow_succ, pow_one]
  have hf := analytic_originSeries
  rw [analyticTaylor_mul (hf.mul hf) hf, analyticTaylor_mul hf hf, originSeries_taylor]
  simpa only [originFormal, generatingComplex, pow_succ, pow_zero, one_mul] using originFormal_cube_eq_generating

theorem origin_cube_has_generating_series :
    HasFPowerSeriesAt (fun z => (originSeries.sum z) ^ (3 : ℕ))
      (FormalMultilinearSeries.ofScalars ℂ (fun n =>
        (algebraMap ℚ ℂ) (OMA.S_oeis_a279613.u7 n))) 0 := by
  let F := fun z => (originSeries.sum z) ^ (3 : ℕ)
  have hF : AnalyticAt ℂ F 0 := analytic_originSeries.pow 3
  have hc (n : ℕ) : iteratedDeriv n F 0 / (n.factorial : ℂ) =
      (algebraMap ℚ ℂ) (OMA.S_oeis_a279613.u7 n) := by
    simpa only [coeff_analyticTaylor, PowerSeries.coeff_map, generating, PowerSeries.coeff_mk, F] using
      congrArg (PowerSeries.coeff n) origin_cube_taylor
  have h := hF.hasFPowerSeriesAt
  rw [funext hc] at h
  exact h


end LevelSeven

end

end

section

open MeasureTheory Set Filter
open scoped Interval Topology

namespace LevelSeven

private noncomputable def kernel (q : ℂ) (x : ℝ) := Complex.exp (q * (x : ℂ))

private lemma hasDerivAt_kernel (q : ℂ) (x : ℝ) :
    HasDerivAt (kernel q) (q * kernel q x) x := by
  have h₁ : HasDerivAt (fun z : ℂ => q * z) q (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_mul q
  have h₂ := ((Complex.hasDerivAt_exp (q * (x : ℂ))).comp (x : ℂ) h₁).comp_ofReal
  simpa only [kernel, Function.comp_apply, mul_comm] using! h₂

private lemma continuous_kernel (q : ℂ) : Continuous (kernel q) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_kernel q x).continuousAt

private lemma integrate_on_arc (q : ℂ) {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hi : IntervalIntegrable f' volume a b) :
    q * (∫ x in a..b, f x * kernel q x) =
      f b * kernel q b - f a * kernel q a - ∫ x in a..b, f' x * kernel q x := by
  have hf' : ContinuousOn f [[a, b]] := by simpa [uIcc_of_le hab] using hf
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hf' (continuous_kernel q).continuousOn
    (by simpa [min_eq_left hab, max_eq_right hab] using hd)
    (fun x _ => hasDerivAt_kernel q x) hi
    ((continuous_const.mul (continuous_kernel q)).intervalIntegrable a b)
  rw [← he, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  ring

private lemma integrate_across_two_cuts (q : ℂ) {a c d b : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ≠ c → x ≠ d → HasDerivAt f (f' x) x)
    (hi : IntervalIntegrable f' volume a b) :
    q * (∫ x in a..b, f x * kernel q x) =
      f b * kernel q b - f a * kernel q a - ∫ x in a..b, f' x * kernel q x := by
  have hab := (hac.trans hcd).trans hdb
  have hs₁ : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl (hcd.trans hdb).le
  have hs₂ : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hs₃ : Icc d b ⊆ Icc a b := Icc_subset_Icc (hac.trans hcd).le le_rfl
  have hi₁ : IntervalIntegrable f' volume a c := hi.mono_set (by simpa [uIcc_of_le hab.le, uIcc_of_le hac.le] using hs₁)
  have hi₂ : IntervalIntegrable f' volume c d := hi.mono_set (by simpa [uIcc_of_le hab.le, uIcc_of_le hcd.le] using hs₂)
  have hi₃ : IntervalIntegrable f' volume d b := hi.mono_set (by simpa [uIcc_of_le hab.le, uIcc_of_le hdb.le] using hs₃)
  have h₁ := integrate_on_arc q hac.le (hf.mono hs₁)
    (fun x hx => hd x ⟨hx.1, hx.2.trans (hcd.trans hdb)⟩ hx.2.ne (hx.2.trans hcd).ne) hi₁
  have h₂ := integrate_on_arc q hcd.le (hf.mono hs₂)
    (fun x hx => hd x ⟨hac.trans hx.1, hx.2.trans hdb⟩ hx.1.ne' hx.2.ne) hi₂
  have h₃ := integrate_on_arc q hdb.le (hf.mono hs₃)
    (fun x hx => hd x ⟨(hac.trans hcd).trans hx.1, hx.2⟩ (hcd.trans hx.1).ne' hx.1.ne') hi₃
  have hf₁ : IntervalIntegrable (fun x => f x * kernel q x) volume a c :=
    ((hf.mono hs₁).mul (continuous_kernel q).continuousOn).intervalIntegrable_of_Icc hac.le
  have hf₂ : IntervalIntegrable (fun x => f x * kernel q x) volume c d :=
    ((hf.mono hs₂).mul (continuous_kernel q).continuousOn).intervalIntegrable_of_Icc hcd.le
  have hf₃ : IntervalIntegrable (fun x => f x * kernel q x) volume d b :=
    ((hf.mono hs₃).mul (continuous_kernel q).continuousOn).intervalIntegrable_of_Icc hdb.le
  have hfi₁ := hi₁.mul_continuousOn (continuous_kernel q).continuousOn
  have hfi₂ := hi₂.mul_continuousOn (continuous_kernel q).continuousOn
  have hfi₃ := hi₃.mul_continuousOn (continuous_kernel q).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf₁.trans hf₂) hf₃,
    ← intervalIntegral.integral_add_adjacent_intervals hf₁ hf₂,
    ← intervalIntegral.integral_add_adjacent_intervals (hfi₁.trans hfi₂) hfi₃,
    ← intervalIntegral.integral_add_adjacent_intervals hfi₁ hfi₂]
  linear_combination h₁ + h₂ + h₃

/-- Two integrations by parts give decay of order two when the value and
first derivative agree at the endpoints. The second derivative need only
be integrable and may be singular at two interior points. -/
theorem norm_boundary_fourier_mul_sq_le {c d : ℝ}
    (hc : 0 < c) (hcd : c < d) (hd : d < 2 * Real.pi)
    {g g' g'' : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 (2 * Real.pi)))
    (hg' : ContinuousOn g' (Icc 0 (2 * Real.pi)))
    (hd₁ : ∀ x ∈ Ioo 0 (2 * Real.pi), x ≠ c → x ≠ d → HasDerivAt g (g' x) x)
    (hd₂ : ∀ x ∈ Ioo 0 (2 * Real.pi), x ≠ c → x ≠ d → HasDerivAt g' (g'' x) x)
    (hi : IntervalIntegrable g'' volume 0 (2 * Real.pi))
    (hper : g (2 * Real.pi) = g 0) (hper' : g' (2 * Real.pi) = g' 0) (n : ℕ) :
    (n : ℝ) ^ 2 * ‖∫ x in (0 : ℝ)..2 * Real.pi,
      g x * Complex.exp (-((n : ℂ) * Complex.I) * (x : ℂ))‖ ≤
      ∫ x in (0 : ℝ)..2 * Real.pi, ‖g'' x‖ := by
  let q : ℂ := -((n : ℂ) * Complex.I)
  have h0 : 0 ≤ 2 * Real.pi := ((hc.trans hcd).trans hd).le
  have h₁ := integrate_across_two_cuts q hc hcd hd hg hd₁ (hg'.intervalIntegrable_of_Icc h0)
  have h₂ := integrate_across_two_cuts q hc hcd hd hg' hd₂ hi
  have hka : kernel q 0 = 1 := by simp [kernel]
  have hkb : kernel q (2 * Real.pi) = 1 := by
    unfold kernel q
    rw [show -((n : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
      -((n : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring,
      Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I]
    simp
  have hid : q ^ 2 * (∫ x in (0 : ℝ)..2 * Real.pi, g x * kernel q x) =
      ∫ x in (0 : ℝ)..2 * Real.pi, g'' x * kernel q x := by
    rw [hka, hkb, hper, mul_one, sub_self, zero_sub] at h₁
    rw [hka, hkb, hper', mul_one, sub_self, zero_sub] at h₂
    linear_combination q * h₁ - h₂
  have hnorm (x : ℝ) : ‖kernel q x‖ = 1 := by
    unfold q kernel
    rw [show -((n : ℂ) * Complex.I) * (x : ℂ) = ((-(n : ℝ) * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hb := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun x => g'' x * kernel q x) h0
  rw [← hid, norm_mul, norm_pow] at hb
  simp only [norm_mul, hnorm, mul_one] at hb
  simpa only [q, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
    kernel] using hb


/-- Cauchy's formula on the boundary of the closed disk. Its boundary
integral has precisely the Fourier normalization used in the decay bound. -/
theorem boundary_fourier_eq_scaled_cauchy_coefficient {F : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hF : DiffContOnCl ℂ F (Metric.ball 0 R)) (n : ℕ) :
    (∫ x in (0 : ℝ)..2 * Real.pi,
      F (circleMap 0 R x) * Complex.exp (-((n : ℂ) * Complex.I) * (x : ℂ))) =
      (2 * Real.pi : ℂ) * (R : ℂ) ^ n * (iteratedDeriv n F 0 / (n.factorial : ℂ)) := by
  have hRadius : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hI := hF.circleIntegral_one_div_sub_center_pow_smul hR n
  have hIntegral : (∮ z in C(0, R), (1 / z ^ (n + 1)) • F z) =
      (Complex.I / (R : ℂ) ^ n) * ∫ x in (0 : ℝ)..2 * Real.pi,
        F (circleMap 0 R x) * Complex.exp (-((n : ℂ) * Complex.I) * (x : ℂ)) := by
    unfold circleIntegral
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    simp only [deriv_circleMap, smul_eq_mul]
    have he : Complex.exp (-((n : ℂ) * Complex.I) * (x : ℂ)) =
        (Complex.exp ((x : ℂ) * Complex.I) ^ n)⁻¹ := by
      rw [show -((n : ℂ) * Complex.I) * (x : ℂ) = -((n : ℂ) * ((x : ℂ) * Complex.I)) by ring,
        Complex.exp_neg, Complex.exp_nat_mul]
    rw [he]
    simp only [circleMap, zero_add, mul_pow, pow_succ]
    field_simp [hRadius, Complex.exp_ne_zero]
  simp only [sub_zero] at hI
  rw [hIntegral, smul_eq_mul] at hI
  apply (mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero (pow_ne_zero _ hRadius)))
  rw [hI]
  field_simp [hRadius]

/-- Any uniform bound on the coefficient norm multiplied by `n²` makes
the same coefficient negligible after multiplication by `n^(4/3)`. -/
theorem tendsto_scaled_coeff_of_sq_norm_bounded {u : ℕ → ℂ} {C : ℝ}
    (h : ∀ n : ℕ, (n : ℝ) ^ 2 * ‖u n‖ ≤ C) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ (4 / 3 : ℝ)) • u n) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun n : ℕ => C * (n : ℝ) ^ (-(2 / 3 : ℝ)))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hproduct : (n : ℝ) ^ (4 / 3 : ℝ) = (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
      congr 1
      norm_num
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), hproduct, mul_assoc,
      mul_comm C]
    exact mul_le_mul_of_nonneg_left (h n) (Real.rpow_nonneg hpos.le _)
  · simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))


/-- A holomorphic remainder with a continuous first boundary derivative
and integrable piecewise second derivative contributes zero in the
normalization of A279613. -/
theorem tendsto_normalized_boundary_remainder {F : ℂ → ℂ} {R c d : ℝ}
    (hR : 0 < R) (hF : DiffContOnCl ℂ F (Metric.ball 0 R))
    (hc : 0 < c) (hcd : c < d) (hd : d < 2 * Real.pi)
    {g' g'' : ℝ → ℂ} (hg : ContinuousOn (fun x => F (circleMap 0 R x)) (Icc 0 (2 * Real.pi)))
    (hg' : ContinuousOn g' (Icc 0 (2 * Real.pi)))
    (hd₁ : ∀ x ∈ Ioo 0 (2 * Real.pi), x ≠ c → x ≠ d →
      HasDerivAt (fun x => F (circleMap 0 R x)) (g' x) x)
    (hd₂ : ∀ x ∈ Ioo 0 (2 * Real.pi), x ≠ c → x ≠ d → HasDerivAt g' (g'' x) x)
    (hi : IntervalIntegrable g'' volume 0 (2 * Real.pi))
    (hper' : g' (2 * Real.pi) = g' 0) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ (4 / 3 : ℝ)) •
      ((R : ℂ) ^ n * (iteratedDeriv n F 0 / (n.factorial : ℂ)))) atTop (𝓝 0) := by
  have hper : F (circleMap 0 R (2 * Real.pi)) = F (circleMap 0 R 0) := by
    simp only [circleMap, zero_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  apply tendsto_scaled_coeff_of_sq_norm_bounded
    (C := (∫ x in (0 : ℝ)..2 * Real.pi, ‖g'' x‖) / (2 * Real.pi))
  intro n
  have hb := norm_boundary_fourier_mul_sq_le hc hcd hd hg hg' hd₁ hd₂ hi hper hper' n
  rw [boundary_fourier_eq_scaled_cauchy_coefficient hR hF n] at hb
  rw [show (2 * Real.pi : ℂ) * (R : ℂ) ^ n * (iteratedDeriv n F 0 / (n.factorial : ℂ)) =
    ((2 * Real.pi : ℝ) : ℂ) * ((R : ℂ) ^ n * (iteratedDeriv n F 0 / (n.factorial : ℂ))) by
      push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le] at hb
  apply (le_div_iff₀ Real.two_pi_pos).2
  calc
    _ = (n : ℝ) ^ 2 * (2 * Real.pi *
        ‖(R : ℂ) ^ n * (iteratedDeriv n F 0 / (n.factorial : ℂ))‖) := by ring
    _ ≤ _ := hb


end LevelSeven

end

section

open Filter Metric
open scoped Topology

namespace LevelSeven

noncomputable section

def fractionalCorrection (a : ℝ) (f : ℂ → ℂ) (w : ℂ) := w * w ^ (a : ℂ) * f w

def fractionalCorrectionDerivative (a : ℝ) (f : ℂ → ℂ) (w : ℂ) :=
  (1 + (a : ℂ)) * w ^ (a : ℂ) * f w + w * w ^ (a : ℂ) * deriv f w

def fractionalCorrectionSecondDerivative (a : ℝ) (f : ℂ → ℂ) (w : ℂ) :=
  (1 + (a : ℂ)) * (a : ℂ) * w ^ ((a : ℂ) - 1) * f w +
    2 * (1 + (a : ℂ)) * w ^ (a : ℂ) * deriv f w + w * w ^ (a : ℂ) * deriv (deriv f) w

theorem fractionalCorrection_hasDerivAt (a : ℝ) {f : ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableAt ℂ f w) (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (fractionalCorrection a f) (fractionalCorrectionDerivative a f w) w := by
  have hp := (Complex.hasStrictDerivAt_cpow_const (c := (a : ℂ)) hw).hasDerivAt
  have h := ((hasDerivAt_id w).fun_mul hp).fun_mul hf.hasDerivAt
  have hw₀ := Complex.slitPlane_ne_zero hw
  have he : (1 * w ^ (a : ℂ) + w * ((a : ℂ) * w ^ ((a : ℂ) - 1))) * f w +
      w * w ^ (a : ℂ) * deriv f w = fractionalCorrectionDerivative a f w := by
    unfold fractionalCorrectionDerivative
    rw [Complex.cpow_sub _ _ hw₀, Complex.cpow_one]
    field_simp [hw₀]
  change HasDerivAt (fractionalCorrection a f) _ w at h
  simp only [id_eq] at h
  rw [he] at h
  exact h

theorem fractionalCorrectionDerivative_hasDerivAt (a : ℝ) {f : ℂ → ℂ} {w : ℂ}
    (hf : AnalyticAt ℂ f w) (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (fractionalCorrectionDerivative a f) (fractionalCorrectionSecondDerivative a f w) w := by
  have hp := (Complex.hasStrictDerivAt_cpow_const (c := (a : ℂ)) hw).hasDerivAt
  have h₁ := ((hasDerivAt_const w (1 + (a : ℂ))).fun_mul hp).fun_mul hf.differentiableAt.hasDerivAt
  have h₂ := fractionalCorrection_hasDerivAt a hf.deriv.differentiableAt hw
  have h := h₁.add h₂
  have he : (0 * w ^ (a : ℂ) + (1 + (a : ℂ)) * ((a : ℂ) * w ^ ((a : ℂ) - 1))) * f w +
      (1 + (a : ℂ)) * w ^ (a : ℂ) * deriv f w +
        fractionalCorrectionDerivative a (deriv f) w = fractionalCorrectionSecondDerivative a f w := by
    unfold fractionalCorrectionDerivative fractionalCorrectionSecondDerivative
    ring
  change HasDerivAt (fractionalCorrectionDerivative a f) _ w at h
  rw [he] at h
  exact h

theorem fractionalCorrectionDerivative_continuousAt_zero {a : ℝ} (ha : 0 < a)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ContinuousAt (fractionalCorrectionDerivative a f) 0 := by
  have hp : ContinuousAt (fun z : ℂ => z ^ (a : ℂ)) 0 :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by norm_num)) (by simpa using ha)
  exact ((continuousAt_const.mul hp).mul hf.continuousAt).add
    ((continuousAt_id.mul hp).mul hf.deriv.continuousAt)

theorem fractionalCorrection_hasDerivAt_zero {a : ℝ} (ha : 0 < a)
    {f : ℂ → ℂ} (hf : ContinuousAt f 0) : HasDerivAt (fractionalCorrection a f) 0 0 := by
  have ha₀ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hp : ContinuousAt (fun w : ℂ => w ^ (a : ℂ)) 0 :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by norm_num)) (by simpa using ha)
  have ht : Tendsto (fun w : ℂ => w ^ (a : ℂ) * f w) (𝓝[≠] 0) (𝓝 0) := by
    have h := (hp.mul hf).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)
    change Tendsto (fun w : ℂ => w ^ (a : ℂ) * f w) (𝓝[≠] 0)
      (𝓝 ((0 : ℂ) ^ (a : ℂ) * f 0)) at h
    simpa only [Complex.zero_cpow ha₀, zero_mul] using h
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw₀ : w ≠ 0 := hw
  simp only [slope_def_field, fractionalCorrection, zero_mul, sub_zero]
  field_simp [hw₀]

theorem fractionalCorrectionDerivative_zero {a : ℝ} (ha : 0 < a) (f : ℂ → ℂ) :
    fractionalCorrectionDerivative a f 0 = 0 := by
  simp [fractionalCorrectionDerivative, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr ha.ne')]

/-- On the slit unit disk the singular factor in the second derivative is
bounded by the real power with exponent `a - 1`. -/
theorem fractionalCorrectionSecondDerivative_norm_le {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1)
    {f : ℂ → ℂ} {w : ℂ} (hw : w ∈ Complex.slitPlane) (hunit : ‖w‖ ≤ 1) :
    ‖fractionalCorrectionSecondDerivative a f w‖ ≤
      (‖1 + (a : ℂ)‖ * ‖(a : ℂ)‖ * ‖f w‖ +
        ‖2 * (1 + (a : ℂ))‖ * ‖deriv f w‖ + ‖deriv (deriv f) w‖) * ‖w‖ ^ (a - 1) := by
  have hR : 0 < ‖w‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hw)
  have hsing : 1 ≤ ‖w‖ ^ (a - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hR hunit (sub_nonpos.mpr h₁)
  have hpow : ‖w ^ (a : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_one hR.le hunit h₀
  have hreg : ‖w‖ * ‖w ^ (a : ℂ)‖ ≤ 1 :=
    mul_le_one₀ hunit (norm_nonneg _) hpow
  have he : ‖w ^ ((a : ℂ) - 1)‖ = ‖w‖ ^ (a - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_cpow_real]
  unfold fractionalCorrectionSecondDerivative
  calc
    ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = (‖1 + (a : ℂ)‖ * ‖(a : ℂ)‖ * ‖f w‖) * ‖w‖ ^ (a - 1) +
        (‖2 * (1 + (a : ℂ))‖ * ‖deriv f w‖) * ‖w ^ (a : ℂ)‖ +
        ‖deriv (deriv f) w‖ * (‖w‖ * ‖w ^ (a : ℂ)‖) := by
      simp only [norm_mul, he]
      ring
    _ ≤ _ := by
      rw [add_mul, add_mul]
      gcongr
      · exact hpow.trans hsing
      · exact hreg.trans hsing

theorem fractionalCorrectionSecondDerivative_eventually_le {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ Complex.slitPlane →
      ‖fractionalCorrectionSecondDerivative a f w‖ ≤ K * ‖w‖ ^ (a - 1) := by
  let M := 1 + ‖f 0‖ + ‖deriv f 0‖ + ‖deriv (deriv f) 0‖
  let K := (‖1 + (a : ℂ)‖ * ‖(a : ℂ)‖ + ‖2 * (1 + (a : ℂ))‖ + 1) * M
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  have hF : ‖f 0‖ < M := by dsimp [M]; linarith [norm_nonneg (deriv f 0), norm_nonneg (deriv (deriv f) 0)]
  have hD : ‖deriv f 0‖ < M := by dsimp [M]; linarith [norm_nonneg (f 0), norm_nonneg (deriv (deriv f) 0)]
  have hD₂ : ‖deriv (deriv f) 0‖ < M := by dsimp [M]; linarith [norm_nonneg (f 0), norm_nonneg (deriv f 0)]
  have hf₁ : ∀ᶠ w in 𝓝 (0 : ℂ), ‖f w‖ < M := hf.continuousAt.norm.eventually_lt continuousAt_const hF
  have hf₂ : ∀ᶠ w in 𝓝 (0 : ℂ), ‖deriv f w‖ < M :=
    hf.deriv.continuousAt.norm.eventually_lt continuousAt_const hD
  have hf₃ : ∀ᶠ w in 𝓝 (0 : ℂ), ‖deriv (deriv f) w‖ < M :=
    hf.deriv.deriv.continuousAt.norm.eventually_lt continuousAt_const hD₂
  have hu : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball 0 1 := ball_mem_nhds _ zero_lt_one
  filter_upwards [hf₁, hf₂, hf₃, hu] with w hw₁ hw₂ hw₃ hw₄ hw
  have hunit : ‖w‖ ≤ 1 :=
    (show ‖w‖ < 1 by simpa only [mem_ball, dist_zero_right] using hw₄).le
  have hbound : ‖1 + (a : ℂ)‖ * ‖(a : ℂ)‖ * ‖f w‖ +
      ‖2 * (1 + (a : ℂ))‖ * ‖deriv f w‖ + ‖deriv (deriv f) w‖ ≤ K := by
    calc
      _ ≤ ‖1 + (a : ℂ)‖ * ‖(a : ℂ)‖ * M + ‖2 * (1 + (a : ℂ))‖ * M + M := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hw₁.le (by positivity))
          (mul_le_mul_of_nonneg_left hw₂.le (norm_nonneg _))) hw₃.le
      _ = K := by dsimp only [K]; ring
  exact (fractionalCorrectionSecondDerivative_norm_le h₀ h₁ hw hunit).trans
    (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (norm_nonneg w) _))

/-- A short chord on the unit circle controls its angle difference. -/
theorem half_abs_le_norm_one_sub_exp_I {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |t| / 2 ≤ ‖1 - Complex.exp ((t : ℂ) * Complex.I)‖ := by
  let z := (t : ℂ) * Complex.I
  have hn : ‖z‖ = |t| := by
    simp only [z, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hz : ‖z‖ ≤ 1 := by rw [hn]; linarith
  have he := Complex.norm_exp_sub_one_sub_id_le hz
  have htri := norm_sub_le (Complex.exp z - 1) (Complex.exp z - 1 - z)
  rw [show Complex.exp z - 1 - (Complex.exp z - 1 - z) = z by ring,
    norm_sub_rev (Complex.exp z) 1, hn] at htri
  rw [hn] at he
  change |t| / 2 ≤ ‖1 - Complex.exp z‖
  nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht)]


end
end LevelSeven

end

section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace LevelSeven

private theorem overlap_meets_disk {R a b : ℝ} (hR : 0 < R)
    {x y z : ℂ} (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R)
    (hza : z ∈ ball x a) (hzb : z ∈ ball y b) :
    (ball x a ∩ ball y b ∩ ball 0 R).Nonempty := by
  have ha : 0 < a := (dist_nonneg (x := z) (y := x)).trans_lt hza
  have hb : 0 < b := (dist_nonneg (x := z) (y := y)).trans_lt hzb
  have hab : 0 < a + b := add_pos ha hb
  have hxy : dist x y < a + b := by
    apply (dist_triangle x z y).trans_lt
    rw [dist_comm x z]
    exact add_lt_add hza hzb
  let t := a / (a + b)
  have ht : 0 < t := div_pos ha hab
  have ht' : t < 1 := (div_lt_one hab).2 (by linarith)
  let p := AffineMap.lineMap x y t
  have hp₁ : p ∈ ball x a := by
    change dist p x < a
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht]
    calc
      _ < t * (a + b) := mul_lt_mul_of_pos_left hxy ht
      _ = a := div_mul_cancel₀ a hab.ne'
  have hc : 1 - t = b / (a + b) := by dsimp [t]; field_simp; ring
  have hp₂ : p ∈ ball y b := by
    change dist p y < b
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht'), hc]
    calc
      _ < (b / (a + b)) * (a + b) := mul_lt_mul_of_pos_left hxy (div_pos hb hab)
      _ = b := div_mul_cancel₀ b hab.ne'
  have hp : p ∈ closedBall 0 R :=
    (convex_closedBall (0 : ℂ) R).lineMap_mem hx hy ⟨ht.le, ht'.le⟩
  have hpc : p ∈ closure (ball (0 : ℂ) R) := by rwa [closure_ball _ hR.ne']
  exact mem_closure_iff.1 hpc _ (isOpen_ball.inter isOpen_ball) ⟨hp₁, hp₂⟩

/-- Agreeing holomorphic extensions through all points of the boundary
give one holomorphic extension to a concentric disk of larger radius. -/
theorem analytic_extend_disk {R : ℝ≥0} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hext : ∀ z ∈ sphere (0 : ℂ) R, ∃ r > 0, ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (ball z r) ∧ EqOn g f (ball z r ∩ ball 0 R)) :
    ∃ S : ℝ≥0, R < S ∧ ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (closedBall 0 S) ∧ EqOn g f (ball 0 R) := by
  classical
  let K := closedBall (0 : ℂ) R
  have hR' : 0 < (R : ℝ) := hR
  have hlocal (z : K) : ∃ r > 0, ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (ball (z : ℂ) r) ∧ EqOn g f (ball (z : ℂ) r ∩ ball 0 R) := by
    rcases lt_or_eq_of_le (show dist (z : ℂ) 0 ≤ R from z.property) with hz | hz
    · obtain ⟨r, hr, hrsub⟩ := exists_ball_subset_ball hz
      exact ⟨r, hr, f, fun _ hw => hf _ (hrsub hw), fun _ _ => rfl⟩
    · exact hext z hz
  choose r hr F hF hEq using hlocal
  let U : Set ℂ := ⋃ z : K, ball (z : ℂ) (r z)
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_ball
  have hKU : K ⊆ U := fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩
  have hagree (x y : K) (z : ℂ) (hx : z ∈ ball (x : ℂ) (r x))
      (hy : z ∈ ball (y : ℂ) (r y)) : F x z = F y z := by
    let W := ball (x : ℂ) (r x) ∩ ball (y : ℂ) (r y)
    obtain ⟨w, hwW, hw₀⟩ := overlap_meets_disk hR' x.property y.property hx hy
    have hw : ∀ᶠ w' in 𝓝 w, w' ∈ W ∩ ball 0 R :=
      ((isOpen_ball.inter isOpen_ball).inter isOpen_ball).mem_nhds ⟨hwW, hw₀⟩
    have hloc : F x =ᶠ[𝓝 w] F y := hw.mono fun _ hw' =>
      (hEq x ⟨hw'.1.1, hw'.2⟩).trans (hEq y ⟨hw'.1.2, hw'.2⟩).symm
    have hpre : IsPreconnected W :=
      ((convex_ball (x : ℂ) (r x)).inter (convex_ball (y : ℂ) (r y))).isPreconnected
    exact ((hF x).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hF y).mono inter_subset_right) hpre hwW hloc ⟨hx, hy⟩
  let g (z : ℂ) : ℂ :=
    if hz : z ∈ U then F (mem_iUnion.mp hz).choose z else f z
  have hg (x : K) : EqOn g (F x) (ball (x : ℂ) (r x)) := by
    intro z hz
    have h : z ∈ U := mem_iUnion.2 ⟨x, hz⟩
    simp only [g, dif_pos h]
    exact hagree (mem_iUnion.mp h).choose x z (mem_iUnion.mp h).choose_spec hz
  have hgA : AnalyticOnNhd ℂ g U := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨x, hx⟩
    have hloc : ∀ᶠ y in 𝓝 z, y ∈ ball (x : ℂ) (r x) := isOpen_ball.mem_nhds hx
    exact (hF x z hx).congr (hloc.mono fun _ hy => (hg x hy).symm)
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall (0 : ℂ) R).exists_cthickening_subset_open hU hKU
  let S : ℝ≥0 := R + ⟨δ, hδ.le⟩
  have hS : (S : ℝ) = R + δ := rfl
  have hRδ : 0 < (R : ℝ) + δ := add_pos hR' hδ
  have hSsub : closedBall (0 : ℂ) S ⊆ U := by
    intro z hz
    let k : ℝ := (R : ℝ) / (R + δ)
    have hk : 0 ≤ k := div_nonneg R.2 hRδ.le
    have hk' : k ≤ 1 := (div_le_one hRδ).2 (by linarith)
    have hz' : ‖z‖ ≤ (R : ℝ) + δ := by simpa only [mem_closedBall, dist_zero_right, hS] using hz
    have hp : k • z ∈ K := by
      change dist (k • z) 0 ≤ R
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
      exact (mul_le_mul_of_nonneg_left hz' hk).trans_eq (div_mul_cancel₀ _ hRδ.ne')
    have hzp : z ∈ closedBall (k • z) δ := by
      have he : z - k • z = (1 - k) • z := by rw [sub_smul, one_smul]
      rw [mem_closedBall, dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hk')]
      calc
        _ ≤ (1 - k) * (R + δ) := mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hk')
        _ = δ := by dsimp [k]; field_simp; ring
    exact hδsub (closedBall_subset_cthickening hp δ hzp)
  refine ⟨S, ?_, g, hgA.mono hSsub, ?_⟩
  · exact_mod_cast (show (R : ℝ) < (S : ℝ) by rw [hS]; linarith)
  · intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hKU (ball_subset_closedBall hz))
    exact (hg x hx).trans (hEq x ⟨hx, hz⟩)

/-- A scalar Taylor series with an exact finite positive radius cannot
be holomorphic through every boundary point. -/
theorem not_analytic_across_all_boundary_points {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hp : p.radius = (R : ℝ≥0∞)) (ht : HasFPowerSeriesAt f p 0)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) :
    ¬ (∀ z ∈ sphere (0 : ℂ) R, ∃ r > 0, ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (ball z r) ∧ EqOn g f (ball z r ∩ ball 0 R)) := by
  intro hext
  obtain ⟨S, hS, g, hga, hEq⟩ := analytic_extend_disk hR hf hext
  have hIn : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball 0 R := ball_mem_nhds _ hR
  have hNear : f =ᶠ[𝓝 0] g := hIn.mono fun _ hz => (hEq hz).symm
  have hd : DifferentiableOn ℂ g (closedBall 0 S) :=
    fun z hz => (hga z hz).differentiableAt.differentiableWithinAt
  have hc := hd.hasFPowerSeriesOnBall (hR.trans hS)
  have he := (ht.congr hNear).eq_formalMultilinearSeries hc.hasFPowerSeriesAt
  have hle := hc.r_le
  rw [← he, hp] at hle
  exact hS.not_ge (ENNReal.coe_le_coe.mp hle)


end LevelSeven

end

section

open scoped NNReal PowerSeries Topology
open Filter PowerSeries

namespace LevelSeven

/-- The coefficients of a second-order ordinary equation, centered at
an ordinary point and divided by its leading coefficient there. -/
structure OrdinaryOperator where
  a₁ : ℂ
  a₂ : ℂ
  a₃ : ℂ
  b₀ : ℂ
  b₁ : ℂ
  b₂ : ℂ
  c₀ : ℂ
  c₁ : ℂ

namespace OrdinaryOperator

variable (p : OrdinaryOperator)

private noncomputable def weight (a b c x : ℂ) : ℂ := a * x * (x - 1) + b * x + c

private noncomputable def quotient (a b c : ℂ) (x m : ℝ) : ℂ :=
  weight a b c x / (((m + 1) * m : ℝ) : ℂ)

/-- Taylor coefficients of the solution with prescribed value and first derivative. -/
noncomputable def coeff (p : OrdinaryOperator) (u v : ℂ) : ℕ → ℂ
  | 0 => u
  | 1 => v
  | 2 => -(p.b₀ * v + p.c₀ * u) / 2
  | n + 3 =>
    let m := (n : ℝ) + 2
    Neg.neg (quotient p.a₁ p.b₀ 0 m m * p.coeff u v (n + 2) +
      quotient p.a₂ p.b₁ p.c₀ ((n : ℝ) + 1) m * p.coeff u v (n + 1) +
      quotient p.a₃ p.b₂ p.c₁ (n : ℝ) m * p.coeff u v n)

private theorem norm_quotient_le {a b c : ℂ} {x m : ℝ}
    (hx : 0 ≤ x) (hxm : x ≤ m) (hm : 1 ≤ m) :
    ‖quotient a b c x m‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have hm₀ : 0 < m := by linarith
  have hm₂ : 1 ≤ m ^ 2 := by nlinarith
  have h₁ : ‖(x : ℂ)‖ ≤ m := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] using hxm
  have h₂ : ‖(x : ℂ) - 1‖ ≤ m := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hw : ‖weight a b c x‖ ≤ (‖a‖ + ‖b‖ + ‖c‖) * (m * m) := by
    unfold weight
    calc
      _ ≤ ‖a * (x : ℂ) * ((x : ℂ) - 1) + b * (x : ℂ)‖ + ‖c‖ := norm_add_le _ _
      _ ≤ (‖a‖ * ‖(x : ℂ)‖ * ‖(x : ℂ) - 1‖ + ‖b‖ * ‖(x : ℂ)‖) + ‖c‖ := by
        gcongr
        simpa only [norm_mul] using norm_add_le (a * (x : ℂ) * ((x : ℂ) - 1)) (b * (x : ℂ))
      _ ≤ (‖a‖ * m * m + ‖b‖ * m) + ‖c‖ := by gcongr
      _ ≤ (‖a‖ * m * m + ‖b‖ * (m * m)) + ‖c‖ * (m * m) := by
        gcongr
        · exact le_mul_of_one_le_left hm₀.le hm
        · exact le_mul_of_one_le_right (norm_nonneg _) (by simpa [pow_two] using hm₂)
      _ = _ := by ring
  rw [quotient, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity : 0 < (m + 1) * m)]
  exact hw.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))

private noncomputable def bound₁ : ℝ := ‖p.a₁‖ + ‖p.b₀‖
private noncomputable def bound₂ : ℝ := ‖p.a₂‖ + ‖p.b₁‖ + ‖p.c₀‖
private noncomputable def bound₃ : ℝ := ‖p.a₃‖ + ‖p.b₂‖ + ‖p.c₁‖

/-- A growth bound independent of the prescribed initial values. -/
noncomputable def growth : ℝ := 1 + (p.bound₁ + p.bound₂ + p.bound₃)

theorem growth_continuousAt {q : ℂ → OrdinaryOperator} {z : ℂ}
    (ha₁ : ContinuousAt (fun w => (q w).a₁) z)
    (ha₂ : ContinuousAt (fun w => (q w).a₂) z)
    (ha₃ : ContinuousAt (fun w => (q w).a₃) z)
    (hb₀ : ContinuousAt (fun w => (q w).b₀) z)
    (hb₁ : ContinuousAt (fun w => (q w).b₁) z)
    (hb₂ : ContinuousAt (fun w => (q w).b₂) z)
    (hc₀ : ContinuousAt (fun w => (q w).c₀) z)
    (hc₁ : ContinuousAt (fun w => (q w).c₁) z) :
    ContinuousAt (fun w => (q w).growth) z := by
  unfold growth bound₁ bound₂ bound₃
  fun_prop

private theorem one_le_growth : 1 ≤ p.growth := by
  unfold growth
  exact le_add_of_nonneg_right (by unfold bound₁ bound₂ bound₃; positivity)

theorem norm_coeff_le {K : ℝ} (hK : p.growth ≤ K) (u v : ℂ) (n : ℕ) :
    ‖p.coeff u v n‖ ≤ (1 + ‖u‖ + ‖v‖) * K ^ n := by
  let M := 1 + ‖u‖ + ‖v‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h₀ := p.one_le_growth.trans hK
  have hKu : ‖u‖ ≤ M := by dsimp only [M]; linarith [norm_nonneg v]
  have hKv : ‖v‖ ≤ M := by dsimp only [M]; linarith [norm_nonneg u]
  have h₁ : 0 ≤ p.bound₁ := by unfold bound₁; positivity
  have h₂ : 0 ≤ p.bound₂ := by unfold bound₂; positivity
  have h₃ : 0 ≤ p.bound₃ := by unfold bound₃; positivity
  have hs : p.bound₁ + p.bound₂ + p.bound₃ ≤ K := by unfold growth at hK; linarith
  have hsum : ‖p.b₀‖ + ‖p.c₀‖ ≤ K := by
    unfold bound₁ bound₂ bound₃ at hs
    linarith [norm_nonneg p.a₁, norm_nonneg p.a₂, norm_nonneg p.a₃,
      norm_nonneg p.b₁, norm_nonneg p.b₂, norm_nonneg p.c₁]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | n
    · simpa only [coeff, pow_zero, mul_one] using hKu
    · rw [coeff, pow_one]
      exact hKv.trans (le_mul_of_one_le_right hM h₀)
    · rw [coeff, norm_div, norm_neg, Complex.norm_ofNat]
      apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).2
      calc
        _ ≤ ‖p.b₀ * v‖ + ‖p.c₀ * u‖ := norm_add_le _ _
        _ ≤ (‖p.b₀‖ + ‖p.c₀‖) * M := by rw [norm_mul, norm_mul, add_mul]; gcongr
        _ ≤ K * M := mul_le_mul_of_nonneg_right hsum hM
        _ ≤ M * K ^ 2 * 2 := by
          rw [mul_comm K M]
          have hKK : K ≤ K ^ 2 := by nlinarith
          exact (mul_le_mul_of_nonneg_left hKK hM).trans (le_mul_of_one_le_right (by positivity) (by norm_num))
    · have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      let m := (n : ℝ) + 2
      let q₁ := quotient p.a₁ p.b₀ 0 m m
      let q₂ := quotient p.a₂ p.b₁ p.c₀ ((n : ℝ) + 1) m
      let q₃ := quotient p.a₃ p.b₂ p.c₁ (n : ℝ) m
      have hq₁ : ‖q₁‖ ≤ p.bound₁ := by
        simpa only [q₁, bound₁, norm_zero, add_zero] using
          (norm_quotient_le (a := p.a₁) (b := p.b₀) (c := 0) (x := m) (m := m)
            (by dsimp [m]; positivity) le_rfl (by dsimp [m]; linarith))
      have hq₂ : ‖q₂‖ ≤ p.bound₂ := norm_quotient_le (by positivity) (by dsimp [m]; linarith)
        (by dsimp [m]; linarith)
      have hq₃ : ‖q₃‖ ≤ p.bound₃ := norm_quotient_le hn (by dsimp [m]; linarith) (by dsimp [m]; linarith)
      have hcoeff {k : ℕ} (hk : k ≤ n + 2) : ‖p.coeff u v k‖ ≤ M * K ^ (n + 2) :=
        (ih k (by omega)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₀ hk) hM)
      rw [coeff, norm_neg]
      change ‖q₁ * p.coeff u v (n + 2) + q₂ * p.coeff u v (n + 1) + q₃ * p.coeff u v n‖ ≤ _
      calc
        _ ≤ (‖q₁ * p.coeff u v (n + 2)‖ + ‖q₂ * p.coeff u v (n + 1)‖) + ‖q₃ * p.coeff u v n‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ p.bound₁ * (M * K ^ (n + 2)) + p.bound₂ * (M * K ^ (n + 2)) +
              p.bound₃ * (M * K ^ (n + 2)) := by
          simp only [norm_mul]
          exact add_le_add (add_le_add (mul_le_mul hq₁ (hcoeff le_rfl) (norm_nonneg _) h₁)
            (mul_le_mul hq₂ (hcoeff (by omega)) (norm_nonneg _) h₂))
            (mul_le_mul hq₃ (hcoeff (by omega)) (norm_nonneg _) h₃)
        _ = (p.bound₁ + p.bound₂ + p.bound₃) * (M * K ^ (n + 2)) := by ring
        _ ≤ K * (M * K ^ (n + 2)) := mul_le_mul_of_nonneg_right hs (by positivity)
        _ = _ := by rw [pow_succ K (n + 2)]; ring

noncomputable def series (u v : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (p.coeff u v)

theorem le_series_radius (u v : ℂ) {K : ℝ≥0} (hK : p.growth ≤ K) :
    ((K⁻¹ : ℝ≥0) : ENNReal) ≤ (p.series u v).radius := by
  have hK' : 0 < (K : ℝ) := zero_lt_one.trans_le (p.one_le_growth.trans hK)
  apply (p.series u v).le_radius_of_bound (1 + ‖u‖ + ‖v‖)
  intro n
  simp only [series, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_inv]
  calc
    _ ≤ ((1 + ‖u‖ + ‖v‖) * (K : ℝ) ^ n) * (K : ℝ)⁻¹ ^ n :=
      mul_le_mul_of_nonneg_right (p.norm_coeff_le hK u v n) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hK'.ne', one_pow, mul_one]

private noncomputable def formalCombination (a b c : ℂ) (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  C a * derivative ℂ (derivative ℂ f) + C b * derivative ℂ f + C c * f

private theorem coeff_formalCombination (a b c : ℂ) (f : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (formalCombination a b c f) =
      a * ((n : ℂ) + 2) * ((n : ℂ) + 1) * PowerSeries.coeff (n + 2) f +
      b * ((n : ℂ) + 1) * PowerSeries.coeff (n + 1) f + c * PowerSeries.coeff n f := by
  simp only [formalCombination, map_add, coeff_C_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
  ring

private noncomputable def formalResidual (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  formalCombination 1 p.b₀ p.c₀ f +
    X ^ 1 * formalCombination p.a₁ p.b₁ p.c₁ f +
    X ^ 2 * formalCombination p.a₂ p.b₂ 0 f +
    X ^ 3 * formalCombination p.a₃ 0 0 f

theorem formal_equation (u v : ℂ) :
    p.formalResidual (PowerSeries.mk (p.coeff u v)) = 0 := by
  ext n
  rcases n with _ | _ | _ | n
  all_goals simp only [formalResidual, map_add, map_zero, coeff_X_pow_mul',
    coeff_formalCombination, coeff_mk]
  · norm_num [coeff]
    ring
  · norm_num [coeff.eq_4, quotient, weight]
    ring
  · norm_num [show 1 + 1 - 1 = 1 by decide, coeff.eq_4, quotient, weight]
    ring
  · change _ + (if 1 ≤ n + 3 then _ else _) + (if 2 ≤ n + 3 then _ else _) +
        (if 3 ≤ n + 3 then _ else _) = 0
    rw [if_pos (by omega : 1 ≤ n + 3), if_pos (by omega : 2 ≤ n + 3), if_pos (by omega : 3 ≤ n + 3),
      show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 - 3 = n by omega, show n + 3 + 2 = (n + 2) + 3 by omega,
      coeff.eq_4 p u v (n + 2)]
    simp only [quotient, weight]
    have hden : ((((n + 2 : ℕ) : ℝ) + 2 + 1) * (((n + 2 : ℕ) : ℝ) + 2) : ℝ) ≠ 0 :=
      ne_of_gt (by positivity)
    generalize hd : (((((n + 2 : ℕ) : ℝ) + 2 + 1) * (((n + 2 : ℕ) : ℝ) + 2) : ℝ) : ℂ) = d
    have hne : d ≠ 0 := hd ▸ Complex.ofReal_ne_zero.mpr hden
    field_simp [hne]
    rw [← hd]
    push_cast
    ring

private noncomputable def combination (a b c : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (fun z => a * deriv (deriv f) z) + (fun z => b * deriv f z) + (fun z => c * f z)

private theorem analytic_combination {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (a b c : ℂ) :
    AnalyticAt ℂ (combination a b c f) z :=
  ((analyticAt_const.mul hf.deriv.deriv).add (analyticAt_const.mul hf.deriv)).add
    (analyticAt_const.mul hf)

private theorem taylor_combination {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (a b c : ℂ) :
    analyticTaylor (combination a b c f) = formalCombination a b c (analyticTaylor f) := by
  have ha : AnalyticAt ℂ (fun z => a * deriv (deriv f) z) 0 := analyticAt_const.mul hf.deriv.deriv
  have hb : AnalyticAt ℂ (fun z => b * deriv f z) 0 := analyticAt_const.mul hf.deriv
  have hc : AnalyticAt ℂ (fun z => c * f z) 0 := analyticAt_const.mul hf
  unfold combination formalCombination
  rw [analyticTaylor_add (ha.add hb) hc, analyticTaylor_add ha hb]
  simp only [analyticTaylor_const_mul, analyticTaylor_deriv]

noncomputable def residual (f : ℂ → ℂ) : ℂ → ℂ :=
  combination 1 p.b₀ p.c₀ f +
    (fun z => z ^ (1 : ℕ) * combination p.a₁ p.b₁ p.c₁ f z) +
    (fun z => z ^ (2 : ℕ) * combination p.a₂ p.b₂ 0 f z) +
    (fun z => z ^ (3 : ℕ) * combination p.a₃ 0 0 f z)

theorem residual_apply (f : ℂ → ℂ) (z : ℂ) :
    p.residual f z =
      (1 + p.a₁ * z + p.a₂ * z ^ 2 + p.a₃ * z ^ 3) * deriv (deriv f) z +
      (p.b₀ + p.b₁ * z + p.b₂ * z ^ 2) * deriv f z + (p.c₀ + p.c₁ * z) * f z := by
  simp only [residual, combination, Pi.add_apply]
  ring

private theorem analytic_residual {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (p.residual f) z :=
  (((analytic_combination hf 1 p.b₀ p.c₀).add
    ((analyticAt_id.pow 1).mul (analytic_combination hf p.a₁ p.b₁ p.c₁))).add
    ((analyticAt_id.pow 2).mul (analytic_combination hf p.a₂ p.b₂ 0))).add
    ((analyticAt_id.pow 3).mul (analytic_combination hf p.a₃ 0 0))

private theorem taylor_residual {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    analyticTaylor (p.residual f) = p.formalResidual (analyticTaylor f) := by
  have ha := analytic_combination hf 1 p.b₀ p.c₀
  have hb : AnalyticAt ℂ (fun z => z ^ (1 : ℕ) * combination p.a₁ p.b₁ p.c₁ f z) 0 :=
    (analyticAt_id.pow 1).mul (analytic_combination hf _ _ _)
  have hc : AnalyticAt ℂ (fun z => z ^ (2 : ℕ) * combination p.a₂ p.b₂ 0 f z) 0 :=
    (analyticAt_id.pow 2).mul (analytic_combination hf _ _ _)
  have hd : AnalyticAt ℂ (fun z => z ^ (3 : ℕ) * combination p.a₃ 0 0 f z) 0 :=
    (analyticAt_id.pow 3).mul (analytic_combination hf _ _ _)
  unfold residual formalResidual
  rw [analyticTaylor_add ((ha.add hb).add hc) hd, analyticTaylor_add (ha.add hb) hc,
    analyticTaylor_add ha hb, analyticTaylor_pow_mul 1 (analytic_combination hf _ _ _),
    analyticTaylor_pow_mul 2 (analytic_combination hf _ _ _),
    analyticTaylor_pow_mul 3 (analytic_combination hf _ _ _)]
  simp only [taylor_combination hf]

/-- There is a holomorphic solution for each pair of initial values.
The disk of existence depends only on the normalized equation. -/
theorem analytic_solution (u v : ℂ) {K : ℝ≥0} (hK : p.growth ≤ K) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball 0 (K : ℝ)⁻¹) ∧
      f 0 = u ∧ deriv f 0 = v ∧
      Set.EqOn (p.residual f) 0 (Metric.ball 0 (K : ℝ)⁻¹) := by
  let f := (p.series u v).sum
  have hK' : 0 < K := show 0 < (K : ℝ) from zero_lt_one.trans_le (p.one_le_growth.trans hK)
  have hR : 0 < ((K⁻¹ : ℝ≥0) : ENNReal) := ENNReal.coe_pos.mpr (inv_pos.mpr hK')
  have hs := ((p.series u v).hasFPowerSeriesOnBall
    (hR.trans_le (p.le_series_radius u v hK))).mono hR (p.le_series_radius u v hK)
  have hF := hs.analyticOnNhd
  rw [← ENNReal.ofReal_coe_nnreal, Metric.eball_ofReal, NNReal.coe_inv] at hF
  have ht : analyticTaylor f = PowerSeries.mk (p.coeff u v) :=
    analyticTaylor_of_scalars_series hs.hasFPowerSeriesAt
  have hval := congrArg (PowerSeries.coeff 0) ht
  have hslope := congrArg (PowerSeries.coeff 1) ht
  have heq := analytic_eq_zero_of_analyticTaylor_eq_zero (p.analytic_residual hs.analyticAt) (by
    rw [p.taylor_residual hs.analyticAt, ht, p.formal_equation])
  have hres : AnalyticOnNhd ℂ (p.residual f) (Metric.ball 0 (K : ℝ)⁻¹) :=
    fun z hz => p.analytic_residual (hF z hz)
  refine ⟨f, hF, ?_, ?_, ?_⟩
  · simpa [coeff] using hval
  · simpa [coeff] using hslope
  · exact hres.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) (K : ℝ)⁻¹).isPreconnected
      (Metric.mem_ball_self (by positivity : 0 < (K : ℝ)⁻¹)) heq


end OrdinaryOperator

end LevelSeven

end

section

open Filter Metric Set
open scoped NNReal Topology

namespace LevelSeven

noncomputable section

private def ordinaryA (z : ℂ) := 9 * z * levelQuadratic z
private def ordinaryB (z : ℂ) := 3 * (343 * z ^ 2 + 65 * z + 3)
private def ordinaryC (z : ℂ) := 7 * (28 * z + 3)

private theorem origin_ordinary_equation {z : ℂ} (hz : z ∈ ball 0 (1 / 7)) (h₀ : z ≠ 0) :
    let y := originSeries.sum
    ordinaryA z * deriv (deriv y) z + ordinaryB z * deriv y z + ordinaryC z * y z = 0 := by
  let y := originSeries.sum
  have hy := originSeries_analytic_on_disk z hz
  have hD : deriv (analyticEuler y) z = deriv y z + z * deriv (deriv y) z := by
    simpa only [analyticEuler, y, id_eq, one_mul] using!
      ((hasDerivAt_id z).fun_mul hy.deriv.differentiableAt.hasDerivAt).deriv
  have he := origin_euler_equation_on_disk hz
  change (49 * z ^ 2 + 13 * z + 1) * (z * deriv (analyticEuler y) z) +
    (196 * z ^ 2 + 26 * z) / 3 * (z * deriv y z) + (196 * z ^ 2 + 21 * z) / 9 * y z = 0 at he
  rw [hD] at he
  apply mul_left_cancel₀ h₀
  simp only [ordinaryA, ordinaryB, ordinaryC, levelQuadratic, mul_zero]
  linear_combination 9 * he

private def centeredOperator (x : ℂ) : OrdinaryOperator where
  a₁ := (1323 * x ^ 2 + 234 * x + 9) / ordinaryA x
  a₂ := (1323 * x + 117) / ordinaryA x
  a₃ := 441 / ordinaryA x
  b₀ := ordinaryB x / ordinaryA x
  b₁ := (2058 * x + 195) / ordinaryA x
  b₂ := 1029 / ordinaryA x
  c₀ := ordinaryC x / ordinaryA x
  c₁ := 196 / ordinaryA x

private theorem centeredGrowth_continuousAt {x : ℂ} (hx : ordinaryA x ≠ 0) :
    ContinuousAt (fun t => (centeredOperator t).growth) x := by
  have hA : ContinuousAt ordinaryA x := by unfold ordinaryA levelQuadratic; fun_prop
  have hB : ContinuousAt ordinaryB x := by unfold ordinaryB; fun_prop
  have hC : ContinuousAt ordinaryC x := by unfold ordinaryC; fun_prop
  have h₁ : ContinuousAt (fun w : ℂ => 1323 * w ^ 2 + 234 * w + 9) x := by fun_prop
  have h₂ : ContinuousAt (fun w : ℂ => 1323 * w + 117) x := by fun_prop
  have h₃ : ContinuousAt (fun w : ℂ => 2058 * w + 195) x := by fun_prop
  exact OrdinaryOperator.growth_continuousAt (q := centeredOperator)
    (h₁.div hA hx) (h₂.div hA hx) (continuousAt_const.div hA hx)
    (hB.div hA hx) (h₃.div hA hx) (continuousAt_const.div hA hx)
    (hC.div hA hx) (continuousAt_const.div hA hx)

private theorem centered_residual {x : ℂ} (hx : ordinaryA x ≠ 0) (f : ℂ → ℂ) (w : ℂ) :
    ordinaryA x * (centeredOperator x).residual f w =
      ordinaryA (w + x) * deriv (deriv f) w + ordinaryB (w + x) * deriv f w +
        ordinaryC (w + x) * f w := by
  rw [OrdinaryOperator.residual_apply]
  simp only [centeredOperator]
  generalize hden : ordinaryA x = den
  have hn : den ≠ 0 := hden ▸ hx
  field_simp [hn]
  rw [← hden]
  unfold ordinaryA ordinaryB ordinaryC levelQuadratic
  ring

/-- At any boundary point where the leading coefficient is nonzero,
the origin solution has a holomorphic extension through that point. -/
theorem origin_extends_across_ordinary_point {z : ℂ} (hz : z ∈ sphere (0 : ℂ) (1 / 7))
    (hD : levelQuadratic z ≠ 0) :
    ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball z r) ∧
      EqOn g originSeries.sum (ball z r ∩ ball 0 (1 / 7)) := by
  have hz₀ : z ≠ 0 := by
    rintro rfl
    norm_num [mem_sphere] at hz
  have hA : ordinaryA z ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hz₀) hD
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (centeredOperator z).growth)
  let K : ℝ≥0 := N
  let R : ℝ := (K : ℝ)⁻¹
  have hK₀ : 0 < (K : ℝ) := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hN)
  have hR : 0 < R := inv_pos.mpr hK₀
  have hKg : (centeredOperator z).growth < K := lt_of_le_of_lt (le_max_right _ _) hN
  have hAc : ContinuousAt ordinaryA z := by unfold ordinaryA levelQuadratic; fun_prop
  have hAevent : ∀ᶠ t in 𝓝 z, ordinaryA t ≠ 0 :=
    hAc.eventually_ne hA
  have hKevent : ∀ᶠ t in 𝓝 z, (centeredOperator t).growth < K :=
    (centeredGrowth_continuousAt hA).eventually_lt continuousAt_const hKg
  obtain ⟨δ, hδ, hδgood⟩ := Metric.mem_nhds_iff.mp (hAevent.and hKevent)
  have hz' : z ∈ closure (ball (0 : ℂ) (1 / 7)) := by
    rw [closure_ball _ (by norm_num : (1 / 7 : ℝ) ≠ 0)]
    exact sphere_subset_closedBall hz
  obtain ⟨x, hxnear, hxin⟩ := mem_closure_iff.1 hz' _
    (isOpen_ball.inter isOpen_ball)
    ⟨mem_ball_self hδ, mem_ball_self hR⟩
  have hxA : ordinaryA x ≠ 0 := (hδgood hxnear.1).1
  have hxK : (centeredOperator x).growth ≤ K := (hδgood hxnear.1).2.le
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp [ordinaryA] at hxA
  let y := originSeries.sum
  obtain ⟨f, hf, hf₀, hf₁, hfEq⟩ := (centeredOperator x).analytic_solution (y x) (deriv y x) hxK
  let g := fun w : ℂ => f (w - x)
  have hgD (w : ℂ) : deriv g w = deriv f (w - x) := deriv_comp_sub_const f x w
  have hgDD (w : ℂ) : deriv (deriv g) w = deriv (deriv f) (w - x) := by
    rw [funext hgD]
    exact deriv_comp_sub_const (deriv f) x w
  have hg (w : ℂ) (hw : w ∈ ball x R) : AnalyticAt ℂ g w := by
    have ht : w - x ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_eq_norm, sub_zero] using hw
    simpa only [sub_add_cancel] using (hf _ ht).comp_sub x
  have hgEq (w : ℂ) (hw : w ∈ ball x R) :
      ordinaryA w * deriv (deriv g) w + ordinaryB w * deriv g w + ordinaryC w * g w = 0 := by
    have ht : w - x ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_eq_norm, sub_zero] using hw
    have h := congrArg (ordinaryA x * ·) (hfEq ht)
    rw [centered_residual hxA, Pi.zero_apply, mul_zero, sub_add_cancel] at h
    simpa only [hgD, hgDD, g] using h
  let L := ball x R ∩ ball (0 : ℂ) (1 / 7)
  have hxo : x ∈ L := ⟨mem_ball_self hR, hxin⟩
  have hOpen : IsOpen L := isOpen_ball.inter isOpen_ball
  have hL : ∀ᶠ w in 𝓝 x, w ∈ L := hOpen.mem_nhds hxo
  have hNear : ∀ᶠ w in 𝓝 x, w ∈ L ∧ w ≠ 0 := hL.and (eventually_ne_nhds hx₀)
  have hyA : AnalyticAt ℂ y x := originSeries_analytic_on_disk x hxin
  let d := g - y
  have hdEq : (ordinaryA * deriv (deriv d) + ordinaryB * deriv d + ordinaryC * d)
      =ᶠ[𝓝 x] 0 := by
    have hdiff : deriv d =ᶠ[𝓝 x] (deriv g - deriv y) := by
      filter_upwards [hNear] with w hw
      exact deriv_sub (hg w hw.1.1).differentiableAt (originSeries_analytic_on_disk w hw.1.2).differentiableAt
    have hdiff' := hdiff.eventuallyEq_nhds
    filter_upwards [hNear, hdiff, hdiff'] with w hw hd hd'
    have hdd : deriv (deriv d) w = deriv (deriv g) w - deriv (deriv y) w :=
      hd'.deriv_eq.trans (deriv_sub (hg w hw.1.1).deriv.differentiableAt
        (originSeries_analytic_on_disk w hw.1.2).deriv.differentiableAt)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, hdd, hd, d, Pi.sub_apply]
    linear_combination hgEq w hw.1.1 - origin_ordinary_equation hw.1.2 hw.2
  have ha : AnalyticAt ℂ ordinaryA x := by unfold ordinaryA levelQuadratic; fun_prop
  have hb : AnalyticAt ℂ ordinaryB x := by unfold ordinaryB; fun_prop
  have hc : AnalyticAt ℂ ordinaryC x := by unfold ordinaryC; fun_prop
  have hga := hg x hxo.1
  have hd₀ : d x = 0 := by simp [d, g, hf₀, y]
  have hd₁ : deriv d x = 0 := by
    change deriv (g - y) x = 0
    rw [deriv_sub hga.differentiableAt hyA.differentiableAt, hgD, sub_self, hf₁, sub_self]
  have hlocal := analytic_second_order_zero_of_initial_zero ha hb hc (hga.sub hyA) hxA hdEq hd₀ hd₁
  have hloc : g =ᶠ[𝓝 x] y := hlocal.mono fun _ he => sub_eq_zero.mp he
  have hpre : IsPreconnected L :=
    ((convex_ball x R).inter (convex_ball (0 : ℂ) (1 / 7))).isPreconnected
  have hgaL : AnalyticOnNhd ℂ g L := fun w hw => hg w hw.1
  have hyaL : AnalyticOnNhd ℂ y L := fun w hw => originSeries_analytic_on_disk w hw.2
  have hEq := hgaL.eqOn_of_preconnected_of_eventuallyEq hyaL hpre hxo hloc
  have hzx : dist z x < R := by rw [dist_comm]; exact hxnear.2
  have hsub : ball z (R - dist z x) ⊆ ball x R := by
    intro t ht
    exact (dist_triangle t z x).trans_lt (by linarith [(show dist t z < R - dist z x from ht)])
  exact ⟨R - dist z x, sub_pos.mpr hzx, g, fun w hw => hg w (hsub hw),
    fun w hw => hEq ⟨hsub hw.1, hw.2⟩⟩

/-- At least one root of the level-seven quadratic is a genuine
singularity of the normalized solution. -/
theorem origin_singular_at_a_quadratic_root :
    ∃ z, levelQuadratic z = 0 ∧ ¬ (∃ r > 0, ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (ball z r) ∧
      EqOn g originSeries.sum (ball z r ∩ ball (0 : ℂ) (1 / 7))) := by
  have H := not_analytic_across_all_boundary_points
    (by norm_num : (0 : ℝ≥0) < 1 / 7) originSeries_radius_eq_one_seventh
    originSeries_has_power_series originSeries_analytic_on_disk
  by_contra h
  apply H
  intro z hz
  have hz' : z ∈ sphere (0 : ℂ) (1 / 7) := by exact_mod_cast hz
  rcases eq_or_ne (levelQuadratic z) 0 with hD | hD
  · by_contra hext
    exact h ⟨z, hD, fun hx => hext (by exact_mod_cast hx)⟩
  · exact_mod_cast origin_extends_across_ordinary_point hz' hD


end
end LevelSeven

end

section

open Filter PowerSeries
open scoped NNReal PowerSeries Topology

namespace LevelSeven

private noncomputable def quotientMiddle (n : ℕ) : ℝ :=
  let k : ℝ := (n : ℝ) + 1
  (117 * k ^ 2 + 156 * k + 60) / (9 * (k + 1) ^ 2)

private noncomputable def quotientPrevious (n : ℕ) : ℝ :=
  let k : ℝ := (n : ℝ) + 1
  49 * (3 * k + 1) ^ 2 / (9 * (k + 1) ^ 2)

noncomputable def quotientCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => -20 / 3
  | n + 2 => -(quotientMiddle n * quotientCoeff (n + 1) + quotientPrevious n * quotientCoeff n)

private theorem quotient_middle_error (n : ℕ) : |13 - quotientMiddle n| ≤ 18 / ((n : ℝ) + 2) := by
  unfold quotientMiddle
  let k : ℝ := (n : ℝ) + 1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have h₁ : 0 < k + 1 := by positivity
  have hd : 0 < 9 * (k + 1) ^ 2 := by positivity
  change |13 - (117 * k ^ 2 + 156 * k + 60) / (9 * (k + 1) ^ 2)| ≤ 18 / ((n : ℝ) + 2)
  rw [show (n : ℝ) + 2 = k + 1 by dsimp [k]; ring]
  have ha : (117 * k ^ 2 + 156 * k + 60) / (9 * (k + 1) ^ 2) ≤ 13 :=
    (div_le_iff₀ hd).2 (by nlinarith)
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  apply (le_div_iff₀ h₁).2
  field_simp [h₁.ne']
  nlinarith

private theorem quotient_previous_error (n : ℕ) : |49 - quotientPrevious n| ≤ 131 / ((n : ℝ) + 2) := by
  unfold quotientPrevious
  let k : ℝ := (n : ℝ) + 1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have h₁ : 0 < k + 1 := by positivity
  have hd : 0 < 9 * (k + 1) ^ 2 := by positivity
  change |49 - 49 * (3 * k + 1) ^ 2 / (9 * (k + 1) ^ 2)| ≤ 131 / ((n : ℝ) + 2)
  rw [show (n : ℝ) + 2 = k + 1 by dsimp [k]; ring]
  have ha : 49 * (3 * k + 1) ^ 2 / (9 * (k + 1) ^ 2) ≤ 49 :=
    (div_le_iff₀ hd).2 (by nlinarith)
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  apply (le_div_iff₀ h₁).2
  field_simp [h₁.ne']
  nlinarith

private noncomputable def quotientRecurrence : LevelSevenRecurrence where
  coeff := quotientCoeff
  middle := quotientMiddle
  previous := quotientPrevious
  initial_ne_zero := by simp [quotientCoeff]
  previous_ne_zero := fun n => ne_of_gt (by unfold quotientPrevious; positivity)
  recurrence := quotientCoeff.eq_3
  middle_error := quotient_middle_error
  previous_error := quotient_previous_error

noncomputable def quotientSeries : FormalMultilinearSeries ℂ ℂ ℂ := quotientRecurrence.series

theorem quotientSeries_radius : quotientSeries.radius = ((1 / 7 : ℝ≥0) : ENNReal) :=
  quotientRecurrence.radius_eq_one_seventh

noncomputable def quotientFormal : ℂ⟦X⟧ := PowerSeries.mk fun n => (quotientCoeff n : ℂ)

private noncomputable def formalEuler (f : ℂ⟦X⟧) : ℂ⟦X⟧ := X * derivative ℂ f

@[simp] private lemma coeff_formalEuler (f : ℂ⟦X⟧) (n : ℕ) :
    coeff n (formalEuler f) = (n : ℂ) * coeff n f := by
  cases n with
  | zero => simp [formalEuler]
  | succ n =>
    rw [formalEuler, coeff_succ_X_mul, coeff_derivative, mul_comm]
    norm_cast

/-- The Euler operator for the normalized quotient of the original solution. -/
noncomputable def quotientFormalResidual (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  let e := formalEuler f
  let e₂ := formalEuler e
  C 9 * e₂ + X ^ 1 * (C 117 * e₂ + C 156 * e + C 60 * f) +
    X ^ 2 * (C 441 * e₂ + C 1176 * e + C 784 * f)

theorem quotientFormal_equation : quotientFormalResidual quotientFormal = 0 := by
  ext m
  rcases m with _ | _ | n
  all_goals simp only [quotientFormalResidual, map_add, map_zero, coeff_X_pow_mul',
    coeff_C_mul, coeff_formalEuler, quotientFormal, coeff_mk]
  all_goals try (norm_num [quotientCoeff]; done)
  change _ + (if 1 ≤ n + 2 then _ else _) + (if 2 ≤ n + 2 then _ else _) = 0
  rw [if_pos (by omega : 1 ≤ n + 2), if_pos (by omega : 2 ≤ n + 2),
    show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
    quotientCoeff.eq_3 n]
  unfold quotientMiddle quotientPrevious
  push_cast
  have hk : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (show (n + 1 + 1 : ℕ) ≠ 0 by omega)
  field_simp [hk]
  ring

theorem quotientFormal_unique {f : ℂ⟦X⟧} (h₀ : coeff 0 f = 1)
    (hEq : quotientFormalResidual f = 0) : f = quotientFormal := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simpa [quotientFormal, quotientCoeff] using h₀
    · have he := congrArg (coeff 1) hEq
      have hq := congrArg (coeff 1) quotientFormal_equation
      have hz := ih 0 (by omega)
      simp only [quotientFormalResidual, map_add, map_zero, coeff_X_pow_mul',
        if_pos (le_rfl : 1 ≤ (1 : ℕ)), if_neg (by decide : ¬ 2 ≤ (1 : ℕ)), Nat.sub_self,
        coeff_C_mul, coeff_formalEuler, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
        mul_zero, zero_add, add_zero] at he hq
      linear_combination (he - hq - 60 * hz) / 9
    · have he := congrArg (coeff (n + 2)) hEq
      have hq := congrArg (coeff (n + 2)) quotientFormal_equation
      have hn : 1 ≤ n + 2 := by omega
      have h₁ := ih (n + 1) (by omega)
      have h₂ := ih n (by omega)
      simp only [quotientFormalResidual, map_add, map_zero, coeff_X_pow_mul',
        if_pos hn, if_pos (show 2 ≤ n + 2 by omega), coeff_C_mul, coeff_formalEuler,
        show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at he hq
      have hn₀ : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show (n + 2 : ℕ) ≠ 0 by omega)
      apply mul_left_cancel₀ (show (9 : ℂ) * ((n : ℂ) + 2) ^ 2 ≠ 0 from
        mul_ne_zero (by norm_num) (pow_ne_zero _ hn₀))
      push_cast at he hq
      linear_combination he - hq - (117 * ((n : ℂ) + 1) ^ 2 + 156 * ((n : ℂ) + 1) + 60) * h₁ -
        (441 * (n : ℂ) ^ 2 + 1176 * (n : ℂ) + 784) * h₂

noncomputable def quadraticFormal : ℂ⟦X⟧ := 1 + 13 * X + 49 * X ^ 2

noncomputable def originFormalResidual (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  let e := formalEuler f
  let e₂ := formalEuler e
  C 9 * e₂ + X ^ 1 * (C 117 * e₂ + C 78 * e + C 21 * f) +
    X ^ 2 * (C 441 * e₂ + C 588 * e + C 196 * f)

private theorem formalEuler_add (f g : ℂ⟦X⟧) :
    formalEuler (f + g) = formalEuler f + formalEuler g := by
  simp only [formalEuler, map_add, mul_add]

private theorem formalEuler_mul (f g : ℂ⟦X⟧) :
    formalEuler (f * g) = formalEuler f * g + f * formalEuler g := by
  simp only [formalEuler, Derivation.leibniz, smul_eq_mul]
  ring

private theorem formalEuler_quadratic :
    formalEuler quadraticFormal = 13 * X + 98 * X ^ 2 := by
  have h₁ : derivative ℂ (13 : ℂ⟦X⟧) = 0 := (derivative ℂ).map_natCast 13
  have h₂ : derivative ℂ (49 : ℂ⟦X⟧) = 0 := (derivative ℂ).map_natCast 49
  simp [quadraticFormal, formalEuler, Derivation.leibniz, smul_eq_mul, h₁, h₂]
  ring

private theorem formalEuler_quadratic_second :
    formalEuler (formalEuler quadraticFormal) = 13 * X + 196 * X ^ 2 := by
  rw [formalEuler_quadratic]
  have h₁ : derivative ℂ (13 : ℂ⟦X⟧) = 0 := (derivative ℂ).map_natCast 13
  have h₂ : derivative ℂ (98 : ℂ⟦X⟧) = 0 := (derivative ℂ).map_natCast 98
  simp [formalEuler, Derivation.leibniz, smul_eq_mul, h₁, h₂]
  ring

private theorem originFormalResidual_factored (f : ℂ⟦X⟧) :
    originFormalResidual f =
      9 * quadraticFormal * formalEuler (formalEuler f) +
        6 * formalEuler quadraticFormal * formalEuler f + (21 * X + 196 * X ^ 2) * f := by
  rw [formalEuler_quadratic]
  simp [originFormalResidual, quadraticFormal, map_ofNat]
  ring

private theorem quotientFormalResidual_factored (f : ℂ⟦X⟧) :
    quotientFormalResidual f =
      9 * quadraticFormal * formalEuler (formalEuler f) +
        12 * formalEuler quadraticFormal * formalEuler f +
        (21 * X + 196 * X ^ 2 + 3 * formalEuler (formalEuler quadraticFormal)) * f := by
  rw [formalEuler_quadratic_second, formalEuler_quadratic]
  simp [quotientFormalResidual, quadraticFormal, map_ofNat]
  ring

/-- Multiplication by a cube root of the quadratic changes the quotient
equation back to the original equation. The identity uses formal derivatives. -/
theorem formal_cube_root_gauge {g : ℂ⟦X⟧} (hg : g ^ 3 = quadraticFormal) (f : ℂ⟦X⟧) :
    originFormalResidual (g * f) = g * quotientFormalResidual f := by
  rw [originFormalResidual_factored, quotientFormalResidual_factored, ← hg]
  simp only [show g ^ 3 = (g * g) * g by ring, formalEuler_mul, formalEuler_add]
  ring

private theorem originFormalResidual_taylor : originFormalResidual (analyticTaylor originSeries.sum) = 0 := by
  rw [originSeries_taylor]
  let f := frobeniusFormal
  let e := (X : ℝ⟦X⟧) * derivative ℝ f
  let e₂ := (X : ℝ⟦X⟧) * derivative ℝ e
  have h : C 9 * e₂ + X ^ 1 * (C 117 * e₂ + C 78 * e + C 21 * f) +
      X ^ 2 * (C 441 * e₂ + C 588 * e + C 196 * f) = 0 := frobeniusFormal_satisfies_euler
  have hm := congrArg (PowerSeries.map Complex.ofRealHom) h
  simpa only [e, e₂, f, originFormalResidual, formalEuler, map_add, map_mul, map_pow,
    PowerSeries.map_C, PowerSeries.map_X, powerSeries_map_derivative, map_zero, map_ofNat] using hm

private theorem taylor_eventuallyEq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    analyticTaylor f = analyticTaylor g := by
  ext n
  simp only [coeff_analyticTaylor, h.iteratedDeriv_eq n]

private theorem taylor_one : analyticTaylor (fun _ : ℂ => (1 : ℂ)) = 1 := by
  ext n
  rcases n with _ | n <;> simp [coeff_analyticTaylor, PowerSeries.coeff_one, iteratedDeriv_const]

private theorem taylor_pow (n : ℕ) : analyticTaylor (fun z : ℂ => z ^ n) = X ^ n := by
  simpa only [mul_one, taylor_one] using
    (analyticTaylor_pow_mul n (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0))

private theorem taylor_quadratic : analyticTaylor levelQuadratic = quadraticFormal := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ => 13 * z ^ (1 : ℕ)) 0 := by fun_prop
  have h₂ : AnalyticAt ℂ (fun z : ℂ => 49 * z ^ (2 : ℕ)) 0 := by fun_prop
  have h₀ : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0 := analyticAt_const
  rw [show levelQuadratic =
      (fun _ : ℂ => (1 : ℂ)) + (fun z : ℂ => 13 * z ^ (1 : ℕ)) + (fun z : ℂ => 49 * z ^ (2 : ℕ)) by
        ext z; simp [levelQuadratic]]
  rw [analyticTaylor_add (h₀.add h₁) h₂, analyticTaylor_add h₀ h₁]
  rw [analyticTaylor_const_mul 13 (fun z => z ^ (1 : ℕ)),
    analyticTaylor_const_mul 49 (fun z => z ^ (2 : ℕ)), taylor_pow 1, taylor_pow 2, taylor_one]
  simp [map_ofNat, quadraticFormal]

/-- The normalized analytic quotient has the exact Taylor series of
the checked quotient recurrence. Only the germ of the cube root is needed. -/
theorem quotient_hasFPowerSeriesAt {G : ℂ → ℂ} (hGa : AnalyticAt ℂ G 0) (hG₀ : G 0 = 1)
    (hGcube : (fun z => G z ^ 3) =ᶠ[𝓝 0] levelQuadratic) :
    HasFPowerSeriesAt (fun z => originSeries.sum z / G z) quotientSeries 0 := by
  let F := fun z => originSeries.sum z / G z
  have hG₀' : G 0 ≠ 0 := hG₀ ▸ one_ne_zero
  have hFa : AnalyticAt ℂ F 0 := analytic_originSeries.div hGa hG₀'
  have hGformal : analyticTaylor G ^ 3 = quadraticFormal := by
    have hpow : analyticTaylor (fun z => G z ^ 3) = analyticTaylor G ^ 3 := by
      rw [show (fun z => G z ^ 3) = (G * G) * G by ext z; simp [pow_succ]]
      rw [analyticTaylor_mul (hGa.mul hGa) hGa, analyticTaylor_mul hGa hGa, pow_succ, pow_two]
    rw [← hpow, taylor_eventuallyEq hGcube, taylor_quadratic]
  have hGF : G * F =ᶠ[𝓝 0] originSeries.sum := by
    filter_upwards [hGa.continuousAt.eventually_ne hG₀'] with z hz
    change G z * (originSeries.sum z / G z) = originSeries.sum z
    field_simp [hz]
  have hprod : analyticTaylor G * analyticTaylor F = analyticTaylor originSeries.sum := by
    rw [← analyticTaylor_mul hGa hFa, taylor_eventuallyEq hGF]
  have hres := formal_cube_root_gauge hGformal (analyticTaylor F)
  rw [hprod, originFormalResidual_taylor] at hres
  have hGformal₀ : analyticTaylor G ≠ 0 := by
    intro h
    have hc := congrArg (coeff 0) h
    simp [coeff_analyticTaylor, hG₀] at hc
  have hFt : analyticTaylor F = quotientFormal := by
    apply quotientFormal_unique
    · simp [coeff_analyticTaylor, F, originSeries_sum_zero, hG₀]
    · exact (mul_eq_zero.mp hres.symm).resolve_left hGformal₀
  have hR : 0 < quotientSeries.radius := by rw [quotientSeries_radius]; norm_num
  let S := quotientSeries.sum
  have hS := (quotientSeries.hasFPowerSeriesOnBall hR).hasFPowerSeriesAt
  have hSa : AnalyticAt ℂ S 0 := hS.analyticAt
  have hSt : analyticTaylor S = quotientFormal := analyticTaylor_of_scalars_series hS
  have hneg : AnalyticAt ℂ (fun z => (-1 : ℂ) * F z) 0 := analyticAt_const.mul hFa
  have hd := analytic_eq_zero_of_analyticTaylor_eq_zero (hSa.add hneg) (by
    rw [analyticTaylor_add hSa hneg, analyticTaylor_const_mul, hSt, hFt]
    simp)
  refine hS.congr (hd.mono fun z hz => ?_)
  change S z + (-1 : ℂ) * F z = 0 at hz
  linear_combination hz


end LevelSeven

end

section

open Filter
open Metric Set
open scoped NNReal Topology

namespace LevelSeven

theorem originSeries_conj (z : ℂ) :
    originSeries.sum (star z) = star (originSeries.sum z) := by
  change FormalMultilinearSeries.ofScalarsSum _ (star z) =
    star (FormalMultilinearSeries.ofScalarsSum _ z)
  simp only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul, Complex.star_def,
    Complex.conj_tsum, map_mul, map_pow, Complex.conj_ofReal]

private theorem hasDerivAt_conjugated {f : ℂ → ℂ} {v z : ℂ}
    (h : HasDerivAt f v (star z)) :
    HasDerivAt (fun w => star (f (star w))) (star v) z := by
  have hc : Continuous (star : ℂ → ℂ) := Complex.continuous_conj
  have hp : Tendsto (star : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] star z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hc.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    change star w ≠ star z
    exact fun e => hw (by simpa using congrArg (star : ℂ → ℂ) e)
  have hlim : Tendsto (fun w : ℂ => star (slope f (star z) (star w))) (𝓝[≠] z) (𝓝 (star v)) :=
    hc.continuousAt.tendsto.comp (h.tendsto_slope.comp hp)
  apply hasDerivAt_iff_tendsto_slope.mpr
  convert hlim using 1
  ext w
  simp [slope_def_field]

theorem analyticAt_conjugated {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f (star z)) :
    AnalyticAt ℂ (fun w => star (f (star w))) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hc : Continuous (star : ℂ → ℂ) := Complex.continuous_conj
  filter_upwards [hc.continuousAt.eventually h.eventually_analyticAt] with w hw
  exact (hasDerivAt_conjugated hw.differentiableAt.hasDerivAt).differentiableAt

theorem analytic_extension_conj {f : ℂ → ℂ} (hf : ∀ z, f (star z) = star (f z)) {z : ℂ}
    (h : ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball z r) ∧
      EqOn g f (ball z r ∩ ball 0 (1 / 7))) :
    ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (star z) r) ∧
      EqOn g f (ball (star z) r ∩ ball 0 (1 / 7)) := by
  obtain ⟨r, hr, g, hga, hEq⟩ := h
  have hball {a b : ℂ} {r' : ℝ} (h : a ∈ ball b r') : star a ∈ ball (star b) r' := by
    simpa only [mem_ball, Complex.star_def, Complex.dist_conj_conj] using h
  let G (w : ℂ) := star (g (star w))
  refine ⟨r, hr, G, ?_, ?_⟩
  · apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro w hw
    have hw' : star w ∈ ball z r := by simpa only [star_star] using hball hw
    exact (hasDerivAt_conjugated (hga _ hw').differentiableAt.hasDerivAt).differentiableAt.differentiableWithinAt
  · intro w hw
    have hw' : star w ∈ ball z r := by simpa only [star_star] using hball hw.1
    have hw₀ : star w ∈ ball (0 : ℂ) (1 / 7) := by simpa only [star_zero] using hball hw.2
    simp only [G, hEq ⟨hw', hw₀⟩, hf, star_star]

theorem origin_extension_conj {z : ℂ}
    (h : ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball z r) ∧
      EqOn g originSeries.sum (ball z r ∩ ball 0 (1 / 7))) :
    ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (star z) r) ∧
      EqOn g originSeries.sum (ball (star z) r ∩ ball 0 (1 / 7)) :=
  analytic_extension_conj originSeries_conj h

theorem originSeries_has_singular_boundary_point :
    ∃ z ∈ sphere (0 : ℂ) (1 / 7), ¬ (∃ r > 0, ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (ball z r) ∧
      EqOn g originSeries.sum (ball z r ∩ ball 0 (1 / 7))) := by
  have hrad : 0 < originSeries.radius := by
    rw [originSeries_radius_eq_one_seventh]
    norm_num
  have H := not_analytic_across_all_boundary_points
    (by norm_num : (0 : ℝ≥0) < 1 / 7) originSeries_radius_eq_one_seventh
    (originSeries.hasFPowerSeriesOnBall hrad).hasFPowerSeriesAt originSeries_analytic_on_disk
  by_contra h
  apply H
  intro z hz
  by_contra he
  exact h ⟨z, by exact_mod_cast hz, fun hx => he (by exact_mod_cast hx)⟩


end LevelSeven

end

section

open Filter Metric Set
open scoped NNReal Topology

namespace LevelSeven

noncomputable section

def cubeRootGauge (r z : ℂ) : ℂ :=
  (1 - z / r) ^ (1 / 3 : ℂ) * (1 - z / star r) ^ (1 / 3 : ℂ)

private theorem cube_of_cpow_third (z : ℂ) : (z ^ (1 / 3 : ℂ)) ^ (3 : ℕ) = z := by
  rw [← Complex.cpow_mul_nat, show (1 / 3 : ℂ) * (3 : ℕ) = 1 by norm_num, Complex.cpow_one]

theorem cubeRootGauge_cube {r : ℂ} (hr : levelQuadratic r = 0) (z : ℂ) :
    cubeRootGauge r z ^ 3 = levelQuadratic z := by
  rw [cubeRootGauge, mul_pow, cube_of_cpow_third, cube_of_cpow_third, levelQuadratic_normalized_factors hr]

@[simp] theorem cubeRootGauge_zero (r : ℂ) : cubeRootGauge r 0 = 1 := by simp [cubeRootGauge]

private theorem re_lt_one_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    z.re < 1 := by
  have hle := (Complex.re_le_norm z).trans hz
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    apply hne
    apply Complex.ext
    · simpa using h
    · have he : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have hs : ‖z‖ = 1 := le_antisymm hz (h ▸ Complex.re_le_norm z)
      have hi : z.im ^ 2 = 0 := by rw [hs, h] at he; nlinarith
      rw [pow_two, mul_eq_zero] at hi
      simpa using hi

theorem disk_factor_slit {r z : ℂ} (hr : ‖r‖ = 1 / 7) (hz : z ∈ closedBall 0 (1 / 7))
    (hne : z ≠ r) : 1 - z / r ∈ Complex.slitPlane := by
  have hr₀ : r ≠ 0 := norm_pos_iff.mp (by rw [hr]; norm_num)
  have hn : ‖z / r‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hr₀), hr]
    simpa only [mem_closedBall, dist_zero_right] using hz
  have hq : z / r ≠ 1 := fun h => hne ((div_eq_one_iff_eq hr₀).mp h)
  apply Complex.mem_slitPlane_iff.mpr
  exact Or.inl (by simp only [Complex.sub_re, Complex.one_re]; exact sub_pos.mpr (re_lt_one_of_norm_le hn hq))

theorem cubeRootGauge_analytic {r z : ℂ} (hr : levelQuadratic r = 0)
    (hz : z ∈ closedBall 0 (1 / 7)) (h₁ : z ≠ r) (h₂ : z ≠ star r) :
    AnalyticAt ℂ (cubeRootGauge r) z := by
  have hR := levelQuadratic_root_norm hr
  have hR' : ‖star r‖ = 1 / 7 := by simpa only [norm_star] using hR
  have ha : AnalyticAt ℂ (fun t : ℂ => 1 - t / r) z := by fun_prop
  have hb : AnalyticAt ℂ (fun t : ℂ => 1 - t / star r) z := by fun_prop
  exact (ha.cpow analyticAt_const (disk_factor_slit hR hz h₁)).mul
    (hb.cpow analyticAt_const (disk_factor_slit hR' hz h₂))

theorem normalizedQuotient_has_series {r : ℂ} (hr : levelQuadratic r = 0) :
    HasFPowerSeriesAt (fun z => originSeries.sum z / cubeRootGauge r z) quotientSeries 0 := by
  have hR := levelQuadratic_root_norm hr
  have h₁ : (0 : ℂ) ≠ r := by rintro rfl; norm_num at hR
  have h₂ : (0 : ℂ) ≠ star r := fun h => h₁ (by simpa only [star_star, star_zero] using congrArg star h)
  exact quotient_hasFPowerSeriesAt (cubeRootGauge_analytic hr (mem_closedBall_self (by norm_num)) h₁ h₂)
    (cubeRootGauge_zero r) (Eventually.of_forall (cubeRootGauge_cube hr))

theorem normalizedQuotient_analytic_on_disk {r : ℂ} (hr : levelQuadratic r = 0) :
    AnalyticOnNhd ℂ (fun z => originSeries.sum z / cubeRootGauge r z) (ball 0 (1 / 7)) := by
  intro z hz
  have hR := levelQuadratic_root_norm hr
  have hn : ‖z‖ < 1 / 7 := by simpa only [mem_ball, dist_zero_right] using hz
  have h₁ : z ≠ r := by rintro rfl; rw [hR] at hn; exact (lt_irrefl _) hn
  have h₂ : z ≠ star r := by rintro rfl; rw [norm_star, hR] at hn; exact (lt_irrefl _) hn
  have hG : cubeRootGauge r z ≠ 0 := fun h => by
    have he := cubeRootGauge_cube hr z
    rw [h, zero_pow (by norm_num : (3 : ℕ) ≠ 0)] at he
    exact levelQuadratic_ne_zero_on_disk hz he.symm
  exact (originSeries_analytic_on_disk z hz).div
    (cubeRootGauge_analytic hr (ball_subset_closedBall hz) h₁ h₂) hG

theorem quotientSeries_conj (z : ℂ) :
    quotientSeries.sum (star z) = star (quotientSeries.sum z) := by
  change FormalMultilinearSeries.ofScalarsSum (fun n => (quotientCoeff n : ℂ)) (star z) =
    star (FormalMultilinearSeries.ofScalarsSum (fun n => (quotientCoeff n : ℂ)) z)
  simp only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul, Complex.star_def,
    Complex.conj_tsum, map_mul, map_pow, Complex.conj_ofReal]

theorem quotientSeries_analytic_on_disk : AnalyticOnNhd ℂ quotientSeries.sum (ball 0 (1 / 7)) := by
  have hR : (0 : ENNReal) < ↑(1 / 7 : ℝ≥0) := by norm_num
  have h := (quotientSeries.hasFPowerSeriesOnBall (quotientSeries_radius ▸ hR)).analyticOnNhd
  rw [quotientSeries_radius, ← ENNReal.ofReal_coe_nnreal, eball_ofReal] at h
  exact h

theorem quotientSeries_eq_normalizedQuotient {r : ℂ} (hr : levelQuadratic r = 0) :
    EqOn quotientSeries.sum (fun z => originSeries.sum z / cubeRootGauge r z) (ball 0 (1 / 7)) := by
  obtain ⟨R, hR⟩ := normalizedQuotient_has_series hr
  have hlocal : quotientSeries.sum =ᶠ[𝓝 0] (fun z => originSeries.sum z / cubeRootGauge r z) := by
    filter_upwards [eball_mem_nhds 0 hR.r_pos] with z hz
    have hs := hR.hasSum hz
    rw [zero_add] at hs
    exact hs.tsum_eq
  exact quotientSeries_analytic_on_disk.eqOn_of_preconnected_of_eventuallyEq
    (normalizedQuotient_analytic_on_disk hr) (convex_ball (0 : ℂ) (1 / 7)).isPreconnected
    (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 7)) hlocal

private abbrev extendsAcross (f : ℂ → ℂ) (z : ℂ) : Prop :=
    ∃ s > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball z s) ∧
      EqOn g f (ball z s ∩ ball 0 (1 / 7))

private theorem quotient_extends_at_ordinary {r z : ℂ} (hr : levelQuadratic r = 0)
    (hz : z ∈ sphere 0 (1 / 7)) (hD : levelQuadratic z ≠ 0) :
    extendsAcross quotientSeries.sum z := by
  have h₁ : z ≠ r := fun h => hD (h.symm ▸ hr)
  have h₂ : z ≠ star r := by
    intro h
    apply hD
    rw [h, levelQuadratic_normalized_factors hr]
    have hn : star r ≠ 0 := by
      rw [← norm_pos_iff, norm_star, levelQuadratic_root_norm hr]
      norm_num
    rw [div_self hn, sub_self, mul_zero]
  have hGa := cubeRootGauge_analytic hr (sphere_subset_closedBall hz) h₁ h₂
  have hGn : cubeRootGauge r z ≠ 0 := fun h => by
    have he := cubeRootGauge_cube hr z
    rw [h, zero_pow (by norm_num : (3 : ℕ) ≠ 0)] at he
    exact hD he.symm
  obtain ⟨s, hs, g, hga, hg⟩ := origin_extends_across_ordinary_point hz hD
  obtain ⟨δ, hδ, hgδ⟩ := Metric.mem_nhds_iff.mp
    (hGa.eventually_analyticAt.and (hGa.continuousAt.eventually_ne hGn))
  have hsub₁ : ball z (min s δ) ⊆ ball z s := ball_subset_ball (min_le_left _ _)
  have hsub₂ : ball z (min s δ) ⊆ ball z δ := ball_subset_ball (min_le_right _ _)
  refine ⟨min s δ, lt_min hs hδ, fun w => g w / cubeRootGauge r w, ?_, ?_⟩
  · intro w hw
    have ha := hgδ (hsub₂ hw)
    exact (hga w (hsub₁ hw)).div ha.1 ha.2
  · intro w hw
    rw [quotientSeries_eq_normalizedQuotient hr hw.2]
    change g w / cubeRootGauge r w = originSeries.sum w / cubeRootGauge r w
    rw [hg ⟨hsub₁ hw.1, hw.2⟩]

private theorem quotient_extends_at_pure_fractional_root {r : ℂ} (hr : levelQuadratic r = 0)
    {δ : ℝ} (hδ : 0 < δ) {β : ℂ}
    (hEq : EqOn (originSeries.sum ∘ rootCoordinate r) (fun w => β * fractionalRoot r w) (rootLens δ)) :
    extendsAcross quotientSeries.sum r := by
  have hR := levelQuadratic_root_norm hr
  have hr₀ : r ≠ 0 := norm_pos_iff.mp (by rw [hR]; norm_num)
  have hrC : r ≠ star r := levelQuadratic_root_ne_conj hr
  have hrB : r ∈ closedBall (0 : ℂ) (1 / 7) := by
    simpa only [mem_closedBall, dist_zero_right, hR] using (le_rfl : (1 / 7 : ℝ) ≤ 1 / 7)
  let q (z : ℂ) := 1 - z / r
  let a := ((atRoot r).series (1 / 3)).sum
  let b (z : ℂ) := (1 - z / star r) ^ (1 / 3 : ℂ)
  let g (z : ℂ) := β * a (q z) / b z
  have hq : q r = 0 := by simp [q, hr₀]
  have hqa : AnalyticAt ℂ q r := by unfold q; fun_prop
  have haa : AnalyticAt ℂ a 0 := (atRoot r).analytic_series (by norm_num) le_rfl
  have ha : AnalyticAt ℂ (a ∘ q) r := haa.comp_of_eq hqa hq
  have hR' : ‖star r‖ = 1 / 7 := by simpa only [norm_star] using hR
  have hb : AnalyticAt ℂ b r := by
    exact (show AnalyticAt ℂ (fun t : ℂ => 1 - t / star r) r by fun_prop).cpow analyticAt_const
      (disk_factor_slit hR' hrB hrC)
  have hb₀ : b r ≠ 0 := by
    intro he
    exact Complex.slitPlane_ne_zero (disk_factor_slit hR' hrB hrC)
      ((Complex.cpow_eq_zero_iff _ _).mp he).1
  have hg : AnalyticAt ℂ g r := (analyticAt_const.mul ha).div hb hb₀
  obtain ⟨s, hs, hsa⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  let d := min s (‖r‖ * δ)
  have hdist (z : ℂ) (hz : z ∈ ball r d) : ‖q z‖ < δ := by
    have hv : z ∈ ball r (‖r‖ * δ) := ball_subset_ball (min_le_right _ _) hz
    have hqz : q z = (r - z) / r := by dsimp [q]; field_simp [hr₀]
    rw [hqz, norm_div, norm_sub_rev, div_lt_iff₀ (norm_pos_iff.mpr hr₀), mul_comm]
    simpa only [mem_ball, dist_eq_norm] using hv
  refine ⟨d, lt_min hs (mul_pos (norm_pos_iff.mpr hr₀) hδ), g,
    fun z hz => hsa (ball_subset_ball (min_le_left _ _) hz), ?_⟩
  intro z hz
  have hw : q z ∈ rootLens δ := by
    refine ⟨?_, ?_⟩
    · simpa only [mem_ball, dist_zero_right] using hdist z hz.1
    · rw [mem_ball, dist_eq_norm, show q z - 1 = -(z / r) by dsimp [q]; ring,
        norm_neg, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hr₀), one_mul, hR]
      simpa only [mem_ball, dist_zero_right] using hz.2
  have he : rootCoordinate r (q z) = z := by
    unfold rootCoordinate q
    field_simp [hr₀]
    ring
  have hy := hEq hw
  change originSeries.sum (rootCoordinate r (q z)) = β * fractionalRoot r (q z) at hy
  rw [he] at hy
  have hqr : (q z) ^ (1 / 3 : ℂ) ≠ 0 := by
    intro hz₀
    have hzero : q z = 0 := ((Complex.cpow_eq_zero_iff _ _).mp hz₀).1
    change 1 - z / r = 0 at hzero
    have heq := (div_eq_one_iff_eq hr₀).mp (sub_eq_zero.mp hzero).symm
    have hsmall : ‖z‖ < 1 / 7 := by simpa only [mem_ball, dist_zero_right] using hz.2
    rw [heq, hR] at hsmall
    exact (lt_irrefl _) hsmall
  rw [quotientSeries_eq_normalizedQuotient hr hz.2]
  change g z = originSeries.sum z / cubeRootGauge r z
  rw [hy]
  change β * a (q z) / b z = β * ((q z) ^ (1 / 3 : ℂ) * a (q z)) / ((q z) ^ (1 / 3 : ℂ) * b z)
  rw [show β * ((q z) ^ (1 / 3 : ℂ) * a (q z)) = (q z) ^ (1 / 3 : ℂ) * (β * a (q z)) by ring,
    mul_div_mul_left _ _ hqr]

theorem origin_regular_coefficient_ne_zero_of_match {r : ℂ} (hr : levelQuadratic r = 0)
    {δ : ℝ} (hδ : 0 < δ) {α β : ℂ}
    (hEq : EqOn (originSeries.sum ∘ rootCoordinate r)
      (fun w => α * regularRoot r w + β * fractionalRoot r w) (rootLens δ)) :
    α ≠ 0 := by
  rintro rfl
  have h₁ : extendsAcross quotientSeries.sum r := quotient_extends_at_pure_fractional_root hr hδ
    (by simpa only [zero_mul, zero_add] using hEq)
  have h₂ : extendsAcross quotientSeries.sum (star r) := analytic_extension_conj quotientSeries_conj h₁
  have hPS : HasFPowerSeriesAt quotientSeries.sum quotientSeries 0 := by
    have hR : 0 < quotientSeries.radius := by rw [quotientSeries_radius]; norm_num
    exact (quotientSeries.hasFPowerSeriesOnBall hR).hasFPowerSeriesAt
  apply not_analytic_across_all_boundary_points (by norm_num : (0 : ℝ≥0) < 1 / 7)
    quotientSeries_radius hPS quotientSeries_analytic_on_disk
  intro z hz
  rcases eq_or_ne (levelQuadratic z) 0 with hD | hD
  · rcases levelQuadratic_roots_eq_or_conj hr hD with h | h
    · rw [h]
      exact_mod_cast h₁
    · rw [h]
      exact_mod_cast h₂
  · exact_mod_cast quotient_extends_at_ordinary hr (by exact_mod_cast hz) hD


end
end LevelSeven

end

section

open Metric Set

namespace LevelSeven

/-- Both roots of the quadratic are genuine singularities of the
origin solution. The other boundary points have holomorphic extensions. -/
theorem origin_singular_at_each_quadratic_root {z : ℂ} (hz : levelQuadratic z = 0) :
    ¬ (∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball z r) ∧
      EqOn g originSeries.sum (ball z r ∩ ball (0 : ℂ) (1 / 7))) := by
  intro h
  obtain ⟨w, hw, hnot⟩ := origin_singular_at_a_quadratic_root
  apply hnot
  rcases levelQuadratic_roots_eq_or_conj hz hw with rfl | rfl
  · exact h
  · exact origin_extension_conj h

theorem origin_matches_with_nonzero_fractional_coefficient {z : ℂ} (hz : levelQuadratic z = 0) :
    ∃ δ > 0, ∃ α β : ℂ, β ≠ 0 ∧
      EqOn (originSeries.sum ∘ rootCoordinate z)
        (fun w => α * regularRoot z w + β * fractionalRoot z w) (rootLens δ) := by
  obtain ⟨δ, hδ, α, β, hmatch⟩ := origin_matches_at_root hz
  refine ⟨δ, hδ, α, β, ?_, hmatch⟩
  rintro rfl
  apply origin_singular_at_each_quadratic_root hz
  apply origin_extends_at_root_of_zero_fractional hz hδ (α := α)
  simpa only [zero_mul, add_zero] using hmatch

theorem origin_matches_with_nonzero_coefficients {z : ℂ} (hz : levelQuadratic z = 0) :
    ∃ δ > 0, ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧
      EqOn (originSeries.sum ∘ rootCoordinate z)
        (fun w => α * regularRoot z w + β * fractionalRoot z w) (rootLens δ) := by
  obtain ⟨δ, hδ, α, β, hβ, hmatch⟩ := origin_matches_with_nonzero_fractional_coefficient hz
  exact ⟨δ, hδ, α, β, origin_regular_coefficient_ne_zero_of_match hz hδ hmatch, hβ, hmatch⟩


end LevelSeven

end

section

open Metric Set
open scoped Topology

namespace LevelSeven

noncomputable section

def originCube (z : ℂ) := (originSeries.sum z) ^ (3 : ℕ)

private theorem cpow_third_sq (z : ℂ) : (z ^ (1 / 3 : ℂ)) ^ (2 : ℕ) = z ^ (2 / 3 : ℂ) := by
  rw [← Complex.cpow_mul_nat, show (1 / 3 : ℂ) * (2 : ℕ) = 2 / 3 by norm_num]

private theorem cpow_third_cube (z : ℂ) : (z ^ (1 / 3 : ℂ)) ^ (3 : ℕ) = z := by
  rw [← Complex.cpow_mul_nat, show (1 / 3 : ℂ) * (3 : ℕ) = 1 by norm_num, Complex.cpow_one]

private theorem regularRoot_zero (r : ℂ) : regularRoot r 0 = 1 := by
  change FormalMultilinearSeries.ofScalarsSum ((atRoot r).coeff 0) 0 = 1
  simp [RootOperator.coeff]

private theorem rootFactor_zero (r : ℂ) : ((atRoot r).series (1 / 3)).sum 0 = 1 := by
  change FormalMultilinearSeries.ofScalarsSum ((atRoot r).coeff (1 / 3)) 0 = 1
  simp [RootOperator.coeff]

/-- Cubing the two local solutions gives an analytic part and two
fractional powers. The first fractional factor is nonzero at the root. -/
theorem originCube_local_expansion {r : ℂ} (hr : levelQuadratic r = 0) :
    ∃ δ > 0, ∃ A B C : ℂ → ℂ,
      AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧ AnalyticAt ℂ C 0 ∧ B 0 ≠ 0 ∧
      EqOn (originCube ∘ rootCoordinate r)
        (fun w => A w + w ^ (1 / 3 : ℂ) * B w + w ^ (2 / 3 : ℂ) * C w) (rootLens δ) := by
  obtain ⟨δ, hδ, α, β, hα, hβ, hmatch⟩ := origin_matches_with_nonzero_coefficients hr
  let a := fun w => α * regularRoot r w
  let b := fun w => β * ((atRoot r).series (1 / 3)).sum w
  let A := fun w => a w ^ 3 + w * b w ^ 3
  let B := fun w => 3 * a w ^ 2 * b w
  let C := fun w => 3 * a w * b w ^ 2
  have ha : AnalyticAt ℂ a 0 := analyticAt_const.mul (rootSeries_analytic_both r).1
  have hb : AnalyticAt ℂ b 0 := analyticAt_const.mul (rootSeries_analytic_both r).2
  have hA : AnalyticAt ℂ A 0 := (ha.pow 3).add (analyticAt_id.mul (hb.pow 3))
  have hB : AnalyticAt ℂ B 0 := (analyticAt_const.mul (ha.pow 2)).mul hb
  have hC : AnalyticAt ℂ C 0 := (analyticAt_const.mul ha).mul (hb.pow 2)
  have hB₀ : B 0 ≠ 0 := by
    simpa only [B, a, b, regularRoot_zero, rootFactor_zero, mul_one] using
      (mul_ne_zero (mul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) (pow_ne_zero 2 hα)) hβ)
  refine ⟨δ, hδ, A, B, C, hA, hB, hC, hB₀, ?_⟩
  intro w hw
  have hy : originSeries.sum (rootCoordinate r w) = a w + w ^ (1 / 3 : ℂ) * b w := by
    simpa only [Function.comp_apply, fractionalRoot, a, b, mul_left_comm] using hmatch hw
  change (originSeries.sum (rootCoordinate r w)) ^ 3 = _
  rw [hy]
  dsimp only [A, B, C]
  linear_combination (b w ^ 3) * cpow_third_cube w + (3 * a w * b w ^ 2) * cpow_third_sq w

def analyticReflection (f : ℂ → ℂ) (z : ℂ) := star (f (star z))

private theorem star_rootLens {δ : ℝ} {w : ℂ} (hw : w ∈ rootLens δ) : star w ∈ rootLens δ := by
  have hball {a b : ℂ} {s : ℝ} (h : a ∈ ball b s) : star a ∈ ball (star b) s := by
    simpa only [mem_ball, Complex.star_def, Complex.dist_conj_conj] using h
  exact ⟨by simpa only [star_zero] using hball hw.1, by simpa only [star_one] using hball hw.2⟩

private theorem cpow_reflect {w s : ℂ} (hw : w ∈ Complex.slitPlane) (hs : star s = s) :
    star ((star w) ^ s) = w ^ s := by
  have he := Complex.conj_cpow w s (Complex.slitPlane_arg_ne_pi hw)
  change (star w) ^ s = star (w ^ star s) at he
  rw [he, hs, star_star]

theorem originCube_reflect_expansion {r : ℂ} {δ : ℝ} {A B C : ℂ → ℂ}
    (h : EqOn (originCube ∘ rootCoordinate r)
      (fun w => A w + w ^ (1 / 3 : ℂ) * B w + w ^ (2 / 3 : ℂ) * C w) (rootLens δ)) :
    EqOn (originCube ∘ rootCoordinate (star r))
      (fun w => analyticReflection A w + w ^ (1 / 3 : ℂ) * analyticReflection B w +
        w ^ (2 / 3 : ℂ) * analyticReflection C w) (rootLens δ) := by
  intro w hw
  have he := congrArg (star : ℂ → ℂ) (h (star_rootLens hw))
  have hz : star (rootCoordinate r (star w)) = rootCoordinate (star r) w := by
    simp [rootCoordinate]
  have h₁ : star (1 / 3 : ℂ) = (1 / 3 : ℂ) := by simp
  have h₂ : star (2 / 3 : ℂ) = (2 / 3 : ℂ) := by simp
  simp only [Function.comp_apply, originCube, star_pow, ← originSeries_conj, hz, star_add, star_mul,
    cpow_reflect (rootLens_slit hw) h₁, cpow_reflect (rootLens_slit hw) h₂, analyticReflection] at he ⊢
  linear_combination he

theorem analyticReflection_analytic_at_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (analyticReflection f) 0 :=
  analyticAt_conjugated (by simpa only [star_zero] using hf)

def singularityTerms (r L M z : ℂ) : ℂ :=
  L * (1 - z / r) ^ (1 / 3 : ℂ) + M * (1 - z / r) ^ (2 / 3 : ℂ) +
    star L * (1 - z / star r) ^ (1 / 3 : ℂ) + star M * (1 - z / star r) ^ (2 / 3 : ℂ)

/-- The remainder after subtracting the two fractional terms of lowest
degree at each root. -/
def singularityRemainder (r L M z : ℂ) : ℂ := originCube z - singularityTerms r L M z

/-- In the root coordinate the two remaining fractional terms have
one extra factor of the coordinate, and all three factors are analytic. -/
def HasLocalRemainder (f : ℂ → ℂ) (r : ℂ) : Prop :=
  ∃ δ > 0, ∃ A B C : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧ AnalyticAt ℂ C 0 ∧
    EqOn (f ∘ rootCoordinate r)
      (fun w => A w + w * w ^ (1 / 3 : ℂ) * B w + w * w ^ (2 / 3 : ℂ) * C w) (rootLens δ)

private theorem analyticAt_dslope_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨p, hp⟩ := hf
  exact hp.has_fpower_series_dslope_fslope.analyticAt

private theorem opposite_fractional_analytic {r : ℂ} (hr : levelQuadratic r = 0) (s : ℂ) :
    AnalyticAt ℂ (fun w => (1 - rootCoordinate r w / star r) ^ s) 0 := by
  have hR := levelQuadratic_root_norm hr
  have hR' : ‖star r‖ = 1 / 7 := by rw [norm_star, hR]
  have hmem : r ∈ closedBall (0 : ℂ) (1 / 7) := by
    simpa only [mem_closedBall, dist_zero_right, hR] using (le_rfl : (1 / 7 : ℝ) ≤ 1 / 7)
  have hslit := disk_factor_slit hR' hmem (levelQuadratic_root_ne_conj hr)
  have ha : AnalyticAt ℂ (fun w : ℂ => 1 - rootCoordinate r w / star r) 0 := by
    unfold rootCoordinate
    fun_prop
  apply ha.cpow analyticAt_const
  simpa [rootCoordinate] using hslit

private theorem localRemainder_of_expansion {r : ℂ} (hr : levelQuadratic r = 0)
    {δ : ℝ} (hδ : 0 < δ) {A B C : ℂ → ℂ}
    (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) (hC : AnalyticAt ℂ C 0)
    (hexp : EqOn (originCube ∘ rootCoordinate r)
        (fun w => A w + w ^ (1 / 3 : ℂ) * B w + w ^ (2 / 3 : ℂ) * C w) (rootLens δ)) :
    HasLocalRemainder (singularityRemainder r (B 0) (C 0)) r := by
  let H (w : ℂ) := A w - star (B 0) * (1 - rootCoordinate r w / star r) ^ (1 / 3 : ℂ) -
    star (C 0) * (1 - rootCoordinate r w / star r) ^ (2 / 3 : ℂ)
  have hH : AnalyticAt ℂ H 0 :=
    (hA.sub (analyticAt_const.mul (opposite_fractional_analytic hr _))).sub
      (analyticAt_const.mul (opposite_fractional_analytic hr _))
  have hr₀ : r ≠ 0 := norm_pos_iff.mp (by rw [levelQuadratic_root_norm hr]; norm_num)
  refine ⟨δ, hδ, H, dslope B 0, dslope C 0, hH, analyticAt_dslope_zero hB,
    analyticAt_dslope_zero hC, ?_⟩
  intro w hw
  have hcoord : 1 - rootCoordinate r w / r = w := by
    unfold rootCoordinate
    field_simp [hr₀]
    ring
  have hy := hexp hw
  change originCube (rootCoordinate r w) = _ at hy
  have hB' : w * dslope B 0 w = B w - B 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope B 0 w
  have hC' : w * dslope C 0 w = C w - C 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope C 0 w
  simp only [Function.comp_apply, singularityRemainder, singularityTerms, hcoord, hy, H]
  linear_combination -(w ^ (1 / 3 : ℂ)) * hB' - (w ^ (2 / 3 : ℂ)) * hC'

theorem singularityRemainder_local_both {r : ℂ} (hr : levelQuadratic r = 0) :
    ∃ L M : ℂ, L ≠ 0 ∧ HasLocalRemainder (singularityRemainder r L M) r ∧
      HasLocalRemainder (singularityRemainder r L M) (star r) := by
  obtain ⟨δ, hδ, A, B, C, hA, hB, hC, hB₀, hm⟩ := originCube_local_expansion hr
  refine ⟨B 0, C 0, hB₀, localRemainder_of_expansion hr hδ hA hB hC hm, ?_⟩
  have h := localRemainder_of_expansion (levelQuadratic_conj_root hr) hδ
    (analyticReflection_analytic_at_zero hA) (analyticReflection_analytic_at_zero hB)
    (analyticReflection_analytic_at_zero hC) (originCube_reflect_expansion hm)
  have he : singularityRemainder (star r) (analyticReflection B 0) (analyticReflection C 0) =
      singularityRemainder r (B 0) (C 0) := by
    ext w
    simp only [analyticReflection, star_zero, singularityRemainder, singularityTerms, star_star]
    ring
  rwa [he] at h


end
end LevelSeven

end

section

open Filter Metric Set
open scoped Topology

namespace LevelSeven

noncomputable section

def rootParameter (r z : ℂ) := 1 - z / r

theorem rootCoordinate_inverse {r : ℂ} (hr : r ≠ 0) (z : ℂ) :
    rootCoordinate r (rootParameter r z) = z := by
  unfold rootCoordinate rootParameter
  field_simp [hr]
  ring

theorem rootParameter_mem_lens {r z : ℂ} {δ : ℝ} (hr : ‖r‖ = 1 / 7)
    (hz : z ∈ ball r (‖r‖ * δ)) (hzin : z ∈ ball 0 (1 / 7)) :
    rootParameter r z ∈ rootLens δ := by
  have hR : 0 < ‖r‖ := by rw [hr]; norm_num
  have hr₀ := norm_pos_iff.mp hR
  change rootParameter r z ∈ ball 0 δ ∩ ball 1 1
  constructor
  · have hq : rootParameter r z = (r - z) / r := by unfold rootParameter; field_simp [hr₀]
    rw [mem_ball, dist_zero_right, hq, norm_div, norm_sub_rev, div_lt_iff₀ hR, mul_comm]
    simpa only [mem_ball, dist_eq_norm] using hz
  · have hq : rootParameter r z - 1 = -(z / r) := by unfold rootParameter; ring
    rw [mem_ball, dist_eq_norm, hq, norm_neg, norm_div, div_lt_iff₀ hR, one_mul, hr]
    simpa only [mem_ball, dist_zero_right] using hzin

private theorem analyticAt_singularityTerms {r z : ℂ} (hr : levelQuadratic r = 0)
    (hz : z ∈ closedBall 0 (1 / 7)) (h₁ : z ≠ r) (h₂ : z ≠ star r) (L M : ℂ) :
    AnalyticAt ℂ (singularityTerms r L M) z := by
  have hR := levelQuadratic_root_norm hr
  have hC : ‖star r‖ = 1 / 7 := by rw [norm_star, hR]
  have ha (s : ℂ) : AnalyticAt ℂ (fun w => (1 - w / r) ^ s) z :=
    (show AnalyticAt ℂ (fun w : ℂ => 1 - w / r) z by fun_prop).cpow analyticAt_const
      (disk_factor_slit hR hz h₁)
  have hb (s : ℂ) : AnalyticAt ℂ (fun w => (1 - w / star r) ^ s) z :=
    (show AnalyticAt ℂ (fun w : ℂ => 1 - w / star r) z by fun_prop).cpow analyticAt_const
      (disk_factor_slit hC hz h₂)
  exact (((analyticAt_const.mul (ha _)).add (analyticAt_const.mul (ha _))).add
    (analyticAt_const.mul (hb _))).add (analyticAt_const.mul (hb _))

theorem analytic_singularityRemainder_on_disk {r : ℂ} (hr : levelQuadratic r = 0) (L M : ℂ) :
    AnalyticOnNhd ℂ (singularityRemainder r L M) (ball 0 (1 / 7)) := by
  intro z hz
  have hR := levelQuadratic_root_norm hr
  have hn : ‖z‖ < 1 / 7 := by simpa only [mem_ball, dist_zero_right] using hz
  have h₁ : z ≠ r := by rintro rfl; rw [hR] at hn; exact (lt_irrefl _) hn
  have h₂ : z ≠ star r := by rintro rfl; rw [norm_star, hR] at hn; exact (lt_irrefl _) hn
  exact ((originSeries_analytic_on_disk z hz).pow 3).sub
    (analyticAt_singularityTerms hr (ball_subset_closedBall hz) h₁ h₂ L M)

theorem singularityRemainder_has_analytic_local_extension {r z : ℂ} (hr : levelQuadratic r = 0)
    (hz : z ∈ sphere 0 (1 / 7)) (hD : levelQuadratic z ≠ 0) (L M : ℂ) :
    ∃ δ > 0, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      EqOn g (singularityRemainder r L M) (ball z δ ∩ ball 0 (1 / 7)) := by
  have h₁ : z ≠ r := fun h => hD (h.symm ▸ hr)
  have h₂ : z ≠ star r := fun h => hD (h.symm ▸ levelQuadratic_conj_root hr)
  obtain ⟨δ, hδ, g, hga, hg⟩ := origin_extends_across_ordinary_point hz hD
  refine ⟨δ, hδ, fun w => g w ^ 3 - singularityTerms r L M w,
    ((hga z (mem_ball_self hδ)).pow 3).sub
      (analyticAt_singularityTerms hr (sphere_subset_closedBall hz) h₁ h₂ L M), ?_⟩
  intro w hw
  simp only [singularityRemainder, originCube, hg hw]

private theorem tendsto_of_continuous_local_model {f g : ℂ → ℂ} {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hg : ContinuousAt g z)
    (he : EqOn g f (ball z δ ∩ ball 0 (1 / 7))) :
    Tendsto f (𝓝[ball 0 (1 / 7)] z) (𝓝 (g z)) := by
  apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
  have hNear : ∀ᶠ w in 𝓝[ball 0 (1 / 7)] z, w ∈ ball z δ :=
    nhdsWithin_le_nhds (ball_mem_nhds z hδ)
  have hmem : ∀ᶠ w in 𝓝[ball 0 (1 / 7)] z, w ∈ ball z δ ∩ ball (0 : ℂ) (1 / 7) :=
    hNear.and self_mem_nhdsWithin
  exact hmem.mono fun _ hw => he hw

/-- A continuous extension and a local model agree on the boundary
wherever the model is continuous and agrees on the interior overlap. -/
theorem continuous_extension_eq_local_model {F G : ℂ → ℂ} {c z : ℂ} {δ : ℝ}
    (hF : ContinuousOn F (closedBall 0 (1 / 7))) (hG : ContinuousAt G z)
    (hEq : EqOn G F (ball c δ ∩ ball 0 (1 / 7)))
    (hz : z ∈ closedBall 0 (1 / 7)) (hnear : z ∈ ball c δ) : F z = G z := by
  have hcl : z ∈ closure (ball (0 : ℂ) (1 / 7)) := by
    rwa [closure_ball _ (by norm_num : (1 / 7 : ℝ) ≠ 0)]
  have : (𝓝[ball (0 : ℂ) (1 / 7)] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  obtain ⟨ε, hε, hsub⟩ := exists_ball_subset_ball hnear
  exact tendsto_nhds_unique ((hF z hz).mono ball_subset_closedBall)
    (tendsto_of_continuous_local_model hε hG (fun w hw => hEq ⟨hsub hw.1, hw.2⟩))

private theorem exists_limit_at_root {f : ℂ → ℂ} {r : ℂ} (hr : ‖r‖ = 1 / 7)
    (h : HasLocalRemainder f r) : ∃ v, Tendsto f (𝓝[ball 0 (1 / 7)] r) (𝓝 v) := by
  obtain ⟨δ, hδ, A, B, C, hA, hB, hC, hEq⟩ := h
  let G (w : ℂ) := A w + w * w ^ (1 / 3 : ℂ) * B w + w * w ^ (2 / 3 : ℂ) * C w
  have hR : 0 < ‖r‖ := by rw [hr]; norm_num
  have hr₀ := norm_pos_iff.mp hR
  have hp₁ : ContinuousAt (fun w : ℂ => w ^ (1 / 3 : ℂ)) 0 :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by norm_num)) (by norm_num)
  have hp₂ : ContinuousAt (fun w : ℂ => w ^ (2 / 3 : ℂ)) 0 :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by norm_num)) (by norm_num)
  have hG : ContinuousAt G 0 := (hA.continuousAt.add
    ((continuousAt_id.mul hp₁).mul hB.continuousAt)).add ((continuousAt_id.mul hp₂).mul hC.continuousAt)
  have hParam : ContinuousAt (rootParameter r) r := by unfold rootParameter; fun_prop
  have hParam₀ : rootParameter r r = 0 := by simp [rootParameter, hr₀]
  refine ⟨G (rootParameter r r), tendsto_of_continuous_local_model (mul_pos hR hδ)
    (hG.comp_of_eq hParam hParam₀) ?_⟩
  intro z hz
  have he := hEq (rootParameter_mem_lens hr hz.1 hz.2)
  change f (rootCoordinate r (rootParameter r z)) = G (rootParameter r z) at he
  simpa only [Function.comp_apply, rootCoordinate_inverse hr₀] using he.symm

/-- The subtracted function extends continuously across the boundary,
while remaining holomorphic on the open disk. -/
theorem singularityRemainder_extends_continuously {r L M : ℂ} (hr : levelQuadratic r = 0)
    (h₁ : HasLocalRemainder (singularityRemainder r L M) r)
    (h₂ : HasLocalRemainder (singularityRemainder r L M) (star r)) :
    ∃ F : ℂ → ℂ, DiffContOnCl ℂ F (ball 0 (1 / 7)) ∧
      EqOn F (singularityRemainder r L M) (ball 0 (1 / 7)) := by
  let D := ball (0 : ℂ) (1 / 7)
  let f := singularityRemainder r L M
  let F := extendFrom D f
  have ha : AnalyticOnNhd ℂ f D := analytic_singularityRemainder_on_disk hr L M
  have hR := levelQuadratic_root_norm hr
  have hlim (z : ℂ) (hz : z ∈ closure D) : ∃ v, Tendsto f (𝓝[D] z) (𝓝 v) := by
    have hz' : z ∈ closedBall 0 (1 / 7) := closure_ball_subset_closedBall hz
    rcases lt_or_eq_of_le (show dist z 0 ≤ 1 / 7 from hz') with hzI | hzS
    · exact ⟨f z, (ha z hzI).continuousAt.continuousWithinAt⟩
    · rcases eq_or_ne (levelQuadratic z) 0 with hD | hD
      · rcases levelQuadratic_roots_eq_or_conj hr hD with h | h
        · exact h ▸ exists_limit_at_root hR h₁
        · exact h ▸ exists_limit_at_root (by rw [norm_star, hR]) h₂
      · obtain ⟨δ, hδ, g, hga, he⟩ := singularityRemainder_has_analytic_local_extension hr hzS hD L M
        exact ⟨g z, tendsto_of_continuous_local_model hδ hga.continuousAt he⟩
  have hF : ContinuousOn F (closure D) := continuousOn_extendFrom Subset.rfl hlim
  have hEq : EqOn F f D := extendFrom_extends fun z hz => (ha z hz).continuousAt.continuousWithinAt
  refine ⟨F, ⟨?_, hF⟩, hEq⟩
  intro z hz
  have hloc : ∀ᶠ w in 𝓝 z, w ∈ D := isOpen_ball.mem_nhds hz
  exact ((ha z hz).congr (hloc.mono fun _ hw => (hEq hw).symm)).differentiableAt.differentiableWithinAt


end
end LevelSeven

end

section

open Filter Metric Set
open scoped Topology

namespace LevelSeven

noncomputable section

def levelCircle := circleMap 0 (1 / 7)

def levelCircleVelocity (t : ℝ) : ℂ := levelCircle t * Complex.I

theorem levelCircle_hasDerivAt (t : ℝ) :
    HasDerivAt levelCircle (levelCircleVelocity t) t := hasDerivAt_circleMap 0 (1 / 7) t

theorem levelCircle_continuous : Continuous levelCircle := continuous_circleMap _ _

private theorem levelCircle_mem_sphere (t : ℝ) :
    levelCircle t ∈ sphere 0 (1 / 7) := circleMap_mem_sphere 0 (by norm_num) t

def circleRootParameter (r : ℂ) : ℝ → ℂ := rootParameter r ∘ levelCircle

def circleRootVelocity (r : ℂ) (t : ℝ) : ℂ := -(levelCircleVelocity t / r)

theorem circleRootParameter_hasDerivAt (r : ℂ) (t : ℝ) :
    HasDerivAt (circleRootParameter r) (circleRootVelocity r t) t := by
  exact (hasDerivAt_const t (1 : ℂ)).fun_sub ((levelCircle_hasDerivAt t).div_const r) |>.congr_deriv
    (by simp [circleRootVelocity])

private theorem circleRootVelocity_continuous (r : ℂ) : Continuous (circleRootVelocity r) :=
  ((levelCircle_continuous.mul continuous_const).div_const _).neg

theorem circleRootParameter_at_root {r : ℂ} (hr : ‖r‖ = 1 / 7) {t : ℝ}
    (ht : levelCircle t = r) : circleRootParameter r t = 0 := by
  have h₀ : r ≠ 0 := norm_pos_iff.mp (by rw [hr]; norm_num)
  simp [circleRootParameter, rootParameter, ht, h₀]

theorem circleRootParameter_slit_of_ne {r : ℂ} (hr : ‖r‖ = 1 / 7) (t : ℝ)
    (ht : circleRootParameter r t ≠ 0) : circleRootParameter r t ∈ Complex.slitPlane := by
  have hc : levelCircle t ≠ r := fun he => ht (circleRootParameter_at_root hr he)
  exact disk_factor_slit hr (sphere_subset_closedBall (levelCircle_mem_sphere t)) hc

def rootRemainderModel (A B C : ℂ → ℂ) (w : ℂ) :=
  A w + fractionalCorrection (1 / 3) B w + fractionalCorrection (2 / 3) C w

def rootRemainderModelDerivative (A B C : ℂ → ℂ) (w : ℂ) :=
  deriv A w + fractionalCorrectionDerivative (1 / 3) B w + fractionalCorrectionDerivative (2 / 3) C w

theorem rootRemainderModel_hasDerivAt {A B C : ℂ → ℂ} {w : ℂ}
    (hA : AnalyticAt ℂ A w) (hB : AnalyticAt ℂ B w) (hC : AnalyticAt ℂ C w)
    (hw : w = 0 ∨ w ∈ Complex.slitPlane) :
    HasDerivAt (rootRemainderModel A B C) (rootRemainderModelDerivative A B C w) w := by
  rcases hw with rfl | hw
  · simpa only [rootRemainderModel, rootRemainderModelDerivative, fractionalCorrectionDerivative_zero (by norm_num : (0 : ℝ) < 1 / 3),
      fractionalCorrectionDerivative_zero (by norm_num : (0 : ℝ) < 2 / 3), add_zero] using!
      ((hA.differentiableAt.hasDerivAt.fun_add
        (fractionalCorrection_hasDerivAt_zero (by norm_num : (0 : ℝ) < 1 / 3) hB.continuousAt)).fun_add
        (fractionalCorrection_hasDerivAt_zero (by norm_num : (0 : ℝ) < 2 / 3) hC.continuousAt))
  · exact ((hA.differentiableAt.hasDerivAt.add
      (fractionalCorrection_hasDerivAt _ hB.differentiableAt hw)).add
      (fractionalCorrection_hasDerivAt _ hC.differentiableAt hw))

theorem rootRemainderModelDerivative_continuousAt_zero {A B C : ℂ → ℂ}
    (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) (hC : AnalyticAt ℂ C 0) :
    ContinuousAt (rootRemainderModelDerivative A B C) 0 :=
  (hA.deriv.continuousAt.add (fractionalCorrectionDerivative_continuousAt_zero (by norm_num) hB)).add
    (fractionalCorrectionDerivative_continuousAt_zero (by norm_num) hC)

/-- The boundary function agrees locally with a holomorphic model
at every ordinary point of the circle. -/
theorem ordinaryBoundary_localModel {r L M : ℂ} (hr : levelQuadratic r = 0)
    {F : ℂ → ℂ} (hF : ContinuousOn F (closedBall 0 (1 / 7)))
    (hEq : EqOn F (singularityRemainder r L M) (ball 0 (1 / 7))) {t : ℝ}
    (ht : levelQuadratic (levelCircle t) ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (levelCircle t) ∧
      (F ∘ levelCircle) =ᶠ[𝓝 t] (G ∘ levelCircle) := by
  obtain ⟨δ, hδ, G, hG, he⟩ :=
    singularityRemainder_has_analytic_local_extension hr (levelCircle_mem_sphere t) ht L M
  have hNear : ∀ᶠ z in 𝓝 (levelCircle t), z ∈ ball (levelCircle t) δ := ball_mem_nhds _ hδ
  have hc : ContinuousAt levelCircle t := levelCircle_continuous.continuousAt
  refine ⟨G, hG, ?_⟩
  filter_upwards [hc.eventually hNear, hc.eventually hG.eventually_analyticAt] with w hw hwG
  exact continuous_extension_eq_local_model hF hwG.continuousAt
    (fun _ hz => (he hz).trans (hEq hz.2).symm) (sphere_subset_closedBall (levelCircle_mem_sphere w)) hw

/-- At a root the boundary restriction has the same local fractional
model as the function on the interior, now in the circular parameter. -/
theorem rootBoundary_localModel {f F : ℂ → ℂ} {r : ℂ} (hr : ‖r‖ = 1 / 7)
    (hF : ContinuousOn F (closedBall 0 (1 / 7))) (hEq : EqOn F f (ball 0 (1 / 7)))
    (hrModel : HasLocalRemainder f r) {t : ℝ} (ht : levelCircle t = r) :
    ∃ A B C : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧ AnalyticAt ℂ C 0 ∧
      (F ∘ levelCircle) =ᶠ[𝓝 t] (rootRemainderModel A B C ∘ circleRootParameter r) := by
  obtain ⟨δ, hδ, A, B, C, hA, hB, hC, he⟩ := hrModel
  let G := rootRemainderModel A B C ∘ rootParameter r
  have hR : 0 < ‖r‖ := by rw [hr]; norm_num
  have h₀ := norm_pos_iff.mp hR
  have hG : EqOn G F (ball r (‖r‖ * δ) ∩ ball 0 (1 / 7)) := by
    intro z hz
    have hy : f (rootCoordinate r (rootParameter r z)) = G z := by
      simpa only [G, Function.comp_apply, rootRemainderModel, fractionalCorrection, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat] using he (rootParameter_mem_lens hr hz.1 hz.2)
    rw [rootCoordinate_inverse h₀] at hy
    exact hy.symm.trans (hEq hz.2).symm
  have hne : ∀ᶠ z in 𝓝 (levelCircle t), z ∈ ball r (‖r‖ * δ) := by
    rw [ht]
    exact ball_mem_nhds _ (mul_pos hR hδ)
  have hq : Tendsto (circleRootParameter r) (𝓝 t) (𝓝 0) := by
    simpa only [circleRootParameter_at_root hr ht] using
      (circleRootParameter_hasDerivAt r t).continuousAt.tendsto
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  filter_upwards [levelCircle_continuous.continuousAt.eventually hne, hq.eventually hA.eventually_analyticAt,
    hq.eventually hB.eventually_analyticAt, hq.eventually hC.eventually_analyticAt] with w hw hwA hwB hwC
  have hwq : circleRootParameter r w = 0 ∨ circleRootParameter r w ∈ Complex.slitPlane :=
    (eq_or_ne _ 0).imp_right (circleRootParameter_slit_of_ne hr w)
  have hMc : ContinuousAt (rootRemainderModel A B C) (rootParameter r (levelCircle w)) :=
    (rootRemainderModel_hasDerivAt hwA hwB hwC hwq).continuousAt
  have hGc : ContinuousAt G (levelCircle w) := hMc.comp
    (show ContinuousAt (rootParameter r) (levelCircle w) by unfold rootParameter; fun_prop)
  exact continuous_extension_eq_local_model hF hGc hG (sphere_subset_closedBall (levelCircle_mem_sphere w)) hw

theorem rootBoundary_firstDerivative_formula {F : ℂ → ℂ} {r : ℂ} (hr : ‖r‖ = 1 / 7)
    {t : ℝ} (ht : levelCircle t = r) {A B C : ℂ → ℂ}
    (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) (hC : AnalyticAt ℂ C 0)
    (he : (F ∘ levelCircle) =ᶠ[𝓝 t] (rootRemainderModel A B C ∘ circleRootParameter r)) :
    ∀ᶠ w in 𝓝 t, HasDerivAt (F ∘ levelCircle)
      (circleRootVelocity r w * rootRemainderModelDerivative A B C (circleRootParameter r w)) w := by
  have hq := (circleRootParameter_hasDerivAt r t).continuousAt
  have hq₀ : Tendsto (circleRootParameter r) (𝓝 t) (𝓝 0) := by
    simpa only [circleRootParameter_at_root hr ht] using hq.tendsto
  filter_upwards [he.eventuallyEq_nhds, hq₀.eventually hA.eventually_analyticAt,
    hq₀.eventually hB.eventually_analyticAt, hq₀.eventually hC.eventually_analyticAt] with w hw hwA hwB hwC
  have hwq : circleRootParameter r w = 0 ∨ circleRootParameter r w ∈ Complex.slitPlane :=
    (eq_or_ne _ 0).imp_right (circleRootParameter_slit_of_ne hr w)
  have h := (rootRemainderModel_hasDerivAt hwA hwB hwC hwq).scomp w (circleRootParameter_hasDerivAt r w)
  simpa only [smul_eq_mul] using h.congr_of_eventuallyEq hw

private theorem rootBoundary_firstDerivative {f F : ℂ → ℂ} {r : ℂ} (hr : ‖r‖ = 1 / 7)
    (hF : ContinuousOn F (closedBall 0 (1 / 7))) (hEq : EqOn F f (ball 0 (1 / 7)))
    (hrModel : HasLocalRemainder f r) {t : ℝ} (ht : levelCircle t = r) :
    ∃ g : ℝ → ℂ, ContinuousAt g t ∧ ∀ᶠ w in 𝓝 t, HasDerivAt (F ∘ levelCircle) (g w) w := by
  obtain ⟨A, B, C, hA, hB, hC, he⟩ := rootBoundary_localModel hr hF hEq hrModel ht
  have hq := (circleRootParameter_hasDerivAt r t).continuousAt
  refine ⟨fun w => circleRootVelocity r w * rootRemainderModelDerivative A B C (circleRootParameter r w),
    (circleRootVelocity_continuous r).continuousAt.mul
      ((rootRemainderModelDerivative_continuousAt_zero hA hB hC).comp_of_eq hq (circleRootParameter_at_root hr ht)),
    rootBoundary_firstDerivative_formula hr ht hA hB hC he⟩

theorem singularityRemainder_boundary_firstDerivative {r L M : ℂ} (hr : levelQuadratic r = 0)
    {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (ball 0 (1 / 7)))
    (hEq : EqOn F (singularityRemainder r L M) (ball 0 (1 / 7)))
    (hm₁ : HasLocalRemainder (singularityRemainder r L M) r)
    (hm₂ : HasLocalRemainder (singularityRemainder r L M) (star r)) :
    Differentiable ℝ (F ∘ levelCircle) ∧ Continuous (deriv (F ∘ levelCircle)) ∧
      Function.Periodic (deriv (F ∘ levelCircle)) (2 * Real.pi) := by
  have hR := levelQuadratic_root_norm hr
  have hlocal (t : ℝ) : ∃ g : ℝ → ℂ, ContinuousAt g t ∧
      ∀ᶠ w in 𝓝 t, HasDerivAt (F ∘ levelCircle) (g w) w := by
    rcases eq_or_ne (levelQuadratic (levelCircle t)) 0 with h | h
    · rcases levelQuadratic_roots_eq_or_conj hr h with h | h
      · exact rootBoundary_firstDerivative hR hF.continuousOn_ball hEq hm₁ h
      · exact rootBoundary_firstDerivative (by rw [norm_star, hR]) hF.continuousOn_ball hEq hm₂ h
    · obtain ⟨G, hG, he⟩ := ordinaryBoundary_localModel hr hF.continuousOn_ball hEq h
      let g (w : ℝ) := levelCircleVelocity w * deriv G (levelCircle w)
      have hc : ContinuousAt levelCircle t := levelCircle_continuous.continuousAt
      refine ⟨g, (levelCircle_continuous.mul continuous_const).continuousAt.mul
        (hG.deriv.continuousAt.comp hc), ?_⟩
      filter_upwards [he.eventuallyEq_nhds, hc.eventually hG.eventually_analyticAt] with w hw hwG
      have hd := hwG.differentiableAt.hasDerivAt.scomp w (levelCircle_hasDerivAt w)
      simpa only [smul_eq_mul] using hd.congr_of_eventuallyEq hw
  refine ⟨?_, continuous_iff_continuousAt.mpr (fun t => ?_), ?_⟩
  · intro t
    obtain ⟨g, _, h⟩ := hlocal t
    exact h.self_of_nhds.differentiableAt
  · obtain ⟨g, hg, he⟩ := hlocal t
    exact hg.congr (he.mono fun w hw => hw.deriv.symm)
  · intro t
    have hshift : (fun w => (F ∘ levelCircle) (w + 2 * Real.pi)) = F ∘ levelCircle :=
      funext fun w => congrArg F (periodic_circleMap 0 (1 / 7) w)
    rw [← deriv_comp_add_const, hshift]


end
end LevelSeven

end

section

open Filter Metric Set MeasureTheory intervalIntegral
open scoped Interval Topology

namespace LevelSeven

private theorem intervalIntegrable_abs_rpow_symm {a ε : ℝ} (ha : -1 < a) (hε : 0 < ε) :
    IntervalIntegrable (fun x : ℝ => |x| ^ a) volume (-ε) ε := by
  have hpos : IntervalIntegrable (fun x : ℝ => x ^ a) volume 0 ε := intervalIntegrable_rpow' ha
  have hneg : IntervalIntegrable (fun x : ℝ => (-x) ^ a) volume (-ε) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := fun x : ℝ => x ^ a) (a := 0) (b := ε)).mp hpos
    simpa only [neg_zero] using h.symm
  apply IntervalIntegrable.trans (b := 0)
  · apply hneg.congr
    intro x hx
    rw [uIoc_of_le (neg_nonpos.mpr hε.le)] at hx
    simp [abs_of_nonpos hx.2]
  · apply hpos.congr
    intro x hx
    rw [uIoc_of_le hε.le] at hx
    simp [abs_of_nonneg hx.1.le]

/-- Local domination by an integrable power at each point of a
closed interval gives interval integrability. -/
theorem intervalIntegrable_of_local_abs_rpow_bound {g : ℝ → ℂ} (hg : Measurable g)
    {a b p : ℝ} (hab : a ≤ b) (hp : -1 < p)
    (hbound : ∀ t ∈ Icc a b, ∃ K : ℝ, ∀ᶠ x in 𝓝 t,
      x ≠ t → ‖g x‖ ≤ K * |x - t| ^ p) :
    IntervalIntegrable g volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  refine LocallyIntegrableOn.integrableOn_isCompact ?_ isCompact_Icc
  intro t ht
  obtain ⟨K, hK⟩ := hbound t ht
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.mp hK
  have hmajor : IntervalIntegrable (fun x : ℝ => K * |x - t| ^ p) volume (t - ε) (t + ε) := by
    have h := ((intervalIntegrable_abs_rpow_symm hp hε).const_mul K).comp_sub_right t
    simpa only [add_comm (-ε) t, ← sub_eq_add_neg, add_comm ε t] using h
  have htε : t - ε ≤ t + ε := by linarith
  have hsub : ball t ε ⊆ Icc (t - ε) (t + ε) := by
    intro x hx
    rw [Real.ball_eq_Ioo] at hx
    exact Ioo_subset_Icc_self hx
  have hmajOn := ((intervalIntegrable_iff_integrableOn_Icc_of_le htε).mp hmajor).mono_set hsub
  refine ⟨ball t ε, nhdsWithin_le_nhds (ball_mem_nhds t hε), ?_⟩
  apply hmajOn.mono' hg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball, (volume.restrict (ball t ε)).ae_ne t] with x hx hx'
  exact hεK hx hx'


end LevelSeven

end

section

open Complex Filter Metric Set MeasureTheory
open scoped Topology

namespace LevelSeven

noncomputable section

private def circleRootAcceleration (r : ℂ) (t : ℝ) : ℂ :=
  -(levelCircleVelocity t * I / r)

private theorem circleRootVelocity_hasDerivAt (r : ℂ) (t : ℝ) :
    HasDerivAt (circleRootVelocity r) (circleRootAcceleration r t) t :=
  (((levelCircle_hasDerivAt t).mul_const I).div_const r).neg

private theorem circleRootVelocity_norm {r : ℂ} (hr : ‖r‖ = 1 / 7) (t : ℝ) :
    ‖circleRootVelocity r t‖ = 1 := by
  simp [circleRootVelocity, levelCircleVelocity, levelCircle, hr]

private theorem circleRootAcceleration_norm {r : ℂ} (hr : ‖r‖ = 1 / 7) (t : ℝ) :
    ‖circleRootAcceleration r t‖ = 1 := by
  simp [circleRootAcceleration, levelCircleVelocity, levelCircle, hr]

private theorem circleRootParameter_angle {r : ℂ} {t : ℝ} (ht : levelCircle t = r) (w : ℝ) :
    circleRootParameter r w = 1 - exp (((w - t : ℝ) : ℂ) * I) := by
  have he : exp ((w : ℂ) * I) = exp (((w - t : ℝ) : ℂ) * I) * exp ((t : ℂ) * I) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  simp only [circleRootParameter, Function.comp_apply, rootParameter, ← ht, levelCircle, circleMap_zero, he]
  have h₀ : (1 / 7 : ℂ) ≠ 0 := by norm_num
  have h₁ := exp_ne_zero ((t : ℂ) * I)
  push_cast
  field_simp [h₀, h₁]

private def rootRemainderModelSecondDerivative (A B C : ℂ → ℂ) (w : ℂ) :=
  deriv (deriv A) w + fractionalCorrectionSecondDerivative (1 / 3) B w +
    fractionalCorrectionSecondDerivative (2 / 3) C w

private theorem rootRemainderModelDerivative_hasDerivAt {A B C : ℂ → ℂ} {w : ℂ}
    (hA : AnalyticAt ℂ A w) (hB : AnalyticAt ℂ B w) (hC : AnalyticAt ℂ C w)
    (hw : w ∈ slitPlane) :
    HasDerivAt (rootRemainderModelDerivative A B C) (rootRemainderModelSecondDerivative A B C w) w :=
  ((hA.deriv.differentiableAt.hasDerivAt.fun_add
    (fractionalCorrectionDerivative_hasDerivAt _ hB hw)).fun_add
    (fractionalCorrectionDerivative_hasDerivAt _ hC hw))

private theorem rootRemainderModelSecondDerivative_bound {A B C : ℂ → ℂ}
    (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) (hC : AnalyticAt ℂ C 0) :
    ∃ K > 0, ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ slitPlane →
      ‖rootRemainderModelSecondDerivative A B C w‖ ≤ K * ‖w‖ ^ (-2 / 3 : ℝ) := by
  obtain ⟨D, hD, hb⟩ := fractionalCorrectionSecondDerivative_eventually_le
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1) hB
  obtain ⟨E, hE, hc⟩ := fractionalCorrectionSecondDerivative_eventually_le
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1) hC
  let d := ‖deriv (deriv A) 0‖ + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hda : ‖deriv (deriv A) 0‖ < d := by dsimp [d]; linarith
  have ha : ∀ᶠ w in 𝓝 (0 : ℂ), ‖deriv (deriv A) w‖ < d :=
    hA.deriv.deriv.continuousAt.norm.eventually_lt continuousAt_const hda
  have hu : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball 0 1 := ball_mem_nhds _ zero_lt_one
  refine ⟨d + D + E, by positivity, ?_⟩
  filter_upwards [ha, hb, hc, hu] with w hwA hwB hwC hwu hw
  have hn : ‖w‖ ≤ 1 := (show ‖w‖ < 1 by simpa only [mem_ball, dist_zero_right] using hwu).le
  have hn₀ := norm_pos_iff.mpr (slitPlane_ne_zero hw)
  have hpow₁ : 1 ≤ ‖w‖ ^ (-2 / 3 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hn₀ hn (by norm_num)
  have hpow₂ : ‖w‖ ^ ((2 / 3 : ℝ) - 1) ≤ ‖w‖ ^ (-2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hn₀ hn (by norm_num)
  have heq : (1 / 3 : ℝ) - 1 = -2 / 3 := by norm_num
  unfold rootRemainderModelSecondDerivative
  calc
    ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ d * ‖w‖ ^ (-2 / 3 : ℝ) + D * ‖w‖ ^ (-2 / 3 : ℝ) + E * ‖w‖ ^ (-2 / 3 : ℝ) :=
      add_le_add (add_le_add (hwA.le.trans (le_mul_of_one_le_right hd.le hpow₁))
        (heq ▸ hwB hw)) ((hwC hw).trans (mul_le_mul_of_nonneg_left hpow₂ hE.le))
    _ = _ := by simp only [d, add_mul]

private theorem rootBoundary_local_second_bound {f F : ℂ → ℂ} {r : ℂ} (hr : ‖r‖ = 1 / 7)
    (hF : ContinuousOn F (closedBall 0 (1 / 7))) (hEq : EqOn F f (ball 0 (1 / 7)))
    (hrModel : HasLocalRemainder f r) {t : ℝ} (ht : levelCircle t = r) :
    ∃ K : ℝ, ∀ᶠ w in 𝓝 t, w ≠ t →
      HasDerivAt (deriv (F ∘ levelCircle)) (deriv (deriv (F ∘ levelCircle)) w) w ∧
      ‖deriv (deriv (F ∘ levelCircle)) w‖ ≤ K * |w - t| ^ (-2 / 3 : ℝ) := by
  obtain ⟨A, B, C, hA, hB, hC, he⟩ := rootBoundary_localModel hr hF hEq hrModel ht
  let q := circleRootParameter r
  let G₁ := rootRemainderModelDerivative A B C
  let G₂ := rootRemainderModelSecondDerivative A B C
  have hD₁ : (deriv (F ∘ levelCircle)) =ᶠ[𝓝 t] (fun w => circleRootVelocity r w * G₁ (q w)) :=
    (rootBoundary_firstDerivative_formula hr ht hA hB hC he).mono fun _ hw => hw.deriv
  have hq₀ : Tendsto q (𝓝 t) (𝓝 0) := by
    simpa only [q, circleRootParameter_at_root hr ht] using (circleRootParameter_hasDerivAt r t).continuousAt.tendsto
  let d := ‖G₁ 0‖ + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hn : ∀ᶠ w in 𝓝 (0 : ℂ), ‖G₁ w‖ < d :=
    (rootRemainderModelDerivative_continuousAt_zero hA hB hC).norm.eventually_lt continuousAt_const
      (by dsimp [d]; linarith)
  obtain ⟨K, hK, hG₂⟩ := rootRemainderModelSecondDerivative_bound hA hB hC
  have hnear : ∀ᶠ w in 𝓝 t, w ∈ ball t (1 / 2) := ball_mem_nhds _ (by norm_num)
  have hunit : ∀ᶠ w in 𝓝 t, q w ∈ ball 0 1 :=
    hq₀.eventually (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball 0 1 from ball_mem_nhds _ zero_lt_one)
  refine ⟨(d + K) / (2 : ℝ) ^ (-2 / 3 : ℝ), ?_⟩
  filter_upwards [hD₁.eventuallyEq_nhds, hq₀.eventually hA.eventually_analyticAt,
    hq₀.eventually hB.eventually_analyticAt, hq₀.eventually hC.eventually_analyticAt,
    hq₀.eventually hn, hq₀.eventually hG₂, hnear, hunit] with w hDw hwA hwB hwC hGw hG₂w hwNear hwUnit hw
  have hhalf : |w - t| ≤ 1 / 2 := (show |w - t| < 1 / 2 by simpa only [mem_ball, Real.dist_eq] using hwNear).le
  have hlow : |w - t| / 2 ≤ ‖q w‖ := by
    simpa only [q, circleRootParameter_angle ht w] using half_abs_le_norm_one_sub_exp_I hhalf
  have hnq : 0 < ‖q w‖ := (half_pos (abs_pos.mpr (sub_ne_zero.mpr hw))).trans_le hlow
  have hslit : q w ∈ slitPlane := circleRootParameter_slit_of_ne hr w (norm_pos_iff.mp hnq)
  have hDerG := (rootRemainderModelDerivative_hasDerivAt hwA hwB hwC hslit).scomp w
    (circleRootParameter_hasDerivAt r w)
  have hDer := ((circleRootVelocity_hasDerivAt r w).fun_mul hDerG).congr_of_eventuallyEq hDw
  refine ⟨hDer.deriv ▸ hDer, ?_⟩
  have hu : ‖q w‖ ≤ 1 := (show ‖q w‖ < 1 by simpa only [mem_ball, dist_zero_right] using hwUnit).le
  have hscale : 1 ≤ ‖q w‖ ^ (-2 / 3 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hnq hu (by norm_num)
  have hwPow : ‖q w‖ ^ (-2 / 3 : ℝ) ≤ (|w - t| / 2) ^ (-2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (half_pos (abs_pos.mpr (sub_ne_zero.mpr hw))) hlow (by norm_num)
  rw [hDer.deriv]
  calc
    ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ = ‖G₁ (q w)‖ + ‖G₂ (q w)‖ := by
      simp only [Function.comp_apply, smul_eq_mul, norm_mul, circleRootVelocity_norm hr, circleRootAcceleration_norm hr,
        one_mul, q, G₁, G₂]
    _ ≤ (d + K) * ‖q w‖ ^ (-2 / 3 : ℝ) := by
      rw [add_mul]
      exact add_le_add (hGw.le.trans (le_mul_of_one_le_right hd.le hscale)) (hG₂w hslit)
    _ ≤ (d + K) * (|w - t| / 2) ^ (-2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hwPow (by positivity)
    _ = _ := by rw [Real.div_rpow (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]; ring

theorem ordinaryBoundary_analyticAt {r L M : ℂ} (hr : levelQuadratic r = 0)
    {F : ℂ → ℂ} (hF : ContinuousOn F (closedBall 0 (1 / 7)))
    (hEq : EqOn F (singularityRemainder r L M) (ball 0 (1 / 7))) {t : ℝ}
    (ht : levelQuadratic (levelCircle t) ≠ 0) :
    AnalyticAt ℝ (F ∘ levelCircle) t := by
  obtain ⟨G, hG, hloc⟩ := ordinaryBoundary_localModel hr hF hEq ht
  have hγ : AnalyticAt ℝ levelCircle t := (analyticOnNhd_circleMap 0 (1 / 7)) t (mem_univ _)
  have hG' : AnalyticAt ℝ G (levelCircle t) := hG.restrictScalars
  exact (hG'.comp hγ).congr hloc.symm

theorem singularityRemainder_boundary_second_integrable {r L M : ℂ} (hr : levelQuadratic r = 0)
    {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (ball 0 (1 / 7)))
    (hEq : EqOn F (singularityRemainder r L M) (ball 0 (1 / 7)))
    (hm₁ : HasLocalRemainder (singularityRemainder r L M) r)
    (hm₂ : HasLocalRemainder (singularityRemainder r L M) (star r)) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (deriv (deriv (F ∘ levelCircle))) volume a b := by
  apply intervalIntegrable_of_local_abs_rpow_bound (measurable_deriv _) hab
    (show (-1 : ℝ) < -2 / 3 by norm_num)
  intro t _
  have hR := levelQuadratic_root_norm hr
  rcases eq_or_ne (levelQuadratic (levelCircle t)) 0 with h | h
  · rcases levelQuadratic_roots_eq_or_conj hr h with h | h
    · obtain ⟨K, hK⟩ := rootBoundary_local_second_bound hR hF.continuousOn_ball hEq hm₁ h
      exact ⟨K, hK.mono fun _ hw hne => (hw hne).2⟩
    · obtain ⟨K, hK⟩ := rootBoundary_local_second_bound (by rw [norm_star, hR])
        hF.continuousOn_ball hEq hm₂ h
      exact ⟨K, hK.mono fun _ hw hne => (hw hne).2⟩
  · have ha := ordinaryBoundary_analyticAt hr hF.continuousOn_ball hEq h
    have h₀ : ContDiffAt ℝ 2 (F ∘ levelCircle) t := ha.contDiffAt
    have h₁ : ContDiffAt ℝ 1 (deriv (F ∘ levelCircle)) t := h₀.derivWithin (by norm_num)
    have h₂ : ContDiffAt ℝ 0 (deriv (deriv (F ∘ levelCircle))) t := h₁.derivWithin (by norm_num)
    let K := ‖deriv (deriv (F ∘ levelCircle)) t‖ + 1
    have hK : 0 < K := by dsimp [K]; positivity
    have hnorm : ∀ᶠ w in 𝓝 t, ‖deriv (deriv (F ∘ levelCircle)) w‖ < K :=
      h₂.continuousAt.norm.eventually_lt continuousAt_const (by dsimp [K]; linarith)
    have hnear : ∀ᶠ w in 𝓝 t, w ∈ ball t 1 := ball_mem_nhds _ zero_lt_one
    refine ⟨K, ?_⟩
    filter_upwards [hnorm, hnear] with w hw hwNear hne
    have hsmall : |w - t| ≤ 1 := (show |w - t| < 1 by simpa only [mem_ball, Real.dist_eq] using hwNear).le
    have hp : 1 ≤ |w - t| ^ (-2 / 3 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr hne)) hsmall (by norm_num)
    exact hw.le.trans (le_mul_of_one_le_right hK.le hp)


end
end LevelSeven

end

section

open Complex Filter Metric Set
open scoped Topology

namespace LevelSeven

private theorem root_lies_at_interior_angle {z : ℂ} (hz : levelQuadratic z = 0) :
    ∃ t ∈ Ioo 0 (2 * Real.pi), levelCircle t = z := by
  have hn := levelQuadratic_root_norm hz
  have hmem : z ∈ levelCircle '' Ioc 0 (2 * Real.pi) := by
    unfold levelCircle
    rw [image_circleMap_Ioc, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 7)]
    simpa only [mem_sphere, dist_zero_right] using hn
  obtain ⟨t, ht, he⟩ := hmem
  refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, he⟩
  intro h
  have hend : levelCircle (2 * Real.pi) = (1 / 7 : ℂ) := by
    simp [levelCircle, circleMap, Complex.exp_two_pi_mul_I]
  rw [h, hend] at he
  norm_num [← he, levelQuadratic] at hz

private theorem levelCircle_two_cuts {r : ℂ} (hr : levelQuadratic r = 0) :
    ∃ c d : ℝ, 0 < c ∧ c < d ∧ d < 2 * Real.pi ∧
      ∀ t ∈ Ioo 0 (2 * Real.pi), t ≠ c → t ≠ d → levelQuadratic (levelCircle t) ≠ 0 := by
  obtain ⟨a, ha, h₁⟩ := root_lies_at_interior_angle hr
  obtain ⟨b, hb, h₂⟩ := root_lies_at_interior_angle (levelQuadratic_conj_root hr)
  have hne : a ≠ b := by
    intro h
    exact levelQuadratic_root_ne_conj hr (h₁.symm.trans (h ▸ h₂))
  have hInj : (Ioo 0 (2 * Real.pi)).InjOn levelCircle := by
    intro t ht u hu h
    apply eq_of_circleMap_eq (by norm_num : (1 / 7 : ℝ) ≠ 0) _ h
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
  have away : ∀ t ∈ Ioo 0 (2 * Real.pi), t ≠ a → t ≠ b → levelQuadratic (levelCircle t) ≠ 0 := by
    intro t ht hta htb hh
    rcases levelQuadratic_roots_eq_or_conj hr hh with h | h
    · exact hta (hInj ht ha (h.trans h₁.symm))
    · exact htb (hInj ht hb (h.trans h₂.symm))
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a, b, ha.1, h, hb.2, away⟩
  · exact ⟨b, a, hb.1, h, ha.2, fun t ht htb hta => away t ht hta htb⟩

/-- The continuous boundary extension of the subtracted function has
Taylor coefficients that are negligible in the A279613 normalization. -/
theorem singularityRemainder_negligible {r L M : ℂ} (hr : levelQuadratic r = 0)
    {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (ball 0 (1 / 7)))
    (hEq : EqOn F (singularityRemainder r L M) (ball 0 (1 / 7)))
    (hm₁ : HasLocalRemainder (singularityRemainder r L M) r)
    (hm₂ : HasLocalRemainder (singularityRemainder r L M) (star r)) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ (4 / 3 : ℝ)) •
      ((1 / 7 : ℂ) ^ n * (iteratedDeriv n F 0 / (n.factorial : ℂ)))) atTop (𝓝 0) := by
  obtain ⟨c, d, hc, hcd, hd, hone⟩ := levelCircle_two_cuts hr
  obtain ⟨hderiv, hcontinuous, hperiodic⟩ := singularityRemainder_boundary_firstDerivative hr hF hEq hm₁ hm₂
  have hIntegrable := singularityRemainder_boundary_second_integrable hr hF hEq hm₁ hm₂ Real.two_pi_pos.le
  have hcont : ContinuousOn (F ∘ levelCircle) (Icc 0 (2 * Real.pi)) :=
    hF.continuousOn_ball.comp (continuous_circleMap 0 (1 / 7)).continuousOn
      (fun t _ => circleMap_mem_closedBall 0 (by norm_num) t)
  have hper : deriv (F ∘ levelCircle) (2 * Real.pi) = deriv (F ∘ levelCircle) 0 := by
    simpa only [zero_add] using hperiodic 0
  have hsecond (t : ℝ) (ht : t ∈ Ioo 0 (2 * Real.pi)) (htc : t ≠ c) (htd : t ≠ d) :
      HasDerivAt (deriv (F ∘ levelCircle)) (deriv (deriv (F ∘ levelCircle)) t) t := by
    have hA := ordinaryBoundary_analyticAt hr hF.continuousOn_ball hEq (hone t ht htc htd)
    have hC₂ : ContDiffAt ℝ 2 (F ∘ levelCircle) t := hA.contDiffAt
    have hC₁ : ContDiffAt ℝ 1 (deriv (F ∘ levelCircle)) t := hC₂.derivWithin (by norm_num)
    exact hC₁.differentiableAt_one.hasDerivAt
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    (tendsto_normalized_boundary_remainder (by norm_num : (0 : ℝ) < 1 / 7) hF hc hcd hd
      hcont hcontinuous.continuousOn (fun t _ _ _ => (hderiv t).hasDerivAt)
      hsecond hIntegrable hper)


end LevelSeven

end

section

open Filter Metric PowerSeries Set
open scoped Topology PowerSeries

namespace LevelSeven

open OMA.S_oeis_a279613 (u7)

private noncomputable def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

private theorem root_power_analytic_zero (r s : ℂ) :
    AnalyticAt ℂ (fun z => (1 - z / r) ^ s) 0 := by
  have h : AnalyticAt ℂ (fun z : ℂ => 1 - z / r) 0 := by fun_prop
  exact h.cpow analyticAt_const (by simp)

private theorem taylorCoeff_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoeff (f + g) n = taylorCoeff f n + taylorCoeff g n := by
  simpa only [map_add, coeff_analyticTaylor, taylorCoeff] using
    congrArg (PowerSeries.coeff n) (analyticTaylor_add hf hg)

private theorem taylorCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff (fun z => c * f z) n = c * taylorCoeff f n := by
  simpa only [PowerSeries.coeff_C_mul, coeff_analyticTaylor, taylorCoeff] using
    congrArg (PowerSeries.coeff n) (analyticTaylor_const_mul c f)

private theorem taylorCoeff_subtracted_terms (r L M : ℂ) (n : ℕ) :
    taylorCoeff (singularityTerms r L M) n =
      L * ((signedBinomial (1 / 3) n : ℂ) * r⁻¹ ^ n) +
        M * ((signedBinomial (2 / 3) n : ℂ) * r⁻¹ ^ n) +
        star L * ((signedBinomial (1 / 3) n : ℂ) * (star r)⁻¹ ^ n) +
        star M * ((signedBinomial (2 / 3) n : ℂ) * (star r)⁻¹ ^ n) := by
  have h₁ : AnalyticAt ℂ (fun z => L * (1 - z / r) ^ (1 / 3 : ℂ)) 0 := by
    exact analyticAt_const.mul (root_power_analytic_zero r _)
  have h₂ : AnalyticAt ℂ (fun z => M * (1 - z / r) ^ (2 / 3 : ℂ)) 0 := by
    exact analyticAt_const.mul (root_power_analytic_zero r _)
  have h₃ : AnalyticAt ℂ (fun z => star L * (1 - z / star r) ^ (1 / 3 : ℂ)) 0 := by
    exact analyticAt_const.mul (root_power_analytic_zero (star r) _)
  have h₄ : AnalyticAt ℂ (fun z => star M * (1 - z / star r) ^ (2 / 3 : ℂ)) 0 := by
    exact analyticAt_const.mul (root_power_analytic_zero (star r) _)
  change taylorCoeff (((fun z => L * (1 - z / r) ^ (1 / 3 : ℂ)) +
    (fun z => M * (1 - z / r) ^ (2 / 3 : ℂ))) +
    (fun z => star L * (1 - z / star r) ^ (1 / 3 : ℂ)) +
    (fun z => star M * (1 - z / star r) ^ (2 / 3 : ℂ))) n = _
  rw [taylorCoeff_add ((h₁.add h₂).add h₃) h₄, taylorCoeff_add (h₁.add h₂) h₃,
    taylorCoeff_add h₁ h₂]
  simp only [taylorCoeff_const_mul]
  have he₁ : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have he₂ : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat]
  simp only [taylorCoeff, he₁, he₂, fractional_power_taylor_coefficient]

private theorem generating_eq_remainder_plus_terms {F : ℂ → ℂ} {r L M : ℂ}
    (hr : levelQuadratic r = 0) (hF : DiffContOnCl ℂ F (ball 0 (1 / 7)))
    (hEq : EqOn F (singularityRemainder r L M) (ball 0 (1 / 7))) (n : ℕ) :
    (u7 n : ℂ) = taylorCoeff F n +
      (L * ((signedBinomial (1 / 3) n : ℂ) * r⁻¹ ^ n) +
        M * ((signedBinomial (2 / 3) n : ℂ) * r⁻¹ ^ n) +
        star L * ((signedBinomial (1 / 3) n : ℂ) * (star r)⁻¹ ^ n) +
        star M * ((signedBinomial (2 / 3) n : ℂ) * (star r)⁻¹ ^ n)) := by
  have hz : (0 : ℂ) ∈ ball 0 (1 / 7) := mem_ball_self (by norm_num)
  have hf : AnalyticAt ℂ F 0 := hF.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)
  have hY : AnalyticAt ℂ originCube 0 := analytic_originSeries.pow 3
  have hrem : AnalyticAt ℂ (singularityRemainder r L M) 0 :=
    analytic_singularityRemainder_on_disk hr L M 0 hz
  have hT : AnalyticAt ℂ (singularityTerms r L M) 0 := by
    convert hY.sub hrem using 1
    ext z
    simp [singularityRemainder]
  have hNear : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball 0 (1 / 7) := ball_mem_nhds _ (by norm_num)
  have hsum : (F + singularityTerms r L M) =ᶠ[𝓝 0] originCube := hNear.mono fun z hz' => by
    simp [hEq hz', singularityRemainder]
  have he : taylorCoeff (F + singularityTerms r L M) n = taylorCoeff originCube n := by
    simp only [taylorCoeff, hsum.iteratedDeriv_eq n]
  have hy : taylorCoeff originCube n = (u7 n : ℂ) := by
    simpa only [taylorCoeff, originCube, coeff_analyticTaylor, PowerSeries.coeff_map, generating,
      PowerSeries.coeff_mk] using! congrArg (PowerSeries.coeff n) origin_cube_taylor
  rwa [taylorCoeff_add hf hT, taylorCoeff_subtracted_terms, hy, eq_comm] at he

private theorem oscillatory_error_zero {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0))
    {q : ℂ} (hq : ‖q‖ = 1) (C : ℂ) :
    Tendsto (fun n => (p n : ℂ) * (C * q ^ n + star (C * q ^ n))) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun n => ‖p n‖ * (‖C‖ + ‖C‖))
  · intro n
    rw [norm_mul, Complex.norm_real]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [norm_star, norm_mul, norm_pow, hq, one_pow, mul_one] using
      norm_add_le (C * q ^ n) (star (C * q ^ n))
  · simpa only [norm_zero, zero_mul] using hp.norm.mul_const (‖C‖ + ‖C‖)

theorem levelSeven_asymptotic :
    ∃ A β : ℝ, 0 < A ∧
      Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (4 / 3 : ℝ) * (u7 n : ℝ) / (7 : ℝ)^n -
          A * Real.cos ((n : ℝ) * (Real.arctan (3 * Real.sqrt 3 / 13) - Real.pi) + β))
        atTop (𝓝 0) := by
  let r := upperRoot
  have hr : levelQuadratic r = 0 := upperRoot_is_root
  obtain ⟨L, M, hL, hm₁, hm₂⟩ := singularityRemainder_local_both hr
  obtain ⟨F, hF, hEq⟩ := singularityRemainder_extends_continuously hr hm₁ hm₂
  have hrem := singularityRemainder_negligible hr hF hEq hm₁ hm₂
  obtain ⟨c, hc, hp₁⟩ := signedBinomial_one_third_scaled
  let K := (c : ℂ) * L
  have hK : K ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne) hL
  let q := (1 / 7 : ℂ) * r⁻¹
  have hphase : q = Complex.exp ((levelSevenAngle : ℂ) * Complex.I) := upperRoot_normalized_inverse
  have hq : ‖q‖ = 1 := by rw [hphase, Complex.norm_exp_ofReal_mul_I]
  let p₁ (n : ℕ) := (n : ℝ) ^ (4 / 3 : ℝ) * signedBinomial (1 / 3) n
  let p₂ (n : ℕ) := (n : ℝ) ^ (4 / 3 : ℝ) * signedBinomial (2 / 3) n
  have hprimary : Tendsto (fun n => p₁ n - c) atTop (𝓝 0) := by
    simpa only [sub_self] using hp₁.sub_const c
  have hsecondary : Tendsto p₂ atTop (𝓝 0) := signedBinomial_two_thirds_negligible
  have he₁ := oscillatory_error_zero hprimary hq L
  have he₂ := oscillatory_error_zero hsecondary hq M
  let err (n : ℕ) :=
    ((n : ℝ) ^ (4 / 3 : ℝ)) • ((1 / 7 : ℂ)^n * taylorCoeff F n) +
    ((p₁ n - c : ℝ) : ℂ) * (L * q ^ n + star (L * q ^ n)) +
    (p₂ n : ℂ) * (M * q ^ n + star (M * q ^ n))
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, taylorCoeff, add_zero] using (hrem.add he₁).add he₂
  have herrRe : Tendsto (fun n => (err n).re) atTop (𝓝 0) := by
    change Tendsto (Complex.re ∘ err) atTop (𝓝 0)
    simpa only [Complex.zero_re] using (Complex.continuous_re.continuousAt.tendsto.comp herr)
  refine ⟨2 * ‖K‖, K.arg, mul_pos (by norm_num) (norm_pos_iff.mpr hK), Tendsto.congr (fun n => ?_) herrRe⟩
  have hcoeff := generating_eq_remainder_plus_terms hr hF hEq n
  have hmain : err n + (K * q ^ n + star (K * q ^ n)) =
      Complex.ofReal ((n : ℝ) ^ (4 / 3 : ℝ)) * ((1 / 7 : ℂ)^n * (u7 n : ℂ)) := by
    rw [hcoeff]
    have hqstar : star q = (1 / 7 : ℂ) * (star r)⁻¹ := by
      simp [q, star_mul, star_inv₀, mul_comm]
    have hcstar : star (c : ℂ) = c := Complex.conj_ofReal c
    dsimp only [err, K, p₁, p₂]
    simp only [Complex.real_smul, star_mul, star_pow, hqstar, hcstar,
      Complex.ofReal_sub, Complex.ofReal_mul, mul_pow]
    dsimp only [q]
    simp only [mul_pow]
    ring
  have hre := congrArg Complex.re hmain
  have hcos := realPart_conjugate_oscillation K levelSevenAngle n
  change (K * (Complex.exp ((levelSevenAngle : ℂ) * Complex.I)) ^ n +
    star (K * (Complex.exp ((levelSevenAngle : ℂ) * Complex.I)) ^ n)).re =
      2 * ‖K‖ * Real.cos ((n : ℝ) * levelSevenAngle + K.arg) at hcos
  rw [← hphase] at hcos
  have hreal : (Complex.ofReal ((n : ℝ) ^ (4 / 3 : ℝ)) * ((1 / 7 : ℂ)^n * (u7 n : ℂ))).re =
      (n : ℝ) ^ (4 / 3 : ℝ) * (u7 n : ℝ) / (7 : ℝ)^n := by
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, div_pow, one_pow]
    ring
  rw [Complex.add_re, hcos, hreal] at hre
  unfold levelSevenAngle at hre
  linarith


end LevelSeven

end

theorem OMA.solution : type_of% @OMA.S_oeis_a279613.main :=
  LevelSeven.levelSeven_asymptotic
