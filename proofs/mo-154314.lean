/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Myeongjin Kang (upstream commit b71da30a0ef25b95d1a8d8a2b88887187127b190).
Proof from @MattGaiser (PR #111765, commit 76327e0db65bd0cad58aef1c7738bf7624c4c6b5).
Source: https://github.com/lefttosolve2/open-math-agents/blob/76327e0db65bd0cad58aef1c7738bf7624c4c6b5/proofs/mo-154314.lean
Changes: added attribution, normalized line endings, and adapted the final uniform convergence argument to the upstream density definitions and removed redundant tactics.
-/

import OMAStatements.S_mo_154314

open Filter ProbabilityTheory Real Set OMA.S_mo_154314
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_154314.main := by

  have gamma_mid_sq_le (s : ℝ) (hs : 0 < s) :
      Real.Gamma (s + 1/2)^2 ≤ Real.Gamma s * Real.Gamma (s+1) := by
    have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
      (s := s) (t := s+1) (a := 1/2) (b := 1/2)
      hs (by linarith) (by norm_num) (by norm_num) (by norm_num)
    have hmid : (1/2:ℝ)*s + (1/2)*(s+1) = s+1/2 := by ring
    rw [hmid, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
    have hg0 : 0 ≤ Real.Gamma (s+1/2) := (Real.Gamma_pos_of_pos (by linarith)).le
    have hsq : Real.Gamma (s+1/2)^2 ≤ (Real.sqrt (Real.Gamma s) * Real.sqrt (Real.Gamma (s+1)))^2 :=
      (sq_le_sq₀ hg0 (by positivity)).2 h
    rw [mul_pow, Real.sq_sqrt (Real.Gamma_pos_of_pos hs).le,
      Real.sq_sqrt (Real.Gamma_pos_of_pos (by linarith)).le] at hsq
    exact hsq

  have gamma_half_squeeze (s : ℝ) (hs : 0 < s) :
      s ^ 2 * Real.Gamma s ^ 2 ≤ (s+1/2) * Real.Gamma (s+1/2)^2 ∧
      Real.Gamma (s+1/2)^2 ≤ s * Real.Gamma s ^ 2 := by
    have h₁ := gamma_mid_sq_le s hs
    rw [Real.Gamma_add_one hs.ne'] at h₁
    have h₂ := gamma_mid_sq_le (s+1/2) (by linarith)
    rw [show s+1/2+1/2 = s+1 by ring,
        show s+1/2+1 = (s+1/2)+1 by rfl,
        Real.Gamma_add_one hs.ne', Real.Gamma_add_one (by linarith : s+1/2 ≠ 0)] at h₂
    constructor <;> nlinarith

  let halfRatio (s : ℝ) : ℝ :=
    Real.sqrt s * Real.Gamma s / Real.Gamma (s + 1/2)

  have halfRatio_sq_bounds (s : ℝ) (hs : 0 < s) :
      1 ≤ (halfRatio s)^2 ∧ (halfRatio s)^2 ≤ 1 + 1/(2*s) := by
    have hga : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
    have hgb : 0 < Real.Gamma (s+1/2) := Real.Gamma_pos_of_pos (by linarith)
    have hb := gamma_half_squeeze s hs
    unfold halfRatio
    rw [div_pow, mul_pow, Real.sq_sqrt hs.le]
    constructor
    · rw [le_div_iff₀ (sq_pos_of_pos hgb)]
      nlinarith [hb.2]
    · rw [div_le_iff₀ (sq_pos_of_pos hgb)]
      have hs2 : 0 < 2*s := by positivity
      field_simp
      have heq : (s * 2 + 1) / 2 = s + 1/2 := by ring
      rw [heq]
      nlinarith [hb.1]

  have halfRatio_bounds (s : ℝ) (hs : 0 < s) :
      1 ≤ halfRatio s ∧ halfRatio s ≤ 1 + 1/(2*s) := by
    have h := halfRatio_sq_bounds s hs
    have hp : 0 ≤ halfRatio s := by
      unfold halfRatio
      positivity
    have hlo : 1 ≤ halfRatio s := by nlinarith
    constructor
    · exact hlo
    · nlinarith [sq_nonneg (halfRatio s - 1)]

  have halfRatio_tendsto : Tendsto halfRatio atTop (𝓝 1) := by
    have ht : Tendsto (fun s : ℝ => 2*s) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have hi : Tendsto (fun s : ℝ => 1/(2*s)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp ht)
    have hu : Tendsto (fun s : ℝ => 1 + 1/(2*s)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      exact (halfRatio_bounds s hs).1
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      exact (halfRatio_bounds s hs).2

  let normShape (s : ℝ) : ℝ :=
    s ^ s * Real.exp (-s) / (Real.sqrt s * Real.Gamma s)

  have normShape_half (s : ℝ) (hs : 0 < s) :
      normShape (s+1/2) = normShape s * (1+(1/2)/s)^s * Real.exp (-(1/2)) * halfRatio s := by
    have hs' : 0 < s+1/2 := by linarith
    have hr : 0 < 1+(1/2)/s := by positivity
    have heq : s+1/2 = s * (1+(1/2)/s) := by field_simp
    have hpow : (s+1/2)^s = s^s * (1+(1/2)/s)^s := by
      conv_lhs => rw [heq]
      rw [Real.mul_rpow hs.le hr.le]
    unfold normShape halfRatio
    rw [Real.rpow_add hs' s (1/2), ← Real.sqrt_eq_rpow, hpow]
    rw [show -(s+1/2) = -s + -(1/2) by ring, Real.exp_add]
    have hsqr : Real.sqrt (s+1/2) ≠ 0 := by positivity
    have hga : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
    field_simp

  have center_real_eq_normShape (s : ℝ) (hs : 0 < s) :
      Real.sqrt (4*s) * ProbabilityTheory.gammaPDFReal s (1/2) (2*s) = normShape s := by
    unfold ProbabilityTheory.gammaPDFReal normShape
    rw [if_pos (by positivity : 0 ≤ 2*s)]
    rw [Real.rpow_sub (by positivity : 0 < 2*s), Real.rpow_one,
      Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)) hs.le]
    have hpow : (1/2:ℝ)^s * (2:ℝ)^s = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      norm_num
    have hsqr : Real.sqrt (4*s) = 2*Real.sqrt s := by
      rw [Real.sqrt_mul (by norm_num)]
      norm_num
    have hsq : (Real.sqrt s)^2 = s := Real.sq_sqrt hs.le
    have hga : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
    have hsr : Real.sqrt s ≠ 0 := by positivity
    rw [hsqr]
    have hexp : -(1/2*(2*s)) = -s := by ring
    rw [hexp]
    field_simp
    nlinarith [hpow, hsq]


  let gammaCenter (k : ℕ) : ℝ :=
    Real.sqrt (2*k) * gammaPDFReal ((k : ℝ)/2) (1/2) k

  have center_even (n : ℕ) :
      gammaCenter (2*(n+1)) = 1 / (Real.sqrt 2 * Stirling.stirlingSeq (n+1)) := by
    unfold gammaCenter gammaPDFReal Stirling.stirlingSeq
    push_cast
    rw [if_pos (by positivity : 0 ≤ (2 : ℝ) * (↑n + 1))]
    have hGamma : Real.Gamma ((2 * ((n : ℝ)+1))/2) = (n.factorial : ℝ) := by
      convert Real.Gamma_nat_eq_factorial n using 1; ring
    rw [hGamma]
    have h1 : (2 * ((n : ℝ)+1))/2 = (n : ℝ)+1 := by ring
    rw [h1]
    rw [show ((n : ℝ)+1)-1 = (n : ℝ) by ring]
    rw [Real.rpow_natCast]
    rw [show (1 / 2 : ℝ)^((n : ℝ)+1) = (1 / 2 : ℝ)^(n+1) by
      rw [show (n : ℝ)+1 = ((n+1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]]
    rw [Nat.factorial_succ]
    push_cast
    rw [show Real.exp (-(1 / 2 * (2 * ((n : ℝ)+1)))) = (Real.exp 1)⁻¹ ^ (n+1) by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring]
    have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hs1 : Real.sqrt (2 * (2 * ((n : ℝ) + 1))) = 2 * Real.sqrt ((n : ℝ) + 1) := by
      rw [show (2:ℝ) * (2*((n:ℝ)+1)) = 4*((n:ℝ)+1) by ring, Real.sqrt_mul (by norm_num)]
      norm_num
    have hs2 : Real.sqrt (2 * ((n : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) :=
      Real.sqrt_mul (by norm_num) _
    rw [hs1, hs2, mul_pow, div_pow, pow_succ]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hs : Real.sqrt ((n : ℝ) + 1) ≠ 0 := by positivity
    have he : Real.exp 1 ≠ 0 := by positivity
    have hr : Real.sqrt 2 ≠ 0 := by positivity
    have hpow : ((n:ℝ) * (Real.exp 1)⁻¹ + (Real.exp 1)⁻¹)^n =
        (Real.exp 1)⁻¹ ^ n * (1 + (n:ℝ))^n := by
      rw [← mul_pow]
      congr 1
      ring
    field_simp
    ring_nf
    rw [hpow]
    ring

  have center_even_tendsto :
      Tendsto (fun n : ℕ => gammaCenter (2*(n+1))) atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
    have h : Tendsto (fun n : ℕ => Stirling.stirlingSeq (n+1)) atTop (𝓝 (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
    have hp : Real.sqrt 2 * Real.sqrt Real.pi ≠ 0 := by positivity
    have h' : Tendsto (fun n : ℕ => (1 : ℝ) / (Real.sqrt 2 * Stirling.stirlingSeq (n+1))) atTop (𝓝 (1 / (Real.sqrt 2 * Real.sqrt Real.pi))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul h) hp
    have hs : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := Real.sqrt_mul (by norm_num) _
    simpa only [← center_even, hs] using h'

  have center_eq_normShape (k : ℕ) (hk : 0 < k) : gammaCenter k = normShape ((k : ℝ)/2) := by
    unfold gammaCenter
    have h := center_real_eq_normShape ((k : ℝ)/2) (by positivity)
    convert h using 1; ring

  have normShape_nat_tendsto :
      Tendsto (fun n : ℕ => normShape ((n:ℝ)+1)) atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
    have h := center_even_tendsto
    apply h.congr'
    filter_upwards with n
    rw [center_eq_normShape _ (by omega)]
    congr 1
    push_cast
    ring

  have normShape_half_nat_tendsto :
      Tendsto (fun n : ℕ => normShape ((n:ℝ)+1+1/2)) atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
    have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      by simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1) :
          Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop)
    have he := (Real.tendsto_one_add_div_rpow_exp (1/2)).comp hn
    have hr := halfRatio_tendsto.comp hn
    have hc : Tendsto (fun _ : ℕ => Real.exp (-(1/2))) atTop (𝓝 (Real.exp (-(1/2)))) := tendsto_const_nhds
    have hh := ((normShape_nat_tendsto.mul he).mul hc).mul hr
    have hv : (1 / Real.sqrt (2 * Real.pi)) * Real.exp (1/2) * Real.exp (-(1/2)) * 1 =
        1 / Real.sqrt (2 * Real.pi) := by
      rw [mul_one, mul_assoc, ← Real.exp_add]
      norm_num
    rw [hv] at hh
    apply hh.congr'
    filter_upwards with n
    simpa only [Function.comp_def] using (normShape_half ((n:ℝ)+1) (by positivity)).symm

  have center_odd_tendsto :
      Tendsto (fun n : ℕ => gammaCenter (2*(n+1)+1)) atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
    apply normShape_half_nat_tendsto.congr'
    filter_upwards with n
    rw [center_eq_normShape _ (by omega)]
    congr 1
    push_cast
    ring

  have center_tendsto : Tendsto gammaCenter atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N₀, h₀⟩ := Metric.tendsto_atTop.mp center_even_tendsto ε hε
    obtain ⟨N₁, h₁⟩ := Metric.tendsto_atTop.mp center_odd_tendsto ε hε
    refine ⟨2*(max N₀ N₁+1)+1, ?_⟩
    intro k hk
    let j := k/2-1
    have hj₀ : N₀ ≤ j := by dsimp [j]; omega
    have hj₁ : N₁ ≤ j := by dsimp [j]; omega
    have hp : k = 2*(j+1) ∨ k = 2*(j+1)+1 := by dsimp [j]; omega
    rcases hp with h | h
    · rw [h]; exact h₀ j hj₀
    · rw [h]; exact h₁ j hj₁

  have log_quadratic_remainder {u : ℝ} (h : |u| < 1) :
      |Real.log (1 + u) - u + u^2 / 2| ≤ |u|^3 / (1 - |u|) := by
    have h' := Real.abs_log_sub_add_sum_range_le (x := -u) (by simpa using h) 2
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at h'
    convert h' using 1; ring_nf

  have log_linear_bound {u : ℝ} (h : 0 < 1 + u) : Real.log (1 + u) ≤ u := by
    have h' := Real.log_le_sub_one_of_pos h
    linarith

  have exponent_identity (v z : ℝ) (hv : v ≠ 0) :
      (v^2-1) * Real.log (1+z/v) - v*z + z^2/2 =
        (v^2-1) * (Real.log (1+z/v) - z/v + (z/v)^2/2) - z/v + z^2/(2*v^2) := by
    field_simp
    ring

  have compact_remainder (v z M : ℝ) (hM : 1 ≤ M) (hv : 2*M ≤ v) (hz : |z| ≤ M) :
      |Real.log (1+z/v) - z/v + (z/v)^2/2| ≤ 2*M^3/v^3 := by
    have hv0 : 0 < v := by linarith
    have huv : |z/v| ≤ 1/2 := by
      rw [abs_div, abs_of_pos hv0]
      apply (div_le_iff₀ hv0).2
      linarith
    have h := log_quadratic_remainder (u := z/v) (by linarith : |z/v| < 1)
    calc
      _ ≤ |z/v|^3 / (1-|z/v|) := h
      _ ≤ (M/v)^3 / (1/2) := by
        apply div_le_div₀
        · positivity
        · apply pow_le_pow_left₀ (abs_nonneg _)
          rw [abs_div, abs_of_pos hv0]
          exact div_le_div_of_nonneg_right hz hv0.le
        · norm_num
        · linarith
      _ = 2*M^3/v^3 := by ring

  have compact_exponent_bound (v z M : ℝ) (hM : 1 ≤ M) (hv : 2*M ≤ v) (hz : |z| ≤ M) :
      |(v^2-1)*Real.log (1+z/v)-v*z+z^2/2| ≤ (2*M^3+M+M^2/2)/v := by
    have hv0 : 0 < v := by linarith
    have hv1 : 1 ≤ v := by linarith
    have hv2 : 0 ≤ v^2-1 := by nlinarith
    have hM0 : 0 ≤ M := by linarith
    have hr := compact_remainder v z M hM hv hz
    have hsq : z^2 ≤ M^2 := by
      have hz' := abs_le.mp hz
      nlinarith [sq_nonneg (M-z), sq_nonneg (M+z)]
    have hrpos : 0 ≤ 2*M^3/v^3 := by positivity
    have hprod : |(v^2-1)*(Real.log (1+z/v)-z/v+(z/v)^2/2)| ≤ 2*M^3/v := by
      rw [abs_mul, abs_of_nonneg hv2]
      calc
        _ ≤ v^2 * (2*M^3/v^3) := by
          exact mul_le_mul (by linarith : v^2-1 ≤ v^2) hr (abs_nonneg _) (by positivity)
        _ = 2*M^3/v := by field_simp
    have hzdiv : |z/v| ≤ M/v := by
      rw [abs_div, abs_of_pos hv0]
      exact div_le_div_of_nonneg_right hz hv0.le
    have hlast : z^2/(2*v^2) ≤ (M^2/2)/v := by
      apply (div_le_div_iff₀ (by positivity : 0 < 2*v^2) hv0).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hsq) hv0.le,
        mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hv1)]
    rw [exponent_identity v z hv0.ne']
    calc
      _ ≤ |(v^2-1)*(Real.log (1+z/v)-z/v+(z/v)^2/2)| + |z/v| + |z^2/(2*v^2)| := by
        have h := abs_add_le ( (v^2-1)*(Real.log (1+z/v)-z/v+(z/v)^2/2) - z/v) (z^2/(2*v^2))
        have h' := abs_add_le ((v^2-1)*(Real.log (1+z/v)-z/v+(z/v)^2/2)) (-(z/v))
        simp only [abs_neg, ← sub_eq_add_neg] at h'
        linarith
      _ ≤ 2*M^3/v + M/v + (M^2/2)/v := by
        rw [abs_of_nonneg (by positivity : 0 ≤ z^2/(2*v^2))]
        linarith
      _ = (2*M^3+M+M^2/2)/v := by ring

  have log_negative_quadratic {u : ℝ} (hu : -1 < u) (hu0 : u ≤ 0) :
      Real.log (1 + u) ≤ u - u^2 / 2 := by
    let f : ℝ → ℝ := fun t => Real.log (1+t)-t+t^2/2
    have hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (t^2/(1+t)) t := by
      intro t ht
      have h : 1+t ≠ 0 := by linarith [ht.1]
      have h' := (((hasDerivAt_const t 1).add (hasDerivAt_id t)).log h).sub (hasDerivAt_id t)
      have h'' := h'.add (((hasDerivAt_id t).pow 2).div_const 2)
      convert h'' using 1 <;> try rfl
      dsimp
      field_simp
      ring
    have hm : MonotoneOn f (Ioo (-1 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      · intro t ht
        exact (hd t ht).continuousAt.continuousWithinAt
      · intro t ht
        apply (hd t ?_).differentiableAt.differentiableWithinAt
        exact interior_subset ht
      · intro t ht
        have ht' : t ∈ Ioo (-1 : ℝ) 1 := interior_subset ht
        rw [(hd t ht').deriv]
        exact div_nonneg (sq_nonneg _) (by linarith [ht'.1])
    have h := hm ⟨hu, by linarith⟩ ⟨by norm_num, by norm_num⟩ hu0
    dsimp [f] at h
    simp only [add_zero, Real.log_one, zero_sub, add_zero] at h
    linarith

  have exponent_right_bound (v z : ℝ) (hv : 1 ≤ v) (hz : 0 ≤ z) :
      (v^2-1)*Real.log (1+z/v)-v*z-z ≤ -z := by
    have hv0 : 0 < v := by linarith
    have hnonneg : 0 ≤ v^2-1 := by nlinarith
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+z/v by positivity)
    have hlog' : Real.log (1+z/v) ≤ z/v := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlog' hnonneg
    have hcalc : (v^2-1)*(z/v)-v*z = -z/v := by field_simp; ring
    have hdiv : 0 ≤ z/v := by positivity
    calc
      _ ≤ (v^2-1)*(z/v)-v*z-z := sub_le_sub_right (sub_le_sub_right hmul _) _
      _ = -z/v-z := by rw [hcalc]
      _ ≤ -z := by rw [neg_div]; linarith

  have exponent_left_bound (v z : ℝ) (hv : 2 ≤ v) (hz : z ≤ -12) (hu : 0 < 1+z/v) :
      (v^2-1)*Real.log (1+z/v)-v*z-z ≤ z := by
    have hv0 : 0 < v := by linarith
    have hnonneg : 0 ≤ v^2-1 := by nlinarith
    have hlog := log_negative_quadratic (u := z/v) (by linarith) (div_nonpos_of_nonpos_of_nonneg (by linarith) hv0.le)
    have hmul := mul_le_mul_of_nonneg_left hlog hnonneg
    have hcalc : (v^2-1)*(z/v-(z/v)^2/2)-v*z-z =
        - ((v^2-1)*(z/v)^2/2) - (1+1/v)*z := by field_simp; ring
    have hquad : z^2/4 ≤ (v^2-1)*(z/v)^2/2 := by
      have ht : 0 ≤ z^2 * (v^2-2) := mul_nonneg (sq_nonneg _) (by nlinarith)
      have hv2 : 0 < v^2 := sq_pos_of_pos hv0
      field_simp
      nlinarith
    have hlin : -(1+1/v)*z ≤ -2*z := by
      have hinv : 1/v ≤ 1 := (div_le_one hv0).2 (by linarith)
      have hm := mul_le_mul_of_nonneg_right hinv (show 0 ≤ -z by linarith)
      nlinarith
    have hzsq : 0 ≤ (-z)*(-z-12) := mul_nonneg (by linarith) (by linarith)
    linarith

  have exp_difference_bound (E G d : ℝ) (hd : |E-G| ≤ d) (hd1 : d ≤ 1) (hG : G ≤ 1) :
      |Real.exp E - Real.exp G| ≤ Real.exp 1 * (2*d) := by
    have heq : Real.exp E - Real.exp G = Real.exp G * (Real.exp (E-G) - 1) := by
      rw [Real.exp_sub]
      field_simp
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos G)]
    have he := Real.abs_exp_sub_one_le (show |E-G| ≤ 1 by linarith)
    have he' : |Real.exp (E-G)-1| ≤ 2*d := by linarith
    exact mul_le_mul (Real.exp_le_exp.mpr hG) he' (abs_nonneg _) (by positivity)

  let exponent (v z : ℝ) : ℝ :=
    (v^2-1)*Real.log (1+z/v)-v*z-z

  let gaussExponent (z : ℝ) : ℝ := -z^2/2-z

  let approximation (v c z : ℝ) : ℝ :=
    if 0 < 1+z/v then c * Real.exp (exponent v z) else 0

  have gaussExponent_le_one (z : ℝ) : gaussExponent z ≤ 1 := by
    unfold gaussExponent
    nlinarith [sq_nonneg (z+1)]

  have gaussExponent_tail (z : ℝ) (hz : 12 ≤ |z|) : gaussExponent z ≤ -|z| := by
    unfold gaussExponent
    rcases le_total 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0] at *
      nlinarith [sq_nonneg z]
    · rw [abs_of_nonpos hz0] at *
      nlinarith [sq_nonneg (z+4)]

  have approx_tail (v c C z : ℝ) (hv : 2 ≤ v) (hc : 0 ≤ c) (hcC : c ≤ C)
      (hz : 12 ≤ |z|) :
      |approximation v c z| ≤ C * Real.exp (-|z|) := by
    have hC : 0 ≤ C := le_trans hc hcC
    unfold approximation
    split_ifs with hu
    · rw [abs_of_nonneg (mul_nonneg hc (Real.exp_pos _).le)]
      have he : exponent v z ≤ -|z| := by
        unfold exponent
        rcases le_total 0 z with hz0 | hz0
        · rw [abs_of_nonneg hz0]
          exact exponent_right_bound v z (by linarith) hz0
        · rw [abs_of_nonpos hz0, neg_neg]
          apply exponent_left_bound v z hv ?_ hu
          rw [abs_of_nonpos hz0] at hz
          linarith
      exact mul_le_mul hcC (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hC
    · rw [abs_zero]
      positivity

  have normal_tail (c C z : ℝ) (hc : 0 ≤ c) (hcC : c ≤ C) (hz : 12 ≤ |z|) :
      |c*Real.exp (gaussExponent z)| ≤ C * Real.exp (-|z|) := by
    rw [abs_of_nonneg (mul_nonneg hc (Real.exp_pos _).le)]
    exact mul_le_mul hcC (Real.exp_le_exp.mpr (gaussExponent_tail z hz)) (Real.exp_pos _).le
      (le_trans hc hcC)

  have approx_central (v c c₀ C M z : ℝ) (hM : 1 ≤ M) (hv : 2*M ≤ v)
      (hc : 0 ≤ c) (hcC : c ≤ C) (hz : |z| ≤ M)
      (hd : (2*M^3+M+M^2/2)/v ≤ 1) :
      |approximation v c z - c₀*Real.exp (gaussExponent z)| ≤
        C * (Real.exp 1 * (2*((2*M^3+M+M^2/2)/v))) + |c-c₀| *Real.exp 1 := by
    have hv0 : 0 < v := by linarith
    have hzu : |z/v| ≤ 1/2 := by
      rw [abs_div, abs_of_pos hv0]
      apply (div_le_iff₀ hv0).2
      linarith
    have hu : 0 < 1+z/v := by
      have hh := abs_le.mp hzu
      linarith
    have herr : |exponent v z - gaussExponent z| ≤ (2*M^3+M+M^2/2)/v := by
      have h := compact_exponent_bound v z M hM hv hz
      convert h using 1; unfold exponent gaussExponent; ring
    have he := exp_difference_bound (exponent v z) (gaussExponent z) _ herr hd (gaussExponent_le_one z)
    have hgauss : Real.exp (gaussExponent z) ≤ Real.exp 1 := Real.exp_le_exp.mpr (gaussExponent_le_one z)
    have hC : 0 ≤ C := le_trans hc hcC
    unfold approximation
    rw [if_pos hu]
    have heq : c * Real.exp (exponent v z) - c₀ * Real.exp (gaussExponent z) =
        c * (Real.exp (exponent v z)-Real.exp (gaussExponent z)) +
        (c-c₀)*Real.exp (gaussExponent z) := by ring
    rw [heq]
    calc
      _ ≤ |c * (Real.exp (exponent v z)-Real.exp (gaussExponent z))| +
            |(c-c₀)*Real.exp (gaussExponent z)| := abs_add_le _ _
      _ = c * |Real.exp (exponent v z)-Real.exp (gaussExponent z)| +
            |c-c₀| *Real.exp (gaussExponent z) := by
        rw [abs_mul, abs_of_nonneg hc, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ C * (Real.exp 1 * (2*((2*M^3+M+M^2/2)/v))) + |c-c₀| *Real.exp 1 := by
        gcongr

  have approximation_uniform (v c : ℕ → ℝ) (c₀ : ℝ) (hc₀ : 0 < c₀)
      (hv : Tendsto v atTop atTop) (hc : Tendsto c atTop (𝓝 c₀)) :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ z : ℝ, |approximation (v n) (c n) z - c₀*Real.exp (gaussExponent z)| ≤ ε := by
    intro ε hε
    let C : ℝ := c₀+1
    have hC : 0 < C := by dsimp [C]; linarith
    have htail : Tendsto (fun M : ℝ => (2*C)*Real.exp (-M)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2*C)
    have ht : ∀ᶠ M : ℝ in atTop, (2*C)*Real.exp (-M) < ε :=
      htail.eventually (Iio_mem_nhds hε)
    obtain ⟨M, hM, hMt⟩ := ((eventually_ge_atTop (12:ℝ)).and ht).exists
    have hM1 : 1 ≤ M := by linarith
    let K : ℝ := 2*M^3+M+M^2/2
    have hK : 0 < K := by dsimp [K]; positivity
    have hden : 0 < 4*C*Real.exp 1 := by positivity
    let δ : ℝ := min (c₀/2) (min 1 (ε/(4*C*Real.exp 1)))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hcnear : ∀ᶠ n in atTop, |c n-c₀| < δ := by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hc δ hδ)
    have hvlarge : ∀ᶠ n in atTop, 2*M ≤ v n := hv.eventually (eventually_ge_atTop (2*M))
    have hvt : Tendsto (fun n => K / v n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp hv).const_mul K
    let η : ℝ := min 1 (ε/(4*C*Real.exp 1))
    have hη : 0 < η := by dsimp [η]; positivity
    have hsmall : ∀ᶠ n in atTop, K/v n < η := hvt.eventually (Iio_mem_nhds hη)
    filter_upwards [hcnear, hvlarge, hsmall] with n hn hnlarge hnsmall
    have hcpos : 0 ≤ c n := by
      have hδle : δ ≤ c₀/2 := min_le_left _ _
      have h := abs_lt.mp hn
      linarith
    have hcC : c n ≤ C := by
      have hδle : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have h := abs_lt.mp hn
      dsimp [C]
      linarith
    have hclose : |c n-c₀| < ε/(4*C*Real.exp 1) :=
      lt_of_lt_of_le hn ((min_le_right _ _).trans (min_le_right _ _))
    have hd1 : K/v n ≤ 1 := le_trans hnsmall.le (min_le_left _ _)
    have hdε : K/v n < ε/(4*C*Real.exp 1) :=
      lt_of_lt_of_le hnsmall (min_le_right _ _)
    intro z
    by_cases hz : |z| ≤ M
    · have hbound := approx_central (v n) (c n) c₀ C M z hM1 hnlarge hcpos hcC hz (by simpa [K] using hd1)
      have h1 := (lt_div_iff₀ hden).mp hdε
      have h2 := (lt_div_iff₀ hden).mp hclose
      nlinarith
    · have hzM : M ≤ |z| := le_of_lt (lt_of_not_ge hz)
      have hz12 : 12 ≤ |z| := le_trans hM hzM
      have hv2 : 2 ≤ v n := by linarith
      have hA := approx_tail (v n) (c n) C z hv2 hcpos hcC hz12
      have hB := normal_tail c₀ C z hc₀.le (by dsimp [C]; linarith) hz12
      have he : Real.exp (-|z|) ≤ Real.exp (-M) := Real.exp_le_exp.mpr (by linarith)
      have hm := mul_le_mul_of_nonneg_left he hC.le
      have habs := abs_add_le (approximation (v n) (c n) z) (-(c₀*Real.exp (gaussExponent z)))
      simp only [abs_neg, ← sub_eq_add_neg] at habs
      nlinarith


  let densityZ (v z : ℝ) : ℝ :=
    Real.exp (-z) * (2*v) * gammaPDFReal (v^2) (1/2) (2*v^2+2*v*z)

  let densityAtZero (v : ℝ) : ℝ :=
    (2*v) * gammaPDFReal (v^2) (1/2) (2*v^2)

  have densityZ_formula (v z : ℝ) (hv : 0 < v) (hu : 0 < 1+z/v) :
      densityZ v z = densityAtZero v * Real.exp ((v^2-1)*Real.log (1+z/v)-v*z-z) := by
    have hx : (0:ℝ) < 2*v^2 := by positivity
    have hprod : 2*v^2+2*v*z = (2*v^2)*(1+z/v) := by field_simp
    have hy : (0:ℝ) < 2*v^2+2*v*z := by rw [hprod]; positivity
    unfold densityZ densityAtZero gammaPDFReal
    rw [if_pos hy.le, if_pos hx.le, hprod, Real.mul_rpow hx.le hu.le]
    have hr : (1+z/v)^(v^2-1) = Real.exp ((v^2-1)*Real.log (1+z/v)) :=
      by simpa [mul_comm] using (Real.rpow_def_of_pos hu (v^2-1))
    rw [hr]
    rw [show -(1/2*((2*v^2)*(1+z/v))) = -(1/2*(2*v^2)) + (-v*z) by (field_simp; ring),
        Real.exp_add]
    rw [show (v^2-1)*Real.log (1+z/v)-v*z-z =
      (v^2-1)*Real.log (1+z/v) + (-v*z) + (-z) by ring, Real.exp_add, Real.exp_add]
    ring

  have densityZ_approximation (v z : ℝ) (hv : 2 ≤ v) :
      densityZ v z = approximation v (densityAtZero v) z := by
    have hv0 : 0 < v := by linarith
    by_cases hu : 0 < 1+z/v
    · rw [densityZ_formula v z hv0 hu]
      simp only [approximation, if_pos hu, exponent]
    · have hule : 1+z/v ≤ 0 := le_of_not_gt hu
      have hprod : 2*v^2+2*v*z = (2*v^2)*(1+z/v) := by field_simp
      have hy : 2*v^2+2*v*z ≤ 0 := by
        rw [hprod]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hule
      have hgamma : gammaPDFReal (v^2) (1/2) (2*v^2+2*v*z) = 0 := by
        unfold gammaPDFReal
        split_ifs with hn
        · have hzero : 2*v^2+2*v*z=0 := le_antisymm hy hn
          rw [hzero, Real.zero_rpow (by nlinarith : v^2-1 ≠ 0)]
          ring
        · rfl
      rw [show approximation v (densityAtZero v) z = 0 by simp [approximation, hu]]
      unfold densityZ
      rw [hgamma]
      ring

  let scale (k : ℕ) : ℝ := Real.sqrt ((k:ℝ)/2)

  have scale_sq (k : ℕ) : (scale k)^2 = (k:ℝ)/2 := by
    exact Real.sq_sqrt (by positivity)

  have scale_twice (k : ℕ) : 2*scale k = Real.sqrt (2*k) := by
    unfold scale
    rw [show (2:ℝ)*k = 4*((k:ℝ)/2) by ring, Real.sqrt_mul (by norm_num)]
    norm_num

  have scale_tendsto : Tendsto scale atTop atTop := by
    have h : Tendsto (fun k : ℕ => (k:ℝ)/2) atTop atTop := by
      have h' := (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop).const_mul_atTop (show 0 < (1/2:ℝ) by norm_num)
      simpa only [div_eq_mul_inv, one_div, mul_comm, one_mul] using h'
    exact Real.tendsto_sqrt_atTop.comp h

  have densityAtZero_scale (k : ℕ) : densityAtZero (scale k) = gammaCenter k := by
    unfold densityAtZero gammaCenter
    rw [scale_sq, scale_twice]
    congr 2
    ring

  have expChiPDF_formula (k : ℕ) (x : ℝ) (hx : 0 < x) :
      expChiPDF k x = densityZ (scale k) (Real.log x) := by
    rw [expChiPDF, if_pos hx]
    unfold densityZ
    rw [scale_sq, scale_twice]
    rw [Real.exp_neg, Real.exp_log hx]
    rw [show 2 * ((k : ℝ) / 2) = (k : ℝ) by ring]
    ring

  have standardLognormalPDF_formula (x : ℝ) (hx : 0 < x) :
      standardLognormalPDF x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (gaussExponent (Real.log x)) := by
    rw [standardLognormalPDF, if_pos hx]
    unfold gaussExponent
    rw [show -(Real.log x)^2/2-Real.log x = -(Real.log x)^2/2 + -(Real.log x) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hx]
    ring

  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hc₀ : 0 < 1 / Real.sqrt (2 * Real.pi) := by positivity
  have h := approximation_uniform scale gammaCenter _ hc₀ scale_tendsto center_tendsto
    (ε / 2) (by positivity)
  have hv : ∀ᶠ k : ℕ in atTop, 2 ≤ scale k := scale_tendsto.eventually (eventually_ge_atTop 2)
  filter_upwards [h, hv] with k hk hvk
  intro x
  by_cases hx : 0 < x
  · rw [Real.dist_eq, abs_sub_comm, expChiPDF_formula k x hx, standardLognormalPDF_formula x hx,
      densityZ_approximation (scale k) (Real.log x) hvk, densityAtZero_scale]
    exact (hk (Real.log x)).trans_lt (by linarith)
  · simp [expChiPDF, standardLognormalPDF, hx, hε]
