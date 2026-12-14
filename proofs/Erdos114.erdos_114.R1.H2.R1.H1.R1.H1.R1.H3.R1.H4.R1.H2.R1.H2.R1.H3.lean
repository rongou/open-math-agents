import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

namespace H4HypHelpers
open Polynomial MeasureTheory Set Filter Complex Real Erdos114
open scoped ENNReal NNReal Topology Real BigOperators

-- ============================================================================
-- Section 1: 1D Hausdorff arc length of injective C^1 curves on [a, b]
-- ============================================================================

section ArcLength

lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

lemma hausdorffMeasure_one_image_le_of_norm_le {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ c * ‖x - y‖) :
    (μH[1] : Measure ℂ) (f '' s) ≤ ENNReal.ofReal c * volume s := by
  have hlip : LipschitzOnWith (Real.toNNReal c) f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa [dist_eq_norm, Real.coe_toNNReal c hc] using hf x hx y hy
  have h := hlip.hausdorffMeasure_image_le zero_le_one
  rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
  exact h

theorem hausdorffMeasure_one_image_Icc_eq_integral {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (hc : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  let arc (x y : ℝ) := γ '' Icc x y
  let L (t : ℝ) := (μH[1] : Measure ℂ).real (arc a t)
  have cont : ContinuousOn γ (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have upper {x y : ℝ} (sub : Icc x y ⊆ Icc a b) {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ t ∈ Icc x y, ‖γ' t‖ ≤ C) :
      (μH[1] : Measure ℂ) (arc x y) ≤ ENNReal.ofReal C * ENNReal.ofReal (y - x) := by
    rw [← Real.volume_Icc]
    apply hausdorffMeasure_one_image_le_of_norm_le hC
    intro u hu v hv
    exact (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t (sub ht)).hasDerivWithinAt) h hv hu
  obtain ⟨u, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.norm
  have finite {x y : ℝ} (sub : Icc x y ⊆ Icc a b) : (μH[1] : Measure ℂ) (arc x y) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (upper sub (norm_nonneg _) fun t ht => hmax (sub ht))
  have inc {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      L y - L x = (μH[1] : Measure ℂ).real (arc x y) := by
    have S := Icc_subset_Icc hx hy
    have A : Icc a x ⊆ Icc a b := Icc_subset_Icc_right (hxy.trans hy)
    have null : (μH[1] : Measure ℂ) (arc a x ∩ arc x y) = 0 := by
      apply measure_mono_null _ (hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton (γ x)))
      rintro _ ⟨⟨v, hv, rfl⟩, w, hw, eqn⟩
      obtain rfl := hinj (S hw) (A hv) eqn
      have : w = x := le_antisymm hv.2 hw.1
      subst this
      rfl
    have hadd := measure_union_add_inter (μ := (μH[1] : Measure ℂ)) (arc a x)
      (isCompact_Icc.image_of_continuousOn (cont.mono S)).measurableSet
    rw [null, add_zero, show arc a x ∪ arc x y = arc a y by
      simp only [arc, ← image_union, Icc_union_Icc_eq_Icc hx hxy]] at hadd
    exact sub_eq_iff_eq_add'.mpr (by
      dsimp only [L, Measure.real]
      rw [hadd, ENNReal.toReal_add (finite A) (finite S)])
  have ub {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ t ∈ Icc x y, ‖γ' t‖ ≤ C) : L y - L x ≤ C * (y - x) := by
    rw [inc hx hxy hy]
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] using
      ENNReal.toReal_mono (by finiteness) (upper (Icc_subset_Icc hx hy) hC h)
  have LC : ContinuousOn L (Icc a b) := by
    apply LipschitzOnWith.continuousOn (K := ‖γ' u‖₊)
    apply LipschitzOnWith.of_le_add_mul
    intro x hx y hy
    change L x ≤ L y + ‖γ' u‖ * dist x y
    rcases le_total x y with h | h
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]
      have hinc := inc hx.1 h hy.2
      rw [neg_sub]
      linarith [show 0 ≤ (μH[1] : Measure ℂ).real (arc x y) from MeasureTheory.measureReal_nonneg,
        mul_nonneg (norm_nonneg (γ' u)) (sub_nonneg.mpr h)]
    · have H := ub hy.1 h hx.2 (norm_nonneg _) fun t ht => hmax (Icc_subset_Icc hy.1 hx.2 ht)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  have right (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivWithinAt L ‖γ' x‖ (Ioi x) x := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)]
    have S := Ioo_subset_Icc_self hx
    have chord := ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).mp
      ((hd x S).hasDerivWithinAt (s := Ioi x))).norm
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have localBound := ((hc.norm.continuousAt (Icc_mem_nhds hx.1 hx.2)).eventually_lt_const
      (lt_add_of_pos_right _ (half_pos hε)))
    obtain ⟨δ, hδ, B⟩ := Metric.mem_nhds_iff.mp localBound
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2),
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ),
      Metric.tendsto_nhds.mp chord ε hε] with y (hxy : x < y) (hy : y < b) hball hch
    have pos := sub_pos.mpr hxy
    have UP := ub hx.1.le hxy.le hy.le (by positivity : 0 ≤ ‖γ' x‖ + ε / 2) fun t ht => (B (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg pos.le] at hball
      linarith [ht.2])).le
    have im := intermediate_value_Icc hxy.le
      ((LipschitzWith.dist_left (γ x)).continuous.comp_continuousOn
        (cont.mono (Icc_subset_Icc hx.1.le hy.le)))
    change Icc (dist (γ x) (γ x)) (dist (γ y) (γ x)) ⊆
      ((fun z => dist z (γ x)) ∘ γ) '' Icc x y at im
    rw [dist_self, Set.image_comp] at im
    have lower : ENNReal.ofReal (dist (γ y) (γ x)) ≤ (μH[1] : Measure ℂ) (arc x y) := by
      have H := measure_mono (μ := volume) im
      rw [Real.volume_Icc, sub_zero, ← hausdorffMeasure_real] at H
      apply H.trans
      simpa only [ENNReal.coe_one, ENNReal.rpow_one, one_mul] using
        (LipschitzWith.dist_left (γ x)).hausdorffMeasure_image_le (d := 1) zero_le_one (arc x y)
    have lo := ENNReal.toReal_mono (finite (Icc_subset_Icc hx.1.le hy.le)) lower
    rw [ENNReal.toReal_ofReal dist_nonneg] at lo
    change _ ≤ (μH[1] : Measure ℂ).real (arc x y) at lo
    rw [← inc hx.1.le hxy.le hy.le, dist_eq_norm] at lo
    rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg pos.le,
      Real.dist_eq, abs_lt] at hch
    rw [slope_def_field, Real.dist_eq, abs_lt]
    constructor
    · have h := mul_le_mul_of_nonneg_left lo (inv_nonneg.mpr pos.le)
      rw [div_eq_mul_inv]
      linarith [hch.1]
    · linarith [(div_le_iff₀ pos).mpr UP]
  have eqn := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab LC right
    (hc.norm.intervalIntegrable_of_Icc hab)
  have hzero : L a = 0 := by
    simp [L, arc, Measure.real, hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton (γ a))]
  rw [eqn, hzero, sub_zero]
  exact (ENNReal.ofReal_toReal (finite Subset.rfl)).symm

end ArcLength

-- ============================================================================
-- Section 2: Beta integral bridge & model lemniscate length L(X^n - 1)
-- ============================================================================

section ModelLength

private lemma real_beta_integrable {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun s : ℝ => s ^ (u - 1) * (1 - s) ^ (v - 1)) (Ioo 0 1) := by
  have hc := Complex.betaIntegral_convergent (u := (u : ℂ)) (v := (v : ℂ))
    (by simpa using hu) (by simpa using hv)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hc
  have hre := Complex.reCLM.integrable_comp hc
  refine IntegrableOn.congr_fun hre ?_ measurableSet_Ioo
  intro s hs
  dsimp [Function.comp_def]
  have hs0 : 0 ≤ s := hs.1.le
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
  simp only [Complex.reCLM_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow hs0, ← Complex.ofReal_cpow h1s, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma real_beta_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ s in Ioo (0 : ℝ) 1, s ^ (u - 1) * (1 - s) ^ (v - 1) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (u : ℂ)) (t := (v : ℂ))
    (by simpa using hu) (by simpa using hv)
  have hpos_uv : 0 < Real.Gamma (u + v) := Real.Gamma_pos_of_pos (add_pos hu hv)
  have hb : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      ((∫ t in (0 : ℝ)..1, t ^ (u - 1) * (1 - t) ^ (v - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1 : (t : ℂ) ^ ((u : ℂ) - 1) = ((t ^ (u - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow ht0]
    have h2 : (1 - (t : ℂ)) ^ ((v : ℂ) - 1) = (((1 - t) ^ (v - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.ofReal_cpow ht1]
    rw [h1, h2, Complex.ofReal_mul]
  rw [hb, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
  have hR : Real.Gamma u * Real.Gamma v =
      Real.Gamma (u + v) * ∫ t in (0 : ℝ)..1, t ^ (u - 1) * (1 - t) ^ (v - 1) :=
    Complex.ofReal_injective h
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hR
  rw [hR, mul_div_cancel_left₀ _ hpos_uv.ne']

private noncomputable def petal (n : ℕ) (k : Fin n) (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) *
    (((2 * Real.cos (t / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
    Complex.exp (((t / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I)

private lemma petal_pow {n : ℕ} (hn : 3 ≤ n) (k : Fin n) {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    (petal n k t) ^ n - 1 = Complex.exp ((t : ℂ) * Complex.I) := by
  have ht2 : t / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ht2
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1 : Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : (n : ℂ) * (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hn0]
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  have hmag : (((2 * Real.cos (t / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ n =
      ((2 * Real.cos (t / 2) : ℝ) : ℂ) := by
    have hn_ne : n ≠ 0 := by omega
    rw [← Complex.ofReal_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) hn_ne]
  have hr2 : Complex.exp (((t / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) ^ n =
      Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp [hn0]
  have hcos_exp : ((2 * Real.cos (t / 2) : ℝ) : ℂ) *
      Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) =
      1 + Complex.exp ((t : ℂ) * Complex.I) := by
    have htrig : ((2 * Real.cos (t / 2) : ℝ) : ℂ) =
        Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-(((t / 2 : ℝ) : ℂ) * Complex.I)) := by
      have h1 : Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) =
          ↑(Real.cos (t / 2)) + ↑(Real.sin (t / 2)) * Complex.I :=
        Complex.exp_ofReal_mul_I (t / 2)
      have h2 : Complex.exp (-(((t / 2 : ℝ) : ℂ) * Complex.I)) =
          ↑(Real.cos (t / 2)) - ↑(Real.sin (t / 2)) * Complex.I := by
        rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I]
        simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
      rw [h1, h2]
      push_cast
      ring
    rw [htrig, add_mul, ← Complex.exp_add, ← Complex.exp_add]
    have hzero : -(((t / 2 : ℝ) : ℂ) * Complex.I) + (((t / 2 : ℝ) : ℂ) * Complex.I) = 0 := by ring
    have hadd : (((t / 2 : ℝ) : ℂ) * Complex.I) + (((t / 2 : ℝ) : ℂ) * Complex.I) =
        (t : ℂ) * Complex.I := by push_cast; ring
    rw [hzero, Complex.exp_zero, hadd, add_comm]
  dsimp only [petal]
  rw [mul_pow, mul_pow, hr1, one_mul, hmag, hr2, hcos_exp, add_sub_cancel_left]

private lemma petal_inj_joint {n : ℕ} (hn : 3 ≤ n) :
    ∀ k₁ k₂ : Fin n, ∀ t₁ ∈ Ioo (-Real.pi) Real.pi, ∀ t₂ ∈ Ioo (-Real.pi) Real.pi,
      petal n k₁ t₁ = petal n k₂ t₂ → k₁ = k₂ ∧ t₁ = t₂ := by
  intro k₁ k₂ t₁ ht₁ t₂ ht₂ hEq
  have hpow : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) := by
    rw [← petal_pow hn k₁ ht₁, ← petal_pow hn k₂ ht₂, hEq]
  rw [Complex.exp_eq_exp_iff_exists_int] at hpow
  obtain ⟨m, hm⟩ := hpow
  have htdiff : t₁ - t₂ = (m : ℝ) * (2 * Real.pi) := by
    have hI : ((t₁ - t₂ : ℝ) : ℂ) * Complex.I = ((m : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by
      push_cast
      linear_combination hm
    exact Complex.ofReal_injective <| by
      simpa [Complex.ofReal_mul] using mul_right_cancel₀ Complex.I_ne_zero hI
  have hm_lt : (m : ℝ) < 1 := by
    have : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      rw [← htdiff, one_mul]
      linarith [ht₁.2, ht₂.1]
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by
    have : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by
      rw [← htdiff]
      linarith [ht₁.1, ht₂.2]
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hm0 : m = 0 := by
    have h1 : m < 1 := by exact_mod_cast hm_lt
    have h2 : -1 < m := by exact_mod_cast hm_gt
    omega
  have ht_eq : t₁ = t₂ := by
    rw [hm0, Int.cast_zero, zero_mul] at htdiff
    linarith
  subst ht_eq
  refine ⟨?_, rfl⟩
  have ht2 : t₁ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  have hcos : 0 < Real.cos (t₁ / 2) := Real.cos_pos_of_mem_Ioo ht2
  have hfac_ne : (((2 * Real.cos (t₁ / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
      Complex.exp (((t₁ / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
      (Complex.exp_ne_zero _)
  have hrot_eq : Complex.exp (((2 * Real.pi * (k₁ : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * (k₂ : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    have hEq' :
        Complex.exp (((2 * Real.pi * (k₁ : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) *
          ((((2 * Real.cos (t₁ / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
            Complex.exp (((t₁ / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((2 * Real.pi * (k₂ : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) *
          ((((2 * Real.cos (t₁ / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
            Complex.exp (((t₁ / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
      dsimp only [petal] at hEq
      linear_combination hEq
    exact mul_right_cancel₀ hfac_ne hEq'
  rw [Complex.exp_eq_exp_iff_exists_int] at hrot_eq
  obtain ⟨r, hr⟩ := hrot_eq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkdiff : ((k₁ : ℤ) - (k₂ : ℤ) : ℝ) = (r : ℝ) * (n : ℝ) := by
    have hI : ((2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
        ((r : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by
      calc ((2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I
          = ((2 * Real.pi * (k₁ : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I -
              ((2 * Real.pi * (k₂ : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = (r : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hr
        _ = ((r : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by push_cast; ring
    have hR : 2 * Real.pi * ((k₁ : ℝ) - (k₂ : ℝ)) / (n : ℝ) = (r : ℝ) * (2 * Real.pi) := by
      have hm := mul_right_cancel₀ Complex.I_ne_zero hI
      exact_mod_cast hm
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdiv : (k₁ : ℝ) - (k₂ : ℝ) = (r : ℝ) * (n : ℝ) := by
      field_simp [hn_pos.ne', h2pi] at hR ⊢
      linarith
    exact_mod_cast hdiv
  have hk_lt1 : ((k₁ : ℤ) - (k₂ : ℤ) : ℝ) < (n : ℝ) := by
    have : ((k₁ : ℤ) : ℝ) < (n : ℝ) := by exact_mod_cast k₁.isLt
    have : (0 : ℝ) ≤ (k₂ : ℤ) := by exact_mod_cast Nat.zero_le (k₂ : ℕ)
    linarith
  have hk_gt1 : -(n : ℝ) < ((k₁ : ℤ) - (k₂ : ℤ) : ℝ) := by
    have : ((k₂ : ℤ) : ℝ) < (n : ℝ) := by exact_mod_cast k₂.isLt
    have : (0 : ℝ) ≤ (k₁ : ℤ) := by exact_mod_cast Nat.zero_le (k₁ : ℕ)
    linarith
  have hr_lt : r < 1 := by
    have : (r : ℝ) * (n : ℝ) < 1 * (n : ℝ) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hn_pos.le
  have hr_gt : -1 < r := by
    have : (-1 : ℝ) * (n : ℝ) < (r : ℝ) * (n : ℝ) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hn_pos.le
  have hr0 : r = 0 := by omega
  rw [hr0, Int.cast_zero, zero_mul] at hkdiff
  have hzk : (k₁ : ℤ) = (k₂ : ℤ) := by exact_mod_cast sub_eq_zero.mp hkdiff
  exact Fin.ext (by omega)

private lemma petal_hasDerivAt {n : ℕ} (hn : 3 ≤ n) (k : Fin n) {t : ℝ}
    (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    HasDerivAt (petal n k)
      (Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) *
        ((((1 / (n : ℝ)) * (2 * Real.cos (t / 2)) ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) *
          Complex.I * Complex.exp (((t / 2 + t / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I))) t := by
  have ht2 : t / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ht2
  have h2cos_ne : 2 * Real.cos (t / 2) ≠ 0 := (mul_pos two_pos hcos).ne'
  have hcos_d : HasDerivAt (fun s : ℝ => 2 * Real.cos (s / 2)) (-Real.sin (t / 2)) t := by
    have h1 := (Real.hasDerivAt_cos (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    exact (h1.const_mul 2).congr_deriv (by ring)
  have hmag_d : HasDerivAt (fun s : ℝ => (2 * Real.cos (s / 2)) ^ (1 / (n : ℝ)))
      ((1 / (n : ℝ)) * (2 * Real.cos (t / 2)) ^ (1 / (n : ℝ) - 1) * (-Real.sin (t / 2))) t :=
    (hcos_d.rpow_const (p := 1 / (n : ℝ)) (Or.inl h2cos_ne)).congr_deriv (by ring)
  have hmag_c : HasDerivAt (fun s : ℝ => (((2 * Real.cos (s / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ))
      ((((1 / (n : ℝ)) * (2 * Real.cos (t / 2)) ^ (1 / (n : ℝ) - 1) * (-Real.sin (t / 2)) : ℝ) : ℂ)) t :=
    hmag_d.ofReal_comp
  have hphase_d : HasDerivAt (fun s : ℝ => Complex.exp (((s / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((t / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) *
        ((((1 / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I))) t := by
    have hlin : HasDerivAt (fun s : ℝ => ((s / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I)
        (((1 / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) t := by
      have h1 := ((hasDerivAt_id t).div_const (2 * (n : ℝ))).ofReal_comp
      simpa using h1.mul_const Complex.I
    exact hlin.cexp
  have hprod := (hmag_c.mul hphase_d).const_mul
    (Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I))
  have heq_fn : petal n k = fun y =>
      Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) *
        (((fun s => (((2 * Real.cos (s / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ)) *
          (fun s => Complex.exp (((s / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I))) y) := by
    ext y
    dsimp [petal, Pi.mul_apply]
    ring
  rw [heq_fn]
  refine hprod.congr_deriv ?_
  have hrpow : (2 * Real.cos (t / 2)) ^ (1 / (n : ℝ)) =
      (2 * Real.cos (t / 2)) ^ (1 / (n : ℝ) - 1) * (2 * Real.cos (t / 2)) := by
    conv_lhs => rw [show (1 / (n : ℝ)) = (1 / (n : ℝ) - 1) + 1 by ring, Real.rpow_add (by positivity),
      Real.rpow_one]
  have hexp_split : Complex.exp (((t / 2 + t / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (((Real.cos (t / 2) : ℝ) : ℂ) + ((Real.sin (t / 2) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_ofReal_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp_split, hrpow]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hn_ne]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma lemniscate_eq_petals {n : ℕ} (hn : 3 ≤ n) :
    Erdos114.lemniscate (X ^ n - 1) =
      {0} ∪ ⋃ m : ℕ, ⋃ k : Fin n,
        petal n k '' Icc (-Real.pi + Real.pi / ((m : ℝ) + 3)) (Real.pi - Real.pi / ((m : ℝ) + 3)) := by
  ext z
  simp only [Erdos114.lemniscate, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_iUnion, Set.mem_image, eval_sub, eval_pow, eval_X, eval_one]
  constructor
  · intro hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      set w : ℂ := z ^ n - 1
      have hw_norm : ‖w‖ = 1 := hz
      have hw_ne : w ≠ -1 := by
        intro h1
        have hzn0 : z ^ n = 0 := by linear_combination h1
        exact hz0 ((pow_eq_zero_iff (by omega : n ≠ 0)).mp hzn0)
      set t : ℝ := Complex.arg w
      have ht_mem : t ∈ Ioo (-Real.pi) Real.pi := by
        have hle := Complex.neg_pi_lt_arg w
        have hri := Complex.arg_le_pi w
        have hne_pi : t ≠ Real.pi := fun h => hw_ne (by
          rw [← Complex.norm_mul_exp_arg_mul_I w, hw_norm, Complex.ofReal_one, one_mul]
          simp [t, h, Complex.exp_pi_mul_I])
        exact ⟨hle, lt_of_le_of_ne hri hne_pi⟩
      have hw_exp : w = Complex.exp ((t : ℂ) * Complex.I) := by
        have h := Complex.norm_mul_exp_arg_mul_I w
        rw [hw_norm, Complex.ofReal_one, one_mul] at h
        exact h.symm
      have hgap : 0 < min (t + Real.pi) (Real.pi - t) :=
        lt_min (by linarith [ht_mem.1]) (by linarith [ht_mem.2])
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < min (t + Real.pi) (Real.pi - t) / Real.pi by
        exact div_pos hgap Real.pi_pos)
      have hpi_gap : Real.pi / ((m : ℝ) + 3) ≤ min (t + Real.pi) (Real.pi - t) := by
        have h1 : (1 : ℝ) / ((m : ℝ) + 3) ≤ 1 / ((m : ℝ) + 1) := by gcongr; linarith
        have h2 : Real.pi * (1 / ((m : ℝ) + 3)) ≤ Real.pi * (min (t + Real.pi) (Real.pi - t) / Real.pi) :=
          mul_le_mul_of_nonneg_left (h1.trans hm.le) Real.pi_pos.le
        rw [mul_div_cancel₀ _ Real.pi_pos.ne', mul_one_div] at h2
        exact h2
      have ht_icc : t ∈ Icc (-Real.pi + Real.pi / ((m : ℝ) + 3)) (Real.pi - Real.pi / ((m : ℝ) + 3)) :=
        ⟨by linarith [hpi_gap.trans (min_le_left _ _)], by linarith [hpi_gap.trans (min_le_right _ _)]⟩
      let u0 : ℂ := Complex.exp (((0 : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.cos (t / 2)) ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((t / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I)
      have hu0_eq : u0 = petal n ⟨0, by omega⟩ t := by simp [petal, u0]
      have hu0_pow : u0 ^ n = 1 + w := by
        have hp := petal_pow hn ⟨0, by omega⟩ ht_mem
        rw [← hu0_eq, ← hw_exp] at hp
        linear_combination hp
      have hu0_ne : u0 ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega)] at hu0_pow
        exact hw_ne (by linear_combination -hu0_pow)
      have hratio_pow : (z / u0) ^ n = 1 := by
        rw [div_pow, hu0_pow]
        have hzn : z ^ n = 1 + w := by dsimp [w]; ring
        rw [hzn, div_self (fun h => hw_ne (by linear_combination h))]
      set α : ℝ := Complex.arg (z / u0)
      have hratio_norm : ‖z / u0‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (n := n) (norm_nonneg _) (by omega)).mp <| by
          rw [← norm_pow, hratio_pow, norm_one]
      have hratio_exp : z / u0 = Complex.exp ((α : ℂ) * Complex.I) := by
        have h := Complex.norm_mul_exp_arg_mul_I (z / u0)
        rw [hratio_norm, Complex.ofReal_one, one_mul] at h
        exact h.symm
      have hexp_n : Complex.exp (((n : ℝ) * α : ℂ) * Complex.I) = 1 := by
        calc Complex.exp (((n : ℝ) * α : ℂ) * Complex.I)
            = (Complex.exp ((α : ℂ) * Complex.I)) ^ n := by
              rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
          _ = (z / u0) ^ n := by rw [← hratio_exp]
          _ = 1 := hratio_pow
      rw [Complex.exp_eq_one_iff] at hexp_n
      obtain ⟨r, hr⟩ := hexp_n
      have hα : α = (r : ℝ) * (2 * Real.pi / (n : ℝ)) := by
        have hI : ((n : ℝ) * α : ℂ) * Complex.I = ((r : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by
          calc ((n : ℝ) * α : ℂ) * Complex.I
              = (r : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hr
            _ = ((r : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by push_cast; ring
        have hR : (n : ℝ) * α = (r : ℝ) * (2 * Real.pi) := by
          exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hI
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn_ne] at hR ⊢
        exact hR
      let kint : ℤ := r % (n : ℤ)
      have hkint_nonneg : 0 ≤ kint := Int.emod_nonneg r (by omega)
      have hkint_lt : kint < (n : ℤ) := Int.emod_lt_of_pos r (by omega)
      let k : Fin n := ⟨kint.toNat, by omega⟩
      have hratio_k : Complex.exp ((α : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
        have hkr : (k : ℤ) = kint := Int.toNat_of_nonneg hkint_nonneg
        have hq : ∃ q : ℤ, r - (k : ℤ) = (n : ℤ) * q := by
          refine ⟨r / (n : ℤ), ?_⟩
          rw [hkr]
          have hdiv : (n : ℤ) * (r / (n : ℤ)) + r % (n : ℤ) = r := Int.mul_ediv_add_emod r (n : ℤ)
          linarith
        obtain ⟨q, hq⟩ := hq
        rw [Complex.exp_eq_exp_iff_exists_int]
        refine ⟨q, ?_⟩
        rw [hα]
        have hn0' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hq' : (r : ℝ) - ((k : ℕ) : ℝ) = (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
        have hdiffR : (r : ℝ) * (2 * Real.pi / (n : ℝ)) - 2 * Real.pi * ((k : ℕ) : ℝ) / (n : ℝ) =
            (q : ℝ) * (2 * Real.pi) := by
          calc (r : ℝ) * (2 * Real.pi / (n : ℝ)) - 2 * Real.pi * ((k : ℕ) : ℝ) / (n : ℝ)
              = ((r : ℝ) - ((k : ℕ) : ℝ)) * (2 * Real.pi / (n : ℝ)) := by ring
            _ = ((n : ℝ) * (q : ℝ)) * (2 * Real.pi / (n : ℝ)) := by rw [hq']
            _ = (q : ℝ) * (2 * Real.pi) := by field_simp [hn0']
        have hre_eq : (r : ℝ) * (2 * Real.pi / (n : ℝ)) =
            2 * Real.pi * ((k : ℕ) : ℝ) / (n : ℝ) + (q : ℝ) * (2 * Real.pi) := by linarith
        rw [hre_eq]
        push_cast
        ring
      refine ⟨m, k, t, ht_icc, ?_⟩
      have hz_eq : z = (z / u0) * u0 := (div_mul_cancel₀ z hu0_ne).symm
      rw [hz_eq, hratio_exp, hratio_k]
      dsimp only [u0, petal]
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, one_mul]
      ring
  · rintro (rfl | ⟨m, k, t, ht, rfl⟩)
    · rw [zero_pow (by omega), zero_sub, norm_neg, norm_one]
    · have hm_pos : 0 < Real.pi / ((m : ℝ) + 3) := div_pos Real.pi_pos (by positivity)
      have ht_oo : t ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [petal_pow hn k ht_oo, Complex.norm_exp_ofReal_mul_I]

private lemma model_cos_integral_eq {n : ℕ} (hn : 3 ≤ n) :
    let x : ℝ := 1 / (n : ℝ)
    let a : ℝ := (1 + x) / 2
    IntegrableOn (fun θ : ℝ => (2 * Real.cos θ) ^ (x - 1)) (Ioo 0 (Real.pi / 2)) ∧
      4 * ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), (2 * Real.cos θ) ^ (x - 1) =
        2 * Real.pi * Real.Gamma x / Real.Gamma a ^ 2 := by
  intro x a
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_half : 0 < x / 2 := by positivity
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let f : ℝ → ℝ := fun θ => Real.sin θ ^ 2
  let f' : ℝ → ℝ := fun θ => 2 * Real.sin θ * Real.cos θ
  have hf_deriv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivWithinAt f (f' θ) (Ioo 0 (Real.pi / 2)) θ := by
    intro θ _
    have h := (Real.hasDerivAt_sin θ).pow 2
    exact (h.congr_deriv (by dsimp [f']; ring)).hasDerivWithinAt
  have hf_mono : MonotoneOn f (Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hle
    have hs1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_mem_Icc ⟨hθ₁.1.le, by linarith [hθ₁.2, Real.pi_pos]⟩
    have hs_le : Real.sin θ₁ ≤ Real.sin θ₂ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ₁.1, Real.pi_pos]) hθ₂.2.le hle
    exact pow_le_pow_left₀ hs1 hs_le 2
  have hf_img : f '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo 0 1 := by
    ext s
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hθ_mem : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_mem
      have hsq1 : Real.sin θ ^ 2 < 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hcos_pos]
      exact ⟨sq_pos_of_pos hsin_pos, hsq1⟩
    · rintro ⟨hs0, hs1⟩
      refine ⟨Real.arcsin (Real.sqrt s), ?_, ?_⟩
      · have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
        have hsqrt_lt : Real.sqrt s < 1 := by simpa using Real.sqrt_lt_sqrt hs0.le hs1
        exact ⟨Real.arcsin_pos.mpr hsqrt_pos, Real.arcsin_lt_pi_div_two.mpr hsqrt_lt⟩
      · dsimp only [f]
        rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr hs1.le),
          Real.sq_sqrt hs0.le]
  let g : ℝ → ℝ := fun s => 2 ^ (x - 1) * (1 / 2 : ℝ) * (s ^ ((1 / 2 : ℝ) - 1) * (1 - s) ^ (x / 2 - 1))
  have hg_int : IntegrableOn g (Ioo 0 1) :=
    ((real_beta_integrable (u := 1 / 2) (v := x / 2) (by norm_num) hx_half).const_mul _)
  have hcomp_eq : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), f' θ • g (f θ) = (2 * Real.cos θ) ^ (x - 1) := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hθ_mem : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_mem
    have h1_sin : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hs1 : (Real.sin θ ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sin θ)⁻¹ := by
      have hexp : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) - 1) = -1 := by push_cast; ring
      rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin_pos.le, hexp, Real.rpow_neg_one]
    have hs2 : (Real.cos θ ^ 2) ^ (x / 2 - 1) = Real.cos θ ^ (x - 2) := by
      rw [← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hcos_pos.le]
      congr 1; ring
    have hcos_mul : Real.cos θ * Real.cos θ ^ (x - 2) = Real.cos θ ^ (x - 1) := by
      conv_rhs => rw [show x - 1 = 1 + (x - 2) by ring, Real.rpow_add hcos_pos, Real.rpow_one]
    dsimp [f', f, g, smul_eq_mul]
    rw [h1_sin, hs1, hs2, Real.mul_rpow two_pos.le hcos_pos.le]
    calc (2 * Real.sin θ * Real.cos θ) * (2 ^ (x - 1) * (1 / 2) * ((Real.sin θ)⁻¹ * Real.cos θ ^ (x - 2)))
        = (Real.sin θ * (Real.sin θ)⁻¹) * (2 * (1 / 2)) * 2 ^ (x - 1) * (Real.cos θ * Real.cos θ ^ (x - 2)) := by
          ring
      _ = 2 ^ (x - 1) * Real.cos θ ^ (x - 1) := by
          rw [mul_inv_cancel₀ hsin_pos.ne', show (2 : ℝ) * (1 / 2) = 1 by norm_num,
            one_mul, one_mul, hcos_mul]
  have hf_int : IntegrableOn (fun θ : ℝ => f' θ • g (f θ)) (Ioo (0 : ℝ) (Real.pi / 2)) :=
    (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      hf_deriv hf_mono g).mp (hf_img ▸ hg_int)
  have hcos_int : IntegrableOn (fun θ : ℝ => (2 * Real.cos θ) ^ (x - 1)) (Ioo (0 : ℝ) (Real.pi / 2)) :=
    hf_int.congr_fun (fun θ hθ => hcomp_eq θ hθ) measurableSet_Ioo
  refine ⟨hcos_int, ?_⟩
  have hcov := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hf_deriv hf_mono g
  rw [hf_img] at hcov
  have hcos_cov : ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), (2 * Real.cos θ) ^ (x - 1) =
      ∫ s in Ioo (0 : ℝ) 1, g s := by
    have heq1 : ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), (2 * Real.cos θ) ^ (x - 1) =
        ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), f' θ • g (f θ) :=
      setIntegral_congr_fun measurableSet_Ioo fun θ hθ => (hcomp_eq θ hθ).symm
    rw [heq1, ← hcov]
  rw [hcos_cov]
  dsimp only [g]
  rw [integral_const_mul, real_beta_eq (by norm_num) hx_half]
  have hsum_half : (1 / 2 : ℝ) + x / 2 = a := by dsimp [a]; ring
  have hdup := Real.Gamma_mul_Gamma_add_half (x / 2)
  have hadd_half : x / 2 + 1 / 2 = a := by dsimp [a]; ring
  have htwo_x : 2 * (x / 2) = x := by ring
  rw [hadd_half, htwo_x] at hdup
  have ha_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
  have hgamma_half : Real.Gamma (1 / 2 : ℝ) = √Real.pi := Real.Gamma_one_half_eq
  rw [hsum_half, hgamma_half]
  have htwo_pow : (2 : ℝ) ^ (x - 1) * (2 : ℝ) ^ (1 - x) = 1 := by
    rw [← Real.rpow_add two_pos, show (x - 1) + (1 - x) = 0 by ring, Real.rpow_zero]
  have hsqrt_sq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  calc 4 * (2 ^ (x - 1) * (1 / 2) * (√Real.pi * Real.Gamma (x / 2) / Real.Gamma a))
      = 2 * 2 ^ (x - 1) * √Real.pi * (Real.Gamma (x / 2) * Real.Gamma a) / Real.Gamma a ^ 2 := by
        field_simp [ha_ne]; ring
    _ = 2 * 2 ^ (x - 1) * √Real.pi * (Real.Gamma x * (2 : ℝ) ^ (1 - x) * √Real.pi) / Real.Gamma a ^ 2 := by
        rw [hdup]
    _ = 2 * (2 ^ (x - 1) * (2 : ℝ) ^ (1 - x)) * (√Real.pi * √Real.pi) * Real.Gamma x / Real.Gamma a ^ 2 := by
        ring
    _ = 2 * Real.pi * Real.Gamma x / Real.Gamma a ^ 2 := by
        rw [htwo_pow, mul_one, hsqrt_sq]

private lemma model_lemniscate_length_eq {n : ℕ} (hn : 3 ≤ n) :
    let x : ℝ := 1 / (n : ℝ)
    let a : ℝ := (1 + x) / 2
    (Erdos114.lemniscateLength (X ^ n - 1)).toReal =
      2 * Real.pi * Real.Gamma x / Real.Gamma a ^ 2 := by
  intro x a
  obtain ⟨hcos_int, hcos_val⟩ := model_cos_integral_eq hn
  let ε : ℕ → ℝ := fun m => Real.pi / ((m : ℝ) + 3)
  let A : ℕ → Fin n → Set ℂ := fun m k =>
    petal n k '' Icc (-Real.pi + ε m) (Real.pi - ε m)
  have hmono_ε : ∀ {m₁ m₂}, m₁ ≤ m₂ → ε m₂ ≤ ε m₁ := fun {m₁ m₂} hm => by
    dsimp [ε]
    gcongr
  have hmono_A : Monotone fun m => ⋃ k : Fin n, A m k := by
    intro m₁ m₂ hm z hz
    simp only [mem_iUnion, A] at hz ⊢
    obtain ⟨k, t, ht, rfl⟩ := hz
    have hε := hmono_ε hm
    exact ⟨k, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  have hcov : Erdos114.lemniscate (X ^ n - 1) = {0} ∪ ⋃ m : ℕ, ⋃ k : Fin n, A m k :=
    lemniscate_eq_petals hn
  have h0_zero : (μH[1] : Measure ℂ) ({0} : Set ℂ) = 0 :=
    hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton 0)
  have hlen_iSup : Erdos114.lemniscateLength (X ^ n - 1) =
      ⨆ m : ℕ, (μH[1] : Measure ℂ) (⋃ k : Fin n, A m k) := by
    unfold Erdos114.lemniscateLength
    rw [hcov]
    have hle : (μH[1] : Measure ℂ) ({0} ∪ ⋃ m : ℕ, ⋃ k : Fin n, A m k) ≤
        (μH[1] : Measure ℂ) (⋃ m : ℕ, ⋃ k : Fin n, A m k) := by
      calc (μH[1] : Measure ℂ) ({0} ∪ ⋃ m : ℕ, ⋃ k : Fin n, A m k)
          ≤ (μH[1] : Measure ℂ) {0} + (μH[1] : Measure ℂ) (⋃ m : ℕ, ⋃ k : Fin n, A m k) :=
            measure_union_le _ _
        _ = _ := by rw [h0_zero, zero_add]
    have hge : (μH[1] : Measure ℂ) (⋃ m : ℕ, ⋃ k : Fin n, A m k) ≤
        (μH[1] : Measure ℂ) ({0} ∪ ⋃ m : ℕ, ⋃ k : Fin n, A m k) :=
      measure_mono subset_union_right
    rw [le_antisymm hle hge, hmono_A.measure_iUnion]
  have hm_eq : ∀ m : ℕ,
      (μH[1] : Measure ℂ) (⋃ k : Fin n, A m k) =
        ∫⁻ t in Ioo (-Real.pi + ε m) (Real.pi - ε m),
          ENNReal.ofReal ((2 * Real.cos (t / 2)) ^ (x - 1)) := by
    intro m
    have hε_pos : 0 < ε m := div_pos Real.pi_pos (by positivity)
    have hsub_oo : Icc (-Real.pi + ε m) (Real.pi - ε m) ⊆ Ioo (-Real.pi) Real.pi := fun t ht =>
      ⟨by linarith [ht.1, hε_pos], by linarith [ht.2, hε_pos]⟩
    have hle_end : -Real.pi + ε m ≤ Real.pi - ε m := by
      have hε_le : ε m ≤ Real.pi / 3 := by
        dsimp [ε]
        have h3 : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
      linarith [Real.pi_pos, hε_le]
    have hmeas : ∀ k : Fin n, MeasurableSet (A m k) := fun k => by
      have hcont : ContinuousOn (petal n k) (Icc (-Real.pi + ε m) (Real.pi - ε m)) := fun t ht =>
        (petal_hasDerivAt hn k (hsub_oo ht)).continuousAt.continuousWithinAt
      exact (isCompact_Icc.image_of_continuousOn hcont).measurableSet
    have hdisj : Pairwise fun k₁ k₂ : Fin n => Disjoint (A m k₁) (A m k₂) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      exact hne ((petal_inj_joint hn k₁ k₂ t₁ (hsub_oo ht₁) t₂ (hsub_oo ht₂) heq.symm).1)
    rw [measure_iUnion hdisj hmeas]
    have hterm : ∀ k : Fin n, (μH[1] : Measure ℂ) (A m k) =
        ENNReal.ofReal (∫ t in (-Real.pi + ε m)..(Real.pi - ε m),
          x * (2 * Real.cos (t / 2)) ^ (x - 1)) := by
      intro k
      let γ' : ℝ → ℂ := fun t =>
        Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) *
          ((((1 / (n : ℝ)) * (2 * Real.cos (t / 2)) ^ (1 / (n : ℝ) - 1) : ℝ) : ℂ) *
            Complex.I * Complex.exp (((t / 2 + t / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I))
      have hinj : InjOn (petal n k) (Icc (-Real.pi + ε m) (Real.pi - ε m)) := fun t₁ ht₁ t₂ ht₂ heq =>
        (petal_inj_joint hn k k t₁ (hsub_oo ht₁) t₂ (hsub_oo ht₂) heq).2
      have hcont_d : ContinuousOn γ' (Icc (-Real.pi + ε m) (Real.pi - ε m)) := by
        refine ContinuousOn.mul continuousOn_const (((ContinuousOn.mul ?_ continuousOn_const)).mul ?_)
        · refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
          refine continuousOn_const.mul (ContinuousOn.rpow (continuousOn_const.mul
            (Real.continuous_cos.continuousOn.comp (continuousOn_id.div_const 2) (mapsTo_univ _ _)))
            continuousOn_const fun t ht => Or.inl ?_)
          have ht_oo := hsub_oo ht
          have ht2 : t / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ht_oo.1], by linarith [ht_oo.2]⟩
          have hcos := Real.cos_pos_of_mem_Ioo ht2
          exact (mul_pos two_pos hcos).ne'
        · refine Complex.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
          exact (Complex.continuous_ofReal.continuousOn.comp (by fun_prop) (mapsTo_univ _ _)).mul
            continuousOn_const
      rw [hausdorffMeasure_one_image_Icc_eq_integral hle_end hinj
        (fun t ht => petal_hasDerivAt hn k (hsub_oo ht)) hcont_d]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hle_end] at ht
      have hcos_nn : 0 ≤ (2 * Real.cos (t / 2)) ^ (1 / (n : ℝ) - 1) :=
        Real.rpow_nonneg (by
          have ht_oo := hsub_oo ht
          have ht2 : t / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ht_oo.1], by linarith [ht_oo.2]⟩
          have hcos := Real.cos_pos_of_mem_Ioo ht2
          positivity) _
      have hx_nn : 0 ≤ (1 / (n : ℝ)) * (2 * Real.cos (t / 2)) ^ (1 / (n : ℝ) - 1) := by positivity
      dsimp [γ', x]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hx_nn]
    have hsum_k : ∑ _k : Fin n, ENNReal.ofReal (∫ t in (-Real.pi + ε m)..(Real.pi - ε m),
          x * (2 * Real.cos (t / 2)) ^ (x - 1)) =
        (n : ℝ≥0∞) * ENNReal.ofReal (∫ t in (-Real.pi + ε m)..(Real.pi - ε m),
          x * (2 * Real.cos (t / 2)) ^ (x - 1)) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp_rw [hterm]
    rw [tsum_fintype, hsum_k]
    have hcont_g : ContinuousOn (fun t : ℝ => (2 * Real.cos (t / 2)) ^ (x - 1))
        (Icc (-Real.pi + ε m) (Real.pi - ε m)) := by
      refine ContinuousOn.rpow (continuousOn_const.mul (Real.continuous_cos.continuousOn.comp
        (continuousOn_id.div_const 2) (mapsTo_univ _ _))) continuousOn_const fun t ht => Or.inl ?_
      have ht_oo := hsub_oo ht
      exact (mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht_oo.1], by linarith [ht_oo.2]⟩)).ne'
    have hint_g : IntegrableOn (fun t : ℝ => (2 * Real.cos (t / 2)) ^ (x - 1))
        (Ioo (-Real.pi + ε m) (Real.pi - ε m)) :=
      (hcont_g.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hn_cast : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
    rw [hn_cast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← intervalIntegral.integral_const_mul]
    have hsimp : ∫ t in (-Real.pi + ε m)..(Real.pi - ε m),
        (n : ℝ) * (x * (2 * Real.cos (t / 2)) ^ (x - 1)) =
        ∫ t in (-Real.pi + ε m)..(Real.pi - ε m), (2 * Real.cos (t / 2)) ^ (x - 1) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [x]; field_simp [hn_ne]
    rw [hsimp, intervalIntegral.integral_of_le hle_end, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal hint_g]
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht => Real.rpow_nonneg ?_ _
    have ht_oo := hsub_oo (Ioo_subset_Icc_self ht)
    exact (mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht_oo.1], by linarith [ht_oo.2]⟩)).le
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((2 * Real.cos (t / 2)) ^ (x - 1))
  let S : ℕ → Set ℝ := fun m => Ioo (-Real.pi + ε m) (Real.pi - ε m)
  have hS_meas : ∀ m, MeasurableSet (S m) := fun _ => measurableSet_Ioo
  have hg_meas : Measurable g := by fun_prop
  have hS_union : (⋃ m : ℕ, S m) = Ioo (-Real.pi) Real.pi := by
    ext t
    simp only [mem_iUnion, mem_Ioo, S, ε]
    constructor
    · rintro ⟨m, ht1, ht2⟩
      have hm_pos : 0 < Real.pi / ((m : ℝ) + 3) := div_pos Real.pi_pos (by positivity)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ht1, ht2⟩
      have hgap : 0 < min (t + Real.pi) (Real.pi - t) := lt_min (by linarith) (by linarith)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hgap Real.pi_pos)
      have hm_lt : Real.pi / ((m : ℝ) + 3) < min (t + Real.pi) (Real.pi - t) := by
        have h1 : (1 : ℝ) / ((m : ℝ) + 3) < 1 / ((m : ℝ) + 1) := by gcongr; linarith
        have h2 := mul_lt_mul_of_pos_left (h1.trans hm) Real.pi_pos
        rw [mul_div_cancel₀ _ Real.pi_pos.ne', mul_one_div] at h2
        exact h2
      exact ⟨m, by linarith [lt_of_lt_of_le hm_lt (min_le_left _ _)],
        by linarith [lt_of_lt_of_le hm_lt (min_le_right _ _)]⟩
  have hiSup_eq : (⨆ m : ℕ, ∫⁻ t in S m, g t) = ∫⁻ t in Ioo (-Real.pi) Real.pi, g t := by
    have h1 : ∀ m, ∫⁻ t in S m, g t = ∫⁻ t, (S m).indicator g t := fun m =>
      (lintegral_indicator (hS_meas m) g).symm
    have h2 : ∫⁻ t in Ioo (-Real.pi) Real.pi, g t = ∫⁻ t, (Ioo (-Real.pi) Real.pi).indicator g t :=
      (lintegral_indicator measurableSet_Ioo g).symm
    simp_rw [h1, h2]
    have hmono_ind : Monotone fun m => (S m).indicator g := by
      intro m₁ m₂ hm t
      dsimp only
      by_cases ht : t ∈ S m₁
      · have hε := hmono_ε hm
        have ht2 : t ∈ S m₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [indicator_of_mem ht, indicator_of_mem ht2]
      · rw [indicator_of_notMem ht]
        exact bot_le
    rw [← lintegral_iSup (fun m => hg_meas.indicator (hS_meas m)) hmono_ind]
    congr 1
    ext t
    by_cases ht : t ∈ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem ht]
      rw [← hS_union, mem_iUnion] at ht
      obtain ⟨m₀, hm₀⟩ := ht
      refine le_antisymm (iSup_le fun m => ?_) (le_iSup_of_le m₀ (by rw [indicator_of_mem hm₀]))
      by_cases hm : t ∈ S m
      · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm]; exact bot_le
    · rw [indicator_of_notMem ht]
      have hnone : ∀ m, t ∉ S m := fun m hm => ht (hS_union ▸ mem_iUnion.mpr ⟨m, hm⟩)
      simp [hnone]
  have hsplit_oo : ∫⁻ t in Ioo (-Real.pi) Real.pi, g t =
      (∫⁻ t in Ioo (-Real.pi) 0, g t) + (∫⁻ t in Ioo 0 Real.pi, g t) := by
    have hdisj : Disjoint (Ioo (-Real.pi) 0) (Ioo 0 Real.pi) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [ht1.2, ht2.1]
    have hdiff : (Ioo (-Real.pi) Real.pi : Set ℝ) =ᵐ[volume]
        (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi : Set ℝ) := by
      have hsub : Ioo (-Real.pi) Real.pi = (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi) ∪ {0} := by
        ext t
        simp only [mem_Ioo, mem_union, mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_trichotomy t 0 with h | rfl | h
          · exact Or.inl (Or.inl ⟨h1, h⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨h, h2⟩)
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl)
          · exact ⟨h1, by linarith⟩
          · exact ⟨by linarith [Real.pi_pos], h2⟩
          · exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
      rw [hsub]
      exact MeasureTheory.union_ae_eq_left_of_ae_eq_empty
        ((MeasureTheory.ae_eq_empty (μ := volume)).mpr (measure_singleton (0 : ℝ)))
    rw [setLIntegral_congr hdiff, lintegral_union measurableSet_Ioo hdisj]
  have hsymm : ∫⁻ t in Ioo (-Real.pi) 0, g t = ∫⁻ t in Ioo 0 Real.pi, g t := by
    have himg : (fun t : ℝ => -t) '' Ioo 0 Real.pi = Ioo (-Real.pi) 0 := by
      ext t
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨-t, ⟨by linarith, by linarith⟩, neg_neg t⟩
    rw [← himg, lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioo
      (fun t _ => (hasDerivAt_neg t).hasDerivWithinAt) (fun _ _ _ _ h => neg_le_neg h) g]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp [g, neg_div, Real.cos_neg]
  have hscale2 : ∫⁻ t in Ioo 0 Real.pi, g t =
      ENNReal.ofReal 2 * ∫⁻ θ in Ioo 0 (Real.pi / 2), ENNReal.ofReal ((2 * Real.cos θ) ^ (x - 1)) := by
    let sc : ℝ → ℝ := fun θ => 2 * θ
    have himg : sc '' Ioo 0 (Real.pi / 2) = Ioo 0 Real.pi := by
      ext t
      simp only [mem_image, mem_Ioo, sc]
      constructor
      · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨t / 2, ⟨by linarith, by linarith⟩, by ring⟩
    have hsc_d : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivWithinAt sc 2 (Ioo 0 (Real.pi / 2)) θ := fun θ _ => by
      have hd : HasDerivAt sc 2 θ := by
        simpa [sc] using (hasDerivAt_id θ).const_mul (2 : ℝ)
      exact hd.hasDerivWithinAt
    have hsc_m : Measurable (fun θ : ℝ => g (sc θ)) :=
      hg_meas.comp (measurable_const.mul measurable_id)
    rw [← himg, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
      hsc_d (fun _ _ _ _ h => mul_le_mul_of_nonneg_left h two_pos.le) g,
      lintegral_const_mul (ENNReal.ofReal 2) hsc_m]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    simp [g, sc]
  have hcos_nn : ∀ᵐ θ ∂(volume.restrict (Ioo 0 (Real.pi / 2))),
      0 ≤ (2 * Real.cos θ) ^ (x - 1) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun θ hθ => ?_
    have hθ_mem : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    exact Real.rpow_nonneg (mul_pos two_pos (Real.cos_pos_of_mem_Ioo hθ_mem)).le _
  have hfinal_len : Erdos114.lemniscateLength (X ^ n - 1) =
      ENNReal.ofReal (4 * ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), (2 * Real.cos θ) ^ (x - 1)) := by
    rw [hlen_iSup]
    simp_rw [hm_eq]
    rw [hiSup_eq, hsplit_oo, hsymm, ← two_mul, hscale2, ← mul_assoc]
    have h4 : (2 : ℝ≥0∞) * ENNReal.ofReal 2 = ENNReal.ofReal 4 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
      norm_num
    rw [h4, ← ofReal_integral_eq_lintegral_ofReal hcos_int hcos_nn, ← ENNReal.ofReal_mul (by norm_num)]
  have hcos_int_nn : 0 ≤ 4 * ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), (2 * Real.cos θ) ^ (x - 1) := by
    rw [hcos_val]
    have h1 := Real.Gamma_pos_of_pos (by dsimp [x]; positivity : 0 < x)
    have h2 := Real.Gamma_pos_of_pos (by dsimp [a, x]; positivity : 0 < a)
    positivity
  rw [hfinal_len, ENNReal.toReal_ofReal hcos_int_nn, hcos_val]

end ModelLength

-- ============================================================================
-- Section 3: Hypergeometric series Beta integral & u -> 1^- asymptotic
-- ============================================================================

section HypergeometricLimit

private noncomputable def poch (a : ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)

private lemma poch_nonneg {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : 0 ≤ poch a j := by
  dsimp [poch]
  exact div_nonneg (Finset.prod_nonneg fun i _ => add_nonneg ha (Nat.cast_nonneg i))
    (Nat.cast_nonneg _)

private lemma poch_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : ℕ) : poch a j ≤ 1 := by
  dsimp [poch]
  rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos j))]
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
    have hstep : a + (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.range k, (a + (i : ℝ)) :=
      Finset.prod_nonneg fun i _ => add_nonneg ha0 (Nat.cast_nonneg i)
    calc (∏ i ∈ Finset.range k, (a + (i : ℝ))) * (a + (k : ℝ))
        ≤ (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) :=
          mul_le_mul ih hstep (add_nonneg ha0 (Nat.cast_nonneg k)) (Nat.cast_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := mul_comm _ _

private lemma poch_eq_choose (a : ℝ) (j : ℕ) :
    poch a j = Ring.choose (a + (j : ℝ) - 1) j := by
  rw [Ring.choose_eq_smul, smul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer]
  have heval : (ascPochhammer ℝ j).eval a = ∏ i ∈ Finset.range j, (a + (i : ℝ)) := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, Finset.prod_range_succ]
  have harg : a + (j : ℝ) - 1 - (j : ℝ) + 1 = a := by ring
  rw [harg, Polynomial.ascPochhammer_smeval_eq_eval, heval, poch, div_eq_inv_mul]

private lemma binomial_hasSum (a : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun j : ℕ => poch a j * y ^ j) ((1 - y) ^ (-a)) := by
  have hfps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a
  have hy_ball : y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_one_iff]
    exact show ‖y‖₊ < 1 from by simpa [← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs] using hy
  have hsum := hfps.hasSum hy_ball
  simp only [zero_add, FormalMultilinearSeries.ofScalars, ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, ContinuousMultilinearMap.mkPiRing_apply,
    smul_eq_mul, List.ofFn_const, List.prod_replicate, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hsum
  have h1y_pos : 0 < 1 - y := by linarith [(abs_lt.mp hy).2]
  have hrhs : 1 / (1 - y) ^ a = (1 - y) ^ (-a) := by rw [one_div, Real.rpow_neg h1y_pos.le]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun j => ?_
  rw [poch_eq_choose]

private lemma poch_mul_gamma {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (∏ i ∈ Finset.range j, (a + (i : ℝ))) * Real.Gamma a = Real.Gamma (a + (j : ℝ)) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hak : a + (k : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)).ne'
    rw [Finset.prod_range_succ, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one hak, mul_comm]

private lemma poch_eq_beta_lintegral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (j : ℕ) :
    ENNReal.ofReal (Real.Gamma a * Real.Gamma b) * ENNReal.ofReal (poch a j) =
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - s) ^ j) := by
  have haj_pos : 0 < a + (j : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg j)
  have hbeta := real_beta_eq hb haj_pos
  have hsum_abj : b + (a + (j : ℝ)) = (j : ℝ) + 1 := by linarith
  have hgamma_j : Real.Gamma (b + (a + (j : ℝ))) = (j.factorial : ℝ) := by
    rw [hsum_abj, Real.Gamma_nat_eq_factorial]
  have hgamma_a : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hval : ∫ s in Ioo (0 : ℝ) 1, s ^ (b - 1) * (1 - s) ^ (a + (j : ℝ) - 1) =
      (Real.Gamma a * Real.Gamma b) * poch a j := by
    rw [hbeta, hgamma_j, ← poch_mul_gamma ha j, poch]
    field_simp [hgamma_a]
  have hint : IntegrableOn (fun s : ℝ => (1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - s) ^ j) (Ioo 0 1) := by
    refine (real_beta_integrable hb haj_pos).congr_fun ?_ measurableSet_Ioo
    intro s hs
    dsimp only
    rw [show a + (j : ℝ) - 1 = (a - 1) + (j : ℝ) by ring, Real.rpow_add (sub_pos.mpr hs.2),
      Real.rpow_natCast]
    ring
  have hcongr : ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - s) ^ j =
      ∫ s in Ioo (0 : ℝ) 1, s ^ (b - 1) * (1 - s) ^ (a + (j : ℝ) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [show a + (j : ℝ) - 1 = (a - 1) + (j : ℝ) by ring, Real.rpow_add (sub_pos.mpr hs.2),
      Real.rpow_natCast]
    ring
  rw [← hcongr] at hval
  have hnn : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      0 ≤ (1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - s) ^ j := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun s hs =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        (Real.rpow_nonneg hs.1.le _)) (pow_nonneg (sub_pos.mpr hs.2).le j)
  have hga_nn : 0 ≤ Real.Gamma a * Real.Gamma b :=
    mul_nonneg (Real.Gamma_pos_of_pos ha).le (Real.Gamma_pos_of_pos hb).le
  rw [← ENNReal.ofReal_mul hga_nn, ← hval, ofReal_integral_eq_lintegral_ofReal hint hnn]

private lemma hypergeom_eq_integral {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (hab : a + b = 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∑' j : ℕ, poch a j ^ 2 * u ^ j =
      (Real.Gamma a * Real.Gamma b)⁻¹ *
        ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a) := by
  have hsum_target : Summable (fun j : ℕ => poch a j ^ 2 * u ^ j) := by
    refine (summable_geometric_of_lt_one hu.1.le hu.2).of_nonneg_of_le
      (fun j => mul_nonneg (sq_nonneg _) (pow_nonneg hu.1.le j)) fun j => ?_
    have hp1 : poch a j ^ 2 ≤ 1 := by
      have hp0 := poch_nonneg ha.le j
      have hp_le := poch_le_one ha.le ha1 j
      nlinarith
    exact mul_le_of_le_one_left (pow_nonneg hu.1.le j) hp1
  have hga_pos : 0 < Real.Gamma a * Real.Gamma b :=
    mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)
  let F : ℕ → ℝ → ℝ≥0∞ := fun j s =>
    ENNReal.ofReal (poch a j * u ^ j) * ENNReal.ofReal ((1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - s) ^ j)
  have hF_meas : ∀ j : ℕ, AEMeasurable (F j) (volume.restrict (Ioo (0 : ℝ) 1)) := fun j =>
    ((ENNReal.continuous_ofReal.measurable.comp
      ((((continuous_const.sub continuous_id).measurable.pow_const (a - 1)).mul
        (measurable_id.pow_const (b - 1))).mul
        ((continuous_const.sub continuous_id).measurable.pow_const j))).const_mul _).aemeasurable
  have htsum_point : ∀ s ∈ Ioo (0 : ℝ) 1,
      (∑' j : ℕ, F j s) = ENNReal.ofReal ((1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a)) := by
    intro s hs
    have hy_lt : |u * (1 - s)| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hu.1.le (sub_pos.mpr hs.2).le)]
      nlinarith [hu.1, hu.2, hs.1, hs.2]
    have hbin := binomial_hasSum a hy_lt
    have h1y : 1 - u * (1 - s) = 1 - u + u * s := by ring
    rw [h1y] at hbin
    have hw_nn : 0 ≤ (1 - s) ^ (a - 1) * s ^ (b - 1) :=
      mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.rpow_nonneg hs.1.le _)
    have hF_eq : ∀ j : ℕ, F j s =
        ENNReal.ofReal ((1 - s) ^ (a - 1) * s ^ (b - 1)) * ENNReal.ofReal (poch a j * (u * (1 - s)) ^ j) := by
      intro j
      dsimp only [F]
      rw [← ENNReal.ofReal_mul (mul_nonneg (poch_nonneg ha.le j) (pow_nonneg hu.1.le j)),
        ← ENNReal.ofReal_mul hw_nn, mul_pow]
      congr 1
      ring
    simp_rw [hF_eq, ENNReal.tsum_mul_left]
    have hbin_enn : (∑' j : ℕ, ENNReal.ofReal (poch a j * (u * (1 - s)) ^ j)) =
        ENNReal.ofReal ((1 - u + u * s) ^ (-a)) := by
      rw [← hbin.tsum_eq, ← ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (poch_nonneg ha.le j) (pow_nonneg (mul_nonneg hu.1.le (sub_pos.mpr hs.2).le) j))
        hbin.summable]
    rw [hbin_enn, ← ENNReal.ofReal_mul hw_nn, mul_assoc]
  have hint_rhs : IntegrableOn (fun s : ℝ => (1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a))
      (Ioo 0 1) := by
    have hbeta_symm : IntegrableOn (fun s : ℝ => (1 - s) ^ (a - 1) * s ^ (b - 1)) (Ioo 0 1) :=
      (real_beta_integrable hb ha).congr_fun (fun s _ => mul_comm _ _) measurableSet_Ioo
    refine (hbeta_symm.const_mul ((1 - u) ^ (-a))).mono' ?_ ?_
    · exact ((Measurable.mul (by fun_prop) (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun s hs => ?_
      have h1_le : 1 - u ≤ 1 - u + u * s := by nlinarith [hu.1, hs.1]
      have hpow_le : (1 - u + u * s) ^ (-a) ≤ (1 - u) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hu.2]) h1_le (by linarith)
      have hw_nn : 0 ≤ (1 - s) ^ (a - 1) * s ^ (b - 1) :=
        mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.rpow_nonneg hs.1.le _)
      have htot_nn : 0 ≤ (1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a) :=
        mul_nonneg hw_nn (Real.rpow_nonneg (by linarith [h1_le, hu.2]) _)
      rw [Real.norm_of_nonneg htot_nn]
      calc (1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a)
          ≤ (1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - u) ^ (-a) :=
            mul_le_mul_of_nonneg_left hpow_le hw_nn
        _ = (1 - u) ^ (-a) * ((1 - s) ^ (a - 1) * s ^ (b - 1)) := by ring
  have hrhs_nn : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      0 ≤ (1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun s hs =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg (by nlinarith [hu.1, hu.2, hs.1]) _)
  have hton := lintegral_tsum hF_meas
  have hleft_congr : ∫⁻ s in Ioo (0 : ℝ) 1, (∑' j : ℕ, F j s) =
      ENNReal.ofReal (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo htsum_point,
      ← ofReal_integral_eq_lintegral_ofReal hint_rhs hrhs_nn]
  have hterm_val : ∀ j : ℕ, ∫⁻ s in Ioo (0 : ℝ) 1, F j s =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b) * ENNReal.ofReal (poch a j ^ 2 * u ^ j) := by
    intro j
    dsimp only [F]
    rw [lintegral_const_mul _ (by fun_prop), ← poch_eq_beta_lintegral ha hb hab j, mul_left_comm,
      ← ENNReal.ofReal_mul (mul_nonneg (poch_nonneg ha.le j) (pow_nonneg hu.1.le j))]
    congr 2
    ring
  rw [hleft_congr] at hton
  simp_rw [hterm_val, ENNReal.tsum_mul_left] at hton
  have htsum_enn : (∑' j : ℕ, ENNReal.ofReal (poch a j ^ 2 * u ^ j)) =
      ENNReal.ofReal (∑' j : ℕ, poch a j ^ 2 * u ^ j) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (sq_nonneg _) (pow_nonneg hu.1.le j))
      hsum_target).symm
  rw [htsum_enn, ← ENNReal.ofReal_mul hga_pos.le] at hton
  have heqR : ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a) =
      (Real.Gamma a * Real.Gamma b) * ∑' j : ℕ, poch a j ^ 2 * u ^ j := by
    have h1 := congrArg ENNReal.toReal hton
    rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hrhs_nn),
      ENNReal.toReal_ofReal (mul_nonneg hga_pos.le (tsum_nonneg fun j =>
        mul_nonneg (sq_nonneg _) (pow_nonneg hu.1.le j)))] at h1
  rw [heqR, inv_mul_cancel_left₀ hga_pos.ne']

end HypergeometricLimit

-- ============================================================================
-- Section 4: Asymptotic evaluation as u -> 1^-
-- ============================================================================

section AsymptoticLimit

private lemma beta_tail_integral_eq {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hax : a - x = b) (hab : a + b = 1) :
    IntegrableOn (fun v : ℝ => v ^ (b - 1) * (1 + v) ^ (-a)) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ) , v ^ (b - 1) * (1 + v) ^ (-a) =
        Real.Gamma b * Real.Gamma x / Real.Gamma a := by
  let φ : ℝ → ℝ := fun t => t / (1 - t)
  let φ' : ℝ → ℝ := fun t => (1 - t) ^ (-2 : ℤ)
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Ioo 0 1) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hsub_d : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun s : ℝ => s / (1 - s))
        ((1 * (1 - t) - t * (-1)) / (1 - t) ^ 2) t :=
      (hasDerivAt_id t).div hsub_d h1t
    have hnum : (1 * (1 - t) - t * (-1)) / (1 - t) ^ 2 = (1 - t) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_two, div_eq_mul_inv]
      ring
    rw [hnum] at h1
    exact h1.hasDerivWithinAt
  have hφ_mono : MonotoneOn φ (Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hle
    dsimp [φ]
    have h1 : 0 < 1 - t₁ := sub_pos.mpr ht₁.2
    have h2 : 0 < 1 - t₂ := sub_pos.mpr ht₂.2
    rw [div_le_div_iff₀ h1 h2]
    nlinarith
  have hφ_img : φ '' Ioo (0 : ℝ) 1 = Ioi 0 := by
    ext v
    simp only [mem_image, mem_Ioo, mem_Ioi, φ]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact div_pos h1 (sub_pos.mpr h2)
    · intro hv
      refine ⟨v / (1 + v), ⟨div_pos hv (by positivity), by rw [div_lt_one (by positivity)]; linarith⟩, ?_⟩
      have hv1 : 1 + v ≠ 0 := by positivity
      field_simp [hv1]
      ring
  let g : ℝ → ℝ := fun v => v ^ (b - 1) * (1 + v) ^ (-a)
  have hcomp_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      φ' t • g (φ t) = t ^ (b - 1) * (1 - t) ^ (x - 1) := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have ht_pos : 0 < t := ht.1
    have h1p : 1 + t / (1 - t) = (1 - t)⁻¹ := by
      field_simp [h1t.ne']; ring
    have hpow1 : (t / (1 - t)) ^ (b - 1) = t ^ (b - 1) * (1 - t) ^ (1 - b) := by
      rw [Real.div_rpow ht_pos.le h1t.le, div_eq_mul_inv, ← Real.rpow_neg h1t.le, neg_sub]
    have hpow2 : ((1 - t)⁻¹) ^ (-a) = (1 - t) ^ a := by
      rw [← Real.rpow_neg_one, ← Real.rpow_mul h1t.le, neg_one_mul, neg_neg]
    dsimp [φ', g, φ, smul_eq_mul]
    rw [h1p, hpow1, hpow2, show (1 - t) ^ (-2 : ℤ) = (1 - t) ^ (-2 : ℝ) by norm_cast]
    have hadd : (1 - b) + a + (-2 : ℝ) = x - 1 := by linarith
    calc (1 - t) ^ (-2 : ℝ) * (t ^ (b - 1) * (1 - t) ^ (1 - b) * (1 - t) ^ a)
        = t ^ (b - 1) * ((1 - t) ^ (1 - b) * (1 - t) ^ a * (1 - t) ^ (-2 : ℝ)) := by ring
      _ = t ^ (b - 1) * (1 - t) ^ (x - 1) := by
          rw [← Real.rpow_add h1t, ← Real.rpow_add h1t, hadd]
  have hint_t : IntegrableOn (fun t : ℝ => φ' t • g (φ t)) (Ioo 0 1) :=
    (real_beta_integrable hb hx).congr_fun (fun t ht => (hcomp_eq t ht).symm) measurableSet_Ioo
  have hint_v : IntegrableOn g (Ioi 0) := by
    rw [← hφ_img]
    exact (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
      hφ_deriv hφ_mono g).mpr hint_t
  refine ⟨hint_v, ?_⟩
  have hcov := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    hφ_deriv hφ_mono g
  rw [hφ_img] at hcov
  rw [hcov]
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, φ' t • g (φ t) =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ (x - 1) :=
    setIntegral_congr_fun measurableSet_Ioo hcomp_eq
  rw [hcongr, real_beta_eq hb hx, show b + x = a by linarith]

private lemma i1_decomposition {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (hax : a - x = b) (hab : a + b = 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∫ s in Ioo (0 : ℝ) 1, s ^ (b - 1) * (1 - u + u * s) ^ (-a) =
      (1 - u) ^ (-x) * u ^ (-b) * (Real.Gamma b * Real.Gamma x / Real.Gamma a) -
        ∫ w in Ioo (0 : ℝ) 1, w ^ (x - 1) * (u + (1 - u) * w) ^ (-a) := by
  obtain ⟨hv_int, hv_val⟩ := beta_tail_integral_eq hx ha hb hax hab
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  have hu_pos : 0 < u := hu.1
  let k : ℝ := u / (1 - u)
  have hk_pos : 0 < k := div_pos hu_pos h1u_pos
  -- Part 1: s = ((1 - u) / u) * v maps (0, k) to (0, 1)
  let φ₁ : ℝ → ℝ := fun v => ((1 - u) / u) * v
  have hφ₁_deriv : ∀ v ∈ Ioo (0 : ℝ) k, HasDerivWithinAt φ₁ ((1 - u) / u) (Ioo 0 k) v := fun v _ =>
    (((hasDerivAt_id v).const_mul ((1 - u) / u)).congr_deriv (by ring)).hasDerivWithinAt
  have hφ₁_mono : MonotoneOn φ₁ (Ioo 0 k) := fun _ _ _ _ hle =>
    mul_le_mul_of_nonneg_left hle (div_nonneg h1u_pos.le hu_pos.le)
  have hφ₁_img : φ₁ '' Ioo 0 k = Ioo 0 1 := by
    ext s
    simp only [mem_image, mem_Ioo, φ₁]
    constructor
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      refine ⟨mul_pos (div_pos h1u_pos hu_pos) h1, ?_⟩
      calc ((1 - u) / u) * v < ((1 - u) / u) * k := mul_lt_mul_of_pos_left h2 (div_pos h1u_pos hu_pos)
        _ = 1 := by dsimp [k]; field_simp [hu_pos.ne', h1u_pos.ne']
    · rintro ⟨h1, h2⟩
      refine ⟨(u / (1 - u)) * s, ⟨mul_pos hk_pos h1, ?_⟩, ?_⟩
      · simpa [k] using mul_lt_mul_of_pos_left h2 hk_pos
      · field_simp [hu_pos.ne', h1u_pos.ne']
  let g₁ : ℝ → ℝ := fun s => s ^ (b - 1) * (1 - u + u * s) ^ (-a)
  have hcov₁ := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    hφ₁_deriv hφ₁_mono g₁
  rw [hφ₁_img] at hcov₁
  have hcomp₁ : ∀ v ∈ Ioo 0 k,
      ((1 - u) / u) • g₁ (φ₁ v) = (1 - u) ^ (-x) * u ^ (-b) * (v ^ (b - 1) * (1 + v) ^ (-a)) := by
    intro v hv
    have hv_pos : 0 < v := hv.1
    have hc_pos : 0 < (1 - u) / u := div_pos h1u_pos hu_pos
    have harg : 1 - u + u * (((1 - u) / u) * v) = (1 - u) * (1 + v) := by
      field_simp [hu_pos.ne']
    dsimp [g₁, φ₁, smul_eq_mul]
    rw [harg, Real.mul_rpow hc_pos.le hv_pos.le, Real.div_rpow h1u_pos.le hu_pos.le,
      Real.mul_rpow h1u_pos.le (by positivity)]
    have hpow_1u : ((1 - u) ^ (b - 1) / u ^ (b - 1)) * ((1 - u) ^ (-a) * (1 + v) ^ (-a)) * ((1 - u) / u) =
        ((1 - u) ^ (b - 1) * (1 - u) ^ (-a) * (1 - u)) * (u ^ (b - 1) * u)⁻¹ * (1 + v) ^ (-a) := by
      ring
    have h1u_exp : (1 - u) ^ (b - 1) * (1 - u) ^ (-a) * (1 - u) = (1 - u) ^ (-x) := by
      conv_rhs => rw [show (-x : ℝ) = (b - 1) + (-a) + 1 by linarith]
      rw [Real.rpow_add h1u_pos, Real.rpow_add h1u_pos, Real.rpow_one]
    have hu_exp : (u ^ (b - 1) * u)⁻¹ = u ^ (-b) := by
      have hu1 : u ^ (b - 1) * u = u ^ b := by
        conv_rhs => rw [show b = (b - 1) + 1 by ring, Real.rpow_add hu_pos, Real.rpow_one]
      rw [hu1, ← Real.rpow_neg hu_pos.le]
    calc ((1 - u) / u) * ((1 - u) ^ (b - 1) / u ^ (b - 1) * v ^ (b - 1) * ((1 - u) ^ (-a) * (1 + v) ^ (-a)))
        = (((1 - u) ^ (b - 1) / u ^ (b - 1)) * ((1 - u) ^ (-a) * (1 + v) ^ (-a)) * ((1 - u) / u)) *
            v ^ (b - 1) := by ring
      _ = (1 - u) ^ (-x) * u ^ (-b) * (v ^ (b - 1) * (1 + v) ^ (-a)) := by
          rw [hpow_1u, h1u_exp, hu_exp]; ring
  rw [hcov₁, setIntegral_congr_fun measurableSet_Ioo hcomp₁, integral_const_mul]
  -- Split Ioi 0 into Ioo 0 k and Ioi k
  have hsplit_v : ∫ v in Ioi (0 : ℝ), v ^ (b - 1) * (1 + v) ^ (-a) =
      (∫ v in Ioo 0 k, v ^ (b - 1) * (1 + v) ^ (-a)) +
        (∫ v in Ioi k, v ^ (b - 1) * (1 + v) ^ (-a)) := by
    have hdisj : Disjoint (Ioo 0 k) (Ioi k) :=
      Set.disjoint_left.mpr fun v hv1 hv2 => by linarith [hv1.2, mem_Ioi.mp hv2]
    have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo 0 k ∪ Ioi k : Set ℝ) := by
      have heq : Ioi (0 : ℝ) = (Ioo 0 k ∪ Ioi k) ∪ {k} := by
        ext v
        simp only [mem_Ioi, mem_Ioo, mem_union, mem_singleton_iff]
        constructor
        · intro hv
          rcases lt_trichotomy v k with h | rfl | h
          · exact Or.inl (Or.inl ⟨hv, h⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr h)
        · rintro ((⟨h1, _⟩ | h1) | rfl)
          · exact h1
          · exact lt_trans hk_pos h1
          · exact hk_pos
      rw [heq]
      exact MeasureTheory.union_ae_eq_left_of_ae_eq_empty
        ((MeasureTheory.ae_eq_empty (μ := volume)).mpr (measure_singleton k))
    rw [setIntegral_congr_set hae,
      setIntegral_union hdisj measurableSet_Ioi (hv_int.mono_set Ioo_subset_Ioi_self)
        (hv_int.mono_set (Ioi_subset_Ioi hk_pos.le))]
  have hIoo_k : ∫ v in Ioo 0 k, v ^ (b - 1) * (1 + v) ^ (-a) =
      (Real.Gamma b * Real.Gamma x / Real.Gamma a) -
        ∫ v in Ioi k, v ^ (b - 1) * (1 + v) ^ (-a) := by
    linarith [hsplit_v, hv_val]
  -- Part 2: v = k / w maps (0, 1) antitone to (k, infty)
  let φ₂ : ℝ → ℝ := fun w => k * w⁻¹
  let φ₂' : ℝ → ℝ := fun w => -k * w ^ (-2 : ℤ)
  have hφ₂_deriv : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ₂ (φ₂' w) (Ioo 0 1) w := fun w hw => by
    have h1 := ((hasDerivAt_inv hw.1.ne').const_mul k)
    have heq : k * (-(w ^ 2)⁻¹) = φ₂' w := by
      dsimp [φ₂']
      rw [zpow_neg, zpow_two]
      ring
    rw [heq] at h1
    exact h1.hasDerivWithinAt
  have hφ₂_anti : AntitoneOn φ₂ (Ioo (0 : ℝ) 1) := fun w₁ hw₁ w₂ hw₂ hle => by
    dsimp [φ₂]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hw₁.1 hle) hk_pos.le
  have hφ₂_img : φ₂ '' Ioo (0 : ℝ) 1 = Ioi k := by
    ext v
    simp only [mem_image, mem_Ioo, mem_Ioi, φ₂]
    constructor
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      have hk1 : k * 1 < k * w⁻¹ := mul_lt_mul_of_pos_left ((one_lt_inv₀ hw0).mpr hw1) hk_pos
      linarith
    · intro hv
      refine ⟨k / v, ⟨div_pos hk_pos (lt_trans hk_pos hv), (div_lt_one (lt_trans hk_pos hv)).mpr hv⟩, ?_⟩
      field_simp [(lt_trans hk_pos hv).ne']
  let g₂ : ℝ → ℝ := fun v => v ^ (b - 1) * (1 + v) ^ (-a)
  have hcov₂ := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioo
    hφ₂_deriv hφ₂_anti g₂
  rw [hφ₂_img] at hcov₂
  have hcomp₂ : ∀ w ∈ Ioo (0 : ℝ) 1,
      (-φ₂' w) • g₂ (φ₂ w) = (1 - u) ^ x * u ^ b * (w ^ (x - 1) * (u + (1 - u) * w) ^ (-a)) := by
    intro w hw
    have hw_pos : 0 < w := hw.1
    have h1w : 0 < 1 - u + u * w := by positivity
    have harg : 1 + k * w⁻¹ = (u + (1 - u) * w) / ((1 - u) * w) := by
      dsimp [k]; field_simp [h1u_pos.ne', hw_pos.ne']; ring
    have hpow1' : (k * w⁻¹) ^ (b - 1) = u ^ (b - 1) * (1 - u) ^ (1 - b) * w ^ (1 - b) := by
      rw [Real.mul_rpow hk_pos.le (inv_nonneg.mpr hw_pos.le),
        show k = u * (1 - u)⁻¹ by dsimp [k]; ring,
        Real.mul_rpow hu_pos.le (inv_nonneg.mpr h1u_pos.le),
        Real.inv_rpow h1u_pos.le, ← Real.rpow_neg h1u_pos.le,
        Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le, neg_sub]
    have hpow2_clean : ((u + (1 - u) * w) / ((1 - u) * w)) ^ (-a) =
        (1 - u) ^ a * w ^ a * (u + (1 - u) * w) ^ (-a) := by
      have huuw : 0 < u + (1 - u) * w := by nlinarith [hu_pos, h1u_pos, hw_pos]
      rw [Real.div_rpow huuw.le (mul_pos h1u_pos hw_pos).le,
        Real.mul_rpow h1u_pos.le hw_pos.le, Real.rpow_neg h1u_pos.le, Real.rpow_neg hw_pos.le]
      field_simp [(Real.rpow_pos_of_pos h1u_pos a).ne', (Real.rpow_pos_of_pos hw_pos a).ne']
    dsimp [φ₂', φ₂, g₂, smul_eq_mul]
    rw [harg, hpow1', hpow2_clean, show -(-k * w ^ (-2 : ℤ)) = (u * (1 - u)⁻¹) * w ^ (-2 : ℝ) by
      simp only [k]
      rw [← Real.rpow_intCast w (-2)]
      push_cast
      ring]
    have h1u_tot : (1 - u)⁻¹ * (1 - u) ^ (1 - b) * (1 - u) ^ a = (1 - u) ^ x := by
      rw [← Real.rpow_neg_one (1 - u), ← Real.rpow_add h1u_pos, ← Real.rpow_add h1u_pos]
      congr 1; linarith
    have hu_tot : u * u ^ (b - 1) = u ^ b := by
      conv_rhs => rw [show b = 1 + (b - 1) by ring, Real.rpow_add hu_pos, Real.rpow_one]
    have hw_tot : w ^ (-2 : ℝ) * w ^ (1 - b) * w ^ a = w ^ (x - 1) := by
      rw [← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]
      congr 1; linarith
    calc (u * (1 - u)⁻¹ * w ^ (-2 : ℝ)) *
          (u ^ (b - 1) * (1 - u) ^ (1 - b) * w ^ (1 - b) *
            ((1 - u) ^ a * w ^ a * (u + (1 - u) * w) ^ (-a)))
        = ((1 - u)⁻¹ * (1 - u) ^ (1 - b) * (1 - u) ^ a) * (u * u ^ (b - 1)) *
            ((w ^ (-2 : ℝ) * w ^ (1 - b) * w ^ a) * (u + (1 - u) * w) ^ (-a)) := by ring
      _ = (1 - u) ^ x * u ^ b * (w ^ (x - 1) * (u + (1 - u) * w) ^ (-a)) := by
          rw [h1u_tot, hu_tot, hw_tot]
  rw [hIoo_k, mul_sub, hcov₂, setIntegral_congr_fun measurableSet_Ioo hcomp₂, integral_const_mul]
  have hpref : (1 - u) ^ (-x) * u ^ (-b) * ((1 - u) ^ x * u ^ b) = 1 := by
    have h1u_cancel : (1 - u) ^ (-x) * (1 - u) ^ x = 1 := by
      rw [← Real.rpow_add h1u_pos, neg_add_cancel, Real.rpow_zero]
    have hu_cancel : u ^ (-b) * u ^ b = 1 := by
      rw [← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero]
    calc (1 - u) ^ (-x) * u ^ (-b) * ((1 - u) ^ x * u ^ b)
        = ((1 - u) ^ (-x) * (1 - u) ^ x) * (u ^ (-b) * u ^ b) := by ring
      _ = 1 := by rw [h1u_cancel, hu_cancel, mul_one]
  rw [← mul_assoc _ ((1 - u) ^ x * u ^ b), hpref, one_mul]

private lemma tendsto_rpow_one_sub_u_cancel {x b : ℝ} (hx : x < 1) (hb : 0 < b) :
    Tendsto (fun u : ℝ => (1 - u) ^ (-x) * (1 - u ^ (-b))) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
  let C : ℝ := b * (1 / 2 : ℝ) ^ (-b - 1)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx
  have hbound : ∀ᶠ u in nhdsWithin (1 : ℝ) (Iio 1),
      ‖(1 - u) ^ (-x) * (1 - u ^ (-b))‖ ≤ C * (1 - u) ^ (1 - x) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have hmvt : ∃ ξ ∈ Ioo u 1, -b * ξ ^ (-b - 1) = ((1 : ℝ) ^ (-b) - u ^ (-b)) / (1 - u) :=
      exists_hasDerivAt_eq_slope (fun t => t ^ (-b)) (fun t => -b * t ^ (-b - 1)) hu.2
        (continuousOn_of_forall_continuousAt fun t ht =>
          (hasDerivAt_rpow_const (Or.inl (by linarith [hu.1, ht.1] : t ≠ 0))).continuousAt)
        fun t ht => hasDerivAt_rpow_const (Or.inl (by linarith [hu.1, ht.1] : t ≠ 0))
    obtain ⟨ξ, hξ, hslope⟩ := hmvt
    rw [Real.one_rpow, eq_div_iff h1u_pos.ne'] at hslope
    replace hslope : 1 - u ^ (-b) = (-b * ξ ^ (-b - 1)) * (1 - u) := hslope.symm
    have hξ_ge : (1 / 2 : ℝ) ≤ ξ := by linarith [hu.1, hξ.1]
    have hpow_le : ξ ^ (-b - 1) ≤ (1 / 2 : ℝ) ^ (-b - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hξ_ge (by linarith)
    have hdiff_le : |1 - u ^ (-b)| ≤ C * (1 - u) := by
      rw [hslope, abs_mul, abs_mul, abs_neg, abs_of_pos hb,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_pos h1u_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hb.le) h1u_pos.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h1u_pos.le _)]
    calc (1 - u) ^ (-x) * |1 - u ^ (-b)|
        ≤ (1 - u) ^ (-x) * (C * (1 - u)) :=
          mul_le_mul_of_nonneg_left hdiff_le (Real.rpow_nonneg h1u_pos.le _)
      _ = C * ((1 - u) ^ (-x) * (1 - u)) := by ring
      _ = C * (1 - u) ^ (1 - x) := by
          congr 1
          conv_rhs => rw [show 1 - x = -x + 1 by ring, Real.rpow_add h1u_pos, Real.rpow_one]
  have hlim : Tendsto (fun u : ℝ => C * (1 - u) ^ (1 - x)) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have h1u : Tendsto (fun u : ℝ => 1 - u) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have hcont : Continuous (fun u : ℝ => 1 - u) := by fun_prop
      simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have hpow := h1u.rpow_const (p := 1 - x) (Or.inr h1x_pos.le)
    rw [Real.zero_rpow h1x_pos.ne'] at hpow
    simpa [mul_zero] using hpow.const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun u => norm_nonneg _) hbound hlim

private lemma tendsto_tail_integral {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Tendsto (fun u : ℝ => ∫ w in Ioo (0 : ℝ) 1, w ^ (x - 1) * (u + (1 - u) * w) ^ (-a))
      (nhdsWithin 1 (Iio 1)) (nhds (1 / x)) := by
  let F : ℝ → ℝ → ℝ := fun u w => w ^ (x - 1) * (u + (1 - u) * w) ^ (-a)
  let bound : ℝ → ℝ := fun w => (1 / 2 : ℝ) ^ (-a) * (w ^ (x - 1) * (1 - w) ^ ((1 : ℝ) - 1))
  have hbound_int : Integrable bound (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (real_beta_integrable hx one_pos).const_mul _
  have hint_tend : Tendsto (fun u : ℝ => ∫ w in Ioo (0 : ℝ) 1, F u w)
      (nhdsWithin 1 (Iio 1)) (nhds (∫ w in Ioo (0 : ℝ) 1, w ^ (x - 1) * (1 - w) ^ ((1 : ℝ) - 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u _
      exact ((Measurable.mul (by fun_prop) (by fun_prop))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun w hw => ?_
      have harg_ge : (1 / 2 : ℝ) ≤ u + (1 - u) * w := by
        nlinarith [hu.1, hu.2, hw.1]
      have hpow_le : (u + (1 - u) * w) ^ (-a) ≤ (1 / 2 : ℝ) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) harg_ge (by linarith)
      have hnn : 0 ≤ F u w := mul_nonneg (Real.rpow_nonneg hw.1.le _)
        (Real.rpow_nonneg (by linarith) _)
      rw [Real.norm_of_nonneg hnn]
      dsimp [F, bound]
      simp only [sub_self, Real.rpow_zero, mul_one]
      calc w ^ (x - 1) * (u + (1 - u) * w) ^ (-a)
          ≤ w ^ (x - 1) * (1 / 2 : ℝ) ^ (-a) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hw.1.le _)
        _ = (1 / 2 : ℝ) ^ (-a) * w ^ (x - 1) := mul_comm _ _
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun w _ => ?_
      simp only [sub_self, Real.rpow_zero, mul_one, F]
      have hlin : Tendsto (fun u : ℝ => u + (1 - u) * w) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
        have hcont_lin : Continuous (fun u : ℝ => u + (1 - u) * w) := by fun_prop
        have h := (hcont_lin.continuousAt (x := (1 : ℝ))).tendsto
        simpa using h.mono_left nhdsWithin_le_nhds
      have hrpow := (hlin.rpow_const (p := -a) (Or.inl one_ne_zero))
      rw [Real.one_rpow] at hrpow
      simpa using (tendsto_const_nhds.mul hrpow)
  have hval_lim : ∫ w in Ioo (0 : ℝ) 1, w ^ (x - 1) * (1 - w) ^ ((1 : ℝ) - 1) = 1 / x := by
    rw [real_beta_eq hx one_pos, Real.Gamma_one, mul_one, show x + (1 : ℝ) = x + 1 from rfl,
      Real.Gamma_add_one hx.ne']
    field_simp [(Real.Gamma_pos_of_pos hx).ne']
  rw [hval_lim] at hint_tend
  exact hint_tend

private lemma g2_uniform_bound {x a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : b ≤ 1)
    (hax : a - x = b) {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ‖((1 - s) ^ (a - 1) - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a)‖ ≤
      ((1 - a) * (1 / 2 : ℝ) ^ (a - 2) * (1 / 2 : ℝ) ^ (-a)) * (s ^ (1 - x - 1) * (1 - s) ^ ((1 : ℝ) - 1)) +
        ((1 / 2 : ℝ) ^ (b - 1) * (1 / 2 : ℝ) ^ (-a) * (1 / 2 : ℝ) ^ (-a)) * (s ^ ((1 : ℝ) - 1) * (1 - s) ^ (a - 1)) := by
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  have hs_pos : 0 < s := hs.1
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have hdenom_ge : s / 2 ≤ 1 - u + u * s := by nlinarith [hu.1, hu.2, hs.1, hs.2]
  have hpow_denom : (1 - u + u * s) ^ (-a) ≤ (1 / 2 : ℝ) ^ (-a) * s ^ (-a) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (z := -a) (half_pos hs_pos) hdenom_ge (by linarith)
    rw [show s / 2 = (1 / 2 : ℝ) * s by ring, Real.mul_rpow (by positivity) hs_pos.le] at h1
    exact h1
  have hdiff_nn : 0 ≤ (1 - s) ^ (a - 1) - 1 := by
    have : (1 : ℝ) ≤ (1 - s) ^ (a - 1) := by
      have h1 : (1 - s) ^ (a - 1) = ((1 - s) ^ (1 - a))⁻¹ := by
        rw [← Real.rpow_neg h1s_pos.le, neg_sub]
      rw [h1, one_le_inv_iff₀]
      exact ⟨Real.rpow_pos_of_pos h1s_pos _, Real.rpow_le_one h1s_pos.le (by linarith) (by linarith)⟩
    linarith
  have htot_nn : 0 ≤ ((1 - s) ^ (a - 1) - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a) :=
    mul_nonneg (mul_nonneg hdiff_nn (Real.rpow_nonneg hs_pos.le _)) (Real.rpow_nonneg (by linarith) _)
  rw [Real.norm_of_nonneg htot_nn]
  rcases le_or_gt s (1 / 2 : ℝ) with hs_le | hs_gt
  · have hderiv_1mt : ∀ t ∈ Icc (0 : ℝ) s,
        HasDerivAt (fun r : ℝ => (1 - r) ^ (a - 1)) (-(a - 1) * (1 - t) ^ (a - 2)) t := fun t ht => by
      have hsub : HasDerivAt (fun r : ℝ => 1 - r) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact (hsub.rpow_const (p := a - 1) (Or.inl (by linarith [ht.2, hs_le] : 1 - t ≠ 0))).congr_deriv (by ring)
    have hmvt : ∃ ξ ∈ Ioo 0 s,
        -(a - 1) * (1 - ξ) ^ (a - 2) = ((1 - s) ^ (a - 1) - (1 - (0 : ℝ)) ^ (a - 1)) / (s - 0) :=
      exists_hasDerivAt_eq_slope (fun r => (1 - r) ^ (a - 1)) (fun r => -(a - 1) * (1 - r) ^ (a - 2))
        hs_pos (continuousOn_of_forall_continuousAt fun t ht => (hderiv_1mt t ht).continuousAt)
        (fun t ht => hderiv_1mt t (Ioo_subset_Icc_self ht))
    obtain ⟨ξ, hξ, hslope⟩ := hmvt
    rw [sub_zero, Real.one_rpow, sub_zero, eq_div_iff hs_pos.ne'] at hslope
    replace hslope : (1 - s) ^ (a - 1) - 1 = (-(a - 1) * (1 - ξ) ^ (a - 2)) * s := hslope.symm
    have h1ξ_ge : (1 / 2 : ℝ) ≤ 1 - ξ := by linarith [hξ.2, hs_le]
    have hpow_ξ : (1 - ξ) ^ (a - 2) ≤ (1 / 2 : ℝ) ^ (a - 2) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h1ξ_ge (by linarith)
    have hdiff_le : (1 - s) ^ (a - 1) - 1 ≤ ((1 - a) * (1 / 2 : ℝ) ^ (a - 2)) * s := by
      rw [hslope, show -(a - 1) = 1 - a by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ξ (by linarith)) hs_pos.le
    have hterm1 : ((1 - s) ^ (a - 1) - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a) ≤
        ((1 - a) * (1 / 2 : ℝ) ^ (a - 2) * (1 / 2 : ℝ) ^ (-a)) *
          (s ^ (1 - x - 1) * (1 - s) ^ ((1 : ℝ) - 1)) := by
      have hs_exp : s * s ^ (b - 1) * s ^ (-a) = s ^ (1 - x - 1) := by
        conv_rhs => rw [show 1 - x - 1 = (1 + (b - 1)) + (-a) by linarith,
          Real.rpow_add hs_pos, Real.rpow_add hs_pos, Real.rpow_one]
      calc ((1 - s) ^ (a - 1) - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a)
          ≤ ((1 - a) * (1 / 2 : ℝ) ^ (a - 2) * s) * s ^ (b - 1) * ((1 / 2 : ℝ) ^ (-a) * s ^ (-a)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hdiff_le (Real.rpow_nonneg hs_pos.le _))
              hpow_denom (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ = ((1 - a) * (1 / 2 : ℝ) ^ (a - 2) * (1 / 2 : ℝ) ^ (-a)) * (s * s ^ (b - 1) * s ^ (-a)) := by ring
        _ = ((1 - a) * (1 / 2 : ℝ) ^ (a - 2) * (1 / 2 : ℝ) ^ (-a)) *
              (s ^ (1 - x - 1) * (1 - s) ^ ((1 : ℝ) - 1)) := by
            rw [hs_exp, sub_self, Real.rpow_zero, mul_one]
    exact le_add_of_le_of_nonneg hterm1 (by positivity)
  · have hsb : s ^ (b - 1) ≤ (1 / 2 : ℝ) ^ (b - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hs_gt.le (by linarith)
    have hsa : s ^ (-a) ≤ (1 / 2 : ℝ) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hs_gt.le (by linarith)
    have hdiff_le : (1 - s) ^ (a - 1) - 1 ≤ (1 - s) ^ (a - 1) := by linarith
    have hterm2 : ((1 - s) ^ (a - 1) - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a) ≤
        ((1 / 2 : ℝ) ^ (b - 1) * (1 / 2 : ℝ) ^ (-a) * (1 / 2 : ℝ) ^ (-a)) *
          (s ^ ((1 : ℝ) - 1) * (1 - s) ^ (a - 1)) := by
      simp only [sub_self, Real.rpow_zero, one_mul]
      calc ((1 - s) ^ (a - 1) - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a)
          ≤ (1 - s) ^ (a - 1) * (1 / 2 : ℝ) ^ (b - 1) * ((1 / 2 : ℝ) ^ (-a) * (1 / 2 : ℝ) ^ (-a)) := by
            refine mul_le_mul (mul_le_mul hdiff_le hsb (Real.rpow_nonneg hs_pos.le _)
              (Real.rpow_nonneg h1s_pos.le _))
              (hpow_denom.trans (mul_le_mul_of_nonneg_left hsa (Real.rpow_nonneg (by norm_num) _)))
              (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ = ((1 / 2 : ℝ) ^ (b - 1) * (1 / 2 : ℝ) ^ (-a) * (1 / 2 : ℝ) ^ (-a)) * (1 - s) ^ (a - 1) := by ring
    exact le_add_of_nonneg_of_le (by positivity) hterm2

private lemma i2_integrable_and_tendsto {x a b : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (ha : 0 < a) (ha1 : a < 1) (hb1 : b ≤ 1) (hax : a - x = b) :
    IntegrableOn (fun s : ℝ => ((1 - s) ^ (a - 1) - 1) * s ^ (-x - 1)) (Ioo 0 1) ∧
      Tendsto (fun u : ℝ => ∫ s in Ioo (0 : ℝ) 1,
          ((1 - s) ^ (a - 1) - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a))
        (nhdsWithin 1 (Iio 1))
        (nhds (∫ s in Ioo (0 : ℝ) 1, ((1 - s) ^ (a - 1) - 1) * s ^ (-x - 1))) := by
  let C₁ : ℝ := (1 - a) * (1 / 2 : ℝ) ^ (a - 2) * (1 / 2 : ℝ) ^ (-a)
  let C₂ : ℝ := (1 / 2 : ℝ) ^ (b - 1) * (1 / 2 : ℝ) ^ (-a) * (1 / 2 : ℝ) ^ (-a)
  let bound : ℝ → ℝ := fun s =>
    C₁ * (s ^ (1 - x - 1) * (1 - s) ^ ((1 : ℝ) - 1)) +
      C₂ * (s ^ ((1 : ℝ) - 1) * (1 - s) ^ (a - 1))
  have hbound_int : IntegrableOn bound (Ioo 0 1) :=
    ((real_beta_integrable (sub_pos.mpr hx1) one_pos).const_mul C₁).add
      ((real_beta_integrable one_pos ha).const_mul C₂)
  have hF_meas : ∀ u ∈ Ioo (1 / 2 : ℝ) 1,
      AEStronglyMeasurable (fun s : ℝ =>
        ((1 - s) ^ (a - 1) - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a))
        (volume.restrict (Ioo 0 1)) := fun u _ =>
    (((Measurable.sub (by fun_prop) measurable_const).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  have hlim_int : IntegrableOn (fun s : ℝ => ((1 - s) ^ (a - 1) - 1) * s ^ (-x - 1)) (Ioo 0 1) := by
    refine hbound_int.mono' ?_ ?_
    · exact ((Measurable.sub (by fun_prop) measurable_const).mul (by fun_prop)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun s hs => ?_
      have hpow_eq : s ^ (-x - 1) = s ^ (b - 1) * (1 - (1 : ℝ) + 1 * s) ^ (-a) := by
        rw [sub_self, zero_add, one_mul, ← Real.rpow_add hs.1]
        congr 1; linarith
      have ht_norm : Tendsto (fun u : ℝ =>
          ‖((1 - s) ^ (a - 1) - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a)‖)
          (nhdsWithin 1 (Iio 1)) (nhds ‖((1 - s) ^ (a - 1) - 1) * s ^ (-x - 1)‖) := by
        have hlin : Tendsto (fun u : ℝ => 1 - u + u * s) (nhdsWithin 1 (Iio 1)) (nhds s) := by
          have hcont_lin : Continuous (fun u : ℝ => 1 - u + u * s) := by fun_prop
          simpa using (hcont_lin.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
        have hr := hlin.rpow_const (p := -a) (Or.inl hs.1.ne')
        have hprod := ((tendsto_const_nhds (x := ((1 - s) ^ (a - 1) - 1) * s ^ (b - 1))).mul hr).norm
        simpa [hpow_eq, sub_self, zero_add, one_mul, mul_assoc] using hprod
      exact le_of_tendsto ht_norm (by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
        exact g2_uniform_bound ha ha1 hb1 hax hu hs)
  refine ⟨hlim_int, ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
    exact hF_meas u hu
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun s hs => g2_uniform_bound ha ha1 hb1 hax hu hs
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs => ?_
    have hpow_eq : s ^ (-x - 1) = s ^ (b - 1) * s ^ (-a) := by
      rw [← Real.rpow_add hs.1]
      congr 1; linarith
    have hlin : Tendsto (fun u : ℝ => 1 - u + u * s) (nhdsWithin 1 (Iio 1)) (nhds s) := by
      have hcont_lin : Continuous (fun u : ℝ => 1 - u + u * s) := by fun_prop
      simpa using (hcont_lin.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have hr := (tendsto_const_nhds (x := ((1 - s) ^ (a - 1) - 1) * s ^ (b - 1))).mul
      (hlin.rpow_const (p := -a) (Or.inl hs.1.ne'))
    simpa [hpow_eq, mul_assoc] using hr

private lemma ibp_exact_identity {x a b : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b ≤ 1) (hax : a - x = b) :
    1 / x - ∫ s in Ioo (0 : ℝ) 1, ((1 - s) ^ (a - 1) - 1) * s ^ (-x - 1) =
      -Real.Gamma (-x) * Real.Gamma a / Real.Gamma b := by
  obtain ⟨hI2_int, _⟩ := i2_integrable_and_tendsto hx hx1 ha ha1 hb1 hax
  have hB1_int : IntegrableOn (fun s : ℝ => (1 - s) ^ (a - 1) * s ^ (-x)) (Ioo 0 1) := by
    refine (real_beta_integrable (sub_pos.mpr hx1) ha).congr_fun ?_ measurableSet_Ioo
    intro s _
    dsimp only
    rw [mul_comm, show (1 - x) - 1 = -x by ring]
  let G : ℝ → ℝ := fun s => -((1 - s) ^ a - 1) * s ^ (-x) / x
  let G' : ℝ → ℝ := fun s =>
    (a / x - 1) * ((1 - s) ^ (a - 1) * s ^ (-x)) + ((1 - s) ^ (a - 1) - 1) * s ^ (-x - 1)
  have hG'_int : IntegrableOn G' (Ioo 0 1) :=
    (hB1_int.const_mul (a / x - 1)).add hI2_int
  have hG_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      ∫ s in Ioo ε 1, G' s = 1 / x - G ε := by
    intro ε hε
    have hε1 : ε ≤ 1 := by linarith [hε.2]
    have hsub : Ioo ε 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo hε.1.le le_rfl
    have hG_cont : ContinuousOn G (Icc ε 1) := by
      refine ContinuousOn.div_const (ContinuousOn.mul (ContinuousOn.neg ?_) ?_) x
      · exact ((continuousOn_const.sub continuousOn_id).rpow_const fun s _ =>
          Or.inr ha.le).sub continuousOn_const
      · exact continuousOn_id.rpow_const fun s hs => Or.inl (by linarith [hε.1, hs.1] : s ≠ 0)
    have hG_deriv : ∀ s ∈ Ioo ε 1, HasDerivAt G (G' s) s := by
      intro s hs
      have hs_pos : 0 < s := lt_trans hε.1 hs.1
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
      have hd1 : HasDerivAt (fun t : ℝ => -((1 - t) ^ a - 1))
          (a * (1 - s) ^ (a - 1)) s := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) s :=
          ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
        have hrpow := hsub.rpow_const (p := a) (Or.inl h1s_pos.ne')
        exact ((hrpow.sub_const (1 : ℝ)).neg).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ => t ^ (-x)) (-x * s ^ (-x - 1)) s :=
        hasDerivAt_rpow_const (Or.inl hs_pos.ne')
      have hdiv := (hd1.mul hd2).div_const x
      have hrpow_a : (1 - s) ^ a = (1 - s) ^ (a - 1) * (1 - s) := by
        conv_lhs => rw [show a = (a - 1) + 1 by ring, Real.rpow_add h1s_pos, Real.rpow_one]
      have hs_pow : s ^ (-x) = s * s ^ (-x - 1) := by
        conv_lhs => rw [show -x = 1 + (-x - 1) by ring, Real.rpow_add hs_pos, Real.rpow_one]
      have hident :
          (a * (1 - s) ^ (a - 1) * s ^ (-x) + -((1 - s) ^ a - 1) * (-x * s ^ (-x - 1))) / x =
          G' s := by
        dsimp [G']
        rw [hrpow_a, hs_pow]
        field_simp [hx.ne']
        ring
      rwa [hident] at hdiv
    have hG'_ioc : IntervalIntegrable G' volume ε 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hε1]
      exact hG'_int.mono_set hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε1 hG_cont hG_deriv hG'_ioc
    have hG_at_1 : G 1 = 1 / x := by
      dsimp [G]
      rw [sub_self, Real.zero_rpow ha.ne', zero_sub, neg_neg, Real.one_rpow, mul_one]
    rw [intervalIntegral.integral_of_le hε1, integral_Ioc_eq_integral_Ioo, hG_at_1] at hftc
    exact hftc
  have hG_eps_tend : Tendsto G (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    let C : ℝ := (a * (1 / 2 : ℝ) ^ (a - 1)) / x
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hbd : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ‖G ε‖ ≤ C * ε ^ (1 - x) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      have hderiv_1mta : ∀ t ∈ Icc (0 : ℝ) ε,
          HasDerivAt (fun r : ℝ => (1 - r) ^ a) (-a * (1 - t) ^ (a - 1)) t := fun t ht => by
        have hsub : HasDerivAt (fun r : ℝ => 1 - r) (-1) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
        exact (hsub.rpow_const (p := a) (Or.inl (by linarith [ht.2, hε.2] : 1 - t ≠ 0))).congr_deriv (by ring)
      have hmvt : ∃ ξ ∈ Ioo 0 ε, -a * (1 - ξ) ^ (a - 1) = ((1 - ε) ^ a - (1 - (0 : ℝ)) ^ a) / (ε - 0) :=
        exists_hasDerivAt_eq_slope (fun r => (1 - r) ^ a) (fun r => -a * (1 - r) ^ (a - 1)) hε.1
          (continuousOn_of_forall_continuousAt fun t ht => (hderiv_1mta t ht).continuousAt)
          (fun t ht => hderiv_1mta t (Ioo_subset_Icc_self ht))
      obtain ⟨ξ, hξ, hslope⟩ := hmvt
      rw [sub_zero, Real.one_rpow, sub_zero, eq_div_iff hε.1.ne'] at hslope
      replace hslope : (1 - ε) ^ a - 1 = (-a * (1 - ξ) ^ (a - 1)) * ε := hslope.symm
      have hpow_ξ : (1 - ξ) ^ (a - 1) ≤ (1 / 2 : ℝ) ^ (a - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hξ.2, hε.2]) (by linarith)
      have hdiff_abs : |(1 - ε) ^ a - 1| ≤ a * (1 / 2 : ℝ) ^ (a - 1) * ε := by
        rw [hslope, abs_mul, abs_mul, abs_neg, abs_of_pos ha,
          abs_of_nonneg (Real.rpow_nonneg (by linarith [hξ.2, hε.2]) _), abs_of_pos hε.1]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ξ ha.le) hε.1.le
      rw [Real.norm_eq_abs]
      dsimp [G, C]
      rw [abs_div, abs_mul, abs_neg, abs_of_pos hx, abs_of_nonneg (Real.rpow_nonneg hε.1.le _)]
      have hpow_eps : ε * ε ^ (-x) = ε ^ (1 - x) := by
        conv_rhs => rw [show 1 - x = 1 + (-x) by ring, Real.rpow_add hε.1, Real.rpow_one]
      calc |(1 - ε) ^ a - 1| * ε ^ (-x) / x
          ≤ (a * (1 / 2 : ℝ) ^ (a - 1) * ε) * ε ^ (-x) / x :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff_abs (Real.rpow_nonneg hε.1.le _)) hx.le
        _ = (a * (1 / 2 : ℝ) ^ (a - 1) / x) * (ε * ε ^ (-x)) := by ring
        _ = (a * (1 / 2 : ℝ) ^ (a - 1) / x) * ε ^ (1 - x) := by rw [hpow_eps]
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
    have hlim_pow : Tendsto (fun ε : ℝ => C * ε ^ (1 - x)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h0 : Tendsto (fun ε : ℝ => ε ^ (1 - x)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have h := (continuousAt_rpow_const (0 : ℝ) (1 - x) (Or.inr h1x_pos.le)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [Real.zero_rpow h1x_pos.ne'] at h
      simpa using h0.const_mul C
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg _) hbd hlim_pow
  have hG'_tend : Tendsto (fun ε : ℝ => ∫ s in Ioo ε 1, G' s)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ s in Ioo (0 : ℝ) 1, G' s)) := by
    have heq_ind : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
        ∫ s in Ioo ε 1, G' s = ∫ s in Ioo (0 : ℝ) 1, (Ioo ε 1).indicator G' s := by
      intro ε hε
      have hsub : Ioo ε 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo hε.1.le le_rfl
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
    have ht : Tendsto (fun ε : ℝ => ∫ s in Ioo (0 : ℝ) 1, (Ioo ε 1).indicator G' s)
        (nhdsWithin 0 (Ioi 0)) (nhds (∫ s in Ioo (0 : ℝ) 1, G' s)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖G' s‖) ?_ ?_ hG'_int.norm ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε _
        exact hG'_int.aestronglyMeasurable.indicator measurableSet_Ioo
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε _
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun s _ => ?_
        by_cases hs : s ∈ Ioo ε 1
        · rw [indicator_of_mem hs]
        · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _
      · rw [ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun s hs => ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hs.1] with ε hε
        exact (Set.indicator_of_mem (show s ∈ Ioo ε 1 from ⟨hε.2, hs.2⟩) G').symm
    exact ht.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      exact (heq_ind ε hε).symm)
  have heq_all : ∫ s in Ioo (0 : ℝ) 1, G' s = 1 / x := by
    have h_rhs : Tendsto (fun ε : ℝ => 1 / x - G ε) (nhdsWithin 0 (Ioi 0)) (nhds (1 / x)) := by
      simpa using tendsto_const_nhds.sub hG_eps_tend
    exact tendsto_nhds_unique hG'_tend (h_rhs.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      exact (hG_eps ε hε).symm))
  have hsplit : ∫ s in Ioo (0 : ℝ) 1, G' s =
      (a / x - 1) * (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (a - 1) * s ^ (-x)) +
        ∫ s in Ioo (0 : ℝ) 1, ((1 - s) ^ (a - 1) - 1) * s ^ (-x - 1) := by
    dsimp [G']
    rw [integral_add (hB1_int.const_mul _) hI2_int, integral_const_mul]
  have hbeta_val : ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (a - 1) * s ^ (-x) =
      Real.Gamma (1 - x) * Real.Gamma a / Real.Gamma (b + 1) := by
    have hcongr : ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (a - 1) * s ^ (-x) =
        ∫ s in Ioo (0 : ℝ) 1, s ^ ((1 - x) - 1) * (1 - s) ^ (a - 1) :=
      setIntegral_congr_fun measurableSet_Ioo fun s _ => by
        rw [mul_comm, show (1 - x) - 1 = -x by ring]
    rw [hcongr, real_beta_eq (sub_pos.mpr hx1) ha, show (1 - x) + a = b + 1 by linarith]
  have hgamma_b1 : Real.Gamma (b + 1) = b * Real.Gamma b := Real.Gamma_add_one hb.ne'
  have hgamma_1x : Real.Gamma (1 - x) = (-x) * Real.Gamma (-x) := by
    have h1 := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
    rwa [show -x + 1 = 1 - x by ring] at h1
  have hb_ne : b ≠ 0 := hb.ne'
  have hgb_ne : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  rw [hsplit, hbeta_val, hgamma_b1, hgamma_1x] at heq_all
  have hcoeff : (a / x - 1) * ((-x) * Real.Gamma (-x) * Real.Gamma a / (b * Real.Gamma b)) =
      -Real.Gamma (-x) * Real.Gamma a / Real.Gamma b := by
    rw [← hax]
    have hax_ne : a - x ≠ 0 := by rw [hax]; exact hb_ne
    field_simp [hx.ne', hax_ne, hgb_ne]
  linarith

end AsymptoticLimit


lemma hypergeom_h4_1 :
    ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2; let b : ℝ := (1 - x) / 2;
    Tendsto (fun u : ℝ =>
        (1 - u) ^ (-x) * (Erdos114.lemniscateLength (X ^ n - 1)).toReal -
        2 * Real.pi * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 * u ^ j)
      (nhdsWithin 1 (Iio 1))
      (nhds (-2 * Real.pi * Real.Gamma (-x) / Real.Gamma b ^ 2)) := by
  intro n hn
  dsimp only
  set x : ℝ := 1 / (n : ℝ)
  set a : ℝ := (1 + x) / 2
  set b : ℝ := (1 - x) / 2
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_le : x ≤ 1 / 3 := by
    dsimp [x]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hn3
  have hx1 : x < 1 := by linarith
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hax : a - x = b := by dsimp [a, b]; ring
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hga_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
  have hgb_pos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb_pos
  have hlen : (Erdos114.lemniscateLength (X ^ n - 1)).toReal =
      2 * Real.pi * Real.Gamma x / Real.Gamma a ^ 2 :=
    model_lemniscate_length_eq hn
  have hrewrite : ∀ u ∈ Ioo (1 / 2 : ℝ) 1,
      (1 - u) ^ (-x) * (Erdos114.lemniscateLength (X ^ n - 1)).toReal -
        2 * Real.pi * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 * u ^ j =
      (2 * Real.pi * Real.Gamma x / Real.Gamma a ^ 2) * ((1 - u) ^ (-x) * (1 - u ^ (-b))) +
        (2 * Real.pi / (Real.Gamma a * Real.Gamma b)) *
          ((∫ w in Ioo (0 : ℝ) 1, w ^ (x - 1) * (u + (1 - u) * w) ^ (-a)) -
            ∫ s in Ioo (0 : ℝ) 1, ((1 - s) ^ (a - 1) - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a)) := by
    intro u hu
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    have hF := hypergeom_eq_integral ha_pos ha1.le hb_pos hab hu01
    have hpoch : ∀ j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) = poch a j :=
      fun _ => rfl
    simp_rw [hpoch]
    rw [hF]
    have hI1_int : IntegrableOn (fun s : ℝ => s ^ (b - 1) * (1 - u + u * s) ^ (-a)) (Ioo 0 1) := by
      refine ((real_beta_integrable hb_pos one_pos).const_mul ((1 - u) ^ (-a))).mono' ?_ ?_
      · exact (Measurable.mul (by fun_prop) (by fun_prop)).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun s hs => ?_
        have h1_le : 1 - u ≤ 1 - u + u * s := by nlinarith [hu01.1, hs.1]
        have hpow_le : (1 - u + u * s) ^ (-a) ≤ (1 - u) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos (by linarith [hu01.2]) h1_le (by linarith)
        have hnn : 0 ≤ s ^ (b - 1) * (1 - u + u * s) ^ (-a) :=
          mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (by linarith [h1_le, hu01.2]) _)
        rw [Real.norm_of_nonneg hnn]
        simp only [sub_self, Real.rpow_zero, mul_one]
        calc s ^ (b - 1) * (1 - u + u * s) ^ (-a)
            ≤ s ^ (b - 1) * (1 - u) ^ (-a) := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hs.1.le _)
          _ = (1 - u) ^ (-a) * s ^ (b - 1) := mul_comm _ _
    have hI2_int : IntegrableOn (fun s : ℝ =>
        ((1 - s) ^ (a - 1) - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a)) (Ioo 0 1) := by
      let C₁ : ℝ := (1 - a) * (1 / 2 : ℝ) ^ (a - 2) * (1 / 2 : ℝ) ^ (-a)
      let C₂ : ℝ := (1 / 2 : ℝ) ^ (b - 1) * (1 / 2 : ℝ) ^ (-a) * (1 / 2 : ℝ) ^ (-a)
      have hbd := ((real_beta_integrable (sub_pos.mpr hx1) one_pos).const_mul C₁).add
        ((real_beta_integrable one_pos ha_pos).const_mul C₂)
      refine hbd.mono' (((Measurable.sub (by fun_prop) measurable_const).mul (by fun_prop)).mul
        (by fun_prop)).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun s hs => g2_uniform_bound ha_pos ha1 hb1 hax hu hs
    have hsplit_int :
        ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (a - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a) =
          (∫ s in Ioo (0 : ℝ) 1, s ^ (b - 1) * (1 - u + u * s) ^ (-a)) +
            ∫ s in Ioo (0 : ℝ) 1, ((1 - s) ^ (a - 1) - 1) * s ^ (b - 1) * (1 - u + u * s) ^ (-a) := by
      rw [← integral_add hI1_int hI2_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      ring
    rw [hlen, hsplit_int, i1_decomposition hx_pos ha_pos hb_pos hax hab hu01]
    field_simp [hga_pos.ne', hgb_pos.ne']
    ring
  have h1 := (tendsto_rpow_one_sub_u_cancel hx1 hb_pos).const_mul
    (2 * Real.pi * Real.Gamma x / Real.Gamma a ^ 2)
  rw [mul_zero] at h1
  have h2 := tendsto_tail_integral hx_pos ha_pos
  obtain ⟨_, h3⟩ := i2_integrable_and_tendsto hx_pos hx1 ha_pos ha1 hb1 hax
  have h4 := ((h2.sub h3).const_mul (2 * Real.pi / (Real.Gamma a * Real.Gamma b)))
  have htot := h1.add h4
  have hid_eq :
      0 + (2 * Real.pi / (Real.Gamma a * Real.Gamma b)) *
        (1 / x - ∫ s in Ioo (0 : ℝ) 1, ((1 - s) ^ (a - 1) - 1) * s ^ (-x - 1)) =
      -2 * Real.pi * Real.Gamma (-x) / Real.Gamma b ^ 2 := by
    rw [zero_add, ibp_exact_identity hx_pos hx1 ha_pos ha1 hb_pos hb1 hax]
    field_simp [hga_pos.ne', hgb_pos.ne']
  rw [hid_eq] at htot
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
  exact (hrewrite u hu).symm
end H4HypHelpers

namespace H4GammaHelpers
open MeasureTheory Set Filter Topology Real

private lemma real_beta_integrable {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun t : ℝ => t ^ (u - 1) * (1 - t) ^ (v - 1)) volume 0 1 := by
  have hc : IntervalIntegrable
      (fun t : ℝ => ((t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v : ℂ) - 1))) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using hu) (by simpa using hv)
  have hr : IntervalIntegrable
      (fun t : ℝ => ((t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v : ℂ) - 1)).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hc.1, Complex.reCLM.integrable_comp hc.2⟩
  refine hr.congr_ae ?_
  change ∀ᵐ t ∂volume.restrict (uIoc 0 1), _
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h1 : (t : ℂ) ^ ((u : ℂ) - 1) = ((t ^ (u - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow ht0]
  have h2 : (1 - (t : ℂ)) ^ ((v : ℂ) - 1) = (((1 - t) ^ (v - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.ofReal_cpow ht1]
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma real_Gamma_mul_Gamma_eq_beta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.Gamma u * Real.Gamma v =
      Real.Gamma (u + v) * ∫ t in (0 : ℝ)..1, t ^ (u - 1) * (1 - t) ^ (v - 1) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (u : ℂ)) (t := (v : ℂ))
    (by simpa using hu) (by simpa using hv)
  have hb : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      ((∫ t in (0 : ℝ)..1, t ^ (u - 1) * (1 - t) ^ (v - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1 : (t : ℂ) ^ ((u : ℂ) - 1) = ((t ^ (u - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow ht0]
    have h2 : (1 - (t : ℂ)) ^ ((v : ℂ) - 1) = (((1 - t) ^ (v - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.ofReal_cpow ht1]
    rw [h1, h2, Complex.ofReal_mul]
  rw [hb, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h


lemma H_sq_le {n : ℕ} (hn : 2 ≤ n) :
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ n / Real.pi := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set x : ℝ := 1 / (n : ℝ)
  have hx0 : 0 < x := by positivity
  have h1x : 0 < 1 - x := by
    have : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  have hb : 0 < (1 - x) / 2 := by linarith
  have hb_le : (1 - x) / 2 ≤ 1 / 2 := by linarith
  have hGneg : Real.Gamma (1 - x) = (-x) * Real.Gamma (-x) := by
    have := Real.Gamma_add_one (show -x ≠ 0 by linarith)
    rwa [show -x + 1 = 1 - x by ring] at this
  have hbg_b := real_Gamma_mul_Gamma_eq_beta hb hb
  have hbg_half := real_Gamma_mul_Gamma_eq_beta (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hadd_b : (1 - x) / 2 + (1 - x) / 2 = 1 - x := by ring
  rw [hadd_b, ← sq] at hbg_b
  have hhalf_val : ∫ t in (0 : ℝ)..1,
      t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) = Real.pi := by
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, one_mul,
      Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le] at hbg_half
    exact hbg_half.symm
  have hmono : ∫ t in (0 : ℝ)..1,
      t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤
      ∫ t in (0 : ℝ)..1,
      t ^ ((1 - x) / 2 - 1) * (1 - t) ^ ((1 - x) / 2 - 1) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (real_beta_integrable (by norm_num) (by norm_num))
      (real_beta_integrable hb hb) fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [Real.zero_rpow (show (1 / 2 : ℝ) - 1 ≠ 0 by norm_num),
        Real.zero_rpow (show (1 - x) / 2 - 1 ≠ 0 by linarith)]
      simp
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp only [sub_self]
        rw [Real.zero_rpow (show (1 / 2 : ℝ) - 1 ≠ 0 by norm_num),
          Real.zero_rpow (show (1 - x) / 2 - 1 ≠ 0 by linarith)]
        simp
      · have h1t0 : 0 < 1 - t := sub_pos.mpr ht1
        have h1 : t ^ ((1 / 2 : ℝ) - 1) ≤ t ^ ((1 - x) / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by linarith)
        have h2 : (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤ (1 - t) ^ ((1 - x) / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge h1t0 (by linarith) (by linarith)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [hhalf_val] at hmono
  have hG1x : 0 < Real.Gamma (1 - x) := Real.Gamma_pos_of_pos h1x
  have hGb : 0 < Real.Gamma ((1 - x) / 2) := Real.Gamma_pos_of_pos hb
  have hpi_le : Real.Gamma (1 - x) * Real.pi ≤ Real.Gamma ((1 - x) / 2) ^ 2 := by
    rw [hbg_b]
    exact mul_le_mul_of_nonneg_left hmono hG1x.le
  have hrew : -(Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2) =
      (n : ℝ) * Real.Gamma (1 - x) / Real.Gamma ((1 - x) / 2) ^ 2 := by
    have : -Real.Gamma (-x) = (n : ℝ) * Real.Gamma (1 - x) := by
      have : x * (n : ℝ) = 1 := one_div_mul_cancel hn_pos.ne'
      nlinarith [hGneg]
    rw [← neg_div, this]
  rw [hrew, div_le_div_iff₀ (pow_pos hGb 2) Real.pi_pos]
  nlinarith [hpi_le, hn_pos]


end H4GammaHelpers

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 :=
  ⟨H4HypHelpers.hypergeom_h4_1, fun _ hn => H4GammaHelpers.H_sq_le hn⟩
