import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2 (cor:universal-length-bound:
universal upper bound on lemniscate length for monic polynomials with critical values in the
closed unit disk).

Follows Zhang (arXiv:2611.12830), Corollary cor:universal-length-bound:
- H1 (lem:extremizers, Eremenko-Hayman): every monic polynomial Q of degree n >= 28 with critical
  values in the closed unit disk is majorized in lemniscate length by a monic polynomial q of
  degree n whose critical values all lie on the unit circle.
- H2 (prop:new-mass consequence): every monic polynomial q of degree n >= 28 whose critical
  values all lie on the unit circle and are not all equal satisfies
  lemniscateLength q <= 2 pi - 2 pi Gamma(-1/n) / Gamma((1 - 1/n)/2)^2.

The single-critical-value case is discharged directly in main: by
OMA.R_Erdos114_erdos_114_R1.length_eq_of_one_unit_critical_value, its lemniscate length equals
lemniscateLength (X^n - 1), which is bounded above by the beta-integral value
J(1/n) = 2^(1/n) * sqrt(pi) * Gamma(1/(2n)) / Gamma((1 + 1/n)/2), and we prove
J(1/n) <= 2 pi - 2 pi Gamma(-1/n) / Gamma((1 - 1/n)/2)^2 for all n >= 28.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Polynomial MeasureTheory Set Filter Topology Real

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

private lemma tendsto_integral_shrink {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun ε : ℝ => ∫ t in ε..(1 - ε), f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
  have hcont : ContinuousOn (fun b : ℝ => ∫ t in (0 : ℝ)..b, f t) (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hf (by simp)
  have h1 : Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..(1 - ε), f t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
    have h1c := (hcont 1 (by simp)).tendsto
    refine h1c.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_sub (1 : ℝ)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
      exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have h0 : Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..ε, f t) (𝓝[>] 0) (𝓝 0) := by
    have h0c := (hcont 0 (by simp)).tendsto
    rw [intervalIntegral.integral_same] at h0c
    refine h0c.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact ⟨hε.1.le, hε.2.le⟩
  have hsub := h1.sub h0
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have hi1 : IntervalIntegrable f volume 0 ε :=
    hf.mono_set (Set.uIcc_subset_uIcc (by simp)
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith [hε.1, hε.2]))
  have hi2 : IntervalIntegrable f volume ε (1 - ε) :=
    hf.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith [hε.1, hε.2])
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith [hε.1, hε.2]))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  linarith

private lemma hasDerivAt_F {x t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ => s ^ (-x / 2) * ((1 - s) ^ (1 / 2 : ℝ) - 1))
      (-(x / 2) * (t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) -
        ((1 - x) / 2) * (t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ)))) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hd1 : HasDerivAt (fun s : ℝ => s ^ (-x / 2)) ((-x / 2) * t ^ (-x / 2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have hd2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (1 / 2 : ℝ) - 1)
      ((1 / 2 : ℝ) * (1 - t) ^ ((1 / 2 : ℝ) - 1) * (-1)) t := by
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hpow : HasDerivAt (fun s : ℝ => (1 - s) ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * (1 - t) ^ ((1 / 2 : ℝ) - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl h1t.ne')).comp t hsub
    exact hpow.sub_const 1
  refine (hd1.mul hd2).congr_deriv ?_
  have hpow1 : (1 - t) ^ (1 / 2 : ℝ) = (1 - t) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => rw [show (1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) by norm_num, Real.rpow_add h1t, Real.rpow_one]
  have hpow2 : t ^ (-x / 2) = t * t ^ (-x / 2 - 1) := by
    conv_lhs => rw [show -x / 2 = 1 + (-x / 2 - 1) by ring, Real.rpow_add ht0, Real.rpow_one]
  have hhalf : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hhalf, hpow1, hpow2]
  ring

private lemma hasDerivAt_G {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ => -2 * Real.log (1 + Real.sqrt (1 - s)))
      (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hsq : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
  have h1sq : 0 < 1 + Real.sqrt (1 - t) := by positivity
  have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s))
      ((1 / (2 * Real.sqrt (1 - t))) * (-1)) t :=
    ((Real.hasDerivAt_sqrt h1t.ne').comp t hsub).congr_deriv (by ring)
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + Real.sqrt (1 - s)))
      (((1 / (2 * Real.sqrt (1 - t))) * (-1)) / (1 + Real.sqrt (1 - t))) t :=
    (hsqrt.const_add 1).log h1sq.ne'
  refine (hlog.const_mul (-2 : ℝ)).congr_deriv ?_
  have hrpow : (1 - t) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - t))⁻¹ := by
    rw [Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hsq2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1t.le
  field_simp [ht0.ne', hsq.ne', h1sq.ne']
  nlinarith

private lemma beta_sum_upper {x : ℝ} (hx0 : 0 < x) (hx28 : x ≤ 1 / 28) :
    2 ^ x * (∫ t in (0 : ℝ)..1, t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) -
      2 ^ (-x) * ((1 - x) / x) * (∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))) ≤
    (2 ^ (x + 1) / x) * 1 + (2 ^ (1 - x) / x) * (-1) +
      (21 / 10 : ℝ) * (2 * Real.log 2) + x * Real.pi := by
  have hx1 : x < 1 := by linarith
  have hx2 : 0 < x / 2 := by linarith
  have h1x2 : 0 < 1 - x / 2 := by linarith
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  let f1 : ℝ → ℝ := fun t => t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ))
  let f2 : ℝ → ℝ := fun t => t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))
  let f3 : ℝ → ℝ := fun t => t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))
  let F : ℝ → ℝ := fun t => t ^ (-x / 2) * ((1 - t) ^ (1 / 2 : ℝ) - 1)
  let G : ℝ → ℝ := fun t => -2 * Real.log (1 + Real.sqrt (1 - t))
  let L : ℝ → ℝ := fun ε =>
    2 ^ x * (∫ t in ε..(1 - ε), f1 t) - 2 ^ (-x) * ((1 - x) / x) * (∫ t in ε..(1 - ε), f2 t)
  let U : ℝ → ℝ := fun ε =>
    (2 ^ (x + 1) / x) * ((1 - ε) ^ (x / 2) - ε ^ (x / 2)) +
    (2 ^ (1 - x) / x) * (F (1 - ε) - F ε) +
    (21 / 10 : ℝ) * (G (1 - ε) - G ε) +
    x * (∫ t in ε..(1 - ε), f3 t)
  have hf1_int : IntervalIntegrable f1 volume 0 1 := by
    have h := real_beta_integrable hx2 hhalf
    rwa [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
  have hf2_int : IntervalIntegrable f2 volume 0 1 := by
    have h := real_beta_integrable h1x2 hhalf
    rwa [show (1 - x / 2) - 1 = -x / 2 by ring,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
  have hf3_int : IntervalIntegrable f3 volume 0 1 := by
    have h := real_beta_integrable hhalf hhalf
    rwa [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
  have hf3_val : ∫ t in (0 : ℝ)..1, f3 t = Real.pi := by
    have hbg := real_Gamma_mul_Gamma_eq_beta hhalf hhalf
    rw [Real.Gamma_one_half_eq, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one,
      one_mul, Real.mul_self_sqrt Real.pi_pos.le,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at hbg
    exact hbg.symm
  have h2x_le : (2 : ℝ) ^ x ≤ 11 / 10 := by
    have h1 : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (1 / 28 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hx28
    have h2 : (2 : ℝ) ^ (1 / 28 : ℝ) ≤ 11 / 10 := by
      have hp : ((2 : ℝ) ^ (1 / 28 : ℝ)) ^ (28 : ℕ) ≤ (11 / 10 : ℝ) ^ (28 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hp
    exact h1.trans h2
  have h2mx_le : (2 : ℝ) ^ (-x) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -x ≤ 0)
    rwa [Real.rpow_zero] at h
  have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L ε ≤ U ε := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε ≤ 1 - ε := by linarith [hε.2]
    have hsub_mem : ∀ t ∈ Set.uIcc ε (1 - ε), 0 < t ∧ t < 1 := by
      intro t ht
      rw [Set.uIcc_of_le hε1] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc_pow : ∀ a : ℝ, ContinuousOn (fun t : ℝ => t ^ a) (Set.uIcc ε (1 - ε)) := fun a =>
      continuousOn_id.rpow_const fun t ht => Or.inl (hsub_mem t ht).1.ne'
    have hc_1m : ∀ a : ℝ, ContinuousOn (fun t : ℝ => (1 - t) ^ a) (Set.uIcc ε (1 - ε)) := fun a =>
      (continuousOn_const.sub continuousOn_id).rpow_const fun t ht =>
        Or.inl (sub_pos.mpr (hsub_mem t ht).2).ne'
    have hc_k : ContinuousOn (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ)) - 1) (Set.uIcc ε (1 - ε)) :=
      (hc_1m _).sub continuousOn_const
    have hI1 : 2 ^ x * (∫ t in ε..(1 - ε), f1 t) =
        (2 ^ (x + 1) / x) * ((1 - ε) ^ (x / 2) - ε ^ (x / 2)) +
        2 ^ x * ∫ t in ε..(1 - ε), t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) := by
      have hi_a : IntervalIntegrable (fun t : ℝ => t ^ (x / 2 - 1)) volume ε (1 - ε) :=
        (hc_pow _).intervalIntegrable
      have hi_b : IntervalIntegrable
          (fun t : ℝ => t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) volume ε (1 - ε) :=
        ((hc_pow _).mul hc_k).intervalIntegrable
      have hsplit : ∫ t in ε..(1 - ε), f1 t =
          (∫ t in ε..(1 - ε), t ^ (x / 2 - 1)) +
          ∫ t in ε..(1 - ε), t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) := by
        rw [← intervalIntegral.integral_add hi_a hi_b]
        refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp [f1]; ring
      have hp_int : ∫ t in ε..(1 - ε), t ^ (x / 2 - 1) =
          ((1 - ε) ^ (x / 2) - ε ^ (x / 2)) / (x / 2) := by
        have h := integral_rpow (a := ε) (b := 1 - ε) (r := x / 2 - 1) (Or.inl (by linarith))
        simpa [show x / 2 - 1 + 1 = x / 2 by ring] using h
      rw [hsplit, hp_int, mul_add]
      congr 1
      rw [Real.rpow_add two_pos, Real.rpow_one]
      field_simp [hx0.ne']
    have hI2 : -(2 ^ (-x) * ((1 - x) / x)) * (∫ t in ε..(1 - ε), f2 t) =
        (2 ^ (1 - x) / x) * (F (1 - ε) - F ε) +
        2 ^ (-x) * ∫ t in ε..(1 - ε), t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) := by
      have hi_c : IntervalIntegrable
          (fun t : ℝ => t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) volume ε (1 - ε) :=
        ((hc_pow _).mul hc_k).intervalIntegrable
      have hi_d : IntervalIntegrable f2 volume ε (1 - ε) :=
        ((hc_pow _).mul (hc_1m _)).intervalIntegrable
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hasDerivAt_F (hsub_mem t ht).1 (hsub_mem t ht).2)
        ((hi_c.const_mul (-(x / 2))).sub (hi_d.const_mul ((1 - x) / 2)))
      rw [intervalIntegral.integral_sub (hi_c.const_mul _) (hi_d.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hFTC
      have h2m : (2 : ℝ) ^ (1 - x) = 2 * (2 : ℝ) ^ (-x) := by
        rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
      rw [h2m, ← hFTC]
      field_simp [hx0.ne']
      ring
    have hI3 : G (1 - ε) - G ε =
        ∫ t in ε..(1 - ε), ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t := by
      have hi_g : IntervalIntegrable
          (fun t : ℝ => ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) volume ε (1 - ε) :=
        (hc_k.div continuousOn_id fun t ht => (hsub_mem t ht).1.ne').intervalIntegrable
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hasDerivAt_G (hsub_mem t ht).1 (hsub_mem t ht).2) hi_g).symm
    have hL : L ε =
        (2 ^ (x + 1) / x) * ((1 - ε) ^ (x / 2) - ε ^ (x / 2)) +
        (2 ^ (1 - x) / x) * (F (1 - ε) - F ε) +
        (2 ^ x * (∫ t in ε..(1 - ε), t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) +
         2 ^ (-x) * (∫ t in ε..(1 - ε), t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1))) := by
      dsimp [L]
      linarith [hI1, hI2]
    rw [hL]
    dsimp [U]
    rw [hI3]
    have hmono :
        2 ^ x * (∫ t in ε..(1 - ε), t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) +
        2 ^ (-x) * (∫ t in ε..(1 - ε), t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) ≤
        (21 / 10 : ℝ) * (∫ t in ε..(1 - ε), ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) +
        x * (∫ t in ε..(1 - ε), f3 t) := by
      have hi1 : IntervalIntegrable
          (fun t : ℝ => 2 ^ x * (t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1))) volume ε (1 - ε) :=
        (((hc_pow _).mul hc_k).intervalIntegrable).const_mul _
      have hi2 : IntervalIntegrable
          (fun t : ℝ => 2 ^ (-x) * (t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1))) volume ε (1 - ε) :=
        (((hc_pow _).mul hc_k).intervalIntegrable).const_mul _
      have hig : IntervalIntegrable
          (fun t : ℝ => (21 / 10 : ℝ) * (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t)) volume ε (1 - ε) :=
        ((hc_k.div continuousOn_id fun t ht => (hsub_mem t ht).1.ne').intervalIntegrable).const_mul _
      have hi3 : IntervalIntegrable (fun t : ℝ => x * f3 t) volume ε (1 - ε) :=
        (((hc_pow _).mul (hc_1m _)).intervalIntegrable).const_mul _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add hig hi3]
      refine intervalIntegral.integral_mono_on hε1 (hi1.add hi2) (hig.add hi3) fun t ht => ?_
      have ht0 : 0 < t := by linarith [ht.1]
      have ht1 : t < 1 := by linarith [ht.2]
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have hk0 : 0 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) - 1 := by
        have : (1 : ℝ) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
          have h := Real.rpow_le_rpow_of_exponent_ge h1t (by linarith) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          rwa [Real.rpow_zero] at h
        linarith
      have hkt0 : 0 ≤ ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t := div_nonneg hk0 ht0.le
      have hp1 : t ^ (x / 2 - 1) = t ^ (x / 2) / t := by
        rw [Real.rpow_sub ht0, Real.rpow_one]
      have hp2 : t ^ (-x / 2 - 1) = t ^ (-x / 2) / t := by
        rw [Real.rpow_sub ht0, Real.rpow_one]
      have hrewrite :
          2 ^ x * (t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) +
          2 ^ (-x) * (t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) =
          ((2 : ℝ) ^ x * t ^ (x / 2) + (2 : ℝ) ^ (-x) * t ^ (-x / 2)) *
            (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) := by
        rw [hp1, hp2]; ring
      rw [hrewrite]
      have htx_le : t ^ (x / 2) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hx2.le
        rwa [Real.rpow_zero] at h
      have hterm1 : (2 : ℝ) ^ x * t ^ (x / 2) ≤ 11 / 10 := by
        calc (2 : ℝ) ^ x * t ^ (x / 2) ≤ (2 : ℝ) ^ x * 1 :=
              mul_le_mul_of_nonneg_left htx_le (Real.rpow_pos_of_pos two_pos _).le
          _ = (2 : ℝ) ^ x := mul_one _
          _ ≤ 11 / 10 := h2x_le
      have htm_le : t ^ (-x / 2) ≤ 1 + x * t ^ (-(1 / 2 : ℝ)) := by
        have hu0 : 0 ≤ t ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos ht0 _).le
        have ham := Real.geom_mean_le_arith_mean2_weighted hx0.le (by linarith : 0 ≤ 1 - x)
          hu0 zero_le_one (by ring : x + (1 - x) = 1)
        have hpow_eq : (t ^ (-(1 / 2 : ℝ))) ^ x = t ^ (-x / 2) := by
          rw [← Real.rpow_mul ht0.le]
          congr 1; ring
        rw [hpow_eq, Real.one_rpow, mul_one, mul_one] at ham
        linarith
      have hterm2 : (2 : ℝ) ^ (-x) * t ^ (-x / 2) ≤ 1 + x * t ^ (-(1 / 2 : ℝ)) := by
        calc (2 : ℝ) ^ (-x) * t ^ (-x / 2) ≤ 1 * t ^ (-x / 2) :=
              mul_le_mul_of_nonneg_right h2mx_le (Real.rpow_pos_of_pos ht0 _).le
          _ = t ^ (-x / 2) := one_mul _
          _ ≤ 1 + x * t ^ (-(1 / 2 : ℝ)) := htm_le
      have hkt_le : ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
        have hsq : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
        have hsr : (1 - t) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - t))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1t.le]
        rw [hsr, div_le_iff₀ ht0]
        have hsq2 : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t := Real.mul_self_sqrt h1t.le
        have h1ms : 1 - Real.sqrt (1 - t) ≤ t := by
          nlinarith [hsq, hsq2]
        have hmul_le : (Real.sqrt (1 - t))⁻¹ * (1 - Real.sqrt (1 - t)) ≤ (Real.sqrt (1 - t))⁻¹ * t :=
          mul_le_mul_of_nonneg_left h1ms (inv_nonneg.mpr hsq.le)
        have hident : (Real.sqrt (1 - t))⁻¹ - 1 = (Real.sqrt (1 - t))⁻¹ * (1 - Real.sqrt (1 - t)) := by
          field_simp [hsq.ne']
        linarith
      have hcomb : ((2 : ℝ) ^ x * t ^ (x / 2) + (2 : ℝ) ^ (-x) * t ^ (-x / 2)) *
            (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) ≤
          (21 / 10 + x * t ^ (-(1 / 2 : ℝ))) * (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hkt0
      have hsplit2 : x * t ^ (-(1 / 2 : ℝ)) * (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) ≤
          x * f3 t := by
        dsimp [f3]
        have hpos : 0 ≤ x * t ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg hx0.le (Real.rpow_pos_of_pos ht0 _).le
        have h := mul_le_mul_of_nonneg_left hkt_le hpos
        linarith
      linarith
    linarith
  have hL_tend : Tendsto L (𝓝[>] (0 : ℝ))
      (𝓝 (2 ^ x * (∫ t in (0 : ℝ)..1, f1 t) -
          2 ^ (-x) * ((1 - x) / x) * (∫ t in (0 : ℝ)..1, f2 t))) :=
    ((tendsto_integral_shrink hf1_int).const_mul _).sub
      ((tendsto_integral_shrink hf2_int).const_mul _)
  have hU_tend : Tendsto U (𝓝[>] (0 : ℝ))
      (𝓝 ((2 ^ (x + 1) / x) * 1 + (2 ^ (1 - x) / x) * (-1) +
          (21 / 10 : ℝ) * (2 * Real.log 2) + x * Real.pi)) := by
    have h1me : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_sub (1 : ℝ)
    have he0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hp1 : Tendsto (fun ε : ℝ => (1 - ε) ^ (x / 2) - ε ^ (x / 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have ha : Tendsto (fun ε : ℝ => (1 - ε) ^ (x / 2)) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) ^ (x / 2))) :=
        (Real.continuousAt_rpow_const 1 (x / 2) (Or.inl one_ne_zero)).tendsto.comp h1me
      have hb' : Tendsto (fun ε : ℝ => ε ^ (x / 2)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (x / 2))) :=
        (Real.continuousAt_rpow_const 0 (x / 2) (Or.inr hx2.le)).tendsto.comp he0
      simpa [Real.one_rpow, Real.zero_rpow hx2.ne'] using ha.sub hb'
    have hF1 : Tendsto (fun ε : ℝ => F (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
      have ha : Tendsto (fun ε : ℝ => (1 - ε) ^ (-x / 2)) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) ^ (-x / 2))) :=
        (Real.continuousAt_rpow_const 1 (-x / 2) (Or.inl one_ne_zero)).tendsto.comp h1me
      have hb' : Tendsto (fun ε : ℝ => ε ^ (1 / 2 : ℝ) - 1) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (1 / 2 : ℝ) - 1)) :=
        ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr hhalf.le)).tendsto.comp he0).sub tendsto_const_nhds
      have hprod := ha.mul hb'
      simp only [Real.one_rpow, Real.zero_rpow hhalf.ne', zero_sub, mul_neg, mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards with ε
      dsimp [F]
      rw [show 1 - (1 - ε) = ε by ring]
    have hF0 : Tendsto (fun ε : ℝ => F ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |F ε| ≤ ε ^ (1 - x / 2) := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
        have h1e : 0 < 1 - ε := by linarith [hε.2]
        have hsq : 0 ≤ (1 - ε) ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos h1e _).le
        have hle1 : (1 - ε) ^ (1 / 2 : ℝ) ≤ 1 := by
          have h := Real.rpow_le_rpow_of_exponent_ge h1e (by linarith [hε.1]) hhalf.le
          rwa [Real.rpow_zero] at h
        have hge : 1 - ε ≤ (1 - ε) ^ (1 / 2 : ℝ) := by
          have h := Real.rpow_le_rpow_of_exponent_ge h1e (by linarith [hε.1]) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at h
        have habs : |(1 - ε) ^ (1 / 2 : ℝ) - 1| ≤ ε := by
          rw [abs_of_nonpos (by linarith)]; linarith
        dsimp [F]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε.1 _)]
        calc ε ^ (-x / 2) * |(1 - ε) ^ (1 / 2 : ℝ) - 1|
            ≤ ε ^ (-x / 2) * ε := mul_le_mul_of_nonneg_left habs (Real.rpow_pos_of_pos hε.1 _).le
          _ = ε ^ (-x / 2) * ε ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ε ^ (1 - x / 2) := by rw [← Real.rpow_add hε.1]; congr 1; ring
      have hzero : Tendsto (fun ε : ℝ => ε ^ (1 - x / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := (Real.continuousAt_rpow_const 0 (1 - x / 2) (Or.inr h1x2.le)).tendsto.comp he0
        rwa [Real.zero_rpow h1x2.ne'] at h
      exact squeeze_zero_norm' hbound hzero
    have hG1 : Tendsto (fun ε : ℝ => G (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ha : Tendsto (fun ε : ℝ => 1 + Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 + Real.sqrt 0)) :=
        tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp he0)
      rw [Real.sqrt_zero, add_zero] at ha
      have hb' := ((Real.continuousAt_log one_ne_zero).tendsto.comp ha).const_mul (-2 : ℝ)
      simp only [Real.log_one, mul_zero] at hb'
      refine hb'.congr' ?_
      filter_upwards with ε
      dsimp [G]
      rw [show 1 - (1 - ε) = ε by ring]
    have hG0 : Tendsto (fun ε : ℝ => G ε) (𝓝[>] (0 : ℝ)) (𝓝 (-2 * Real.log 2)) := by
      have ha : Tendsto (fun ε : ℝ => 1 + Real.sqrt (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (1 + Real.sqrt 1)) :=
        tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp h1me)
      rw [Real.sqrt_one, show (1 : ℝ) + 1 = 2 by norm_num] at ha
      exact ((Real.continuousAt_log two_ne_zero).tendsto.comp ha).const_mul (-2 : ℝ)
    have hGdiff : Tendsto (fun ε : ℝ => G (1 - ε) - G ε) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.log 2)) := by
      simpa using hG1.sub hG0
    have hFdiff : Tendsto (fun ε : ℝ => F (1 - ε) - F ε) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
      simpa using hF1.sub hF0
    have hf3t : Tendsto (fun ε : ℝ => x * ∫ t in ε..(1 - ε), f3 t) (𝓝[>] (0 : ℝ)) (𝓝 (x * Real.pi)) := by
      simpa [hf3_val] using (tendsto_integral_shrink hf3_int).const_mul x
    exact (((hp1.const_mul _).add (hFdiff.const_mul _)).add (hGdiff.const_mul _)).add hf3t
  have hlim_le :
      2 ^ x * (∫ t in (0 : ℝ)..1, f1 t) -
        2 ^ (-x) * ((1 - x) / x) * (∫ t in (0 : ℝ)..1, f2 t) ≤
      (2 ^ (x + 1) / x) * 1 + (2 ^ (1 - x) / x) * (-1) +
        (21 / 10 : ℝ) * (2 * Real.log 2) + x * Real.pi :=
    le_of_tendsto_of_tendsto hL_tend hU_tend hle_ev
  exact hlim_le

private lemma model_length_le_Un (n : ℕ) (hn : 28 ≤ n) :
    2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
      Real.Gamma ((1 + 1 / (n : ℝ)) / 2) ≤
    2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
      Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 := by
  set x : ℝ := 1 / (n : ℝ)
  have hnr : (28 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < x := one_div_pos.mpr (by linarith)
  have hx28 : x ≤ 1 / 28 := one_div_le_one_div_of_le (by norm_num) hnr
  have hx1 : x < 1 := by linarith
  have hx2 : 0 < x / 2 := by linarith
  have h1x2 : 0 < 1 - x / 2 := by linarith
  have hb : 0 < (1 - x) / 2 := by linarith
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hxeq : 1 / (2 * (n : ℝ)) = x / 2 := by
    simp only [x]; ring
  rw [hxeq]
  suffices hsum :
      2 ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) / Real.Gamma ((1 + x) / 2) +
      2 * Real.pi * Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2 ≤ 2 * Real.pi by
    linarith
  have hJx : 2 ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) / Real.Gamma ((1 + x) / 2) =
      2 ^ x * ∫ t in (0 : ℝ)..1, t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
    have hbg := real_Gamma_mul_Gamma_eq_beta hx2 hhalf
    rw [Real.Gamma_one_half_eq] at hbg
    have hadd : x / 2 + 1 / 2 = (1 + x) / 2 := by ring
    have hsub : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hadd, hsub] at hbg
    have hGpos : 0 < Real.Gamma ((1 + x) / 2) := Real.Gamma_pos_of_pos (by linarith)
    rw [div_eq_iff hGpos.ne']
    calc 2 ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2)
        = 2 ^ x * (Real.Gamma (x / 2) * Real.sqrt Real.pi) := by ring
      _ = 2 ^ x * (Real.Gamma ((1 + x) / 2) *
            ∫ t in (0 : ℝ)..1, t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) := by rw [hbg]
      _ = (2 ^ x * ∫ t in (0 : ℝ)..1, t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) *
            Real.Gamma ((1 + x) / 2) := by ring
  have hJmx : 2 * Real.pi * Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2 =
      -(2 ^ (-x) * ((1 - x) / x)) *
        ∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
    have hGneg : Real.Gamma (1 - x) = (-x) * Real.Gamma (-x) := by
      have := Real.Gamma_add_one (show -x ≠ 0 by linarith)
      rwa [show -x + 1 = 1 - x by ring] at this
    have hdup := Real.Gamma_mul_Gamma_add_half_of_pos hb
    have hs1 : (1 - x) / 2 + 1 / 2 = 1 - x / 2 := by ring
    have hs2 : 2 * ((1 - x) / 2) = 1 - x := by ring
    have hs3 : 1 - 2 * ((1 - x) / 2) = x := by ring
    rw [hs1, hs3, hs2] at hdup
    have hbg := real_Gamma_mul_Gamma_eq_beta h1x2 hhalf
    rw [Real.Gamma_one_half_eq] at hbg
    have hadd : 1 - x / 2 + 1 / 2 = (1 - x) / 2 + 1 := by ring
    have hsub1 : (1 - x / 2) - 1 = -x / 2 := by ring
    have hsub2 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hadd, hsub1, hsub2, Real.Gamma_add_one hb.ne'] at hbg
    have hGb : 0 < Real.Gamma ((1 - x) / 2) := Real.Gamma_pos_of_pos hb
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have h2pow : (2 : ℝ) ^ (-x) * (2 : ℝ) ^ x = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    rw [div_eq_iff (pow_ne_zero 2 hGb.ne')]
    have hmul : 2 * Real.pi * Real.Gamma (-x) * (x * (2 : ℝ) ^ x) =
        -(2 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) * (Real.Gamma (1 - x) * (2 : ℝ) ^ x) := by
      rw [hsqpi, hGneg]; ring
    have hkey : Real.Gamma (1 - x) * (2 : ℝ) ^ x * Real.sqrt Real.pi =
        Real.Gamma ((1 - x) / 2) * Real.Gamma (1 - x / 2) := hdup.symm
    have hgoal_mul : (2 * Real.pi * Real.Gamma (-x)) * (x * (2 : ℝ) ^ x) =
        (-(2 ^ (-x) * ((1 - x) / x)) *
          (∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))) *
          Real.Gamma ((1 - x) / 2) ^ 2) * (x * (2 : ℝ) ^ x) := by
      calc (2 * Real.pi * Real.Gamma (-x)) * (x * (2 : ℝ) ^ x)
          = -2 * Real.sqrt Real.pi * (Real.Gamma (1 - x) * (2 : ℝ) ^ x * Real.sqrt Real.pi) := by
            rw [hmul]; ring
        _ = -2 * Real.sqrt Real.pi * (Real.Gamma ((1 - x) / 2) * Real.Gamma (1 - x / 2)) := by
            rw [hkey]
        _ = -2 * Real.Gamma ((1 - x) / 2) * (Real.Gamma (1 - x / 2) * Real.sqrt Real.pi) := by
            ring
        _ = -2 * Real.Gamma ((1 - x) / 2) *
              ((1 - x) / 2 * Real.Gamma ((1 - x) / 2) *
                ∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
            rw [hbg]
        _ = -(1 - x) * (∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))) *
              Real.Gamma ((1 - x) / 2) ^ 2 := by ring
        _ = (-(2 ^ (-x) * ((1 - x) / x)) *
              (∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))) *
              Real.Gamma ((1 - x) / 2) ^ 2) * (x * (2 : ℝ) ^ x) := by
            have hxne : x ≠ 0 := hx0.ne'
            field_simp [hxne]
            rw [mul_assoc _ ((2 : ℝ) ^ (-x)) ((2 : ℝ) ^ x), h2pow, mul_one]
    exact mul_right_cancel₀ (mul_ne_zero hx0.ne' (Real.rpow_pos_of_pos two_pos x).ne') hgoal_mul
  rw [hJx, hJmx]
  have hlim_le :
      2 ^ x * (∫ t in (0 : ℝ)..1, t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) -
        2 ^ (-x) * ((1 - x) / x) * (∫ t in (0 : ℝ)..1, t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))) ≤
      (2 ^ (x + 1) / x) * 1 + (2 ^ (1 - x) / x) * (-1) +
        (21 / 10 : ℝ) * (2 * Real.log 2) + x * Real.pi :=
    beta_sum_upper hx0 hx28
  have hbd_le : (2 ^ (x + 1) / x) * 1 + (2 ^ (1 - x) / x) * (-1) ≤ (160 / 39 : ℝ) * Real.log 2 := by
    set u : ℝ := x * Real.log 2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hu0 : 0 < u := mul_pos hx0 hlog2_pos
    have hu40 : u ≤ 1 / 40 := by
      calc u = x * Real.log 2 := rfl
        _ ≤ (1 / 28) * (7 / 10) := mul_le_mul hx28 hlog2_lt.le hlog2_pos.le (by norm_num)
        _ = 1 / 40 := by norm_num
    have h1mu_pos : 0 < 1 - u := by linarith
    have hexp_neg : 1 - u ≤ Real.exp (-u) := by
      have := Real.add_one_le_exp (-u)
      linarith
    have hexp_pos : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [← inv_inv (Real.exp u), ← Real.exp_neg]
      exact inv_anti₀ h1mu_pos hexp_neg
    have hdiff : Real.exp u - Real.exp (-u) ≤ (80 / 39 : ℝ) * u := by
      have h1 : Real.exp u - Real.exp (-u) ≤ (1 - u)⁻¹ - (1 - u) := by linarith
      have h2 : (1 - u)⁻¹ - (1 - u) = (2 * u - u ^ 2) / (1 - u) := by
        field_simp [h1mu_pos.ne']; ring
      have h3 : (2 * u - u ^ 2) / (1 - u) ≤ (80 / 39 : ℝ) * u := by
        rw [div_le_iff₀ h1mu_pos]
        nlinarith [hu0, hu40]
      linarith
    have h2xp : (2 : ℝ) ^ (x + 1) = 2 * Real.exp u := by
      rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_def_of_pos two_pos]
      have : Real.log 2 * x = u := mul_comm _ _
      rw [this]; ring
    have h2xm : (2 : ℝ) ^ (1 - x) = 2 * Real.exp (-u) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_def_of_pos two_pos]
      have : Real.log 2 * -x = -u := by simp only [u]; ring
      rw [this]
    rw [h2xp, h2xm]
    have hrew : (2 * Real.exp u / x) * 1 + (2 * Real.exp (-u) / x) * (-1) =
        2 * (Real.exp u - Real.exp (-u)) / x := by ring
    rw [hrew, div_le_iff₀ hx0]
    have hmul : 2 * (Real.exp u - Real.exp (-u)) ≤ 2 * ((80 / 39 : ℝ) * u) :=
      mul_le_mul_of_nonneg_left hdiff (by norm_num)
    have hrhs : 2 * ((80 / 39 : ℝ) * u) = (160 / 39 : ℝ) * Real.log 2 * x := by
      simp only [u]; ring
    linarith
  have hlog2_lt : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hxpi : x * Real.pi ≤ (1 / 28 : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_right hx28 Real.pi_pos.le
  linarith only [hlim_le, hbd_le, hlog2_lt, hpi_gt, hxpi]

private lemma hasDerivAt_petal (n : ℕ) (hn : 1 ≤ n) {t : ℝ}
    (ht : 0 < Real.cos ((n : ℝ) * t)) :
    HasDerivAt (fun s : ℝ =>
        (((2 * Real.cos ((n : ℝ) * s)) ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((s : ℂ) * Complex.I))
      (((((2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ)) / Real.cos ((n : ℝ) * t) : ℝ) : ℂ) *
        ((-(Real.sin ((n : ℝ) * t) : ℂ)) + (Real.cos ((n : ℝ) * t) : ℂ) * Complex.I)) *
        Complex.exp ((t : ℂ) * Complex.I)) t := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2c : 0 < 2 * Real.cos ((n : ℝ) * t) := by linarith
  have hcos : HasDerivAt (fun s : ℝ => 2 * Real.cos ((n : ℝ) * s))
      (-2 * (n : ℝ) * Real.sin ((n : ℝ) * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (n : ℝ) * s) (n : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    exact (((Real.hasDerivAt_cos ((n : ℝ) * t)).comp t h1).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hr : HasDerivAt (fun s : ℝ => (2 * Real.cos ((n : ℝ) * s)) ^ (1 / (n : ℝ)))
      ((1 / (n : ℝ)) * (2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) *
        (-2 * (n : ℝ) * Real.sin ((n : ℝ) * t))) t :=
    (hcos.rpow_const (Or.inl h2c.ne')).congr_deriv (by ring)
  have hr_simp : (1 / (n : ℝ)) * (2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) *
      (-2 * (n : ℝ) * Real.sin ((n : ℝ) * t)) =
      -((2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ)) / Real.cos ((n : ℝ) * t)) *
        Real.sin ((n : ℝ) * t) := by
    rw [Real.rpow_sub h2c, Real.rpow_one]
    field_simp [hn_pos.ne', ht.ne']
  rw [hr_simp] at hr
  have hrC : HasDerivAt (fun s : ℝ => (((2 * Real.cos ((n : ℝ) * s)) ^ (1 / (n : ℝ)) : ℝ) : ℂ))
      (((-((2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ)) / Real.cos ((n : ℝ) * t)) *
        Real.sin ((n : ℝ) * t) : ℝ) : ℂ)) t :=
    hr.ofReal_comp
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    simpa [mul_comm] using h1.cexp
  refine (hrC.mul hexp).congr_deriv ?_
  have hcne : Complex.cos ((n : ℂ) * (t : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp [hcne]

private lemma norm_petal_deriv (n : ℕ) {t : ℝ} (ht : 0 < Real.cos ((n : ℝ) * t)) :
    ‖((((2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ)) / Real.cos ((n : ℝ) * t) : ℝ) : ℂ) *
      ((-(Real.sin ((n : ℝ) * t) : ℂ)) + (Real.cos ((n : ℝ) * t) : ℂ) * Complex.I)) *
      Complex.exp ((t : ℂ) * Complex.I)‖ =
    2 ^ (1 / (n : ℝ)) * (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) := by
  have h2c : 0 < 2 * Real.cos ((n : ℝ) * t) := by linarith
  have hsc : ‖(-(Real.sin ((n : ℝ) * t) : ℂ)) + (Real.cos ((n : ℝ) * t) : ℂ) * Complex.I‖ = 1 := by
    have hsq : ‖(-(Real.sin ((n : ℝ) * t) : ℂ)) + (Real.cos ((n : ℝ) * t) : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.neg_im,
        Complex.mul_im]
      nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ) * t)]
    nlinarith [norm_nonneg ((-(Real.sin ((n : ℝ) * t) : ℂ)) + (Real.cos ((n : ℝ) * t) : ℂ) * Complex.I), hsq]
  have hexp : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  rw [norm_mul, norm_mul, hsc, hexp, mul_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.rpow_pos_of_pos h2c _).le ht.le),
    Real.mul_rpow two_pos.le ht.le, mul_div_assoc, Real.rpow_sub ht, Real.rpow_one]

private lemma model_lemniscateLength_le (n : ℕ) (hn : 1 ≤ n) :
    Erdos114.lemniscateLength (X ^ n - 1) ≤
      ENNReal.ofReal (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let γ : ℝ → ℂ := fun t =>
    (((2 * Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ)) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let g : ℝ → ℝ := fun t =>
    2 ^ (1 / (n : ℝ)) * (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1)
  let S : Set ℂ := γ '' Set.Ico 0 (Real.pi / (2 * (n : ℝ)))
  have hcover : Erdos114.lemniscate (X ^ n - 1) ⊆
      ({0} : Set ℂ) ∪
      (⋃ k ∈ Finset.range n,
        ((fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) * z) '' S ∪
         (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
           starRingEnd ℂ z) '' S)) := by
    intro z hz
    by_cases hz0 : z = 0
    · exact Or.inl (by simp [hz0])
    · right
      have hnorm : ‖z ^ n - 1‖ = 1 := by
        simpa [Erdos114.lemniscate] using hz
      have hzn0 : ‖z‖ ^ n ≠ 0 := pow_ne_zero n (norm_ne_zero_iff.mpr hz0)
      set θ : ℝ := Complex.arg z
      have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      have hzn_polar : z ^ n = ((‖z‖ ^ n : ℝ) : ℂ) * Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [hz_polar]
        rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
        congr 2
        ring
      have hcos_eq : ‖z‖ ^ n = 2 * Real.cos ((n : ℝ) * θ) := by
        have hsq : ‖z ^ n - 1‖ ^ 2 = 1 := by rw [hnorm]; norm_num
        rw [← Complex.normSq_eq_norm_sq, hzn_polar, Complex.normSq_apply] at hsq
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, sub_zero, Complex.one_re,
          Complex.sub_im, Complex.mul_im, zero_mul, add_zero, Complex.one_im] at hsq
        have htrig := Real.sin_sq_add_cos_sq ((n : ℝ) * θ)
        have hfac : ‖z‖ ^ n * (‖z‖ ^ n - 2 * Real.cos ((n : ℝ) * θ)) = 0 := by
          linear_combination hsq - (‖z‖ ^ n) ^ 2 * htrig
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact absurd h0 hzn0
        · linarith
      have hcos_pos : 0 < Real.cos ((n : ℝ) * θ) := by
        have hpos : 0 < ‖z‖ ^ n := pow_pos (norm_pos_iff.mpr hz0) n
        linarith
      let m : ℤ := ⌊((n : ℝ) * θ + Real.pi) / (2 * Real.pi)⌋
      let u : ℝ := (n : ℝ) * θ - 2 * Real.pi * (m : ℝ)
      have hu_range : -Real.pi ≤ u ∧ u < Real.pi := by
        have hfl := Int.floor_le (((n : ℝ) * θ + Real.pi) / (2 * Real.pi))
        have hlt := Int.lt_floor_add_one (((n : ℝ) * θ + Real.pi) / (2 * Real.pi))
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        rw [le_div_iff₀ h2pi] at hfl
        rw [div_lt_iff₀ h2pi] at hlt
        exact ⟨by linarith, by linarith⟩
      have hcos_u : Real.cos u = Real.cos ((n : ℝ) * θ) := by
        have hper : (n : ℝ) * θ = u + (m : ℤ) * (2 * Real.pi) := by simp only [u]; ring
        rw [hper, Real.cos_add_int_mul_two_pi]
      have hu_half : -Real.pi / 2 < u ∧ u < Real.pi / 2 := by
        have hcu : 0 < Real.cos u := hcos_u.symm ▸ hcos_pos
        constructor
        · by_contra hle
          push Not at hle
          have hcos_le : Real.cos (-u) ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith : Real.pi / 2 ≤ -u) (by linarith [hu_range.1])
          rw [Real.cos_neg] at hcos_le
          linarith
        · by_contra hle
          push Not at hle
          have hcos_le : Real.cos u ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hu_range.2])
          linarith
      let k : ℕ := (m % (n : ℤ)).toNat
      have hk_lt : k < n := by
        have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
        have hlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
        omega
      have hk_int : (k : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
      have hq_eq : (m : ℤ) = (k : ℤ) + (n : ℤ) * (m / (n : ℤ)) := by
        rw [hk_int]; linarith [Int.emod_add_mul_ediv m (n : ℤ)]
      have hθ_eq : θ = 2 * Real.pi * (k : ℝ) / (n : ℝ) + u / (n : ℝ) +
          2 * Real.pi * ((m / (n : ℤ) : ℤ) : ℝ) := by
        have hm_real : (m : ℝ) = (k : ℝ) + (n : ℝ) * ((m / (n : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hq_eq
        have hu_eq : (n : ℝ) * θ = u + 2 * Real.pi * (m : ℝ) := by simp only [u]; ring
        rw [hm_real] at hu_eq
        field_simp [hn_pos.ne']
        linarith
      have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
            Complex.exp (((u / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [hθ_eq]
        have hrew : (((2 * Real.pi * (k : ℝ) / (n : ℝ) + u / (n : ℝ) +
            2 * Real.pi * ((m / (n : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
            (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) +
              ((u / (n : ℝ) : ℝ) : ℂ) * Complex.I) +
            ((m / (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [hrew, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
      have hnorm_z : ‖z‖ = (2 * Real.cos u) ^ (1 / (n : ℝ)) := by
        have h1 : ‖z‖ ^ n = 2 * Real.cos u := hcos_u.symm ▸ hcos_eq
        have h2 : (‖z‖ ^ (n : ℝ)) ^ (1 / (n : ℝ)) = ‖z‖ := by
          rw [← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel hn_pos.ne', Real.rpow_one]
        rw [← h2, Real.rpow_natCast, h1]
      refine Set.mem_biUnion (Finset.mem_range.mpr hk_lt) ?_
      by_cases hu0 : 0 ≤ u
      · left
        refine ⟨γ (u / (n : ℝ)), ⟨u / (n : ℝ), ⟨div_nonneg hu0 hn_pos.le, ?_⟩, rfl⟩, ?_⟩
        · rw [div_lt_div_iff₀ hn_pos (by positivity)]
          nlinarith [hu_half.2]
        · dsimp [γ]
          rw [mul_div_cancel₀ u hn_pos.ne']
          conv_rhs => rw [hz_polar, hexp_θ, hnorm_z]
          ring
      · right
        push Not at hu0
        refine ⟨γ (-u / (n : ℝ)), ⟨-u / (n : ℝ), ⟨div_nonneg (by linarith) hn_pos.le, ?_⟩, rfl⟩, ?_⟩
        · rw [div_lt_div_iff₀ hn_pos (by positivity)]
          nlinarith [hu_half.1]
        · dsimp [γ]
          rw [mul_div_cancel₀ (-u) hn_pos.ne', Real.cos_neg, map_mul, Complex.conj_ofReal,
            ← Complex.exp_conj]
          have hconj : starRingEnd ℂ (((-u / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
              ((u / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
            rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
            push_cast; ring
          rw [hconj]
          conv_rhs => rw [hz_polar, hexp_θ, hnorm_z]
          ring
  have hlen_le : Erdos114.lemniscateLength (X ^ n - 1) ≤ (2 * (n : ENNReal)) * μH[1] S := by
    rw [Erdos114.lemniscateLength]
    have h0 : μH[1] ({0} : Set ℂ) = 0 := by
      have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
      exact (Set.finite_singleton 0).measure_zero _
    have hrot : ∀ k : ℕ,
        μH[1] ((fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) * z) '' S) =
        μH[1] S := by
      intro k
      set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
      have hω : ‖ω‖ = 1 := by
        have hrew : 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
            (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        simp only [ω, hrew, Complex.norm_exp_ofReal_mul_I]
      have hne : ω ≠ 0 := by intro h; simp [h] at hω
      let e : ℂ ≃ᵢ ℂ :=
        { toFun := fun z => ω * z
          invFun := fun z => ω⁻¹ * z
          left_inv := fun z => by simp [hne]
          right_inv := fun z => by simp [hne]
          isometry_toFun := Isometry.of_dist_eq fun a b => by
            rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hω, one_mul] }
      exact e.hausdorffMeasure_image 1 S
    have hconj : ∀ k : ℕ,
        μH[1] ((fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
          starRingEnd ℂ z) '' S) = μH[1] S := by
      intro k
      set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
      have hω : ‖ω‖ = 1 := by
        have hrew : 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
            (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        simp only [ω, hrew, Complex.norm_exp_ofReal_mul_I]
      have hne : ω ≠ 0 := by intro h; simp [h] at hω
      let e : ℂ ≃ᵢ ℂ :=
        { toFun := fun z => ω * starRingEnd ℂ z
          invFun := fun z => starRingEnd ℂ (ω⁻¹ * z)
          left_inv := fun z => by simp [hne]
          right_inv := fun z => by simp [hne]
          isometry_toFun := Isometry.of_dist_eq fun a b => by
            rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hω, one_mul, ← map_sub,
              Complex.norm_conj] }
      exact e.hausdorffMeasure_image 1 S
    calc μH[1] (Erdos114.lemniscate (X ^ n - 1))
        ≤ μH[1] (({0} : Set ℂ) ∪
            (⋃ k ∈ Finset.range n,
              ((fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) * z) '' S ∪
               (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
                 starRingEnd ℂ z) '' S))) := measure_mono hcover
      _ ≤ μH[1] ({0} : Set ℂ) +
          μH[1] (⋃ k ∈ Finset.range n,
            ((fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) * z) '' S ∪
             (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
               starRingEnd ℂ z) '' S)) := measure_union_le _ _
      _ ≤ 0 + ∑ k ∈ Finset.range n,
            μH[1] ((fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) * z) '' S ∪
              (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
                starRingEnd ℂ z) '' S) := by
          rw [h0, zero_add, zero_add]
          exact measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range n, (μH[1] S + μH[1] S) := by
          rw [zero_add]
          refine Finset.sum_le_sum fun k _ => ?_
          calc μH[1] _ ≤ μH[1] _ + μH[1] _ := measure_union_le _ _
            _ = μH[1] S + μH[1] S := by rw [hrot k, hconj k]
      _ = (2 * (n : ENNReal)) * μH[1] S := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hsub_le : ∀ a : ℝ, 0 < a → a < Real.pi / (2 * (n : ℝ)) →
      μH[1] (γ '' Set.Icc 0 a) ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..a, g t) := by
    intro a ha0 ha_lt
    have hcos_pos_on : ∀ t ∈ Set.Icc (0 : ℝ) a, 0 < Real.cos ((n : ℝ) * t) := by
      intro t ht
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · nlinarith [ht.1, Real.pi_pos]
      · have : (n : ℝ) * a < Real.pi / 2 := by
          rw [lt_div_iff₀ (by positivity)] at ha_lt; linarith
        nlinarith [ht.2]
    have hg_mono : MonotoneOn g (Set.Icc 0 a) := by
      intro t1 ht1 t2 ht2 h12
      dsimp [g]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos two_pos _).le
      have hcos_anti : Real.cos ((n : ℝ) * t2) ≤ Real.cos ((n : ℝ) * t1) := by
        refine Real.antitoneOn_cos ?_ ?_ (mul_le_mul_of_nonneg_left h12 hn_pos.le)
        · refine ⟨mul_nonneg hn_pos.le ht1.1, ?_⟩
          have : (n : ℝ) * a < Real.pi / 2 := by
            rw [lt_div_iff₀ (by positivity)] at ha_lt; linarith
          nlinarith [ht1.2, Real.pi_pos]
        · refine ⟨mul_nonneg hn_pos.le ht2.1, ?_⟩
          have : (n : ℝ) * a < Real.pi / 2 := by
            rw [lt_div_iff₀ (by positivity)] at ha_lt; linarith
          nlinarith [ht2.2, Real.pi_pos]
      have hexp_le : 1 / (n : ℝ) - 1 ≤ 0 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ this hn_pos.le
        linarith
      exact Real.rpow_le_rpow_of_nonpos (hcos_pos_on t2 ht2) hcos_anti hexp_le
    have hg_cont : ContinuousOn g (Set.Icc 0 a) := by
      refine continuousOn_const.mul ?_
      refine (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.rpow_const ?_
      intro t ht
      exact Or.inl (hcos_pos_on t ht).ne'
    have hg_int : IntervalIntegrable g volume 0 a :=
      (hg_cont.mono (by rw [Set.uIcc_of_le ha0.le])).intervalIntegrable
    have hforM : ∀ M : ℕ, 1 ≤ M →
        μH[1] (γ '' Set.Icc 0 a) ≤
          ENNReal.ofReal ((∫ t in (0 : ℝ)..a, g t) + g a * (a / (M : ℝ))) := by
      intro M hM
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
      have hpart : Set.Icc 0 a ⊆
          ⋃ j ∈ Finset.range M, Set.Icc ((j : ℝ) * a / (M : ℝ)) (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) := by
        intro t ht
        by_cases hta : t = a
        · refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.sub_lt hM zero_lt_one)) ?_
          rw [hta, Nat.sub_add_cancel hM]
          refine ⟨?_, by rw [mul_div_cancel_left₀ a hM_pos.ne']⟩
          rw [div_le_iff₀ hM_pos]
          have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
          nlinarith [ha0]
        · let j : ℕ := Nat.floor (t * (M : ℝ) / a)
          have hj_lt : j < M := by
            rw [Nat.floor_lt (div_nonneg (mul_nonneg ht.1 hM_pos.le) ha0.le)]
            rw [div_lt_iff₀ ha0]
            have : t < a := lt_of_le_of_ne ht.2 hta
            nlinarith [hM_pos]
          refine Set.mem_biUnion (Finset.mem_range.mpr hj_lt) ?_
          constructor
          · have hfl := Nat.floor_le (div_nonneg (mul_nonneg ht.1 hM_pos.le) ha0.le)
            rw [le_div_iff₀ ha0] at hfl
            rw [div_le_iff₀ hM_pos]
            nlinarith
          · have hlt := Nat.lt_floor_add_one (t * (M : ℝ) / a)
            rw [div_lt_iff₀ ha0] at hlt
            rw [le_div_iff₀ hM_pos]
            push_cast
            nlinarith
      have hpiece : ∀ j ∈ Finset.range M,
          μH[1] (γ '' Set.Icc ((j : ℝ) * a / (M : ℝ)) (((j + 1 : ℕ) : ℝ) * a / (M : ℝ))) ≤
            ENNReal.ofReal (g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ))) := by
        intro j hj
        have hj_lt : j < M := Finset.mem_range.mp hj
        set t0 : ℝ := (j : ℝ) * a / (M : ℝ)
        set t1 : ℝ := ((j + 1 : ℕ) : ℝ) * a / (M : ℝ)
        have ht01 : t0 ≤ t1 := by
          dsimp [t0, t1]
          rw [div_le_div_iff_of_pos_right hM_pos]
          have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
          nlinarith [ha0]
        have hsubI : Set.Icc t0 t1 ⊆ Set.Icc 0 a := by
          intro t ht
          refine ⟨le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg j) ha0.le) hM_pos.le) ht.1, ?_⟩
          have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_lt
          have ht1_le : t1 ≤ a := by
            dsimp [t1]; rw [div_le_iff₀ hM_pos]; nlinarith [ha0]
          exact ht.2.trans ht1_le
        have hgt1_nn : 0 ≤ g t1 :=
          mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
            (Real.rpow_pos_of_pos (hcos_pos_on t1 (hsubI ⟨ht01, le_rfl⟩)) _).le
        let K : NNReal := ⟨g t1, hgt1_nn⟩
        have hlip : LipschitzOnWith K γ (Set.Icc t0 t1) := by
          refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc t0 t1)
            (fun t ht => (hasDerivAt_petal n hn (hcos_pos_on t (hsubI ht))).hasDerivWithinAt)
            (fun t ht => ?_)
          change ‖_‖ ≤ g t1
          rw [norm_petal_deriv n (hcos_pos_on t (hsubI ht))]
          exact hg_mono (hsubI ht) (hsubI ⟨ht01, le_rfl⟩) ht.2
        have himg := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
        rw [ENNReal.rpow_one, MeasureTheory.hausdorffMeasure_real, Real.volume_Icc] at himg
        have hdiff : t1 - t0 = a / (M : ℝ) := by
          dsimp [t0, t1]; push_cast; ring
        rw [hdiff] at himg
        have hK_eq : (K : ENNReal) = ENNReal.ofReal (g t1) :=
          (ENNReal.ofReal_eq_coe_nnreal hgt1_nn).symm
        rw [hK_eq, ← ENNReal.ofReal_mul hgt1_nn] at himg
        exact himg
      have hsum_le : ∑ j ∈ Finset.range M, g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ)) ≤
          (∫ t in (0 : ℝ)..a, g t) + g a * (a / (M : ℝ)) := by
        have hsplit_sum :
            ∑ j ∈ Finset.range M, g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ)) =
            (∑ j ∈ Finset.range (M - 1), g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ))) +
            g a * (a / (M : ℝ)) := by
          conv_lhs => rw [← Nat.sub_add_cancel hM, Finset.sum_range_succ]
          rw [Nat.sub_add_cancel hM, mul_div_cancel_left₀ a hM_pos.ne']
        rw [hsplit_sum]
        have h_int_ge :
            ∑ j ∈ Finset.range (M - 1), g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ)) ≤
            ∫ t in (0 : ℝ)..a, g t := by
          have hsum_int :
              ∑ j ∈ Finset.range M,
                ∫ t in ((j : ℝ) * a / (M : ℝ))..(((j + 1 : ℕ) : ℝ) * a / (M : ℝ)), g t =
              ∫ t in (0 : ℝ)..a, g t := by
            have h := intervalIntegral.sum_integral_adjacent_intervals
              (a := fun j : ℕ => (j : ℝ) * a / (M : ℝ)) (f := g) (μ := volume) (n := M)
              (fun j hj => by
                have hsubI : Set.uIcc ((j : ℝ) * a / (M : ℝ)) (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) ⊆
                    Set.uIcc 0 a := by
                  have hle : (j : ℝ) * a / (M : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * a / (M : ℝ) := by
                    rw [div_le_div_iff_of_pos_right hM_pos]
                    have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
                    nlinarith [ha0]
                  rw [Set.uIcc_of_le hle, Set.uIcc_of_le ha0.le]
                  intro t ht
                  have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
                  exact ⟨le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg j) ha0.le) hM_pos.le) ht.1,
                    ht.2.trans (by rw [div_le_iff₀ hM_pos]; nlinarith [ha0])⟩
                exact hg_int.mono_set hsubI)
            simpa [mul_div_cancel_left₀ a hM_pos.ne'] using h
          rw [← hsum_int]
          have hfirst_nn : 0 ≤ ∫ t in (0 : ℝ)..(a / (M : ℝ)), g t := by
            refine intervalIntegral.integral_nonneg (div_nonneg ha0.le hM_pos.le) fun t ht => ?_
            have htI : t ∈ Set.Icc 0 a := ⟨ht.1, ht.2.trans (div_le_self ha0.le (by exact_mod_cast hM))⟩
            exact mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
              (Real.rpow_pos_of_pos (hcos_pos_on t htI) _).le
          have hshift :
              ∑ j ∈ Finset.range M,
                ∫ t in ((j : ℝ) * a / (M : ℝ))..(((j + 1 : ℕ) : ℝ) * a / (M : ℝ)), g t =
              (∫ t in (0 : ℝ)..(a / (M : ℝ)), g t) +
              ∑ j ∈ Finset.range (M - 1),
                ∫ t in (((j + 1 : ℕ) : ℝ) * a / (M : ℝ))..(((j + 2 : ℕ) : ℝ) * a / (M : ℝ)), g t := by
            conv_lhs => rw [← Nat.sub_add_cancel hM, Finset.sum_range_succ']
            rw [Nat.sub_add_cancel hM]
            simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, Nat.cast_one, one_mul]
            rw [add_comm]
          rw [hshift]
          have hterm_le :
              ∑ j ∈ Finset.range (M - 1), g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ)) ≤
              ∑ j ∈ Finset.range (M - 1),
                ∫ t in (((j + 1 : ℕ) : ℝ) * a / (M : ℝ))..(((j + 2 : ℕ) : ℝ) * a / (M : ℝ)), g t := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < M - 1 := Finset.mem_range.mp hj
            set s0 : ℝ := ((j + 1 : ℕ) : ℝ) * a / (M : ℝ)
            set s1 : ℝ := ((j + 2 : ℕ) : ℝ) * a / (M : ℝ)
            have hs01 : s0 ≤ s1 := by
              dsimp [s0, s1]
              rw [div_le_div_iff_of_pos_right hM_pos]
              have : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + 1)
              nlinarith [ha0]
            have hsubI : Set.Icc s0 s1 ⊆ Set.Icc 0 a := by
              intro t ht
              have hj2 : ((j + 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show j + 2 ≤ M by omega)
              exact ⟨le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0.le) hM_pos.le) ht.1,
                ht.2.trans (by dsimp [s1]; rw [div_le_iff₀ hM_pos]; nlinarith [ha0])⟩
            have hdiff : s1 - s0 = a / (M : ℝ) := by
              dsimp [s0, s1]; push_cast; ring
            have hconst : ∫ _t in s0..s1, g s0 = g s0 * (a / (M : ℝ)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hdiff, mul_comm]
            rw [← hconst]
            refine intervalIntegral.integral_mono_on hs01 intervalIntegrable_const
              (hg_int.mono_set (by rw [Set.uIcc_of_le hs01, Set.uIcc_of_le ha0.le]; exact hsubI))
              fun t ht => hg_mono (hsubI ⟨le_rfl, hs01⟩) (hsubI ht) ht.1
          linarith
        linarith
      calc μH[1] (γ '' Set.Icc 0 a)
          ≤ μH[1] (⋃ j ∈ Finset.range M,
              γ '' Set.Icc ((j : ℝ) * a / (M : ℝ)) (((j + 1 : ℕ) : ℝ) * a / (M : ℝ))) := by
            refine measure_mono ?_
            rintro _ ⟨t, ht, rfl⟩
            obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.mp (hpart ht)
            exact Set.mem_iUnion₂.mpr ⟨j, hj, t, htj, rfl⟩
        _ ≤ ∑ j ∈ Finset.range M,
              μH[1] (γ '' Set.Icc ((j : ℝ) * a / (M : ℝ)) (((j + 1 : ℕ) : ℝ) * a / (M : ℝ))) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.range M,
              ENNReal.ofReal (g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ))) :=
            Finset.sum_le_sum hpiece
        _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
              g (((j + 1 : ℕ) : ℝ) * a / (M : ℝ)) * (a / (M : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j hj
            have hj_lt : j < M := Finset.mem_range.mp hj
            have ht1I : ((j + 1 : ℕ) : ℝ) * a / (M : ℝ) ∈ Set.Icc 0 a := by
              have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj_lt
              exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0.le) hM_pos.le,
                by rw [div_le_iff₀ hM_pos]; nlinarith [ha0]⟩
            exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
              (Real.rpow_pos_of_pos (hcos_pos_on _ ht1I) _).le) (div_nonneg ha0.le hM_pos.le)
        _ ≤ ENNReal.ofReal ((∫ t in (0 : ℝ)..a, g t) + g a * (a / (M : ℝ))) :=
            ENNReal.ofReal_le_ofReal hsum_le
    have htend : Tendsto (fun M : ℕ =>
        ENNReal.ofReal ((∫ t in (0 : ℝ)..a, g t) + g a * (a / (M : ℝ))))
        atTop (𝓝 (ENNReal.ofReal (∫ t in (0 : ℝ)..a, g t))) := by
      have h1 : Tendsto (fun M : ℕ => g a * (a / (M : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_mul (g a)
      have h2 : Tendsto (fun M : ℕ => (∫ t in (0 : ℝ)..a, g t) + g a * (a / (M : ℝ)))
          atTop (𝓝 (∫ t in (0 : ℝ)..a, g t)) := by
        simpa using tendsto_const_nhds.add h1
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hforM⟩)
  have hint_le : ∀ a : ℝ, 0 < a → a < Real.pi / (2 * (n : ℝ)) →
      ∫ t in (0 : ℝ)..a, g t ≤
        (1 / (2 * (n : ℝ))) *
          (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
            Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) := by
    intro a ha0 ha_lt
    have hna_lt : (n : ℝ) * a < Real.pi / 2 := by
      rw [lt_div_iff₀ (by positivity)] at ha_lt; linarith
    have hbg := real_Gamma_mul_Gamma_eq_beta (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity)
    rw [Real.Gamma_one_half_eq] at hbg
    have hGpos : 0 < Real.Gamma ((1 + 1 / (n : ℝ)) / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hbeta_eq :
        Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
          Real.Gamma ((1 + 1 / (n : ℝ)) / 2) =
        ∫ s in (0 : ℝ)..1, s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (1 / (2 * (n : ℝ)) - 1) := by
      rw [div_eq_iff hGpos.ne', show (1 + 1 / (n : ℝ)) / 2 = 1 / 2 + 1 / (2 * (n : ℝ)) by ring,
        show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num]
      linarith [hbg]
    have hbeta_int : IntervalIntegrable
        (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (1 / (2 * (n : ℝ)) - 1)) volume 0 1 := by
      have h := real_beta_integrable (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity)
      rwa [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
    have hcos_pos_on : ∀ t ∈ Set.Icc (0 : ℝ) a, 0 < Real.cos ((n : ℝ) * t) := by
      intro t ht
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, hna_lt]⟩
    have hg_cont : ContinuousOn g (Set.Icc 0 a) := by
      refine continuousOn_const.mul ?_
      refine (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.rpow_const ?_
      intro t ht; exact Or.inl (hcos_pos_on t ht).ne'
    have hδ_le : ∀ δ : ℝ, δ ∈ Set.Ioo 0 a →
        ∫ t in δ..a, g t ≤
          (1 / (2 * (n : ℝ))) * (2 ^ (1 / (n : ℝ)) *
            ∫ s in (0 : ℝ)..1, s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (1 / (2 * (n : ℝ)) - 1)) := by
      intro δ hδ
      let φ : ℝ → ℝ := fun t => (Real.sin ((n : ℝ) * t)) ^ 2
      let φ' : ℝ → ℝ := fun t => 2 * (n : ℝ) * Real.sin ((n : ℝ) * t) * Real.cos ((n : ℝ) * t)
      let ψ : ℝ → ℝ := fun s => s ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (1 / (2 * (n : ℝ)) - 1)
      have hφ_deriv : ∀ t ∈ Set.uIcc δ a, HasDerivAt φ (φ' t) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => (n : ℝ) * s) (n : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (n : ℝ)
        have h2 := (Real.hasDerivAt_sin ((n : ℝ) * t)).comp t h1
        exact (h2.pow 2).congr_deriv (by dsimp [φ']; ring)
      have hφ'_cont : ContinuousOn φ' (Set.uIcc δ a) := by
        exact ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
      have hsin_pos : ∀ t ∈ Set.uIcc δ a, 0 < Real.sin ((n : ℝ) * t) := by
        intro t ht
        rw [Set.uIcc_of_le hδ.2.le] at ht
        exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1, hδ.1]) (by nlinarith [ht.2, hna_lt, Real.pi_pos])
      have hcos_pos : ∀ t ∈ Set.uIcc δ a, 0 < Real.cos ((n : ℝ) * t) := by
        intro t ht
        rw [Set.uIcc_of_le hδ.2.le] at ht
        exact hcos_pos_on t ⟨le_trans hδ.1.le ht.1, ht.2⟩
      have hψ_cont : ContinuousOn ψ (φ '' Set.uIcc δ a) := by
        rintro s ⟨t, ht, rfl⟩
        have hs0 : 0 < φ t := pow_pos (hsin_pos t ht) 2
        have h1s : 0 < 1 - φ t := by
          have : 1 - φ t = (Real.cos ((n : ℝ) * t)) ^ 2 := by
            dsimp [φ]; linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * t)]
          rw [this]; exact pow_pos (hcos_pos t ht) 2
        exact ((continuousAt_id.rpow_const (Or.inl hs0.ne')).mul
          ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1s.ne'))).continuousWithinAt
      have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hψ_cont
      have hpt : ∀ t ∈ Set.uIcc δ a, ψ (φ t) * φ' t =
          2 * (n : ℝ) * (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) := by
        intro t ht
        have hs : 0 < Real.sin ((n : ℝ) * t) := hsin_pos t ht
        have hc : 0 < Real.cos ((n : ℝ) * t) := hcos_pos t ht
        have h1m : 1 - φ t = (Real.cos ((n : ℝ) * t)) ^ 2 := by
          dsimp [φ]; linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * t)]
        dsimp [ψ, φ']
        rw [h1m]
        have h1 : (Real.sin ((n : ℝ) * t) ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sin ((n : ℝ) * t))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
            show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        have h2 : (Real.cos ((n : ℝ) * t) ^ 2) ^ (1 / (2 * (n : ℝ)) - 1) =
            (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
          congr 1; push_cast; field_simp [hn_pos.ne']
        rw [h1, h2]
        have h3 : (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 2) * Real.cos ((n : ℝ) * t) =
            (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one (Real.cos ((n : ℝ) * t))]
          rw [← Real.rpow_add hc]; congr 1; ring
        have hmul : (Real.sin ((n : ℝ) * t))⁻¹ * (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 2) *
            (2 * (n : ℝ) * Real.sin ((n : ℝ) * t) * Real.cos ((n : ℝ) * t)) =
            2 * (n : ℝ) * ((Real.sin ((n : ℝ) * t))⁻¹ * Real.sin ((n : ℝ) * t)) *
              ((Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 2) * Real.cos ((n : ℝ) * t)) := by ring
        rw [hmul, inv_mul_cancel₀ hs.ne', mul_one, h3]
      have hcomp_eq : 2 * (n : ℝ) * ∫ t in δ..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) =
          ∫ s in φ δ..φ a, ψ s := by
        rw [← intervalIntegral.integral_const_mul, ← hsub]
        exact intervalIntegral.integral_congr fun t ht => (hpt t ht).symm
      have hφ_le : φ δ ≤ φ a := by
        dsimp [φ]
        have hsin_le : Real.sin ((n : ℝ) * δ) ≤ Real.sin ((n : ℝ) * a) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by nlinarith [hδ.1, Real.pi_pos]) hna_lt.le (mul_le_mul_of_nonneg_left hδ.2.le hn_pos.le)
        exact pow_le_pow_left₀ (hsin_pos δ (Set.left_mem_uIcc)).le hsin_le 2
      have hφδ0 : 0 ≤ φ δ := sq_nonneg _
      have hφa1 : φ a ≤ 1 := Real.sin_sq_le_one _
      have hsub_int : ∫ s in φ δ..φ a, ψ s ≤ ∫ s in (0 : ℝ)..1, ψ s := by
        have hi0 : IntervalIntegrable ψ volume 0 (φ δ) :=
          hbeta_int.mono_set (by rw [Set.uIcc_of_le hφδ0, Set.uIcc_of_le zero_le_one]; intro s hs; exact ⟨hs.1, hs.2.trans (hφ_le.trans hφa1)⟩)
        have hi1 : IntervalIntegrable ψ volume (φ δ) (φ a) :=
          hbeta_int.mono_set (by rw [Set.uIcc_of_le hφ_le, Set.uIcc_of_le zero_le_one]; intro s hs; exact ⟨hφδ0.trans hs.1, hs.2.trans hφa1⟩)
        have hi2 : IntervalIntegrable ψ volume (φ a) 1 :=
          hbeta_int.mono_set (by rw [Set.uIcc_of_le hφa1, Set.uIcc_of_le zero_le_one]; intro s hs; exact ⟨(hφδ0.trans hφ_le).trans hs.1, hs.2⟩)
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi0 hi1
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hi0.trans hi1) hi2
        have hnn0 : 0 ≤ ∫ s in (0 : ℝ)..φ δ, ψ s :=
          intervalIntegral.integral_nonneg hφδ0 fun s hs =>
            mul_nonneg (Real.rpow_nonneg hs.1 _) (Real.rpow_nonneg (by linarith [hs.2, hφ_le, hφa1]) _)
        have hnn2 : 0 ≤ ∫ s in φ a..1, ψ s :=
          intervalIntegral.integral_nonneg hφa1 fun s hs =>
            mul_nonneg (Real.rpow_nonneg ((hφδ0.trans hφ_le).trans hs.1) _)
              (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
        linarith
      have hgd : ∫ t in δ..a, g t =
          2 ^ (1 / (n : ℝ)) * ∫ t in δ..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) := by
        dsimp [g]; exact intervalIntegral.integral_const_mul _ _
      rw [hgd]
      have hdiv : ∫ t in δ..a, (Real.cos ((n : ℝ) * t)) ^ (1 / (n : ℝ) - 1) ≤
          (1 / (2 * (n : ℝ))) * ∫ s in (0 : ℝ)..1, ψ s := by
        have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h2n_pos]
        linarith [hcomp_eq, hsub_int]
      have hmul := mul_le_mul_of_nonneg_left hdiv (Real.rpow_pos_of_pos two_pos (1 / (n : ℝ))).le
      linarith
    have hg_int : IntervalIntegrable g volume 0 a :=
      (hg_cont.mono (by rw [Set.uIcc_of_le ha0.le])).intervalIntegrable
    have htend : Tendsto (fun δ : ℝ => ∫ t in δ..a, g t) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in (0 : ℝ)..a, g t)) := by
      have hcont : ContinuousOn (fun x : ℝ => ∫ t in (0 : ℝ)..x, g t) (Set.Icc 0 a) := by
        simpa [Set.uIcc_of_le ha0.le] using
          intervalIntegral.continuousOn_primitive_interval' hg_int (by simp [ha0.le])
      have h0 : Tendsto (fun δ : ℝ => ∫ t in (0 : ℝ)..δ, g t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc0 := (hcont 0 ⟨le_rfl, ha0.le⟩).tendsto
        rw [intervalIntegral.integral_same] at hc0
        refine hc0.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT ha0] with δ hδ
        exact ⟨hδ.1.le, hδ.2.le⟩
      have hsub := (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..a, g t)).sub h0
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ha0] with δ hδ
      have hi1 : IntervalIntegrable g volume 0 δ :=
        hg_int.mono_set (by rw [Set.uIcc_of_le hδ.1.le, Set.uIcc_of_le ha0.le]; intro t ht; exact ⟨ht.1, ht.2.trans hδ.2.le⟩)
      have hi2 : IntervalIntegrable g volume δ a :=
        hg_int.mono_set (by rw [Set.uIcc_of_le hδ.2.le, Set.uIcc_of_le ha0.le]; intro t ht; exact ⟨hδ.1.le.trans ht.1, ht.2⟩)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hlim := le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT ha0] with δ hδ
      exact hδ_le δ hδ)
    have hrew : 2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma ((1 + 1 / (n : ℝ)) / 2) =
        2 ^ (1 / (n : ℝ)) * (Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
          Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) := by ring
    rw [hrew, hbeta_eq]
    exact hlim
  let A : ℕ → ℝ := fun m => (1 - 1 / ((m + 2 : ℕ) : ℝ)) * (Real.pi / (2 * (n : ℝ)))
  have hA_mono : Monotone A := by
    intro i j hij
    dsimp [A]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ≤ 1 / ((i + 2 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
    linarith
  have hS_eq : S = ⋃ m : ℕ, γ '' Set.Icc 0 (A m) := by
    ext z
    simp only [S, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hpos : 0 < Real.pi / (2 * (n : ℝ)) - t := sub_pos.mpr ht1
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hpos (show 0 < Real.pi / (2 * (n : ℝ)) by positivity))
      refine ⟨m, t, ⟨ht0, ?_⟩, rfl⟩
      dsimp [A]
      have hle : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ (m + 1))
      rw [lt_div_iff₀ (show 0 < Real.pi / (2 * (n : ℝ)) by positivity)] at hm
      have h1 : 1 / ((m + 2 : ℕ) : ℝ) * (Real.pi / (2 * (n : ℝ))) ≤
          1 / ((m + 1 : ℕ) : ℝ) * (Real.pi / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      have h2 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h2] at hm
      linarith
    · rintro ⟨m, t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨t, ⟨ht0, lt_of_le_of_lt ht1 ?_⟩, rfl⟩
      dsimp [A]
      have h1 : 1 - 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
        have : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
        linarith
      have hpi2n : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
      nlinarith [h1, hpi2n]
  have hS_le : μH[1] S ≤
      ENNReal.ofReal ((1 / (2 * (n : ℝ))) *
        (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
          Real.Gamma ((1 + 1 / (n : ℝ)) / 2))) := by
    rw [hS_eq]
    have hmon : Monotone (fun m : ℕ => γ '' Set.Icc 0 (A m)) :=
      fun i j hij => Set.image_mono (Set.Icc_subset_Icc_right (hA_mono hij))
    rw [hmon.measure_iUnion]
    refine iSup_le fun m => ?_
    have hAm0 : 0 < A m := by
      dsimp [A]
      have h1 : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast (show 1 < m + 2 by omega)
      exact mul_pos (by linarith) (by positivity)
    have hAm_lt : A m < Real.pi / (2 * (n : ℝ)) := by
      dsimp [A]
      have h1 : 1 - 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
        have : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
        linarith
      have hpi2n : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
      nlinarith [h1, hpi2n]
    exact (hsub_le (A m) hAm0 hAm_lt).trans (ENNReal.ofReal_le_ofReal (hint_le (A m) hAm0 hAm_lt))
  calc Erdos114.lemniscateLength (X ^ n - 1)
      ≤ (2 * (n : ENNReal)) * μH[1] S := hlen_le
    _ ≤ (2 * (n : ENNReal)) * ENNReal.ofReal ((1 / (2 * (n : ℝ))) *
          (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
            Real.Gamma ((1 + 1 / (n : ℝ)) / 2))) :=
        mul_le_mul_right hS_le _
    _ = ENNReal.ofReal (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
          Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) := by
        have h2n : (2 * (n : ENNReal)) = ENNReal.ofReal (2 * (n : ℝ)) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
        rw [h2n, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hn_pos.ne']

/-- Unit-critical-value majorant (Eremenko-Hayman, lem:extremizers) for monic degree-n
polynomials with critical values in the closed unit disk. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧
      Erdos114.lemniscateLength Q ≤ Erdos114.lemniscateLength q ∧
      ∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1

/-- Universal length bound (prop:new-mass) for monic degree-n polynomials with all critical
values on the unit circle and at least two distinct critical values. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    Erdos114.lemniscateLength q ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
      Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn Q hQ hdQ hcrit
  obtain ⟨q, hq, hdq, hlen, hunit⟩ := h1 n hn Q hQ hdQ hcrit
  apply hlen.trans
  by_cases hm : ∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y
  · exact h2 n hn q hq hdq hunit hm
  · have hv : ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ x : ℂ, q.derivative.IsRoot x → q.eval x = v := by
      by_cases he : ∃ y : ℂ, q.derivative.IsRoot y
      · obtain ⟨y, hy⟩ := he
        exact ⟨q.eval y, hunit y hy, fun x hx => by
          by_contra hne
          exact hm ⟨x, y, hx, hy, hne⟩⟩
      · exact ⟨1, norm_one, fun x hx => (he ⟨x, hx⟩).elim⟩
    obtain ⟨v, huv, hv⟩ := hv
    have hq_eq : Erdos114.lemniscateLength q = Erdos114.lemniscateLength (X ^ n - 1) := by
      simpa [hdq] using OMA.R_Erdos114_erdos_114_R1.length_eq_of_one_unit_critical_value
        q hq (hdq ▸ (by omega : 0 < n)) v huv hv
    rw [hq_eq]
    exact (model_lemniscateLength_le n (by omega)).trans
      (ENNReal.ofReal_le_ofReal (model_length_le_Un n hn))

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
