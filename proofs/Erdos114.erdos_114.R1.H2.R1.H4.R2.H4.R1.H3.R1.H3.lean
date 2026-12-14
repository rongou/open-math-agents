import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1
import Mathlib

/-!
Gamma numerics for Erdos 114 step R1.H2.R1.H4.R2.H4.R1.H3.R1.H3 (n from 16 to 27).
The lemmas are those of step R1.H2.R1.H1.R1.H1.R1.H3; only the final degree range changes.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1_H3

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

private lemma exp_sub_exp_neg_ge_two_mul {u : ℝ} (hu : 0 ≤ u) :
    2 * u ≤ Real.exp u - Real.exp (-u) := by
  have hsum : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hp : 0 < 1 + u + u ^ 2 / 2 := by positivity
  have hinv : Real.exp (-u) ≤ (1 + u + u ^ 2 / 2)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hp hsum
  have halg : 2 * u ≤ (1 + u + u ^ 2 / 2) - (1 + u + u ^ 2 / 2)⁻¹ := by
    rw [le_sub_iff_add_le, ← mul_le_mul_iff_of_pos_right hp]
    rw [add_mul, inv_mul_cancel₀ hp.ne']
    nlinarith [sq_nonneg (u ^ 2)]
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

private lemma beta_gap_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    8 * Real.log 2 ≤
      2 ^ x * Real.sqrt Real.pi * Real.Gamma (x / 2) / Real.Gamma ((1 + x) / 2) +
      2 * Real.pi * Real.Gamma (-x) / Real.Gamma ((1 - x) / 2) ^ 2 := by
  have hx2 : 0 < x / 2 := by linarith
  have h1x : 0 < 1 - x := by linarith
  have h1x2 : 0 < 1 - x / 2 := by linarith
  have hb : 0 < (1 - x) / 2 := by linarith
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  -- Rewrite J(x) as a beta integral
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
  -- Rewrite J(-x) as a beta integral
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
  -- Define LHS(ε) and RHS(ε) on [ε, 1 - ε]
  let f1 : ℝ → ℝ := fun t => t ^ (x / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ))
  let f2 : ℝ → ℝ := fun t => t ^ (-x / 2) * (1 - t) ^ (-(1 / 2 : ℝ))
  let F : ℝ → ℝ := fun t => t ^ (-x / 2) * ((1 - t) ^ (1 / 2 : ℝ) - 1)
  let G : ℝ → ℝ := fun t => -2 * Real.log (1 + Real.sqrt (1 - t))
  let L : ℝ → ℝ := fun ε =>
    2 ^ x * (∫ t in ε..(1 - ε), f1 t) - 2 ^ (-x) * ((1 - x) / x) * (∫ t in ε..(1 - ε), f2 t)
  let R : ℝ → ℝ := fun ε =>
    (2 ^ (x + 1) / x) * ((1 - ε) ^ (x / 2) - ε ^ (x / 2)) +
    (2 ^ (1 - x) / x) * (F (1 - ε) - F ε) +
    2 * (G (1 - ε) - G ε)
  have hf1_int : IntervalIntegrable f1 volume 0 1 := by
    have h := real_beta_integrable hx2 hhalf
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
    exact h
  have hf2_int : IntervalIntegrable f2 volume 0 1 := by
    have h := real_beta_integrable h1x2 hhalf
    rw [show (1 - x / 2) - 1 = -x / 2 by ring,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
    exact h
  -- Pointwise inequality R ε ≤ L ε for ε ∈ (0, 1/4)
  have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), R ε ≤ L ε := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε ≤ 1 - ε := by linarith [hε.2]
    have hsub_mem : ∀ t ∈ Set.uIcc ε (1 - ε), 0 < t ∧ t < 1 := by
      intro t ht
      rw [Set.uIcc_of_le hε1] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    -- Continuity helpers on [ε, 1 - ε]
    have hc_pow : ∀ a : ℝ, ContinuousOn (fun t : ℝ => t ^ a) (Set.uIcc ε (1 - ε)) := fun a =>
      continuousOn_id.rpow_const fun t ht => Or.inl (hsub_mem t ht).1.ne'
    have hc_1m : ∀ a : ℝ, ContinuousOn (fun t : ℝ => (1 - t) ^ a) (Set.uIcc ε (1 - ε)) := fun a =>
      (continuousOn_const.sub continuousOn_id).rpow_const fun t ht =>
        Or.inl (sub_pos.mpr (hsub_mem t ht).2).ne'
    have hc_k : ContinuousOn (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ)) - 1) (Set.uIcc ε (1 - ε)) :=
      (hc_1m _).sub continuousOn_const
    -- Identity 1: integral of f1 on [ε, 1 - ε]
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
    -- Identity 2: FTC for F on [ε, 1 - ε]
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
    -- Identity 3: FTC for G on [ε, 1 - ε]
    have hI3 : G (1 - ε) - G ε =
        ∫ t in ε..(1 - ε), ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t := by
      have hi_g : IntervalIntegrable
          (fun t : ℝ => ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) volume ε (1 - ε) :=
        (hc_k.div continuousOn_id fun t ht => (hsub_mem t ht).1.ne').intervalIntegrable
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hasDerivAt_G (hsub_mem t ht).1 (hsub_mem t ht).2) hi_g).symm
    -- Combine and compare integrands by AM-GM
    have hL : L ε =
        (2 ^ (x + 1) / x) * ((1 - ε) ^ (x / 2) - ε ^ (x / 2)) +
        (2 ^ (1 - x) / x) * (F (1 - ε) - F ε) +
        (2 ^ x * (∫ t in ε..(1 - ε), t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) +
         2 ^ (-x) * (∫ t in ε..(1 - ε), t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1))) := by
      dsimp [L]
      linarith [hI1, hI2]
    rw [hL]
    dsimp [R]
    rw [hI3]
    have hmono : 2 * (∫ t in ε..(1 - ε), ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) ≤
        2 ^ x * (∫ t in ε..(1 - ε), t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) +
        2 ^ (-x) * (∫ t in ε..(1 - ε), t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) := by
      have hi1 : IntervalIntegrable
          (fun t : ℝ => 2 ^ x * (t ^ (x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1))) volume ε (1 - ε) :=
        (((hc_pow _).mul hc_k).intervalIntegrable).const_mul _
      have hi2 : IntervalIntegrable
          (fun t : ℝ => 2 ^ (-x) * (t ^ (-x / 2 - 1) * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1))) volume ε (1 - ε) :=
        (((hc_pow _).mul hc_k).intervalIntegrable).const_mul _
      have hig : IntervalIntegrable
          (fun t : ℝ => 2 * (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t)) volume ε (1 - ε) :=
        ((hc_k.div continuousOn_id fun t ht => (hsub_mem t ht).1.ne').intervalIntegrable).const_mul _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_mono_on hε1 hig (hi1.add hi2) fun t ht => ?_
      have ht0 : 0 < t := by linarith [ht.1]
      have ht1 : t < 1 := by linarith [ht.2]
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have hk0 : 0 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) - 1 := by
        have : (1 : ℝ) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
          have h := Real.rpow_le_rpow_of_exponent_ge h1t (by linarith) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          rwa [Real.rpow_zero] at h
        linarith
      have hkt0 : 0 ≤ ((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t := div_nonneg hk0 ht0.le
      have ha : 0 < (2 : ℝ) ^ x * t ^ (x / 2) :=
        mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos ht0 _)
      have hprod : ((2 : ℝ) ^ x * t ^ (x / 2)) * ((2 : ℝ) ^ (-x) * t ^ (-x / 2)) = 1 := by
        calc ((2 : ℝ) ^ x * t ^ (x / 2)) * ((2 : ℝ) ^ (-x) * t ^ (-x / 2))
            = ((2 : ℝ) ^ x * (2 : ℝ) ^ (-x)) * (t ^ (x / 2) * t ^ (-x / 2)) := by ring
          _ = (2 : ℝ) ^ (x + -x) * t ^ (x / 2 + -x / 2) := by
              rw [← Real.rpow_add two_pos, ← Real.rpow_add ht0]
          _ = 1 := by
              rw [show x + -x = 0 by ring, show x / 2 + -x / 2 = 0 by ring,
                Real.rpow_zero, Real.rpow_zero, mul_one]
      have hamgm : (2 : ℝ) ≤ (2 : ℝ) ^ x * t ^ (x / 2) + (2 : ℝ) ^ (-x) * t ^ (-x / 2) := by
        nlinarith [sq_nonneg ((2 : ℝ) ^ x * t ^ (x / 2) - 1), hprod]
      have hp1 : t ^ (x / 2 - 1) = t ^ (x / 2) / t := by
        rw [Real.rpow_sub ht0, Real.rpow_one]
      have hp2 : t ^ (-x / 2 - 1) = t ^ (-x / 2) / t := by
        rw [Real.rpow_sub ht0, Real.rpow_one]
      rw [hp1, hp2]
      have hrewrite :
          2 ^ x * (t ^ (x / 2) / t * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) +
          2 ^ (-x) * (t ^ (-x / 2) / t * ((1 - t) ^ (-(1 / 2 : ℝ)) - 1)) =
          ((2 : ℝ) ^ x * t ^ (x / 2) + (2 : ℝ) ^ (-x) * t ^ (-x / 2)) *
            (((1 - t) ^ (-(1 / 2 : ℝ)) - 1) / t) := by ring
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_right hamgm hkt0
    linarith
  -- Limits as ε → 0⁺
  have hL_tend : Tendsto L (𝓝[>] 0)
      (𝓝 (2 ^ x * (∫ t in (0 : ℝ)..1, f1 t) +
        -(2 ^ (-x) * ((1 - x) / x)) * (∫ t in (0 : ℝ)..1, f2 t))) := by
    have h1 := (tendsto_integral_shrink hf1_int).const_mul ((2 : ℝ) ^ x)
    have h2 := (tendsto_integral_shrink hf2_int).const_mul (2 ^ (-x) * ((1 - x) / x))
    simpa [L, sub_eq_add_neg, neg_mul] using h1.sub h2
  have hR_tend : Tendsto R (𝓝[>] 0)
      (𝓝 ((2 ^ (x + 1) - 2 ^ (1 - x)) / x + 4 * Real.log 2)) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1m : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hid
    have h1m_pow : Tendsto (fun ε : ℝ => (1 - ε) ^ (x / 2)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (h1m.rpow_const (Or.inl one_ne_zero))
    have h0_pow : Tendsto (fun ε : ℝ => ε ^ (x / 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hx2.ne'] using (hid.rpow_const (Or.inr hx2.le))
    have hF1 : Tendsto (fun ε : ℝ => F (1 - ε)) (𝓝[>] 0) (𝓝 (-1)) := by
      have ha : Tendsto (fun ε : ℝ => (1 - ε) ^ (-x / 2)) (𝓝[>] 0) (𝓝 1) := by
        simpa using (h1m.rpow_const (Or.inl one_ne_zero))
      have hb1 : Tendsto (fun ε : ℝ => (1 - (1 - ε)) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have : (fun ε : ℝ => (1 - (1 - ε)) ^ (1 / 2 : ℝ)) = fun ε => ε ^ (1 / 2 : ℝ) := by
          ext ε; ring_nf
        rw [this]
        simpa [Real.zero_rpow (show (1 / 2 : ℝ) ≠ 0 by norm_num)] using
          (hid.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)))
      simpa [F] using ha.mul (hb1.sub tendsto_const_nhds)
    have hF0 : Tendsto (fun ε : ℝ => F ε) (𝓝[>] 0) (𝓝 0) := by
      have hrewrite : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          F ε = -(ε ^ (1 - x / 2) / ((1 - ε) ^ (1 / 2 : ℝ) + 1)) := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
        have h1e : 0 < 1 - ε := by linarith [hε.2]
        have hpos : 0 < (1 - ε) ^ (1 / 2 : ℝ) + 1 := by positivity
        have hsq : ((1 - ε) ^ (1 / 2 : ℝ)) ^ 2 = 1 - ε := by
          rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h1e.le]
        have hpow : ε ^ (1 - x / 2) = ε * ε ^ (-x / 2) := by
          rw [show (1 : ℝ) - x / 2 = 1 + (-x / 2) by ring, Real.rpow_add hε.1, Real.rpow_one]
        dsimp [F]
        rw [eq_neg_iff_add_eq_zero, ← mul_eq_zero_iff_right hpos.ne']
        rw [add_mul, div_mul_cancel₀ _ hpos.ne', hpow]
        calc ε ^ (-x / 2) * ((1 - ε) ^ (1 / 2 : ℝ) - 1) * ((1 - ε) ^ (1 / 2 : ℝ) + 1) +
              ε * ε ^ (-x / 2)
            = ε ^ (-x / 2) * (((1 - ε) ^ (1 / 2 : ℝ)) ^ 2 - 1 + ε) := by ring
          _ = 0 := by rw [hsq]; ring
      refine Tendsto.congr' (hrewrite.mono fun _ h => h.symm) ?_
      have hnum : Tendsto (fun ε : ℝ => ε ^ (1 - x / 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow h1x2.ne'] using (hid.rpow_const (Or.inr h1x2.le))
      have hden : Tendsto (fun ε : ℝ => (1 - ε) ^ (1 / 2 : ℝ) + 1) (𝓝[>] 0) (𝓝 2) := by
        have h1r : Tendsto (fun ε : ℝ => (1 - ε) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
          simpa using (h1m.rpow_const (Or.inl one_ne_zero))
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h1r.add_const (1 : ℝ)
      simpa using (hnum.div hden (by norm_num)).neg
    have hG1 : Tendsto (fun ε : ℝ => G (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
      have hsq : Tendsto (fun ε : ℝ => Real.sqrt (1 - (1 - ε))) (𝓝[>] 0) (𝓝 0) := by
        have : (fun ε : ℝ => Real.sqrt (1 - (1 - ε))) = fun ε => Real.sqrt ε := by
          ext ε; ring_nf
        rw [this]
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hid
      have h1sq : Tendsto (fun ε : ℝ => 1 + Real.sqrt (1 - (1 - ε))) (𝓝[>] 0) (𝓝 1) := by
        simpa using hsq.const_add (1 : ℝ)
      have hlog : Tendsto (fun ε : ℝ => Real.log (1 + Real.sqrt (1 - (1 - ε)))) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1sq
      simpa [G] using hlog.const_mul (-2 : ℝ)
    have hG0 : Tendsto (fun ε : ℝ => G ε) (𝓝[>] 0) (𝓝 (-2 * Real.log 2)) := by
      have hsq : Tendsto (fun ε : ℝ => Real.sqrt (1 - ε)) (𝓝[>] 0) (𝓝 1) := by
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h1m
      have h1sq : Tendsto (fun ε : ℝ => 1 + Real.sqrt (1 - ε)) (𝓝[>] 0) (𝓝 2) := by
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hsq.const_add (1 : ℝ)
      have hlog : Tendsto (fun ε : ℝ => Real.log (1 + Real.sqrt (1 - ε))) (𝓝[>] 0)
          (𝓝 (Real.log 2)) := by
        simpa [Function.comp_def] using
          (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h1sq
      simpa [G] using hlog.const_mul (-2 : ℝ)
    have hterm1 : Tendsto (fun ε : ℝ => (2 ^ (x + 1) / x) * ((1 - ε) ^ (x / 2) - ε ^ (x / 2)))
        (𝓝[>] 0) (𝓝 (2 ^ (x + 1) / x)) := by
      simpa using (h1m_pow.sub h0_pow).const_mul (2 ^ (x + 1) / x)
    have hterm2 : Tendsto (fun ε : ℝ => (2 ^ (1 - x) / x) * (F (1 - ε) - F ε))
        (𝓝[>] 0) (𝓝 (-(2 ^ (1 - x) / x))) := by
      simpa using (hF1.sub hF0).const_mul (2 ^ (1 - x) / x)
    have hterm3 : Tendsto (fun ε : ℝ => 2 * (G (1 - ε) - G ε))
        (𝓝[>] 0) (𝓝 (4 * Real.log 2)) := by
      have := (hG1.sub hG0).const_mul (2 : ℝ)
      convert this using 2
      ring
    have htot := (hterm1.add hterm2).add hterm3
    convert htot using 2
    ring
  have hlim : (2 ^ (x + 1) - 2 ^ (1 - x)) / x + 4 * Real.log 2 ≤
      2 ^ x * (∫ t in (0 : ℝ)..1, f1 t) +
      -(2 ^ (-x) * ((1 - x) / x)) * (∫ t in (0 : ℝ)..1, f2 t) :=
    le_of_tendsto_of_tendsto hR_tend hL_tend hle_ev
  -- Bound (2^(x+1) - 2^(1-x)) / x ≥ 4 * log 2
  have hsinh : 4 * Real.log 2 ≤ (2 ^ (x + 1) - 2 ^ (1 - x)) / x := by
    rw [le_div_iff₀ hx0]
    have h2p : (2 : ℝ) ^ (x + 1) = 2 * Real.exp (x * Real.log 2) := by
      rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2)]
      ring
    have h2m : (2 : ℝ) ^ (1 - x) = 2 * Real.exp (-(x * Real.log 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_def_of_pos two_pos]
      ring_nf
    rw [h2p, h2m]
    have hlog2 : 0 ≤ x * Real.log 2 := mul_nonneg hx0.le (Real.log_nonneg (by norm_num))
    have hexp := exp_sub_exp_neg_ge_two_mul hlog2
    linarith
  linarith

private lemma H_sq_le {n : ℕ} (hn : 2 ≤ n) :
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

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1.H3 := by
  intro n hn _hh
  have hnr : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hx0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hx1 : 1 / (n : ℝ) < 1 := by
    rw [div_lt_one hn_pos]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hG1 : 0 < Real.Gamma (1 / (2 * (n : ℝ))) := Real.Gamma_pos_of_pos (by positivity)
    have hG2 : 0 < Real.Gamma ((1 + 1 / (n : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  · have hgap := OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1_H3.beta_gap_bound hx0 hx1
    have hhalf : 1 / (n : ℝ) / 2 = 1 / (2 * (n : ℝ)) := by ring
    rw [hhalf] at hgap
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith
  · exact OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1_H3.H_sq_le (by omega)
