import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1
import Mathlib

/-
## Ingham's density bound, uniform on [1/2, 7/10]

This file combines and adapts the following Lean arguments, sharing the
Euler–Maclaurin expansion, Gaussian mean square and divisor estimates.

* Zero detection and density argument by @jarrettbranch, including the
  Gaussian kernel and contour shift from work/afe.
  Source: https://github.com/lefttosolve2/open-math-agents/pull/194337 (H3)
  Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/DensityHypothesis.guth_maynard_zero_density.R1.H1.R1.lean (via LTS Wiki)
* Analytic estimates adapted from @Oceanswave, based on google-deepmind/formal-papers,
  PaperLib.NumberTheory.ExplicitPrimeAbundancy (ZetaFourthMoment, ZetaLogDeriv,
  DirichletMeanValue).
  Source: https://github.com/lefttosolve2/open-math-agents/pull/205453 (H2)
  Source: https://github.com/lefttosolve2/open-math-agents/pull/205370 (H1 and H4)

Count occupied unit boxes by the two alternatives of the mollifier test.
A discrete mean square handles the long polynomial. The fourth moment
and mollifier mean square handle the critical-line integral. Balancing
at Y = T^(3/(4-2σ)) and summing dyadically gives the claimed exponent.
-/
namespace Ingham
open Finset Complex DensityHypothesis

def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ,
    (zeroCountOn riemannZeta
      {z : ℂ | 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k+1} : ℝ)
      ≤ A * Real.log (k+3)

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ 4 ≤ C * T * Real.log T ^ 4

def H3 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∃ C T₀ : ℝ, 0 < C ∧ ∀ X Y : ℝ, T₀ ≤ X → X ≤ Y →
    ∃ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ C * (ArithmeticFunction.sigma 0 n : ℝ)) ∧
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 + η ≤ ρ.re → X ≤ ρ.im → Y ≤ ρ.im ^ 2 →
      1 ≤ ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + η)⌋₊, c n * (n : ℂ) ^ (-ρ)‖ +
        C * Y ^ (1 / 2 - ρ.re) *
          ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
            ‖riemannZeta (1 / 2 + Complex.I * t) *
              ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
                ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖

def H4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (P : Finset ℝ), 1 ≤ T →
    (∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
    ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * x))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2
end Ingham

-- Euler–Maclaurin with distance to the pole retained for the later contour shift.
section FourthMoment
open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace RiemannZeta

private noncomputable def sawtoothTail (N : ℕ) (t : ℝ) : ℂ :=
  if (N : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0

private lemma norm_sawtoothTail_le (N : ℕ) (t : ℝ) : ‖sawtoothTail N t‖ ≤ 1 := by
  dsimp only [sawtoothTail]
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le
      (le_trans (Nat.cast_nonneg N) h)))]
    have hlt := Nat.lt_floor_add_one t
    linarith
  · simp

private lemma measurable_sawtoothTail (N : ℕ) : Measurable (sawtoothTail N) := by
  change Measurable (fun t : ℝ ↦ if (N : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0)
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  have hfloor : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) :=
    (measurable_from_top.comp Nat.measurable_floor)
  exact Complex.continuous_ofReal.measurable.comp (measurable_id.sub hfloor)

private lemma locallyIntegrableOn_sawtoothTail (N : ℕ) :
    LocallyIntegrableOn (sawtoothTail N) (Set.Ioi 0) volume := by
  have hconst : LocallyIntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 0) volume :=
    locallyIntegrableOn_const 1
  refine hconst.mono (measurable_sawtoothTail N).aestronglyMeasurable ?_
  filter_upwards with t
  simpa using norm_sawtoothTail_le N t

private lemma integral_Ioi_sawtooth_eq_mellin {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    ∫ t in Set.Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      mellin (sawtoothTail N) (-s) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hEq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • sawtoothTail N t)
      ((Set.Ici (N : ℝ)).indicator fun t ↦
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 0) := by
    intro t _
    dsimp only [sawtoothTail]
    by_cases h : (N : ℝ) ≤ t
    · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr h), h, ↓reduceIte, smul_eq_mul, mul_comm,
        neg_add']
    · have hnot : t ∉ Set.Ici (N : ℝ) := fun ht ↦ h ht
      simp only [Set.indicator_of_notMem hnot, h, ↓reduceIte, smul_zero]
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hEq,
    setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hNpos), integral_Ici_eq_integral_Ioi]

private lemma differentiableOn_sawtooth_integral {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦
        ∫ t in Set.Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  intro s hs
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hO_inf : sawtoothTail N =O[atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by
      simpa using norm_sawtoothTail_le N t)
  have hO_zero :
      sawtoothTail N =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-((-s.re - 1) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT hNpos] with t ht
    have hlt : ¬ (N : ℝ) ≤ t := not_le.mpr ht.2
    simp [sawtoothTail, hlt]
  have hmellin : DifferentiableAt ℂ (fun z : ℂ ↦ mellin (sawtoothTail N) (-z)) s :=
    (mellin_differentiableAt_of_isBigO_rpow (a := (0 : ℝ)) (b := -s.re - 1)
      (locallyIntegrableOn_sawtoothTail N) hO_inf (by simpa using hs) hO_zero
      (by simp only [neg_re]; linarith)).comp s differentiableAt_id.neg
  simp_rw [integral_Ioi_sawtooth_eq_mellin hN]
  exact hmellin.differentiableWithinAt

private lemma aestronglyMeasurable_ofReal_cpow_Ioi {N : ℕ} (hN : 1 ≤ N) (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ c) (volume.restrict (Set.Ioi (N : ℝ))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  exact (Complex.continuousAt_ofReal_cpow_const t c
    (Or.inr (hNpos.trans ht).ne')).continuousWithinAt

private lemma integrableOn_sawtooth_mul_cpow {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
  refine hdom.mono' ?_ ?_
  · have hm : Measurable (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))
    exact hm.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow_Ioi hN (-(s + 1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := hNpos.trans ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [neg_re, add_re, one_re]
    have hlt : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) hlt

private lemma integral_Ioi_cpow_eq {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) = (N : ℂ) ^ (1 - s) / (s - 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (-(s.re)) < -1 := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi (N : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt h1 hNpos).mono'
      (aestronglyMeasurable_ofReal_cpow_Ioi hN (-s)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hNpos.trans ht)]
    simp
  have hlim : Tendsto (fun R : ℝ ↦ ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s)) atTop
      (𝓝 (∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s))) :=
    intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_id
  have heval : ∀ᶠ R : ℝ in atTop,
      ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) =
        ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) := by
    filter_upwards [eventually_ge_atTop (N : ℝ)] with R hR
    have hF : ∀ t ∈ Set.uIcc (N : ℝ) R,
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (1 - s) / (1 - s)) ((t : ℂ) ^ (-s)) t := by
      intro t ht
      rw [Set.uIcc_of_le hR] at ht
      have ht_pos : 0 < t := hNpos.trans_le ht.1
      have hne : -s ≠ -1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hd := hasDerivAt_ofReal_cpow_const' ht_pos.ne' hne
      simpa only [show -s + 1 = 1 - s by ring] using hd
    have hcont : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s)) volume (N : ℝ) R := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hR] at ht
      have ht_pos : 0 < t := hNpos.trans_le ht.1
      exact ((Complex.continuousAt_ofReal_cpow_const t (-s)
        (Or.inr ht_pos.ne')).continuousWithinAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
    simp only [Complex.ofReal_natCast]
    ring
  have hlim2 : Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s)) atTop
      (𝓝 ((N : ℂ) ^ (1 - s) / (s - 1))) := by
    have hR0 : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (1 - s).re < 0 := by simp; linarith
      refine (tendsto_rpow_neg_atTop (neg_pos.mpr hre)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hR, neg_neg]
    have hlim' := (hR0.sub_const ((N : ℂ) ^ (1 - s))).div_const (1 - s)
    convert hlim' using 2
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
    have hne' : 1 - s ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hs
    field_simp [hne, hne']
    ring
  exact tendsto_nhds_unique hlim (hlim2.congr' (heval.mono fun _ h ↦ h.symm))

theorem riemannZeta_eq_sum_add_div_sub_mul_integral {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ t in Set.Ioi (N : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set RHS : ℂ → ℂ := fun z ↦
    (z - 1) * (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) + (N : ℂ) ^ (1 - z) -
      (z - 1) * z * ∫ t in Set.Ioi (N : ℝ),
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hRHS_an : AnalyticOnNhd ℂ RHS {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    have hsum_d : Differentiable ℂ (fun z : ℂ ↦ ∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) := by
      refine Differentiable.fun_sum fun n hn ↦ ?_
      have hn0 : (n : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      exact (differentiable_id.neg).const_cpow (Or.inl hn0)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNpow : Differentiable ℂ (fun z : ℂ ↦ (N : ℂ) ^ (1 - z)) :=
      (differentiable_const 1 |>.sub differentiable_id).const_cpow (Or.inl hN0)
    exact (((differentiable_id.sub_const 1).mul hsum_d).add hNpow).differentiableOn.sub
      ((((differentiable_id.sub_const 1).mul differentiable_id).differentiableOn).mul
        (differentiableOn_sawtooth_integral hN))
  have hZ_an : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hopen
  have heq : RHS =ᶠ[𝓝 2] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; linarith

    have hO1 : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (1 : ℂ)) =O[atTop]
        fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
      simp
    have hL1 : riemannZeta z =
        z * ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      have h := LSeries_eq_mul_integral (1 : ℕ → ℂ) (r := 1) zero_le_one hz
        (LSeriesSummable_one_iff.mpr hz) hO1
      rw [LSeries_one_eq_riemannZeta hz] at h
      rw [h]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp
    have hfloor_int :
        IntegrableOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) zero_lt_one).mono' ?_ ?_
      · have hm : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (measurable_from_top.comp Nat.measurable_floor)
        exact hm.aestronglyMeasurable.mul (by simpa using aestronglyMeasurable_ofReal_cpow_Ioi (N := 1) le_rfl (-(z + 1)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp only [neg_re, add_re, one_re]
        calc (⌊t⌋₊ : ℝ) * t ^ (-(z.re + 1))
            ≤ t * t ^ (-(z.re + 1)) :=
              mul_le_mul_of_nonneg_right (Nat.floor_le ht_pos.le) (Real.rpow_nonneg ht_pos.le _)
          _ = t ^ (-z.re) := by
              rw [show -z.re = 1 + -(z.re + 1) by ring, Real.rpow_add ht_pos, Real.rpow_one]
    have hsplit : ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
        (∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) +
        (∫ t in Set.Ioi (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
      have hunion : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (N : ℝ) ∪ Set.Ioi (N : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by exact_mod_cast hN)).symm
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (hfloor_int.mono_set (Set.Ioc_subset_Ioi_self))
        (hfloor_int.mono_set (Set.Ioi_subset_Ioi (by exact_mod_cast hN)))]

    have hfin :
        z * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
          (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) - (N : ℂ) ^ (1 - z) := by
      have hrec : ∀ M : ℕ, 1 ≤ M →
          z * ∫ t in (1 : ℝ)..(M : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
            (∑ n ∈ Icc 1 M, (n : ℂ) ^ (-z)) - (M : ℂ) ^ (1 - z) := by
        intro M hM
        induction M with
        | zero => omega
        | succ k ih =>
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
            have hstep : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
                (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
                (k : ℂ) * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1)) := by
              rw [Nat.cast_succ, ← intervalIntegral.integral_const_mul]
              rw [intervalIntegral.integral_of_le (by linarith),
                intervalIntegral.integral_of_le (by linarith)]
              have hae :
                  ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))),
                    (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
                      (k : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
                have hne_pt : ({(k : ℝ) + 1} : Set ℝ)ᶜ ∈ ae volume :=
                  compl_mem_ae_iff.mpr (measure_singleton _)
                filter_upwards [ae_restrict_mem measurableSet_Ioc,
                  ae_restrict_of_ae hne_pt] with t ht hneq
                have hlt : t < (k : ℝ) + 1 := lt_of_le_of_ne ht.2 hneq
                have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (by linarith [ht.1])).mpr
                  ⟨ht.1.le, hlt⟩
                rw [hfl]
              exact integral_congr_ae hae
            have hpow_int : z * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1)) =
                (k : ℂ) ^ (-z) - ((k : ℂ) + 1) ^ (-z) := by
              have hF : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
                  HasDerivAt (fun x : ℝ ↦ -((x : ℂ) ^ (-z)) / z)
                    ((t : ℂ) ^ (-(z + 1))) t := by
                intro t ht
                rw [Set.uIcc_of_le (by linarith)] at ht
                have ht_pos : 0 < t := hk_pos.trans_le ht.1
                have hne : -(z + 1) ≠ -1 := fun h ↦ hz0 (by linear_combination -h)
                have hd := hasDerivAt_ofReal_cpow_const' ht_pos.ne' hne
                convert hd using 1
                ext x
                rw [show -(z + 1) + 1 = -z by ring, div_neg, neg_div]
              have hci : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-(z + 1))) volume
                  (k : ℝ) ((k : ℝ) + 1) := by
                refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
                rw [Set.uIcc_of_le (by linarith)] at ht
                exact (Complex.continuousAt_ofReal_cpow_const t (-(z + 1))
                  (Or.inr (hk_pos.trans_le ht.1).ne')).continuousWithinAt
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
              have hcast : (((k : ℝ) + 1 : ℝ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
              rw [hcast, Complex.ofReal_natCast]
              field_simp [hz0]
              ring
            have hint1 : IntervalIntegrable
                (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))
                volume (1 : ℝ) (k : ℝ) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hk1)).mpr
                (hfloor_int.mono_set Set.Ioc_subset_Ioi_self)
            have hint2 : IntervalIntegrable
                (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) volume
                (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).mpr
                (hfloor_int.mono_set fun t ht ↦ by
                  have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
                  exact lt_of_le_of_lt this ht.1)
            have hassoc :
                z * ((k : ℂ) * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1))) =
                (k : ℂ) * (z * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1))) := by
              ring
            rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add, ih hk1,
              hstep, hassoc, hpow_int]
            rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
                  ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              sum_insert (by simp)]
            have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
            have hk1_ne : ((k : ℂ) + 1) ≠ 0 := by
              have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              exact_mod_cast this.ne'
            have hkp : (k : ℂ) ^ (1 - z) = (k : ℂ) * (k : ℂ) ^ (-z) := by
              rw [sub_eq_add_neg, Complex.cpow_add _ _ hk_ne, Complex.cpow_one]
            have hk1p :
                ((k + 1 : ℕ) : ℂ) ^ (1 - z) = ((k : ℂ) + 1) * ((k : ℂ) + 1) ^ (-z) := by
              push_cast
              rw [sub_eq_add_neg, Complex.cpow_add _ _ hk1_ne, Complex.cpow_one]
            rw [hkp, hk1p]
            push_cast
            ring
      rw [← intervalIntegral.integral_of_le (by exact_mod_cast hN : (1 : ℝ) ≤ N)]
      exact hrec N hN

    have htail : z * ∫ t in Set.Ioi (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
        z * ((N : ℂ) ^ (1 - z) / (z - 1)) -
        z * ∫ t in Set.Ioi (N : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      have ht_int : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-z)) (Set.Ioi (N : ℝ)) := by
        refine (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) hNpos).mono'
          (aestronglyMeasurable_ofReal_cpow_Ioi hN (-z)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hNpos.trans ht)]; simp
      have hsub_eq : Set.EqOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))
          (fun t : ℝ ↦
            (t : ℂ) ^ (-z) - ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
          (Set.Ioi (N : ℝ)) := by
        intro t ht
        dsimp only
        have ht_pos : 0 < t := hNpos.trans ht
        have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
        have hpow : (t : ℂ) ^ (-z) = (t : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
          rw [show (-z : ℂ) = 1 + -(z + 1) by ring, Complex.cpow_add _ _ ht_ne, Complex.cpow_one]
        rw [hpow, Complex.ofReal_sub, Complex.ofReal_natCast]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hsub_eq,
        integral_sub ht_int (integrableOn_sawtooth_mul_cpow hN (zero_lt_one.trans hz)),
        integral_Ioi_cpow_eq hN hz, mul_sub]
    rw [hsplit, mul_add, hfin, htail] at hL1
    have hzeta1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [hz1']
    rw [hzeta1, hL1]
    dsimp only [RHS]
    field_simp [hz1']
    ring
  have hident := hRHS_an.eqOn_of_preconnected_of_eventuallyEq hZ_an
    (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs
  dsimp only [RHS] at hident
  rw [riemannZeta_eq_inv_sub_mul hs1, ← hident]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs1']

theorem norm_riemannZeta_sub_sum_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - ∑ n ∈ Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
      (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ + ‖s‖ / s.re * (N : ℝ) ^ (-s.re) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [riemannZeta_eq_sum_add_div_sub_mul_integral hN hs hs1, add_sub_assoc, add_sub_cancel_left]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    simp only [sub_re, one_re]
    exact le_rfl
  · rw [norm_mul]
    set I_saw : ℂ :=
      ∫ t in Set.Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
    have hint_le : ‖I_saw‖ ≤ (N : ℝ) ^ (-s.re) / s.re := by
      have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (N : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
      have hle : ‖I_saw‖ ≤ ∫ t in Set.Ioi (N : ℝ), t ^ (-(s.re + 1)) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on (integrableOn_sawtooth_mul_cpow hN hs).norm hdom
          measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := hNpos.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp only [neg_re, add_re, one_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _)
          (by linarith [Nat.lt_floor_add_one t])
      refine hle.trans_eq ?_
      rw [integral_Ioi_rpow_of_lt (by linarith) hNpos]
      have h1 : -(s.re + 1) + 1 = -s.re := by ring
      rw [h1]
      ring
    calc ‖s‖ * ‖I_saw‖ ≤ ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) :=
          mul_le_mul_of_nonneg_left hint_le (norm_nonneg s)
      _ = ‖s‖ / s.re * (N : ℝ) ^ (-s.re) := by ring

theorem norm_riemannZeta_le_of_half_le_re {s : ℂ} (hre : (1 / 2 : ℝ) ≤ s.re)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 4 * (1 + |s.im|) + 2 * s.re := by
  have hs_pos : 0 < s.re := by linarith
  have ht_ne : s.im ≠ 0 := by intro h; rw [h, abs_zero] at him; linarith
  have h := norm_riemannZeta_sub_sum_le (N := 1) le_rfl hs_pos (fun h ↦ ht_ne (by simp [h]))
  simp only [Nat.cast_one, Real.one_rpow, Finset.Icc_self, sum_singleton, Complex.one_cpow,
    mul_one] at h
  have hnorm_le : ‖riemannZeta s‖ ≤ 1 + (1 / |s.im| + ‖s‖ / s.re) := by
    have himle : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
    have hdiv := one_div_le_one_div_of_le (abs_pos.mpr ht_ne) himle
    have htri2 := norm_le_norm_sub_add (riemannZeta s) (1 : ℂ)
    rw [norm_one] at htri2
    linarith
  have hs_le : ‖s‖ ≤ s.re + |s.im| := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = s.re + |s.im| := by rw [abs_of_pos hs_pos]
  have hdiv1 : 1 / |s.im| ≤ 1 := by
    rw [div_le_one (by linarith)]; exact him
  have hdiv2 : ‖s‖ / s.re ≤ 2 * (s.re + |s.im|) := by
    calc ‖s‖ / s.re ≤ (s.re + |s.im|) / s.re := div_le_div_of_nonneg_right hs_le hs_pos.le
      _ ≤ (s.re + |s.im|) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hre
      _ = 2 * (s.re + |s.im|) := by ring
  linarith

private lemma im_mul_arg_sub_pi_div_two_abs_le {s : ℂ} (hre : 0 < s.re) :
    |s.im * s.arg - (π / 2) * (|s.im|)| ≤ s.re := by
  rcases eq_or_ne s.im 0 with him0 | him_ne
  · simp [him0, hre.le]
  · have hpos : 0 < |s.im| := abs_pos.mpr him_ne
    have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    have harg_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ z.arg := fun z hz ↦
      Complex.arg_nonneg_iff.mpr hz.le
    have hsign : s.im * s.arg = |s.im| * |s.arg| := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos'
      · have harg_neg : s.arg < 0 := Complex.arg_neg_iff.mpr hneg
        rw [abs_of_neg hneg, abs_of_neg harg_neg]; ring
      · have harg_nn : 0 ≤ s.arg := harg_nonneg s hpos'
        rw [abs_of_pos hpos', abs_of_nonneg harg_nn]
    have habs_arg_le : |s.arg| ≤ π / 2 := by
      rw [Complex.arg_of_re_nonneg hre.le]
      exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsin_abs : Real.sin |s.arg| = |s.im| / ‖s‖ := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos'
      · have harg_neg : s.arg < 0 := Complex.arg_neg_iff.mpr hneg
        rw [abs_of_neg harg_neg, Real.sin_neg, Complex.sin_arg, abs_of_neg hneg, neg_div]
      · have harg_nn : 0 ≤ s.arg := harg_nonneg s hpos'
        rw [abs_of_nonneg harg_nn, Complex.sin_arg, abs_of_pos hpos']
    have hcos_abs : Real.cos |s.arg| = s.re / ‖s‖ := by
      rw [Real.cos_abs, Complex.cos_arg hs_ne]
    set θ : ℝ := π / 2 - |s.arg|
    have hθ_nonneg : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ_lt : θ < π / 2 := by
      have harg_pos : 0 < |s.arg| := by
        by_contra h0
        have hzero : |s.arg| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
        rw [hzero, Real.sin_zero] at hsin_abs
        exact (div_pos hpos hnorm_pos).ne' hsin_abs.symm
      dsimp only [θ]; linarith
    have htan_θ : Real.tan θ = s.re / |s.im| := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        hcos_abs, hsin_abs, div_div_div_cancel_right₀ hnorm_pos.ne']
    have hθ_eq : θ = Real.arctan (s.re / |s.im|) := by
      rw [← htan_θ, Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt]
    rw [hsign, show |s.im| * |s.arg| - π / 2 * |s.im| = -(|s.im| * θ) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hpos.le hθ_nonneg), hθ_eq]
    have harctan : Real.arctan (s.re / |s.im|) ≤ s.re / |s.im| := by
      have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (s.re / |s.im|),
          HasDerivAt (fun u : ℝ ↦ u - Real.arctan u) (1 - 1 / (1 + x ^ 2)) x := fun x _ ↦
        (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
      have hmono : MonotoneOn (fun u : ℝ ↦ u - Real.arctan u) (Set.Icc 0 (s.re / |s.im|)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x _ ↦ (continuousAt_id.sub Real.continuous_arctan.continuousAt).continuousWithinAt)
          (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        rw [(hderiv x (interior_subset hx)).deriv, one_div]
        have : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
        linarith
      have h0 := hmono (Set.left_mem_Icc.mpr (div_pos hre hpos).le)
        (Set.right_mem_Icc.mpr (div_pos hre hpos).le) (div_pos hre hpos).le
      simp only [Real.arctan_zero, sub_zero] at h0
      linarith
    calc |s.im| * Real.arctan (s.re / |s.im|) ≤ |s.im| * (s.re / |s.im|) :=
            mul_le_mul_of_nonneg_left harctan hpos.le
      _ = s.re := mul_div_cancel₀ s.re hpos.ne'

private lemma norm_Gamma_re_half_le {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Complex.Gamma s‖ ≤ √(2 * π) * Real.exp (-π * |s.im| / 2) := by
  have hconj : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [hs]; norm_num
    · simp
  have hrefl : Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s) =
      (π : ℂ) / Complex.sin ((π : ℂ) * s) := by
    rw [← Complex.Gamma_conj, ← hconj, Complex.Gamma_mul_Gamma_one_sub]
  have hsin_eq : Complex.sin ((π : ℂ) * s) = (Real.cosh (π * s.im) : ℂ) := by
    have hs_eq : (π : ℂ) * s = (π : ℂ) / 2 + ((π * s.im : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [hs]; ring
      · simp
    rw [hs_eq, add_comm, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hcosh_pos : 0 < Real.cosh (π * s.im) := Real.cosh_pos _
  have hcosh_ge : Real.exp (π * |s.im|) / 2 ≤ Real.cosh (π * s.im) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 s.im with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(π * s.im))]
    · rw [abs_of_neg h, mul_neg]; linarith [Real.exp_pos (π * s.im)]
  have hsq : ‖Complex.Gamma s‖ ^ 2 ≤ 2 * π * Real.exp (-π * |s.im|) := by
    have hn : ‖Complex.Gamma s‖ ^ 2 = ‖Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s)‖ := by
      rw [norm_mul, Complex.norm_conj, sq]
    rw [hn, hrefl, hsin_eq, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hcosh_pos.le]
    calc π / Real.cosh (π * s.im) ≤ π / (Real.exp (π * |s.im|) / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh_ge
      _ = 2 * π * Real.exp (-π * |s.im|) := by
          rw [show -π * |s.im| = -(π * |s.im|) by ring, Real.exp_neg, div_div_eq_mul_div,
            div_eq_mul_inv]
          ring
  have hrhs : (√(2 * π) * Real.exp (-π * |s.im| / 2)) ^ 2 = 2 * π * Real.exp (-π * |s.im|) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
    congr 2; ring
  have hnn : 0 ≤ √(2 * π) * Real.exp (-π * |s.im| / 2) := by positivity
  nlinarith [norm_nonneg (Complex.Gamma s)]

private lemma norm_Gamma_re_three_halves_le {s : ℂ} (hs : s.re = 3 / 2) :
    ‖Complex.Gamma s‖ ≤ √(2 * π) * (1 + |s.im|) * Real.exp (-π * |s.im| / 2) := by
  have hsm1_re : (s - 1).re = 1 / 2 := by simp [hs]; norm_num
  have hsm1_ne : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [hsm1_re, zero_re] at this; norm_num at this
  have hrec : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa using Complex.Gamma_add_one (s - 1) hsm1_ne
  have hnorm_sm1 : ‖s - 1‖ ≤ 1 + |s.im| := by
    have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
    rw [hsm1_re, abs_of_nonneg (by norm_num)] at h1
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    linarith
  have hhalf := norm_Gamma_re_half_le hsm1_re
  simp only [Complex.sub_im, Complex.one_im, sub_zero] at hhalf
  rw [hrec, norm_mul]
  calc ‖s - 1‖ * ‖Complex.Gamma (s - 1)‖
      ≤ (1 + |s.im|) * (√(2 * π) * Real.exp (-π * |s.im| / 2)) := by gcongr
    _ = √(2 * π) * (1 + |s.im|) * Real.exp (-π * |s.im| / 2) := by ring

private lemma norm_Gamma_le_real_Gamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx_pos : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
  simp

private lemma exists_norm_Gamma_le_on_base_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      ‖Complex.Gamma s‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
  set f : ℂ → ℂ := fun s ↦
    Complex.Gamma s * Complex.exp (-(s - 1 / 2) * Complex.log (s + 1))
  have hlog_re : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      (-(s.re - 1 / 2) * Real.log (1 + |s.im|) + π * |s.im| / 2 - 5 ≤
        (-(s - 1 / 2) * Complex.log (s + 1)).re ∧
      (-(s - 1 / 2) * Complex.log (s + 1)).re ≤
        -(s.re - 1 / 2) * Real.log (1 + |s.im|) + π * |s.im| / 2 + 5) := by
    intro s hs_lo hs_hi
    set w : ℂ := s + 1
    have hw_re : w.re = s.re + 1 := by simp [w]
    have hw_im : w.im = s.im := by simp [w]
    have hw_re_pos : 0 < w.re := by linarith
    have hre_calc : (-(s - 1 / 2) * Complex.log w).re =
        -(s.re - 1 / 2) * Real.log ‖w‖ + s.im * w.arg := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.div_ofNat_re,
        Complex.one_re, Complex.neg_im, Complex.sub_im, Complex.div_ofNat_im, Complex.one_im,
        Complex.log_re, Complex.log_im]
      ring
    rw [hre_calc]
    have harg := im_mul_arg_sub_pi_div_two_abs_le hw_re_pos
    rw [hw_im, hw_re] at harg
    have harg_b := abs_le.mp harg
    have hnorm_lo : (1 + |s.im|) / 2 ≤ ‖w‖ := by
      have h1 : (1 : ℝ) ≤ ‖w‖ := by
        calc (1 : ℝ) ≤ w.re := by linarith
          _ ≤ |w.re| := le_abs_self _
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w
      have h2 : |s.im| ≤ ‖w‖ := by rw [← hw_im]; exact Complex.abs_im_le_norm w
      linarith
    have hnorm_pos : 0 < ‖w‖ := by linarith [abs_nonneg s.im]
    have hnorm_hi : ‖w‖ ≤ 3 * (1 + |s.im|) := by
      have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos hw_re_pos, hw_re, hw_im] at h1
      linarith [abs_nonneg s.im]
    have hlog_lo : Real.log (1 + |s.im|) - Real.log 2 ≤ Real.log ‖w‖ := by
      have h := Real.log_le_log (by positivity) hnorm_lo
      rwa [Real.log_div (by positivity) two_ne_zero] at h
    have hlog_hi : Real.log ‖w‖ ≤ Real.log (1 + |s.im|) + Real.log 3 := by
      have h := Real.log_le_log hnorm_pos hnorm_hi
      rw [Real.log_mul (by norm_num) (by positivity)] at h
      linarith
    have hlog2 : Real.log 2 ≤ 2 := by
      have : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log zero_lt_two this
    have hlog3 : Real.log 3 ≤ 2 := by
      have : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
    have hc_nn : 0 ≤ s.re - 1 / 2 := by linarith
    have hc_le : s.re - 1 / 2 ≤ 1 := by linarith
    constructor <;> nlinarith [Real.log_pos one_lt_two, Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hf_diff : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2)) := by
    have hdiff_strip : DifferentiableOn ℂ f (Complex.re ⁻¹' Set.Icc (1 / 2) (3 / 2)) := by
      intro s hs
      have hs_re : (1 / 2 : ℝ) ≤ s.re := hs.1
      have hG : DifferentiableAt ℂ Complex.Gamma s :=
        Complex.differentiableAt_Gamma s fun m hm ↦ by
          have := congrArg Complex.re hm
          simp only [Complex.neg_re, Complex.natCast_re] at this
          linarith [Nat.cast_nonneg (α := ℝ) m]
      have hsp : s + 1 ∈ Complex.slitPlane := Or.inl (by simp; linarith)
      have hL : DifferentiableAt ℂ (fun z ↦ Complex.log (z + 1)) s :=
        (Complex.hasDerivAt_log hsp).differentiableAt.comp s (differentiableAt_id.add_const 1)
      have hE : DifferentiableAt ℂ (fun z ↦ Complex.exp (-(z - 1 / 2) * Complex.log (z + 1))) s :=
        ((differentiableAt_id.sub_const (1 / 2 : ℂ)).neg.mul hL).cexp
      exact (hG.mul hE).differentiableWithinAt
    have hcl : closure (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2)) ⊆
        Complex.re ⁻¹' Set.Icc (1 / 2) (3 / 2) :=
      closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)
    exact ⟨hdiff_strip.mono (Set.preimage_mono Set.Ioo_subset_Icc_self),
      hdiff_strip.continuousOn.mono hcl⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2)).exists_bound_of_continuousOn
    (f := Real.Gamma) fun x hx ↦
      (Real.differentiableAt_Gamma fun m hm ↦ by
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  have hB : ∃ c < π / (3 / 2 - 1 / 2), ∃ B,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2))]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨1, by rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, div_one]; linarith [Real.two_le_pi],
      π / 2, Asymptotics.IsBigO.of_bound (max M₀ 0 * Real.exp 5) ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards with z hz
    have hz_lo : (1 / 2 : ℝ) ≤ z.re := hz.1.le
    have hz_hi : z.re ≤ 3 / 2 := hz.2.le
    have hG : ‖Complex.Gamma z‖ ≤ max M₀ 0 := by
      have h1 := norm_Gamma_le_real_Gamma (by linarith : 0 < z.re)
      have h2 := hM₀ z.re ⟨hz_lo, hz_hi⟩
      rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le] at h2
      exact h1.trans (h2.trans (le_max_left _ _))
    have hE : ‖Complex.exp (-(z - 1 / 2) * Complex.log (z + 1))‖ ≤
        Real.exp 5 * Real.exp (π / 2 * Real.exp (1 * |z.im|)) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre_hi := (hlog_re z hz_lo hz_hi).2
      have hlog_nn : 0 ≤ Real.log (1 + |z.im|) := Real.log_nonneg (by linarith [abs_nonneg z.im])
      have hexp_ge : |z.im| ≤ Real.exp (1 * |z.im|) := by
        rw [one_mul]; linarith [Real.add_one_le_exp |z.im|]
      have hterm_nn : 0 ≤ (z.re - 1 / 2) * Real.log (1 + |z.im|) :=
        mul_nonneg (by linarith) hlog_nn
      nlinarith [Real.pi_pos]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [f]
    rw [norm_mul]
    calc ‖Complex.Gamma z‖ * ‖Complex.exp (-(z - 1 / 2) * Complex.log (z + 1))‖
        ≤ max M₀ 0 * (Real.exp 5 * Real.exp (π / 2 * Real.exp (1 * |z.im|))) := by gcongr
      _ = max M₀ 0 * Real.exp 5 * Real.exp (π / 2 * Real.exp (1 * |z.im|)) := by ring
  set C₀ : ℝ := √(2 * π) * Real.exp 5
  have hleft : ∀ z : ℂ, z.re = 1 / 2 → ‖f z‖ ≤ C₀ := by
    intro z hz
    have hG := norm_Gamma_re_half_le hz
    have hre_hi := (hlog_re z (by linarith) (by linarith)).2
    rw [hz, sub_self, neg_zero, zero_mul, zero_add] at hre_hi
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp]
    calc ‖Complex.Gamma z‖ * Real.exp (-(z - 1 / 2) * Complex.log (z + 1)).re
        ≤ (√(2 * π) * Real.exp (-π * |z.im| / 2)) * Real.exp (π * |z.im| / 2 + 5) := by
          gcongr
      _ = C₀ * (Real.exp (-π * |z.im| / 2) * Real.exp (π * |z.im| / 2)) := by
          dsimp only [C₀]; rw [Real.exp_add]; ring
      _ = C₀ := by
          rw [← Real.exp_add, show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring,
            Real.exp_zero, mul_one]
  have hright : ∀ z : ℂ, z.re = 3 / 2 → ‖f z‖ ≤ C₀ := by
    intro z hz
    have hG := norm_Gamma_re_three_halves_le hz
    have hre_hi := (hlog_re z (by linarith) (by linarith)).2
    rw [hz, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, neg_one_mul] at hre_hi
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp]
    have hpow : Real.exp (-Real.log (1 + |z.im|) + π * |z.im| / 2 + 5) =
        (1 + |z.im|)⁻¹ * Real.exp (π * |z.im| / 2) * Real.exp 5 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    calc ‖Complex.Gamma z‖ * Real.exp (-(z - 1 / 2) * Complex.log (z + 1)).re
        ≤ (√(2 * π) * (1 + |z.im|) * Real.exp (-π * |z.im| / 2)) *
            Real.exp (-Real.log (1 + |z.im|) + π * |z.im| / 2 + 5) := by gcongr
      _ = C₀ * ((1 + |z.im|) * (1 + |z.im|)⁻¹) *
            (Real.exp (-π * |z.im| / 2) * Real.exp (π * |z.im| / 2)) := by
          dsimp only [C₀]; rw [hpow]; ring
      _ = C₀ := by
          rw [mul_inv_cancel₀ (by positivity), ← Real.exp_add,
            show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring, Real.exp_zero, mul_one, mul_one]
  refine ⟨C₀ * Real.exp 5, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hmid := PhragmenLindelof.vertical_strip hf_diff hB hleft hright hs_lo hs_hi
  have hrecover : Complex.Gamma s = f s * Complex.exp ((s - 1 / 2) * Complex.log (s + 1)) := by
    dsimp only [f]
    rw [mul_assoc, ← Complex.exp_add, show -(s - 1 / 2) * Complex.log (s + 1) +
      (s - 1 / 2) * Complex.log (s + 1) = 0 by ring, Complex.exp_zero, mul_one]
  have hre_lo := (hlog_re s hs_lo hs_hi).1
  have hre_pos : ((s - 1 / 2) * Complex.log (s + 1)).re ≤
      (s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5 := by
    have : ((s - 1 / 2) * Complex.log (s + 1)).re = -(-(s - 1 / 2) * Complex.log (s + 1)).re := by
      rw [← Complex.neg_re, neg_mul, neg_neg]
    linarith
  rw [hrecover, norm_mul, Complex.norm_exp]
  have hpow : Real.exp ((s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5) =
      Real.exp 5 * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
    rw [show (s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5 =
      5 + (s.re - 1 / 2) * Real.log (1 + |s.im|) + (-π * |s.im| / 2) by ring,
      Real.exp_add, Real.exp_add, mul_comm (s.re - 1 / 2),
      ← Real.rpow_def_of_pos (by positivity)]
  calc ‖f s‖ * Real.exp ((s - 1 / 2) * Complex.log (s + 1)).re
      ≤ C₀ * Real.exp ((s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5) := by
        gcongr
    _ = C₀ * Real.exp 5 * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
        rw [hpow]; ring

theorem exists_norm_Gamma_le_on_strip {B : ℝ} (_hB : (1 / 4 : ℝ) ≤ B) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ s : ℂ, (1 / 4 : ℝ) ≤ s.re → s.re ≤ B →
      ‖Complex.Gamma s‖ ≤ c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
  have hright_ind : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re →
      s.re ≤ 3 / 2 + (n : ℝ) →
      ‖Complex.Gamma s‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
    intro n
    induction n with
    | zero =>
      simpa using exists_norm_Gamma_le_on_base_strip
    | succ k ih =>
      obtain ⟨C, hC, hbd⟩ := ih
      refine ⟨max C (C * (3 / 2 + (k : ℝ))), by positivity, fun s hs_lo hs_hi ↦ ?_⟩
      by_cases hle : s.re ≤ 3 / 2 + (k : ℝ)
      · exact (hbd s hs_lo hle).trans (by gcongr; exact le_max_left _ _)
      · push Not at hle
        have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hsm1_lo : (1 / 2 : ℝ) ≤ (s - 1).re := by simp; linarith
        have hsm1_hi : (s - 1).re ≤ 3 / 2 + (k : ℝ) := by simp; push_cast at hs_hi; linarith
        have hsm1_ne : s - 1 ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        have hrec : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
          have := Complex.Gamma_add_one (s - 1) hsm1_ne
          simpa using this
        have hnorm_sm1 : ‖s - 1‖ ≤ (3 / 2 + (k : ℝ)) * (1 + |s.im|) := by
          have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
          rw [abs_of_pos (by linarith : 0 < (s - 1).re)] at h1
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
            sub_zero] at h1 hsm1_hi
          nlinarith [abs_nonneg s.im]
        have hprev := hbd (s - 1) hsm1_lo hsm1_hi
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hprev
        rw [hrec, norm_mul]
        calc ‖s - 1‖ * ‖Complex.Gamma (s - 1)‖
            ≤ ((3 / 2 + (k : ℝ)) * (1 + |s.im|)) *
                (C * (1 + |s.im|) ^ (s.re - 1 - 1 / 2) * Real.exp (-π * |s.im| / 2)) := by gcongr
          _ = C * (3 / 2 + (k : ℝ)) * ((1 + |s.im|) ^ (s.re - 1 - 1 / 2) * (1 + |s.im|)) *
                Real.exp (-π * |s.im| / 2) := by ring
          _ = C * (3 / 2 + (k : ℝ)) * (1 + |s.im|) ^ (s.re - 1 / 2) *
                Real.exp (-π * |s.im| / 2) := by
              rw [show s.re - 1 / 2 = (s.re - 1 - 1 / 2) + 1 by ring,
                Real.rpow_add (by positivity), Real.rpow_one]
          _ ≤ max C (C * (3 / 2 + (k : ℝ))) * (1 + |s.im|) ^ (s.re - 1 / 2) *
                Real.exp (-π * |s.im| / 2) := by gcongr; exact le_max_right _ _
  set N : ℕ := ⌈B⌉₊
  obtain ⟨C, hC, hbd⟩ := hright_ind N
  refine ⟨8 * C, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  by_cases hhalf : (1 / 2 : ℝ) ≤ s.re
  · have hleN : s.re ≤ 3 / 2 + (N : ℝ) := by
      have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
      linarith
    exact (hbd s hhalf hleN).trans (by gcongr; linarith)
  · push Not at hhalf
    have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_lo; linarith
    have hs1_lo : (1 / 2 : ℝ) ≤ (s + 1).re := by simp; linarith
    have hs1_hi : (s + 1).re ≤ 3 / 2 + (N : ℝ) := by
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      simp; linarith
    have hprev := hbd (s + 1) hs1_lo hs1_hi
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hprev
    have hnorm_s : (1 / 8 : ℝ) * (1 + |s.im|) ≤ ‖s‖ := by
      have h1 : (1 / 4 : ℝ) ≤ ‖s‖ :=
        hs_lo.trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
      have h2 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
      linarith
    have hrec : ‖Complex.Gamma s‖ = ‖Complex.Gamma (s + 1)‖ / ‖s‖ := by
      rw [Complex.Gamma_add_one s hs_ne, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hs_ne)]
    rw [hrec]
    calc ‖Complex.Gamma (s + 1)‖ / ‖s‖
        ≤ (C * (1 + |s.im|) ^ (s.re + 1 - 1 / 2) * Real.exp (-π * |s.im| / 2)) /
            ((1 / 8 : ℝ) * (1 + |s.im|)) :=
          div_le_div₀ (by positivity) hprev (by positivity) hnorm_s
      _ = 8 * C * ((1 + |s.im|) ^ (s.re + 1 - 1 / 2) / (1 + |s.im|)) *
            Real.exp (-π * |s.im| / 2) := by
          rw [div_mul_eq_div_div_swap, show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, div_inv_eq_mul]
          ring
      _ = 8 * C * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2) := by
          rw [show s.re + 1 - 1 / 2 = (s.re - 1 / 2) + 1 by ring,
            Real.rpow_add (by positivity), Real.rpow_one, mul_div_cancel_right₀ _ (by positivity)]

theorem exists_norm_chi_factor_le {B : ℝ} (hB : (1 / 2 : ℝ) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B →
      ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2)‖ ≤
        C * (1 + |s.im|) ^ (s.re - 1 / 2) := by
  obtain ⟨c₂, hc₂, hst⟩ := exists_norm_Gamma_le_on_strip (B := B) (by linarith)
  refine ⟨2 * c₂, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hGamma := hst s (by linarith) hs_hi
  have h2pi : ‖(2 * (π : ℂ)) ^ (-s)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  have hcos : ‖Complex.cos (π * s / 2)‖ ≤ Real.exp (π * |s.im| / 2) := by
    rw [Complex.cos]
    have him1 : (π * s / 2 * I).re = -(π * s.im / 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have him2 : (-(π * s / 2) * I).re = π * s.im / 2 := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    calc ‖(Complex.exp (π * s / 2 * I) + Complex.exp (-(π * s / 2) * I)) / 2‖
        = ‖Complex.exp (π * s / 2 * I) + Complex.exp (-(π * s / 2) * I)‖ / 2 := by
            rw [norm_div, Complex.norm_ofNat]
      _ ≤ (‖Complex.exp (π * s / 2 * I)‖ + ‖Complex.exp (-(π * s / 2) * I)‖) / 2 := by
            gcongr; exact norm_add_le _ _
      _ = (Real.exp (-(π * s.im / 2)) + Real.exp (π * s.im / 2)) / 2 := by
            rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
      _ ≤ (Real.exp (π * |s.im| / 2) + Real.exp (π * |s.im| / 2)) / 2 := by
            gcongr
            · have : -s.im ≤ |s.im| := neg_le_abs s.im
              nlinarith [Real.pi_pos]
            · have : s.im ≤ |s.im| := le_abs_self s.im
              nlinarith [Real.pi_pos]
      _ = Real.exp (π * |s.im| / 2) := by ring
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖Complex.cos (π * s / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2)) *
          Real.exp (π * |s.im| / 2) := by gcongr
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) *
          (Real.exp (-π * |s.im| / 2) * Real.exp (π * |s.im| / 2)) := by ring
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) := by
          rw [← Real.exp_add, show -π * |s.im| / 2 + π * |s.im| / 2 = 0 by ring, Real.exp_zero,
            mul_one]

theorem exists_norm_riemannZeta_le_on_strip (a b : ℝ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ A := by
  set B : ℝ := max (1 / 2) (max b (1 - a))
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_norm_chi_factor_le (B := B) (le_max_left _ _)
  set C₀ : ℝ := max (4 + 2 * B) (Cχ * (4 + 2 * B))
  set A₀ : ℝ := max 1 (B + 1 / 2)
  refine ⟨C₀, A₀, by positivity, by positivity, fun s hsa hsb him ↦ ?_⟩
  rcases le_or_gt (1 / 2 : ℝ) s.re with hge | hlt
  · have h1 := norm_riemannZeta_le_of_half_le_re hge him
    have hsb' : s.re ≤ B := hsb.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖riemannZeta s‖ ≤ 4 * (1 + |s.im|) + 2 * B * (1 + |s.im|) := by
            nlinarith [abs_nonneg s.im]
      _ = (4 + 2 * B) * (1 + |s.im|) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      _ ≤ C₀ * (1 + |s.im|) ^ A₀ := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_left _ _
  ·
    set w : ℂ := 1 - s
    have hw_re_lo : (1 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
    have hw_re_hi : w.re ≤ B := by
      simp only [w, sub_re, one_re]
      exact (by linarith : 1 - s.re ≤ 1 - a).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hw_im : |w.im| = |s.im| := by simp [w]
    have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
      have := congrArg Complex.re h
      simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne_one : w ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      simp only [w, sub_im, one_im, zero_sub, neg_eq_zero] at this
      rw [this, abs_zero] at him; linarith
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne_one
    rw [show 1 - w = s by simp [w]] at hfe
    rw [hfe, norm_mul]
    have hχ_bd := hχ w hw_re_lo hw_re_hi
    have hζ_bd := norm_riemannZeta_le_of_half_le_re hw_re_lo (by rwa [hw_im])
    rw [hw_im] at hχ_bd hζ_bd
    have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos (π * w / 2)‖ *
          ‖riemannZeta w‖
        ≤ (Cχ * (1 + |s.im|) ^ (w.re - 1 / 2)) * ((4 + 2 * B) * (1 + |s.im|)) := by
          gcongr; nlinarith [abs_nonneg s.im]
      _ = (Cχ * (4 + 2 * B)) * (1 + |s.im|) ^ (w.re + 1 / 2) := by
          rw [show (1 + |s.im|) ^ (w.re + 1 / 2) =
            (1 + |s.im|) ^ (w.re - 1 / 2) * (1 + |s.im|) by
              rw [show w.re + 1 / 2 = (w.re - 1 / 2) + 1 by ring,
                Real.rpow_add (by positivity), Real.rpow_one]]
          ring
      _ ≤ C₀ * (1 + |s.im|) ^ A₀ := by
          gcongr
          · exact le_max_right _ _
          · exact (by linarith : w.re + 1 / 2 ≤ B + 1 / 2).trans (le_max_right _ _)

private lemma natCast_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * I) = Complex.exp (I * (-(Real.log n) : ℝ) * (t : ℂ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn_pos.le]
  congr 1; push_cast; ring

private lemma norm_natCast_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
  rw [natCast_cpow_neg_mul_I hn,
    show I * (-(Real.log n) : ℝ) * (t : ℂ) = (((-(Real.log n) * t : ℝ) : ℂ) * I) by
      push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma gaussian_fourier_eval {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (-(((1 / (4 * T ^ 2) : ℝ) : ℂ)) * (t : ℂ) ^ 2) =
      ((2 * √π * T * Real.exp (-(T ^ 2 * ω ^ 2)) : ℝ) : ℂ) := by
  set b : ℝ := 1 / (4 * T ^ 2)
  have hb : 0 < b := by positivity
  have h := fourierIntegral_gaussian (b := (b : ℂ))
    (by simpa only [Complex.ofReal_re] using hb) (ω : ℂ)
  rw [h]
  have hpi_b : ((π : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = ((2 * √π * T : ℝ) : ℂ) := by
    have hdiv : (π : ℂ) / (b : ℂ) = (((4 * π * T ^ 2 : ℝ) : ℂ)) := by
      dsimp only [b]; push_cast; field_simp [hT.ne']
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    have hsq : 4 * π * T ^ 2 = (2 * √π * T) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hexp : Complex.exp (-((ω : ℂ) ^ 2) / (4 * (b : ℂ))) =
      ((Real.exp (-(T ^ 2 * ω ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    dsimp only [b]
    push_cast
    field_simp [hT.ne']
  rw [hpi_b, hexp, ← Complex.ofReal_mul]

private lemma gaussian_sum_Icc_le {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) ≤ √(π / c) / 2 := by
  have hsum_int :
      ∑ k ∈ Finset.Icc 1 N, ∫ u in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * u ^ 2) =
        ∫ u in (0 : ℝ)..(N : ℝ), Real.exp (-c * u ^ 2) := by
    induction N with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, sum_insert (by simp), ih, add_comm]
      have hcont : Continuous (fun u : ℝ ↦ Real.exp (-c * u ^ 2)) := by fun_prop
      have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rw [hsub]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hstep : ∀ k ∈ Finset.Icc 1 N,
      Real.exp (-c * (k : ℝ) ^ 2) ≤
        ∫ u in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * u ^ 2) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
    have hle : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
    have hcont : Continuous (fun u : ℝ ↦ Real.exp (-c * u ^ 2)) := by fun_prop
    calc Real.exp (-c * (k : ℝ) ^ 2)
        = ∫ _ in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * (k : ℝ) ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ u in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * u ^ 2) := by
            refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
              (hcont.intervalIntegrable _ _) fun u hu ↦ Real.exp_le_exp.mpr ?_
            have huk : u ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [hu.1]) hu.2 2
            nlinarith
  calc ∑ k ∈ Finset.Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Icc 1 N, ∫ u in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * u ^ 2) :=
        sum_le_sum hstep
    _ = ∫ u in (0 : ℝ)..(N : ℝ), Real.exp (-c * u ^ 2) := hsum_int
    _ = ∫ u in Set.Ioc (0 : ℝ) (N : ℝ), Real.exp (-c * u ^ 2) :=
        intervalIntegral.integral_of_le (Nat.cast_nonneg N)
    _ ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u ^ 2) :=
        setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
          (Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
          (Eventually.of_forall fun _ hu ↦ hu.1)
    _ = √(π / c) / 2 := integral_gaussian_Ioi c

private lemma sum_exp_log_diff_sq_le {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    ∑ n ∈ Finset.Icc 1 N, Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      1 + √π * (N : ℝ) / T := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set c : ℝ := (T / (N : ℝ)) ^ 2
  have hc : 0 < c := by positivity
  have hlog_ge : ∀ n ∈ Finset.Icc 1 N,
      ((n : ℝ) - (m : ℝ)) ^ 2 / (N : ℝ) ^ 2 ≤ (Real.log n - Real.log m) ^ 2 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1
    have hnN : (n : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
    have hmN : (m : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
    suffices h : |(n : ℝ) - (m : ℝ)| / (N : ℝ) ≤ |Real.log n - Real.log m| by
      have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hNpos.le) h 2
      simpa only [div_pow, sq_abs] using hsq
    rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
    · rw [abs_of_nonneg (sub_nonneg.mpr hmn),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hmn)),
        ← Real.log_div (by linarith) (by linarith)]
      have h1 : 1 - (m : ℝ) / (n : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
        simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos (by linarith) (by linarith))
      refine le_trans ?_ h1
      rw [show 1 - (m : ℝ) / (n : ℝ) = ((n : ℝ) - m) / n by
        field_simp [show (n : ℝ) ≠ 0 by linarith]]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hmn) (by linarith) hnN
    · rw [abs_sub_comm (n : ℝ) m, abs_sub_comm (Real.log n) (Real.log m),
        abs_of_nonneg (sub_nonneg.mpr hnm),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hnm)),
        ← Real.log_div (by linarith) (by linarith)]
      have h1 : 1 - (n : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
        simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos (by linarith) (by linarith))
      refine le_trans ?_ h1
      rw [show 1 - (n : ℝ) / (m : ℝ) = ((m : ℝ) - n) / m by
        field_simp [show (m : ℝ) ≠ 0 by linarith]]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hnm) (by linarith) hmN
  have h1 : ∑ n ∈ Finset.Icc 1 N, Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      ∑ n ∈ Finset.Icc 1 N, Real.exp (-c * ((n : ℝ) - m) ^ 2) := by
    refine sum_le_sum fun n hn ↦ Real.exp_le_exp.mpr ?_
    have hge := hlog_ge n hn
    dsimp only [c]
    rw [div_pow, neg_mul, show T ^ 2 / (N : ℝ) ^ 2 * ((n : ℝ) - m) ^ 2 =
      T ^ 2 * (((n : ℝ) - m) ^ 2 / (N : ℝ) ^ 2) by ring]
    nlinarith [sq_nonneg T]
  refine h1.trans ?_
  have hsplit : ∑ n ∈ Finset.Icc 1 N, Real.exp (-c * ((n : ℝ) - m) ^ 2) =
      1 + ∑ n ∈ (Finset.Icc 1 N).filter (· < m), Real.exp (-c * ((n : ℝ) - m) ^ 2) +
        ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), Real.exp (-c * ((n : ℝ) - m) ^ 2) := by
    have hdisj : Disjoint ((Finset.Icc 1 N).filter (· < m)) ((Finset.Icc 1 N).filter (m < ·)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hunion : (Finset.Icc 1 N).erase m =
        (Finset.Icc 1 N).filter (· < m) ∪ (Finset.Icc 1 N).filter (m < ·) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.add_sum_erase _ _ hm, hunion, sum_union hdisj]
    simp [add_assoc]
  have hlt_le : ∑ n ∈ (Finset.Icc 1 N).filter (· < m), Real.exp (-c * ((n : ℝ) - m) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) := by
    have himg : ∑ n ∈ (Finset.Icc 1 N).filter (· < m), Real.exp (-c * ((n : ℝ) - m) ^ 2) =
        ∑ k ∈ ((Finset.Icc 1 N).filter (· < m)).image (fun n ↦ m - n),
          Real.exp (-c * (k : ℝ) ^ 2) := by
      rw [sum_image]
      · refine sum_congr rfl fun n hn ↦ ?_
        have hlt := (Finset.mem_filter.mp hn).2
        rw [Nat.cast_sub hlt.le]; congr 1; ring
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab; omega
    rw [himg]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ (Real.exp_pos _).le)
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hn1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hlt := (Finset.mem_filter.mp hn).2
    have hm1 := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hgt_le : ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), Real.exp (-c * ((n : ℝ) - m) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) := by
    have himg : ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), Real.exp (-c * ((n : ℝ) - m) ^ 2) =
        ∑ k ∈ ((Finset.Icc 1 N).filter (m < ·)).image (fun n ↦ n - m),
          Real.exp (-c * (k : ℝ) ^ 2) := by
      rw [sum_image]
      · refine sum_congr rfl fun n hn ↦ ?_
        have hgt := (Finset.mem_filter.mp hn).2
        rw [Nat.cast_sub hgt.le]
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab; omega
    rw [himg]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ (Real.exp_pos _).le)
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hn1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hgt := (Finset.mem_filter.mp hn).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsqrt_c : √(π / c) = √π * (N : ℝ) / T := by
    dsimp only [c]
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (by positivity), div_div_eq_mul_div]
  have hg := gaussian_sum_Icc_le hc N
  rw [hsqrt_c] at hg
  linarith

-- Gaussian mean square used both here and in the discrete sampling estimate.
theorem integral_norm_dirichletSum_sq_le (N : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hTpos : 0 < T := by linarith
  set b : ℝ := 1 / (4 * T ^ 2)
  have hb : 0 < b := by positivity
  set S : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hS_cont : Continuous S := by
    refine continuous_finsetSum _ fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have heq : (fun t : ℝ ↦ a n * (n : ℂ) ^ (-(t : ℂ) * I)) =
        fun t : ℝ ↦ a n * Complex.exp (I * (-(Real.log n) : ℝ) * (t : ℂ)) :=
      funext fun t ↦ by rw [natCast_cpow_neg_mul_I hn1]
    rw [heq]; fun_prop
  have hS_bd : ∀ t : ℝ, ‖S t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := fun t ↦
    (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ by
      rw [norm_mul, norm_natCast_cpow_neg_mul_I (Finset.mem_Icc.mp hn).1, mul_one])
  have hInt_w : Integrable (fun t : ℝ ↦ Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2) := by
    refine ((integrable_exp_neg_mul_sq hb).mul_const
      ((∑ n ∈ Finset.Icc 1 N, ‖a n‖) ^ 2)).mono'
      (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hS_bd t) 2)
      (Real.exp_pos _).le
  have hstep1 : ∫ t in (-T)..T, ‖S t‖ ^ 2 ≤
      Real.exp (1 / 4) * ∫ t : ℝ, Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    calc ∫ t in Set.Ioc (-T) T, ‖S t‖ ^ 2
        ≤ ∫ t in Set.Ioc (-T) T,
            Real.exp (1 / 4) * (Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2) := by
          have hintS : IntegrableOn (fun t : ℝ ↦ ‖S t‖ ^ 2) (Set.Ioc (-T) T) :=
            ((continuous_pow 2).comp hS_cont.norm).continuousOn.integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self
          refine setIntegral_mono_on hintS (hInt_w.const_mul _).integrableOn
            measurableSet_Ioc fun t ht ↦ ?_
          have ht2 : t ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
          have hexp1 : 1 ≤ Real.exp (1 / 4) * Real.exp (-b * t ^ 2) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            dsimp only [b]
            have hT2 : 0 < 4 * T ^ 2 := by positivity
            have : t ^ 2 / (4 * T ^ 2) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ hT2 (by norm_num)]; linarith
            linarith [show -((1 / (4 * T ^ 2)) * t ^ 2) = -(t ^ 2 / (4 * T ^ 2)) by ring]
          calc ‖S t‖ ^ 2 = 1 * ‖S t‖ ^ 2 := (one_mul _).symm
            _ ≤ (Real.exp (1 / 4) * Real.exp (-b * t ^ 2)) * ‖S t‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _)
            _ = Real.exp (1 / 4) * (Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2) := mul_assoc _ _ _
      _ ≤ ∫ t : ℝ, Real.exp (1 / 4) * (Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2) :=
          setIntegral_le_integral (hInt_w.const_mul _)
            (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  have hterm_int : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      Integrable (fun t : ℝ ↦ (a m * starRingEnd ℂ (a n)) *
        (Complex.exp (I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2))) := by
    intro m _ n _
    refine ((integrable_exp_neg_mul_sq hb).const_mul (‖a m * starRingEnd ℂ (a n)‖)).mono'
      (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul,
      show I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ) =
        (((Real.log n - Real.log m) * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_cexp_neg_mul_sq, Complex.ofReal_re]
  have hquad_eq : ∀ t : ℝ, ((Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
        (Complex.exp (I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2)) := by
    intro t
    have hnormSq : ((‖S t‖ ^ 2 : ℝ) : ℂ) = S t * starRingEnd ℂ (S t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hnormSq, Complex.ofReal_exp]
    dsimp only [S]
    rw [map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [map_mul, natCast_cpow_neg_mul_I hm1, natCast_cpow_neg_mul_I hn1, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (I * (-(Real.log n) : ℝ) * (t : ℂ)) =
        I * (Real.log n : ℝ) * (t : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    rw [hconj]
    have hexp_eq : Complex.exp ((-b * t ^ 2 : ℝ) : ℂ) =
        Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2) := by
      congr 1; push_cast; ring
    rw [hexp_eq]
    have hcomb : Complex.exp (I * (-(Real.log m) : ℝ) * (t : ℂ)) *
        Complex.exp (I * (Real.log n : ℝ) * (t : ℂ)) =
        Complex.exp (I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2) *
          (a m * Complex.exp (I * (-(Real.log m) : ℝ) * (t : ℂ)) *
            (starRingEnd ℂ (a n) * Complex.exp (I * (Real.log n : ℝ) * (t : ℂ))))
        = (a m * starRingEnd ℂ (a n)) *
            ((Complex.exp (I * (-(Real.log m) : ℝ) * (t : ℂ)) *
              Complex.exp (I * (Real.log n : ℝ) * (t : ℂ))) *
            Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2)) := by ring
      _ = _ := by rw [hcomb]
  have hval : ∫ t : ℝ, Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 ≤
      2 * √π * T * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖ * ‖a n‖ * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
    have hC : ((∫ t : ℝ, Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
          ((2 * √π * T * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp_rw [hquad_eq]
      rw [integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun n hn ↦ hterm_int m hm n hn]
      refine sum_congr rfl fun m hm ↦ ?_
      rw [integral_finsetSum _ fun n hn ↦ hterm_int m hm n hn]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul, gaussian_fourier_eval hTpos (Real.log n - Real.log m)]
    have hre := congrArg Complex.re hC
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    calc (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
            ((2 * √π * T * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)).re
        ≤ ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
            ((2 * √π * T *
              Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖(a m * starRingEnd ℂ (a n)) *
              ((2 * √π * T *
                Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ = 2 * √π * T * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖a m‖ * ‖a n‖ * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          ring
  have hsymm : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖ * ‖a n‖ * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      (1 + √π * (N : ℝ) / T) * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 := by
    have ham : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ‖a m‖ * ‖a n‖ * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
            Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
      refine sum_le_sum fun m _ ↦ sum_le_sum fun n _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
    refine ham.trans ?_
    have hsplit : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
            Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) =
        ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 *
          ∑ n ∈ Finset.Icc 1 N, Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
      have h1 : ∀ m n : ℕ, ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
          Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) =
          (‖a m‖ ^ 2 / 2) * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) +
          (‖a n‖ ^ 2 / 2) *
            Real.exp (-(T ^ 2 * (Real.log m - Real.log n) ^ 2)) := fun m n ↦ by
        rw [show (Real.log m - Real.log n) ^ 2 = (Real.log n - Real.log m) ^ 2 by ring]; ring
      simp_rw [h1, sum_add_distrib]
      rw [sum_comm (s := Finset.Icc 1 N) (t := Finset.Icc 1 N)
        (f := fun m n ↦
          (‖a n‖ ^ 2 / 2) * Real.exp (-(T ^ 2 * (Real.log m - Real.log n) ^ 2)))]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [← mul_sum]; ring
    rw [hsplit, mul_sum]
    refine sum_le_sum fun m hm ↦ ?_
    rw [mul_comm (1 + √π * (N : ℝ) / T)]
    exact mul_le_mul_of_nonneg_left (sum_exp_log_diff_sq_le hN hTpos hm) (sq_nonneg _)
  have hconst : Real.exp (1 / 4) * (2 * √π * T * (1 + √π * (N : ℝ) / T)) ≤
      10 * (T + (N : ℝ)) := by
    have hexp4 : Real.exp (1 / 4) ≤ 4 / 3 := by
      have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
        linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
      have h2 : (Real.exp (-1 / 4))⁻¹ ≤ (3 / 4)⁻¹ := inv_anti₀ (by norm_num) h1
      rw [← Real.exp_neg, neg_div, neg_neg] at h2
      linarith
    have hsqrt_le : √π ≤ π := by
      have h1 : 1 ≤ π := by linarith [Real.two_le_pi]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hmul : 2 * √π * T * (1 + √π * (N : ℝ) / T) =
        2 * √π * T + 2 * π * (N : ℝ) := by
      have hsq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
      field_simp [hTpos.ne']
      nlinarith
    rw [hmul]
    have hpi_lt : π < 3.15 := Real.pi_lt_d2
    have hbd1 : 2 * √π * T + 2 * π * (N : ℝ) ≤ 2 * π * (T + (N : ℝ)) := by nlinarith
    calc Real.exp (1 / 4) * (2 * √π * T + 2 * π * (N : ℝ))
        ≤ (4 / 3) * (2 * π * (T + (N : ℝ))) :=
          mul_le_mul hexp4 hbd1 (by positivity) (by norm_num)
      _ ≤ 10 * (T + (N : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  calc ∫ t in (-T)..T, ‖S t‖ ^ 2
      ≤ Real.exp (1 / 4) * ∫ t : ℝ, Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 := hstep1
    _ ≤ Real.exp (1 / 4) * (2 * √π * T * ((1 + √π * (N : ℝ) / T) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hval.trans (mul_le_mul_of_nonneg_left hsymm (by positivity)))
          (Real.exp_pos _).le
    _ = (Real.exp (1 / 4) * (2 * √π * T * (1 + √π * (N : ℝ) / T))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    _ ≤ 10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hconst (sum_nonneg fun _ _ ↦ sq_nonneg _)

noncomputable def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
    I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

lemma rectInt_def (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt f a b c d =
      (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
        (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
        I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I)) := rfl

lemma rectInt_eq_zero_of_diff {f : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : DifferentiableOn ℂ f (Set.Icc a b ×ℂ Set.Icc c d)) :
    rectInt f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, Set.uIcc_of_le hab, Set.uIcc_of_le hcd, smul_eq_mul] at h
  exact h hf

lemma rectInt_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (hbot : ∀ x ∈ Set.uIcc a b, f ((x : ℂ) + (c : ℂ) * I) = g ((x : ℂ) + (c : ℂ) * I))
    (htop : ∀ x ∈ Set.uIcc a b, f ((x : ℂ) + (d : ℂ) * I) = g ((x : ℂ) + (d : ℂ) * I))
    (hright : ∀ y ∈ Set.uIcc c d, f ((b : ℂ) + (y : ℂ) * I) = g ((b : ℂ) + (y : ℂ) * I))
    (hleft : ∀ y ∈ Set.uIcc c d,
      f ((a : ℂ) + (y : ℂ) * I) = g ((a : ℂ) + (y : ℂ) * I)) :
    rectInt f a b c d = rectInt g a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_congr hleft]

lemma rectInt_const_mul (c₀ : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt (fun z ↦ c₀ * f z) a b c d = c₀ * rectInt f a b c d := by
  dsimp only [rectInt]
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma rectInt_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf₁ : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (c : ℂ) * I)) volume a b)
    (hf₂ : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (d : ℂ) * I)) volume a b)
    (hf₃ : IntervalIntegrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)) volume c d)
    (hf₄ : IntervalIntegrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)) volume c d)
    (hg₁ : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (c : ℂ) * I)) volume a b)
    (hg₂ : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (d : ℂ) * I)) volume a b)
    (hg₃ : IntervalIntegrable (fun y : ℝ ↦ g ((b : ℂ) + (y : ℂ) * I)) volume c d)
    (hg₄ : IntervalIntegrable (fun y : ℝ ↦ g ((a : ℂ) + (y : ℂ) * I)) volume c d) :
    rectInt (fun z ↦ f z + g z) a b c d = rectInt f a b c d + rectInt g a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_add hf₁ hg₁, intervalIntegral.integral_add hf₂ hg₂,
    intervalIntegral.integral_add hf₃ hg₃, intervalIntegral.integral_add hf₄ hg₄]
  ring

lemma rectInt_inv_sub_sq {p : ℂ} {a b c d : ℝ}
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d) :
    rectInt (fun z ↦ ((z - p) ^ 2)⁻¹) a b c d = 0 := by
  have hhoriz : ∀ {y₀ : ℝ}, p.im ≠ y₀ →
      ∫ x : ℝ in a..b, (((x : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹ =
        -(((b : ℂ) + (y₀ : ℂ) * I - p)⁻¹) -
          -(((a : ℂ) + (y₀ : ℂ) * I - p)⁻¹) := by
    intro y₀ hy₀
    have hne : ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * I - p ≠ 0 := fun x h ↦
      hy₀ (by have := congrArg Complex.im h; simp at this; linarith)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -(((x : ℂ) + (y₀ : ℂ) * I - p)⁻¹))
      (f' := fun x : ℝ ↦ (((x : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹) (fun x _ ↦ ?_)
      (Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop)
        fun x ↦ pow_ne_zero 2 (hne x)) a b)
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y₀ : ℂ) * I - p) 1 x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y₀ : ℂ) * I)).sub_const p
    exact (h1.inv (hne x)).neg.congr_deriv (by rw [neg_div, neg_neg, one_div])
  have hvert : ∀ {x₀ : ℝ}, p.re ≠ x₀ →
      I * (∫ y : ℝ in c..d, (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) =
        -(((x₀ : ℂ) + (d : ℂ) * I - p)⁻¹) -
          -(((x₀ : ℂ) + (c : ℂ) * I - p)⁻¹) := by
    intro x₀ hx₀
    have hne : ∀ y : ℝ, (x₀ : ℂ) + (y : ℂ) * I - p ≠ 0 := fun y h ↦
      hx₀ (by have := congrArg Complex.re h; simp at this; linarith)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ -(((x₀ : ℂ) + (y : ℂ) * I - p)⁻¹))
      (f' := fun y : ℝ ↦ I * (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) (fun y _ ↦ ?_)
      (Continuous.intervalIntegrable (continuous_const.mul
        (Continuous.inv₀ (by fun_prop) fun y ↦ pow_ne_zero 2 (hne y))) c d)
    have h1 : HasDerivAt (fun t : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * I - p) I y := by
      have hm := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
      simpa using (hm.const_add (x₀ : ℂ)).sub_const p
    have h2 := (h1.inv (hne y)).neg
    refine h2.congr_deriv ?_
    rw [neg_div, neg_neg, div_eq_mul_inv]
  dsimp only [rectInt]
  rw [hhoriz hc, hhoriz hd, hvert hb, hvert ha]
  ring

lemma rectInt_inv_sub {p : ℂ} {a b c d : ℝ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectInt (fun z ↦ (z - p)⁻¹) a b c d = 2 * (π : ℂ) * I := by
  set a' : ℝ := a - p.re
  set b' : ℝ := b - p.re
  set c' : ℝ := c - p.im
  set d' : ℝ := d - p.im
  have ha' : a' < 0 := sub_neg.mpr ha
  have hb' : 0 < b' := sub_pos.mpr hb
  have hc' : c' < 0 := sub_neg.mpr hc
  have hd' : 0 < d' := sub_pos.mpr hd
  have hshift_x : ∀ y : ℝ, ∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I - p)⁻¹ =
      ∫ x : ℝ in a'..b', ((x : ℂ) + ((y - p.im : ℝ) : ℂ) * I)⁻¹ := by
    intro y
    rw [← intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ ((x : ℂ) + ((y - p.im : ℝ) : ℂ) * I)⁻¹) p.re]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1; apply Complex.ext <;> simp
  have hshift_y : ∀ x : ℝ, ∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I - p)⁻¹ =
      ∫ y : ℝ in c'..d', (((x - p.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro x
    rw [← intervalIntegral.integral_comp_sub_right
      (fun y : ℝ ↦ (((x - p.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) p.im]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    congr 1; apply Complex.ext <;> simp
  have hhoriz : ∀ {y : ℝ}, y ≠ 0 →
      ∫ x : ℝ in a'..b', ((x : ℂ) + (y : ℂ) * I)⁻¹ =
        ((1 / 2 * Real.log (b' ^ 2 + y ^ 2) - 1 / 2 * Real.log (a' ^ 2 + y ^ 2) : ℝ) : ℂ) +
        ((-Real.arctan (b' / y) + Real.arctan (a' / y) : ℝ) : ℂ) * I := by
    intro y hy
    have hpos : ∀ x : ℝ, 0 < x ^ 2 + y ^ 2 := fun x ↦ by positivity
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h ↦
      hy (by simpa using congrArg Complex.im h)
    set F : ℝ → ℂ := fun x ↦
      ((1 / 2 * Real.log (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-Real.arctan (x / y) : ℝ) : ℂ) * I
    have hderiv : ∀ x : ℝ, HasDerivAt F (((x : ℂ) + (y : ℂ) * I)⁻¹) x := fun x ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (t ^ 2 + y ^ 2))
          (x / (x ^ 2 + y ^ 2)) x := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
        have hlog := (hsq.log (hpos x).ne').const_mul (1 / 2 : ℝ)
        refine hlog.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun t : ℝ ↦ -Real.arctan (t / y)) (-y / (x ^ 2 + y ^ 2)) x := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ t / y) (1 / y) x := by
          simpa using (hasDerivAt_id x).div_const y
        have harc1 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / y))
            (1 / (1 + (x / y) ^ 2) * (1 / y)) x :=
          HasDerivAt.comp (h₂ := Real.arctan) x (Real.hasDerivAt_arctan (x / y)) hdiv
        have harc : HasDerivAt (fun t : ℝ ↦ -Real.arctan (t / y))
            (-(1 / (1 + (x / y) ^ 2) * (1 / y))) x := harc1.neg
        refine harc.congr_deriv ?_
        have hden : x ^ 2 + y ^ 2 ≠ 0 := (hpos x).ne'
        field_simp [hy, hden]; ring
      have hdC : HasDerivAt F
          (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 * Real.log (t ^ 2 + y ^ 2) : ℝ) : ℂ))
            ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) x :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd1
        have h2 : HasDerivAt (fun t : ℝ ↦ ((-Real.arctan (t / y) : ℝ) : ℂ) * I)
            (((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) x :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd2).mul_const I
        exact h1.add h2
      refine hdC.congr_deriv ?_
      refine eq_inv_of_mul_eq_one_left ?_
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
      · field_simp [(hpos x).ne']; ring
      · field_simp [(hpos x).ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a') (b := b')
      (fun x _ ↦ hderiv x)
      (Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) hne) a' b')
    rw [hftc]; dsimp only [F]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    ring
  have hvert : ∀ {x : ℝ}, x ≠ 0 →
      I * (∫ y : ℝ in c'..d', ((x : ℂ) + (y : ℂ) * I)⁻¹) =
        ((1 / 2 * Real.log (x ^ 2 + d' ^ 2) - 1 / 2 * Real.log (x ^ 2 + c' ^ 2) : ℝ) : ℂ) +
        ((Real.arctan (d' / x) - Real.arctan (c' / x) : ℝ) : ℂ) * I := by
    intro x hx
    have hpos : ∀ y : ℝ, 0 < x ^ 2 + y ^ 2 := fun y ↦ by positivity
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h ↦
      hx (by simpa using congrArg Complex.re h)
    set F : ℝ → ℂ := fun y ↦
      ((1 / 2 * Real.log (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((Real.arctan (y / x) : ℝ) : ℂ) * I
    have hderiv : ∀ y : ℝ, HasDerivAt F (I * ((x : ℂ) + (y : ℂ) * I)⁻¹) y := fun y ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (x ^ 2 + t ^ 2))
          (y / (x ^ 2 + y ^ 2)) y := by
        have hsq : HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2) (2 * y) y := by
          simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
        have hlog := (hsq.log (hpos y).ne').const_mul (1 / 2 : ℝ)
        refine hlog.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / x)) (x / (x ^ 2 + y ^ 2)) y := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ t / x) (1 / x) y := by
          simpa using (hasDerivAt_id y).div_const x
        have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / x))
            (1 / (1 + (y / x) ^ 2) * (1 / x)) y :=
          HasDerivAt.comp (h₂ := Real.arctan) y (Real.hasDerivAt_arctan (y / x)) hdiv
        refine harc.congr_deriv ?_
        have hden : x ^ 2 + y ^ 2 ≠ 0 := (hpos y).ne'
        field_simp [hx, hden]
      have hdC : HasDerivAt F
          (((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 * Real.log (x ^ 2 + t ^ 2) : ℝ) : ℂ))
            ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) y :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd1
        have h2 : HasDerivAt (fun t : ℝ ↦ ((Real.arctan (t / x) : ℝ) : ℂ) * I)
            (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) y :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd2).mul_const I
        exact h1.add h2
      refine hdC.congr_deriv ?_
      rw [← div_eq_mul_inv, eq_div_iff (hne y)]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, sub_zero, add_zero, zero_add]
      · field_simp [(hpos y).ne']; ring
      · field_simp [(hpos y).ne']; ring
    rw [← intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c') (b := d')
      (fun y _ ↦ hderiv y)
      (Continuous.intervalIntegrable
        (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne)) c' d')
    rw [hftc]; dsimp only [F]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  dsimp only [rectInt]
  rw [hshift_x c, hshift_x d, hshift_y b, hshift_y a]
  change (∫ x : ℝ in a'..b', ((x : ℂ) + (c' : ℂ) * I)⁻¹) -
      (∫ x : ℝ in a'..b', ((x : ℂ) + (d' : ℂ) * I)⁻¹) +
      I * (∫ y : ℝ in c'..d', ((b' : ℂ) + (y : ℂ) * I)⁻¹) -
      I * (∫ y : ℝ in c'..d', ((a' : ℂ) + (y : ℂ) * I)⁻¹) = 2 * (π : ℂ) * I
  rw [hhoriz hc'.ne, hhoriz hd'.ne', hvert hb'.ne', hvert ha'.ne]
  have h1 : Real.arctan (d' / b') = π / 2 - Real.arctan (b' / d') := by
    simpa [inv_div] using Real.arctan_inv_of_pos (div_pos hb' hd')
  have h2 : Real.arctan (c' / a') = π / 2 - Real.arctan (a' / c') := by
    simpa [inv_div] using Real.arctan_inv_of_pos (div_pos_of_neg_of_neg ha' hc')
  have h3 : Real.arctan (d' / a') = -(π / 2) - Real.arctan (a' / d') := by
    simpa [inv_div] using Real.arctan_inv_of_neg (div_neg_of_neg_of_pos ha' hd')
  have h4 : Real.arctan (c' / b') = -(π / 2) - Real.arctan (b' / c') := by
    simpa [inv_div] using Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hb' hc')
  rw [show (2 : ℂ) * (π : ℂ) * I = ((2 * π : ℝ) : ℂ) * I by push_cast; ring]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add]
    linarith

lemma rectInt_add_continuous {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d))
    (hg : ContinuousOn g (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d)) :
    rectInt (fun z ↦ f z + g z) a b c d = rectInt f a b c d + rectInt g a b c d := by
  have hi : ∀ {h : ℂ → ℂ},
      ContinuousOn h (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d) →
      (IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (c : ℂ) * I)) volume a b) ∧
      (IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (d : ℂ) * I)) volume a b) ∧
      (IntervalIntegrable (fun y : ℝ ↦ h ((b : ℂ) + (y : ℂ) * I)) volume c d) ∧
      (IntervalIntegrable (fun y : ℝ ↦ h ((a : ℂ) + (y : ℂ) * I)) volume c d) := fun hh ↦
    ⟨(hh.comp (by fun_prop) fun x hx ↦
        Or.inl ⟨by simpa using hx, by simp⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun x hx ↦
        Or.inl ⟨by simpa using hx, by simp⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun y hy ↦
        Or.inr ⟨by simp, by simpa using hy⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun y hy ↦
        Or.inr ⟨by simp, by simpa using hy⟩).intervalIntegrable⟩
  obtain ⟨f1, f2, f3, f4⟩ := hi hf
  obtain ⟨g1, g2, g3, g4⟩ := hi hg
  exact rectInt_add f1 f2 f3 f4 g1 g2 g3 g4

lemma continuousOn_rectEdges_inv_sub {p : ℂ} {a b c d : ℝ}
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d) :
    ContinuousOn (fun z : ℂ ↦ (z - p)⁻¹)
      (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d) := by
  refine ContinuousOn.inv₀ (by fun_prop) fun z hz h0 ↦ ?_
  have hzp : z = p := sub_eq_zero.mp h0
  subst hzp
  simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩
  · exact hc h
  · exact hd h
  · exact ha h
  · exact hb h
end RiemannZeta

-- Divisor sums and mean squares of the two parts of the Dirichlet series for ζ².
namespace PaperLib.RiemannZeta

def divCount (n : ℕ) : ℕ := (Nat.divisors n).card

@[simp] lemma divCount_zero : divCount 0 = 0 := by simp [divCount]

@[simp] lemma divCount_one : divCount 1 = 1 := by simp [divCount]

lemma divCount_eq_sigma_zero (n : ℕ) : divCount n = ArithmeticFunction.sigma 0 n := by
  rw [divCount, ArithmeticFunction.sigma_zero_apply]

lemma divCount_mul_le (a b : ℕ) : divCount (a * b) ≤ divCount a * divCount b := by
  by_cases ha : a = 0
  · subst ha; simp [divCount]
  by_cases hb : b = 0
  · subst hb; simp [divCount]
  have hsub : Nat.divisors (a * b) ⊆
      (Nat.divisors a ×ˢ Nat.divisors b).image (fun p : ℕ × ℕ ↦ p.1 * p.2) := by
    intro d hd
    have hd_dvd : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    have hd_ne : d ≠ 0 := by
      intro h0; subst h0; exact (Nat.mem_divisors.mp hd).2 (zero_dvd_iff.mp hd_dvd)
    set g : ℕ := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hd_ne)
    have hga : g ∣ a := Nat.gcd_dvd_right d a
    have hgd : g ∣ d := Nat.gcd_dvd_left d a
    have hdg_dvd : d / g ∣ b := by
      have hmul : d / g * g ∣ a / g * g * b := by
        rwa [Nat.div_mul_cancel hgd, Nat.div_mul_cancel hga]
      have h1 : d / g ∣ a / g * b := by
        rw [mul_comm (a / g) g, mul_assoc, mul_comm (d / g) g] at hmul
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul
      exact (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_left h1
    refine Finset.mem_image.mpr ⟨(g, d / g), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hga, ha⟩, Nat.mem_divisors.mpr ⟨hdg_dvd, hb⟩⟩, ?_⟩
    exact Nat.mul_div_cancel' hgd
  calc divCount (a * b)
      ≤ ((Nat.divisors a ×ˢ Nat.divisors b).image (fun p : ℕ × ℕ ↦ p.1 * p.2)).card :=
        card_le_card hsub
    _ ≤ (Nat.divisors a ×ˢ Nat.divisors b).card := Finset.card_image_le
    _ = divCount a * divCount b := Finset.card_product _ _

lemma harmonic_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
      have h1 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp [hk1_pos.ne']; ring
      linarith
    linarith

lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt n ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k) := by
      have hpos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hle : Real.sqrt k ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
      rw [div_le_iff₀ hpos]
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt k ^ 2 = 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
          Nat.cast_add, Nat.cast_one]; ring
      nlinarith [Real.sqrt_nonneg (k : ℝ)]
    linarith

private lemma sum_Icc_divisors_eq (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Nat.divisors n, g d (n / d) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), g a b := by
  rw [← sum_sigma (f := fun p : Σ _n : ℕ, ℕ ↦ g p.2 (p.1 / p.2)),
    ← sum_sigma (f := fun q : Σ _a : ℕ, ℕ ↦ g q.1 q.2)]
  refine sum_nbij' (fun p : Σ _n : ℕ, ℕ ↦ (⟨p.2, p.1 / p.2⟩ : Σ _a : ℕ, ℕ))
    (fun q : Σ _a : ℕ, ℕ ↦ (⟨q.1 * q.2, q.1⟩ : Σ _n : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    rcases Nat.mem_divisors.mp hd with ⟨hdn, _⟩
    have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hd_le : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdn
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le.trans hnN⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_div_right hnN⟩⟩
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨ha, hb⟩
    rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbN⟩
    have hmul_pos : 1 ≤ q.1 * q.2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hmul_le : q.1 * q.2 ≤ N :=
      (Nat.mul_le_mul_left q.1 hbN).trans (Nat.mul_div_le N q.1)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, Nat.ne_of_gt hmul_pos⟩⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hd⟩
    exact Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1) (heq_of_eq rfl)
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨ha, _⟩
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 (Finset.mem_Icc.mp ha).1))
  · intro _ _; rfl

lemma sum_divCount_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) / (n : ℝ) ≤ (1 + Real.log N) ^ 2 := by
  have heq : ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) / (n : ℝ) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) := by
    rw [← sum_Icc_divisors_eq]
    refine sum_congr rfl fun n _ ↦ ?_
    have hterm : ∀ d ∈ Nat.divisors n,
        ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / ((n / d : ℕ) : ℝ)) =
          (1 : ℝ) / (n : ℝ) := fun d hd ↦ by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      rw [← mul_div_mul_comm, mul_one, ← Nat.cast_mul, hmul]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, divCount, mul_one_div]
  rw [heq]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ))
      ≤ ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) :=
        sum_le_sum fun a _ ↦
          sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self N a))
            fun _ _ _ ↦ by positivity
    _ = (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ)) ^ 2 := by
        simp_rw [← mul_sum, ← sum_mul, sq]
    _ ≤ (1 + Real.log N) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) (harmonic_sum_le N hN) 2

lemma sum_divCount_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ≤ (N : ℝ) * (1 + Real.log N) := by
  have heq : ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) =
      ∑ a ∈ Finset.Icc 1 N, ∑ _b ∈ Finset.Icc 1 (N / a), (1 : ℝ) := by
    rw [← sum_Icc_divisors_eq]
    exact sum_congr rfl fun _ _ ↦ by simp [divCount]
  rw [heq]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ _b ∈ Finset.Icc 1 (N / a), (1 : ℝ)
      = ∑ a ∈ Finset.Icc 1 N, ((N / a : ℕ) : ℝ) := by simp
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (N : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
        refine sum_le_sum fun a ha ↦ ?_
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
        rw [mul_one_div, le_div_iff₀ ha_pos]
        exact_mod_cast (Nat.div_mul_le_self N a)
    _ = (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := (mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le N hN) (Nat.cast_nonneg N)

lemma sum_divCount_div_sqrt_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) / Real.sqrt n ≤
      2 * Real.sqrt N * (1 + Real.log N) := by
  have heq : ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) / Real.sqrt n =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((1 : ℝ) / Real.sqrt a) * ((1 : ℝ) / Real.sqrt b) := by
    rw [← sum_Icc_divisors_eq]
    refine sum_congr rfl fun n _ ↦ ?_
    have hterm : ∀ d ∈ Nat.divisors n,
        ((1 : ℝ) / Real.sqrt d) * ((1 : ℝ) / Real.sqrt ((n / d : ℕ) : ℝ)) =
          (1 : ℝ) / Real.sqrt n := fun d hd ↦ by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      rw [← mul_div_mul_comm, mul_one, ← Real.sqrt_mul (Nat.cast_nonneg d), ← Nat.cast_mul, hmul]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, divCount, mul_one_div]
  rw [heq]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((1 : ℝ) / Real.sqrt a) * ((1 : ℝ) / Real.sqrt b)
      = ∑ a ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt a) *
          ∑ b ∈ Finset.Icc 1 (N / a), (1 : ℝ) / Real.sqrt b :=
        sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
    _ ≤ ∑ a ∈ Finset.Icc 1 N, ((1 : ℝ) / Real.sqrt a) * (2 * Real.sqrt (N / a : ℕ)) :=
        sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le (N / a)) (by positivity)
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (2 * Real.sqrt N) * ((1 : ℝ) / (a : ℝ)) := by
        refine sum_le_sum fun a ha ↦ ?_
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
        have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ ha_pos]; exact_mod_cast (Nat.div_mul_le_self N a)
        have hsq : Real.sqrt (N / a : ℕ) ≤ Real.sqrt N / Real.sqrt a := by
          rw [← Real.sqrt_div (Nat.cast_nonneg N)]; exact Real.sqrt_le_sqrt hdiv
        calc ((1 : ℝ) / Real.sqrt a) * (2 * Real.sqrt (N / a : ℕ))
            ≤ ((1 : ℝ) / Real.sqrt a) * (2 * (Real.sqrt N / Real.sqrt a)) := by gcongr
          _ = (2 * Real.sqrt N) * ((1 : ℝ) / (Real.sqrt a * Real.sqrt a)) := by ring
          _ = (2 * Real.sqrt N) * ((1 : ℝ) / (a : ℝ)) := by rw [Real.mul_self_sqrt ha_pos.le]
    _ = 2 * Real.sqrt N * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := (mul_sum _ _ _).symm
    _ ≤ 2 * Real.sqrt N * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le N hN) (by positivity)

lemma sum_divCount_sq_mul_le (N : ℕ) {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf_mul : ∀ a b, 1 ≤ a → 1 ≤ b → f (a * b) = f a * f b) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 * f n ≤
      ∑ a ∈ Finset.Icc 1 N, ((divCount a : ℝ) * f a) *
        ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ) * f b := by
  have hstep1 : ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 * f n ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Nat.divisors n,
        ((divCount d : ℝ) * f d) * ((divCount (n / d) : ℝ) * f (n / d)) := by
    calc ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 * f n
        = ∑ n ∈ Finset.Icc 1 N, ∑ _d ∈ Nat.divisors n, (divCount n : ℝ) * f n :=
          sum_congr rfl fun n _ ↦ by
            rw [sum_const, nsmul_eq_mul, divCount, sq, mul_assoc]
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Nat.divisors n,
            ((divCount d : ℝ) * f d) * ((divCount (n / d) : ℝ) * f (n / d)) := by
          refine sum_le_sum fun n hn ↦ sum_le_sum fun d hd ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd1
          have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
          have hfn : f n = f d * f (n / d) := by
            rw [← hf_mul d (n / d) hd1 hq1, hmul]
          have hdc : (divCount n : ℝ) ≤ (divCount d : ℝ) * (divCount (n / d) : ℝ) := by
            have h := divCount_mul_le d (n / d)
            rw [hmul] at h; exact_mod_cast h
          rw [hfn]
          calc (divCount n : ℝ) * (f d * f (n / d))
              ≤ ((divCount d : ℝ) * (divCount (n / d) : ℝ)) * (f d * f (n / d)) :=
                mul_le_mul_of_nonneg_right hdc (mul_nonneg (hf_nn d) (hf_nn (n / d)))
            _ = ((divCount d : ℝ) * f d) * ((divCount (n / d) : ℝ) * f (n / d)) := by ring
  refine hstep1.trans_eq ?_
  rw [sum_Icc_divisors_eq N (fun a b ↦ ((divCount a : ℝ) * f a) * ((divCount b : ℝ) * f b))]
  exact sum_congr rfl fun a _ ↦ (mul_sum _ _ _).symm

lemma sum_divCount_sq_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 / (n : ℝ) ≤ (1 + Real.log N) ^ 4 := by
  have h1 := sum_divCount_sq_mul_le N (f := fun n ↦ (1 : ℝ) / (n : ℝ)) (fun _ ↦ by positivity)
    fun a b _ _ ↦ by rw [Nat.cast_mul]; field_simp
  simp_rw [mul_one_div] at h1
  refine h1.trans ?_
  calc ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ) *
        ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ) / (b : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ) *
          ∑ b ∈ Finset.Icc 1 N, (divCount b : ℝ) / (b : ℝ) :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.div_le_self N a)) fun _ _ _ ↦ by positivity)
          (by positivity)
    _ = (∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ)) ^ 2 := by rw [← sum_mul, sq]
    _ ≤ ((1 + Real.log N) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) (sum_divCount_div_le N hN) 2
    _ = (1 + Real.log N) ^ 4 := by ring

lemma sum_divCount_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 ≤ (N : ℝ) * (1 + Real.log N) ^ 3 := by
  have h1 := sum_divCount_sq_mul_le N (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    fun _ _ _ _ ↦ (mul_one 1).symm
  simp_rw [mul_one] at h1
  refine h1.trans ?_
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  calc ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) * ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) * ((N : ℝ) / (a : ℝ) * (1 + Real.log N)) := by
        refine sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hq1 : 1 ≤ N / a := Nat.div_pos (Finset.mem_Icc.mp ha).2 ha1
        have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr ha1)]; exact_mod_cast (Nat.div_mul_le_self N a)
        have hlg : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log N :=
          Real.log_le_log (Nat.cast_pos.mpr hq1) (Nat.cast_le.mpr (Nat.div_le_self N a))
        calc ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ)
            ≤ ((N / a : ℕ) : ℝ) * (1 + Real.log (N / a : ℕ)) := sum_divCount_le (N / a) hq1
          _ ≤ ((N : ℝ) / (a : ℝ)) * (1 + Real.log N) :=
              mul_le_mul hdiv (by linarith) (by positivity) (by positivity)
    _ = (N : ℝ) * (1 + Real.log N) * ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun a _ ↦ by ring
    _ ≤ (N : ℝ) * (1 + Real.log N) * (1 + Real.log N) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divCount_div_le N hN) (by positivity)
    _ = (N : ℝ) * (1 + Real.log N) ^ 3 := by ring

lemma sum_divCount_sq_div_sqrt_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 / Real.sqrt n ≤
      2 * Real.sqrt N * (1 + Real.log N) ^ 3 := by
  have h1 := sum_divCount_sq_mul_le N (f := fun n ↦ (1 : ℝ) / Real.sqrt n)
    (fun _ ↦ by positivity) fun a b _ _ ↦ by
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), div_mul_div_comm, one_mul]
  simp_rw [mul_one_div] at h1
  refine h1.trans ?_
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  calc ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / Real.sqrt a *
        ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ) / Real.sqrt b
      ≤ ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / Real.sqrt a *
          (2 * (Real.sqrt N / Real.sqrt a) * (1 + Real.log N)) := by
        refine sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hq1 : 1 ≤ N / a := Nat.div_pos (Finset.mem_Icc.mp ha).2 ha1
        have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr ha1)]; exact_mod_cast (Nat.div_mul_le_self N a)
        have hsq : Real.sqrt (N / a : ℕ) ≤ Real.sqrt N / Real.sqrt a := by
          rw [← Real.sqrt_div (Nat.cast_nonneg N)]; exact Real.sqrt_le_sqrt hdiv
        have hlg : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log N :=
          Real.log_le_log (Nat.cast_pos.mpr hq1) (Nat.cast_le.mpr (Nat.div_le_self N a))
        calc ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ) / Real.sqrt b
            ≤ 2 * Real.sqrt (N / a : ℕ) * (1 + Real.log (N / a : ℕ)) :=
              sum_divCount_div_sqrt_le (N / a) hq1
          _ ≤ 2 * (Real.sqrt N / Real.sqrt a) * (1 + Real.log N) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq zero_le_two) (by linarith)
                (by positivity) (by positivity)
    _ = 2 * Real.sqrt N * (1 + Real.log N) *
          ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ ↦ ?_
        calc (divCount a : ℝ) / Real.sqrt a *
              (2 * (Real.sqrt N / Real.sqrt a) * (1 + Real.log N))
            = 2 * Real.sqrt N * (1 + Real.log N) *
                ((divCount a : ℝ) / (Real.sqrt a * Real.sqrt a)) := by ring
          _ = 2 * Real.sqrt N * (1 + Real.log N) * ((divCount a : ℝ) / (a : ℝ)) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg a)]
    _ ≤ 2 * Real.sqrt N * (1 + Real.log N) * (1 + Real.log N) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divCount_div_le N hN) (by positivity)
    _ = 2 * Real.sqrt N * (1 + Real.log N) ^ 3 := by ring

noncomputable def headDiv (M : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, (divCount n : ℂ) * (n : ℂ) ^ (-z)

@[simp] lemma headDiv_zero (z : ℂ) : headDiv 0 z = 0 := by simp [headDiv]

noncomputable def tailDiv (M : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-z) else 0

lemma norm_nat_cpow_eq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

lemma differentiable_headDiv (M : ℕ) : Differentiable ℂ (headDiv M) := fun z ↦ by
  change DifferentiableAt ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 M, (divCount n : ℂ) * (n : ℂ) ^ (-w)) z
  refine DifferentiableAt.fun_sum fun n hn ↦ (differentiableAt_const _).mul ?_
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  exact differentiableAt_id.neg.const_cpow (Or.inl hn_ne)

lemma norm_headDiv_le_of_re_nonneg {M : ℕ} (hM : 1 ≤ M) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖headDiv M z‖ ≤ (M : ℝ) * (1 + Real.log M) := by
  dsimp only [headDiv]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc 1 M, ‖(divCount n : ℂ) * (n : ℂ) ^ (-z)‖
      ≤ ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) := sum_le_sum fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1, Complex.neg_re]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn1) (by linarith))
    _ ≤ (M : ℝ) * (1 + Real.log M) := sum_divCount_le M hM

private lemma summable_divCount_mul_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖(divCount n : ℂ) * (n : ℂ) ^ (-s)‖) ∧
      (riemannZeta s) ^ 2 = ∑' n : ℕ, (divCount n : ℂ) * (n : ℂ) ^ (-s) := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; linarith
  have h1s : Summable (fun n : ℕ ↦ ‖(n : ℂ) ^ (-s)‖) := by
    refine (Real.summable_nat_rpow_inv.mpr hs).congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      simp [Complex.zero_cpow (neg_ne_zero.mpr hs0), Real.zero_rpow (by linarith : s.re ≠ 0)]
    · rw [norm_nat_cpow_eq (Nat.pos_of_ne_zero hn), Complex.neg_re,
        Real.rpow_neg (Nat.cast_nonneg n)]
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖(p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s)‖) := by
    simp_rw [norm_mul]
    exact h1s.mul_of_nonneg h1s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s)) :=
    hprod_norm.of_norm
  have hfiber_zero : ∀ p : {p : ℕ × ℕ // p.1 * p.2 = 0},
      (p.1.1 : ℂ) ^ (-s) * (p.1.2 : ℂ) ^ (-s) = 0 := fun p ↦ by
    rcases mul_eq_zero.mp p.2 with h1 | h2
    · rw [h1, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0), zero_mul]
    · rw [h2, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0), mul_zero]
  have hfiber : ∀ n : ℕ, ∑' p : {p : ℕ × ℕ // p.1 * p.2 = n},
      (p.1.1 : ℂ) ^ (-s) * (p.1.2 : ℂ) ^ (-s) = (divCount n : ℂ) * (n : ℂ) ^ (-s) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; rw [divCount_zero, Nat.cast_zero, zero_mul]
      rw [tsum_congr hfiber_zero, tsum_zero]
    · set e : (Nat.divisors n) ≃ {p : ℕ × ℕ // p.1 * p.2 = n} :=
        { toFun := fun d ↦ ⟨(d.1, n / d.1), Nat.mul_div_cancel' (Nat.mem_divisors.mp d.2).1⟩
          invFun := fun p ↦ ⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2, p.2.symm⟩, hn⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun p ↦ Subtype.ext <| Prod.ext rfl <| by
            dsimp only
            have hp1 : 0 < p.1.1 := Nat.pos_of_ne_zero fun h0 ↦ hn (by rw [← p.2, h0, zero_mul])
            exact Nat.div_eq_of_eq_mul_right hp1 p.2.symm }
      rw [← Equiv.tsum_eq e, tsum_fintype]
      have hterm : ∀ d : Nat.divisors n,
          ((e d).1.1 : ℂ) ^ (-s) * ((e d).1.2 : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := fun d ↦ by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          ← Complex.ofReal_mul, ← Nat.cast_mul, show (e d).1.1 * (e d).1.2 = n from (e d).2,
          Complex.ofReal_natCast]
      simp_rw [hterm, sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, divCount]
  have hfiber_norm : ∀ n : ℕ, ∑' p : {p : ℕ × ℕ // p.1 * p.2 = n},
      ‖(p.1.1 : ℂ) ^ (-s) * (p.1.2 : ℂ) ^ (-s)‖ = ‖(divCount n : ℂ) * (n : ℂ) ^ (-s)‖ := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; rw [divCount_zero, Nat.cast_zero, zero_mul, norm_zero]
      rw [tsum_congr fun p ↦ by rw [hfiber_zero p, norm_zero], tsum_zero]
    · set e : (Nat.divisors n) ≃ {p : ℕ × ℕ // p.1 * p.2 = n} :=
        { toFun := fun d ↦ ⟨(d.1, n / d.1), Nat.mul_div_cancel' (Nat.mem_divisors.mp d.2).1⟩
          invFun := fun p ↦ ⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2, p.2.symm⟩, hn⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun p ↦ Subtype.ext <| Prod.ext rfl <| by
            dsimp only
            have hp1 : 0 < p.1.1 := Nat.pos_of_ne_zero fun h0 ↦ hn (by rw [← p.2, h0, zero_mul])
            exact Nat.div_eq_of_eq_mul_right hp1 p.2.symm }
      rw [← Equiv.tsum_eq e, tsum_fintype]
      have hterm : ∀ d : Nat.divisors n,
          ‖((e d).1.1 : ℂ) ^ (-s) * ((e d).1.2 : ℂ) ^ (-s)‖ = ‖(n : ℂ) ^ (-s)‖ := fun d ↦ by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          ← Complex.ofReal_mul, ← Nat.cast_mul, show (e d).1.1 * (e d).1.2 = n from (e d).2,
          Complex.ofReal_natCast]
      simp_rw [hterm, sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        norm_mul, Complex.norm_natCast, divCount]
  set eF := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 * p.2)
  refine ⟨?_, ?_⟩
  · have hsig_norm := (eF.hasSum_iff.mpr hprod_norm.hasSum).sigma fun n ↦
      (hprod_norm.comp_injective Subtype.val_injective).hasSum
    exact hsig_norm.summable.congr hfiber_norm
  · rw [sq, zeta_eq_tsum_one_div_nat_cpow hs]
    have hrew : (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ s) = fun n : ℕ ↦ (n : ℂ) ^ (-s) :=
      funext fun n ↦ by rw [one_div, Complex.cpow_neg]
    have hsig := (eF.hasSum_iff.mpr hprod.hasSum).sigma fun n ↦
      (hprod.comp_injective Subtype.val_injective).hasSum
    rw [hrew, Summable.tsum_mul_tsum h1s.of_norm h1s.of_norm hprod, ← hsig.tsum_eq]
    exact tsum_congr hfiber

lemma summable_divCount_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ (divCount n : ℝ) / (n : ℝ) ^ σ) := by
  have hsn : Summable (fun n : ℕ ↦ ‖(divCount n : ℂ) * (n : ℂ) ^ (-(σ : ℂ))‖) :=
    (summable_divCount_mul_cpow (s := (σ : ℂ)) (by simpa using hσ)).1
  refine hsn.congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [divCount_zero]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1, Complex.neg_re,
      Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

lemma riemannZeta_sq_eq_headDiv_add_tailDiv (M : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s) ^ 2 = headDiv M s + tailDiv M s := by
  obtain ⟨hsn, hsq⟩ := summable_divCount_mul_cpow hs
  rw [hsq]
  have hsum : Summable (fun n : ℕ ↦ (divCount n : ℂ) * (n : ℂ) ^ (-s)) := hsn.of_norm
  rw [← hsum.sum_add_tsum_compl (s := Finset.Icc 1 M)]
  congr 1
  dsimp only [tailDiv]
  rw [tsum_subtype (Finset.Icc 1 M : Set ℕ)ᶜ (fun n : ℕ ↦ (divCount n : ℂ) * (n : ℂ) ^ (-s))]
  refine tsum_congr fun n ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp [divCount_zero]
  · have hiff : (n ∈ ((Finset.Icc 1 M : Set ℕ)ᶜ)) ↔ M < n := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]; omega
    simp only [Set.indicator, hiff]

lemma norm_tailDiv_le (M : ℕ) {σ : ℝ} (hσ : 1 < σ) {z : ℂ} (hz : σ ≤ z.re) :
    ‖tailDiv M z‖ ≤ ∑' n : ℕ, (divCount n : ℝ) / (n : ℝ) ^ σ := by
  have hsn : Summable (fun n : ℕ ↦ (divCount n : ℝ) / (n : ℝ) ^ σ) :=
    summable_divCount_div_rpow hσ
  have hdom : ∀ n : ℕ,
      ‖if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-z) else 0‖ ≤
        (divCount n : ℝ) / (n : ℝ) ^ σ := fun n ↦ by
    split_ifs with hMn
    · have hn1 : 1 ≤ n := by omega
      rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1, Complex.neg_re,
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith))
        (Nat.cast_nonneg _)
    · rw [norm_zero]; positivity
  have hsum_t : Summable (fun n : ℕ ↦
      ‖if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-z) else 0‖) :=
    hsn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  exact (norm_tsum_le_tsum_norm hsum_t).trans (hsum_t.tsum_le_tsum hdom hsn)

private lemma integral_norm_dirichletSum_sq_le_of_nonneg (N : ℕ) (a : ℕ → ℂ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  by_cases hT1 : 1 ≤ T
  · exact _root_.RiemannZeta.integral_norm_dirichletSum_sq_le N a hT1
  have hT_lt : T < 1 := lt_of_not_ge hT1
  set S : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hpt : ∀ t : ℝ, ‖S t‖ ^ 2 ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := fun t ↦ by
    have hnorm : ‖S t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ :=
      (norm_sum_le _ _).trans <| sum_le_sum fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have h1 : ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
          rw [norm_nat_cpow_eq hn1]
          simp [Real.rpow_zero]
        rw [norm_mul, h1, mul_one]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs := sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N) (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖a n‖)
    simp only [one_mul, one_pow, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hcs
    rw [show N + 1 - 1 = N by omega] at hcs
    exact hsq.trans hcs
  have hS_cont : Continuous S := continuous_finsetSum _ fun n hn ↦ by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    exact continuous_const.mul ((Continuous.const_cpow (by fun_prop) (Or.inl hn_ne)))
  have hInt : IntervalIntegrable (fun t : ℝ ↦ ‖S t‖ ^ 2) volume (-T) T :=
    ((hS_cont.norm.pow 2).intervalIntegrable (-T) T)
  have hconst := intervalIntegral.integral_mono_on (by linarith) hInt
    (intervalIntegrable_const (μ := volume) (a := -T) (b := T)
      (c := (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2))
    fun t _ ↦ hpt t
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
  refine hconst.trans ?_
  have hcoef : (T - -T) * (N : ℝ) ≤ 10 * (T + (N : ℝ)) := by
    have h1 : T - -T = 2 * T := by ring
    rw [h1]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  calc (T - -T) * ((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
      = ((T - -T) * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    _ ≤ 10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef hsum_nn

lemma integral_norm_headDiv_sq_le (M : ℕ) (σ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖headDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      10 * ((b - a) / 2 + (M : ℝ)) *
        ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * σ) := by
  set v : ℝ := (a + b) / 2
  set T : ℝ := (b - a) / 2
  have hT : 0 ≤ T := by dsimp only [T]; linarith
  have ha_eq : a - v = -T := by dsimp only [v, T]; ring
  have hb_eq : b - v = T := by dsimp only [v, T]; ring
  have hshift :
      ∫ t in a..b, ‖headDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
        ∫ u in (-T)..T, ‖headDiv M ((σ : ℂ) + ((u + v : ℝ) : ℂ) * I)‖ ^ 2 := by
    have h := intervalIntegral.integral_comp_add_right
      (f := fun t : ℝ ↦ ‖headDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) v (a := -T) (b := T)
    simpa [T, v, show -T + v = a by dsimp only [T, v]; ring,
      show T + v = b by dsimp only [T, v]; ring] using h.symm
  rw [hshift]
  set c : ℕ → ℂ := fun n ↦ (divCount n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I))
  have hpoint : ∀ u : ℝ, ‖headDiv M ((σ : ℂ) + ((u + v : ℝ) : ℂ) * I)‖ ^ 2 =
      ‖∑ n ∈ Finset.Icc 1 M, c n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 := fun u ↦ by
    congr 2; dsimp only [headDiv]; refine sum_congr rfl fun n hn ↦ ?_
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    dsimp only [c]; rw [mul_assoc, ← Complex.cpow_add _ _ hn_ne]; congr 2; push_cast; ring
  simp_rw [hpoint]
  refine (integral_norm_dirichletSum_sq_le_of_nonneg M c hT).trans_eq ?_
  congr 1; refine sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  dsimp only [c]
  rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1,
    show (-((σ : ℂ) + (v : ℂ) * I)).re = -σ by simp, mul_pow,
    ← Real.rpow_natCast ((n : ℝ) ^ (-σ)), ← Real.rpow_mul hn_pos.le,
    show -σ * (2 : ℕ) = -(2 * σ) by push_cast; ring, Real.rpow_neg hn_pos.le, div_eq_mul_inv]

private lemma six_mul_antidiag_succ_sum (k : ℕ) :
    6 * ∑ i ∈ Finset.range (k + 1), (i + 1) * (k + 1 - i) = (k + 1) * (k + 2) * (k + 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, show k + 1 + 1 - (k + 1) = 1 by omega, mul_one]
    have hsplit : ∑ i ∈ Finset.range (k + 1), (i + 1) * (k + 1 + 1 - i) =
        ∑ i ∈ Finset.range (k + 1), ((i + 1) * (k + 1 - i) + (i + 1)) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show k + 1 + 1 - i = (k + 1 - i) + 1 by omega, mul_add, mul_one]
    have htri : 2 * ∑ i ∈ Finset.range (k + 1), (i + 1) = (k + 1) * (k + 2) := by
      clear ih hsplit
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [sum_range_succ, mul_add, ihm]
        ring
    rw [hsplit, sum_add_distrib]
    linarith

private lemma tsum_cube_mul_geometric_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 3) * θ ^ k) ∧
      ∑' k : ℕ, ((k + 1 : ℝ) ^ 3) * θ ^ k ≤ 6 / (1 - θ) ^ 4 := by
  have h0 : Summable (fun k : ℕ ↦ θ ^ k) := summable_geometric_of_lt_one hθ0 hθ1
  have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 1) * θ ^ k) := by
    refine summable_pow_mul_geometric_of_norm_lt_one 1 ?_
    rwa [Real.norm_of_nonneg hθ0]
  have h2 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2) * θ ^ k) := by
    refine summable_pow_mul_geometric_of_norm_lt_one 2 ?_
    rwa [Real.norm_of_nonneg hθ0]
  have h3 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 3) * θ ^ k) := by
    refine summable_pow_mul_geometric_of_norm_lt_one 3 ?_
    rwa [Real.norm_of_nonneg hθ0]
  have hsum_k3 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 3) * θ ^ k) :=
    (((h3.add (h2.mul_left 3)).add (h1.mul_left 3)).add h0).congr fun k ↦ by ring
  refine ⟨hsum_k3, ?_⟩
  have hsum_lin : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * θ ^ n) :=
    (h1.add h0).congr fun n ↦ by ring
  have hlin_val : ∑' n : ℕ, (n + 1 : ℝ) * θ ^ n = 1 / (1 - θ) ^ 2 := by
    have hmul := Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal h0 h0
      (h0.mul_of_nonneg h0 (fun _ ↦ by positivity) (fun _ ↦ by positivity))
    rw [tsum_geometric_of_lt_one hθ0 hθ1] at hmul
    have hdiag : ∀ n : ℕ,
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, θ ^ p.1 * θ ^ p.2) = (n + 1 : ℝ) * θ ^ n := fun n ↦ by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ θ ^ a * θ ^ b)]
      have hterm : ∀ i ∈ Finset.range (n + 1), θ ^ i * θ ^ (n - i) = θ ^ n := fun i hi ↦ by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
    simp_rw [hdiag] at hmul
    rw [← hmul, one_div, ← mul_inv, ← sq]
  have hS_val : ∑' k : ℕ,
      (∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k =
        1 / (1 - θ) ^ 4 := by
    have hmul := Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsum_lin hsum_lin
      (hsum_lin.mul_of_nonneg hsum_lin (fun _ ↦ by positivity) (fun _ ↦ by positivity))
    rw [hlin_val] at hmul
    have hdiag : ∀ k : ℕ,
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((p.1 + 1 : ℝ) * θ ^ p.1) * ((p.2 + 1 : ℝ) * θ ^ p.2)) =
          (∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k :=
      fun k ↦ by
      rw [sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ ((a + 1 : ℝ) * θ ^ a) * ((b + 1 : ℝ) * θ ^ b))]
      refine sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Nat.cast_add_one (k - i), show k - i + 1 = k + 1 - i by omega]
      calc ((i : ℝ) + 1) * θ ^ i * (((k + 1 - i : ℕ) : ℝ) * θ ^ (k - i))
          = ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ) * (θ ^ i * θ ^ (k - i)) := by ring
        _ = ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ) * θ ^ k := by
            rw [← pow_add, Nat.add_sub_of_le hi_le]
    simp_rw [hdiag] at hmul
    rw [← hmul]
    field_simp [sub_ne_zero.mpr hθ1.ne']
  have hsum_S : Summable (fun k : ℕ ↦
      (∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k) := by
    refine (hsum_k3.mul_left 27).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hnat : ∑ i ∈ Finset.range (k + 1), (i + 1) * (k + 1 - i) ≤ 27 * (k + 1) ^ 3 := by
      have h6 := six_mul_antidiag_succ_sum k
      have hbd : (k + 1) * (k + 2) * (k + 3) ≤ 27 * (k + 1) ^ 3 := by
        calc (k + 1) * (k + 2) * (k + 3)
            ≤ (3 * (k + 1)) * (3 * (k + 1)) * (3 * (k + 1)) := by gcongr <;> omega
          _ = 27 * (k + 1) ^ 3 := by ring
      omega
    have hreal : ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ) ≤
        27 * (k + 1 : ℝ) ^ 3 := by
      exact_mod_cast hnat
    calc (∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k
        ≤ (27 * (k + 1 : ℝ) ^ 3) * θ ^ k :=
          mul_le_mul_of_nonneg_right hreal (pow_nonneg hθ0 k)
      _ = 27 * (((k + 1 : ℝ) ^ 3) * θ ^ k) := by ring
  have hle : ∀ k : ℕ, ((k + 1 : ℝ) ^ 3) * θ ^ k ≤
      6 * ((∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k) :=
    fun k ↦ by
    have hnat : (k + 1) ^ 3 ≤ 6 * ∑ i ∈ Finset.range (k + 1), (i + 1) * (k + 1 - i) := by
      rw [six_mul_antidiag_succ_sum]
      calc (k + 1) ^ 3 = (k + 1) * (k + 1) * (k + 1) := by ring
        _ ≤ (k + 1) * (k + 2) * (k + 3) := by gcongr <;> omega
    have hreal : (k + 1 : ℝ) ^ 3 ≤
        6 * ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc ((k + 1 : ℝ) ^ 3) * θ ^ k
        ≤ (6 * ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k :=
          mul_le_mul_of_nonneg_right hreal (pow_nonneg hθ0 k)
      _ = 6 * ((∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) * θ ^ k) := by
          ring
  calc ∑' k : ℕ, ((k + 1 : ℝ) ^ 3) * θ ^ k
      ≤ ∑' k : ℕ, 6 * ((∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((k + 1 - i : ℕ) : ℝ)) *
          θ ^ k) :=
        hsum_k3.tsum_le_tsum hle (hsum_S.mul_left 6)
    _ = 6 * (1 / (1 - θ) ^ 4) := by rw [tsum_mul_left, hS_val]
    _ = 6 / (1 - θ) ^ 4 := by ring

lemma integral_norm_tailDiv_sq_le {M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 1 < σ)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖tailDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      (2240 / (1 - (2 : ℝ) ^ (-(σ - 1))) ^ 5) * ((b - a) / 2 + (M : ℝ)) *
        (1 + Real.log M) ^ 3 / (M : ℝ) ^ (2 * σ - 1) := by
  set v : ℝ := (a + b) / 2
  set T : ℝ := (b - a) / 2
  have hT : 0 ≤ T := by dsimp only [T]; linarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  set θ : ℝ := (2 : ℝ) ^ (-(σ - 1))
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have h1θ_le1 : 1 - θ ≤ 1 := by linarith
  obtain ⟨hsum_k3, hk3_le⟩ := tsum_cube_mul_geometric_le hθ_pos.le hθ_lt1
  have hsum_g0 : Summable (fun k : ℕ ↦ θ ^ k) := summable_geometric_of_lt_one hθ_pos.le hθ_lt1
  have hθ_inv : θ⁻¹ = (2 : ℝ) ^ (σ - 1) := by
    dsimp only [θ]; rw [← Real.rpow_neg (by norm_num), neg_neg]
  set f : ℝ → ℂ := fun t ↦ tailDiv M ((σ : ℂ) + (t : ℂ) * I)
  set D : ℕ → ℝ → ℂ := fun k t ↦
    ∑ n ∈ Finset.Ioc (2 ^ k * M) (2 ^ (k + 1) * M),
      (divCount n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))
  have hf_cont : Continuous f := by
    have heq : f = fun t : ℝ ↦
        (riemannZeta ((σ : ℂ) + (t : ℂ) * I)) ^ 2 -
          headDiv M ((σ : ℂ) + (t : ℂ) * I) := funext fun t ↦ by
      dsimp only [f]
      have hre : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
      linear_combination -(riemannZeta_sq_eq_headDiv_add_tailDiv M hre)
    rw [heq]
    have hζc : Continuous (fun t : ℝ ↦ riemannZeta ((σ : ℂ) + (t : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I)
          (differentiableAt_riemannZeta hne1).continuousAt (by fun_prop)
    have hhc : Continuous (fun t : ℝ ↦ headDiv M ((σ : ℂ) + (t : ℂ) * I)) :=
      (differentiable_headDiv M).continuous.comp (by fun_prop)
    exact (hζc.pow 2).sub hhc
  have hD_cont : ∀ k : ℕ, Continuous (D k) := fun k ↦ by
    have hdiff : Differentiable ℂ (fun z : ℂ ↦
        ∑ n ∈ Finset.Ioc (2 ^ k * M) (2 ^ (k + 1) * M), (divCount n : ℂ) * (n : ℂ) ^ (-z)) :=
      fun z ↦ DifferentiableAt.fun_sum fun n hn ↦ (differentiableAt_const _).mul <|
        differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by
          have := (Finset.mem_Ioc.mp hn).1; omega)))
    exact hdiff.continuous.comp (by fun_prop)
  have hDk_int : ∀ k : ℕ,
      ∫ t in a..b, ‖D k t‖ ^ 2 ≤
        20 * (T + 2 * ((2 ^ k * M : ℕ) : ℝ)) *
          (1 + Real.log (2 ^ (k + 1) * M : ℕ)) ^ 3 /
            ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1) := fun k ↦ by
    set Nk : ℕ := 2 ^ k * M
    have hNk1 : 1 ≤ Nk := Nat.mul_pos (pow_pos (by norm_num) k) hM
    have hNk_pos : (0 : ℝ) < Nk := Nat.cast_pos.mpr hNk1
    have h2Nk : 2 ^ (k + 1) * M = 2 * Nk := by dsimp only [Nk]; ring
    have hshift :
        ∫ t in a..b, ‖D k t‖ ^ 2 =
          ∫ u in (-T)..T, ‖D k (u + v)‖ ^ 2 := by
      have h := intervalIntegral.integral_comp_add_right
        (f := fun t : ℝ ↦ ‖D k t‖ ^ 2) v (a := -T) (b := T)
      simpa [T, v, show -T + v = a by dsimp only [T, v]; ring,
        show T + v = b by dsimp only [T, v]; ring] using h.symm
    rw [hshift]
    set ak : ℕ → ℂ := fun n ↦
      if n ∈ Finset.Ioc Nk (2 * Nk) then
        (divCount n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I))
      else 0
    have hsub_Ioc : Finset.Ioc Nk (2 * Nk) ⊆ Finset.Icc 1 (2 * Nk) := fun n hn ↦ by
      have := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have hDeq : ∀ u : ℝ, ‖D k (u + v)‖ ^ 2 =
        ‖∑ n ∈ Finset.Icc 1 (2 * Nk), ak n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 := fun u ↦ by
      congr 2; dsimp only [D]; rw [h2Nk]
      rw [← sum_subset hsub_Ioc
        (fun n _ hn ↦ by simp only [ak, hn, ↓reduceIte, zero_mul])]
      refine sum_congr rfl fun n hn ↦ ?_
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
      simp only [ak, hn, ↓reduceIte]
      rw [mul_assoc, ← Complex.cpow_add _ _ hn_ne]; congr 2; push_cast; ring
    simp_rw [hDeq]
    have hmv := integral_norm_dirichletSum_sq_le_of_nonneg (2 * Nk) ak hT
    have hsum_ak : ∑ n ∈ Finset.Icc 1 (2 * Nk), ‖ak n‖ ^ 2 ≤
        2 * (1 + Real.log (2 * Nk : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ - 1) := by
      rw [← sum_subset hsub_Ioc
        (fun n _ hn ↦ by simp only [ak, hn, ↓reduceIte, norm_zero, sq, mul_zero])]
      calc ∑ n ∈ Finset.Ioc Nk (2 * Nk), ‖ak n‖ ^ 2
          = ∑ n ∈ Finset.Ioc Nk (2 * Nk), (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * σ) := by
            refine sum_congr rfl fun n hn ↦ ?_
            have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
            simp only [ak, hn, ↓reduceIte, norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1,
              mul_pow]
            rw [show (-((σ : ℂ) + (v : ℂ) * I)).re = -σ by simp,
              ← Real.rpow_natCast ((n : ℝ) ^ (-σ)), ← Real.rpow_mul hn_pos.le,
              show -σ * (2 : ℕ) = -(2 * σ) by push_cast; ring,
              Real.rpow_neg hn_pos.le, div_eq_mul_inv]
        _ ≤ ∑ n ∈ Finset.Ioc Nk (2 * Nk), (divCount n : ℝ) ^ 2 / (Nk : ℝ) ^ (2 * σ) :=
            sum_le_sum fun n hn ↦ div_le_div_of_nonneg_left (sq_nonneg _)
              (by positivity)
              (Real.rpow_le_rpow hNk_pos.le
                (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1.le) (by linarith))
        _ ≤ ∑ n ∈ Finset.Icc 1 (2 * Nk), (divCount n : ℝ) ^ 2 / (Nk : ℝ) ^ (2 * σ) :=
            sum_le_sum_of_subset_of_nonneg hsub_Ioc fun _ _ _ ↦ by positivity
        _ = (∑ n ∈ Finset.Icc 1 (2 * Nk), (divCount n : ℝ) ^ 2) / (Nk : ℝ) ^ (2 * σ) :=
            (sum_div _ _ _).symm
        _ ≤ ((2 * Nk : ℕ) : ℝ) * (1 + Real.log (2 * Nk : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ) :=
            div_le_div_of_nonneg_right (sum_divCount_sq_le (2 * Nk) (by omega)) (by positivity)
        _ = 2 * (1 + Real.log (2 * Nk : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ - 1) := by
            have hpow : (Nk : ℝ) ^ (2 * σ) = (Nk : ℝ) * (Nk : ℝ) ^ (2 * σ - 1) := by
              conv_lhs => rw [show (2 * σ : ℝ) = 1 + (2 * σ - 1) by ring]
              rw [Real.rpow_add hNk_pos, Real.rpow_one]
            rw [Nat.cast_mul, Nat.cast_ofNat, hpow]
            field_simp [hNk_pos.ne']
    calc ∫ u in (-T)..T, ‖∑ n ∈ Finset.Icc 1 (2 * Nk), ak n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2
        ≤ 10 * (T + ((2 * Nk : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 (2 * Nk), ‖ak n‖ ^ 2 := hmv
      _ ≤ 10 * (T + ((2 * Nk : ℕ) : ℝ)) *
            (2 * (1 + Real.log (2 * Nk : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ - 1)) :=
          mul_le_mul_of_nonneg_left hsum_ak (by positivity)
      _ = 20 * (T + 2 * (Nk : ℝ)) *
            (1 + Real.log (2 ^ (k + 1) * M : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ - 1) := by
          rw [h2Nk, Nat.cast_mul, Nat.cast_ofNat]; ring
  have htail_bound : ∀ t : ℝ, Summable (fun k : ℕ ↦ θ⁻¹ ^ k * ‖D k t‖ ^ 2) ∧
      ‖f t‖ ^ 2 ≤ (1 - θ)⁻¹ * ∑' k : ℕ, θ⁻¹ ^ k * ‖D k t‖ ^ 2 := fun t ↦ by
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs : 1 < s.re := by simpa [s] using hσ
    have hsn := (summable_divCount_mul_cpow hs).1
    have htail_sum : Summable (fun n : ℕ ↦
        if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-s) else 0) :=
      (hsn.of_norm).indicator {n : ℕ | M < n} |>.congr fun _ ↦ by
        simp only [Set.indicator, Set.mem_ofPred_eq]
    have hpart_tend : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, D k t) atTop (𝓝 (f t)) := by
      have hsum_K : ∀ K : ℕ, ∑ k ∈ Finset.range K, D k t =
          ∑ n ∈ Finset.Ioc M (2 ^ K * M), (divCount n : ℂ) * (n : ℂ) ^ (-s) := fun K ↦ by
        induction K with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ, ih]; dsimp only [D]
          have hdisj : Disjoint (Finset.Ioc M (2 ^ k * M))
              (Finset.Ioc (2 ^ k * M) (2 ^ (k + 1) * M)) :=
            Finset.disjoint_left.mpr fun n h1 h2 ↦ by
              have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
          have hunion : Finset.Ioc M (2 ^ k * M) ∪ Finset.Ioc (2 ^ k * M) (2 ^ (k + 1) * M) =
              Finset.Ioc M (2 ^ (k + 1) * M) := by
            ext n; simp only [Finset.mem_union, Finset.mem_Ioc]
            have hle1 : M ≤ 2 ^ k * M := Nat.le_mul_of_pos_left M (by positivity)
            have hle2 : 2 ^ k * M ≤ 2 ^ (k + 1) * M :=
              Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
            omega
          rw [← sum_union hdisj, hunion]
      simp_rw [hsum_K]
      have hsub_tend : Tendsto (fun K : ℕ ↦ 2 ^ K * M + 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ by
          have h1 : K < 2 ^ K := Nat.lt_two_pow_self
          have h2 : 2 ^ K ≤ 2 ^ K * M := Nat.le_mul_of_pos_right _ hM
          omega⟩
      refine (htail_sum.hasSum.tendsto_sum_nat.comp hsub_tend).congr fun K ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]; omega
    have hsum_rhs : Summable (fun k : ℕ ↦ θ⁻¹ ^ k * ‖D k t‖ ^ 2) := by
      have hbd_k : ∀ k : ℕ, ‖D k t‖ ≤
          ((2 ^ (k + 1) * M : ℕ) : ℝ) * (1 + Real.log (2 ^ (k + 1) * M : ℕ)) /
            ((2 ^ k * M : ℕ) : ℝ) ^ σ := fun k ↦ by
        set Nk : ℕ := 2 ^ k * M
        have hNk1 : 1 ≤ Nk := Nat.mul_pos (pow_pos (by norm_num) k) hM
        have hNk_pos : (0 : ℝ) < Nk := Nat.cast_pos.mpr hNk1
        have h2Nk : 2 ^ (k + 1) * M = 2 * Nk := by dsimp only [Nk]; ring
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ Finset.Ioc Nk (2 ^ (k + 1) * M),
              ‖(divCount n : ℂ) * (n : ℂ) ^ (-s)‖
            ≤ ∑ n ∈ Finset.Ioc Nk (2 * Nk), (divCount n : ℝ) / (Nk : ℝ) ^ σ := by
              rw [h2Nk]
              refine sum_le_sum fun n hn ↦ ?_
              have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
              rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1,
                show (-s).re = -σ by simp [s], Real.rpow_neg (Nat.cast_nonneg n),
                ← div_eq_mul_inv]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                (Real.rpow_le_rpow hNk_pos.le (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1.le)
                  (by linarith))
          _ ≤ ∑ n ∈ Finset.Icc 1 (2 * Nk), (divCount n : ℝ) / (Nk : ℝ) ^ σ :=
              sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
                have := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩)
                fun _ _ _ ↦ by positivity
          _ = (∑ n ∈ Finset.Icc 1 (2 * Nk), (divCount n : ℝ)) / (Nk : ℝ) ^ σ :=
              (sum_div _ _ _).symm
          _ ≤ ((2 * Nk : ℕ) : ℝ) * (1 + Real.log (2 * Nk : ℕ)) / (Nk : ℝ) ^ σ :=
              div_le_div_of_nonneg_right (sum_divCount_le (2 * Nk) (by omega)) (by positivity)
          _ = _ := by rw [h2Nk]
      have hgeom : Summable (fun k : ℕ ↦ (4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2) * θ ^ k) := by
        have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2) * θ ^ k) := by
          refine summable_pow_mul_geometric_of_norm_lt_one 2 ?_
          rwa [Real.norm_of_nonneg hθ_pos.le]
        have h2 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 1) * θ ^ k) := by
          refine summable_pow_mul_geometric_of_norm_lt_one 1 ?_
          rwa [Real.norm_of_nonneg hθ_pos.le]
        exact (((h1.mul_left 4).add (h2.mul_left (8 * (2 + Real.log M)))).add
          (hsum_g0.mul_left (4 * (2 + Real.log M) ^ 2))).congr fun k ↦ by ring
      refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      have hNk_pos : (0 : ℝ) < (2 ^ k * M : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos (by positivity) hM)
      have hlg : 1 + Real.log (2 ^ (k + 1) * M : ℕ) ≤ 1 + Real.log M + (k + 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.log_mul (by positivity) hMpos.ne', Real.log_pow, Nat.cast_add, Nat.cast_one]
        have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hbd1 : ‖D k t‖ ≤ 2 * (1 + Real.log M + (k + 1 : ℝ)) /
          ((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1) := by
        have h2eq : ((2 ^ (k + 1) * M : ℕ) : ℝ) = 2 * ((2 ^ k * M : ℕ) : ℝ) := by
          push_cast; ring
        have hpow_s : ((2 ^ k * M : ℕ) : ℝ) ^ σ =
            ((2 ^ k * M : ℕ) : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1) := by
          conv_lhs => rw [show σ = 1 + (σ - 1) by ring]
          rw [Real.rpow_add hNk_pos, Real.rpow_one]
        calc ‖D k t‖
            ≤ ((2 ^ (k + 1) * M : ℕ) : ℝ) * (1 + Real.log (2 ^ (k + 1) * M : ℕ)) /
                ((2 ^ k * M : ℕ) : ℝ) ^ σ := hbd_k k
          _ ≤ ((2 ^ (k + 1) * M : ℕ) : ℝ) * (1 + Real.log M + (k + 1 : ℝ)) /
                ((2 ^ k * M : ℕ) : ℝ) ^ σ :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg _)) (by positivity)
          _ = 2 * (1 + Real.log M + (k + 1 : ℝ)) / ((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1) := by
              rw [h2eq, hpow_s]
              field_simp [hNk_pos.ne', (Real.rpow_pos_of_pos hNk_pos (σ - 1)).ne']
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hbd1 2
      have hden_ge : ((2 : ℝ) ^ (σ - 1)) ^ (2 * k) ≤
          (((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1)) ^ 2 := by
        have hpow_eq : (((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1)) ^ 2 =
            ((2 : ℝ) ^ (σ - 1)) ^ (2 * k) * ((M : ℝ) ^ (σ - 1)) ^ 2 := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
            Real.mul_rpow (by positivity) (by positivity), mul_pow,
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show (k : ℝ) * (σ - 1) * (2 : ℕ) = (σ - 1) * ((2 * k : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [hpow_eq]
        have hM1_rpow : 1 ≤ ((M : ℝ) ^ (σ - 1)) ^ 2 :=
          one_le_pow₀ (Real.one_le_rpow (Nat.one_le_cast.mpr hM) (by linarith))
        exact le_mul_of_one_le_right (by positivity) hM1_rpow
      have hsq_D : ‖D k t‖ ^ 2 ≤
          4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 / ((2 : ℝ) ^ (σ - 1)) ^ (2 * k) := by
        rw [div_pow, mul_pow] at hsq1
        refine (hsq1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          hden_ge)).trans_eq (by ring)
      calc θ⁻¹ ^ k * ‖D k t‖ ^ 2
          ≤ θ⁻¹ ^ k * (4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 / ((2 : ℝ) ^ (σ - 1)) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left hsq_D (by positivity)
        _ = 4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 * θ ^ k := by
            have h2s_ne : ((2 : ℝ) ^ (σ - 1)) ^ k ≠ 0 := by positivity
            rw [hθ_inv]
            calc ((2 : ℝ) ^ (σ - 1)) ^ k *
                  (4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 / ((2 : ℝ) ^ (σ - 1)) ^ (2 * k))
                = ((2 : ℝ) ^ (σ - 1)) ^ k * (4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2) /
                    (((2 : ℝ) ^ (σ - 1)) ^ k * ((2 : ℝ) ^ (σ - 1)) ^ k) := by
                  rw [mul_div_assoc', ← pow_add, show k + k = 2 * k by ring]
              _ = 4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 * (((2 : ℝ) ^ (σ - 1))⁻¹) ^ k := by
                  rw [inv_pow]; field_simp [h2s_ne]
              _ = 4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 * θ ^ k := by
                  dsimp only [θ]; rw [← Real.rpow_neg (by norm_num)]
    have hK_le : ∀ K : ℕ, ‖∑ k ∈ Finset.range K, D k t‖ ^ 2 ≤
        (1 - θ)⁻¹ * ∑' k : ℕ, θ⁻¹ ^ k * ‖D k t‖ ^ 2 := fun K ↦ by
      have hcs := sum_mul_sq_le_sq_mul_sq (Finset.range K)
        (fun k ↦ (θ ^ k) ^ (1 / 2 : ℝ))
        (fun k ↦ (θ⁻¹ ^ k) ^ (1 / 2 : ℝ) * ‖D k t‖)
      have hprod1 : ∀ k : ℕ,
          (θ ^ k) ^ (1 / 2 : ℝ) * ((θ⁻¹ ^ k) ^ (1 / 2 : ℝ) * ‖D k t‖) = ‖D k t‖ := fun k ↦ by
        rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), ← mul_pow,
          mul_inv_cancel₀ hθ_pos.ne', one_pow, Real.one_rpow, one_mul]
      have hsq1 : ∀ k : ℕ, ((θ ^ k) ^ (1 / 2 : ℝ)) ^ 2 = θ ^ k := fun k ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hsq2 : ∀ k : ℕ, ((θ⁻¹ ^ k) ^ (1 / 2 : ℝ) * ‖D k t‖) ^ 2 = θ⁻¹ ^ k * ‖D k t‖ ^ 2 :=
        fun k ↦ by rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      simp_rw [hprod1, hsq1, hsq2] at hcs
      have hgeomθ : ∑ k ∈ Finset.range K, θ ^ k ≤ (1 - θ)⁻¹ := by
        have h := hsum_g0.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity
        rwa [tsum_geometric_of_lt_one hθ_pos.le hθ_lt1] at h
      have htail2 : ∑ k ∈ Finset.range K, θ⁻¹ ^ k * ‖D k t‖ ^ 2 ≤
          ∑' k : ℕ, θ⁻¹ ^ k * ‖D k t‖ ^ 2 :=
        hsum_rhs.sum_le_tsum _ fun _ _ ↦ by positivity
      calc ‖∑ k ∈ Finset.range K, D k t‖ ^ 2
          ≤ (∑ k ∈ Finset.range K, ‖D k t‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (∑ k ∈ Finset.range K, θ ^ k) *
              (∑ k ∈ Finset.range K, θ⁻¹ ^ k * ‖D k t‖ ^ 2) := hcs
        _ ≤ (1 - θ)⁻¹ * ∑' k : ℕ, θ⁻¹ ^ k * ‖D k t‖ ^ 2 :=
            mul_le_mul hgeomθ htail2 (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    exact ⟨hsum_rhs, le_of_tendsto ((hpart_tend.norm).pow 2) (Eventually.of_forall hK_le)⟩
  set A_coeff : ℝ := 320 * (T + (M : ℝ)) / (M : ℝ) ^ (2 * σ - 1)
  have hA_nn : 0 ≤ A_coeff := by positivity
  have hsum_dom : Summable (fun k : ℕ ↦
      A_coeff * ((1 + Real.log M) ^ 3 * θ ^ k + ((k + 1 : ℝ) ^ 3) * θ ^ k)) :=
    ((hsum_g0.mul_left ((1 + Real.log M) ^ 3)).add hsum_k3).mul_left A_coeff
  have hterm_int_le : ∀ k : ℕ,
      ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ ≤
        A_coeff * ((1 + Real.log M) ^ 3 * θ ^ k + ((k + 1 : ℝ) ^ 3) * θ ^ k) := fun k ↦ by
    have hnn : ∀ t : ℝ, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ = θ⁻¹ ^ k * ‖D k t‖ ^ 2 :=
      fun _ ↦ Real.norm_of_nonneg (by positivity)
    simp_rw [hnn, integral_const_mul, ← intervalIntegral.integral_of_le hab]
    have hlg3 : (1 + Real.log (2 ^ (k + 1) * M : ℕ)) ^ 3 ≤
        8 * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3) := by
      have hlg : 1 + Real.log (2 ^ (k + 1) * M : ℕ) ≤ (1 + Real.log M) + (k + 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.log_mul (by positivity) hMpos.ne', Real.log_pow, Nat.cast_add, Nat.cast_one]
        have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have ha : 0 ≤ 1 + Real.log M := by linarith
      have hb : 0 ≤ (k + 1 : ℝ) := by positivity
      have hcub : ((1 + Real.log M) + (k + 1 : ℝ)) ^ 3 ≤
          8 * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3) := by
        nlinarith [mul_nonneg (sq_nonneg ((1 + Real.log M) - (k + 1 : ℝ))) (add_nonneg ha hb),
          pow_nonneg ha 3, pow_nonneg hb 3]
      exact (pow_le_pow_left₀ (by positivity) hlg 3).trans hcub
    have hT_bd : T + 2 * ((2 ^ k * M : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k * (T + (M : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hratio : θ⁻¹ ^ k * (2 * (2 : ℝ) ^ k) / ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1) =
        2 * θ ^ k / (M : ℝ) ^ (2 * σ - 1) := by
      have hpow_Nk : ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1) =
          (2 : ℝ) ^ ((k : ℝ) * (2 * σ - 1)) * (M : ℝ) ^ (2 * σ - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.mul_rpow (by positivity) hMpos.le,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)]
      have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      have hθinv_k : θ⁻¹ ^ k = (2 : ℝ) ^ ((k : ℝ) * (σ - 1)) := by
        rw [hθ_inv, ← Real.rpow_natCast ((2 : ℝ) ^ (σ - 1)) k,
          ← Real.rpow_mul (by norm_num), mul_comm]
      have hθ_k : θ ^ k = (2 : ℝ) ^ (-((k : ℝ) * (σ - 1))) := by
        dsimp only [θ]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(σ - 1))) k, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hpow_Nk, h2k, hθinv_k, hθ_k]
      have hcombine : (2 : ℝ) ^ ((k : ℝ) * (σ - 1)) * (2 : ℝ) ^ (k : ℝ) /
          (2 : ℝ) ^ ((k : ℝ) * (2 * σ - 1)) = (2 : ℝ) ^ (-((k : ℝ) * (σ - 1))) := by
        rw [← Real.rpow_add (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      calc (2 : ℝ) ^ ((k : ℝ) * (σ - 1)) * (2 * (2 : ℝ) ^ (k : ℝ)) /
            ((2 : ℝ) ^ ((k : ℝ) * (2 * σ - 1)) * (M : ℝ) ^ (2 * σ - 1))
          = 2 * ((2 : ℝ) ^ ((k : ℝ) * (σ - 1)) * (2 : ℝ) ^ (k : ℝ) /
              (2 : ℝ) ^ ((k : ℝ) * (2 * σ - 1))) / (M : ℝ) ^ (2 * σ - 1) := by ring
        _ = 2 * (2 : ℝ) ^ (-((k : ℝ) * (σ - 1))) / (M : ℝ) ^ (2 * σ - 1) := by rw [hcombine]
    calc θ⁻¹ ^ k * ∫ t in a..b, ‖D k t‖ ^ 2
        ≤ θ⁻¹ ^ k * (20 * (T + 2 * ((2 ^ k * M : ℕ) : ℝ)) *
            (1 + Real.log (2 ^ (k + 1) * M : ℕ)) ^ 3 /
              ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1)) :=
          mul_le_mul_of_nonneg_left (hDk_int k) (by positivity)
      _ ≤ θ⁻¹ ^ k * (20 * (2 * (2 : ℝ) ^ k * (T + (M : ℝ))) *
            (8 * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3)) /
              ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1)) := by gcongr
      _ = (θ⁻¹ ^ k * (2 * (2 : ℝ) ^ k) / ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1)) *
            (160 * (T + (M : ℝ)) * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3)) := by ring
      _ = (2 * θ ^ k / (M : ℝ) ^ (2 * σ - 1)) *
            (160 * (T + (M : ℝ)) * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3)) := by rw [hratio]
      _ = A_coeff * ((1 + Real.log M) ^ 3 * θ ^ k + ((k + 1 : ℝ) ^ 3) * θ ^ k) := by
          dsimp only [A_coeff]; ring
  have hsum_int_D : Summable (fun k : ℕ ↦
      ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖) :=
    hsum_dom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hterm_int_le
  have hD_intOn : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦ θ⁻¹ ^ k * ‖D k t‖ ^ 2)
      (Set.Ioc a b) := fun k ↦
    ((continuous_const.mul ((continuous_pow 2).comp (hD_cont k).norm)).continuousOn.integrableOn_Icc
      ).mono_set Set.Ioc_subset_Icc_self
  have hf_intOn : IntegrableOn (fun t : ℝ ↦ ‖f t‖ ^ 2) (Set.Ioc a b) :=
    (((continuous_pow 2).comp hf_cont.norm).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have h1le : (1 : ℝ) ≤ (1 + Real.log M) ^ 3 := one_le_pow₀ (by linarith)
  have hstep_lint : ∫ t in Set.Ioc a b, ‖f t‖ ^ 2 ≤
      (1 - θ)⁻¹ * ∑' k : ℕ, ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ := by
    have hsum3 : Summable
        (fun k : ℕ ↦ (1 - θ)⁻¹ * ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖) :=
      hsum_int_D.mul_left (1 - θ)⁻¹
    rw [← tsum_mul_left, ← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦
      mul_nonneg (inv_nonneg.mpr h1θ_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal hf_intOn (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (inv_nonneg.mpr h1θ_pos.le)
        (integral_nonneg fun _ ↦ norm_nonneg _)) hsum3]
    have hlhs_le : ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (‖f t‖ ^ 2) ≤
        ∫⁻ t in Set.Ioc a b, ∑' k : ℕ,
          ENNReal.ofReal ((1 - θ)⁻¹ * (θ⁻¹ ^ k * ‖D k t‖ ^ 2)) := by
      refine lintegral_mono fun t ↦ ?_
      have hterm_nn : ∀ k : ℕ, 0 ≤ (1 - θ)⁻¹ * (θ⁻¹ ^ k * ‖D k t‖ ^ 2) := fun _ ↦ by positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn ((htail_bound t).1.mul_left _), tsum_mul_left]
      exact ENNReal.ofReal_le_ofReal (htail_bound t).2
    refine hlhs_le.trans_eq ?_
    have hmeas_k : ∀ k : ℕ, AEMeasurable
        (fun t : ℝ ↦ ENNReal.ofReal ((1 - θ)⁻¹ * (θ⁻¹ ^ k * ‖D k t‖ ^ 2)))
        (volume.restrict (Set.Ioc a b)) := fun k ↦
      (ENNReal.continuous_ofReal.comp
        (continuous_const.mul
          (continuous_const.mul ((hD_cont k).norm.pow 2)))).measurable.aemeasurable
    rw [lintegral_tsum hmeas_k]
    refine tsum_congr fun k ↦ ?_
    have heq_k : ∀ t : ℝ, (1 - θ)⁻¹ * (θ⁻¹ ^ k * ‖D k t‖ ^ 2) =
        (1 - θ)⁻¹ * ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ := fun _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
    simp_rw [heq_k]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hD_intOn k).norm.const_mul (1 - θ)⁻¹)
      (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr h1θ_pos.le) (norm_nonneg _)),
      integral_const_mul]
  rw [intervalIntegral.integral_of_le hab]
  have h1θ_pow : (1 - θ) ^ 4 ≤ (1 - θ) := by
    calc (1 - θ) ^ 4 = (1 - θ) * (1 - θ) ^ 3 := by ring
      _ ≤ (1 - θ) * 1 ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1θ_pos.le h1θ_le1 3) h1θ_pos.le
      _ = 1 - θ := by ring
  calc ∫ t in Set.Ioc a b, ‖f t‖ ^ 2
      ≤ (1 - θ)⁻¹ * ∑' k : ℕ, ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ := hstep_lint
    _ ≤ (1 - θ)⁻¹ * ∑' k : ℕ,
          A_coeff * ((1 + Real.log M) ^ 3 * θ ^ k + ((k + 1 : ℝ) ^ 3) * θ ^ k) :=
        mul_le_mul_of_nonneg_left (hsum_int_D.tsum_le_tsum hterm_int_le hsum_dom)
          (inv_nonneg.mpr h1θ_pos.le)
    _ = (1 - θ)⁻¹ * (A_coeff * ((1 + Real.log M) ^ 3 / (1 - θ) +
          ∑' k : ℕ, ((k + 1 : ℝ) ^ 3) * θ ^ k)) := by
        rw [tsum_mul_left, Summable.tsum_add (hsum_g0.mul_left _) hsum_k3, tsum_mul_left,
          tsum_geometric_of_lt_one hθ_pos.le hθ_lt1, div_eq_mul_inv]
    _ ≤ (1 - θ)⁻¹ * (A_coeff * ((1 + Real.log M) ^ 3 / (1 - θ) + 6 / (1 - θ) ^ 4)) := by
        gcongr
    _ ≤ (1 - θ)⁻¹ * (A_coeff * (7 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4)) := by
        have hterm1 : (1 + Real.log M) ^ 3 / (1 - θ) ≤ (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos h1θ_pos 4) h1θ_pow
        have hterm2 : 6 / (1 - θ) ^ 4 ≤ 6 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hcomb : (1 + Real.log M) ^ 3 / (1 - θ) + 6 / (1 - θ) ^ 4 ≤
            7 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 := by
          calc (1 + Real.log M) ^ 3 / (1 - θ) + 6 / (1 - θ) ^ 4
              ≤ (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 + 6 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 :=
                add_le_add hterm1 hterm2
            _ = 7 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 := by ring
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hA_nn)
          (inv_nonneg.mpr h1θ_pos.le)
    _ = (2240 / (1 - θ) ^ 5) * (T + (M : ℝ)) * (1 + Real.log M) ^ 3 / (M : ℝ) ^ (2 * σ - 1) := by
        dsimp only [A_coeff]
        rw [show (1 - θ) ^ 5 = (1 - θ) * (1 - θ) ^ 4 by ring]
        field_simp [h1θ_pos.ne', (Real.rpow_pos_of_pos hMpos (2 * σ - 1)).ne']
        ring

noncomputable def chiFactor (z : ℂ) : ℂ :=
  (2 : ℂ) * (2 * (π : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) *
    Complex.cos ((π : ℂ) * (1 - z) / 2)

lemma differentiableOn_chiFactor :
    DifferentiableOn ℂ chiFactor {z : ℂ | z.re < 1} := fun z hz ↦ by
  have hz' : z.re < 1 := hz
  have h1z_pos : 0 < (1 - z).re := by simp [hz']
  have h2pi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w) z :=
    (differentiableAt_const 1).sub differentiableAt_id
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (2 * (π : ℂ)) ^ (-(1 - w))) z :=
    hsub.neg.const_cpow (Or.inl h2pi)
  have hG : DifferentiableAt ℂ Complex.Gamma (1 - z) :=
    Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (1 - w)) z :=
    DifferentiableAt.comp (f := fun w : ℂ ↦ 1 - w) (g := Complex.Gamma) z hG hsub
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.cos ((π : ℂ) * (1 - w) / 2)) z :=
    Complex.differentiable_cos.differentiableAt.comp z
      (((differentiableAt_const _).mul hsub).div_const 2)
  exact (((differentiableAt_const 2).mul h1).mul h2 |>.mul h3).differentiableWithinAt

lemma riemannZeta_eq_chiFactor_mul {z : ℂ} (hz : z.re < 1) (hz0 : z ≠ 0) :
    riemannZeta z = chiFactor z * riemannZeta (1 - z) := by
  have h1z_pos : 0 < (1 - z).re := by simp [hz]
  have hnot_neg : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne1 : 1 - z ≠ 1 := fun h ↦ hz0 (by linear_combination -h)
  have hfe := riemannZeta_one_sub hnot_neg hne1
  rw [show 1 - (1 - z) = z by ring] at hfe
  exact hfe

lemma exists_norm_chiFactor_le_on_strip {a b : ℝ} (hb : b ≤ 3 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖chiFactor z‖ ≤ C * (1 + |z.im|) ^ (1 / 2 - z.re) := by
  obtain ⟨c₂, hc₂, hst⟩ :=
    _root_.RiemannZeta.exists_norm_Gamma_le_on_strip (B := max (1 / 4) (1 - a)) (le_max_left _ _)
  refine ⟨2 * c₂, by positivity, fun z hz_lo hz_hi ↦ ?_⟩
  set w : ℂ := 1 - z
  have hw_lo : (1 / 4 : ℝ) ≤ w.re := by simp [w]; linarith
  have hw_hi : w.re ≤ max (1 / 4) (1 - a) := by
    simp only [w, Complex.sub_re, Complex.one_re]
    exact le_trans (by linarith) (le_max_right _ _)
  have hw_im : |w.im| = |z.im| := by simp [w]
  have hGamma := hst w hw_lo hw_hi
  rw [hw_im, show w.re - 1 / 2 = 1 / 2 - z.re by simp [w]; ring] at hGamma
  have h2pi : ‖(2 * (π : ℂ)) ^ (-w)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  have hcos : ‖Complex.cos ((π : ℂ) * w / 2)‖ ≤ Real.exp (π * |z.im| / 2) := by
    rw [Complex.cos]
    have him1 : ((π : ℂ) * w / 2 * I).re = -(π * w.im / 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have him2 : (-((π : ℂ) * w / 2) * I).re = π * w.im / 2 := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    rw [norm_div, Complex.norm_ofNat]
    have h1 := norm_add_le (Complex.exp ((π : ℂ) * w / 2 * I))
      (Complex.exp (-((π : ℂ) * w / 2) * I))
    rw [Complex.norm_exp, Complex.norm_exp, him1, him2] at h1
    have he1 : Real.exp (-(π * w.im / 2)) ≤ Real.exp (π * |z.im| / 2) :=
      Real.exp_le_exp.mpr (by rw [← hw_im]; nlinarith [neg_abs_le w.im, Real.pi_pos])
    have he2 : Real.exp (π * w.im / 2) ≤ Real.exp (π * |z.im| / 2) :=
      Real.exp_le_exp.mpr (by rw [← hw_im]; nlinarith [le_abs_self w.im, Real.pi_pos])
    linarith
  dsimp only [chiFactor]
  change ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w *
    Complex.cos ((π : ℂ) * w / 2)‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ * ‖Complex.cos ((π : ℂ) * w / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |z.im|) ^ (1 / 2 - z.re) * Real.exp (-π * |z.im| / 2)) *
          Real.exp (π * |z.im| / 2) := by gcongr
    _ = 2 * c₂ * (1 + |z.im|) ^ (1 / 2 - z.re) *
          (Real.exp (-π * |z.im| / 2) * Real.exp (π * |z.im| / 2)) := by ring
    _ = 2 * c₂ * (1 + |z.im|) ^ (1 / 2 - z.re) := by
          rw [← Real.exp_add, show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring,
            Real.exp_zero, mul_one]

lemma exists_norm_chiFactor_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ C * (1 + |z.im|) ^ (1 / 2 - z.re) :=
  exists_norm_chiFactor_le_on_strip (a := -(1 / 2)) (b := 3 / 4) le_rfl
end PaperLib.RiemannZeta

namespace RiemannZeta
open PaperLib.RiemannZeta

lemma integrable_rpow_mul_exp_neg_sq (B : ℝ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ B * Real.exp (-(y ^ 2))) := by
  set k : ℕ := ⌈B⌉₊
  have hdom : ∀ y : ℝ, (1 + |y|) ^ B * Real.exp (-(y ^ 2)) ≤
      (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 2) * y ^ 2) := fun y ↦ by
    have h1 : (1 + |y|) ^ B ≤ (1 + |y|) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (Nat.le_ceil B)
    have h2 : (1 + |y|) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (Real.pow_div_factorial_le_exp (1 + |y|) (by positivity) k)).trans_eq (mul_comm _ _)
    have hq : 1 + |y| + -(y ^ 2) ≤ 2 + -(1 / 2) * y ^ 2 := by
      have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith [sq_nonneg (|y| - 1)]
    calc (1 + |y|) ^ B * Real.exp (-(y ^ 2))
        ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) * Real.exp (-(y ^ 2)) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = (k.factorial : ℝ) * Real.exp (1 + |y| + -(y ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ (k.factorial : ℝ) * Real.exp (2 + -(1 / 2) * y ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
      _ = (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 2) * y ^ 2) := by
          rw [Real.exp_add, mul_assoc]
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    ((k.factorial : ℝ) * Real.exp 2)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ (by fun_prop))
    exact Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (by linarith [abs_nonneg y])
  · rw [Real.norm_of_nonneg (by positivity)]; exact hdom y

-- Contour shift for the approximate functional equation.
private lemma vertical_shift_simple_pole {H : ℂ → ℂ} {a b C B : ℝ}
    (ha : a < 0) (hb : 0 < b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hdiff : DifferentiableOn ℂ H {w : ℂ | a - 1 / 8 < w.re ∧ w.re < b + 1 / 8})
    (hbound : ∀ x y : ℝ, a ≤ x → x ≤ b → 1 ≤ |y| →
      ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ B * Real.exp (-(y ^ 2))) :
    (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I)) =
      H 0 := by
  set F : ℂ → ℂ := fun w ↦ H w / w
  set U0 : Set ℂ := {w : ℂ | a - 1 / 8 < w.re ∧ w.re < b + 1 / 8}
  have hU0_open : IsOpen U0 :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have h0U0 : (0 : ℂ) ∈ U0 := by simp [U0]; constructor <;> linarith
  set R : ℂ → ℂ := fun w ↦ if w = 0 then dslope H 0 0 else F w - H 0 * w⁻¹
  have hR_diff : DifferentiableOn ℂ R U0 := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0
      have hd := ((Complex.differentiableOn_dslope (hU0_open.mem_nhds h0U0)).mpr
        hdiff).differentiableAt (hU0_open.mem_nhds h0U0)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hU0_open.mem_nhds h0U0] with z _
      by_cases hz0 : z = 0
      · subst hz0; simp [R]
      · dsimp only [R, F]; simp only [hz0, ↓reduceIte]
        rw [dslope_of_ne _ hz0, slope_def_field, sub_zero]; field_simp [hz0]
    · have hopen : IsOpen (U0 ∩ ({0}ᶜ : Set ℂ)) :=
        hU0_open.inter isClosed_singleton.isOpen_compl
      have hmem : w ∈ U0 ∩ ({0}ᶜ : Set ℂ) := ⟨hw, hw0⟩
      have hHd : DifferentiableAt ℂ H w := (hdiff w hw).differentiableAt (hU0_open.mem_nhds hw)
      have hFd : DifferentiableAt ℂ F w := hHd.div differentiableAt_id hw0
      have hPd : DifferentiableAt ℂ (fun z : ℂ ↦ H 0 * z⁻¹) w :=
        (differentiableAt_const _).mul (differentiableAt_id.inv hw0)
      refine ((hFd.sub hPd).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hopen.mem_nhds hmem] with z hz
      have hz0 : z ≠ 0 := hz.2
      dsimp only [R]; simp only [hz0, ↓reduceIte]; rfl
  have hrect_U : ∀ U : ℝ, 1 ≤ U → rectInt F a b (-U) U = 2 * (π : ℂ) * I * H 0 := fun U hU ↦ by
    have hsub : Set.Icc a b ×ℂ Set.Icc (-U) U ⊆ U0 := fun z hz ↦ by
      rcases Complex.mem_reProdIm.mp hz with ⟨hre, _⟩
      exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have hcongr : rectInt F a b (-U) U =
        rectInt (fun z ↦ R z + H 0 * (z - 0)⁻¹) a b (-U) U := by
      refine rectInt_congr (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun y _ ↦ ?_) (fun y _ ↦ ?_)
      · have hne : (x : ℂ) + ((-U : ℝ) : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith
        dsimp only [R]; simp only [hne, ↓reduceIte, sub_zero]; ring
      · have hne : (x : ℂ) + (U : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith
        dsimp only [R]; simp only [hne, ↓reduceIte, sub_zero]; ring
      · have hne : (b : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        dsimp only [R]; simp only [hne, ↓reduceIte, sub_zero]; ring
      · have hne : (a : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        dsimp only [R]; simp only [hne, ↓reduceIte, sub_zero]; ring
    have hc_inv : ContinuousOn (fun z : ℂ ↦ H 0 * (z - 0)⁻¹)
        (Set.uIcc a b ×ℂ {-U, U} ∪ {a, b} ×ℂ Set.uIcc (-U) U) :=
      continuousOn_const.mul (continuousOn_rectEdges_inv_sub (p := (0 : ℂ)) (a := a) (b := b)
        (c := -U) (d := U) (by simp [ha.ne']) (by simp [hb.ne])
        (by intro h; simp at h; linarith) (by intro h; simp at h; linarith))
    have hR_cont : ContinuousOn R (Set.uIcc a b ×ℂ {-U, U} ∪ {a, b} ×ℂ Set.uIcc (-U) U) := by
      refine (hR_diff.continuousOn).mono fun z hz ↦ ?_
      rw [Set.uIcc_of_le (by linarith : a ≤ b), Set.uIcc_of_le (by linarith : -U ≤ U)] at hz
      rcases hz with h | h
      · have hre := (Complex.mem_reProdIm.mp h).1; exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
      · have hre := (Complex.mem_reProdIm.mp h).1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre
        rcases hre with h1 | h1 <;> exact ⟨by linarith, by linarith⟩
    rw [hcongr, rectInt_add_continuous hR_cont hc_inv,
      rectInt_eq_zero_of_diff (by linarith) (by linarith) (hR_diff.mono hsub), zero_add,
      rectInt_const_mul, rectInt_inv_sub (by simp [ha]) (by simp [hb])
        (by simp; linarith) (by simp; linarith)]
    ring
  have hF_bd : ∀ x y : ℝ, a ≤ x → x ≤ b → 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * ((1 + |y|) ^ B * Real.exp (-(y ^ 2))) :=
    fun x y hxa hxb hy ↦ by
      dsimp only [F]; rw [norm_div]
      have hden : 1 ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
        have := Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at this
        linarith
      calc ‖H ((x : ℂ) + (y : ℂ) * I)‖ / ‖(x : ℂ) + (y : ℂ) * I‖
          ≤ ‖H ((x : ℂ) + (y : ℂ) * I)‖ := div_le_self (norm_nonneg _) hden
        _ ≤ C * (1 + |y|) ^ B * Real.exp (-(y ^ 2)) := hbound x y hxa hxb hy
        _ = C * ((1 + |y|) ^ B * Real.exp (-(y ^ 2))) := by ring
  have hF_vert : ∀ x : ℝ, a ≤ x → x ≤ b → x ≠ 0 →
      Integrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) := fun x hxa hxb hx0 ↦ by
    have hcont : Continuous (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hmem : (x : ℂ) + (y : ℂ) * I ∈ U0 := by
          simp only [U0, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
          exact ⟨by linarith, by linarith⟩
        have hne : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦
          hx0 (by simpa using congrArg Complex.re h)
        have hHc : ContinuousAt (fun v : ℝ ↦ H ((x : ℂ) + (v : ℂ) * I)) y :=
          ContinuousAt.comp (g := H) (f := fun v : ℝ ↦ (x : ℂ) + (v : ℂ) * I)
            ((hdiff _ hmem).differentiableAt (hU0_open.mem_nhds hmem)).continuousAt (by fun_prop)
        exact hHc.div (by fun_prop) hne
    obtain ⟨Mc, hMc⟩ :=
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
    set Cdom : ℝ := max C (Mc * Real.exp 1)
    refine ((integrable_rpow_mul_exp_neg_sq B).const_mul Cdom).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : 1 ≤ |y|
    · exact (hF_bd x y hxa hxb hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hy
      have hym : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy.le
      have hbd := hMc y hym
      have h1p : (1 : ℝ) ≤ (1 + |y|) ^ B := Real.one_le_rpow (by linarith [abs_nonneg y]) hB
      have hexp1 : Real.exp (-1) ≤ Real.exp (-(y ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [hym.1]) hym.2])
      have hMc_nn : 0 ≤ Mc := (norm_nonneg _).trans hbd
      calc ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ Mc := hbd
        _ = Mc * Real.exp 1 * (1 * Real.exp (-1)) := by
            rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cdom * ((1 + |y|) ^ B * Real.exp (-(y ^ 2))) :=
            mul_le_mul (le_max_right _ _)
              (mul_le_mul h1p hexp1 (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
  have hint_b := hF_vert b (by linarith) le_rfl hb.ne'
  have hint_a := hF_vert a le_rfl (by linarith) ha.ne
  have hhoriz : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + ((σ * U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun σ hσ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set k : ℕ := ⌈B⌉₊
    set Ch : ℝ := (b - a) * C * (k.factorial : ℝ) * Real.exp 2
    have htail : Tendsto (fun U : ℝ ↦ Ch * Real.exp (-(U ^ 2 / 2))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun U : ℝ ↦ Real.exp (-(U ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)))
      simpa using hlim.const_mul Ch
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hσU : |σ * U| = U := by rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := C * ((1 + U) ^ B * Real.exp (-(U ^ 2)))) fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith : a ≤ b)] at hx
        have h := hF_bd x (σ * U) hx.1.le hx.2 (by rw [hσU]; exact hU)
        have hsq : (σ * U) ^ 2 = U ^ 2 := by rw [← sq_abs (σ * U), hσU]
        simpa only [hσU, hsq] using h
    have hpow : (1 + U) ^ B * Real.exp (-(U ^ 2)) ≤
        (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2)) := by
      have h1 : (1 + U) ^ B ≤ (1 + U) ^ k := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
      have h2 : (1 + U) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + U) :=
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
          (Real.pow_div_factorial_le_exp (1 + U) (by linarith) k)).trans_eq (mul_comm _ _)
      calc (1 + U) ^ B * Real.exp (-(U ^ 2))
          ≤ (k.factorial : ℝ) * Real.exp (1 + U) * Real.exp (-(U ^ 2)) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = (k.factorial : ℝ) * Real.exp (1 + U + -(U ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ (k.factorial : ℝ) * Real.exp (2 + -(U ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (by nlinarith [sq_nonneg (U - 1)])) (by positivity)
        _ = (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2)) := by
            rw [Real.exp_add, mul_assoc]
    refine hbd.trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ b - a)]
    calc C * ((1 + U) ^ B * Real.exp (-(U ^ 2))) * (b - a)
        = (b - a) * C * ((1 + U) ^ B * Real.exp (-(U ^ 2))) := by ring
      _ ≤ (b - a) * C * ((k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (by linarith) hC)
      _ = Ch * Real.exp (-(U ^ 2 / 2)) := by dsimp only [Ch]; ring
  have hlim : Tendsto (fun U : ℝ ↦ rectInt F a b (-U) U) atTop
      (𝓝 (I * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)))) := by
    have hbot : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by simpa [neg_one_mul] using hhoriz (-1) (by norm_num)
    have htop : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + (U : ℂ) * I))
        atTop (𝓝 0) := by simpa [one_mul] using hhoriz 1 (by norm_num)
    have hright :=
      (intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id).const_mul I
    have hleft :=
      (intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id).const_mul I
    simpa only [rectInt_def, Complex.ofReal_neg, sub_zero, zero_add, id_eq] using
      ((hbot.sub htop).add hright).sub hleft
  have hEq := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with _ hU
    exact (hrect_U _ hU).symm)) hlim
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply mul_left_cancel₀ h2piI
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set Ab : ℂ := ∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)
  set Aa : ℂ := ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)
  change 2 * (π : ℂ) * I * ((1 / (2 * (π : ℂ))) * Ab - (1 / (2 * (π : ℂ))) * Aa) =
    2 * (π : ℂ) * I * H 0
  calc 2 * (π : ℂ) * I * ((1 / (2 * (π : ℂ))) * Ab - (1 / (2 * (π : ℂ))) * Aa)
      = I * Ab - I * Aa := by field_simp [hpi]
    _ = 2 * (π : ℂ) * I * H 0 := hEq.symm

private noncomputable def zetaPoleFactor (z : ℂ) : ℂ :=
  (((z - 1) * completedRiemannZeta₀ z - (z - 1) / z + 1) / Complex.Gammaℝ z) ^ 2

private lemma zetaPoleFactor_one : zetaPoleFactor 1 = 1 := by
  simp [zetaPoleFactor, Complex.Gammaℝ_one]

private lemma differentiableOn_zetaPoleFactor :
    DifferentiableOn ℂ zetaPoleFactor {z : ℂ | 0 < z.re} := fun z hz ↦ by
  have hz' : 0 < z.re := hz
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz'; linarith
  have hE : DifferentiableAt ℂ
      (fun w : ℂ ↦ (w - 1) * completedRiemannZeta₀ w - (w - 1) / w + 1) z :=
    (((differentiableAt_id.sub_const 1).mul differentiable_completedZeta₀.differentiableAt).sub
      ((differentiableAt_id.sub_const 1).div differentiableAt_id hz0)).add
      (differentiableAt_const 1)
  have hGR : DifferentiableAt ℂ Complex.Gammaℝ z := by
    have hG : DifferentiableAt ℂ Complex.Gamma (z / 2) :=
      Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcp : DifferentiableAt ℂ (fun w : ℂ ↦ (π : ℂ) ^ (-w / 2)) z :=
      (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)
    have hGc : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) z :=
      hG.comp z (differentiableAt_id.div_const 2)
    exact (hcp.mul hGc).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ Complex.Gammaℝ_def w)
  exact ((hE.div hGR (Complex.Gammaℝ_ne_zero_of_re_pos hz')).pow 2).differentiableWithinAt

private lemma zetaPoleFactor_eq_mul_sq {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    (riemannZeta z) ^ 2 = zetaPoleFactor z / (z - 1) ^ 2 := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; linarith
  have hE : (z - 1) * completedRiemannZeta₀ z - (z - 1) / z + 1 =
      (z - 1) * completedRiemannZeta z := by
    rw [completedRiemannZeta_eq]
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    field_simp [hz0, h1z]; ring
  dsimp only [zetaPoleFactor]
  rw [riemannZeta_def_of_ne_zero hz0, hE]
  field_simp [sub_ne_zero.mpr hz1, Complex.Gammaℝ_ne_zero_of_re_pos hz]

private lemma zeta_sq_main_shift {Cs Bs : ℝ} (hCs : 0 < Cs) (hBs : 0 ≤ Bs)
    (hζ_strip : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ Cs * (1 + |s.im|) ^ Bs)
    {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : 2 ≤ |t|) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let F : ℂ → ℂ := fun w ↦
      (riemannZeta (s + w)) ^ 2 * (M : ℂ) ^ w * Complex.exp (w ^ 2) / w
    Integrable (fun y : ℝ ↦ F ((1 : ℂ) + (y : ℂ) * I)) ∧
    Integrable (fun y : ℝ ↦ F ((-1 : ℂ) + (y : ℂ) * I)) ∧
    ∃ R : ℂ,
      ‖R‖ ≤ Real.exp (1 / 4) * (‖deriv zetaPoleFactor 1‖ + 4) *
        Real.sqrt M * (1 + Real.log M + |t|) * Real.exp (-(t ^ 2)) ∧
      (riemannZeta s) ^ 2 + R =
        (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)) := by
  intro s F
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set Cg : ℝ := ‖deriv zetaPoleFactor 1‖
  set p : ℂ := 1 - s
  have hp_re : p.re = 1 / 2 := by simp [p, s]; norm_num
  have hp_im : p.im = -t := by simp [p, s]
  have hp_ne : p ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hp_re; norm_num at hp_re
  have hp_norm_ge : 2 ≤ ‖p‖ := by
    have := Complex.abs_im_le_norm p; rw [hp_im, abs_neg] at this; linarith
  set q : ℂ → ℂ := fun w ↦ (M : ℂ) ^ w * Complex.exp (w ^ 2) / w
  set h : ℂ → ℂ := fun w ↦ zetaPoleFactor (s + w) * q w
  have hq_deriv : HasDerivAt q
      ((((M : ℂ) ^ p * Complex.log (M : ℂ) * Complex.exp (p ^ 2) +
        (M : ℂ) ^ p * (Complex.exp (p ^ 2) * (2 * p))) * p -
        (M : ℂ) ^ p * Complex.exp (p ^ 2) * 1) / p ^ 2) p := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (M : ℂ) ^ w) ((M : ℂ) ^ p * Complex.log (M : ℂ)) p := by
      simpa using (hasDerivAt_id p).const_cpow (c := (M : ℂ)) (Or.inl hMne)
    have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2))
        (Complex.exp (p ^ 2) * (2 * p)) p := by
      have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * p) p := by
        simpa using hasDerivAt_pow 2 p
      exact (Complex.hasDerivAt_exp (p ^ 2)).comp p hsq
    exact (h1.mul h2).div (hasDerivAt_id p) hp_ne
  have hg_deriv : HasDerivAt (fun w : ℂ ↦ zetaPoleFactor (s + w))
      (deriv zetaPoleFactor 1) p := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
    have hd : HasDerivAt zetaPoleFactor (deriv zetaPoleFactor 1) (s + p) := by
      rw [show s + p = 1 by simp [p]]
      exact ((differentiableOn_zetaPoleFactor 1 h1).differentiableAt (hopen.mem_nhds h1)).hasDerivAt
    have hadd : HasDerivAt (fun w : ℂ ↦ s + w) 1 p := by
      simpa using (hasDerivAt_id p).const_add s
    simpa only [Function.comp_def, mul_one] using hd.comp p hadd
  have hh_deriv : HasDerivAt h (deriv zetaPoleFactor 1 * q p +
      zetaPoleFactor (s + p) *
        ((((M : ℂ) ^ p * Complex.log (M : ℂ) * Complex.exp (p ^ 2) +
          (M : ℂ) ^ p * (Complex.exp (p ^ 2) * (2 * p))) * p -
          (M : ℂ) ^ p * Complex.exp (p ^ 2) * 1) / p ^ 2)) p :=
    hg_deriv.mul hq_deriv
  set L₂ : ℂ := h p
  set L₁ : ℂ := deriv h p
  have hL₁_bd : ‖L₁‖ ≤ Real.exp (1 / 4) * (Cg + 4) * Real.sqrt M *
      (1 + Real.log M + |t|) * Real.exp (-(t ^ 2)) := by
    have hL₁_eq : L₁ = (M : ℂ) ^ p * Complex.exp (p ^ 2) / p *
        (deriv zetaPoleFactor 1 + Complex.log (M : ℂ) + 2 * p - p⁻¹) := by
      rw [show L₁ = _ from hh_deriv.deriv, show s + p = 1 by simp [p], zetaPoleFactor_one, one_mul]
      dsimp only [q]; field_simp [hp_ne]; ring
    have hM_norm : ‖(M : ℂ) ^ p‖ = Real.sqrt M := by
      rw [norm_nat_cpow_eq hM, hp_re, Real.sqrt_eq_rpow]
    have hexp_norm : ‖Complex.exp (p ^ 2)‖ = Real.exp (1 / 4) * Real.exp (-(t ^ 2)) := by
      have hre : (p ^ 2).re = 1 / 4 - t ^ 2 := by
        simp only [sq, Complex.mul_re, hp_re, hp_im]; ring
      rw [Complex.norm_exp, hre, show 1 / 4 - t ^ 2 = 1 / 4 + -(t ^ 2) by ring, Real.exp_add]
    have hlogM_norm : ‖Complex.log (M : ℂ)‖ = Real.log M := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hMpos.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hM))]
    have hp_norm_le : ‖p‖ ≤ 1 + |t| := by
      calc ‖p‖ = ‖((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I‖ := by
            congr 1; apply Complex.ext <;> simp [p, s]; norm_num
        _ ≤ ‖((1 / 2 : ℝ) : ℂ)‖ + ‖((-t : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = 1 / 2 + |t| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]; norm_num
        _ ≤ 1 + |t| := by linarith
    have hfac : ‖deriv zetaPoleFactor 1 + Complex.log (M : ℂ) + 2 * p - p⁻¹‖ ≤
        (Cg + 4) * (1 + Real.log M + |t|) := by
      have hinv : ‖p⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
      have h1 := norm_sub_le (deriv zetaPoleFactor 1 + Complex.log (M : ℂ) + 2 * p) p⁻¹
      have h2 := norm_add_le (deriv zetaPoleFactor 1 + Complex.log (M : ℂ)) (2 * p)
      have h3 := norm_add_le (deriv zetaPoleFactor 1) (Complex.log (M : ℂ))
      rw [norm_mul, Complex.norm_ofNat] at h2
      rw [hlogM_norm] at h3
      have hCg_nn : 0 ≤ Cg := norm_nonneg _
      nlinarith [abs_nonneg t, Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM)]
    rw [hL₁_eq, norm_mul, norm_div, norm_mul, hM_norm, hexp_norm]
    have hdiv_le : Real.sqrt M * (Real.exp (1 / 4) * Real.exp (-(t ^ 2))) / ‖p‖ ≤
        Real.sqrt M * (Real.exp (1 / 4) * Real.exp (-(t ^ 2))) :=
      div_le_self (by positivity) (by linarith)
    calc Real.sqrt M * (Real.exp (1 / 4) * Real.exp (-(t ^ 2))) / ‖p‖ *
          ‖deriv zetaPoleFactor 1 + Complex.log (M : ℂ) + 2 * p - p⁻¹‖
        ≤ (Real.sqrt M * (Real.exp (1 / 4) * Real.exp (-(t ^ 2)))) *
            ((Cg + 4) * (1 + Real.log M + |t|)) :=
          mul_le_mul hdiv_le hfac (norm_nonneg _) (by positivity)
      _ = Real.exp (1 / 4) * (Cg + 4) * Real.sqrt M *
            (1 + Real.log M + |t|) * Real.exp (-(t ^ 2)) := by ring
  set G0 : ℂ → ℂ := fun w ↦ (riemannZeta (s + w)) ^ 2 * (M : ℂ) ^ w * Complex.exp (w ^ 2)
  set R_main : ℂ → ℂ := fun w ↦
    if w = 0 then dslope G0 0 0 - L₂ * ((0 - p) ^ 2)⁻¹ - L₁ * (0 - p)⁻¹
    else if w = p then dslope (dslope h p) p p - (riemannZeta s) ^ 2 * p⁻¹
    else F w - (riemannZeta s) ^ 2 * w⁻¹ - L₂ * ((w - p) ^ 2)⁻¹ - L₁ * (w - p)⁻¹
  have hR_main_diff : Differentiable ℂ R_main := fun w ↦ by
    by_cases hw0 : w = 0
    · subst hw0
      have hopen : IsOpen ({p}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      have h0p : (0 : ℂ) ∈ ({p}ᶜ : Set ℂ) := hp_ne.symm
      have hG0_diff : DifferentiableOn ℂ G0 ({p}ᶜ : Set ℂ) := fun z hz ↦ by
        have hzp : z ≠ p := hz
        have hsz1 : s + z ≠ 1 := fun h1 ↦ hzp (by dsimp only [p]; linear_combination h1)
        have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (riemannZeta (s + w)) ^ 2) z :=
          ((differentiableAt_riemannZeta hsz1).comp z
            (differentiableAt_id.const_add s)).fun_pow 2
        have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (M : ℂ) ^ w) z :=
          differentiableAt_id.const_cpow (c := (M : ℂ)) (Or.inl hMne)
        have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (w ^ 2)) z :=
          Complex.differentiable_exp.differentiableAt.comp z (differentiableAt_id.fun_pow 2)
        exact ((h1.mul h2).mul h3).differentiableWithinAt
      have hd1 := ((Complex.differentiableOn_dslope (hopen.mem_nhds h0p)).mpr
        hG0_diff).differentiableAt (hopen.mem_nhds h0p)
      have hd2 : DifferentiableAt ℂ
          (fun z : ℂ ↦ L₂ * ((z - p) ^ 2)⁻¹ + L₁ * (z - p)⁻¹) 0 :=
        ((differentiableAt_const L₂).mul (((differentiableAt_id.sub_const p).pow 2).inv
          (pow_ne_zero 2 (sub_ne_zero.mpr hp_ne.symm)))).add
          ((differentiableAt_const L₁).mul ((differentiableAt_id.sub_const p).inv
            (sub_ne_zero.mpr hp_ne.symm)))
      refine (hd1.sub hd2).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds h0p] with z hz
      have hzp : z ≠ p := hz
      change R_main z = dslope G0 0 z - (L₂ * ((z - p) ^ 2)⁻¹ + L₁ * (z - p)⁻¹)
      by_cases hz0 : z = 0
      · subst hz0; dsimp only [R_main]; simp only [↓reduceIte]; ring
      · dsimp only [R_main, F]; simp only [hz0, hzp, ↓reduceIte]
        rw [dslope_of_ne _ hz0, slope_def_field, sub_zero]
        have hG00 : G0 0 = (riemannZeta s) ^ 2 := by simp [G0]
        rw [hG00]; dsimp only [G0]; field_simp [hz0]; ring
    · by_cases hwp : w = p
      · subst hwp
        set Up : Set ℂ := {z : ℂ | 0 < (s + z).re} ∩ ({0}ᶜ : Set ℂ)
        have hUp_open : IsOpen Up :=
          (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.add
            continuous_id))).inter isClosed_singleton.isOpen_compl
        have hpUp : p ∈ Up := ⟨by simp [p], hp_ne⟩
        have hh_diff : DifferentiableOn ℂ h Up := fun z hz ↦ by
          have hsz : 0 < (s + z).re := hz.1
          have hz0 : z ≠ 0 := hz.2
          have hopen0 : IsOpen {u : ℂ | 0 < u.re} :=
            isOpen_lt continuous_const Complex.continuous_re
          have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ zetaPoleFactor (s + u)) z :=
            ((differentiableOn_zetaPoleFactor _ hsz).differentiableAt
              (hopen0.mem_nhds hsz)).comp z (differentiableAt_id.const_add s)
          have h2 : DifferentiableAt ℂ q z :=
            ((differentiableAt_id.const_cpow (c := (M : ℂ)) (Or.inl hMne)).mul
              (Complex.differentiable_exp.differentiableAt.comp z
                (differentiableAt_id.pow 2))).div differentiableAt_id hz0
          exact (h1.mul h2).differentiableWithinAt
        have hd1 : DifferentiableOn ℂ (dslope h p) Up :=
          (Complex.differentiableOn_dslope (hUp_open.mem_nhds hpUp)).mpr hh_diff
        have hd2 : DifferentiableAt ℂ (dslope (dslope h p) p) p :=
          ((Complex.differentiableOn_dslope (hUp_open.mem_nhds hpUp)).mpr hd1).differentiableAt
            (hUp_open.mem_nhds hpUp)
        have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ (riemannZeta s) ^ 2 * z⁻¹) p :=
          (differentiableAt_const _).mul (differentiableAt_id.inv hp_ne)
        refine (hd2.sub hd3).congr_of_eventuallyEq ?_
        filter_upwards [hUp_open.mem_nhds hpUp] with z hz
        have hz0 : z ≠ 0 := hz.2
        change R_main z = dslope (dslope h p) p z - (riemannZeta s) ^ 2 * z⁻¹
        by_cases hzp : z = p
        · subst hzp; dsimp only [R_main]; simp only [hp_ne, ↓reduceIte]
        · dsimp only [R_main]; simp only [hz0, hzp, ↓reduceIte]
          rw [dslope_of_ne _ hzp, slope_def_field, dslope_of_ne _ hzp, slope_def_field,
            dslope_same]
          have hFz : F z = h z / (z - p) ^ 2 := by
            have hsz1 : s + z ≠ 1 := fun h1 ↦ hzp (by dsimp only [p]; linear_combination h1)
            dsimp only [F, h, q]
            rw [zetaPoleFactor_eq_mul_sq hz.1 hsz1, show s + z - 1 = z - p by simp [p]; ring]
            ring
          rw [hFz]
          have hzp_ne : z - p ≠ 0 := sub_ne_zero.mpr hzp
          dsimp only [L₁, L₂]; field_simp [hzp_ne]; ring
      · have hopen : IsOpen (({0, p} : Set ℂ)ᶜ) :=
          (isClosed_singleton.union isClosed_singleton).isOpen_compl
        have hw_mem : w ∈ (({0, p} : Set ℂ)ᶜ) := by simp [hw0, hwp]
        have hsz1 : s + w ≠ 1 := fun h1 ↦ hwp (by dsimp only [p]; linear_combination h1)
        have hFd : DifferentiableAt ℂ F w := by
          have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (riemannZeta (s + z)) ^ 2) w :=
            ((differentiableAt_riemannZeta hsz1).comp w
              (differentiableAt_id.const_add s)).fun_pow 2
          have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (M : ℂ) ^ z) w :=
            differentiableAt_id.const_cpow (c := (M : ℂ)) (Or.inl hMne)
          have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2)) w :=
            Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.fun_pow 2)
          exact ((h1.mul h2).mul h3).div differentiableAt_id hw0
        have hP0 : DifferentiableAt ℂ (fun z : ℂ ↦ (riemannZeta s) ^ 2 * z⁻¹) w :=
          (differentiableAt_const _).mul (differentiableAt_id.inv hw0)
        have hP2 : DifferentiableAt ℂ (fun z : ℂ ↦ L₂ * ((z - p) ^ 2)⁻¹) w :=
          (differentiableAt_const _).mul
            (((differentiableAt_id.sub_const p).pow 2).inv (pow_ne_zero 2 (sub_ne_zero.mpr hwp)))
        have hP1 : DifferentiableAt ℂ (fun z : ℂ ↦ L₁ * (z - p)⁻¹) w :=
          (differentiableAt_const _).mul
            ((differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr hwp))
        refine (((hFd.sub hP0).sub hP2).sub hP1).congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds hw_mem] with z hz
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
        dsimp only [R_main]; simp only [hz.1, hz.2, ↓reduceIte]; rfl
  have hrect_F : ∀ U : ℝ, |t| + 1 ≤ U →
      rectInt F (-1) 1 (-U) U = 2 * (π : ℂ) * I * ((riemannZeta s) ^ 2 + L₁) := fun U hU ↦ by
    have hpu1 : -U < p.im := by rw [hp_im]; linarith [le_abs_self t]
    have hpu2 : p.im < U := by rw [hp_im]; linarith [neg_abs_le t]
    have hUpos : 0 < U := by linarith [abs_nonneg t]
    set E := Set.uIcc (-1 : ℝ) 1 ×ℂ {-U, U} ∪ {-1, 1} ×ℂ Set.uIcc (-U) U
    have hoff : ∀ z ∈ E, z ≠ 0 ∧ z ≠ p := fun z hz ↦ by
      simp only [E, Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      constructor
      · rintro rfl; rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩ <;> simp at h1 <;> linarith
      · rintro rfl; rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩ <;> linarith
    have hcongr : rectInt F (-1) 1 (-U) U =
        rectInt (fun z ↦ R_main z + (riemannZeta s) ^ 2 * (z - 0)⁻¹ +
          (L₂ * ((z - p) ^ 2)⁻¹ + L₁ * (z - p)⁻¹)) (-1) 1 (-U) U := by
      refine rectInt_congr (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · have hne := hoff ((x : ℂ) + ((-U : ℝ) : ℂ) * I)
          (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩))
        dsimp only [R_main]; simp only [hne.1, hne.2, ↓reduceIte, sub_zero]; ring
      · have hne := hoff ((x : ℂ) + (U : ℂ) * I)
          (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩))
        dsimp only [R_main]; simp only [hne.1, hne.2, ↓reduceIte, sub_zero]; ring
      · have hne := hoff (((1 : ℝ) : ℂ) + (y : ℂ) * I)
          (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩))
        dsimp only [R_main]; simp only [hne.1, hne.2, ↓reduceIte, sub_zero]; ring
      · have hne := hoff (((-1 : ℝ) : ℂ) + (y : ℂ) * I)
          (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩))
        dsimp only [R_main]; simp only [hne.1, hne.2, ↓reduceIte, sub_zero]; ring
    have hc0 : ContinuousOn (fun z : ℂ ↦ (riemannZeta s) ^ 2 * (z - 0)⁻¹) E :=
      continuousOn_const.mul (continuousOn_rectEdges_inv_sub (p := (0 : ℂ)) (a := -1) (b := 1)
        (c := -U) (d := U) (by norm_num) (by norm_num)
        (by intro h; simp at h; linarith) (by intro h; simp at h; linarith))
    have hcp_base : ContinuousOn (fun z : ℂ ↦ (z - p)⁻¹) E :=
      continuousOn_rectEdges_inv_sub (p := p) (a := -1) (b := 1) (c := -U) (d := U)
        (by linarith) (by linarith) hpu1.ne' hpu2.ne
    have hcp : ContinuousOn (fun z : ℂ ↦ L₁ * (z - p)⁻¹) E :=
      continuousOn_const.mul hcp_base
    have hcp2 : ContinuousOn (fun z : ℂ ↦ L₂ * ((z - p) ^ 2)⁻¹) E :=
      continuousOn_const.mul ((hcp_base.pow 2).congr fun z _ ↦ by simp [inv_pow])
    have hRc : ContinuousOn R_main E := hR_main_diff.continuous.continuousOn
    have hRc0 : ContinuousOn (fun z : ℂ ↦ R_main z + (riemannZeta s) ^ 2 * (z - 0)⁻¹) E :=
      hRc.add hc0
    have hcp12 : ContinuousOn (fun z : ℂ ↦ L₂ * ((z - p) ^ 2)⁻¹ + L₁ * (z - p)⁻¹) E :=
      hcp2.add hcp
    rw [hcongr,
      rectInt_add_continuous hRc0 hcp12,
      rectInt_add_continuous hRc hc0,
      rectInt_add_continuous hcp2 hcp,
      rectInt_eq_zero_of_diff (by norm_num) (by linarith) hR_main_diff.differentiableOn, zero_add,
      rectInt_const_mul, rectInt_const_mul, rectInt_const_mul,
      rectInt_inv_sub (by norm_num) (by norm_num) (by simp; linarith) (by simp; linarith),
      rectInt_inv_sub_sq (by linarith) (by linarith) hpu1.ne' hpu2.ne,
      rectInt_inv_sub (by linarith) (by linarith) hpu1 hpu2]
    ring
  have hF_strip : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → |t| + 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs) *
          ((1 + |y|) ^ (2 * Bs) * Real.exp (-(y ^ 2))) := fun x y hx_lo hx_hi hy ↦ by
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have him : (s + w).im = t + y := by simp [s, w]
    have him1 : 1 ≤ |(s + w).im| := by
      rw [him]
      have := abs_add_le (t + y) (-t); rw [show t + y + -t = y by ring, abs_neg] at this; linarith
    have hre_lo : (-1 / 2 : ℝ) ≤ (s + w).re := by simp [s, w]; linarith
    have hre_hi : (s + w).re ≤ 3 / 2 := by simp [s, w]; linarith
    have hζ_bd := hζ_strip (s + w) hre_lo hre_hi him1
    have h1y : 1 + |(s + w).im| ≤ (1 + |t|) * (1 + |y|) := by
      rw [him]; have := abs_add_le t y; nlinarith [abs_nonneg t, abs_nonneg y]
    have hexp : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) := by
      have hre : (w ^ 2).re = x ^ 2 - y ^ 2 := by simp [w, sq, Complex.mul_re]
      rw [Complex.norm_exp, hre, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith : -1 ≤ x) hx_hi])
    have hMw : ‖(M : ℂ) ^ w‖ ≤ (M : ℝ) := by
      calc ‖(M : ℂ) ^ w‖ = (M : ℝ) ^ x := by rw [norm_nat_cpow_eq hM]; simp [w]
        _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) hx_hi
        _ = (M : ℝ) := Real.rpow_one _
    have hden : 1 ≤ ‖w‖ := by
      have := Complex.abs_im_le_norm w; simp [w] at this; linarith [abs_nonneg t]
    dsimp only [F]; rw [norm_div, norm_mul, norm_mul, norm_pow]
    calc ‖riemannZeta (s + w)‖ ^ 2 * ‖(M : ℂ) ^ w‖ * ‖Complex.exp (w ^ 2)‖ / ‖w‖
        ≤ ‖riemannZeta (s + w)‖ ^ 2 * ‖(M : ℂ) ^ w‖ * ‖Complex.exp (w ^ 2)‖ :=
          div_le_self (by positivity) hden
      _ ≤ (Cs * ((1 + |t|) * (1 + |y|)) ^ Bs) ^ 2 * (M : ℝ) *
            (Real.exp 1 * Real.exp (-(y ^ 2))) := by
          have hζ2 : ‖riemannZeta (s + w)‖ ^ 2 ≤ (Cs * ((1 + |t|) * (1 + |y|)) ^ Bs) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (hζ_bd.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) h1y hBs) hCs.le)) 2
          exact mul_le_mul (mul_le_mul hζ2 hMw (norm_nonneg _) (by positivity))
            hexp (norm_nonneg _) (by positivity)
      _ = Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs) *
            ((1 + |y|) ^ (2 * Bs) * Real.exp (-(y ^ 2))) := by
          rw [mul_pow, Real.mul_rpow (by positivity) (by positivity), mul_pow,
            ← Real.rpow_natCast ((1 + |t|) ^ Bs), ← Real.rpow_natCast ((1 + |y|) ^ Bs),
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
            show Bs * (2 : ℕ) = 2 * Bs by push_cast; ring]
          ring
  have hF_vert : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → x ≠ 0 → x ≠ 1 / 2 →
      Integrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) := fun x hx_lo hx_hi hx0 hxh ↦ by
    have hcont : Continuous (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hne1 : s + ((x : ℂ) + (y : ℂ) * I) ≠ 1 := fun h1 ↦
          hxh (by have := congrArg Complex.re h1; simp [s] at this; linarith)
        have hne0 : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 ↦
          hx0 (by simpa using congrArg Complex.re h0)
        have h1 : ContinuousAt (fun v : ℝ ↦
            (riemannZeta (s + ((x : ℂ) + (v : ℂ) * I))) ^ 2) y :=
          (ContinuousAt.comp (g := riemannZeta)
            (f := fun v : ℝ ↦ s + ((x : ℂ) + (v : ℂ) * I))
            (differentiableAt_riemannZeta hne1).continuousAt (by fun_prop)).pow 2
        have h2 : ContinuousAt (fun v : ℝ ↦ (M : ℂ) ^ ((x : ℂ) + (v : ℂ) * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hMne)).continuousAt
        have h3 : ContinuousAt (fun v : ℝ ↦
            Complex.exp (((x : ℂ) + (v : ℂ) * I) ^ 2)) y := by fun_prop
        exact ((h1.mul h2).mul h3).div (by fun_prop) hne0
    set R₀ : ℝ := |t| + 1
    obtain ⟨Mc, hMc⟩ :=
      (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn hcont.continuousOn
    set Cdom : ℝ := max (Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs))
      (Mc * Real.exp (R₀ ^ 2))
    refine ((integrable_rpow_mul_exp_neg_sq (2 * Bs)).const_mul Cdom).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : R₀ ≤ |y|
    · exact (hF_strip x y hx_lo hx_hi hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hy
      have hym : y ∈ Set.Icc (-R₀) R₀ := abs_le.mp hy.le
      have hbd := hMc y hym
      have h1p : (1 : ℝ) ≤ (1 + |y|) ^ (2 * Bs) :=
        Real.one_le_rpow (by linarith [abs_nonneg y]) (by linarith)
      have hexpR : Real.exp (-(R₀ ^ 2)) ≤ Real.exp (-(y ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [hym.1]) hym.2])
      have hMc_nn : 0 ≤ Mc := (norm_nonneg _).trans hbd
      calc ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ Mc := hbd
        _ = Mc * Real.exp (R₀ ^ 2) * (1 * Real.exp (-(R₀ ^ 2))) := by
            rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cdom * ((1 + |y|) ^ (2 * Bs) * Real.exp (-(y ^ 2))) :=
            mul_le_mul (le_max_right _ _)
              (mul_le_mul h1p hexpR (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
  have hint_pos := hF_vert 1 (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hint_neg := hF_vert (-1) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hhoriz_F : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + ((σ * U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun σ hσ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set k : ℕ := ⌈2 * Bs⌉₊
    set Ch : ℝ := 2 * (Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs)) *
      (k.factorial : ℝ) * Real.exp 2
    have htail : Tendsto (fun U : ℝ ↦ Ch * Real.exp (-(U ^ 2 / 2))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun U : ℝ ↦ Real.exp (-(U ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)))
      simpa using hlim.const_mul Ch
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop (|t| + 1)] with U hU
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hσU : |σ * U| = U := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [abs_nonneg t])]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs) *
        ((1 + U) ^ (2 * Bs) * Real.exp (-(U ^ 2)))) fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        have h := hF_strip x (σ * U) hx.1.le hx.2 (by rw [hσU]; exact hU)
        have hsq : (σ * U) ^ 2 = U ^ 2 := by rw [← sq_abs (σ * U), hσU]
        simpa only [hσU, hsq] using h
    have hpow : (1 + U) ^ (2 * Bs) * Real.exp (-(U ^ 2)) ≤
        (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2)) := by
      have h1 : (1 + U) ^ (2 * Bs) ≤ (1 + U) ^ k := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (Nat.le_ceil _)
      have h2 : (1 + U) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + U) :=
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
          (Real.pow_div_factorial_le_exp (1 + U) (by linarith [abs_nonneg t]) k)).trans_eq
          (mul_comm _ _)
      calc (1 + U) ^ (2 * Bs) * Real.exp (-(U ^ 2))
          ≤ (k.factorial : ℝ) * Real.exp (1 + U) * Real.exp (-(U ^ 2)) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = (k.factorial : ℝ) * Real.exp (1 + U + -(U ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ (k.factorial : ℝ) * Real.exp (2 + -(U ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (by nlinarith [sq_nonneg (U - 1)])) (by positivity)
        _ = (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2)) := by
            rw [Real.exp_add, mul_assoc]
    refine hbd.trans ?_
    rw [show |(1 : ℝ) - -1| = 2 by norm_num]
    calc Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs) *
          ((1 + U) ^ (2 * Bs) * Real.exp (-(U ^ 2))) * 2
        = 2 * (Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs)) *
            ((1 + U) ^ (2 * Bs) * Real.exp (-(U ^ 2))) := by ring
      _ ≤ 2 * (Real.exp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs)) *
            ((k.factorial : ℝ) * Real.exp 2 * Real.exp (-(U ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = Ch * Real.exp (-(U ^ 2 / 2)) := by dsimp only [Ch]; ring
  have hlim_F : Tendsto (fun U : ℝ ↦ rectInt F (-1) 1 (-U) U) atTop
      (𝓝 (I * (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)))) := by
    have hbot : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by simpa [neg_one_mul] using hhoriz_F (-1) (by norm_num)
    have htop : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + (U : ℂ) * I))
        atTop (𝓝 0) := by simpa [one_mul] using hhoriz_F 1 (by norm_num)
    have hright :=
      (intervalIntegral_tendsto_integral hint_pos tendsto_neg_atTop_atBot tendsto_id).const_mul I
    have hleft :=
      (intervalIntegral_tendsto_integral hint_neg tendsto_neg_atTop_atBot tendsto_id).const_mul I
    simpa only [rectInt_def, Complex.ofReal_one, Complex.ofReal_neg, sub_zero, zero_add, id_eq]
      using ((hbot.sub htop).add hright).sub hleft
  have hEq_F := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (|t| + 1)] with _ hU
    exact (hrect_F _ hU).symm)) hlim_F
  have hmain : (riemannZeta s) ^ 2 + L₁ =
      (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)) := by
    have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    apply mul_left_cancel₀ h2piI
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    set A1 : ℂ := ∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)
    set A2 : ℂ := ∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)
    rw [hEq_F]; field_simp [hpi]
  exact ⟨by simpa only [Complex.ofReal_one] using hint_pos,
    by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hint_neg,
    L₁, hL₁_bd, hmain⟩

private lemma zeta_sq_headDiv_shift {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let H₁ : ℂ → ℂ := fun w ↦ headDiv M (s + w) * (M : ℂ) ^ w * Complex.exp (w ^ 2)
    Integrable (fun y : ℝ ↦ H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) ∧
    (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
          ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) = headDiv M s := by
  intro s H₁
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM)]
  have hH₁_bd : ∀ x y : ℝ, -(1 / 4 : ℝ) ≤ x → x ≤ 1 →
      ‖H₁ ((x : ℂ) + (y : ℂ) * I)‖ ≤
        ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * Real.exp 1 * Real.exp (-(y ^ 2)) :=
    fun x y hx_lo hx_hi ↦ by
      have hhead : ‖headDiv M (s + ((x : ℂ) + (y : ℂ) * I))‖ ≤ (M : ℝ) * (1 + Real.log M) :=
        norm_headDiv_le_of_re_nonneg hM (by simp [s]; linarith)
      have hMw : ‖(M : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)‖ ≤ (M : ℝ) := by
        calc ‖(M : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)‖ = (M : ℝ) ^ x := by
              rw [norm_nat_cpow_eq hM]; simp
          _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) hx_hi
          _ = (M : ℝ) := Real.rpow_one _
      have hexp : ‖Complex.exp (((x : ℂ) + (y : ℂ) * I) ^ 2)‖ ≤
          Real.exp 1 * Real.exp (-(y ^ 2)) := by
        have hre : (((x : ℂ) + (y : ℂ) * I) ^ 2).re = x ^ 2 - y ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [Complex.norm_exp, hre, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith : -1 ≤ x) hx_hi])
      dsimp only [H₁]; rw [norm_mul, norm_mul]
      calc ‖headDiv M (s + ((x : ℂ) + (y : ℂ) * I))‖ * ‖(M : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)‖ *
            ‖Complex.exp (((x : ℂ) + (y : ℂ) * I) ^ 2)‖
          ≤ ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * (Real.exp 1 * Real.exp (-(y ^ 2))) :=
            mul_le_mul (mul_le_mul hhead hMw (norm_nonneg _) (by positivity))
              hexp (norm_nonneg _) (by positivity)
        _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hcont : Continuous
        (fun y : ℝ ↦ H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hne : (1 : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        have h1 : ContinuousAt (fun v : ℝ ↦ headDiv M (s + ((1 : ℂ) + (v : ℂ) * I))) y :=
          (differentiable_headDiv M).continuous.continuousAt.comp (by fun_prop)
        have h2 : ContinuousAt (fun v : ℝ ↦ (M : ℂ) ^ ((1 : ℂ) + (v : ℂ) * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hMne)).continuousAt
        have h3 : ContinuousAt (fun v : ℝ ↦ Complex.exp (((1 : ℂ) + (v : ℂ) * I) ^ 2)) y := by
          fun_prop
        exact ((h1.mul h2).mul h3).div (by fun_prop) hne
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      (((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * Real.exp 1)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hden : 1 ≤ ‖(1 : ℂ) + (y : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((1 : ℂ) + (y : ℂ) * I)
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) hden).trans ?_
    have h := hH₁_bd 1 y (by norm_num) le_rfl
    simpa only [Complex.ofReal_one, neg_mul, one_mul] using h
  · have hH₁_diff : DifferentiableOn ℂ H₁
        {w : ℂ | -(1 / 4 : ℝ) - 1 / 8 < w.re ∧ w.re < 1 + 1 / 8} := fun w _ ↦
      ((((differentiable_headDiv M).differentiableAt.comp w (differentiableAt_id.const_add s)).mul
        (differentiableAt_id.const_cpow (c := (M : ℂ)) (Or.inl hMne))).mul
        (Complex.differentiable_exp.differentiableAt.comp w
          (differentiableAt_id.pow 2))).differentiableWithinAt
    have h := vertical_shift_simple_pole (H := H₁) (a := -(1 / 4 : ℝ)) (b := 1)
      (C := ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * Real.exp 1) (B := 0)
      (by norm_num) (by norm_num) (by positivity) le_rfl hH₁_diff fun x y hxa hxb _ ↦ by
        rw [Real.rpow_zero, mul_one]; exact hH₁_bd x y hxa hxb
    have h0 : H₁ 0 = headDiv M s := by simp [H₁]
    simpa only [Complex.ofReal_one, Complex.ofReal_neg, h0] using h

private lemma zeta_sq_chi_headDiv_shift {Cχ : ℝ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let H₂ : ℂ → ℂ := fun w ↦
      (chiFactor (s + w)) ^ 2 * headDiv M (1 - s - w) * (M : ℂ) ^ w * Complex.exp (w ^ 2)
    Integrable (fun y : ℝ ↦ H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) ∧
    (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) / (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) =
      (chiFactor s) ^ 2 * headDiv M (1 - s) := by
  intro s H₂
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM)]
  have hH₂_bd : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 / 4 →
      ‖H₂ ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (Cχ ^ 2 * (1 + |t|) ^ 2 * ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * Real.exp 1) *
          (1 + |y|) ^ (2 : ℝ) * Real.exp (-(y ^ 2)) := fun x y hx_lo hx_hi ↦ by
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have hsw_lo : -(1 / 2 : ℝ) ≤ (s + w).re := by simp [s, w]; linarith
    have hsw_hi : (s + w).re ≤ 3 / 4 := by simp [s, w]; linarith
    have hchi := hχ_bd (s + w) hsw_lo hsw_hi
    have hchi2 : ‖(chiFactor (s + w)) ^ 2‖ ≤ Cχ ^ 2 * (1 + |t|) ^ 2 * (1 + |y|) ^ (2 : ℝ) := by
      have hexp_le : 1 / 2 - (s + w).re ≤ 1 := by simp [s, w]; linarith
      have h1y : 1 + |(s + w).im| ≤ (1 + |t|) * (1 + |y|) := by
        rw [show (s + w).im = t + y by simp [s, w]]
        have := abs_add_le t y; nlinarith [abs_nonneg t, abs_nonneg y]
      have hrp : (1 + |(s + w).im|) ^ (1 / 2 - (s + w).re) ≤ (1 + |t|) * (1 + |y|) := by
        calc (1 + |(s + w).im|) ^ (1 / 2 - (s + w).re)
            ≤ (1 + |(s + w).im|) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (s + w).im]) hexp_le
          _ = 1 + |(s + w).im| := Real.rpow_one _
          _ ≤ (1 + |t|) * (1 + |y|) := h1y
      rw [norm_pow]
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (hchi.trans (mul_le_mul_of_nonneg_left hrp hCχ.le)) 2
      rw [mul_pow, mul_pow, ← Real.rpow_two (1 + |y|)] at hsq
      linarith
    have hhead : ‖headDiv M (1 - s - w)‖ ≤ (M : ℝ) * (1 + Real.log M) :=
      norm_headDiv_le_of_re_nonneg hM (by simp [s, w]; linarith)
    have hMw : ‖(M : ℂ) ^ w‖ ≤ (M : ℝ) := by
      calc ‖(M : ℂ) ^ w‖ = (M : ℝ) ^ x := by rw [norm_nat_cpow_eq hM]; simp [w]
        _ ≤ (M : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) (by linarith)
        _ = (M : ℝ) := Real.rpow_one _
    have hexp : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2)) := by
      have hre : (w ^ 2).re = x ^ 2 - y ^ 2 := by simp [w, sq, Complex.mul_re]
      rw [Complex.norm_exp, hre, ← Real.exp_add]
      exact Real.exp_le_exp.mpr
        (by nlinarith [sq_le_sq' (by linarith : -1 ≤ x) (by linarith : x ≤ 1)])
    dsimp only [H₂]; rw [norm_mul, norm_mul, norm_mul]
    calc ‖chiFactor (s + w) ^ 2‖ * ‖headDiv M (1 - s - w)‖ * ‖(M : ℂ) ^ w‖ * ‖Complex.exp (w ^ 2)‖
        ≤ (Cχ ^ 2 * (1 + |t|) ^ 2 * (1 + |y|) ^ (2 : ℝ)) *
            ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * (Real.exp 1 * Real.exp (-(y ^ 2))) := by
          gcongr
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hcont : Continuous
        (fun y : ℝ ↦ H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hne : (-1 : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
        have hmem : s + ((-1 : ℂ) + (y : ℂ) * I) ∈ {z : ℂ | z.re < 1} := by simp [s]; norm_num
        have h1 : ContinuousAt
            (fun v : ℝ ↦ (chiFactor (s + ((-1 : ℂ) + (v : ℂ) * I))) ^ 2) y :=
          (ContinuousAt.comp (g := chiFactor)
            (f := fun v : ℝ ↦ s + ((-1 : ℂ) + (v : ℂ) * I))
            ((differentiableOn_chiFactor _ hmem).differentiableAt
              (hopen.mem_nhds hmem)).continuousAt (by fun_prop)).pow 2
        have h2 : ContinuousAt (fun v : ℝ ↦ headDiv M (1 - s - ((-1 : ℂ) + (v : ℂ) * I))) y :=
          (differentiable_headDiv M).continuous.continuousAt.comp (by fun_prop)
        have h3 : ContinuousAt (fun v : ℝ ↦ (M : ℂ) ^ ((-1 : ℂ) + (v : ℂ) * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hMne)).continuousAt
        have h4 : ContinuousAt (fun v : ℝ ↦ Complex.exp (((-1 : ℂ) + (v : ℂ) * I) ^ 2)) y := by
          fun_prop
        exact (((h1.mul h2).mul h3).mul h4).div (by fun_prop) hne
    refine ((integrable_rpow_mul_exp_neg_sq 2).const_mul
      (Cχ ^ 2 * (1 + |t|) ^ 2 * ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * Real.exp 1)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hden : 1 ≤ ‖(-1 : ℂ) + (y : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((-1 : ℂ) + (y : ℂ) * I)
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) hden).trans ?_
    have h := hH₂_bd (-1) y le_rfl (by norm_num)
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, mul_assoc] using h
  · have hH₂_diff : DifferentiableOn ℂ H₂
        {w : ℂ | (-1 : ℝ) - 1 / 8 < w.re ∧ w.re < 1 / 4 + 1 / 8} := fun w hw ↦ by
      have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
      have hsw : s + w ∈ {z : ℂ | z.re < 1} := by simp [s]; linarith [hw.2]
      have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (chiFactor (s + z)) ^ 2) w :=
        (((differentiableOn_chiFactor _ hsw).differentiableAt (hopen.mem_nhds hsw)).comp w
          (differentiableAt_id.const_add s)).pow 2
      have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ headDiv M (1 - s - z)) w :=
        (differentiable_headDiv M).differentiableAt.comp w
          ((differentiableAt_const _).sub differentiableAt_id)
      have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ (M : ℂ) ^ z) w :=
        differentiableAt_id.const_cpow (Or.inl hMne)
      have h4 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2)) w :=
        Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.pow 2)
      exact (((h1.mul h2).mul h3).mul h4).differentiableWithinAt
    have h := vertical_shift_simple_pole (H := H₂) (a := -1) (b := 1 / 4)
      (C := Cχ ^ 2 * (1 + |t|) ^ 2 * ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * Real.exp 1)
      (B := 2) (by norm_num) (by norm_num) (by positivity) (by norm_num) hH₂_diff
      fun x y hxa hxb _ ↦ hH₂_bd x y hxa hxb
    have h0 : H₂ 0 = (chiFactor s) ^ 2 * headDiv M (1 - s) := by simp [H₂]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, h0] using h

theorem exists_zeta_sq_decomposition :
    ∃ C_res : ℝ, 0 < C_res ∧ ∀ (M : ℕ), 1 ≤ M → ∀ t : ℝ, 2 ≤ |t| →
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
      ∃ R : ℂ, ‖R‖ ≤ C_res * Real.sqrt M * (1 + Real.log M + |t|) * Real.exp (-(t ^ 2)) ∧
        (riemannZeta s) ^ 2 =
          headDiv M s + (chiFactor s) ^ 2 * headDiv M (1 - s) - R +
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, headDiv M (s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) +
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) *
              (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
              Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) /
              ((1 : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, (chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
              headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
              (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
              tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
              (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
              Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) /
              ((-1 : ℂ) + (y : ℂ) * I)) := by
  obtain ⟨Cs, Bs, hCs, hBs, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip (-1 / 2) (3 / 2)
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := exists_norm_chiFactor_le
  refine ⟨Real.exp (1 / 4) * (‖deriv zetaPoleFactor 1‖ + 4), by positivity, fun M hM t ht ↦ ?_⟩
  intro s
  set F : ℂ → ℂ := fun w ↦
    (riemannZeta (s + w)) ^ 2 * (M : ℂ) ^ w * Complex.exp (w ^ 2) / w
  set H₁ : ℂ → ℂ := fun w ↦ headDiv M (s + w) * (M : ℂ) ^ w * Complex.exp (w ^ 2)
  set H₂ : ℂ → ℂ := fun w ↦
    (chiFactor (s + w)) ^ 2 * headDiv M (1 - s - w) * (M : ℂ) ^ w * Complex.exp (w ^ 2)
  obtain ⟨hint_pos, hint_neg, L₁, hL₁_bd, hmain⟩ :=
    zeta_sq_main_shift hCs hBs hζ_strip hM ht
  obtain ⟨hint_H1_pos, hshift1⟩ := zeta_sq_headDiv_shift hM t
  obtain ⟨hint_H2_neg, hshift2⟩ := zeta_sq_chi_headDiv_shift hCχ hχ_bd hM t
  change Integrable (fun y : ℝ ↦ F ((1 : ℂ) + (y : ℂ) * I)) at hint_pos
  change Integrable (fun y : ℝ ↦ F ((-1 : ℂ) + (y : ℂ) * I)) at hint_neg
  change (riemannZeta s) ^ 2 + L₁ =
    (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)) at hmain
  change Integrable
      (fun y : ℝ ↦ H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) at hint_H1_pos
  change (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
          ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) = headDiv M s at hshift1
  change Integrable
      (fun y : ℝ ↦ H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) at hint_H2_neg
  change (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) / (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) =
      (chiFactor s) ^ 2 * headDiv M (1 - s) at hshift2
  have hsplit_pos : ∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I) =
      (∫ y : ℝ, H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) +
      (∫ y : ℝ, tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) * (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
        Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I)) := by
    have hpt : ∀ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I) -
        H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) =
        tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) * (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
          Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I) := fun y ↦ by
      dsimp only [F, H₁]
      have hre : 1 < (s + ((1 : ℂ) + (y : ℂ) * I)).re := by simp [s]
      rw [riemannZeta_sq_eq_headDiv_add_tailDiv M hre,
        show s + ((1 : ℂ) + (y : ℂ) * I) = s + (1 : ℂ) + (y : ℂ) * I by ring]
      ring
    have hsub := integral_sub hint_pos hint_H1_pos
    simp_rw [hpt] at hsub
    linear_combination -hsub
  have hsplit_neg : ∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I) =
      (∫ y : ℝ, H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) +
      (∫ y : ℝ, (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
        tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
        (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) * Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) /
        ((-1 : ℂ) + (y : ℂ) * I)) := by
    have hpt : ∀ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I) -
        H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I) =
        (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
          tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
          (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) * Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) /
          ((-1 : ℂ) + (y : ℂ) * I) := fun y ↦ by
      dsimp only [F, H₂]
      set z : ℂ := s + ((-1 : ℂ) + (y : ℂ) * I)
      have hz_lt : z.re < 1 := by simp [z, s]; norm_num
      have hz_ne0 : z ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp [z, s] at this; norm_num at this
      have h1z_gt : 1 < (1 - z).re := by simp [z, s]; norm_num
      have h1z_eq : 1 - z = 1 - s - ((-1 : ℂ) + (y : ℂ) * I) := by simp [z]; ring
      rw [riemannZeta_eq_chiFactor_mul hz_lt hz_ne0, mul_pow,
        riemannZeta_sq_eq_headDiv_add_tailDiv M h1z_gt, h1z_eq,
        show z = s + (-1 : ℂ) + (y : ℂ) * I by simp [z]; ring]
      ring
    have hsub := integral_sub hint_neg hint_H2_neg
    simp_rw [hpt] at hsub
    linear_combination -hsub
  have h1' : (1 / (2 * (π : ℂ))) *
      (∫ y : ℝ, H₁ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
        ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) =
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, headDiv M (s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
          ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [H₁]
    rw [show s + ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) = s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I by ring]
  have h2' : (1 / (2 * (π : ℂ))) *
      (∫ y : ℝ, H₂ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) =
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, (chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
          headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
          (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
          (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [H₂]
    rw [show s + (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) = s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I by ring]
  refine ⟨L₁, hL₁_bd, ?_⟩
  rw [hsplit_pos, hsplit_neg] at hmain
  linear_combination hmain + hshift1 + hshift2 + h1' - h2'

private lemma sq_integral_mul_le {f g : ℝ → ℝ} (hf : Integrable (fun y ↦ f y ^ 2))
    (hg : Integrable (fun y ↦ g y ^ 2)) (hfg : Integrable (fun y ↦ f y * g y)) :
    (∫ y : ℝ, f y * g y) ^ 2 ≤ (∫ y : ℝ, f y ^ 2) * (∫ y : ℝ, g y ^ 2) := by
  set A : ℝ := ∫ y : ℝ, f y ^ 2
  set B : ℝ := ∫ y : ℝ, f y * g y
  set C : ℝ := ∫ y : ℝ, g y ^ 2
  have hq : ∀ r : ℝ, 0 ≤ A * r ^ 2 + 2 * B * r + C := fun r ↦ by
    have h12 : Integrable (fun y ↦ f y ^ 2 * r ^ 2 + 2 * (f y * g y) * r) :=
      (hf.mul_const (r ^ 2)).add ((hfg.const_mul 2).mul_const r)
    have hfun : (fun y : ℝ ↦ (f y * r + g y) ^ 2) =
        fun y ↦ (f y ^ 2 * r ^ 2 + 2 * (f y * g y) * r) + g y ^ 2 :=
      funext fun y ↦ by ring
    have hnn : 0 ≤ ∫ y : ℝ, (f y * r + g y) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have heq : ∫ y : ℝ, (f y * r + g y) ^ 2 = A * r ^ 2 + 2 * B * r + C := by
      rw [hfun, integral_add h12 hg,
        integral_add (hf.mul_const _) ((hfg.const_mul 2).mul_const r),
        integral_mul_const, integral_mul_const, integral_const_mul]
    linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hA0 : A = 0
  · by_contra hgt; push Not at hgt
    rw [hA0, zero_mul] at hgt
    have hBne : B ≠ 0 := fun hB ↦ by rw [hB, zero_pow two_ne_zero] at hgt; exact lt_irrefl 0 hgt
    have hbad := hq (-(C + 1) / (2 * B))
    rw [hA0, zero_mul, zero_add] at hbad
    have hsimp : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp [hBne]; ring
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hmin := hq (-B / A)
    have hval : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hval, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

lemma integral_norm_integral_sq_le {a b A B m C_G : ℝ} (hA : 0 ≤ A)
    {K G : ℝ → ℝ → ℂ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Set.Ioc a b)).prod volume))
    (hG_meas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Set.Ioc a b)).prod volume))
    (hK_meas_t : ∀ t ∈ Set.Ioc a b, AEStronglyMeasurable (K t) volume)
    (hG_meas_t : ∀ t ∈ Set.Ioc a b, AEStronglyMeasurable (G t) volume)
    (hK_bd : ∀ t ∈ Set.Ioc a b, ∀ y : ℝ,
      ‖K t y‖ ≤ A * (1 + |y|) ^ m * Real.exp (-(y ^ 2)))
    (hG_bd : ∀ t ∈ Set.Ioc a b, ∀ y : ℝ, ‖G t y‖ ≤ C_G)
    (hG_L2 : ∀ y : ℝ, ∫ t in Set.Ioc a b, ‖G t y‖ ^ 2 ≤ B) :
    IntegrableOn (fun t : ℝ ↦ ‖∫ y : ℝ, K t y * G t y‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖∫ y : ℝ, K t y * G t y‖ ^ 2 ≤
      Real.sqrt π * A ^ 2 * (∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) * B := by
  have hg0 : ∫ y : ℝ, (Real.exp (-(y ^ 2 / 2))) ^ 2 = Real.sqrt π := by
    have heq : (fun y : ℝ ↦ (Real.exp (-(y ^ 2 / 2))) ^ 2) = fun y ↦ Real.exp (-1 * y ^ 2) :=
      funext fun y ↦ by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [heq, integral_gaussian (1 : ℝ), div_one]
  have hf_int : Integrable (fun y : ℝ ↦ (Real.exp (-(y ^ 2 / 2))) ^ 2) := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).congr
      (Eventually.of_forall fun y ↦ ?_)
    exact (show (Real.exp (-(y ^ 2 / 2))) ^ 2 = Real.exp (-1 * y ^ 2) by
      rw [sq, ← Real.exp_add]; congr 1; ring).symm
  have hprod_dom : Integrable (fun p : ℝ × ℝ ↦
      (1 + |p.2|) ^ (2 * m) * Real.exp (-(p.2 ^ 2)) * ‖G p.1 p.2‖ ^ 2)
      ((volume.restrict (Set.Ioc a b)).prod volume) := by
    have hconst_t : Integrable (fun _ : ℝ ↦ C_G ^ 2) (volume.restrict (Set.Ioc a b)) :=
      integrableOn_const (by simp)
    have hprod_mul := hconst_t.mul_prod (integrable_rpow_mul_exp_neg_sq (2 * m))
    refine hprod_mul.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (1 + |p.2|) ^ (2 * m) * Real.exp (-(p.2 ^ 2)))
          ((volume.restrict (Set.Ioc a b)).prod volume) :=
        (Continuous.mul (Continuous.rpow_const (by fun_prop)
          fun p ↦ Or.inl (by linarith [abs_nonneg p.2])) (by fun_prop)).aestronglyMeasurable
      exact h1.mul ((hG_meas.norm).pow 2)
    · have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc a b)).prod volume), p.1 ∈ Set.Ioc a b :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae] with p hp
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : ‖G p.1 p.2‖ ^ 2 ≤ C_G ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hG_bd p.1 hp p.2) 2
      have hnn : 0 ≤ (1 + |p.2|) ^ (2 * m) * Real.exp (-(p.2 ^ 2)) := by positivity
      calc (1 + |p.2|) ^ (2 * m) * Real.exp (-(p.2 ^ 2)) * ‖G p.1 p.2‖ ^ 2
          ≤ (1 + |p.2|) ^ (2 * m) * Real.exp (-(p.2 ^ 2)) * C_G ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hnn
        _ = C_G ^ 2 * ((1 + |p.2|) ^ (2 * m) * Real.exp (-(p.2 ^ 2))) := by ring
  have hpoint : ∀ t ∈ Set.Ioc a b,
      ‖∫ y : ℝ, K t y * G t y‖ ^ 2 ≤
        Real.sqrt π * A ^ 2 *
          ∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2 := fun t ht ↦ by
    set g : ℝ → ℝ := fun y ↦ A * (1 + |y|) ^ m * Real.exp (-(y ^ 2 / 2)) * ‖G t y‖
    have hg_sq_eq : ∀ y : ℝ, g y ^ 2 =
        A ^ 2 * ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2) := fun y ↦ by
      dsimp only [g]
      have hpow : ((1 + |y|) ^ m) ^ 2 = (1 + |y|) ^ (2 * m) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
      have hexp : (Real.exp (-(y ^ 2 / 2))) ^ 2 = Real.exp (-(y ^ 2)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc (A * (1 + |y|) ^ m * Real.exp (-(y ^ 2 / 2)) * ‖G t y‖) ^ 2
          = A ^ 2 * ((1 + |y|) ^ m) ^ 2 * (Real.exp (-(y ^ 2 / 2))) ^ 2 * ‖G t y‖ ^ 2 := by ring
        _ = A ^ 2 * ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2) := by
            rw [hpow, hexp]; ring
    have hg_int : Integrable (fun y : ℝ ↦ g y ^ 2) := by
      refine ((integrable_rpow_mul_exp_neg_sq (2 * m)).const_mul (A ^ 2 * C_G ^ 2)).mono' ?_
        (Eventually.of_forall fun y ↦ ?_)
      · simp_rw [hg_sq_eq]
        have hc : Continuous (fun y : ℝ ↦ (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) :=
          Continuous.mul (Continuous.rpow_const (by fun_prop)
            fun y ↦ Or.inl (by linarith [abs_nonneg y])) (by fun_prop)
        exact ((hc.aestronglyMeasurable.mul ((hG_meas_t t ht).norm.pow 2)).const_mul _)
      · rw [Real.norm_of_nonneg (sq_nonneg _), hg_sq_eq]
        have hsq : ‖G t y‖ ^ 2 ≤ C_G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG_bd t ht y) 2
        have hnn : 0 ≤ (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) := by positivity
        calc A ^ 2 * ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2)
            ≤ A ^ 2 * ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * C_G ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hnn) (sq_nonneg A)
          _ = A ^ 2 * C_G ^ 2 * ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) := by ring
    have hfg_eq : ∀ y : ℝ, Real.exp (-(y ^ 2 / 2)) * g y =
        A * (1 + |y|) ^ m * Real.exp (-(y ^ 2)) * ‖G t y‖ := fun y ↦ by
      dsimp only [g]
      have hexp : Real.exp (-(y ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2)) = Real.exp (-(y ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(y ^ 2 / 2)) * (A * (1 + |y|) ^ m * Real.exp (-(y ^ 2 / 2)) * ‖G t y‖)
          = A * (1 + |y|) ^ m * (Real.exp (-(y ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2))) *
              ‖G t y‖ := by ring
        _ = _ := by rw [hexp]
    have hfg_int : Integrable (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)) * g y) := by
      refine ((integrable_rpow_mul_exp_neg_sq m).const_mul (A * C_G)).mono' ?_
        (Eventually.of_forall fun y ↦ ?_)
      · simp_rw [hfg_eq]
        have hc : Continuous (fun y : ℝ ↦ A * (1 + |y|) ^ m * Real.exp (-(y ^ 2))) :=
          Continuous.mul (continuous_const.mul (Continuous.rpow_const (by fun_prop)
            fun y ↦ Or.inl (by linarith [abs_nonneg y]))) (by fun_prop)
        exact hc.aestronglyMeasurable.mul (hG_meas_t t ht).norm
      · rw [Real.norm_of_nonneg (by dsimp only [g]; positivity), hfg_eq]
        calc A * (1 + |y|) ^ m * Real.exp (-(y ^ 2)) * ‖G t y‖
            ≤ A * (1 + |y|) ^ m * Real.exp (-(y ^ 2)) * C_G :=
              mul_le_mul_of_nonneg_left (hG_bd t ht y) (by positivity)
          _ = A * C_G * ((1 + |y|) ^ m * Real.exp (-(y ^ 2))) := by ring
    have hKG_int : Integrable (fun y : ℝ ↦ K t y * G t y) := by
      refine hfg_int.mono' ((hK_meas_t t ht).mul (hG_meas_t t ht)) (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, hfg_eq]
      exact mul_le_mul_of_nonneg_right (hK_bd t ht y) (norm_nonneg _)
    have hnorm_le : ‖∫ y : ℝ, K t y * G t y‖ ≤ ∫ y : ℝ, Real.exp (-(y ^ 2 / 2)) * g y := by
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hKG_int.norm hfg_int fun y ↦ ?_)
      rw [norm_mul, hfg_eq]
      exact mul_le_mul_of_nonneg_right (hK_bd t ht y) (norm_nonneg _)
    have hcs := sq_integral_mul_le hf_int hg_int hfg_int
    rw [hg0] at hcs
    simp_rw [hg_sq_eq, integral_const_mul] at hcs
    calc ‖∫ y : ℝ, K t y * G t y‖ ^ 2
        ≤ (∫ y : ℝ, Real.exp (-(y ^ 2 / 2)) * g y) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ Real.sqrt π * (A ^ 2 * ∫ y : ℝ,
            (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2) := hcs
      _ = Real.sqrt π * A ^ 2 *
            ∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2 := by ring
  have hrhs_int : IntegrableOn
      (fun t : ℝ ↦ Real.sqrt π * A ^ 2 *
        ∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2) (Set.Ioc a b) :=
    hprod_dom.integral_prod_left.const_mul _
  have hLHS_int : IntegrableOn (fun t : ℝ ↦ ‖∫ y : ℝ, K t y * G t y‖ ^ 2) (Set.Ioc a b) := by
    refine hrhs_int.mono' ?_ ?_
    · have hm_int : AEStronglyMeasurable (fun t : ℝ ↦ ∫ y : ℝ, K t y * G t y)
          (volume.restrict (Set.Ioc a b)) :=
        (hK_meas.mul hG_meas).integral_prod_right'
      exact hm_int.norm.pow 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint t ht
  refine ⟨hLHS_int, ?_⟩
  calc ∫ t in Set.Ioc a b, ‖∫ y : ℝ, K t y * G t y‖ ^ 2
      ≤ ∫ t in Set.Ioc a b, Real.sqrt π * A ^ 2 *
          ∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2 :=
        integral_mono_ae hLHS_int hrhs_int
          (ae_restrict_of_forall_mem measurableSet_Ioc hpoint)
    _ = Real.sqrt π * A ^ 2 *
          ∫ y : ℝ, ∫ t in Set.Ioc a b,
            (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2)) * ‖G t y‖ ^ 2 := by
        rw [integral_const_mul, MeasureTheory.integral_integral_swap hprod_dom]
    _ = Real.sqrt π * A ^ 2 *
          ∫ y : ℝ, ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) *
            (∫ t in Set.Ioc a b, ‖G t y‖ ^ 2) := by
        congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ integral_const_mul _ _)
    _ ≤ Real.sqrt π * A ^ 2 *
          ∫ y : ℝ, ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) * B := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hint_lhs : Integrable (fun y : ℝ ↦
            ((1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) *
              (∫ t in Set.Ioc a b, ‖G t y‖ ^ 2)) := by
          have h := hprod_dom.integral_prod_right
          exact h.congr (Eventually.of_forall fun y ↦ by dsimp only; exact integral_const_mul _ _)
        exact integral_mono hint_lhs ((integrable_rpow_mul_exp_neg_sq (2 * m)).mul_const B)
          fun y ↦ mul_le_mul_of_nonneg_left (hG_L2 y) (by positivity)
    _ = Real.sqrt π * A ^ 2 * (∫ y : ℝ, (1 + |y|) ^ (2 * m) * Real.exp (-(y ^ 2))) * B := by
        rw [integral_mul_const]; ring

private lemma norm_sum_seven_sq_le (z₁ z₂ z₃ z₄ z₅ z₆ z₇ : ℂ) :
    ‖z₁ + z₂ + z₃ + z₄ + z₅ + z₆ + z₇‖ ^ 2 ≤
      7 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2 + ‖z₅‖ ^ 2 + ‖z₆‖ ^ 2 + ‖z₇‖ ^ 2) := by
  have h1 : ‖z₁ + z₂ + z₃ + z₄ + z₅ + z₆ + z₇‖ ≤
      ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖ + ‖z₇‖ := by
    have := norm_add_le (z₁ + z₂ + z₃ + z₄ + z₅ + z₆) z₇
    have := norm_add_le (z₁ + z₂ + z₃ + z₄ + z₅) z₆
    have := norm_add_le (z₁ + z₂ + z₃ + z₄) z₅
    have := norm_add_le (z₁ + z₂ + z₃) z₄
    have := norm_add_le (z₁ + z₂) z₃
    have := norm_add_le z₁ z₂
    linarith
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine h2.trans ?_
  nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₁‖ - ‖z₄‖),
    sq_nonneg (‖z₁‖ - ‖z₅‖), sq_nonneg (‖z₁‖ - ‖z₆‖), sq_nonneg (‖z₁‖ - ‖z₇‖),
    sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₂‖ - ‖z₄‖), sq_nonneg (‖z₂‖ - ‖z₅‖),
    sq_nonneg (‖z₂‖ - ‖z₆‖), sq_nonneg (‖z₂‖ - ‖z₇‖), sq_nonneg (‖z₃‖ - ‖z₄‖),
    sq_nonneg (‖z₃‖ - ‖z₅‖), sq_nonneg (‖z₃‖ - ‖z₆‖), sq_nonneg (‖z₃‖ - ‖z₇‖),
    sq_nonneg (‖z₄‖ - ‖z₅‖), sq_nonneg (‖z₄‖ - ‖z₆‖), sq_nonneg (‖z₄‖ - ‖z₇‖),
    sq_nonneg (‖z₅‖ - ‖z₆‖), sq_nonneg (‖z₅‖ - ‖z₇‖), sq_nonneg (‖z₆‖ - ‖z₇‖)]

private lemma norm_one_div_two_pi_le : ‖(1 : ℂ) / (2 * (π : ℂ))‖ ≤ 1 := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)

private lemma inv_norm_quarter_add_I_le (y : ℝ) :
    (‖((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖)⁻¹ ≤ 4 := by
  have h1 : (1 / 4 : ℝ) ≤ ‖((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
    have := Complex.abs_re_le_norm (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this; exact this
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

private lemma inv_norm_neg_quarter_add_I_le (y : ℝ) :
    (‖(-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖)⁻¹ ≤ 4 := by
  have h1 : (1 / 4 : ℝ) ≤ ‖(-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
    have := Complex.abs_re_le_norm ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this; exact this
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

private lemma setIntegral_Ioc_le_interval_symm {a b T₂ : ℝ} (hT₂ : 0 ≤ T₂)
    (hsub : Set.Ioc a b ⊆ Set.Icc (-T₂) T₂) {f : ℝ → ℝ}
    (hfc : Continuous f) (hfnn : ∀ t, 0 ≤ f t) :
    ∫ t in Set.Ioc a b, f t ≤ ∫ t in (-T₂)..T₂, f t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∫ t in Set.Ioc a b, f t ≤ ∫ t in Set.Icc (-T₂) T₂, f t :=
    setIntegral_mono_set (hfc.continuousOn.integrableOn_Icc)
      (Eventually.of_forall hfnn) (Eventually.of_forall fun t ht ↦ hsub ht)
  rwa [MeasureTheory.integral_Icc_eq_integral_Ioc] at h1

private lemma integral_norm_headDiv_shift_sq_le (M : ℕ) (σ ε v T : ℝ)
    (hε : |ε| = 1) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖headDiv M ((σ : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * σ) := by
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
  · simp only [one_mul]
    have h := intervalIntegral.integral_comp_add_right
      (f := fun u : ℝ ↦ ‖headDiv M ((σ : ℂ) + (u : ℂ) * I)‖ ^ 2) v (a := -T) (b := T)
    rw [h]
    have hbd := PaperLib.RiemannZeta.integral_norm_headDiv_sq_le M σ (a := -T + v) (b := T + v)
      (by linarith)
    simpa only [show (T + v - (-T + v)) / 2 = T by ring] using hbd
  · have heq : (fun t : ℝ ↦ ‖headDiv M ((σ : ℂ) + ((-1 * (t + v) : ℝ) : ℂ) * I)‖ ^ 2) =
        fun t : ℝ ↦ ‖headDiv M ((σ : ℂ) + ((-v - t : ℝ) : ℂ) * I)‖ ^ 2 := by
      funext t; congr 2; push_cast; ring_nf
    rw [heq, intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ ‖headDiv M ((σ : ℂ) + (u : ℂ) * I)‖ ^ 2) (-v) (a := -T) (b := T)]
    have hbd := PaperLib.RiemannZeta.integral_norm_headDiv_sq_le M σ (a := -v - T) (b := -v - -T)
      (by linarith)
    simpa only [show (-v - -T - (-v - T)) / 2 = T by ring] using hbd

private lemma exists_integral_norm_tailDiv_shift_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (ε v T : ℝ), 1 ≤ M → |ε| = 1 → 1 ≤ T → T ≤ M →
      ∫ t in (-T)..T, ‖tailDiv M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C * (1 + Real.log M) ^ 3 / (M : ℝ) := by
  set C₀ : ℝ := 2 * (2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5)
  have hθ_lt : (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₀ : 0 < C₀ := by
    dsimp only [C₀]
    exact mul_pos two_pos (div_pos (by norm_num) (pow_pos (sub_pos.mpr hθ_lt) 5))
  refine ⟨C₀, hC₀, fun M ε v T hM hε _hT hTM ↦ ?_⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hint_le :
      ∫ t in (-T)..T, ‖tailDiv M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        (2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5) * (T + (M : ℝ)) *
          (1 + Real.log M) ^ 3 / (M : ℝ) ^ (2 * (3 / 2 : ℝ) - 1) := by
    rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
    · simp only [one_mul]
      have h := intervalIntegral.integral_comp_add_right
        (f := fun u : ℝ ↦ ‖tailDiv M ((3 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2) v (a := -T) (b := T)
      rw [h]
      have hbd := PaperLib.RiemannZeta.integral_norm_tailDiv_sq_le hM (σ := 3 / 2) (by norm_num)
        (a := -T + v) (b := T + v) (by linarith)
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat,
        show (T + v - (-T + v)) / 2 = T by ring] using hbd
    · have heq : (fun t : ℝ ↦ ‖tailDiv M ((3 / 2 : ℂ) + ((-1 * (t + v) : ℝ) : ℂ) * I)‖ ^ 2) =
          fun t : ℝ ↦ ‖tailDiv M ((3 / 2 : ℂ) + ((-v - t : ℝ) : ℂ) * I)‖ ^ 2 := by
        funext t; congr 2; push_cast; ring_nf
      rw [heq, intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ ↦ ‖tailDiv M ((3 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2) (-v) (a := -T) (b := T)]
      have hbd := PaperLib.RiemannZeta.integral_norm_tailDiv_sq_le hM (σ := 3 / 2) (by norm_num)
        (a := -v - T) (b := -v - -T) (by linarith)
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat,
        show (-v - -T - (-v - T)) / 2 = T by ring] using hbd
  refine hint_le.trans ?_
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  have hpow : (M : ℝ) ^ (2 * (3 / 2 : ℝ) - 1) = (M : ℝ) * (M : ℝ) := by
    rw [show 2 * (3 / 2 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
  rw [hpow]
  have hK_nn : 0 ≤ 2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5 := by positivity
  calc (2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5) * (T + (M : ℝ)) *
        (1 + Real.log M) ^ 3 / ((M : ℝ) * (M : ℝ))
      ≤ (2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5) * (2 * (M : ℝ)) *
          (1 + Real.log M) ^ 3 / ((M : ℝ) * (M : ℝ)) := by
        gcongr; linarith
    _ = C₀ * (1 + Real.log M) ^ 3 / (M : ℝ) := by
        dsimp only [C₀]; field_simp [hMpos.ne']

private noncomputable def dyadicJ1 (M : ℕ) (t : ℝ) : ℂ :=
  ∫ y : ℝ,
    ((1 / (2 * (π : ℂ))) * ((M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
      Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
      ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) *
    headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)

private noncomputable def dyadicJ2 (M : ℕ) (t : ℝ) : ℂ :=
  ∫ y : ℝ,
    ((1 / (2 * (π : ℂ))) * ((M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
      Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I))) *
    tailDiv M ((1 / 2 : ℂ) + (t : ℂ) * I + (1 : ℂ) + (y : ℂ) * I)

private noncomputable def dyadicJ3a (M : ℕ) (T₁ t : ℝ) : ℂ :=
  ∫ y : ℝ,
    (if |y| ≤ T₁ / 2 then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0) *
    headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))

private noncomputable def dyadicJ3b (M : ℕ) (T₁ t : ℝ) : ℂ :=
  ∫ y : ℝ,
    (if T₁ / 2 < |y| then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0) *
    headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))

private noncomputable def dyadicJ4 (M : ℕ) (t : ℝ) : ℂ :=
  ∫ y : ℝ,
    ((1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
      (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
      (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
      Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) / ((-1 : ℂ) + (y : ℂ) * I))) *
    tailDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - ((-1 : ℂ) + (y : ℂ) * I))

-- Estimate the terms of the decomposition separately in each dyadic band.
private lemma dyadic_J1_L2_le {T₁ a b : ℝ} {M : ℕ} (hT₁ : 2 ≤ T₁)
    (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hsub : Set.Ioc a b ⊆ Set.Icc (-(2 * T₁)) (2 * T₁))
    (hlog3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ1 M t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ1 M t‖ ^ 2 ≤
      (Real.sqrt π * (16 * Real.exp (1 / 16) ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) * (120 * 432)) *
        T₁ * (Real.log T₁) ^ 4 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  set K₁ : ℝ → ℝ → ℂ := fun _ y ↦
    (1 / (2 * (π : ℂ))) * ((M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
      Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
      ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
  set G₁ : ℝ → ℝ → ℂ := fun t y ↦
    headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)
  have hK1_cont : Continuous (Function.uncurry K₁) :=
    continuous_iff_continuousAt.mpr fun p ↦ by
      have hne : (-(1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I)) p :=
        (Continuous.const_cpow (by fun_prop) (Or.inl hM_ne)).continuousAt
      have h2 : ContinuousAt
          (fun q : ℝ × ℝ ↦ Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I) ^ 2)) p := by
        fun_prop
      exact continuousAt_const.mul ((h1.mul h2).div (by fun_prop) hne)
  have hG1_cont : Continuous (Function.uncurry G₁) :=
    (differentiable_headDiv M).continuous.comp (by fun_prop)
  have hpair := integral_norm_integral_sq_le (a := a) (b := b)
    (A := 4 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)))
    (B := 120 * T₁ * Real.sqrt M * (1 + Real.log M) ^ 3) (m := 0)
    (C_G := (M : ℝ) * (1 + Real.log M)) (K := K₁) (G := G₁) (by positivity)
    hK1_cont.aestronglyMeasurable hG1_cont.aestronglyMeasurable
    (fun t _ ↦ (hK1_cont.comp ((continuous_const (y := t)).prodMk continuous_id)
      ).aestronglyMeasurable)
    (fun _ _ ↦ (hG1_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun _ _ y ↦ by
      dsimp only [K₁]; rw [Real.rpow_zero, mul_one, norm_mul]
      refine (mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [norm_div, norm_mul, div_eq_mul_inv]
      have hMw : ‖(M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ = (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [norm_nat_cpow_eq hM1]; simp
      have hexp : ‖Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2)‖ =
          Real.exp (1 / 16) * Real.exp (-(y ^ 2)) := by
        have hre : (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 / 16 + -(y ^ 2) := by
          simp [sq, Complex.mul_re]; ring
        rw [Complex.norm_exp, hre, Real.exp_add]
      have hinv := inv_norm_neg_quarter_add_I_le y
      rw [hMw, hexp]
      calc (M : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.exp (1 / 16) * Real.exp (-(y ^ 2))) *
            (‖(-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖)⁻¹
          ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.exp (1 / 16) * Real.exp (-(y ^ 2))) * 4 := by gcongr
        _ = 4 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(y ^ 2)) := by ring)
    (fun _ _ _ ↦ by dsimp only [G₁]; exact norm_headDiv_le_of_re_nonneg hM1 (by simp; norm_num))
    (fun y ↦ by
      have h1 := setIntegral_Ioc_le_interval_symm (f := fun t : ℝ ↦ ‖G₁ t y‖ ^ 2) (by linarith)
        hsub ((hG1_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
        (fun _ ↦ sq_nonneg _)
      have h2 := integral_norm_headDiv_shift_sq_le M (1 / 4) 1 y (2 * T₁) (by norm_num)
        (by linarith)
      have heq : ∀ t : ℝ, G₁ t y =
          headDiv M (((1 / 4 : ℝ) : ℂ) + (((1 : ℝ) * (t + y) : ℝ) : ℂ) * I) := fun t ↦ by
        dsimp only [G₁]; congr 1; push_cast; ring
      simp_rw [← heq] at h2
      have hsum_eq : ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * (1 / 4 : ℝ)) =
          ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / Real.sqrt n :=
        sum_congr rfl fun n _ ↦ by
          rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      rw [hsum_eq] at h2
      refine h1.trans (h2.trans ?_)
      calc 10 * (2 * T₁ + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / Real.sqrt n
          ≤ 10 * (6 * T₁) * (2 * Real.sqrt M * (1 + Real.log M) ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
              (sum_divCount_sq_div_sqrt_le M hM1) (sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ = 120 * T₁ * Real.sqrt M * (1 + Real.log M) ^ 3 := by ring)
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hpowM : ((M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * Real.sqrt M = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
      ← Real.rpow_add hM_pos]
    norm_num
  have hI0_nn : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2)) :=
    integral_nonneg fun _ ↦ by positivity
  rw [show (2 : ℝ) * 0 = 0 by norm_num]
  calc Real.sqrt π * (4 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
        (120 * T₁ * Real.sqrt M * (1 + Real.log M) ^ 3)
      = Real.sqrt π * (16 * Real.exp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          (((M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * Real.sqrt M) *
          (120 * T₁ * (1 + Real.log M) ^ 3) := by ring
    _ = Real.sqrt π * (16 * Real.exp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          (120 * T₁ * (1 + Real.log M) ^ 3) := by rw [hpowM, mul_one]
    _ ≤ Real.sqrt π * (16 * Real.exp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          (120 * T₁ * (432 * (Real.log T₁) ^ 4)) := by gcongr
    _ = _ := by ring

private lemma dyadic_J2_L2_le {C_tail T₁ a b : ℝ} {M : ℕ} (hC_tail : 0 < C_tail)
    (htail_L2 : ∀ (M : ℕ) (ε v T : ℝ), 1 ≤ M → |ε| = 1 → 1 ≤ T → T ≤ (M : ℝ) →
      ∫ t in (-T)..T, ‖tailDiv M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C_tail * (1 + Real.log M) ^ 3 / (M : ℝ))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (hT₁_le_M : 2 * T₁ ≤ (M : ℝ)) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hsub : Set.Ioc a b ⊆ Set.Icc (-(2 * T₁)) (2 * T₁))
    (hlog3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ2 M t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ2 M t‖ ^ 2 ≤
      (Real.sqrt π * (Real.exp 1) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) * (4 * 432 * C_tail)) *
        T₁ * (Real.log T₁) ^ 4 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  set K₂ : ℝ → ℝ → ℂ := fun _ y ↦
    (1 / (2 * (π : ℂ))) * ((M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
      Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I))
  set G₂ : ℝ → ℝ → ℂ := fun t y ↦
    tailDiv M ((1 / 2 : ℂ) + (t : ℂ) * I + (1 : ℂ) + (y : ℂ) * I)
  set C_t32 : ℝ := ∑' n : ℕ, (divCount n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hK2_cont : Continuous (Function.uncurry K₂) :=
    continuous_iff_continuousAt.mpr fun p ↦ by
      have hne : (1 : ℂ) + (p.2 : ℂ) * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ (M : ℂ) ^ ((1 : ℂ) + (q.2 : ℂ) * I)) p :=
        (Continuous.const_cpow (by fun_prop) (Or.inl hM_ne)).continuousAt
      have h2 : ContinuousAt
          (fun q : ℝ × ℝ ↦ Complex.exp (((1 : ℂ) + (q.2 : ℂ) * I) ^ 2)) p := by fun_prop
      exact continuousAt_const.mul ((h1.mul h2).div (by fun_prop) hne)
  have hG2_cont : Continuous (Function.uncurry G₂) := by
    have heq : Function.uncurry G₂ = fun p : ℝ × ℝ ↦
        (riemannZeta ((1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I)) ^ 2 -
          headDiv M ((1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I) := funext fun p ↦ by
      dsimp only [Function.uncurry, G₂]
      have hre : 1 < ((1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I).re := by simp
      linear_combination -(riemannZeta_sq_eq_headDiv_add_tailDiv M hre)
    rw [heq]
    have hζ : Continuous (fun p : ℝ × ℝ ↦
        riemannZeta ((1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun p ↦ by
        have hne : (1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I ≠ 1 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun q : ℝ × ℝ ↦ (1 / 2 : ℂ) + (q.1 : ℂ) * I + (1 : ℂ) + (q.2 : ℂ) * I)
          (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
    exact (hζ.pow 2).sub ((differentiable_headDiv M).continuous.comp (by fun_prop))
  have hpair := integral_norm_integral_sq_le (a := a) (b := b)
    (A := (M : ℝ) * Real.exp 1) (B := C_tail * (1 + Real.log M) ^ 3 / (M : ℝ)) (m := 0)
    (C_G := C_t32) (K := K₂) (G := G₂) (by positivity)
    hK2_cont.aestronglyMeasurable hG2_cont.aestronglyMeasurable
    (fun t _ ↦ (hK2_cont.comp ((continuous_const (y := t)).prodMk continuous_id)
      ).aestronglyMeasurable)
    (fun _ _ ↦ (hG2_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun _ _ y ↦ by
      dsimp only [K₂]; rw [Real.rpow_zero, mul_one, norm_mul]
      refine (mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [norm_div, norm_mul]
      have hMw : ‖(M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I)‖ = (M : ℝ) := by
        rw [norm_nat_cpow_eq hM1, show ((1 : ℂ) + (y : ℂ) * I).re = 1 by simp, Real.rpow_one]
      have hexp : ‖Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2)‖ =
          Real.exp 1 * Real.exp (-(y ^ 2)) := by
        have hre : (((1 : ℂ) + (y : ℂ) * I) ^ 2).re = 1 + -(y ^ 2) := by
          simp [sq, Complex.mul_re]; ring
        rw [Complex.norm_exp, hre, Real.exp_add]
      have hden : 1 ≤ ‖(1 : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.abs_re_le_norm ((1 : ℂ) + (y : ℂ) * I)
      rw [hMw, hexp]
      exact (div_le_self (by positivity) hden).trans_eq (by ring))
    (fun _ _ _ ↦ by dsimp only [G₂]; exact norm_tailDiv_le M (by norm_num) (by simp; norm_num))
    (fun y ↦ by
      have h1 := setIntegral_Ioc_le_interval_symm (f := fun t : ℝ ↦ ‖G₂ t y‖ ^ 2) (by linarith)
        hsub ((hG2_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
        (fun _ ↦ sq_nonneg _)
      have h2 := htail_L2 M 1 y (2 * T₁) hM1 (by norm_num) (by linarith) hT₁_le_M
      have heq : ∀ t : ℝ, G₂ t y =
          tailDiv M ((3 / 2 : ℂ) + (((1 : ℝ) * (t + y) : ℝ) : ℂ) * I) := fun t ↦ by
        dsimp only [G₂]; congr 1; push_cast; ring
      simp_rw [← heq] at h2
      exact h1.trans h2)
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hI0_nn : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2)) :=
    integral_nonneg fun _ ↦ by positivity
  rw [show (2 : ℝ) * 0 = 0 by norm_num]
  calc Real.sqrt π * ((M : ℝ) * Real.exp 1) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
        (C_tail * (1 + Real.log M) ^ 3 / (M : ℝ))
      = Real.sqrt π * (Real.exp 1) ^ 2 *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          C_tail * (M : ℝ) * (1 + Real.log M) ^ 3 := by
        field_simp [hM_pos.ne']
    _ ≤ Real.sqrt π * (Real.exp 1) ^ 2 *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          C_tail * (4 * T₁) * (432 * (Real.log T₁) ^ 4) := by gcongr
    _ = _ := by ring

private lemma continuous_K3_base {M : ℕ} (hM1 : 1 ≤ M) :
    Continuous (fun p : ℝ × ℝ ↦
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (p.1 : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I))) := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hmem : (1 / 2 : ℂ) + (p.1 : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I ∈
      {z : ℂ | z.re < 1} := by simp; norm_num
  have hne : ((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have h1 := (ContinuousAt.comp (g := chiFactor)
    (f := fun q : ℝ × ℝ ↦ (1 / 2 : ℂ) + (q.1 : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I)
    ((differentiableOn_chiFactor _ hmem).differentiableAt (hopen.mem_nhds hmem)).continuousAt
    (by fun_prop)).pow 2
  have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I)) p :=
    (Continuous.const_cpow (by fun_prop) (Or.inl hM_ne)).continuousAt
  have h3 : ContinuousAt
      (fun q : ℝ × ℝ ↦ Complex.exp ((((1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I) ^ 2)) p := by fun_prop
  exact continuousAt_const.mul (((h1.mul h2).mul h3).div (by fun_prop) hne)

private lemma dyadic_J3a_kernel_le {Cχ T₁ t y : ℝ} {M : ℕ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁) (ht_ge : T₁ ≤ |t|) :
    ‖if |y| ≤ T₁ / 2 then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0‖ ≤
      16 * Cχ ^ 2 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)) *
        (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  rw [Real.rpow_zero, mul_one]; split_ifs with hy
  · set z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I
    have hzim : T₁ / 2 ≤ |z.im| := by
      rw [show z.im = t + y by simp [z]]
      have := abs_add_le (t + y) (-y); rw [show t + y + -y = t by ring, abs_neg] at this
      linarith
    have h1z : (M : ℝ) / 8 ≤ 1 + |z.im| := by linarith
    have hchi_le : ‖(chiFactor z) ^ 2‖ ≤ 4 * Cχ ^ 2 / Real.sqrt M := by
      rw [norm_pow]
      have h := hχ_bd z (by simp [z]; norm_num) (by simp [z]; norm_num)
      rw [show (1 / 2 : ℝ) - z.re = -(1 / 4 : ℝ) by simp [z]] at h
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow, ← Real.rpow_natCast ((1 + |z.im|) ^ _), ← Real.rpow_mul (by positivity),
        show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow] at hsq
      have hinv_z : (Real.sqrt (1 + |z.im|))⁻¹ ≤ (Real.sqrt ((M : ℝ) / 8))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt h1z)
      have hsq8 : (Real.sqrt ((M : ℝ) / 8))⁻¹ ≤ 4 / Real.sqrt M := by
        rw [Real.sqrt_div hM_pos.le, inv_div]
        have h8 : Real.sqrt 8 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact div_le_div_of_nonneg_right h8 (Real.sqrt_nonneg _)
      calc ‖chiFactor z‖ ^ 2 ≤ Cχ ^ 2 * (Real.sqrt (1 + |z.im|))⁻¹ := hsq
        _ ≤ Cχ ^ 2 * (4 / Real.sqrt M) :=
            mul_le_mul_of_nonneg_left (hinv_z.trans hsq8) (sq_nonneg Cχ)
        _ = 4 * Cχ ^ 2 / Real.sqrt M := by ring
    have hMw : ‖(M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ = (M : ℝ) ^ (1 / 4 : ℝ) := by
      rw [norm_nat_cpow_eq hM1]; simp
    have hexp : ‖Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2)‖ =
        Real.exp (1 / 16) * Real.exp (-(y ^ 2)) := by
      have hre : ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 / 16 + -(y ^ 2) := by
        simp [sq, Complex.mul_re]; ring
      rw [Complex.norm_exp, hre, Real.exp_add]
    have hinv := inv_norm_quarter_add_I_le y
    have hM_comb : (M : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt M = (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hM_pos]; norm_num
    rw [norm_mul]
    refine (mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
    rw [norm_div, norm_mul, norm_mul, hMw, hexp, div_eq_mul_inv]
    have h1 : ‖(chiFactor z) ^ 2‖ * (M : ℝ) ^ (1 / 4 : ℝ) *
        (Real.exp (1 / 16) * Real.exp (-(y ^ 2))) ≤
        (4 * Cχ ^ 2 / Real.sqrt M) * (M : ℝ) ^ (1 / 4 : ℝ) *
        (Real.exp (1 / 16) * Real.exp (-(y ^ 2))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hchi_le (by positivity)) (by positivity)
    calc ‖(chiFactor z) ^ 2‖ * (M : ℝ) ^ (1 / 4 : ℝ) *
          (Real.exp (1 / 16) * Real.exp (-(y ^ 2))) *
          (‖((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖)⁻¹
        ≤ (4 * Cχ ^ 2 / Real.sqrt M) * (M : ℝ) ^ (1 / 4 : ℝ) *
            (Real.exp (1 / 16) * Real.exp (-(y ^ 2))) * 4 :=
          mul_le_mul h1 hinv (by positivity) (by positivity)
      _ = 16 * Cχ ^ 2 * Real.exp (1 / 16) * ((M : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt M) *
            Real.exp (-(y ^ 2)) := by ring
      _ = 16 * Cχ ^ 2 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)) *
            Real.exp (-(y ^ 2)) := by rw [hM_comb]
  · rw [norm_zero]; positivity

private lemma dyadic_J3a_L2_le {Cχ T₁ a b : ℝ} {M : ℕ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hshell : ∀ t ∈ Set.Ioc a b, T₁ ≤ |t| ∧ |t| ≤ 2 * T₁)
    (hlog3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ3a M T₁ t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ3a M T₁ t‖ ^ 2 ≤
      (Real.sqrt π * (256 * Cχ ^ 4 * Real.exp (1 / 16) ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) * (120 * 432)) *
        T₁ * (Real.log T₁) ^ 4 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  have hsub : Set.Ioc a b ⊆ Set.Icc (-(2 * T₁)) (2 * T₁) := fun t ht ↦ abs_le.mp (hshell t ht).2
  set K₃a : ℝ → ℝ → ℂ := fun t y ↦
    if |y| ≤ T₁ / 2 then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0
  set G₃ : ℝ → ℝ → ℂ := fun t y ↦
    headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
  have hK3_base := continuous_K3_base hM1
  have hG3_cont : Continuous (Function.uncurry G₃) :=
    (differentiable_headDiv M).continuous.comp (by fun_prop)
  have hm_prod : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ T₁ / 2} :=
    measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const
  have hK3a_meas : AEStronglyMeasurable (Function.uncurry K₃a)
      ((volume.restrict (Set.Ioc a b)).prod volume) :=
    (hK3_base.aestronglyMeasurable.indicator hm_prod).congr (Eventually.of_forall fun _ ↦ rfl)
  have hK3a_meas_t : ∀ t ∈ Set.Ioc a b, AEStronglyMeasurable (K₃a t) volume := fun t _ ↦ by
    have hm : MeasurableSet {y : ℝ | |y| ≤ T₁ / 2} :=
      measurableSet_le continuous_abs.measurable measurable_const
    exact ((hK3_base.comp (continuous_const.prodMk continuous_id)
      ).aestronglyMeasurable.indicator hm).congr (Eventually.of_forall fun _ ↦ rfl)
  have hpair := integral_norm_integral_sq_le (a := a) (b := b)
    (A := 16 * Cχ ^ 2 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)))
    (B := 120 * T₁ * Real.sqrt M * (1 + Real.log M) ^ 3) (m := 0)
    (C_G := (M : ℝ) * (1 + Real.log M)) (K := K₃a) (G := G₃) (by positivity)
    hK3a_meas hG3_cont.aestronglyMeasurable hK3a_meas_t
    (fun _ _ ↦ (hG3_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t ht y ↦ dyadic_J3a_kernel_le hCχ hχ_bd hM1 hM_le_T₁ (hshell t ht).1)
    (fun _ _ _ ↦ by dsimp only [G₃]; exact norm_headDiv_le_of_re_nonneg hM1 (by simp; norm_num))
    (fun y ↦ by
      have h1 := setIntegral_Ioc_le_interval_symm (f := fun t : ℝ ↦ ‖G₃ t y‖ ^ 2) (by linarith)
        hsub ((hG3_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
        (fun _ ↦ sq_nonneg _)
      have h2 := integral_norm_headDiv_shift_sq_le M (1 / 4) (-1) y (2 * T₁) (by norm_num)
        (by linarith)
      have heq : ∀ t : ℝ, G₃ t y =
          headDiv M (((1 / 4 : ℝ) : ℂ) + (((-1 : ℝ) * (t + y) : ℝ) : ℂ) * I) := fun t ↦ by
        dsimp only [G₃]; congr 1; push_cast; ring
      simp_rw [← heq] at h2
      have hsum_eq : ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * (1 / 4 : ℝ)) =
          ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / Real.sqrt n :=
        sum_congr rfl fun n _ ↦ by
          rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      rw [hsum_eq] at h2
      refine h1.trans (h2.trans ?_)
      calc 10 * (2 * T₁ + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / Real.sqrt n
          ≤ 10 * (6 * T₁) * (2 * Real.sqrt M * (1 + Real.log M) ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
              (sum_divCount_sq_div_sqrt_le M hM1) (sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ = 120 * T₁ * Real.sqrt M * (1 + Real.log M) ^ 3 := by ring)
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hpowM : ((M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * Real.sqrt M = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
      ← Real.rpow_add hM_pos]
    norm_num
  have hI0_nn : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2)) :=
    integral_nonneg fun _ ↦ by positivity
  rw [show (2 : ℝ) * 0 = 0 by norm_num]
  calc Real.sqrt π * (16 * Cχ ^ 2 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
        (120 * T₁ * Real.sqrt M * (1 + Real.log M) ^ 3)
      = Real.sqrt π * (256 * Cχ ^ 4 * Real.exp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          (((M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * Real.sqrt M) *
          (120 * T₁ * (1 + Real.log M) ^ 3) := by ring
    _ = Real.sqrt π * (256 * Cχ ^ 4 * Real.exp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          (120 * T₁ * (1 + Real.log M) ^ 3) := by rw [hpowM, mul_one]
    _ ≤ Real.sqrt π * (256 * Cχ ^ 4 * Real.exp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          (120 * T₁ * (432 * (Real.log T₁) ^ 4)) := by gcongr
    _ = _ := by ring

private lemma dyadic_J3b_term_le {Cχ T₁ t y : ℝ} {M : ℕ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hlogM_le : 1 + Real.log M ≤ 6 * Real.log T₁) :
    ‖(if T₁ / 2 < |y| then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0) *
      headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
      (4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128) * Real.exp (-(1 / 2) * y ^ 2) := by
  split_ifs with hy
  · set z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I
    have hchi_le : ‖(chiFactor z) ^ 2‖ ≤ Cχ ^ 2 := by
      rw [norm_pow]
      have h := hχ_bd z (by simp [z]; norm_num) (by simp [z]; norm_num)
      rw [show (1 / 2 : ℝ) - z.re = -(1 / 4 : ℝ) by simp [z]] at h
      exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_of_le_one_right hCχ.le
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z.im])
          (by norm_num)))) 2
    have hMw : ‖(M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 4 * T₁ := by
      rw [norm_nat_cpow_eq hM1, show (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I).re = 1 / 4 by simp]
      exact ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM1)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)).trans hM_le_T₁
    have hhead : ‖headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) -
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ 48 * T₁ ^ 2 := by
      have hlogT : Real.log T₁ ≤ T₁ := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T₁); linarith
      have h1 : 1 + Real.log M ≤ 12 * T₁ := by linarith
      exact (norm_headDiv_le_of_re_nonneg hM1 (by simp; norm_num)).trans (by nlinarith)
    have hexp_y : ‖Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2)‖ ≤
        Real.exp (1 / 16) * Real.exp (-(T₁ ^ 2 / 8)) * Real.exp (-(1 / 2) * y ^ 2) := by
      have hre : ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 / 16 - y ^ 2 := by
        simp [sq, Complex.mul_re]; ring
      rw [Complex.norm_exp, hre, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hy2 : (T₁ / 2) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (by linarith) hy.le 2
      rw [sq_abs] at hy2; nlinarith
    have hinv := inv_norm_quarter_add_I_le y
    have hT3exp : T₁ ^ 3 * Real.exp (-(T₁ ^ 2 / 8)) ≤ 128 := by
      have h1 := Real.pow_div_factorial_le_exp (T₁ ^ 2 / 8) (by positivity) 2
      norm_num [Nat.factorial] at h1
      have h2 : T₁ ^ 4 / 128 ≤ Real.exp (T₁ ^ 2 / 8) := by nlinarith
      have h3 : T₁ ^ 3 ≤ T₁ ^ 4 := by nlinarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    rw [norm_mul, norm_mul]
    have hfac : ‖(1 : ℂ) / (2 * (π : ℂ))‖ *
        ‖(chiFactor z) ^ 2 * (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
          (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        1 * (Cχ ^ 2 * (4 * T₁) *
          (Real.exp (1 / 16) * Real.exp (-(T₁ ^ 2 / 8)) *
            Real.exp (-(1 / 2) * y ^ 2)) * 4) := by
      refine mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one
      rw [norm_div, norm_mul, norm_mul, div_eq_mul_inv]
      have h12 := mul_le_mul hchi_le hMw (norm_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 hexp_y (norm_nonneg _) (by positivity)
      exact mul_le_mul h123 hinv (by positivity) (by positivity)
    calc ‖(1 : ℂ) / (2 * (π : ℂ))‖ *
          ‖(chiFactor z) ^ 2 * (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
            Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
            (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ *
          ‖headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))‖
        ≤ (1 * (Cχ ^ 2 * (4 * T₁) *
            (Real.exp (1 / 16) * Real.exp (-(T₁ ^ 2 / 8)) * Real.exp (-(1 / 2) * y ^ 2)) *
            4)) * (48 * T₁ ^ 2) :=
          mul_le_mul hfac hhead (norm_nonneg _) (by positivity)
      _ = 4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 *
            (T₁ ^ 3 * Real.exp (-(T₁ ^ 2 / 8))) * Real.exp (-(1 / 2) * y ^ 2) := by ring
      _ ≤ 4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128 * Real.exp (-(1 / 2) * y ^ 2) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hT3exp (by positivity)) (by positivity)
  · rw [zero_mul, norm_zero]; positivity

private lemma dyadic_J3b_L2_le {Cχ T₁ a b : ℝ} {M : ℕ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hab : a ≤ b) (hlen : b - a ≤ 4 * T₁)
    (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hlogM_le : 1 + Real.log M ≤ 6 * Real.log T₁)
    (h1_le_log4 : 1 ≤ 16 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ3b M T₁ t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ^ 2 ≤
      (64 * (4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128 * Real.sqrt (2 * π)) ^ 2) *
        T₁ * (Real.log T₁) ^ 4 := by
  set K₃b : ℝ → ℝ → ℂ := fun t y ↦
    if T₁ / 2 < |y| then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0
  set G₃ : ℝ → ℝ → ℂ := fun t y ↦
    headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
  have hK3_base := continuous_K3_base hM1
  have hG3_cont : Continuous (Function.uncurry G₃) :=
    (differentiable_headDiv M).continuous.comp (by fun_prop)
  set C3b_pt : ℝ := 4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128 * Real.sqrt (2 * π)
  have hpt3b : ∀ t ∈ Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ≤ C3b_pt := fun t _ ↦ by
    have hg_int : Integrable (fun y : ℝ ↦ Real.exp (-(1 / 2) * y ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    have hg_val : ∫ y : ℝ, Real.exp (-(1 / 2) * y ^ 2) = Real.sqrt (2 * π) := by
      rw [integral_gaussian (1 / 2 : ℝ)]; congr 1; ring
    have hterm : ∀ y : ℝ, ‖K₃b t y * G₃ t y‖ ≤
        (4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128) * Real.exp (-(1 / 2) * y ^ 2) := fun y ↦
      dyadic_J3b_term_le hCχ hχ_bd hT₁ hM1 hM_le_T₁ hlogM_le
    have hK3b_meas_t : AEStronglyMeasurable (fun y : ℝ ↦ K₃b t y * G₃ t y) volume := by
      have hm : MeasurableSet {y : ℝ | T₁ / 2 < |y|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hK : AEStronglyMeasurable (K₃b t) volume :=
        ((hK3_base.comp (continuous_const.prodMk continuous_id)
          ).aestronglyMeasurable.indicator hm).congr (Eventually.of_forall fun _ ↦ rfl)
      exact hK.mul (hG3_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hint_t : Integrable (fun y : ℝ ↦ K₃b t y * G₃ t y) :=
      (hg_int.const_mul _).mono' hK3b_meas_t (Eventually.of_forall hterm)
    calc ‖dyadicJ3b M T₁ t‖ ≤ ∫ y : ℝ, ‖K₃b t y * G₃ t y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128) *
            Real.exp (-(1 / 2) * y ^ 2) :=
          integral_mono hint_t.norm (hg_int.const_mul _) hterm
      _ = C3b_pt := by rw [integral_const_mul, hg_val]
  have hm_prod : MeasurableSet {p : ℝ × ℝ | T₁ / 2 < |p.2|} :=
    measurableSet_lt measurable_const (continuous_abs.comp continuous_snd).measurable
  have hK3b_meas : AEStronglyMeasurable (Function.uncurry K₃b)
      ((volume.restrict (Set.Ioc a b)).prod volume) :=
    (hK3_base.aestronglyMeasurable.indicator hm_prod).congr (Eventually.of_forall fun _ ↦ rfl)
  have hI6b : IntegrableOn (fun t : ℝ ↦ ‖dyadicJ3b M T₁ t‖ ^ 2) (Set.Ioc a b) := by
    refine (integrableOn_const (C := C3b_pt ^ 2) (by simp)).mono' ?_ ?_
    · exact ((hK3b_meas.mul hG3_cont.aestronglyMeasurable).integral_prod_right').norm.pow 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpt3b t ht) 2
  refine ⟨hI6b, ?_⟩
  have hle_c : ∫ t in Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ^ 2 ≤ ∫ _t in Set.Ioc a b, C3b_pt ^ 2 :=
    integral_mono_ae hI6b (integrableOn_const (by simp))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        pow_le_pow_left₀ (norm_nonneg _) (hpt3b t ht) 2)
  have hconst : ∫ _t in Set.Ioc a b, C3b_pt ^ 2 = (b - a) * C3b_pt ^ 2 := by
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst] at hle_c
  refine hle_c.trans ?_
  calc (b - a) * C3b_pt ^ 2 ≤ (4 * T₁) * C3b_pt ^ 2 :=
        mul_le_mul_of_nonneg_right hlen (sq_nonneg _)
    _ = 4 * C3b_pt ^ 2 * T₁ * 1 := by ring
    _ ≤ 4 * C3b_pt ^ 2 * T₁ * (16 * (Real.log T₁) ^ 4) :=
        mul_le_mul_of_nonneg_left h1_le_log4 (by positivity)
    _ = _ := by dsimp only [C3b_pt]; ring

private lemma dyadic_J4_L2_le {C_tail Cχ T₁ a b : ℝ} {M : ℕ}
    (hC_tail : 0 < C_tail) (hCχ : 0 < Cχ)
    (htail_L2 : ∀ (M : ℕ) (ε v T : ℝ), 1 ≤ M → |ε| = 1 → 1 ≤ T → T ≤ (M : ℝ) →
      ∫ t in (-T)..T, ‖tailDiv M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C_tail * (1 + Real.log M) ^ 3 / (M : ℝ))
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (hT₁_le_M : 2 * T₁ ≤ (M : ℝ))
    (hshell : ∀ t ∈ Set.Ioc a b, T₁ ≤ |t| ∧ |t| ≤ 2 * T₁)
    (hlog3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ4 M t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ4 M t‖ ^ 2 ≤
      (Real.sqrt π * (25 * Cχ ^ 4 * Real.exp 1 ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) * (432 * C_tail)) *
        T₁ * (Real.log T₁) ^ 4 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  have hsub : Set.Ioc a b ⊆ Set.Icc (-(2 * T₁)) (2 * T₁) := fun t ht ↦ abs_le.mp (hshell t ht).2
  set K₄ : ℝ → ℝ → ℂ := fun t y ↦
    (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
      (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
      (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
      Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) / ((-1 : ℂ) + (y : ℂ) * I))
  set G₄ : ℝ → ℝ → ℂ := fun t y ↦
    tailDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - ((-1 : ℂ) + (y : ℂ) * I))
  set C_t32 : ℝ := ∑' n : ℕ, (divCount n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hK4_cont : Continuous (Function.uncurry K₄) :=
    continuous_iff_continuousAt.mpr fun p ↦ by
      have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
      have hmem : (1 / 2 : ℂ) + (p.1 : ℂ) * I + (-1 : ℂ) + (p.2 : ℂ) * I ∈
          {z : ℂ | z.re < 1} := by simp; norm_num
      have hne : (-1 : ℂ) + (p.2 : ℂ) * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      have h1 := (ContinuousAt.comp (g := chiFactor)
        (f := fun q : ℝ × ℝ ↦ (1 / 2 : ℂ) + (q.1 : ℂ) * I + (-1 : ℂ) + (q.2 : ℂ) * I)
        ((differentiableOn_chiFactor _ hmem).differentiableAt (hopen.mem_nhds hmem)).continuousAt
        (by fun_prop)).pow 2
      have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ (M : ℂ) ^ ((-1 : ℂ) + (q.2 : ℂ) * I)) p :=
        (Continuous.const_cpow (by fun_prop) (Or.inl hM_ne)).continuousAt
      have h3 : ContinuousAt
          (fun q : ℝ × ℝ ↦ Complex.exp (((-1 : ℂ) + (q.2 : ℂ) * I) ^ 2)) p := by fun_prop
      exact continuousAt_const.mul (((h1.mul h2).mul h3).div (by fun_prop) hne)
  have hG4_cont : Continuous (Function.uncurry G₄) := by
    have heq : Function.uncurry G₄ = fun p : ℝ × ℝ ↦
        (riemannZeta (1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 -
          headDiv M (1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I)) :=
      funext fun p ↦ by
        dsimp only [Function.uncurry, G₄]
        have hre : 1 < (1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I)).re := by
          simp; norm_num
        linear_combination -(riemannZeta_sq_eq_headDiv_add_tailDiv M hre)
    rw [heq]
    have hζ : Continuous (fun p : ℝ × ℝ ↦
        riemannZeta (1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I))) :=
      continuous_iff_continuousAt.mpr fun p ↦ by
        have hne : 1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I) ≠ 1 :=
          fun h0 ↦ by
            have := congrArg Complex.re h0
            simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.div_ofNat_re,
              Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
              Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re] at this
            norm_num at this
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun q : ℝ × ℝ ↦ 1 - ((1 / 2 : ℂ) + (q.1 : ℂ) * I) - ((-1 : ℂ) + (q.2 : ℂ) * I))
          (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
    exact (hζ.pow 2).sub ((differentiable_headDiv M).continuous.comp (by fun_prop))
  have hpair := integral_norm_integral_sq_le (a := a) (b := b)
    (A := 5 * Cχ ^ 2 * Real.exp 1 * T₁) (B := C_tail * (1 + Real.log M) ^ 3 / (M : ℝ)) (m := 2)
    (C_G := C_t32) (K := K₄) (G := G₄) (by positivity)
    hK4_cont.aestronglyMeasurable hG4_cont.aestronglyMeasurable
    (fun _ _ ↦ (hK4_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun _ _ ↦ (hG4_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t ht y ↦ by
      dsimp only [K₄]
      set z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + (-1 : ℂ) + (y : ℂ) * I
      have hchi_le : ‖(chiFactor z) ^ 2‖ ≤ 9 * Cχ ^ 2 * T₁ ^ 2 * (1 + |y|) ^ (2 : ℝ) := by
        rw [norm_pow]
        have h := hχ_bd z (by simp [z]; norm_num) (by simp [z]; norm_num)
        rw [show (1 / 2 : ℝ) - z.re = 1 by simp [z], Real.rpow_one] at h
        have h1z : 1 + |z.im| ≤ (3 * T₁) * (1 + |y|) := by
          rw [show z.im = t + y by simp [z]]
          have h1 := abs_add_le t y
          have h2 := (hshell t ht).2
          nlinarith [abs_nonneg y]
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (h.trans (mul_le_mul_of_nonneg_left h1z hCχ.le)) 2
        rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_two (1 + |y|)] at hsq
        nlinarith
      have hMw : ‖(M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I)‖ ≤ (2 * T₁)⁻¹ := by
        rw [norm_nat_cpow_eq hM1, show ((-1 : ℂ) + (y : ℂ) * I).re = -1 by simp,
          Real.rpow_neg_one]
        exact inv_anti₀ (by linarith) hT₁_le_M
      have hexp : ‖Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2)‖ =
          Real.exp 1 * Real.exp (-(y ^ 2)) := by
        have hre : (((-1 : ℂ) + (y : ℂ) * I) ^ 2).re = 1 + -(y ^ 2) := by
          simp [sq, Complex.mul_re]; ring
        rw [Complex.norm_exp, hre, Real.exp_add]
      have hden : 1 ≤ ‖(-1 : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.abs_re_le_norm ((-1 : ℂ) + (y : ℂ) * I)
      have hprod : (9 * Cχ ^ 2 * T₁ ^ 2 * (1 + |y|) ^ (2 : ℝ)) * (2 * T₁)⁻¹ ≤
          5 * Cχ ^ 2 * T₁ * (1 + |y|) ^ (2 : ℝ) := by
        have heq : (9 * Cχ ^ 2 * T₁ ^ 2 * (1 + |y|) ^ (2 : ℝ)) * (2 * T₁)⁻¹ =
            (9 / 2) * Cχ ^ 2 * T₁ * (1 + |y|) ^ (2 : ℝ) := by
          field_simp [(by linarith : T₁ ≠ 0)]
        rw [heq]; have hnn : 0 ≤ Cχ ^ 2 * T₁ * (1 + |y|) ^ (2 : ℝ) := by positivity
        linarith
      rw [norm_mul]
      refine (mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [norm_div, norm_mul, norm_mul, hexp]
      calc ‖(chiFactor z) ^ 2‖ * ‖(M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I)‖ *
            (Real.exp 1 * Real.exp (-(y ^ 2))) / ‖(-1 : ℂ) + (y : ℂ) * I‖
          ≤ ‖(chiFactor z) ^ 2‖ * ‖(M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I)‖ *
              (Real.exp 1 * Real.exp (-(y ^ 2))) := div_le_self (by positivity) hden
        _ ≤ (9 * Cχ ^ 2 * T₁ ^ 2 * (1 + |y|) ^ (2 : ℝ)) * (2 * T₁)⁻¹ *
              (Real.exp 1 * Real.exp (-(y ^ 2))) := by gcongr
        _ ≤ (5 * Cχ ^ 2 * T₁ * (1 + |y|) ^ (2 : ℝ)) *
              (Real.exp 1 * Real.exp (-(y ^ 2))) :=
            mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = 5 * Cχ ^ 2 * Real.exp 1 * T₁ * (1 + |y|) ^ (2 : ℝ) * Real.exp (-(y ^ 2)) := by ring)
    (fun _ _ _ ↦ by dsimp only [G₄]; exact norm_tailDiv_le M (by norm_num) (by simp; norm_num))
    (fun y ↦ by
      have h1 := setIntegral_Ioc_le_interval_symm (f := fun t : ℝ ↦ ‖G₄ t y‖ ^ 2) (by linarith)
        hsub ((hG4_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
        (fun _ ↦ sq_nonneg _)
      have h2 := htail_L2 M (-1) y (2 * T₁) hM1 (by norm_num) (by linarith) hT₁_le_M
      have heq : ∀ t : ℝ, G₄ t y =
          tailDiv M ((3 / 2 : ℂ) + (((-1 : ℝ) * (t + y) : ℝ) : ℂ) * I) := fun t ↦ by
        dsimp only [G₄]; congr 1; push_cast; ring
      simp_rw [← heq] at h2
      exact h1.trans h2)
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hI4_nn : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2)) :=
    integral_nonneg fun _ ↦ by positivity
  rw [show (2 : ℝ) * 2 = 4 by norm_num]
  have hT_div : T₁ ^ 2 / (M : ℝ) ≤ T₁ := by rw [div_le_iff₀ hM_pos]; nlinarith
  calc Real.sqrt π * (5 * Cχ ^ 2 * Real.exp 1 * T₁) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) *
        (C_tail * (1 + Real.log M) ^ 3 / (M : ℝ))
      = Real.sqrt π * (25 * Cχ ^ 4 * Real.exp 1 ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) * C_tail *
          (T₁ ^ 2 / (M : ℝ)) * (1 + Real.log M) ^ 3 := by ring
    _ ≤ Real.sqrt π * (25 * Cχ ^ 4 * Real.exp 1 ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) * C_tail *
          T₁ * (432 * (Real.log T₁) ^ 4) := by gcongr
    _ = _ := by ring

private lemma dyadic_pointwise_bound {C_res Cχ T₁ t : ℝ} {M : ℕ}
    (hC_res : 0 < C_res) (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (ht_lo : T₁ ≤ |t|) (ht_hi : |t| ≤ 2 * T₁)
    (hdecomp : ∀ (M : ℕ), 1 ≤ M → ∀ t : ℝ, 2 ≤ |t| →
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
      ∃ R : ℂ, ‖R‖ ≤ C_res * Real.sqrt M * (1 + Real.log M + |t|) * Real.exp (-(t ^ 2)) ∧
        (riemannZeta s) ^ 2 =
          headDiv M s + (chiFactor s) ^ 2 * headDiv M (1 - s) - R +
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, headDiv M (s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) +
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) *
              (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
              Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) /
              ((1 : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, (chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
              headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
              (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
              tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
              (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
              Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) /
              ((-1 : ℂ) + (y : ℂ) * I))) :
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
      7 * (‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 +
        (C_res * Real.sqrt M * (1 + Real.log M + 2 * T₁) * Real.exp (-(T₁ ^ 2))) ^ 2 +
        ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2 +
        (2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2) +
        ‖dyadicJ4 M t‖ ^ 2) := by
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  obtain ⟨R, hR_bd, hEq⟩ := hdecomp M hM1 t (hT₁.trans ht_lo)
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have h1ms : 1 - s = (1 / 2 : ℂ) - (t : ℂ) * I := by dsimp only [s]; ring
  have hchi_s : ‖(chiFactor s) ^ 2‖ ≤ Cχ ^ 2 := by
    rw [norm_pow]
    have h := hχ_bd s (by simp [s]) (by simp [s]; norm_num)
    rw [show (1 / 2 : ℝ) - s.re = 0 by simp [s], Real.rpow_zero, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hJ1_eq : dyadicJ1 M t = (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, headDiv M (s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) := by
    dsimp only [dyadicJ1, s]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hJ2_eq : dyadicJ2 M t = (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) *
        (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
        Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I) := by
    dsimp only [dyadicJ2, s]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hJ4_eq : dyadicJ4 M t = (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
        tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
        (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
        Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) / ((-1 : ℂ) + (y : ℂ) * I) := by
    dsimp only [dyadicJ4, s]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hJ3_eq : (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, (chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) = dyadicJ3a M T₁ t + dyadicJ3b M T₁ t := by
    set B3 : ℝ → ℂ := fun y ↦
      ((1 / (2 * (π : ℂ))) * ((chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) *
      headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    have hB3_int : Integrable B3 := by
      have hc : Continuous B3 :=
        ((continuous_K3_base hM1).comp (continuous_const.prodMk continuous_id)).mul
          ((differentiable_headDiv M).continuous.comp (by fun_prop))
      refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
        (4 * Cχ ^ 2 * (M : ℝ) * Real.exp (1 / 16) * ((M : ℝ) * (1 + Real.log M)))).mono'
        hc.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      set z : ℂ := s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I
      have hchi_le : ‖(chiFactor z) ^ 2‖ ≤ Cχ ^ 2 := by
        rw [norm_pow]
        have h := hχ_bd z (by simp [z, s]; norm_num) (by simp [z, s]; norm_num)
        rw [show (1 / 2 : ℝ) - z.re = -(1 / 4 : ℝ) by simp [z, s]] at h
        exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_of_le_one_right hCχ.le
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z.im])
            (by norm_num)))) 2
      have hMw : ‖(M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ (M : ℝ) := by
        rw [norm_nat_cpow_eq hM1, show (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I).re = 1 / 4 by simp]
        exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM1)
          (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      have hexp : ‖Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2)‖ =
          Real.exp (1 / 16) * Real.exp (-1 * y ^ 2) := by
        have hre : ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 / 16 + -1 * y ^ 2 := by
          simp [sq, Complex.mul_re]; ring
        rw [Complex.norm_exp, hre, Real.exp_add]
      have hinv := inv_norm_quarter_add_I_le y
      have hhd : ‖headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
          (M : ℝ) * (1 + Real.log M) :=
        norm_headDiv_le_of_re_nonneg hM1 (by simp [s]; norm_num)
      dsimp only [B3]; rw [norm_mul, norm_mul]
      have hfac : ‖(1 : ℂ) / (2 * (π : ℂ))‖ *
          ‖(chiFactor z) ^ 2 * (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
            Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
            (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          1 * (Cχ ^ 2 * (M : ℝ) * (Real.exp (1 / 16) * Real.exp (-1 * y ^ 2)) * 4) := by
        refine mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one
        rw [norm_div, norm_mul, norm_mul, hexp, div_eq_mul_inv]
        gcongr
      calc ‖(1 : ℂ) / (2 * (π : ℂ))‖ *
            ‖(chiFactor z) ^ 2 * (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ *
            ‖headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))‖
          ≤ (1 * (Cχ ^ 2 * (M : ℝ) * (Real.exp (1 / 16) * Real.exp (-1 * y ^ 2)) * 4)) *
              ((M : ℝ) * (1 + Real.log M)) :=
            mul_le_mul hfac hhd (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hF3a : Integrable (fun y : ℝ ↦
        (if |y| ≤ T₁ / 2 then
          (1 / (2 * (π : ℂ))) * ((chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
            (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
            Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
            (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
        else 0) * headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) := by
      have hm : MeasurableSet {y : ℝ | |y| ≤ T₁ / 2} :=
        measurableSet_le continuous_abs.measurable measurable_const
      exact (hB3_int.indicator hm).congr (Eventually.of_forall fun y ↦ by
        simp only [Set.indicator, Set.mem_ofPred_eq, B3]; split_ifs <;> simp)
    have hF3b : Integrable (fun y : ℝ ↦
        (if T₁ / 2 < |y| then
          (1 / (2 * (π : ℂ))) * ((chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
            (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
            Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
            (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
        else 0) * headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) := by
      have hm : MeasurableSet {y : ℝ | T₁ / 2 < |y|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      exact (hB3_int.indicator hm).congr (Eventually.of_forall fun y ↦ by
        simp only [Set.indicator, Set.mem_ofPred_eq, B3]; split_ifs <;> simp)
    dsimp only [dyadicJ3a, dyadicJ3b]; rw [← integral_add hF3a hF3b, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : |y| ≤ T₁ / 2
    · have hy' : ¬(T₁ / 2 < |y|) := not_lt.mpr hy
      simp only [hy, hy', ↓reduceIte, zero_mul, add_zero, s]; ring
    · have hy' : T₁ / 2 < |y| := not_le.mp hy
      simp only [hy, hy', ↓reduceIte, zero_mul, zero_add, s]; ring
  have h7 := norm_sum_seven_sq_le (headDiv M s) ((chiFactor s) ^ 2 * headDiv M (1 - s))
    (-R) (dyadicJ1 M t) (dyadicJ2 M t) (-(dyadicJ3a M T₁ t + dyadicJ3b M T₁ t)) (-dyadicJ4 M t)
  have heq_sum : (riemannZeta s) ^ 2 =
      headDiv M s + (chiFactor s) ^ 2 * headDiv M (1 - s) + (-R) +
      dyadicJ1 M t + dyadicJ2 M t + (-(dyadicJ3a M T₁ t + dyadicJ3b M T₁ t)) + (-dyadicJ4 M t) := by
    rw [hEq, ← hJ1_eq, ← hJ2_eq, hJ3_eq, ← hJ4_eq]; ring
  rw [show ‖riemannZeta s‖ ^ 4 = ‖(riemannZeta s) ^ 2‖ ^ 2 by rw [norm_pow]; ring, heq_sum]
  refine h7.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [norm_neg, norm_neg, norm_neg, h1ms, norm_mul, mul_pow]
  have hchi4 : ‖(chiFactor s) ^ 2‖ ^ 2 ≤ Cχ ^ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hchi_s 2; nlinarith
  have hR2 : ‖R‖ ^ 2 ≤
      (C_res * Real.sqrt M * (1 + Real.log M + 2 * T₁) * Real.exp (-(T₁ ^ 2))) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) (hR_bd.trans ?_) 2
    have hexp_le : Real.exp (-(t ^ 2)) ≤ Real.exp (-(T₁ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : T₁ ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by linarith) ht_lo 2
      rw [sq_abs] at h1; linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      hexp_le (Real.exp_pos _).le (by positivity)
  have hJ3_sq : ‖dyadicJ3a M T₁ t + dyadicJ3b M T₁ t‖ ^ 2 ≤
      2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (dyadicJ3a M T₁ t) (dyadicJ3b M T₁ t)) 2
    nlinarith [sq_nonneg (‖dyadicJ3a M T₁ t‖ - ‖dyadicJ3b M T₁ t‖)]
  have hterm2 : ‖chiFactor s ^ 2‖ ^ 2 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 ≤
      Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hchi4 (sq_nonneg _)
  linarith

private lemma exists_dyadic_fourth_moment_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₁ a b : ℝ), 2 ≤ T₁ → a ≤ b →
      (∀ t ∈ Set.Ioc a b, T₁ ≤ |t| ∧ |t| ≤ 2 * T₁) →
      ∫ t in a..b, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
        C * T₁ * (Real.log T₁) ^ 4 := by
  obtain ⟨C_res, hC_res, hdecomp⟩ := exists_zeta_sq_decomposition
  obtain ⟨C_tail, hC_tail, htail_L2⟩ := exists_integral_norm_tailDiv_shift_sq_le
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := exists_norm_chiFactor_le
  set I₀ : ℝ := ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))
  set I₄ : ℝ := ∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  have hI₄_nn : 0 ≤ I₄ := integral_nonneg fun _ ↦ by positivity
  set C₁ : ℝ := 77760
  set C₂ : ℝ := Cχ ^ 4 * 77760
  set C₃ : ℝ := 16384 * C_res ^ 2
  set C₄ : ℝ := Real.sqrt π * (16 * Real.exp (1 / 16) ^ 2) * I₀ * (120 * 432)
  set C₅ : ℝ := Real.sqrt π * (Real.exp 1) ^ 2 * I₀ * (4 * 432 * C_tail)
  set C₆a : ℝ := Real.sqrt π * (256 * Cχ ^ 4 * Real.exp (1 / 16) ^ 2) * I₀ * (120 * 432)
  set C₆b : ℝ := 64 * (4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128 * Real.sqrt (2 * π)) ^ 2
  set C₇ : ℝ := Real.sqrt π * (25 * Cχ ^ 4 * Real.exp 1 ^ 2) * I₄ * (432 * C_tail)
  set C_all : ℝ := 7 * (C₁ + C₂ + C₃ + C₄ + C₅ + 2 * C₆a + 2 * C₆b + C₇)
  refine ⟨C_all, by positivity, fun T₁ a b hT₁ hab hshell ↦ ?_⟩
  set M : ℕ := ⌈2 * T₁⌉₊
  have hT₁_le_M : 2 * T₁ ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le_T₁ : (M : ℝ) ≤ 4 * T₁ := by
    have h1 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * T₁)).le; linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlogT₁_ge : 1 / 2 ≤ Real.log T₁ := by
    have h1 : Real.log 2 ≤ Real.log T₁ := Real.log_le_log (by norm_num) hT₁
    linarith [Real.log_two_gt_d9]
  have h1_le_log4 : 1 ≤ 16 * (Real.log T₁) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num) hlogT₁_ge 4; norm_num at h; linarith
  have hlogM_le : 1 + Real.log M ≤ 6 * Real.log T₁ := by
    have h1 : Real.log M ≤ Real.log (4 * T₁) := Real.log_le_log hM_pos hM_le_T₁
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h4 : Real.log 4 ≤ 2 * Real.log T₁ := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [this]; linarith [Real.log_le_log (by norm_num) hT₁]
    linarith
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  have hlogM_le_pow4 : (1 + Real.log M) ^ 4 ≤ 1296 * (Real.log T₁) ^ 4 := by
    have h := pow_le_pow_left₀ hlogM_nn hlogM_le 4; nlinarith
  have hlogM_le_pow3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4 := by
    have h1 : (1 + Real.log M) ^ 3 ≤ (6 * Real.log T₁) ^ 3 :=
      pow_le_pow_left₀ hlogM_nn hlogM_le 3
    have h2 : (6 * Real.log T₁) ^ 3 = 216 * (Real.log T₁) ^ 3 := by ring
    nlinarith [sq_nonneg (Real.log T₁)]
  set T₂ : ℝ := 2 * T₁
  have hsub_T₂ : Set.Ioc a b ⊆ Set.Icc (-T₂) T₂ := fun t ht ↦ abs_le.mp (hshell t ht).2
  have hlen_ab : b - a ≤ 4 * T₁ := by
    by_cases hlt : a < b
    · have hb_mem : b ∈ Set.Ioc a b := ⟨hlt, le_rfl⟩
      have ha_le : -T₂ ≤ a := by
        by_contra h; push Not at h
        have hmem : (a + min b (-T₂)) / 2 ∈ Set.Ioc a b := by
          constructor
          · have : a < min b (-T₂) := lt_min hlt h; linarith
          · linarith [min_le_left b (-T₂)]
        have hbad := (abs_le.mp (hshell _ hmem).2).1
        have : (a + min b (-T₂)) / 2 < -T₂ := by linarith [min_le_right b (-T₂)]
        linarith
      have hb_le : b ≤ T₂ := (abs_le.mp (hshell b hb_mem).2).2
      dsimp only [T₂] at ha_le hb_le; linarith
    · linarith
  have hI1 : IntegrableOn (fun t : ℝ ↦ ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
      (Set.Ioc a b) :=
    ((((differentiable_headDiv M).continuous.comp (by fun_prop)).norm.pow 2).continuousOn
      ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hB1 : ∫ t in Set.Ioc a b, ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      C₁ * T₁ * (Real.log T₁) ^ 4 := by
    have hc1 : Continuous (fun t : ℝ ↦ ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
      ((differentiable_headDiv M).continuous.comp (by fun_prop)).norm.pow 2
    have h1 := setIntegral_Ioc_le_interval_symm (by dsimp only [T₂]; linarith) hsub_T₂ hc1
      (fun _ ↦ sq_nonneg _)
    have h2 := integral_norm_headDiv_shift_sq_le M (1 / 2) 1 0 T₂ (by norm_num)
      (by dsimp only [T₂]; linarith)
    simp only [one_mul, add_zero, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hTM : T₂ + (M : ℝ) ≤ 6 * T₁ := by dsimp only [T₂]; linarith
    refine h1.trans (h2.trans ?_)
    calc 10 * (T₂ + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ)
        ≤ 10 * (6 * T₁) * (1 + Real.log M) ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTM (by norm_num)) (sum_divCount_sq_div_le M hM1)
            (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ ≤ 60 * T₁ * (1296 * (Real.log T₁) ^ 4) := by
          have : 10 * (6 * T₁) = 60 * T₁ := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hlogM_le_pow4 (by positivity)
      _ = C₁ * T₁ * (Real.log T₁) ^ 4 := by dsimp only [C₁]; ring
  have hI2 : IntegrableOn (fun t : ℝ ↦ Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2)
      (Set.Ioc a b) :=
    ((continuous_const.mul
      (((differentiable_headDiv M).continuous.comp (by fun_prop)).norm.pow 2)).continuousOn
      ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hB2 : ∫ t in Set.Ioc a b, Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 ≤
      C₂ * T₁ * (Real.log T₁) ^ 4 := by
    rw [integral_const_mul]
    have hc2 : Continuous (fun t : ℝ ↦ ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2) :=
      ((differentiable_headDiv M).continuous.comp (by fun_prop)).norm.pow 2
    have h1 := setIntegral_Ioc_le_interval_symm (by dsimp only [T₂]; linarith) hsub_T₂ hc2
      (fun _ ↦ sq_nonneg _)
    have h2 := integral_norm_headDiv_shift_sq_le M (1 / 2) (-1) 0 T₂ (by norm_num)
      (by dsimp only [T₂]; linarith)
    have heq2 : ∀ t : ℝ, ((1 / 2 : ℝ) : ℂ) + (((-1 : ℝ) * (t + 0) : ℝ) : ℂ) * I =
        (1 / 2 : ℂ) - (t : ℂ) * I := fun t ↦ by push_cast; ring
    simp_rw [heq2, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hTM : T₂ + (M : ℝ) ≤ 6 * T₁ := by dsimp only [T₂]; linarith
    have h2' : ∫ t in Set.Ioc a b, ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 ≤
        77760 * T₁ * (Real.log T₁) ^ 4 := by
      refine h1.trans (h2.trans ?_)
      calc 10 * (T₂ + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ)
          ≤ 10 * (6 * T₁) * (1 + Real.log M) ^ 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hTM (by norm_num))
              (sum_divCount_sq_div_le M hM1) (sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ ≤ 60 * T₁ * (1296 * (Real.log T₁) ^ 4) := by
            have : 10 * (6 * T₁) = 60 * T₁ := by ring
            rw [this]; exact mul_le_mul_of_nonneg_left hlogM_le_pow4 (by positivity)
        _ = 77760 * T₁ * (Real.log T₁) ^ 4 := by ring
    calc Cχ ^ 4 * ∫ t in Set.Ioc a b, ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2
        ≤ Cχ ^ 4 * (77760 * T₁ * (Real.log T₁) ^ 4) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = C₂ * T₁ * (Real.log T₁) ^ 4 := by dsimp only [C₂]; ring
  set R_val : ℝ := C_res * Real.sqrt M * (1 + Real.log M + 2 * T₁) * Real.exp (-(T₁ ^ 2))
  have hI3 : IntegrableOn (fun _ : ℝ ↦ R_val ^ 2) (Set.Ioc a b) := integrableOn_const (by simp)
  have hB3 : ∫ _t in Set.Ioc a b, R_val ^ 2 ≤ C₃ * T₁ * (Real.log T₁) ^ 4 := by
    have hR_le : R_val ≤ 16 * C_res := by
      have hsqM : Real.sqrt M ≤ 2 * T₁ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hlogT : Real.log T₁ ≤ T₁ := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T₁); linarith
      have hsum : 1 + Real.log M + 2 * T₁ ≤ 8 * T₁ := by linarith
      have hexp : T₁ ^ 2 * Real.exp (-(T₁ ^ 2)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (T₁ ^ 2)]
      dsimp only [R_val]
      calc C_res * Real.sqrt M * (1 + Real.log M + 2 * T₁) * Real.exp (-(T₁ ^ 2))
          ≤ C_res * (2 * T₁) * (8 * T₁) * Real.exp (-(T₁ ^ 2)) := by
            have h1 : Real.sqrt M * (1 + Real.log M + 2 * T₁) ≤ (2 * T₁) * (8 * T₁) :=
              mul_le_mul hsqM hsum (by linarith) (by positivity)
            calc C_res * Real.sqrt M * (1 + Real.log M + 2 * T₁) * Real.exp (-(T₁ ^ 2))
                = C_res * (Real.sqrt M * (1 + Real.log M + 2 * T₁)) * Real.exp (-(T₁ ^ 2)) := by
                  ring
              _ ≤ C_res * ((2 * T₁) * (8 * T₁)) * Real.exp (-(T₁ ^ 2)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC_res.le)
                    (Real.exp_pos _).le
              _ = _ := by ring
        _ = 16 * C_res * (T₁ ^ 2 * Real.exp (-(T₁ ^ 2))) := by ring
        _ ≤ 16 * C_res * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 16 * C_res := mul_one _
    have hR2_le : R_val ^ 2 ≤ (16 * C_res) ^ 2 :=
      pow_le_pow_left₀ (by dsimp only [R_val]; positivity) hR_le 2
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]
    calc (b - a) * R_val ^ 2 ≤ (4 * T₁) * (16 * C_res) ^ 2 :=
          mul_le_mul hlen_ab hR2_le (sq_nonneg _) (by positivity)
      _ = 1024 * C_res ^ 2 * T₁ * 1 := by ring
      _ ≤ 1024 * C_res ^ 2 * T₁ * (16 * (Real.log T₁) ^ 4) :=
          mul_le_mul_of_nonneg_left h1_le_log4 (by positivity)
      _ = C₃ * T₁ * (Real.log T₁) ^ 4 := by dsimp only [C₃]; ring
  have hB4 := dyadic_J1_L2_le hT₁ hM1 hM_le_T₁ hsub_T₂ hlogM_le_pow3
  have hB5 := dyadic_J2_L2_le hC_tail htail_L2 hT₁ hM1 hT₁_le_M hM_le_T₁ hsub_T₂ hlogM_le_pow3
  have hB6a := dyadic_J3a_L2_le hCχ hχ_bd hT₁ hM1 hM_le_T₁ hshell hlogM_le_pow3
  have hB6b := dyadic_J3b_L2_le hCχ hχ_bd hT₁ hab hlen_ab hM1 hM_le_T₁ hlogM_le h1_le_log4
  have hB7 := dyadic_J4_L2_le hC_tail hCχ htail_L2 hχ_bd hT₁ hM1 hT₁_le_M hshell hlogM_le_pow3
  have hζ_intOn : IntegrableOn (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4)
      (Set.Ioc a b) := by
    have hcont : Continuous (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4) :=
      ((continuous_iff_continuousAt.mpr fun t ↦ by
        have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I)
          (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)).norm).pow 4
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hI6 : IntegrableOn (fun t : ℝ ↦ 2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2)
      (Set.Ioc a b) :=
    (hB6a.1.const_mul 2).add (hB6b.1.const_mul 2)
  have hS12 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2) (Set.Ioc a b) := hI1.add hI2
  have hS13 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 + R_val ^ 2) (Set.Ioc a b) :=
    hS12.add hI3
  have hS14 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 + R_val ^ 2 +
        ‖dyadicJ1 M t‖ ^ 2) (Set.Ioc a b) := hS13.add hB4.1
  have hS15 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 + R_val ^ 2 +
        ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2) (Set.Ioc a b) := hS14.add hB5.1
  have hS16 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 + R_val ^ 2 +
        ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2 +
        (2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2)) (Set.Ioc a b) := hS15.add hI6
  have hsum_intOn : IntegrableOn (fun t : ℝ ↦
      7 * (‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 +
        R_val ^ 2 + ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2 +
        (2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2) +
        ‖dyadicJ4 M t‖ ^ 2)) (Set.Ioc a b) := (hS16.add hB7.1).const_mul 7
  rw [intervalIntegral.integral_of_le hab]
  calc ∫ t in Set.Ioc a b, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4
      ≤ ∫ t in Set.Ioc a b,
          7 * (‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
            Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 +
            R_val ^ 2 + ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2 +
            (2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2) +
            ‖dyadicJ4 M t‖ ^ 2) :=
        integral_mono_ae hζ_intOn hsum_intOn
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
            dyadic_pointwise_bound hC_res hCχ hχ_bd hT₁ hM1 (hshell t ht).1 (hshell t ht).2 hdecomp)
    _ = 7 * ((∫ t in Set.Ioc a b, ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) +
          (∫ t in Set.Ioc a b, Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2) +
          (∫ _t in Set.Ioc a b, R_val ^ 2) +
          (∫ t in Set.Ioc a b, ‖dyadicJ1 M t‖ ^ 2) +
          (∫ t in Set.Ioc a b, ‖dyadicJ2 M t‖ ^ 2) +
          (2 * (∫ t in Set.Ioc a b, ‖dyadicJ3a M T₁ t‖ ^ 2) +
            2 * (∫ t in Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ^ 2)) +
          (∫ t in Set.Ioc a b, ‖dyadicJ4 M t‖ ^ 2)) := by
        rw [integral_const_mul, integral_add hS16 hB7.1, integral_add hS15 hI6,
          integral_add hS14 hB5.1, integral_add hS13 hB4.1, integral_add hS12 hI3,
          integral_add hI1 hI2, integral_add (hB6a.1.const_mul 2) (hB6b.1.const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 7 * (C₁ * T₁ * (Real.log T₁) ^ 4 + C₂ * T₁ * (Real.log T₁) ^ 4 +
          C₃ * T₁ * (Real.log T₁) ^ 4 + C₄ * T₁ * (Real.log T₁) ^ 4 +
          C₅ * T₁ * (Real.log T₁) ^ 4 +
          (2 * (C₆a * T₁ * (Real.log T₁) ^ 4) + 2 * (C₆b * T₁ * (Real.log T₁) ^ 4)) +
          C₇ * T₁ * (Real.log T₁) ^ 4) := by
        have h4 : ∫ t in Set.Ioc a b, ‖dyadicJ1 M t‖ ^ 2 ≤ C₄ * T₁ * (Real.log T₁) ^ 4 := hB4.2
        have h5 : ∫ t in Set.Ioc a b, ‖dyadicJ2 M t‖ ^ 2 ≤ C₅ * T₁ * (Real.log T₁) ^ 4 := hB5.2
        have h6a : ∫ t in Set.Ioc a b, ‖dyadicJ3a M T₁ t‖ ^ 2 ≤
            C₆a * T₁ * (Real.log T₁) ^ 4 := hB6a.2
        have h6b : ∫ t in Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ^ 2 ≤
            C₆b * T₁ * (Real.log T₁) ^ 4 := hB6b.2
        have h7 : ∫ t in Set.Ioc a b, ‖dyadicJ4 M t‖ ^ 2 ≤ C₇ * T₁ * (Real.log T₁) ^ 4 := hB7.2
        linarith
    _ = C_all * T₁ * (Real.log T₁) ^ 4 := by dsimp only [C_all]; ring

theorem exists_integral_norm_riemannZeta_pow_four_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∫ t in (-T)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
        C * T * (Real.log T) ^ 4 := by
  obtain ⟨Cd, hCd, hdy⟩ := exists_dyadic_fourth_moment_le
  set f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4
  have hf_cont : Continuous f :=
    ((continuous_iff_continuousAt.mpr fun t ↦ by
      have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I)
        (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)).norm).pow 4
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun _ ↦ by dsimp only [f]; positivity
  set M₀ : ℝ := ∫ t in (-2 : ℝ)..2, f t
  have hM₀_nn : 0 ≤ M₀ := intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ hf_nn t
  refine ⟨8 * (M₀ + 1) + 8 * Cd, by positivity, fun T hT ↦ ?_⟩
  have hlogT_ge : 1 / 2 ≤ Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith [Real.log_two_gt_d9]
  have h1_le_log4 : 1 ≤ 16 * (Real.log T) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num) hlogT_ge 4; norm_num at h; linarith
  set K : ℕ := Nat.log 2 ⌊T⌋₊
  have hfloor : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have hK1 : 1 ≤ K := by
    have : 1 = Nat.log 2 2 := by decide
    rw [this]; exact Nat.log_mono_right hfloor
  have h2K_le : (2 : ℝ) ^ K ≤ T := by
    have h1 : 2 ^ K ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 ^ K : ℕ) : ℝ) ≤ T := (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2
  have hT_lt : T < (2 : ℝ) ^ (K + 1) := by
    have h1 : ⌊T⌋₊ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊T⌋₊
    have h2 : (⌊T⌋₊ : ℝ) + 1 ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := Nat.lt_floor_add_one T
    push_cast at h2; linarith
  have hsplit : ∫ t in (-T)..T, f t ≤
      M₀ + (∫ t in (2 : ℝ)..((2 : ℝ) ^ (K + 1)), f t) +
        (∫ t in (-((2 : ℝ) ^ (K + 1)))..(-2 : ℝ), f t) := by
    have hle1 : ∫ t in (-T)..T, f t ≤ ∫ t in (-((2 : ℝ) ^ (K + 1)))..((2 : ℝ) ^ (K + 1)), f t := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := by positivity
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set
        (hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Eventually.of_forall hf_nn)
        (Eventually.of_forall fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-((2 : ℝ) ^ (K + 1))) (-2) (μ := volume))
      (hf_cont.intervalIntegrable (-2) 2 (μ := volume))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-((2 : ℝ) ^ (K + 1))) 2 (μ := volume))
      (hf_cont.intervalIntegrable 2 ((2 : ℝ) ^ (K + 1)) (μ := volume))
    linarith
  have hpos_sum : ∀ n : ℕ, 1 ≤ n →
      ∫ t in (2 : ℝ)..((2 : ℝ) ^ n), f t =
        ∑ j ∈ Finset.Ico 1 n, ∫ t in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), f t := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hneg_sum : ∀ n : ℕ, 1 ≤ n →
      ∫ t in (-((2 : ℝ) ^ n))..(-2 : ℝ), f t =
        ∑ j ∈ Finset.Ico 1 n, ∫ t in (-((2 : ℝ) ^ (j + 1)))..(-((2 : ℝ) ^ j)), f t := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, ← ih]
      rw [add_comm (∫ t in (-((2 : ℝ) ^ k))..(-2 : ℝ), f t)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hgeom_sum : ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ K := by
    have hsub : ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j ≤
        ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j :=
      sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun _ _ _ ↦ by positivity
    have hval : ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (K + 1) - 1 := by
      have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (K + 1); norm_num at this; exact this
    rw [hval, pow_succ] at hsub; linarith
  have hpos_bd : ∫ t in (2 : ℝ)..((2 : ℝ) ^ (K + 1)), f t ≤ 2 * Cd * T * (Real.log T) ^ 4 := by
    rw [hpos_sum (K + 1) (by omega)]
    calc ∑ j ∈ Finset.Ico 1 (K + 1), ∫ t in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), f t
        ≤ ∑ j ∈ Finset.Ico 1 (K + 1), Cd * (2 : ℝ) ^ j * (Real.log T) ^ 4 := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjK : j ≤ K := by have := (Finset.mem_Ico.mp hj).2; omega
          have h2j_ge : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
            have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj1; simpa using h
          have h2j_le : (2 : ℝ) ^ j ≤ T :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjK).trans h2K_le
          have hdy_j := hdy ((2 : ℝ) ^ j) ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) h2j_ge
            (by rw [pow_succ]; linarith) (fun t ht ↦ by
              have ht1 : (2 : ℝ) ^ j ≤ t := ht.1.le
              have ht2 : t ≤ 2 * (2 : ℝ) ^ j := by rw [pow_succ] at ht; linarith [ht.2]
              rw [abs_of_nonneg (by linarith)]; exact ⟨ht1, ht2⟩)
          have hlog_j : Real.log ((2 : ℝ) ^ j) ≤ Real.log T :=
            Real.log_le_log (by positivity) h2j_le
          have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ j) := Real.log_nonneg (by linarith)
          exact hdy_j.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlog_nn hlog_j 4) (by positivity))
      _ = Cd * (Real.log T) ^ 4 * ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Cd * (Real.log T) ^ 4 * (2 * (2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ ≤ Cd * (Real.log T) ^ 4 * (2 * T) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * Cd * T * (Real.log T) ^ 4 := by ring
  have hneg_bd : ∫ t in (-((2 : ℝ) ^ (K + 1)))..(-2 : ℝ), f t ≤ 2 * Cd * T * (Real.log T) ^ 4 := by
    rw [hneg_sum (K + 1) (by omega)]
    calc ∑ j ∈ Finset.Ico 1 (K + 1), ∫ t in (-((2 : ℝ) ^ (j + 1)))..(-((2 : ℝ) ^ j)), f t
        ≤ ∑ j ∈ Finset.Ico 1 (K + 1), Cd * (2 : ℝ) ^ j * (Real.log T) ^ 4 := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjK : j ≤ K := by have := (Finset.mem_Ico.mp hj).2; omega
          have h2j_ge : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
            have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj1; simpa using h
          have h2j_le : (2 : ℝ) ^ j ≤ T :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjK).trans h2K_le
          have hdy_j := hdy ((2 : ℝ) ^ j) (-((2 : ℝ) ^ (j + 1))) (-((2 : ℝ) ^ j)) h2j_ge
            (by rw [pow_succ]; linarith) (fun t ht ↦ by
              have ht1 : -(2 * (2 : ℝ) ^ j) ≤ t := by rw [pow_succ] at ht; linarith [ht.1]
              have ht2 : t ≤ -((2 : ℝ) ^ j) := ht.2
              rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩)
          have hlog_j : Real.log ((2 : ℝ) ^ j) ≤ Real.log T :=
            Real.log_le_log (by positivity) h2j_le
          have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ j) := Real.log_nonneg (by linarith)
          exact hdy_j.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlog_nn hlog_j 4) (by positivity))
      _ = Cd * (Real.log T) ^ 4 * ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Cd * (Real.log T) ^ 4 * (2 * (2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ ≤ Cd * (Real.log T) ^ 4 * (2 * T) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * Cd * T * (Real.log T) ^ 4 := by ring
  have hM0_bd : M₀ ≤ 8 * (M₀ + 1) * T * (Real.log T) ^ 4 := by
    calc M₀ = M₀ * 1 := (mul_one M₀).symm
      _ ≤ (M₀ + 1) * (16 * (Real.log T) ^ 4) :=
          mul_le_mul (by linarith) h1_le_log4 zero_le_one (by linarith)
      _ = 8 * (M₀ + 1) * 2 * (Real.log T) ^ 4 := by ring
      _ ≤ 8 * (M₀ + 1) * T * (Real.log T) ^ 4 := by gcongr
  calc ∫ t in (-T)..T, f t
      ≤ M₀ + (∫ t in (2 : ℝ)..((2 : ℝ) ^ (K + 1)), f t) +
          (∫ t in (-((2 : ℝ) ^ (K + 1)))..(-2 : ℝ), f t) := hsplit
    _ ≤ 8 * (M₀ + 1) * T * (Real.log T) ^ 4 + 2 * Cd * T * (Real.log T) ^ 4 +
          2 * Cd * T * (Real.log T) ^ 4 := by linarith
    _ ≤ (8 * (M₀ + 1) + 8 * Cd) * T * (Real.log T) ^ 4 := by
        have hnn : 0 ≤ Cd * T * (Real.log T) ^ 4 := by positivity
        linarith
end RiemannZeta

theorem fourth_moment : Ingham.H2 := by
  obtain ⟨C, hC, hbound⟩ := RiemannZeta.exists_integral_norm_riemannZeta_pow_four_le
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  have hT_nonneg : 0 ≤ T := by linarith
  have hcont : Continuous (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4) :=
    ((continuous_iff_continuousAt.mpr fun t ↦ by
      have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I)
        (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)).norm).pow 4
  have hle : ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
      ∫ t in (-T)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
    rw [intervalIntegral.integral_of_le hT_nonneg,
      intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    exact setIntegral_mono_set
      (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
  have hcongr : (∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ^ 4) =
      ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mul_comm Complex.I (t : ℂ)]
  rw [hcongr]
  exact hle.trans (hbound T hT)
end FourthMoment

-- Jensen on discs centered at 2 + i(k + 1/2), applied to the pole-cancelled function.
section LocalCount
namespace LocalZetaZeroCount

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

private lemma one_fourth_le_norm_riemannZeta_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hsum_real : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ s.re) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs1)
    exact h.congr fun n ↦ by push_cast; rfl
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ s) := by
    refine Summable.of_norm (hsum_real.congr fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, one_div, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one]
  have htail_le : ‖∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 3 / 4 := by
    have hshift_norm :
        Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) 1).mpr hsum.norm
    refine (norm_tsum_le_tsum_norm hshift_norm).trans ?_
    rw [hshift_norm.tsum_eq_zero_add]
    have h0 : ‖(1 : ℂ) / (((0 + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 1 / 4 := by
      have h2 : (((0 + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two,
        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      refine inv_anti₀ (by norm_num) ?_
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le one_le_two hs
    have hshift2 :
        Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) 1).mpr
        hshift_norm
    have hrest : ∑' n : ℕ, ‖(1 : ℂ) / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 1 / 2 := by
      have htele2 :
          HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3))) (1 / 2) := by
        have h1 : ∀ n : ℕ, (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) =
            1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := fun n ↦ by
          have ha : (n : ℝ) + 2 ≠ 0 := by positivity
          have hb : (n : ℝ) + 3 ≠ 0 := by positivity
          field_simp; ring
        simp_rw [h1]
        refine (hasSum_iff_tendsto_nat_of_nonneg
          (fun n ↦ by rw [← h1 n]; positivity) (1 / 2)).mpr ?_
        have hpar : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) =
            1 / 2 - 1 / ((N : ℝ) + 2) := by
          intro N
          induction N with
          | zero => simp
          | succ k ih =>
            rw [sum_range_succ, ih, Nat.cast_succ]
            ring
        simp_rw [hpar]
        have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
          have h :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h.congr fun N ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        simpa using tendsto_const_nhds.sub hlim
      rw [← htele2.tsum_eq]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hshift2 htele2.summable
      have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hcast : (((n + 1 + 1 : ℕ) : ℂ) + 1) = (((n : ℝ) + 3 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn, one_div]
      refine inv_anti₀ (by positivity) ?_
      calc ((n : ℝ) + 2) * ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ (2 : ℝ) := by
              rw [Real.rpow_two, sq]
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
        _ ≤ ((n : ℝ) + 3) ^ s.re :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs
    linarith
  have htri :=
    norm_sub_norm_le (1 : ℂ) (-∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s)
  rw [sub_neg_eq_add, norm_neg, norm_one] at htri
  linarith

private noncomputable def zetaOne (s : ℂ) : ℂ :=
  s - s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ),
    ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))

private lemma analyticOnNhd_zetaOne : AnalyticOnNhd ℂ zetaOne {s : ℂ | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const continuous_re)
  exact differentiable_id.differentiableOn.sub
    (((differentiable_id.mul (differentiable_id.sub_const 1)).differentiableOn).mul
      (by simpa only [Nat.cast_one] using RiemannZeta.differentiableOn_sawtooth_integral (N := 1) le_rfl))

private lemma zetaOne_eq {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    zetaOne s = (s - 1) * riemannZeta s := by
  rw [RiemannZeta.riemannZeta_eq_sum_add_div_sub_mul_integral (N := 1) le_rfl hs hne]
  simp only [Finset.Icc_self, sum_singleton, Nat.cast_one, Complex.one_cpow, zetaOne]
  have h := sub_ne_zero.mpr hne
  field_simp
  ring

private lemma zetaOne_eq_mul_riemannZeta_of_pos {s : ℂ} (hre : 0 < s.re) (him : 0 < s.im) :
    zetaOne s = (s - 1) * riemannZeta s :=
  zetaOne_eq hre (fun h ↦ by simp [h] at him)

private lemma one_fourth_le_norm_zetaOne_two_add (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖zetaOne ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hc_re : c.re = 2 := by simp [c]
  rw [zetaOne_eq (by rw [hc_re]; norm_num) (fun h ↦ by simp [h] at hc_re), norm_mul]
  have h1 : (1 : ℝ) ≤ ‖c - 1‖ := by
    have hre : (c - 1).re = 1 := by simp [c]; norm_num
    calc (1 : ℝ) = |(c - 1).re| := by rw [hre, abs_one]
      _ ≤ ‖c - 1‖ := Complex.abs_re_le_norm _
  have h2 : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ :=
    one_fourth_le_norm_riemannZeta_of_two_le_re (by rw [hc_re])
  nlinarith

private lemma norm_zetaOne_le_of_re_ge {z : ℂ} (hz : (1 / 8 : ℝ) ≤ z.re) :
    ‖zetaOne z‖ ≤ ‖z‖ + 8 * ‖z‖ * ‖z - 1‖ := by
  have hzpos : 0 < z.re := by linarith
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(z.re + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint :
      ‖∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ ≤ 8 := by
    have h1 :
        ‖∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ ≤
        ∫ t in Set.Ioi (1 : ℝ), ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ :=
      norm_integral_le_integral_norm _
    have h2 :
        ∫ t in Set.Ioi (1 : ℝ), ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ ≤
        ∫ t in Set.Ioi (1 : ℝ), t ^ (-(z.re + 1)) := by
      have hi := RiemannZeta.integrableOn_sawtooth_mul_cpow (N := 1) le_rfl hzpos
      rw [Nat.cast_one] at hi
      refine setIntegral_mono_on hi.norm hdom
        measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simp only [neg_re, add_re, one_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _)
        (by linarith [Nat.lt_floor_add_one t])
    have h3 : ∫ t in Set.Ioi (1 : ℝ), t ^ (-(z.re + 1)) = 1 / z.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
      rw [show -(z.re + 1) + 1 = -z.re by ring, Real.one_rpow, div_neg]
      ring
    have h4 : 1 / z.re ≤ 8 := by
      rw [div_le_iff₀ hzpos]
      linarith
    linarith
  dsimp only [zetaOne]
  calc ‖z - z * (z - 1) * ∫ t in Set.Ioi (1 : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖
      ≤ ‖z‖ + ‖z * (z - 1) * ∫ t in Set.Ioi (1 : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ := norm_sub_le _ _
    _ = ‖z‖ + ‖z‖ * ‖z - 1‖ * ‖∫ t in Set.Ioi (1 : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ ‖z‖ + ‖z‖ * ‖z - 1‖ * 8 := by gcongr
    _ = ‖z‖ + 8 * ‖z‖ * ‖z - 1‖ := by ring

private lemma divisor_eq_analyticOrderNatAt {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) : MeromorphicOn.divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz, analyticOrderNatAt]
  cases analyticOrderAt f z with
  | top => simp
  | coe n => simp

private lemma zeroCountOn_le_of_jensen {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hfc : f c ≠ 0)
    (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) {S : Set ℂ} (hS : S ⊆ closedBall c r) :
    (zeroCountOn f S : ℝ) ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hf' : AnalyticOnNhd ℂ f (closedBall c |R|) := by rwa [abs_of_pos hR]
  have hJ := AnalyticOnNhd.sum_divisor_le (r := r) (R := R) (M := M)
    (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr, abs_of_pos hR]) hM hf' hfc
    (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at hJ
  set D := MeromorphicOn.divisor f (closedBall c r)
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR.le)
  have hDfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall c r)
  set F := hDfin.toFinset
  set g : ℂ → ℕ := fun s ↦ analyticOrderNatAt f s
  have hsub : S ∩ Function.support g ⊆ (F : Set ℂ) := by
    intro s ⟨hsS, hs⟩
    simp only [Set.Finite.coe_toFinset, Function.mem_support, F]
    rw [divisor_eq_analyticOrderNatAt hfr (hS hsS)]
    exact_mod_cast hs
  have hfin : (S ∩ Function.support g).Finite := F.finite_toSet.subset hsub
  have h1 : zeroCountOn f S ≤ ∑ s ∈ F, g s := by
    unfold zeroCountOn
    rw [finsum_mem_eq_sum g hfin]
    exact sum_le_sum_of_subset fun x hx ↦ hsub (by simpa using hx)
  have h2 : (∑ᶠ u, D u) = ∑ u ∈ F, (g u : ℤ) := by
    rw [finsum_eq_sum_of_support_subset D (s := F) (by simp [F])]
    refine sum_congr rfl fun u hu ↦ ?_
    have huD : u ∈ Function.support D := by simpa [F] using hu
    exact divisor_eq_analyticOrderNatAt hfr (D.supportWithinDomain huD)
  have h3 : ((∑ᶠ u, D u : ℤ) : ℝ) = ((∑ s ∈ F, g s : ℕ) : ℝ) := by
    rw [h2]; push_cast; rfl
  calc (zeroCountOn f S : ℝ) ≤ ((∑ s ∈ F, g s : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ((∑ᶠ u, D u : ℤ) : ℝ) := h3.symm
    _ ≤ _ := hJ

private lemma zeroCountOn_riemannZeta_eq_zetaOne {S : Set ℂ}
    (hS : ∀ z ∈ S, 0 < z.re ∧ 0 < z.im) :
    zeroCountOn riemannZeta S = zeroCountOn zetaOne S := by
  unfold zeroCountOn
  refine finsum_congr fun z ↦ ?_
  by_cases hz : z ∈ S
  · simp only [hz, finsum_true]
    have hpos := hS z hz
    set Q : Set ℂ := {w : ℂ | 0 < w.re} ∩ {w : ℂ | 0 < w.im}
    have hQ_open : IsOpen Q :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
    have hev : zetaOne =ᶠ[𝓝 z] fun w : ℂ ↦ (w - 1) * riemannZeta w := by
      filter_upwards [hQ_open.mem_nhds hpos] with w hw
      exact zetaOne_eq_mul_riemannZeta_of_pos hw.1 hw.2
    have hord_eq : analyticOrderAt zetaOne z =
        analyticOrderAt (fun w : ℂ ↦ (w - 1) * riemannZeta w) z :=
      analyticOrderAt_congr hev
    have hz1 : z ≠ 1 := fun h ↦ by
      have him0 : z.im = 0 := by rw [h]; simp
      linarith [hpos.2]
    have han_sub : AnalyticAt ℂ (fun w : ℂ ↦ w - 1) z :=
      analyticAt_id.sub analyticAt_const
    have han_zeta : AnalyticAt ℂ riemannZeta z := by
      have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
        fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt
      exact (hd.analyticOnNhd isOpen_compl_singleton) z hz1
    have hsub_ord : analyticOrderAt (fun w : ℂ ↦ w - 1) z = 0 :=
      han_sub.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hz1)
    have hmul : analyticOrderAt (fun w : ℂ ↦ (w - 1) * riemannZeta w) z =
        analyticOrderAt riemannZeta z := by
      change analyticOrderAt ((fun w : ℂ ↦ w - 1) * riemannZeta) z = _
      rw [analyticOrderAt_mul han_sub han_zeta, hsub_ord, zero_add]
    simp only [analyticOrderNatAt, hord_eq, hmul]
  · simp [hz]

end LocalZetaZeroCount

open Complex Real Metric LocalZetaZeroCount in
theorem local_count : Ingham.H1 := by
  refine ⟨7 / Real.log ((15 / 8 : ℝ) / (7 / 4)), ?_, fun k ↦ ?_⟩
  · have hlog : 0 < Real.log ((15 / 8 : ℝ) / (7 / 4)) := Real.log_pos (by norm_num)
    positivity
  · set S : Set ℂ := {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1}
    set t : ℝ := (k : ℝ) + 1 / 2
    set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    set M : ℝ := 50 * ((k : ℝ) + 3) ^ 2
    have hS_pos : ∀ z ∈ S, 0 < z.re ∧ 0 < z.im := fun z hz ↦
      ⟨by linarith [hz.1], lt_of_le_of_lt (Nat.cast_nonneg k) hz.2.2.1⟩
    have hS_ball : S ⊆ closedBall c (7 / 4) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm]
      have hre : (z - c).re = z.re - 2 := by simp [c]
      have him : (z - c).im = z.im - t := by simp [c]
      have hsq : ‖z - c‖ ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hre_le : (z.re - 2) * (z.re - 2) ≤ (3 / 2 : ℝ) * (3 / 2) := by
          nlinarith [hz.1, hz.2.1]
        have him_le : (z.im - t) * (z.im - t) ≤ (1 / 2 : ℝ) * (1 / 2) := by
          dsimp only [t]
          nlinarith [hz.2.2.1, hz.2.2.2]
        nlinarith
      nlinarith [norm_nonneg (z - c)]
    have hball_re : ∀ z ∈ closedBall c (15 / 8), (1 / 8 : ℝ) ≤ z.re := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have hre : |z.re - 2| ≤ 15 / 8 := by
        have h := Complex.abs_re_le_norm (z - c)
        simpa [c] using h.trans hz
      linarith [(abs_le.mp hre).1]
    have han : AnalyticOnNhd ℂ zetaOne (closedBall c (15 / 8)) :=
      analyticOnNhd_zetaOne.mono fun z hz ↦ by
        show 0 < z.re
        linarith [hball_re z hz]
    have hc_ge : (1 / 4 : ℝ) ≤ ‖zetaOne c‖ := one_fourth_le_norm_zetaOne_two_add t
    have hc_ne : zetaOne c ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hc_ge; norm_num at hc_ge
    have hM1 : 1 ≤ M := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      dsimp only [M]
      nlinarith
    have hMb : ∀ z ∈ sphere c (15 / 8), ‖zetaOne z‖ ≤ M := by
      intro z hz
      have hz_cl : z ∈ closedBall c (15 / 8) := sphere_subset_closedBall hz
      have hdist : ‖z - c‖ = 15 / 8 := by simpa [mem_sphere, dist_eq_norm] using hz
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hc_norm : ‖c‖ ≤ (k : ℝ) + 5 / 2 := by
        have h := Complex.norm_le_abs_re_add_abs_im c
        have hre : c.re = 2 := by simp [c]
        have him : c.im = t := by simp [c]
        rw [hre, him, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)] at h
        dsimp only [t] at h
        linarith
      have hz_norm : ‖z‖ ≤ 2 * ((k : ℝ) + 3) := by
        have htri : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
          simpa [add_sub_cancel] using norm_add_le c (z - c)
        linarith
      have hz1_norm : ‖z - 1‖ ≤ 3 * ((k : ℝ) + 3) := by
        have htri : ‖z - 1‖ ≤ ‖z‖ + 1 := by
          simpa using norm_sub_le z (1 : ℂ)
        linarith
      have hbd := norm_zetaOne_le_of_re_ge (hball_re z hz_cl)
      have hprod : 8 * ‖z‖ * ‖z - 1‖ ≤ 8 * (2 * ((k : ℝ) + 3)) * (3 * ((k : ℝ) + 3)) := by
        have h1 : 0 ≤ 8 * ‖z‖ := by positivity
        have h2 : 0 ≤ ‖z - 1‖ := norm_nonneg _
        nlinarith
      dsimp only [M]
      nlinarith
    have hJ := zeroCountOn_le_of_jensen (f := zetaOne) (c := c) (r := 7 / 4) (R := 15 / 8)
      (M := M) (by norm_num) (by norm_num) hM1 han hc_ne hMb hS_ball
    rw [← zeroCountOn_riemannZeta_eq_zetaOne hS_pos] at hJ
    have hlog_bd : Real.log (M / ‖zetaOne c‖) ≤ 7 * Real.log ((k : ℝ) + 3) := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_pos : 0 < M / ‖zetaOne c‖ := div_pos (by linarith) (by linarith)
      have hratio : M / ‖zetaOne c‖ ≤ ((k : ℝ) + 3) ^ (7 : ℕ) := by
        have h1 : M / ‖zetaOne c‖ ≤ 4 * M := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have h2 : (200 : ℝ) ≤ ((k : ℝ) + 3) ^ (5 : ℕ) := by
          calc (200 : ℝ) ≤ (3 : ℝ) ^ (5 : ℕ) := by norm_num
            _ ≤ ((k : ℝ) + 3) ^ (5 : ℕ) := by gcongr
        have h3 : 4 * M = 200 * ((k : ℝ) + 3) ^ (2 : ℕ) := by dsimp only [M]; ring
        have h4 : ((k : ℝ) + 3) ^ (5 : ℕ) * ((k : ℝ) + 3) ^ (2 : ℕ) =
            ((k : ℝ) + 3) ^ (7 : ℕ) := by ring
        nlinarith [sq_nonneg ((k : ℝ) + 3)]
      calc Real.log (M / ‖zetaOne c‖) ≤ Real.log (((k : ℝ) + 3) ^ (7 : ℕ)) :=
            Real.log_le_log hdiv_pos hratio
        _ = 7 * Real.log ((k : ℝ) + 3) := by rw [Real.log_pow]; norm_num
    have hlog_pos : 0 < Real.log ((15 / 8 : ℝ) / (7 / 4)) := Real.log_pos (by norm_num)
    calc (zeroCountOn riemannZeta S : ℝ)
        ≤ Real.log (M / ‖zetaOne c‖) / Real.log ((15 / 8 : ℝ) / (7 / 4)) := hJ
      _ ≤ (7 * Real.log ((k : ℝ) + 3)) / Real.log ((15 / 8 : ℝ) / (7 / 4)) := by gcongr
      _ = 7 / Real.log ((15 / 8 : ℝ) / (7 / 4)) * Real.log ((k : ℝ) + 3) := by ring
end LocalCount

-- Pass from the continuous mean square to samples spaced at least one unit apart.
section Discrete
namespace RiemannZeta
open Complex Real Filter Set Finset MeasureTheory
open scoped Topology
private lemma sobolev_pointwise_unit {F F' G : ℝ → ℝ}
    (hF : Continuous F) (hF' : Continuous F') (hG : Continuous G)
    (hderiv : ∀ t, HasDerivAt F (F' t) t) (hFG : ∀ t, |F' t| ≤ G t) (τ : ℝ) :
    F τ ≤ (∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t) +
      ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s := by
  have hG_nn : ∀ s, 0 ≤ G s := fun s ↦ (abs_nonneg (F' s)).trans (hFG s)
  have hpt : ∀ t ∈ Set.Icc (τ - 1 / 2) (τ + 1 / 2),
      F τ ≤ F t + ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := τ)
      (fun s _ ↦ hderiv s) (hF'.intervalIntegrable _ _)
    have hdiff_le : F τ - F t ≤ ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s := by
      rw [← hftc]
      rcases le_total t τ with hle | hle
      · have h1 : ∫ s in t..τ, F' s ≤ ∫ s in t..τ, G s :=
          intervalIntegral.integral_mono_on hle (hF'.intervalIntegrable _ _)
            (hG.intervalIntegrable _ _) fun s _ ↦ (le_abs_self _).trans (hFG s)
        refine h1.trans ?_
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set (hG.continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) (Eventually.of_forall hG_nn)
          (Eventually.of_forall fun s hs ↦ ⟨ht.1.trans_lt hs.1, hs.2.trans (by linarith)⟩)
      · rw [intervalIntegral.integral_symm τ t]
        have h1 : -(∫ s in τ..t, F' s) ≤ ∫ s in τ..t, G s := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_mono_on hle (hF'.neg.intervalIntegrable _ _)
            (hG.intervalIntegrable _ _) fun s _ ↦ (neg_le_abs _).trans (hFG s)
        refine h1.trans ?_
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set (hG.continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) (Eventually.of_forall hG_nn)
          (Eventually.of_forall fun s hs ↦ ⟨(by linarith : τ - 1 / 2 ≤ τ).trans_lt hs.1,
            hs.2.trans ht.2⟩)
    linarith
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s)
      volume (τ - 1 / 2) (τ + 1 / 2) := intervalIntegrable_const
  calc F τ = ∫ _ in (τ - 1 / 2)..(τ + 1 / 2), F τ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ t in (τ - 1 / 2)..(τ + 1 / 2), (F t + ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s) :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          ((hF.intervalIntegrable _ _).add hint_c) hpt
    _ = (∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t) + ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s := by
        rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _) hint_c,
          intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma sum_integral_unit_intervals_le (S : Finset ℝ) {A B : ℝ} (hAB : A ≤ B)
    (hsub : ∀ τ ∈ S, A ≤ τ - 1 / 2 ∧ τ + 1 / 2 ≤ B)
    (hsep : (S : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|))
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ t, 0 ≤ w t) :
    ∑ τ ∈ S, ∫ t in (τ - 1 / 2)..(τ + 1 / 2), w t ≤ ∫ t in A..B, w t := by
  set J : ℝ → Set ℝ := fun τ ↦ Set.Ioc (τ - 1 / 2) (τ + 1 / 2)
  have hJ_sub : ∀ τ ∈ S, J τ ⊆ Set.Ioc A B := fun τ hτ t ht ↦
    ⟨(hsub τ hτ).1.trans_lt ht.1, ht.2.trans (hsub τ hτ).2⟩
  have hJ_disj : Pairwise (Function.onFun Disjoint fun x : {τ // τ ∈ S} ↦ J x.1) :=
    fun x y hxy ↦ Set.disjoint_left.mpr fun t htx hty ↦ by
      have hsp : 1 ≤ |x.1 - y.1| := hsep x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)
      rcases le_total x.1 y.1 with hle | hle
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hsp; linarith [htx.2, hty.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsp; linarith [hty.2, htx.1]
  have hw_AB : IntegrableOn w (Set.Ioc A B) :=
    hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have heq : ∑ τ ∈ S, ∫ t in (τ - 1 / 2)..(τ + 1 / 2), w t =
      ∑ x : {τ // τ ∈ S}, ∫ t in J x.1, w t :=
    (sum_congr rfl fun τ _ ↦ intervalIntegral.integral_of_le (by linarith)).trans
      (sum_attach S fun τ ↦ ∫ t in J τ, w t).symm
  rw [heq, ← MeasureTheory.integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) hJ_disj
    (fun x ↦ hw_AB.mono_set (hJ_sub x.1 x.2)), intervalIntegral.integral_of_le hAB]
  exact setIntegral_mono_set hw_AB (Eventually.of_forall hw_nn)
    (Eventually.of_forall fun t ht ↦ by
      rcases Set.mem_iUnion.mp ht with ⟨x, htx⟩; exact hJ_sub x.1 x.2 htx)

private lemma discrete_mv_centered (N : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) (S : Finset ℝ)
    (hS : ∀ t ∈ S, |t| ≤ T / 2)
    (hsep : (S : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|)) :
    ∑ t ∈ S, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      40 * (T + (N : ℝ)) * Real.log ((N : ℝ) + 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set L : ℝ := Real.log ((N : ℝ) + 2)
  have hL_ge_log2 : Real.log 2 ≤ L :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hL_gt : (1 / 2 : ℝ) < L := by
    have := Real.log_two_gt_d9
    linarith
  have hL_pos : 0 < L := by linarith
  set a' : ℕ → ℂ := fun n ↦ (-I * ((Real.log n : ℝ) : ℂ)) * a n
  set D : (ℕ → ℂ) → ℝ → ℂ := fun c t ↦
    ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hD_exp : ∀ (c : ℕ → ℂ) (t : ℝ),
      D c t = ∑ n ∈ Finset.Icc 1 N,
        c n * Complex.exp ((-I * ((Real.log n : ℝ) : ℂ)) * (t : ℂ)) := fun c t ↦ by
    dsimp only [D]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [natCast_cpow_neg_mul_I (Finset.mem_Icc.mp hn).1]
    congr 2; push_cast; ring
  have hD_cont : ∀ c : ℕ → ℂ, Continuous (D c) := fun c ↦ by
    rw [show D c = fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        c n * Complex.exp ((-I * ((Real.log n : ℝ) : ℂ)) * (t : ℂ)) from funext (hD_exp c)]
    exact continuous_finsetSum _ fun _ _ ↦ by fun_prop
  have hD_deriv : ∀ t : ℝ, HasDerivAt (D a) (D a' t) t := fun t ↦ by
    rw [show D a = fun τ : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        a n * Complex.exp ((-I * ((Real.log n : ℝ) : ℂ)) * (τ : ℂ)) from funext (hD_exp a),
      hD_exp a' t]
    have hterm : ∀ n ∈ Finset.Icc 1 N, HasDerivAt
        (fun τ : ℝ ↦ a n * Complex.exp ((-I * ((Real.log n : ℝ) : ℂ)) * (τ : ℂ)))
        (a' n * Complex.exp ((-I * ((Real.log n : ℝ) : ℂ)) * (t : ℂ))) t := fun n _ ↦ by
      set c₀ : ℂ := -I * ((Real.log n : ℝ) : ℂ)
      have hlin : HasDerivAt (fun τ : ℝ ↦ c₀ * (τ : ℂ)) (c₀ * 1) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c₀
      have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (c₀ * (τ : ℂ)))
          (c₀ * Complex.exp (c₀ * (t : ℂ))) t := by
        simpa [mul_comm] using hlin.cexp
      have hmul := hexp.const_mul (a n)
      have hder : a' n * Complex.exp (c₀ * (t : ℂ)) = a n * (c₀ * Complex.exp (c₀ * (t : ℂ))) := by
        dsimp only [a', c₀]; ring
      rw [hder]
      exact hmul
    simpa [sum_fn] using HasDerivAt.sum hterm
  set F : ℝ → ℝ := fun t ↦ ‖D a t‖ ^ 2
  set F' : ℝ → ℝ := fun t ↦ 2 * (D a' t * starRingEnd ℂ (D a t)).re
  set Gf : ℝ → ℝ := fun t ↦ L * ‖D a t‖ ^ 2 + L⁻¹ * ‖D a' t‖ ^ 2
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    have hEq : F = fun τ : ℝ ↦ (D a τ * starRingEnd ℂ (D a τ)).re := funext fun τ ↦ by
      dsimp only [F]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hEq]
    have hd1 := hD_deriv t
    have hd2 : HasDerivAt (fun τ : ℝ ↦ starRingEnd ℂ (D a τ))
        (starRingEnd ℂ (D a' t)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hd1
    have hprod := hd1.mul hd2
    have hre : HasDerivAt (fun τ : ℝ ↦ (D a τ * starRingEnd ℂ (D a τ)).re)
        ((D a' t * starRingEnd ℂ (D a t) + D a t * starRingEnd ℂ (D a' t)).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
    have heq_d : (D a' t * starRingEnd ℂ (D a t) + D a t * starRingEnd ℂ (D a' t)).re =
        F' t := by
      dsimp only [F']
      rw [Complex.add_re]
      have hsym : (D a t * starRingEnd ℂ (D a' t)).re =
          (D a' t * starRingEnd ℂ (D a t)).re := by
        rw [← Complex.conj_re (D a t * starRingEnd ℂ (D a' t)), map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
        simp [mul_comm]
      linarith
    rwa [heq_d] at hre
  have hFG : ∀ t : ℝ, |F' t| ≤ Gf t := fun t ↦ by
    dsimp only [F']
    have h1 : |2 * (D a' t * starRingEnd ℂ (D a t)).re| ≤ 2 * ‖D a' t‖ * ‖D a t‖ := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      calc 2 * |(D a' t * starRingEnd ℂ (D a t)).re|
          ≤ 2 * ‖D a' t * starRingEnd ℂ (D a t)‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two
        _ = 2 * ‖D a' t‖ * ‖D a t‖ := by rw [norm_mul, Complex.norm_conj, mul_assoc]
    have hsq : 2 * ‖D a' t‖ * ‖D a t‖ * L ≤ L ^ 2 * ‖D a t‖ ^ 2 + ‖D a' t‖ ^ 2 := by
      nlinarith [sq_nonneg (L * ‖D a t‖ - ‖D a' t‖)]
    have hdiv : 2 * ‖D a' t‖ * ‖D a t‖ ≤ (L ^ 2 * ‖D a t‖ ^ 2 + ‖D a' t‖ ^ 2) / L :=
      (le_div_iff₀ hL_pos).mpr hsq
    have heq : (L ^ 2 * ‖D a t‖ ^ 2 + ‖D a' t‖ ^ 2) / L = Gf t := by
      dsimp only [Gf]; field_simp [hL_pos.ne']
    linarith
  have hF_cont : Continuous F := (continuous_pow 2).comp (hD_cont a).norm
  have hF'_cont : Continuous F' := by
    dsimp only [F']
    exact continuous_const.mul (Complex.continuous_re.comp ((hD_cont a').mul
      (Complex.continuous_conj.comp (hD_cont a))))
  have hG_cont : Continuous Gf :=
    (continuous_const.mul ((continuous_pow 2).comp (hD_cont a).norm)).add
      (continuous_const.mul ((continuous_pow 2).comp (hD_cont a').norm))
  set T₁ : ℝ := (T + 1) / 2
  have hT₁_ge : 1 ≤ T₁ := by dsimp only [T₁]; linarith
  have hT₁_le : T₁ ≤ T := by dsimp only [T₁]; linarith
  have hsob_sum : ∑ τ ∈ S, F τ ≤
      (∫ t in (-T₁)..T₁, F t) + ∫ t in (-T₁)..T₁, Gf t := by
    have hsub : ∀ τ ∈ S, -T₁ ≤ τ - 1 / 2 ∧ τ + 1 / 2 ≤ T₁ := fun τ hτ ↦ by
      have := abs_le.mp (hS τ hτ); dsimp only [T₁]; exact ⟨by linarith, by linarith⟩
    calc ∑ τ ∈ S, F τ
        ≤ ∑ τ ∈ S, ((∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t) +
            ∫ s in (τ - 1 / 2)..(τ + 1 / 2), Gf s) :=
          sum_le_sum fun τ _ ↦ sobolev_pointwise_unit hF_cont hF'_cont hG_cont
            hF_deriv hFG τ
      _ = (∑ τ ∈ S, ∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t) +
            ∑ τ ∈ S, ∫ s in (τ - 1 / 2)..(τ + 1 / 2), Gf s := sum_add_distrib
      _ ≤ (∫ t in (-T₁)..T₁, F t) + ∫ t in (-T₁)..T₁, Gf t :=
          add_le_add (sum_integral_unit_intervals_le S (by linarith) hsub hsep hF_cont
            fun _ ↦ sq_nonneg _)
            (sum_integral_unit_intervals_le S (by linarith) hsub hsep hG_cont
              fun _ ↦ add_nonneg (mul_nonneg hL_pos.le (sq_nonneg _))
                (mul_nonneg (inv_nonneg.mpr hL_pos.le) (sq_nonneg _)))
  have hG_int : ∫ t in (-T₁)..T₁, Gf t =
      L * (∫ t in (-T₁)..T₁, ‖D a t‖ ^ 2) +
        L⁻¹ * (∫ t in (-T₁)..T₁, ‖D a' t‖ ^ 2) := by
    have hcont1 : Continuous (fun t : ℝ ↦ L * ‖D a t‖ ^ 2) :=
      continuous_const.mul ((continuous_pow 2).comp (hD_cont a).norm)
    have hcont2 : Continuous (fun t : ℝ ↦ L⁻¹ * ‖D a' t‖ ^ 2) :=
      continuous_const.mul ((continuous_pow 2).comp (hD_cont a').norm)
    dsimp only [Gf]
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have ha'_le : ∑ n ∈ Finset.Icc 1 N, ‖a' n‖ ^ 2 ≤
      L ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun n hn ↦ ?_
    have hn_mem := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_mem.1
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn_mem.1)
    have hlog_le : Real.log n ≤ L :=
      Real.log_le_log hn_pos (by linarith [Nat.cast_le (α := ℝ).mpr hn_mem.2])
    have hna : ‖a' n‖ = Real.log n * ‖a n‖ := by
      dsimp only [a']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hlog_nn]
    rw [hna, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _)
  set Q : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  have hQ_nn : 0 ≤ Q := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hI0 : ∫ t in (-T₁)..T₁, ‖D a t‖ ^ 2 ≤ 10 * (T + (N : ℝ)) * Q := by
    refine (integral_norm_dirichletSum_sq_le N a hT₁_ge).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hQ_nn
  have hI1 : ∫ t in (-T₁)..T₁, ‖D a' t‖ ^ 2 ≤ 10 * (T + (N : ℝ)) * (L ^ 2 * Q) := by
    refine (integral_norm_dirichletSum_sq_le N a' hT₁_ge).trans ?_
    refine (mul_le_mul_of_nonneg_left ha'_le (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) hQ_nn)
  have hcomb : (1 + L) * (10 * (T + (N : ℝ)) * Q) +
      L⁻¹ * (10 * (T + (N : ℝ)) * (L ^ 2 * Q)) =
      (1 + 2 * L) * (10 * (T + (N : ℝ)) * Q) := by
    field_simp [hL_pos.ne']; ring
  calc ∑ t ∈ S, ‖D a t‖ ^ 2
      ≤ (∫ t in (-T₁)..T₁, F t) + ∫ t in (-T₁)..T₁, Gf t := hsob_sum
    _ = (1 + L) * (∫ t in (-T₁)..T₁, ‖D a t‖ ^ 2) +
          L⁻¹ * (∫ t in (-T₁)..T₁, ‖D a' t‖ ^ 2) := by
        rw [hG_int]; dsimp only [F]; ring
    _ ≤ (1 + L) * (10 * (T + (N : ℝ)) * Q) +
          L⁻¹ * (10 * (T + (N : ℝ)) * (L ^ 2 * Q)) :=
        add_le_add (mul_le_mul_of_nonneg_left hI0 (by linarith))
          (mul_le_mul_of_nonneg_left hI1 (inv_nonneg.mpr hL_pos.le))
    _ = (1 + 2 * L) * (10 * (T + (N : ℝ)) * Q) := hcomb
    _ ≤ (4 * L) * (10 * (T + (N : ℝ)) * Q) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 40 * (T + (N : ℝ)) * L * Q := by ring

end RiemannZeta

open Finset in
theorem discrete_mean : Ingham.H4 := by
  classical
  refine ⟨40, by norm_num, fun N b T₀ T P hT hP hsep ↦ ?_⟩
  set m₀ : ℝ := T₀ + T / 2
  set S : Finset ℝ := P.image (fun x ↦ x - m₀)
  set a : ℕ → ℂ := fun n ↦ b n * (n : ℂ) ^ (-(Complex.I * (m₀ : ℂ)))
  have hinj : Set.InjOn (fun x : ℝ ↦ x - m₀) P := fun x _ y _ hxy ↦ by linarith
  have hS : ∀ t ∈ S, |t| ≤ T / 2 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h1, h2⟩ := hP x hx
    dsimp only [m₀]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsepS : (S : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|) := by
    intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₁)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₂)
    have hxy : x ≠ y := fun h ↦ hne (h ▸ rfl)
    simpa only [sub_sub_sub_cancel_right] using hsep x hx y hy hxy
  have hsum_eq :
      ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * (x : ℂ)))‖ ^ 2 =
        ∑ t ∈ S, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
    symm
    rw [sum_image hinj]
    refine sum_congr rfl fun x _ ↦ ?_
    congr 2
    refine sum_congr rfl fun n hn ↦ ?_
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    dsimp only [a]
    rw [mul_assoc, ← Complex.cpow_add _ _ hn_ne]
    congr 2
    push_cast
    ring
  have hnorm_eq : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
    refine sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    dsimp only [a]
    rw [norm_mul, show -(Complex.I * (m₀ : ℂ)) = -(m₀ : ℂ) * Complex.I by ring,
      RiemannZeta.norm_natCast_cpow_neg_mul_I hn1 m₀, mul_one]
  rw [hsum_eq, ← hnorm_eq]
  exact RiemannZeta.discrete_mv_centered N a hT S hS hsepS
end Discrete

-- Mollified zero detection with the Gaussian Mellin kernel.
noncomputable section
open Finset Interval MeasureTheory Complex Topology Filter Set Asymptotics Real
namespace H3Proof

open Real MeasureTheory Complex Filter Topology Set

theorem gauss_line (c L : ℝ) :
    ∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) =
      (Real.sqrt π : ℂ) * Complex.exp (-(L : ℂ) ^ 2 / 4) := by
  have key : ∀ v : ℝ, ((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L =
      (-1 : ℂ) * (v : ℂ) ^ 2 + (I * (2 * c - L)) * v + (c ^ 2 - c * L) := by
    intro v
    ring_nf
    rw [I_sq]
    ring
  simp_rw [key]
  rw [integral_cexp_quadratic (by norm_num : ((-1 : ℂ)).re < 0)]
  have h1 : ((π : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt π : ℂ) := by
    rw [neg_neg, div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
    norm_num
  rw [h1]
  congr 1
  congr 1
  ring_nf
  rw [I_sq]
  ring

theorem inv_eq_laplace {w : ℂ} (hw : 0 < w.re) :
    ∫ u : ℝ in Set.Ioi 0, Complex.exp (-w * u) = 1 / w := by
  have h := integral_exp_mul_complex_Ioi (a := -w) (by simp; linarith) 0
  have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
  rw [h]
  simp

theorem norm_integrand (c v L u : ℝ) :
    ‖Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L + u : ℝ) : ℂ))‖ =
      Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) * Real.exp (-c * u) := by
  rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp [sq, Complex.mul_re, Complex.add_re, Complex.sub_re]
  ring

theorem integrable_prod_integrand {c : ℝ} (hc : 0 < c) (L : ℝ) :
    Integrable (fun p : ℝ × ℝ => Complex.exp (((c : ℂ) + p.1 * I) ^ 2 -
      ((c : ℂ) + p.1 * I) * ((L + p.2 : ℝ) : ℂ))) (volume.prod (volume.restrict (Set.Ioi 0))) := by
  have hf : Integrable (fun v : ℝ => (Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) : ℝ)) volume := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.exp (c ^ 2 - c * L))
    simpa using this
  have hg : Integrable (fun u : ℝ => Real.exp (-c * u)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hprod := hf.mul_prod hg
  refine hprod.mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_)
    fun_prop
  · refine Filter.Eventually.of_forall (fun p => ?_)
    rw [norm_integrand]

theorem mellin_pos {c : ℝ} (hc : 0 < c) (L : ℝ) :
    ∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) / ((c : ℂ) + v * I) =
      (Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L + u : ℝ) : ℂ) ^ 2 / 4) := by
  have step1 : ∀ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) /
      ((c : ℂ) + v * I) = ∫ u : ℝ in Set.Ioi 0,
        Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L + u : ℝ) : ℂ)) := by
    intro v
    have hre : 0 < ((c : ℂ) + v * I).re := by simp; exact hc
    rw [div_eq_mul_one_div, ← inv_eq_laplace hre, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [step1]
  rw [integral_integral_swap (integrable_prod_integrand hc L)]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  simp only
  rw [gauss_line c (L + u)]

noncomputable def Vfun (y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi 0, Real.exp (-(Real.log y + u) ^ 2 / 4)

noncomputable def phi (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 4) / (2 * Real.sqrt Real.pi)

lemma sqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  have := sqrt_pi_pos
  unfold phi; positivity

lemma integrable_gauss4 : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 4)) := by
  have h := integrable_exp_neg_mul_sq (b := (1/4 : ℝ)) (by norm_num)
  exact h.congr (Eventually.of_forall fun x => congrArg Real.exp (by ring))

lemma integral_gauss4 : ∫ x : ℝ, Real.exp (-x ^ 2 / 4) = 2 * Real.sqrt Real.pi := by
  have h := integral_gaussian (1/4 : ℝ)
  have h1 : (fun x : ℝ => Real.exp (-x ^ 2 / 4)) = fun x => Real.exp (-(1/4) * x ^ 2) := by
    funext x; congr 1; ring
  rw [h1, h, show Real.pi / (1/4) = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

lemma integrable_phi : Integrable phi := by
  unfold phi; exact integrable_gauss4.div_const _

lemma integral_phi : ∫ x, phi x = 1 := by
  have := sqrt_pi_pos
  unfold phi; rw [integral_div, integral_gauss4]; field_simp

lemma integral_Ioi_shift (g : ℝ → ℝ) (s : ℝ) :
    ∫ u in Set.Ioi (0:ℝ), g (s + u) = ∫ x in Set.Ioi s, g x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun x => (Set.Ioi s).indicator g x) s]
  congr 1; funext u
  by_cases hu : 0 < u
  · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0:ℝ) from hu),
      Set.indicator_of_mem (show u + s ∈ Set.Ioi s by simp [hu]), add_comm]
  · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0:ℝ) from hu),
      Set.indicator_of_notMem (show u + s ∉ Set.Ioi s by simpa using hu)]

lemma V_eq (y : ℝ) : Vfun y = ∫ x in Set.Ioi (Real.log y), phi x := by
  unfold Vfun phi
  have h := integral_Ioi_shift (fun x => Real.exp (-x ^ 2 / 4)) (Real.log y)
  rw [integral_div, h]
  ring

lemma V_nonneg (y : ℝ) : 0 ≤ Vfun y := by
  rw [V_eq]; exact setIntegral_nonneg measurableSet_Ioi (fun x _ => phi_nonneg x)

lemma V_le_one (y : ℝ) : Vfun y ≤ 1 := by
  rw [V_eq, ← integral_phi]
  exact setIntegral_le_integral integrable_phi (Eventually.of_forall phi_nonneg)

lemma V_le_exp {y : ℝ} (hy : 1 ≤ y) : Vfun y ≤ Real.exp (-(Real.log y) ^ 2 / 4) := by
  unfold Vfun
  have hA0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hmono : ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4) ≤
      ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y) ^ 2 / 4) * Real.exp (-u ^ 2 / 4) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun u => (Real.exp_pos _).le)
      (integrable_gauss4.integrableOn.const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    show Real.exp _ ≤ Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hu' : 0 < u := hu
    nlinarith [mul_nonneg hA0 hu'.le]
  have hI : ∫ u in Set.Ioi (0:ℝ), Real.exp (-u ^ 2 / 4) ≤ 2 * Real.sqrt Real.pi := by
    rw [← integral_gauss4]
    exact setIntegral_le_integral integrable_gauss4
      (Eventually.of_forall fun u => (Real.exp_pos _).le)
  rw [integral_const_mul] at hmono
  have hpos := sqrt_pi_pos
  calc 1 / (2 * Real.sqrt Real.pi) * ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4)
      ≤ 1 / (2 * Real.sqrt Real.pi) *
          (Real.exp (-(Real.log y) ^ 2 / 4) * (2 * Real.sqrt Real.pi)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hmono.trans (mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le)
    _ = Real.exp (-(Real.log y) ^ 2 / 4) := by field_simp

lemma V_inv {Y : ℝ} (_hY : 0 < Y) : Vfun (1 / Y) = 1 - Vfun Y := by
  rw [V_eq, V_eq, one_div, Real.log_inv, ← integral_phi]
  have hi := integrable_phi
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := -Real.log Y) hi.integrableOn hi.integrableOn
  have h2 : ∫ x in Set.Iic (-Real.log Y), phi x = ∫ x in Set.Ioi (Real.log Y), phi x := by
    rw [← integral_comp_neg_Ioi]
    congr 1; funext x; unfold phi; ring_nf
  linarith

theorem strip_identity (f : ℂ → ℂ) (xl xr p a b : ℝ) (hb : b < p) (ha : p < a)
    (hdiff : ∀ w : ℂ, w.im ≠ p → DifferentiableAt ℂ f w)
    (hR : Integrable (fun v : ℝ => f (xr + v * I)))
    (hL : Integrable (fun v : ℝ => f (xl + v * I)))
    (htop : Tendsto (fun T : ℝ => ∫ x in xl..xr, f (x + T * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in xl..xr, f (x + T * I)) atBot (𝓝 0)) :
    I * ((∫ v : ℝ, f (xr + v * I)) - ∫ v : ℝ, f (xl + v * I)) =
      (∫ x in xl..xr, f (x + b * I)) - (∫ x in xl..xr, f (x + a * I)) +
        I * ∫ y in b..a, (f (xr + y * I) - f (xl + y * I)) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ, D = fun y : ℝ => f (xr + y * I) - f (xl + y * I) := ⟨_, rfl⟩
  have hDi : Integrable D := by rw [hD]; exact hR.sub hL
  have hrect : ∀ y0 y1 : ℝ, y0 ≤ y1 → (y1 < p ∨ p < y0) →
      I * ∫ y in y0..y1, D y =
        (∫ x in xl..xr, f (x + y1 * I)) - ∫ x in xl..xr, f (x + y0 * I) := by
    intro y0 y1 hy hp
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨xl, y0⟩ ⟨xr, y1⟩
      (by
        intro w hw
        have h2 : w.im ∈ Set.uIcc y0 y1 := hw.2
        rw [Set.uIcc_of_le hy] at h2
        apply (hdiff w _).differentiableWithinAt
        rcases hp with hp | hp
        · exact ne_of_lt (by linarith [h2.2])
        · exact ne_of_gt (by linarith [h2.1]))
    dsimp only at hC
    have hR' : IntervalIntegrable (fun y : ℝ => f (xr + y * I)) volume y0 y1 :=
      hR.intervalIntegrable
    have hL' : IntervalIntegrable (fun y : ℝ => f (xl + y * I)) volume y0 y1 :=
      hL.intervalIntegrable
    rw [hD, intervalIntegral.integral_sub hR' hL']
    rw [smul_eq_mul, smul_eq_mul] at hC
    linear_combination hC
  have hup : I * ∫ y in Set.Ioi a, D y = -(∫ x in xl..xr, f (x + a * I)) := by
    have h1 : Tendsto (fun T : ℝ => I * ∫ y in a..T, D y) atTop
        (𝓝 (I * ∫ y in Set.Ioi a, D y)) :=
      (intervalIntegral_tendsto_integral_Ioi a hDi.integrableOn tendsto_id).const_mul I
    have h2 : Tendsto (fun T : ℝ => I * ∫ y in a..T, D y) atTop
        (𝓝 (0 - ∫ x in xl..xr, f (x + a * I))) := by
      refine (htop.sub_const _).congr' ?_
      filter_upwards [eventually_ge_atTop a] with T hT
      exact (hrect a T hT (Or.inr ha)).symm
    rw [tendsto_nhds_unique h1 h2, zero_sub]
  have hdown : I * ∫ y in Set.Iic b, D y = ∫ x in xl..xr, f (x + b * I) := by
    have h1 : Tendsto (fun T : ℝ => I * ∫ y in T..b, D y) atBot
        (𝓝 (I * ∫ y in Set.Iic b, D y)) :=
      (intervalIntegral_tendsto_integral_Iic b hDi.integrableOn tendsto_id).const_mul I
    have h2 : Tendsto (fun T : ℝ => I * ∫ y in T..b, D y) atBot
        (𝓝 ((∫ x in xl..xr, f (x + b * I)) - 0)) := by
      refine (hbot.const_sub _).congr' ?_
      filter_upwards [eventually_le_atBot b] with T hT
      exact (hrect T b hT (Or.inl hb)).symm
    rw [tendsto_nhds_unique h1 h2, sub_zero]
  have hsplit : ∫ v : ℝ, D v =
      (∫ y in Set.Iic b, D y) + (∫ y in b..a, D y) + ∫ y in Set.Ioi a, D y := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hDi.integrableOn hDi.integrableOn (b := a),
      ← intervalIntegral.integral_Iic_sub_Iic hDi.integrableOn hDi.integrableOn (a := b) (b := a)]
    ring
  have hsub : (∫ v : ℝ, f (xr + v * I)) - ∫ v : ℝ, f (xl + v * I) = ∫ v : ℝ, D v := by
    rw [hD]; exact (integral_sub hR hL).symm
  have hmid : (∫ y in b..a, (f (xr + y * I) - f (xl + y * I))) = ∫ y in b..a, D y := by
    rw [hD]
  rw [hsub, hsplit, hmid, mul_add, mul_add, hup, hdown]
  ring

lemma norm_cexp_sq (w : ℂ) : ‖Complex.exp (w ^ 2)‖ = Real.exp (w.re ^ 2 - w.im ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq]

lemma integrable_pg {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : ℝ => (1 + |v|) * Real.exp (-b * v ^ 2)) := by
  have h0 : Integrable (fun v : ℝ => Real.exp (-b * v ^ 2)) := integrable_exp_neg_mul_sq hb
  have h1 : Integrable (fun v : ℝ => v * Real.exp (-b * v ^ 2)) := integrable_mul_exp_neg_mul_sq hb
  refine (h0.add h1.norm).congr (Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  ring

lemma integrable_pg1 : Integrable (fun v : ℝ => (1 + |v|) * Real.exp (-v ^ 2)) := by
  have := integrable_pg (b := 1) one_pos
  simpa using this

lemma tendsto_poly_gauss (n : ℕ) :
    Tendsto (fun y : ℝ => (1 + y) ^ n * Real.exp (-y ^ 2)) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (2 ^ n)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    calc (1 + y) ^ n * Real.exp (-y ^ 2) ≤ (2 * y) ^ n * Real.exp (-y) := by
          gcongr
          · linarith
          · nlinarith
      _ = 2 ^ n * (y ^ n * Real.exp (-y)) := by ring

lemma tendsto_pg_abs (l : Filter ℝ) (hl : Tendsto (fun T : ℝ => |T|) l atTop) :
    Tendsto (fun T : ℝ => (1 + |T|) * Real.exp (-T ^ 2)) l (𝓝 0) := by
  have h := (tendsto_poly_gauss 1).comp hl
  refine h.congr (fun T => ?_)
  simp [sq_abs]

lemma cont_line {f : ℂ → ℂ} {c : ℝ} (h : ∀ v : ℝ, DifferentiableAt ℂ f (c + v * I)) :
    Continuous (fun v : ℝ => f (c + v * I)) :=
  continuous_iff_continuousAt.2 fun v =>
    ContinuousAt.comp (g := f) (h v).continuousAt (by fun_prop)

lemma zeta_bd {s : ℂ} (h1 : 1/2 ≤ s.re) (h2 : s.re ≤ 5/2) (h3 : 1/2 ≤ ‖1 - s‖) :
    ‖riemannZeta s‖ ≤ 8 * (1 + |s.im|) := by
  have hs1 : s ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at h3; linarith
  have h := RiemannZeta.norm_riemannZeta_sub_sum_le (N := 1) le_rfl (by linarith) hs1
  simp only [Nat.cast_one, Real.one_rpow, Finset.Icc_self, sum_singleton,
    Complex.one_cpow, mul_one, norm_sub_rev s 1] at h
  have ht := norm_le_norm_sub_add (riemannZeta s) 1
  rw [norm_one] at ht
  have ha : 1 / ‖1 - s‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hb : ‖s‖ / s.re ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg s]
  have hc : ‖s‖ ≤ s.re + |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s; rwa [abs_of_pos (by linarith)] at this
  nlinarith [abs_nonneg s.im]

end H3Proof

namespace H3Proof

open Real MeasureTheory Complex Filter Topology Set

noncomputable def Mx (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-s)

lemma Mx_differentiable (N : ℕ) : Differentiable ℂ (Mx N) := by
  intro s
  unfold Mx
  apply DifferentiableAt.fun_sum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (by omega : n ≠ 0)
  exact (differentiableAt_const _).mul ((differentiableAt_id.neg).const_cpow (Or.inl hn0))

lemma norm_Mx_le (N : ℕ) {s : ℂ} (hs : 0 ≤ s.re) : ‖Mx N s‖ ≤ N := by
  unfold Mx
  calc _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-s)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (1:ℝ) := by
        apply sum_le_sum; intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
        have h1 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have h2 : (n:ℝ) ^ (-s).re ≤ 1 := by
          apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1)
          simp only [Complex.neg_re]; linarith
        calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
          _ = 1 := by ring
    _ = N := by simp

noncomputable def gfun (N : ℕ) (ρ : ℂ) (Y : ℝ) (w : ℂ) : ℂ :=
  riemannZeta (ρ + w) * Mx N (ρ + w) * (Y : ℂ) ^ w

noncomputable def Hfun (N : ℕ) (ρ : ℂ) (Y : ℝ) (w : ℂ) : ℂ :=
  dslope (gfun N ρ Y) 0 w * Complex.exp (w ^ 2)

lemma H_eq {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) {w : ℂ} (hw : w ≠ 0) :
    Hfun N ρ Y w =
      riemannZeta (ρ + w) * Mx N (ρ + w) * (Y : ℂ) ^ w * Complex.exp (w ^ 2) / w := by
  unfold Hfun
  rw [dslope_of_ne _ hw, slope_def_field]
  simp only [gfun, add_zero, hρ, zero_mul, sub_zero]
  ring

lemma norm_H {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) {w : ℂ}
    (hw : w ≠ 0) :
    ‖Hfun N ρ Y w‖ = ‖riemannZeta (ρ + w)‖ * ‖Mx N (ρ + w)‖ * Y ^ w.re *
      Real.exp (w.re ^ 2 - w.im ^ 2) / ‖w‖ := by
  rw [H_eq hρ hw, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hY, norm_cexp_sq]

lemma g_diffAt (N : ℕ) (ρ : ℂ) {Y : ℝ} (hY : 0 < Y) {w : ℂ} (hw : ρ + w ≠ 1) :
    DifferentiableAt ℂ (gfun N ρ Y) w := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have h1 : DifferentiableAt ℂ (fun w => riemannZeta (ρ + w)) w :=
    (differentiableAt_riemannZeta hw).comp w ((differentiableAt_const ρ).add differentiableAt_id)
  have h2 : DifferentiableAt ℂ (fun w => Mx N (ρ + w)) w :=
    (Mx_differentiable N _).comp w ((differentiableAt_const ρ).add differentiableAt_id)
  exact (h1.mul h2).mul (differentiableAt_id.const_cpow (Or.inl hY'))

lemma H_diffAt (N : ℕ) {ρ : ℂ} {Y : ℝ} (hY : 0 < Y) (hρ1 : ρ ≠ 1) {w : ℂ} (hw : ρ + w ≠ 1) :
    DifferentiableAt ℂ (Hfun N ρ Y) w := by
  have hU : IsOpen {w : ℂ | ρ + w ≠ 1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h0 : (0 : ℂ) ∈ {w : ℂ | ρ + w ≠ 1} := by simpa using hρ1
  have hg : DifferentiableOn ℂ (gfun N ρ Y) {w : ℂ | ρ + w ≠ 1} :=
    fun w hw => (g_diffAt N ρ hY hw).differentiableWithinAt
  have hd := (differentiableOn_dslope (hU.mem_nhds h0)).2 hg
  have h1 := (hd w hw).differentiableAt (hU.mem_nhds hw)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w ^ 2)) w := by fun_prop
  exact h1.mul h2

lemma line_bound {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) (hγ : 0 ≤ ρ.im)
    {x : ℝ} (hx : ρ.re + x = 1/2 ∨ ρ.re + x = 5/2) (hx0 : x ≠ 0) (v : ℝ) :
    ‖Hfun N ρ Y (x + v * I)‖ ≤
      (8 * (1 + ρ.im) * N * Y ^ x * Real.exp (x ^ 2) / |x|) * ((1 + |v|) * Real.exp (-v ^ 2)) := by
  have hw : (x : ℂ) + v * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hx0 this
  have hre : ((x : ℂ) + v * I).re = x := by simp
  have him : ((x : ℂ) + v * I).im = v := by simp
  rw [norm_H hρ hY hw, hre, him]
  have hsre : (ρ + ((x : ℂ) + v * I)).re = ρ.re + x := by simp
  have hsim : (ρ + ((x : ℂ) + v * I)).im = ρ.im + v := by simp
  have h1s : 1/2 ≤ ‖1 - (ρ + ((x : ℂ) + v * I))‖ := by
    have := Complex.abs_re_le_norm (1 - (ρ + ((x : ℂ) + v * I)))
    rw [Complex.sub_re, Complex.one_re, hsre] at this
    rcases hx with h | h <;> rw [h] at this <;> norm_num at this <;> linarith
  have hz := zeta_bd (by rw [hsre]; rcases hx with h | h <;> norm_num [h])
    (by rw [hsre]; rcases hx with h | h <;> norm_num [h]) h1s
  rw [hsim] at hz
  have hz' : ‖riemannZeta (ρ + ((x : ℂ) + v * I))‖ ≤ 8 * (1 + ρ.im) * (1 + |v|) := by
    refine hz.trans ?_
    have := abs_add_le ρ.im v
    rw [abs_of_nonneg hγ] at this
    nlinarith [abs_nonneg v]
  have hM := norm_Mx_le N (s := ρ + ((x : ℂ) + v * I))
    (by rw [hsre]; rcases hx with h | h <;> norm_num [h])
  have hnw : |x| ≤ ‖(x : ℂ) + v * I‖ := by
    have := Complex.abs_re_le_norm ((x : ℂ) + v * I); rwa [hre] at this
  have hx0' : 0 < |x| := abs_pos.mpr hx0
  have hYx : 0 < Y ^ x := Real.rpow_pos_of_pos hY x
  have hexp : Real.exp (x ^ 2 - v ^ 2) = Real.exp (x ^ 2) * Real.exp (-v ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  calc ‖riemannZeta (ρ + ((x : ℂ) + v * I))‖ * ‖Mx N (ρ + ((x : ℂ) + v * I))‖ * Y ^ x *
        (Real.exp (x ^ 2) * Real.exp (-v ^ 2)) / ‖(x : ℂ) + v * I‖
      ≤ (8 * (1 + ρ.im) * (1 + |v|)) * N * Y ^ x *
        (Real.exp (x ^ 2) * Real.exp (-v ^ 2)) / |x| := by
        apply div_le_div₀ (by positivity) _ hx0' hnw
        gcongr
    _ = _ := by ring

lemma line_cont {N : ℕ} {ρ : ℂ} {Y : ℝ} (hY : 0 < Y) (hρ1 : ρ ≠ 1)
    {x : ℝ} (hx : ρ.re + x ≠ 1) : Continuous (fun v : ℝ => Hfun N ρ Y (x + v * I)) := by
  refine cont_line fun v => H_diffAt N hY hρ1 ?_
  intro h; have := congrArg Complex.re h; simp at this; exact hx this

lemma line_integrable {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y)
    (hγ : 0 ≤ ρ.im) (hρ1 : ρ ≠ 1)
    {x : ℝ} (hx : ρ.re + x = 1/2 ∨ ρ.re + x = 5/2) (hx0 : x ≠ 0) :
    Integrable (fun v : ℝ => Hfun N ρ Y (x + v * I)) := by
  refine (integrable_pg1.const_mul (8 * (1 + ρ.im) * N * Y ^ x * Real.exp (x ^ 2) / |x|)).mono'
    (line_cont hY hρ1 (by rcases hx with h | h <;> rw [h] <;> norm_num)).aestronglyMeasurable
    (Eventually.of_forall fun v => line_bound hρ hY hγ hx hx0 v)

lemma horiz_bound {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 1 ≤ Y) (hγ : 0 ≤ ρ.im)
    {x T : ℝ} (hx1 : 1/2 ≤ ρ.re + x) (hx2 : ρ.re + x ≤ 5/2) (hx3 : -2 ≤ x) (hx4 : x ≤ 2)
    (hT : ρ.im + 2 ≤ |T|) :
    ‖Hfun N ρ Y (x + T * I)‖ ≤
      (8 * (1 + ρ.im) * N * Y ^ (2:ℝ) * Real.exp 4) * ((1 + |T|) * Real.exp (-T ^ 2)) := by
  have hY0 : 0 < Y := by linarith
  have hT1 : 1 ≤ |T| := by linarith
  have hw : (x : ℂ) + T * I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; rw [this] at hT1; simp at hT1; linarith
  have hre : ((x : ℂ) + T * I).re = x := by simp
  have him : ((x : ℂ) + T * I).im = T := by simp
  rw [norm_H hρ hY0 hw, hre, him]
  have hsre : (ρ + ((x : ℂ) + T * I)).re = ρ.re + x := by simp
  have hsim : (ρ + ((x : ℂ) + T * I)).im = ρ.im + T := by simp
  have hgT : 2 ≤ |ρ.im + T| := by
    have := abs_sub_abs_le_abs_sub T (-ρ.im)
    rw [abs_neg, abs_of_nonneg hγ, sub_neg_eq_add, add_comm T] at this
    linarith
  have h1s : 1/2 ≤ ‖1 - (ρ + ((x : ℂ) + T * I))‖ := by
    have := Complex.abs_im_le_norm (1 - (ρ + ((x : ℂ) + T * I)))
    rw [Complex.sub_im, Complex.one_im, hsim, zero_sub, abs_neg] at this
    linarith
  have hz := zeta_bd (by rw [hsre]; exact hx1) (by rw [hsre]; exact hx2) h1s
  rw [hsim] at hz
  have hz' : ‖riemannZeta (ρ + ((x : ℂ) + T * I))‖ ≤ 8 * (1 + ρ.im) * (1 + |T|) := by
    refine hz.trans ?_
    have := abs_add_le ρ.im T
    rw [abs_of_nonneg hγ] at this
    nlinarith [abs_nonneg T]
  have hM := norm_Mx_le N (s := ρ + ((x : ℂ) + T * I)) (by rw [hsre]; linarith)
  have hnw : 1 ≤ ‖(x : ℂ) + T * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + T * I); rw [him] at this; linarith
  have hYx : Y ^ x ≤ Y ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le hY hx4
  have hYx0 : 0 < Y ^ x := Real.rpow_pos_of_pos hY0 x
  have hexp : Real.exp (x ^ 2 - T ^ 2) ≤ Real.exp 4 * Real.exp (-T ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  calc ‖riemannZeta (ρ + ((x : ℂ) + T * I))‖ * ‖Mx N (ρ + ((x : ℂ) + T * I))‖ * Y ^ x *
        Real.exp (x ^ 2 - T ^ 2) / ‖(x : ℂ) + T * I‖
      ≤ ‖riemannZeta (ρ + ((x : ℂ) + T * I))‖ * ‖Mx N (ρ + ((x : ℂ) + T * I))‖ * Y ^ x *
        Real.exp (x ^ 2 - T ^ 2) / 1 := by
        apply div_le_div_of_nonneg_left (by positivity) one_pos hnw
    _ ≤ (8 * (1 + ρ.im) * (1 + |T|)) * N * Y ^ (2:ℝ) * (Real.exp 4 * Real.exp (-T ^ 2)) := by
        rw [div_one]; gcongr
    _ = _ := by ring

lemma horiz_decay {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 1 ≤ Y) (hγ : 0 ≤ ρ.im)
    {xl xr : ℝ} (hlr : xl ≤ xr) (hx1 : 1/2 ≤ ρ.re + xl) (hx2 : ρ.re + xr ≤ 5/2) (hx3 : -2 ≤ xl)
    (hx4 : xr ≤ 2) (l : Filter ℝ) (hl : Tendsto (fun T : ℝ => |T|) l atTop) :
    Tendsto (fun T : ℝ => ∫ x in xl..xr, Hfun N ρ Y (x + T * I)) l (𝓝 0) := by
  set K := 8 * (1 + ρ.im) * N * Y ^ (2:ℝ) * Real.exp 4 with hK
  have hlim : Tendsto (fun T : ℝ => K * ((1 + |T|) * Real.exp (-T ^ 2)) * |xr - xl|) l (𝓝 0) := by
    have := ((tendsto_pg_abs l hl).const_mul K).mul_const |xr - xl|
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hl.eventually (eventually_ge_atTop (ρ.im + 2))] with T hT
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
  rw [Set.uIoc_of_le hlr] at hx
  exact horiz_bound hρ hY hγ (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.1])
    (by linarith [hx.2]) hT

lemma box_bound {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 1 ≤ Y) (hγ : 2 ≤ ρ.im)
    {x y : ℝ} (hx1 : 1/2 ≤ ρ.re + x) (hx2 : ρ.re + x ≤ 5/2) (hx3 : -2 ≤ x) (hx4 : x ≤ 2)
    (hy1 : -ρ.im - 1 ≤ y) (hy2 : y ≤ -ρ.im + 1)
    (h1s : 1/2 ≤ ‖1 - (ρ + ((x : ℂ) + y * I))‖) :
    ‖Hfun N ρ Y (x + y * I)‖ ≤ 16 * N * Y ^ (3:ℝ) * Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2) := by
  have hY0 : 0 < Y := by linarith
  have hy : ρ.im - 1 ≤ |y| := by rw [abs_of_neg (by linarith)]; linarith
  have hw : (x : ℂ) + y * I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; rw [this] at hy; simp at hy; linarith
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  rw [norm_H hρ hY0 hw, hre, him]
  have hsre : (ρ + ((x : ℂ) + y * I)).re = ρ.re + x := by simp
  have hsim : (ρ + ((x : ℂ) + y * I)).im = ρ.im + y := by simp
  have hz := zeta_bd (by rw [hsre]; exact hx1) (by rw [hsre]; exact hx2) h1s
  rw [hsim] at hz
  have hz' : ‖riemannZeta (ρ + ((x : ℂ) + y * I))‖ ≤ 16 := by
    refine hz.trans ?_
    have : |ρ.im + y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hM := norm_Mx_le N (s := ρ + ((x : ℂ) + y * I)) (by rw [hsre]; linarith)
  have hnw : 1 ≤ ‖(x : ℂ) + y * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + y * I); rw [him] at this; linarith
  have hYx : Y ^ x ≤ Y ^ (3:ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hYx0 : 0 < Y ^ x := Real.rpow_pos_of_pos hY0 x
  have hexp : Real.exp (x ^ 2 - y ^ 2) ≤ Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : (ρ.im - 1) ^ 2 ≤ y ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hy 2; rwa [sq_abs] at this
    nlinarith
  calc ‖riemannZeta (ρ + ((x : ℂ) + y * I))‖ * ‖Mx N (ρ + ((x : ℂ) + y * I))‖ * Y ^ x *
        Real.exp (x ^ 2 - y ^ 2) / ‖(x : ℂ) + y * I‖
      ≤ ‖riemannZeta (ρ + ((x : ℂ) + y * I))‖ * ‖Mx N (ρ + ((x : ℂ) + y * I))‖ * Y ^ x *
        Real.exp (x ^ 2 - y ^ 2) / 1 := by
        apply div_le_div_of_nonneg_left (by positivity) one_pos hnw
    _ ≤ 16 * N * Y ^ (3:ℝ) * (Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2)) := by
        rw [div_one]; gcongr
    _ = _ := by ring

theorem shift {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 1 ≤ Y) (hγ : 2 ≤ ρ.im)
    (hβ1 : 1/2 < ρ.re) (hβ2 : ρ.re < 1) :
    ‖(∫ v : ℝ, Hfun N ρ Y ((5/2 - ρ.re : ℝ) + v * I)) -
        ∫ v : ℝ, Hfun N ρ Y ((1/2 - ρ.re : ℝ) + v * I)‖ ≤
      8 * (16 * N * Y ^ (3:ℝ) * Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2)) := by
  set xl : ℝ := 1/2 - ρ.re with hxl
  set xr : ℝ := 5/2 - ρ.re with hxr
  set B := 16 * N * Y ^ (3:ℝ) * Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2) with hB
  have hY0 : 0 < Y := by linarith
  have hγ0 : 0 ≤ ρ.im := by linarith
  have hρ1 : ρ ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hR := line_integrable (N := N) hρ hY0 hγ0 hρ1 (x := xr) (Or.inr (by rw [hxr]; ring))
    (by rw [hxr]; linarith)
  have hL := line_integrable (N := N) hρ hY0 hγ0 hρ1 (x := xl) (Or.inl (by rw [hxl]; ring))
    (by rw [hxl]; linarith)
  have hdiff : ∀ w : ℂ, w.im ≠ -ρ.im → DifferentiableAt ℂ (Hfun N ρ Y) w := by
    intro w hw
    apply H_diffAt N hY0 hρ1
    intro h; have := congrArg Complex.im h; simp at this; apply hw; linarith
  have hlr : xl ≤ xr := by rw [hxl, hxr]; linarith
  have htop := horiz_decay (N := N) hρ hY hγ0 hlr (by rw [hxl]; linarith) (by rw [hxr]; linarith)
    (by rw [hxl]; linarith) (by rw [hxr]; linarith) atTop tendsto_abs_atTop_atTop
  have hbot := horiz_decay (N := N) hρ hY hγ0 hlr (by rw [hxl]; linarith) (by rw [hxr]; linarith)
    (by rw [hxl]; linarith) (by rw [hxr]; linarith) atBot tendsto_abs_atBot_atTop
  have hstrip := strip_identity (Hfun N ρ Y) xl xr (-ρ.im) (-ρ.im + 1) (-ρ.im - 1)
    (by linarith) (by linarith) hdiff hR hL htop hbot
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hwidth : |xr - xl| = 2 := by rw [hxl, hxr]; norm_num
  have hhor : ∀ y : ℝ, (y = -ρ.im + 1 ∨ y = -ρ.im - 1) →
      ‖∫ x in xl..xr, Hfun N ρ Y (x + y * I)‖ ≤ B * 2 := by
    intro y hy
    rw [← hwidth]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hlr] at hx
    have hsim : (ρ + ((x : ℂ) + y * I)).im = ρ.im + y := by simp
    have h1s : 1/2 ≤ ‖1 - (ρ + ((x : ℂ) + y * I))‖ := by
      have := Complex.abs_im_le_norm (1 - (ρ + ((x : ℂ) + y * I)))
      rw [Complex.sub_im, Complex.one_im, hsim, zero_sub, abs_neg] at this
      have hy1 : |ρ.im + y| = 1 := by
        rcases hy with h | h
        · rw [h, show ρ.im + (-ρ.im + 1) = 1 by ring, abs_one]
        · rw [h, show ρ.im + (-ρ.im - 1) = -1 by ring, abs_neg, abs_one]
      linarith
    rcases hy with h | h <;>
    exact box_bound hρ hY hγ (by rw [hxl] at hx; linarith [hx.1]) (by rw [hxr] at hx; linarith [hx.2])
      (by rw [hxl] at hx; linarith [hx.1]) (by rw [hxr] at hx; linarith [hx.2])
      (by linarith) (by linarith) h1s
  have hvert : ∀ y ∈ Set.uIoc (-ρ.im - 1) (-ρ.im + 1),
      ‖Hfun N ρ Y (xr + y * I) - Hfun N ρ Y (xl + y * I)‖ ≤ 2 * B := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hR' : ‖Hfun N ρ Y (xr + y * I)‖ ≤ B := by
      have h1s : 1/2 ≤ ‖1 - (ρ + ((xr : ℂ) + y * I))‖ := by
        have hre : (1 - (ρ + ((xr : ℂ) + y * I))).re = -(3/2) := by
          simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
          rw [hxr]; ring
        have := Complex.abs_re_le_norm (1 - (ρ + ((xr : ℂ) + y * I)))
        rw [hre] at this; norm_num at this; linarith
      exact box_bound hρ hY hγ (by rw [hxr]; linarith) (by rw [hxr]; linarith)
        (by rw [hxr]; linarith) (by rw [hxr]; linarith) hy.1.le hy.2 h1s
    have hL' : ‖Hfun N ρ Y (xl + y * I)‖ ≤ B := by
      have h1s : 1/2 ≤ ‖1 - (ρ + ((xl : ℂ) + y * I))‖ := by
        have hre : (1 - (ρ + ((xl : ℂ) + y * I))).re = 1/2 := by
          simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
          rw [hxl]; ring
        have := Complex.abs_re_le_norm (1 - (ρ + ((xl : ℂ) + y * I)))
        rw [hre] at this; norm_num at this; linarith
      exact box_bound hρ hY hγ (by rw [hxl]; linarith) (by rw [hxl]; linarith)
        (by rw [hxl]; linarith) (by rw [hxl]; linarith) hy.1.le hy.2 h1s
    calc _ ≤ ‖Hfun N ρ Y (xr + y * I)‖ + ‖Hfun N ρ Y (xl + y * I)‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add hR' hL'
      _ = 2 * B := by ring
  have hmid : ‖∫ y in (-ρ.im - 1)..(-ρ.im + 1),
      (Hfun N ρ Y (xr + y * I) - Hfun N ρ Y (xl + y * I))‖ ≤ 2 * B * 2 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const hvert
    rwa [show |(-ρ.im + 1) - (-ρ.im - 1)| = 2 by
      rw [show (-ρ.im + 1) - (-ρ.im - 1) = (2:ℝ) by ring]; norm_num] at this
  have h1 : ‖(∫ v : ℝ, Hfun N ρ Y (xr + v * I)) - ∫ v : ℝ, Hfun N ρ Y (xl + v * I)‖ =
      ‖I * ((∫ v : ℝ, Hfun N ρ Y (xr + v * I)) - ∫ v : ℝ, Hfun N ρ Y (xl + v * I))‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [h1, hstrip]
  have hb := hhor (-ρ.im - 1) (Or.inr rfl)
  have ha := hhor (-ρ.im + 1) (Or.inl rfl)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have hsub := norm_sub_le (∫ x in xl..xr, Hfun N ρ Y (x + ((-ρ.im - 1 : ℝ) : ℂ) * I))
    (∫ x in xl..xr, Hfun N ρ Y (x + ((-ρ.im + 1 : ℝ) : ℂ) * I))
  linarith

end H3Proof

namespace H3Proof

open Real MeasureTheory Complex Filter Topology Set

noncomputable def gco (N : ℕ) (k : ℕ) : ℂ :=
  if k ≤ N then ((ArithmeticFunction.moebius k : ℤ) : ℂ) else 0

noncomputable def aco (N : ℕ) : ℕ → ℂ := LSeries.convolution (1 : ℕ → ℂ) (gco N)

lemma norm_gco_le (N k : ℕ) : ‖gco N k‖ ≤ 1 := by
  unfold gco
  split_ifs
  · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

lemma gco_zero (N : ℕ) : gco N 0 = 0 := by simp [gco]

lemma aco_eq (N n : ℕ) : aco N n = ∑ d ∈ n.divisors, gco N d := by
  unfold aco
  rw [LSeries.convolution_def]
  simp only [Pi.one_apply, one_mul]
  exact Nat.sum_divisorsAntidiagonal' (fun _ b => gco N b)

lemma aco_zero (N : ℕ) : aco N 0 = 0 := by simp [aco_eq]

lemma norm_aco_le (N n : ℕ) : ‖aco N n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) := by
  rw [aco_eq, ArithmeticFunction.sigma_zero_apply]
  calc _ ≤ ∑ d ∈ n.divisors, ‖gco N d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ n.divisors, (1:ℝ) := sum_le_sum fun d _ => norm_gco_le N d
    _ = _ := by simp

lemma aco_one {N : ℕ} (hN : 1 ≤ N) : aco N 1 = 1 := by
  rw [aco_eq, Nat.divisors_one, sum_singleton]
  simp [gco, hN]

lemma aco_small {N n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ N) : aco N n = 0 := by
  rw [aco_eq]
  have hn0 : n ≠ 0 := by omega
  have h1 : ∀ d ∈ n.divisors, gco N d =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (n / d) *
        (ArithmeticFunction.moebius : ArithmeticFunction ℂ) d := by
    intro d hd
    have hdn : d ≤ n := Nat.divisor_le hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hq : n / d ≠ 0 := by
      intro h
      have := Nat.div_mul_cancel hdvd
      rw [h, zero_mul] at this; omega
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hq,
      ArithmeticFunction.intCoe_apply]
    simp [gco, show d ≤ N by omega]
  rw [sum_congr rfl h1, ← Nat.sum_divisorsAntidiagonal'
    (fun a b => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) a *
      (ArithmeticFunction.moebius : ArithmeticFunction ℂ) b),
    ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_zeta_mul_coe_moebius,
    ArithmeticFunction.one_apply_ne (by omega)]

lemma gco_summable (N : ℕ) (s : ℂ) : LSeriesSummable (gco N) s := by
  unfold LSeriesSummable
  apply summable_of_ne_finset_zero (s := Finset.range (N + 1))
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  rw [LSeries.term_def₀ (gco_zero N)]
  simp [gco, show ¬ n ≤ N by omega]

lemma LSeries_gco (N : ℕ) (s : ℂ) : LSeries (gco N) s = Mx N s := by
  unfold LSeries Mx
  rw [tsum_eq_sum (s := Finset.Icc 1 N)]
  · refine sum_congr rfl fun n hn => ?_
    rw [LSeries.term_def₀ (gco_zero N)]
    simp [gco, (Finset.mem_Icc.mp hn).2]
  · intro n hn
    rw [LSeries.term_def₀ (gco_zero N)]
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      subst this; simp [gco_zero]
    · simp [gco, show ¬ n ≤ N by omega]

lemma zeta_M_tsum (N : ℕ) {z : ℂ} (hz : 1 < z.re) :
    riemannZeta z * Mx N z = ∑' n : ℕ, aco N n * (n : ℂ) ^ (-z) := by
  rw [← LSeries_one_eq_riemannZeta hz, ← LSeries_gco N z,
    ← LSeries_convolution' (LSeriesSummable_one_iff.mpr hz) (gco_summable N z)]
  unfold LSeries
  refine tsum_congr fun n => ?_
  have h0 : aco N 0 = 0 := aco_zero N
  exact LSeries.term_def₀ h0 z n

theorem right_line {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) {c : ℝ}
    (hc : 0 < c) (hrc : ρ.re + c = 5/2) :
    (1 / (2 * π : ℂ)) * ∫ v : ℝ, Hfun N ρ Y (c + v * I) =
      ∑' n : ℕ, aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) := by
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hw0 : ∀ v : ℝ, ((c:ℂ) + v * I) ≠ 0 := by
    intro v h; have := congrArg Complex.re h; simp at this; linarith
  have hre : ∀ v : ℝ, (ρ + ((c:ℂ) + v * I)).re = 5/2 := by intro v; simp; linarith

  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, φ = fun v : ℝ => (Y : ℂ) ^ ((c:ℂ) + v * I) *
      Complex.exp (((c:ℂ) + v * I) ^ 2) / ((c:ℂ) + v * I) := ⟨_, rfl⟩
  have hφc : Continuous φ := by
    have hl : Continuous (fun v : ℝ => (c:ℂ) + v * I) := by fun_prop
    rw [hφ]
    exact ((hl.const_cpow (Or.inl hY0)).mul (Complex.continuous_exp.comp (hl.pow 2))).div hl hw0
  have hφn : ∀ v : ℝ, ‖φ v‖ ≤ (Y ^ c * Real.exp (c ^ 2) / c) * Real.exp (-1 * v ^ 2) := by
    intro v
    rw [hφ]
    simp only
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, norm_cexp_sq]
    have hr : ((c:ℂ) + v * I).re = c := by simp
    have hi : ((c:ℂ) + v * I).im = v := by simp
    rw [hr, hi]
    have hn : c ≤ ‖(c:ℂ) + v * I‖ := by
      have := Complex.abs_re_le_norm ((c:ℂ) + v * I); rw [hr, abs_of_pos hc] at this; exact this
    have hXc : 0 < Y ^ c := Real.rpow_pos_of_pos hY _
    calc Y ^ c * Real.exp (c ^ 2 - v ^ 2) / ‖(c:ℂ) + v * I‖
        ≤ Y ^ c * Real.exp (c ^ 2 - v ^ 2) / c :=
          div_le_div_of_nonneg_left (by positivity) hc hn
      _ = _ := by rw [show c ^ 2 - v ^ 2 = c ^ 2 + (-1 * v ^ 2) by ring, Real.exp_add]; ring
  have hφi : Integrable φ :=
    ((integrable_exp_neg_mul_sq one_pos).const_mul (Y ^ c * Real.exp (c ^ 2) / c)).mono'
      hφc.aestronglyMeasurable (Eventually.of_forall hφn)

  obtain ⟨fn, hfn⟩ : ∃ fn : ℕ → ℝ → ℂ, fn = fun (n : ℕ) (v : ℝ) => aco N n *
      (n : ℂ) ^ (-(ρ + ((c:ℂ) + v * I))) * φ v := ⟨_, rfl⟩
  have hpt : ∀ v : ℝ, Hfun N ρ Y ((c:ℂ) + v * I) = ∑' n, fn n v := by
    intro v
    have h1 : 1 < (ρ + ((c:ℂ) + v * I)).re := by rw [hre]; norm_num
    have : Hfun N ρ Y ((c:ℂ) + v * I) =
        (riemannZeta (ρ + ((c:ℂ) + v * I)) * Mx N (ρ + ((c:ℂ) + v * I))) * φ v := by
      rw [H_eq hρ (hw0 v), hφ]; ring
    rw [this, zeta_M_tsum N h1, ← tsum_mul_right, hfn]
  have hnorm : ∀ n : ℕ, ∀ v : ℝ, ‖fn n v‖ = (‖aco N n‖ * (n : ℝ) ^ (-(5/2) : ℝ)) * ‖φ v‖ := by
    intro n v
    simp only [hfn]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [aco_zero]
    · rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hre v]
  have hfc : ∀ n : ℕ, Continuous (fn n) := by
    intro n
    rw [hfn]
    simp only
    have hl : Continuous (fun v : ℝ => -(ρ + ((c:ℂ) + v * I))) := by fun_prop
    refine (continuous_const.mul (hl.const_cpow (Or.inr fun v => ?_))).mul hφc
    intro h; have := congrArg Complex.re h; rw [Complex.neg_re, hre v] at this; norm_num at this
  have hfi : ∀ n, Integrable (fn n) := fun n =>
    (hφi.norm.const_mul (‖aco N n‖ * (n : ℝ) ^ (-(5/2) : ℝ))).mono'
      (hfc n).aestronglyMeasurable (Eventually.of_forall fun v => le_of_eq (hnorm n v))
  have hsumm : Summable (fun n : ℕ => ‖aco N n‖ * (n : ℝ) ^ (-(5/2) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2) : ℝ) < -1))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [aco_zero, norm_zero, zero_mul]
      positivity
    · have h1 : ‖aco N n‖ ≤ n := by
        have := Nat.card_divisors_le_self n
        rw [← ArithmeticFunction.sigma_zero_apply] at this
        exact (norm_aco_le N n).trans (by exact_mod_cast this)
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      rw [show (-(3/2) : ℝ) = 1 + (-(5/2)) by norm_num, Real.rpow_add hn', Real.rpow_one]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsum2 : Summable (fun n => ∫ v, ‖fn n v‖) := by
    have : (fun n => ∫ v, ‖fn n v‖) = fun n => (‖aco N n‖ * (n : ℝ) ^ (-(5/2) : ℝ)) *
        ∫ v, ‖φ v‖ := by
      funext n; simp_rw [hnorm n]; exact integral_const_mul _ _
    rw [this]; exact hsumm.mul_right _
  have hswap : ∫ v, ∑' n, fn n v = ∑' n, ∫ v, fn n v :=
    (integral_tsum_of_summable_integral_norm hfi hsum2).symm

  have hsc : (1 / (2 * π : ℂ)) * (Real.sqrt π : ℂ) = ((1 / (2 * Real.sqrt π) : ℝ) : ℂ) := by
    have hs0 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs0' : (Real.sqrt π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    have hsq : (π : ℂ) = (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hsq]; push_cast; field_simp

  have hterm : ∀ n : ℕ, (1 / (2 * π : ℂ)) * ∫ v, fn n v =
      aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hfn, aco_zero]
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      obtain ⟨Lg, hL⟩ : ∃ Lg : ℝ, Lg = Real.log ((n : ℝ) / Y) := ⟨_, rfl⟩
      have hLe : (Lg : ℂ) = (Real.log n : ℂ) - (Real.log Y : ℂ) := by
        rw [hL, Real.log_div hnR hY.ne']; push_cast; ring
      have hfn' : ∀ v : ℝ, fn n v = (aco N n * (n : ℂ) ^ (-ρ)) *
          (Complex.exp (((c:ℂ) + v * I) ^ 2 - ((c:ℂ) + v * I) * Lg) /
            ((c:ℂ) + v * I)) := by
        intro v
        simp only [hfn, hφ]
        rw [hLe, neg_add, Complex.cpow_add _ _ hn0,
          Complex.cpow_def_of_ne_zero hn0 (-((c:ℂ) + v * I)),
          Complex.cpow_def_of_ne_zero hY0, ← Complex.natCast_log, ← Complex.ofReal_log hY.le]
        rw [show ((c:ℂ) + v * I) ^ 2 - ((c:ℂ) + v * I) *
            ((Real.log n : ℂ) - (Real.log Y : ℂ)) =
            (Real.log n : ℂ) * (-((c:ℂ) + v * I)) +
              ((Real.log Y : ℂ) * ((c:ℂ) + v * I) + ((c:ℂ) + v * I) ^ 2) by ring]
        rw [Complex.exp_add, Complex.exp_add]
        ring
      have hC : ∫ u in Set.Ioi (0:ℝ), Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4) =
          ((∫ u in Set.Ioi (0:ℝ), Real.exp (-(Lg + u) ^ 2 / 4) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        push_cast
        try ring_nf
      calc (1 / (2 * π : ℂ)) * ∫ v, fn n v
          = (1 / (2 * π : ℂ)) * ((aco N n * (n : ℂ) ^ (-ρ)) *
              ∫ v : ℝ, Complex.exp (((c:ℂ) + v * I) ^ 2 - ((c:ℂ) + v * I) * Lg) /
                ((c:ℂ) + v * I)) := by
            simp_rw [hfn']; rw [integral_const_mul]
        _ = (1 / (2 * π : ℂ)) * ((aco N n * (n : ℂ) ^ (-ρ)) *
              ((Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0,
                Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4))) := by
            rw [mellin_pos hc Lg]
        _ = (aco N n * (n : ℂ) ^ (-ρ)) *
              (((1 / (2 * π : ℂ)) * (Real.sqrt π : ℂ)) *
                ∫ u : ℝ in Set.Ioi 0, Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4)) := by ring
        _ = _ := by
            rw [hsc, hC, Vfun, ← hL]
            push_cast
            ring
  calc (1 / (2 * π : ℂ)) * ∫ v : ℝ, Hfun N ρ Y ((c:ℂ) + v * I)
      = (1 / (2 * π : ℂ)) * ∫ v : ℝ, ∑' n, fn n v := by simp_rw [hpt]
    _ = (1 / (2 * π : ℂ)) * ∑' n, ∫ v : ℝ, fn n v := by rw [hswap]
    _ = ∑' n, (1 / (2 * π : ℂ)) * ∫ v : ℝ, fn n v := by rw [tsum_mul_left]
    _ = _ := tsum_congr hterm

end H3Proof

namespace H3Proof

open Real MeasureTheory Complex Filter Topology Set

noncomputable def Gfun (N : ℕ) (t : ℝ) : ℝ :=
  ‖riemannZeta (1 / 2 + I * t) * Mx N (1 / 2 + I * t)‖

lemma G_nonneg (N : ℕ) (t : ℝ) : 0 ≤ Gfun N t := norm_nonneg _

lemma G_cont (N : ℕ) : Continuous (Gfun N) := by
  unfold Gfun
  have hl : Continuous (fun t : ℝ => (1 / 2 : ℂ) + I * t) := by fun_prop
  refine Continuous.norm (Continuous.mul ?_ ((Mx_differentiable N).continuous.comp hl))
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hne : (1 / 2 : ℂ) + I * t ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
    hl.continuousAt

lemma G_le (N : ℕ) (t : ℝ) : Gfun N t ≤ 8 * N * (1 + |t|) := by
  unfold Gfun; rw [norm_mul]
  have hre : ((1 / 2 : ℂ) + I * t).re = 1/2 := by simp
  have him : ((1 / 2 : ℂ) + I * t).im = t := by simp
  have h1s : 1/2 ≤ ‖1 - ((1 / 2 : ℂ) + I * t)‖ := by
    have := Complex.abs_re_le_norm (1 - ((1 / 2 : ℂ) + I * t))
    rw [Complex.sub_re, Complex.one_re, hre] at this; norm_num at this; linarith
  have hz := zeta_bd (by rw [hre]) (by rw [hre]; norm_num) h1s
  rw [him] at hz
  have hM := norm_Mx_le N (s := (1 / 2 : ℂ) + I * t) (by rw [hre]; norm_num)
  calc _ ≤ 8 * (1 + |t|) * N := mul_le_mul hz hM (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma G_le' (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (v : ℝ) :
    Gfun N (v + γ) ≤ 8 * N * (1 + γ) * (1 + |v|) := by
  refine (G_le N (v + γ)).trans ?_
  have := abs_add_le v γ
  rw [abs_of_nonneg hγ] at this
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [abs_nonneg v, mul_nonneg hN (abs_nonneg v)]

lemma left_pt {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) {η : ℝ}
    (hη : 0 < η) (hβ1 : 1/2 + η ≤ ρ.re) (hβ2 : ρ.re ≤ 1) (v : ℝ) :
    ‖Hfun N ρ Y ((1/2 - ρ.re : ℝ) + v * I)‖ ≤
      (Real.exp (1/4) / η) * Y ^ (1/2 - ρ.re) * (Gfun N (v + ρ.im) * Real.exp (-v ^ 2)) := by
  have hw : ((1/2 - ρ.re : ℝ) : ℂ) + v * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hre : (((1/2 - ρ.re : ℝ) : ℂ) + v * I).re = 1/2 - ρ.re := by simp
  have him : (((1/2 - ρ.re : ℝ) : ℂ) + v * I).im = v := by simp
  rw [norm_H hρ hY hw, hre, him]
  have hs : ρ + (((1/2 - ρ.re : ℝ) : ℂ) + v * I) = 1 / 2 + I * ((v + ρ.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [hs]
  have hG : ‖riemannZeta (1 / 2 + I * ((v + ρ.im : ℝ) : ℂ))‖ *
      ‖Mx N (1 / 2 + I * ((v + ρ.im : ℝ) : ℂ))‖ = Gfun N (v + ρ.im) := by
    unfold Gfun; rw [norm_mul]
  rw [hG]
  have hnw : η ≤ ‖((1/2 - ρ.re : ℝ) : ℂ) + v * I‖ := by
    have := Complex.abs_re_le_norm (((1/2 - ρ.re : ℝ) : ℂ) + v * I)
    rw [hre, abs_of_neg (by linarith)] at this; linarith
  have hexp : Real.exp ((1/2 - ρ.re) ^ 2 - v ^ 2) ≤ Real.exp (1/4) * Real.exp (-v ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have hG0 : 0 ≤ Gfun N (v + ρ.im) := norm_nonneg _
  have hYx : 0 < Y ^ (1/2 - ρ.re) := Real.rpow_pos_of_pos hY _
  calc Gfun N (v + ρ.im) * Y ^ (1/2 - ρ.re) * Real.exp ((1/2 - ρ.re) ^ 2 - v ^ 2) /
        ‖((1/2 - ρ.re : ℝ) : ℂ) + v * I‖
      ≤ Gfun N (v + ρ.im) * Y ^ (1/2 - ρ.re) * (Real.exp (1/4) * Real.exp (-v ^ 2)) / η := by
        apply div_le_div₀ (by positivity) _ hη hnw
        gcongr
    _ = _ := by ring

noncomputable def K0 : ℝ := ∫ v : ℝ, (1 + |v|) * Real.exp (-(1/2) * v ^ 2)

lemma K0_nonneg : 0 ≤ K0 := integral_nonneg fun v => by positivity

theorem left_line {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) {η : ℝ}
    (hη : 0 < η) (hβ1 : 1/2 + η ≤ ρ.re) (hβ2 : ρ.re ≤ 1) (hγ : 1 ≤ ρ.im) :
    ‖∫ v : ℝ, Hfun N ρ Y ((1/2 - ρ.re : ℝ) + v * I)‖ ≤
      (Real.exp (1/4) / η) * Y ^ (1/2 - ρ.re) *
        ((∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im), Gfun N t) +
          8 * N * (1 + ρ.im) * Real.exp (-(Real.log ρ.im) ^ 2 / 2) * K0) := by
  have hγ0 : 0 ≤ ρ.im := by linarith
  have hℓ : 0 ≤ Real.log ρ.im := Real.log_nonneg hγ
  set ℓ := Real.log ρ.im with hℓdef
  set A := Real.exp (1/4) / η * Y ^ (1/2 - ρ.re) with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hGc : Continuous (fun v : ℝ => Gfun N (v + ρ.im)) := (G_cont N).comp (by fun_prop)
  have hfi : Integrable (fun v : ℝ => Gfun N (v + ρ.im) * Real.exp (-v ^ 2)) := by
    refine (integrable_pg1.const_mul (8 * N * (1 + ρ.im))).mono'
      (hGc.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G_nonneg N _) (Real.exp_pos _).le)]
    have := G_le' N hγ0 v
    calc Gfun N (v + ρ.im) * Real.exp (-v ^ 2) ≤ 8 * N * (1 + ρ.im) * (1 + |v|) *
          Real.exp (-v ^ 2) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by ring

  have step1 : ‖∫ v : ℝ, Hfun N ρ Y ((1/2 - ρ.re : ℝ) + v * I)‖ ≤
      A * ∫ v : ℝ, Gfun N (v + ρ.im) * Real.exp (-v ^ 2) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hfi.const_mul A)
      (Eventually.of_forall fun v => left_pt hρ hY hη hβ1 hβ2 v)

  set tl : ℝ → ℝ := fun v => 8 * N * (1 + ρ.im) * Real.exp (-ℓ ^ 2 / 2) *
    ((1 + |v|) * Real.exp (-(1/2) * v ^ 2)) with htl
  have htli : Integrable tl := (integrable_pg (by norm_num : (0:ℝ) < 1/2)).const_mul _
  have hind : Integrable ((Set.Ioc (-ℓ) ℓ).indicator (fun v => Gfun N (v + ρ.im))) :=
    ((hGc.integrableOn_Icc (a := -ℓ) (b := ℓ)).mono_set Set.Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc
  have hpt : ∀ v : ℝ, Gfun N (v + ρ.im) * Real.exp (-v ^ 2) ≤
      (Set.Ioc (-ℓ) ℓ).indicator (fun v => Gfun N (v + ρ.im)) v + tl v := by
    intro v
    have htl0 : 0 ≤ tl v := by rw [htl]; positivity
    have hG0 : 0 ≤ Gfun N (v + ρ.im) := norm_nonneg _
    by_cases hv : v ∈ Set.Ioc (-ℓ) ℓ
    · rw [Set.indicator_of_mem hv]
      have : Real.exp (-v ^ 2) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      nlinarith
    · rw [Set.indicator_of_notMem hv, zero_add]
      have hv2 : ℓ ^ 2 ≤ v ^ 2 := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
        rcases hv with h | h <;> nlinarith
      have he : Real.exp (-v ^ 2) ≤ Real.exp (-ℓ ^ 2 / 2) * Real.exp (-(1/2) * v ^ 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
      have hGv := G_le' N hγ0 v
      rw [htl]
      calc Gfun N (v + ρ.im) * Real.exp (-v ^ 2)
          ≤ (8 * N * (1 + ρ.im) * (1 + |v|)) *
            (Real.exp (-ℓ ^ 2 / 2) * Real.exp (-(1/2) * v ^ 2)) :=
            mul_le_mul hGv he (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
  have step2 : ∫ v : ℝ, Gfun N (v + ρ.im) * Real.exp (-v ^ 2) ≤
      (∫ t in (ρ.im - ℓ)..(ρ.im + ℓ), Gfun N t) +
        8 * N * (1 + ρ.im) * Real.exp (-ℓ ^ 2 / 2) * K0 := by
    refine (integral_mono hfi (hind.add htli) hpt).trans (le_of_eq ?_)
    rw [integral_add' hind htli, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), htl, integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t => Gfun N t) ρ.im]
    rw [show -ℓ + ρ.im = ρ.im - ℓ by ring, show ℓ + ρ.im = ρ.im + ℓ by ring]
    rfl
  calc _ ≤ A * ∫ v : ℝ, Gfun N (v + ρ.im) * Real.exp (-v ^ 2) := step1
    _ ≤ A * ((∫ t in (ρ.im - ℓ)..(ρ.im + ℓ), Gfun N t) +
        8 * N * (1 + ρ.im) * Real.exp (-ℓ ^ 2 / 2) * K0) := mul_le_mul_of_nonneg_left step2 hA0

noncomputable def S2 : ℝ := ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ 2

lemma summable_S2 : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine this.congr fun i => ?_
  push_cast; ring

lemma tail_term {N : ℕ} {ρ : ℂ} {Y η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1/4) (hβ : 0 ≤ ρ.re)
    (hY : 1 < Y) (hlog : 25 / η ^ 2 ≤ Real.log Y) {n : ℕ} (hn : Y ^ (1 + η) < n) :
    ‖aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ)‖ ≤ 1 / (Y * (n:ℝ) ^ 2) := by
  have hY0 : 0 < Y := by linarith
  have hYle : Y ≤ Y ^ (1 + η) := by
    calc Y = Y ^ (1:ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
  have hnY : Y < n := lt_of_le_of_lt hYle hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : 0 < n := by exact_mod_cast hn0
  rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (V_nonneg _)]
  have ha : ‖aco N n‖ ≤ n := by
    have := Nat.card_divisors_le_self n
    rw [← ArithmeticFunction.sigma_zero_apply] at this
    exact (norm_aco_le N n).trans (by exact_mod_cast this)
  have hp : (n:ℝ) ^ (-ρ).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by simp; linarith)
  have hV : Vfun (n / Y) ≤ Real.exp (-(Real.log (n / Y)) ^ 2 / 4) :=
    V_le_exp (by rw [le_div_iff₀ hY0]; linarith)
  have hlY : 0 < Real.log Y := Real.log_pos hY
  have hln : (1 + η) * Real.log Y < Real.log n := by
    have := Real.log_lt_log (Real.rpow_pos_of_pos hY0 _) hn
    rwa [Real.log_rpow hY0] at this
  have hL : Real.log (n / Y) = Real.log n - Real.log Y := Real.log_div hn0.ne' hY0.ne'
  have hη2 : 0 < η ^ 2 := by positivity
  have hlnge : 25 / η ^ 2 ≤ Real.log n := by linarith [mul_pos hη hlY]
  have key : 3 * Real.log n + Real.log Y ≤ (Real.log n - Real.log Y) ^ 2 / 4 := by
    have h0 : 0 ≤ Real.log n - Real.log Y := by linarith [mul_pos hη hlY]
    have h1 : η * Real.log n ≤ (Real.log n - Real.log Y) * (5/4) := by
      nlinarith [mul_le_mul_of_nonneg_left hη4 h0]
    have h3 : 25 ≤ η ^ 2 * Real.log n := by
      have := (div_le_iff₀ hη2).mp hlnge; linarith
    have h4 : 4/5 * η * Real.log n ≤ Real.log n - Real.log Y := by linarith
    have h5 : (4/5 * η * Real.log n) ^ 2 ≤ (Real.log n - Real.log Y) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    nlinarith
  have hE : Real.exp (-(3 * Real.log n + Real.log Y)) = 1 / ((n:ℝ) ^ 3 * Y) := by
    rw [Real.exp_neg, show 3 * Real.log n + Real.log Y =
      Real.log n + Real.log n + Real.log n + Real.log Y by ring, Real.exp_add, Real.exp_add,
      Real.exp_add, Real.exp_log hn0, Real.exp_log hY0]
    ring
  calc ‖aco N n‖ * (n:ℝ) ^ (-ρ).re * Vfun (n / Y)
      ≤ n * 1 * Real.exp (-(Real.log (n / Y)) ^ 2 / 4) :=
        mul_le_mul (mul_le_mul ha hp (by positivity) (by positivity)) hV (V_nonneg _)
          (by positivity)
    _ ≤ n * 1 * Real.exp (-(3 * Real.log n + Real.log Y)) := by
        gcongr
        rw [hL]; linarith
    _ = 1 / (Y * (n:ℝ) ^ 2) := by rw [hE]; field_simp

lemma tail_sum {N : ℕ} {ρ : ℂ} {Y η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1/4) (hβ : 0 ≤ ρ.re)
    (hY : 1 < Y) (hlog : 25 / η ^ 2 ≤ Real.log Y) :
    Summable (fun n : ℕ => aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ)) ∧
    ‖∑' i : ℕ, (fun n : ℕ => aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ))
        (i + (⌊Y ^ (1 + η)⌋₊ + 1))‖ ≤ S2 / Y := by
  set f := fun n : ℕ => aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) with hf
  set K := ⌊Y ^ (1 + η)⌋₊ + 1 with hK
  have hY0 : 0 < Y := by linarith
  have hb : ∀ i : ℕ, ‖f (i + K)‖ ≤ (1 / Y) * (1 / ((i:ℝ) + 1) ^ 2) := by
    intro i
    have hlt : Y ^ (1 + η) < ((i + K : ℕ) : ℝ) := by
      have h1 := Nat.lt_floor_add_one (Y ^ (1 + η))
      have h2 : ((⌊Y ^ (1 + η)⌋₊ : ℕ) : ℝ) + 1 ≤ ((i + K : ℕ) : ℝ) := by
        rw [hK]; push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      linarith
    refine (tail_term (N := N) hη hη4 hβ hY hlog hlt).trans ?_
    have hi : (i:ℝ) + 1 ≤ ((i + K : ℕ) : ℝ) := by rw [hK]; push_cast; linarith
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hg : Summable (fun i : ℕ => (1 / Y) * (1 / ((i:ℝ) + 1) ^ 2)) := summable_S2.mul_left _
  have hs : Summable (fun i : ℕ => f (i + K)) := Summable.of_norm_bounded hg hb
  refine ⟨(summable_nat_add_iff K).mp hs, ?_⟩
  calc ‖∑' i, f (i + K)‖ ≤ ∑' i, ‖f (i + K)‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' i : ℕ, (1 / Y) * (1 / ((i:ℝ) + 1) ^ 2) := hs.norm.tsum_le_tsum hb hg
    _ = S2 / Y := by rw [tsum_mul_left, S2]; ring

lemma dirichlet_split {N NZ : ℕ} (hN : 1 ≤ N) (hNZ : N ≤ NZ) (ρ : ℂ) (Y : ℝ) :
    ∑ n ∈ Finset.range (NZ + 1), aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) =
      (Vfun (1 / Y) : ℂ) +
        ∑ n ∈ Finset.Ioc N NZ, aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) := by
  have hI : Finset.Ico (N + 1) (NZ + 1) = Finset.Ioc N NZ := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [← sum_range_add_sum_Ico _ (by omega : N + 1 ≤ NZ + 1), hI]
  congr 1
  rw [sum_eq_single 1]
  · simp [aco_one hN]
  · intro n hn hn1
    rw [Finset.mem_range] at hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 0 := by omega
      subst this; simp [aco_zero]
    · rw [aco_small h (by omega)]; simp
  · intro h; exfalso; apply h; rw [Finset.mem_range]; omega

lemma tend1 : Tendsto (fun x : ℝ => x ^ 7 * Real.exp (-(x - 1) ^ 2)) atTop (𝓝 0) := by
  have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero 7
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
  · filter_upwards [eventually_ge_atTop (3:ℝ)] with x hx
    gcongr
    nlinarith

lemma tend2 : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(Real.log x) ^ 2 / 2)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
  · filter_upwards [eventually_ge_atTop (Real.exp 6)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hl : 6 ≤ Real.log x := by
      rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos _) hx
    have h1 : x ^ 2 * Real.exp (-(Real.log x) ^ 2 / 2) =
        Real.exp (Real.log x + Real.log x + (-(Real.log x) ^ 2 / 2)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hx0]; ring
    have h2 : x⁻¹ = Real.exp (-Real.log x) := by rw [Real.exp_neg, Real.exp_log hx0]
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    nlinarith

end H3Proof

set_option maxHeartbeats 1000000 in
open Real MeasureTheory Complex Filter Topology Set in
theorem detection : Ingham.H3 := by
  intro η hη hη4
  set C₁ : ℝ := Real.exp (1/4) / (2 * π * η) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hK0 := H3Proof.K0_nonneg
  set ε₁ : ℝ := 1 / (1000 * Real.exp 4) with hε₁
  set ε₂ : ℝ := 1 / (128 * (C₁ * H3Proof.K0 + 1)) with hε₂
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₂0 : 0 < ε₂ := by positivity
  have hev : ∀ᶠ x : ℝ in atTop, Real.exp 12 ≤ x ∧ x ^ 7 * Real.exp (-(x - 1) ^ 2) ≤ ε₁ ∧
      x ^ 2 * Real.exp (-(Real.log x) ^ 2 / 2) ≤ ε₂ ∧ 25 / η ^ 2 ≤ Real.log x ∧
      8 * H3Proof.S2 ≤ x :=
    (eventually_ge_atTop _).and ((((tendsto_order.1 H3Proof.tend1).2 ε₁ hε₁0).mono
      (fun x hx => hx.le)).and ((((tendsto_order.1 H3Proof.tend2).2 ε₂ hε₂0).mono
      (fun x hx => hx.le)).and ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)).and
      (eventually_ge_atTop _))))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨2 + 2 * C₁, T₀, by positivity, fun X Y hX hXY => ?_⟩
  obtain ⟨hX12, -, -, -, -⟩ := hT₀ X hX
  obtain ⟨hY12, -, -, hYlog, hYS⟩ := hT₀ Y (hX.trans hXY)
  have h1e : 1 < Real.exp 12 := by linarith [Real.add_one_le_exp (12:ℝ)]
  have hX1 : 1 ≤ X := h1e.le.trans hX12
  have hY1 : 1 < Y := lt_of_lt_of_le h1e hY12
  have hY0 : 0 < Y := by linarith
  set N := ⌊X⌋₊ with hNdef
  set NZ := ⌊Y ^ (1 + η)⌋₊ with hNZdef
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX1)
  have hNX : (N:ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXZ : X ≤ Y ^ (1 + η) := hXY.trans (by
      calc Y = Y ^ (1:ℝ) := (Real.rpow_one Y).symm
        _ ≤ Y ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith))
  have hNNZ : N ≤ NZ := Nat.floor_le_floor hXZ
  refine ⟨fun n => 2 * H3Proof.aco N n * (H3Proof.Vfun (n / Y) : ℂ), fun n => ?_, ?_⟩
  ·
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (H3Proof.V_nonneg _)]
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2]
    have ha := H3Proof.norm_aco_le N n
    have hV := H3Proof.V_le_one (n / Y)
    have hV0 := H3Proof.V_nonneg (n / Y)
    have hs : (0:ℝ) ≤ (ArithmeticFunction.sigma 0 n : ℝ) := Nat.cast_nonneg _
    calc 2 * ‖H3Proof.aco N n‖ * H3Proof.Vfun (n / Y) ≤
          2 * (ArithmeticFunction.sigma 0 n : ℝ) * 1 := by gcongr
      _ ≤ (2 + 2 * C₁) * (ArithmeticFunction.sigma 0 n : ℝ) := by nlinarith
  · intro ρ hρ hβ hγX hYγ
    obtain ⟨hγ12, hγ7, hγ2, -, -⟩ := hT₀ ρ.im (hX.trans hγX)
    have h13 : (13:ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12:ℝ)]
    have hγ1 : 1 ≤ ρ.im := by linarith
    have hγ2' : 2 ≤ ρ.im := by linarith
    have hβ1 : ρ.re < 1 := by
      by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ
    have hβ0 : 1/2 < ρ.re := by linarith

    have hshift := H3Proof.shift (N := N) hρ hY1.le hγ2' hβ0 hβ1
    have hright := H3Proof.right_line (N := N) hρ hY0 (c := 5/2 - ρ.re) (by linarith) (by ring)
    have hleft := H3Proof.left_line (N := N) hρ hY0 hη hβ hβ1.le hγ1
    obtain ⟨hsum, htail⟩ := H3Proof.tail_sum (N := N) (ρ := ρ) hη hη4 (by linarith) hY1 hYlog
    have hsplit := H3Proof.dirichlet_split hN1 hNNZ ρ Y
    set F : ℕ → ℂ := fun n => H3Proof.aco N n * (n : ℂ) ^ (-ρ) * (H3Proof.Vfun (n / Y) : ℂ)
      with hF
    have hD := hsum.sum_add_tsum_nat_add (NZ + 1)
    set IR := ∫ v : ℝ, H3Proof.Hfun N ρ Y (((5/2 - ρ.re : ℝ) : ℂ) + v * I) with hIR
    set IL := ∫ v : ℝ, H3Proof.Hfun N ρ Y (((1/2 - ρ.re : ℝ) : ℂ) + v * I) with hIL
    set S' := ∑ n ∈ Finset.Ioc N NZ, F n with hS'
    set tl := ∑' i : ℕ, F (i + (NZ + 1)) with htl
    set J := ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im), H3Proof.Gfun N t with hJ
    have heq : ((H3Proof.Vfun (1 / Y) : ℝ) : ℂ) =
        (1 / (2 * π : ℂ)) * (IR - IL) + (1 / (2 * π : ℂ)) * IL - S' - tl := by
      linear_combination (-1 : ℂ) * hright + hD - hsplit
    have hn2π : ‖(1 / (2 * π : ℂ))‖ = 1 / (2 * π) := by
      rw [show (1 / (2 * π : ℂ)) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hVle : H3Proof.Vfun (1 / Y) ≤
        1 / (2 * π) * ‖IR - IL‖ + 1 / (2 * π) * ‖IL‖ + ‖S'‖ + ‖tl‖ := by
      have h0 : H3Proof.Vfun (1 / Y) = ‖((H3Proof.Vfun (1 / Y) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (H3Proof.V_nonneg _)]
      rw [h0, heq]
      calc _ ≤ ‖(1 / (2 * π : ℂ)) * (IR - IL) + (1 / (2 * π : ℂ)) * IL - S'‖ + ‖tl‖ :=
            norm_sub_le _ _
        _ ≤ ‖(1 / (2 * π : ℂ)) * (IR - IL) + (1 / (2 * π : ℂ)) * IL‖ + ‖S'‖ + ‖tl‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖(1 / (2 * π : ℂ)) * (IR - IL)‖ + ‖(1 / (2 * π : ℂ)) * IL‖ + ‖S'‖ + ‖tl‖ := by
            gcongr; exact norm_add_le _ _
        _ = _ := by rw [norm_mul, norm_mul, hn2π]

    have hlogY : 12 ≤ Real.log Y := by
      rw [← Real.log_exp 12]; exact Real.log_le_log (Real.exp_pos _) hY12
    have he2 : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
    have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have hVY : H3Proof.Vfun Y ≤ 1 / 8 := by
      refine (H3Proof.V_le_exp hY1.le).trans ?_
      have h16 : (4:ℝ) ^ 2 ≤ (Real.log Y) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      calc Real.exp (-(Real.log Y) ^ 2 / 4) ≤ Real.exp (-4) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = 1 / Real.exp 4 := by rw [Real.exp_neg]; ring
        _ ≤ 1 / 8 := by
            apply one_div_le_one_div_of_le (by norm_num)
            rw [he4]
            calc (8:ℝ) ≤ 3 * 3 := by norm_num
              _ ≤ Real.exp 2 * Real.exp 2 := mul_le_mul he2 he2 (by norm_num) (by positivity)
    have hVinv := H3Proof.V_inv hY0

    have hπ : 3 < π := Real.pi_gt_three
    have hY3 : Y ^ (3:ℝ) ≤ ρ.im ^ 6 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      calc Y ^ 3 ≤ (ρ.im ^ 2) ^ 3 := pow_le_pow_left₀ hY0.le hYγ 3
        _ = ρ.im ^ 6 := by ring
    have hB : 1 / (2 * π) * ‖IR - IL‖ ≤ 1 / 8 := by
      have h1 : ‖IR - IL‖ ≤ 128 * Real.exp 4 * (ρ.im ^ 7 * Real.exp (-(ρ.im - 1) ^ 2)) := by
        refine hshift.trans ?_
        have hNγ : (N:ℝ) ≤ ρ.im := hNX.trans hγX
        have hE : 0 ≤ Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2) := by positivity
        calc 8 * (16 * (N:ℝ) * Y ^ (3:ℝ) * Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2))
            = 128 * ((N:ℝ) * Y ^ (3:ℝ)) * (Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2)) := by ring
          _ ≤ 128 * (ρ.im * ρ.im ^ 6) * (Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2)) := by
              gcongr
          _ = _ := by ring
      have h2 : 128 * Real.exp 4 * (ρ.im ^ 7 * Real.exp (-(ρ.im - 1) ^ 2)) ≤ 128 / 1000 := by
        calc 128 * Real.exp 4 * (ρ.im ^ 7 * Real.exp (-(ρ.im - 1) ^ 2))
            ≤ 128 * Real.exp 4 * ε₁ := by gcongr
          _ = 128 / 1000 := by rw [hε₁]; field_simp
      have h3 : 1 / (2 * π) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      calc 1 / (2 * π) * ‖IR - IL‖ ≤ 1 / 6 * (128 / 1000) :=
            mul_le_mul h3 (h1.trans h2) (norm_nonneg _) (by norm_num)
        _ ≤ 1 / 8 := by norm_num

    have hxl : Y ^ (1 / 2 - ρ.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hY1.le (by linarith)
    have hxl0 : 0 ≤ Y ^ (1 / 2 - ρ.re) := (Real.rpow_pos_of_pos hY0 _).le
    have hℓ : 0 ≤ Real.log ρ.im := Real.log_nonneg hγ1
    have hJ0 : 0 ≤ J := by
      rw [hJ]
      exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => H3Proof.G_nonneg N t)
    set Kt := 8 * (N:ℝ) * (1 + ρ.im) * Real.exp (-(Real.log ρ.im) ^ 2 / 2) * H3Proof.K0 with hKt
    have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
    have hKt : C₁ * Kt ≤ 1 / 8 := by
      have hNγ : (N:ℝ) ≤ ρ.im := hNX.trans hγX
      have h1 : Kt ≤ 16 * H3Proof.K0 * (ρ.im ^ 2 * Real.exp (-(Real.log ρ.im) ^ 2 / 2)) := by
        rw [hKt]
        have hE := Real.exp_pos (-(Real.log ρ.im) ^ 2 / 2)
        have : (N:ℝ) * (1 + ρ.im) ≤ ρ.im * (2 * ρ.im) :=
          mul_le_mul hNγ (by linarith) (by positivity) (by linarith)
        calc 8 * (N:ℝ) * (1 + ρ.im) * Real.exp (-(Real.log ρ.im) ^ 2 / 2) * H3Proof.K0
            = 8 * ((N:ℝ) * (1 + ρ.im)) * (Real.exp (-(Real.log ρ.im) ^ 2 / 2) * H3Proof.K0) := by
              ring
          _ ≤ 8 * (ρ.im * (2 * ρ.im)) * (Real.exp (-(Real.log ρ.im) ^ 2 / 2) * H3Proof.K0) := by
              gcongr
          _ = _ := by ring
      have h2 : C₁ * Kt ≤ C₁ * (16 * H3Proof.K0 * ε₂) := by
        apply mul_le_mul_of_nonneg_left _ hC₁0.le
        exact h1.trans (by gcongr)
      refine h2.trans ?_
      rw [hε₂]
      rw [show C₁ * (16 * H3Proof.K0 * (1 / (128 * (C₁ * H3Proof.K0 + 1)))) =
        (C₁ * H3Proof.K0) / (8 * (C₁ * H3Proof.K0 + 1)) by field_simp; ring]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hL : 1 / (2 * π) * ‖IL‖ ≤ C₁ * (Y ^ (1 / 2 - ρ.re) * J) + 1 / 8 := by
      have h1 : 1 / (2 * π) * ‖IL‖ ≤
          1 / (2 * π) * ((Real.exp (1/4) / η) * Y ^ (1 / 2 - ρ.re) * (J + Kt)) :=
        mul_le_mul_of_nonneg_left hleft (by positivity)
      have h2 : 1 / (2 * π) * ((Real.exp (1/4) / η) * Y ^ (1 / 2 - ρ.re) * (J + Kt)) =
          C₁ * (Y ^ (1 / 2 - ρ.re) * J) + Y ^ (1 / 2 - ρ.re) * (C₁ * Kt) := by
        rw [hC₁]; field_simp
      have h3 : Y ^ (1 / 2 - ρ.re) * (C₁ * Kt) ≤ 1 * (1 / 8) :=
        mul_le_mul hxl hKt (by positivity) zero_le_one
      linarith

    have htl8 : ‖tl‖ ≤ 1 / 8 := by
      refine htail.trans ?_
      rw [div_le_iff₀ hY0]; linarith

    have hmain : 1 / 2 ≤ ‖S'‖ + C₁ * (Y ^ (1 / 2 - ρ.re) * J) := by linarith
    have hsumc : ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + η)⌋₊,
        2 * H3Proof.aco N n * (H3Proof.Vfun (n / Y) : ℂ) * (n : ℂ) ^ (-ρ) = 2 * S' := by
      rw [hS', mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [hF]; ring
    have hJeq : (∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
        ‖riemannZeta (1 / 2 + Complex.I * t) *
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖) =
        J := rfl
    rw [hsumc, hJeq, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
    have hP : 0 ≤ Y ^ (1 / 2 - ρ.re) * J := mul_nonneg hxl0 hJ0
    have hfin : (2 + 2 * C₁) * Y ^ (1 / 2 - ρ.re) * J =
        2 * (Y ^ (1 / 2 - ρ.re) * J) + 2 * (C₁ * (Y ^ (1 / 2 - ρ.re) * J)) := by ring
    rw [hfin]
    linarith
end

open Complex

namespace Ingham
open Finset Complex DensityHypothesis
-- Count with multiplicity and cover the strip by occupied unit boxes.
lemma bx_bdd (σ a b : ℝ) : Bornology.IsBounded ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ a b) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|σ| + 1 + (|a| + |b|), fun z hz => ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have e := Complex.norm_le_abs_re_add_abs_im z
  have e1 : |z.re| ≤ |σ| + 1 := abs_le.2 ⟨by linarith [neg_abs_le σ, abs_nonneg σ], by
    linarith [abs_nonneg σ]⟩
  have e2 : |z.im| ≤ |a| + |b| := abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by
    linarith [le_abs_self b, abs_nonneg a]⟩
  linarith

lemma fin_supp {S : Set ℂ} (hS : Bornology.IsBounded S) :
    (S ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
  hS.finite_riemannZeta_zeros.subset fun z hz => ⟨hz.1, by
    by_contra hn; exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)⟩

lemma zc_mono {S S' : Set ℂ} (h : S ⊆ S') (hS' : Bornology.IsBounded S') : (zeroCountOn riemannZeta) S ≤ (zeroCountOn riemannZeta) S' := by
  unfold zeroCountOn
  rw [finsum_mem_eq_sum _ (fin_supp (hS'.subset h)), finsum_mem_eq_sum _ (fin_supp hS')]
  apply sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact ⟨h hz.1, hz.2⟩

lemma exists_zero {S : Set ℂ} (h : (zeroCountOn riemannZeta) S ≠ 0) : ∃ ρ ∈ S, riemannZeta ρ = 0 := by
  by_contra hne
  push Not at hne
  exact h (zeroCountOn_eq_zero_of_forall_ne_zero hne)

lemma zc_le_boxes {S : Set ℂ} {a b : ℝ} (ha : 0 ≤ a) (hS : Bornology.IsBounded S)
    (hSab : ∀ z ∈ S, a < z.im ∧ z.im ≤ b) :
    (zeroCountOn riemannZeta) S ≤ ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, (zeroCountOn riemannZeta) (S ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) := by
  set B : ℕ → Set ℂ := fun k => S ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1} with hB
  set sp := Function.support (analyticOrderNatAt riemannZeta)
  set B' : ℕ → Set ℂ := fun k => B k ∩ sp with hB'
  have hcov : S ∩ sp ⊆ ⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k := by
    intro z hz
    obtain ⟨h1, h2⟩ := hSab z hz.1
    have him : 0 < z.im := lt_of_le_of_lt ha h1
    have hc1 : 1 ≤ ⌈z.im⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 him).ne'
    have hcast : ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) = (⌈z.im⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    have hlt : ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) < z.im := by
      rw [hcast]; linarith [Nat.ceil_lt_add_one him.le]
    have hle : z.im ≤ ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) + 1 := by
      rw [hcast]; linarith [Nat.le_ceil z.im]
    refine Set.mem_iUnion₂.2 ⟨⌈z.im⌉₊ - 1, ?_, ⟨hz.1, hlt, hle⟩, hz.2⟩
    simp only [Finset.coe_Icc, Set.mem_Icc]
    constructor
    · have : (⌊a⌋₊ : ℝ) < ⌈z.im⌉₊ := by linarith [Nat.floor_le ha, Nat.le_ceil z.im]
      have : ⌊a⌋₊ < ⌈z.im⌉₊ := by exact_mod_cast this
      omega
    · exact Nat.le_floor (by linarith)
  have hU : ⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k ⊆ S :=
    Set.iUnion₂_subset fun k _ => fun z hz => hz.1.1
  have hdisj : ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ).PairwiseDisjoint B' := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun z hzi hzj => ?_
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [hzi.1.2.2, hzj.1.2.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [hzj.1.2.2, hzi.1.2.1]
  calc (zeroCountOn riemannZeta) S = (zeroCountOn riemannZeta) (S ∩ sp) := (finsum_mem_inter_support _ _).symm
    _ ≤ (zeroCountOn riemannZeta) (⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k) :=
        zc_mono hcov (hS.subset hU)
    _ = ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, (zeroCountOn riemannZeta) (B' k) := by
      unfold zeroCountOn
      rw [finsum_mem_biUnion hdisj (Finset.finite_toSet _)
        (fun k _ => (fin_supp hS).subset fun z hz => ⟨hz.1.1, hz.2⟩), finsum_mem_coe_finset]
    _ = ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, (zeroCountOn riemannZeta) (B k) :=
      sum_congr rfl fun k _ => finsum_mem_inter_support _ _

lemma count_split (σ T : ℝ) (hT : 0 ≤ T) :
    zetaZeroCount σ (2 * T) = zetaZeroCount σ T + (zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) := by
  let A := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}
  let B := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)
  let C := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T}
  have hC : C = A ∪ B := by
    ext z
    constructor
    · intro hz
      by_cases hzT : z.im ≤ T
      · exact Or.inl ⟨hz.1, hz.2.1, hz.2.2.1, hzT⟩
      · exact Or.inr ⟨hz.1, hz.2.1, lt_of_not_ge hzT, hz.2.2.2⟩
    · rintro (hz | hz)
      · exact ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2]⟩
      · exact ⟨hz.1, hz.2.1, hT.trans_lt hz.2.2.1, hz.2.2.2⟩
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun z ha hb =>
    (not_lt_of_ge ha.2.2.2) hb.2.2.1
  change (zeroCountOn riemannZeta) C = (zeroCountOn riemannZeta) A + (zeroCountOn riemannZeta) B
  unfold zeroCountOn
  rw [hC, finsum_mem_union' hAB (fin_supp (bx_bdd σ 0 T)) (fin_supp (bx_bdd σ T (2 * T)))]

lemma count_mono {σ τ T U : ℝ} (hσ : σ ≤ τ) (hT : T ≤ U) :
    zetaZeroCount τ T ≤ zetaZeroCount σ U :=
  zc_mono (S' := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ 0 U) (fun _ hz => ⟨hσ.trans hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans hT⟩)
    (bx_bdd σ 0 U)

lemma amgm4 {m a b : ℝ} (hm : 0 < m) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    a * b ≤ m * (a ^ 4 / 4 + b ^ 2 / 2) + 1 / (4 * m ^ 3) := by
  have key : 4 * m ^ 3 * (a * b) ≤ m ^ 4 * a ^ 4 + 2 * m ^ 4 * b ^ 2 + 1 := by
    nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg (m * b - a)), sq_nonneg (m ^ 2 * a ^ 2 - 1)]
  rw [show m * (a ^ 4 / 4 + b ^ 2 / 2) + 1 / (4 * m ^ 3) =
    (m ^ 4 * a ^ 4 + 2 * m ^ 4 * b ^ 2 + 1) / (4 * m ^ 3) by field_simp; ring]
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma rpow_step {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ x ^ (-a) - (x + 1) ^ (-a) ∧ x ^ (-a) - (x + 1) ^ (-a) ≤ 1 / x := by
  have hx0 : 0 < x := by linarith
  refine ⟨sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)), ?_⟩
  set p := x ^ a
  set q := (x + 1) ^ a
  have hp1 : 1 ≤ p := Real.one_le_rpow hx ha0
  have hpq : p ≤ q := Real.rpow_le_rpow hx0.le (by linarith) ha0
  have hq : q / (x + 1) ≤ p / x := by
    have h := Real.rpow_le_rpow_of_nonpos hx0 (by linarith : x ≤ x + 1) (by linarith : a - 1 ≤ 0)
    rwa [Real.rpow_sub_one (by linarith), Real.rpow_sub_one hx0.ne'] at h
  rw [div_le_div_iff₀ (by linarith) hx0] at hq
  rw [Real.rpow_neg hx0.le, Real.rpow_neg (by linarith)]
  change p⁻¹ - q⁻¹ ≤ 1 / x
  rw [inv_sub_inv (by linarith) (by linarith), div_le_div_iff₀ (by positivity) hx0]
  nlinarith

lemma cs_w {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * x i ^ 2 := by
  have := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * x i)
  have e1 : ∀ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * x i) = w i * x i := fun i hi => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (w i) * x i) ^ 2 = w i * x i ^ 2 := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rwa [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3] at this

lemma cs_two {a x P W Q : ℝ} (ha : 0 ≤ a) (hW : 0 ≤ W) (hQ : 0 ≤ Q) (h : P ^ 2 ≤ W * Q) :
    (a * x + P) ^ 2 ≤ (a + W) * (a * x ^ 2 + Q) := by
  rcases hW.eq_or_lt with hW0 | hW0
  · subst hW0
    have : P = 0 := by nlinarith [sq_nonneg P]
    subst this
    nlinarith [mul_nonneg ha hQ]
  · have h1 : 0 ≤ W * (Q + W * x ^ 2 - 2 * x * P) := by nlinarith [sq_nonneg (W * x - P)]
    have hk : 0 ≤ Q + W * x ^ 2 - 2 * x * P := (mul_nonneg_iff_of_pos_left hW0).1 h1
    nlinarith [mul_nonneg ha hk]

lemma abel_id (g : ℕ → ℂ) (f : ℕ → ℝ) (N M : ℕ) (h : N ≤ M) :
    ∑ n ∈ Finset.Ioc N M, g n * (f n : ℂ) =
      (∑ n ∈ Finset.Ioc N M, g n) * (f M : ℂ) +
      ∑ i ∈ Finset.Ico N M, (∑ n ∈ Finset.Ioc N i, g n) * ((f i - f (i + 1) : ℝ) : ℂ) := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [sum_Ioc_succ_top (by omega), sum_Ioc_succ_top (by omega),
      sum_Ico_succ_top hM, ih]
    push_cast; ring

lemma telesc (f : ℕ → ℝ) (N M : ℕ) (h : N ≤ M) :
    f M + ∑ i ∈ Finset.Ico N M, (f i - f (i + 1)) = f N := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih => rw [sum_Ico_succ_top hM]; linarith

lemma abel_sq (g : ℕ → ℂ) (f : ℕ → ℝ) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (hf0 : ∀ i, 1 ≤ i → 0 ≤ f i) (hf1 : ∀ i, 1 ≤ i → f i ≤ 1)
    (hst : ∀ i, 1 ≤ i → 0 ≤ f i - f (i + 1) ∧ f i - f (i + 1) ≤ 1 / i) :
    ‖∑ n ∈ Finset.Ioc N M, g n * (f n : ℂ)‖ ^ 2 ≤
      ‖∑ n ∈ Finset.Ioc N M, g n‖ ^ 2 +
        ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) * ‖∑ n ∈ Finset.Ioc N i, g n‖ ^ 2 := by
  have hM1 : 1 ≤ M := le_trans hN hNM
  have hi1 : ∀ i ∈ Finset.Ico N M, 1 ≤ i := fun i hi => le_trans hN (Finset.mem_Ico.1 hi).1
  set G : ℕ → ℂ := fun i => ∑ n ∈ Finset.Ioc N i, g n
  set Δ : ℕ → ℝ := fun i => f i - f (i + 1)
  rw [abel_id g f N M hNM]
  have h1 : ‖G M * (f M : ℂ) + ∑ i ∈ Finset.Ico N M, G i * (Δ i : ℂ)‖ ≤
      f M * ‖G M‖ + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (sum_le_sum fun i hi => ?_)))
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf0 M hM1), mul_comm]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hst i (hi1 i hi)).1, mul_comm]
  have h2 := cs_two (x := ‖G M‖) (hf0 M hM1)
    (sum_nonneg fun i hi => (hst i (hi1 i hi)).1)
    (sum_nonneg fun i hi => mul_nonneg (hst i (hi1 i hi)).1 (sq_nonneg ‖G i‖))
    (cs_w (Finset.Ico N M) Δ (fun i => ‖G i‖) fun i hi => (hst i (hi1 i hi)).1)
  have htel := telesc f N M hNM
  have h3 : f M * ‖G M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖ ^ 2 ≤
      ‖G M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) * ‖G i‖ ^ 2 := by
    refine add_le_add ?_ (sum_le_sum fun i hi => ?_)
    · nlinarith [hf1 M hM1, sq_nonneg ‖G M‖]
    · exact mul_le_mul_of_nonneg_right (hst i (hi1 i hi)).2 (sq_nonneg _)
  have h4 : 0 ≤ f M * ‖G M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖ ^ 2 :=
    add_nonneg (mul_nonneg (hf0 M hM1) (sq_nonneg _))
      (sum_nonneg fun i hi => mul_nonneg (hst i (hi1 i hi)).1 (sq_nonneg _))
  have hfN := hf1 N hN
  have h5 : 0 ≤ f M * ‖G M‖ + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖ :=
    add_nonneg (mul_nonneg (hf0 M hM1) (norm_nonneg _))
      (sum_nonneg fun i hi => mul_nonneg (hst i (hi1 i hi)).1 (norm_nonneg _))
  calc ‖G M * (f M : ℂ) + ∑ i ∈ Finset.Ico N M, G i * (Δ i : ℂ)‖ ^ 2
      ≤ (f M * ‖G M‖ + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (f M + ∑ i ∈ Finset.Ico N M, Δ i) *
        (f M * ‖G M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖ ^ 2) := h2
    _ ≤ 1 * (f M * ‖G M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, Δ i * ‖G i‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ h4
        have : f M + ∑ i ∈ Finset.Ico N M, Δ i = f N := htel
        linarith
    _ ≤ _ := by rw [one_mul]; exact h3

lemma sum_Ioc_split (h : ℕ → ℂ) (N : ℕ → ℕ) (hN : Monotone N) (J : ℕ) :
    ∑ n ∈ Finset.Ioc (N 0) (N J), h n = ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ioc (N j) (N (j + 1)), h n := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ← ih,
      sum_Ioc_consecutive _ (hN (Nat.zero_le _)) (hN (Nat.le_succ _))]

lemma dyadic_split (h : ℕ → ℂ) {X Z : ℕ} (hX : 1 ≤ X) (hXZ : X ≤ Z) :
    ‖∑ n ∈ Finset.Ioc X Z, h n‖ ^ 2 ≤ ((Nat.log 2 Z + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.range (Nat.log 2 Z + 1),
        ‖∑ n ∈ Finset.Ioc (min (X * 2 ^ j) Z) (min (X * 2 ^ (j + 1)) Z), h n‖ ^ 2 := by
  set J := Nat.log 2 Z + 1
  set N : ℕ → ℕ := fun j => min (X * 2 ^ j) Z
  have hmono : Monotone N := fun i j hij =>
    min_le_min_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hij))
  have h0 : N 0 = X := by simp [N, hXZ]
  have hJ : N J = Z := by
    have h1 : Z < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) Z
    have h2 : 2 ^ J ≤ X * 2 ^ J := Nat.le_mul_of_pos_left _ hX
    simp only [N]; omega
  have hsplit := sum_Ioc_split h N hmono J
  rw [h0, hJ] at hsplit
  rw [hsplit]
  have hcard := sq_sum_le_card_mul_sum_sq (s := Finset.range J)
    (f := fun j => ‖∑ n ∈ Finset.Ioc (N j) (N (j + 1)), h n‖)
  rw [card_range] at hcard
  calc ‖∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ioc (N j) (N (j + 1)), h n‖ ^ 2
      ≤ (∑ j ∈ Finset.range J, ‖∑ n ∈ Finset.Ioc (N j) (N (j + 1)), h n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := hcard

private abbrev divFn (n : ℕ) : ℝ := ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)

private lemma harmonic_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  simpa only [add_comm (1 : ℝ)] using PaperLib.RiemannZeta.harmonic_sum_le M hM

private lemma sum_divFn_sq_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 ≤ (M : ℝ) * (Real.log M + 1) ^ 3 := by
  simpa only [divFn, PaperLib.RiemannZeta.divCount_eq_sigma_zero, add_comm (1 : ℝ)]
    using PaperLib.RiemannZeta.sum_divCount_sq_le M hM

-- Type I. Abel summation and the discrete mean square.
lemma MV_fam {C : ℝ} (hC : (fun (C : ℝ) => ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (P : Finset ℝ), 1 ≤ T →
    (∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
    ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * x))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) C) (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (hT : 1 ≤ T) (S : Finset ℕ)
    (γ : ℕ → ℝ) (hγ : ∀ k ∈ S, T₀ ≤ γ k ∧ γ k ≤ T₀ + T)
    (hsep : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → 1 ≤ |γ k - γ k'|) :
    ∑ k ∈ S, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * γ k))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
  classical
  have hinj : Set.InjOn γ S := fun k hk k' hk' he => by
    by_contra hne
    have := hsep k hk k' hk' hne
    rw [he, sub_self, abs_zero] at this
    linarith
  have h := hC N b T₀ T (S.image γ) hT (by
      intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx; exact hγ k hk) (by
      intro x hx y hy hxy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy
      exact hsep k hk k' hk' (fun h => hxy (h ▸ rfl)))
  rwa [sum_image hinj] at h

lemma cpow_split (n : ℕ) (hn : 1 ≤ n) (ρ : ℂ) (σ : ℝ) :
    (n : ℂ) ^ (-ρ) = (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(Complex.I * ρ.im)) *
      (((n : ℝ) ^ (-(ρ.re - σ)) : ℝ) : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, ← cpow_add _ _ hn0,
    ← cpow_add _ _ hn0]
  congr 1
  conv_lhs => rw [← Complex.re_add_im ρ]
  push_cast; ring

lemma typeI_block {C : ℝ} (hC0 : 0 < C) (hC : (fun (C : ℝ) => ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (P : Finset ℝ), 1 ≤ T →
    (∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
    ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * x))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) C) (c : ℕ → ℂ) (σ : ℝ) (S : Finset ℕ)
    (ρ : ℕ → ℂ) (T₀ T : ℝ) (hT : 1 ≤ T) (hγ : ∀ k ∈ S, T₀ ≤ (ρ k).im ∧ (ρ k).im ≤ T₀ + T)
    (hsep : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → 1 ≤ |(ρ k).im - (ρ k').im|)
    (hβ : ∀ k ∈ S, σ ≤ (ρ k).re ∧ (ρ k).re ≤ σ + 1)
    {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (hM : M ≤ 2 * N) :
    ∑ k ∈ S, ‖∑ n ∈ Finset.Ioc N M, c n * (n : ℂ) ^ (-ρ k)‖ ^ 2 ≤
      2 * (C * (T + 2 * N) * Real.log (2 * N + 2) *
        ∑ n ∈ Finset.Ioc N M, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2) := by
  set Q := ∑ n ∈ Finset.Ioc N M, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2
  set B := C * (T + 2 * N) * Real.log (2 * N + 2) * Q
  set g : ℕ → ℕ → ℂ := fun k n => c n * (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(Complex.I * (ρ k).im))
  set G : ℕ → ℕ → ℂ := fun k i => ∑ n ∈ Finset.Ioc N i, g k n
  have hab : ∀ k ∈ S, ‖∑ n ∈ Finset.Ioc N M, c n * (n : ℂ) ^ (-ρ k)‖ ^ 2 ≤
      ‖G k M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) * ‖G k i‖ ^ 2 := by
    intro k hk
    obtain ⟨hb1, hb2⟩ := hβ k hk
    set f : ℕ → ℝ := fun n => (n : ℝ) ^ (-((ρ k).re - σ))
    have heq : ∑ n ∈ Finset.Ioc N M, c n * (n : ℂ) ^ (-ρ k) =
        ∑ n ∈ Finset.Ioc N M, g k n * (f n : ℂ) := by
      refine sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.1 hn).1; omega
      rw [cpow_split n hn1 (ρ k) σ]; simp only [g, f]; ring
    rw [heq]
    refine abel_sq (g k) f hN hNM (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun i hi => Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hi) (by linarith))
      (fun i hi => ?_)
    have := rpow_step (a := (ρ k).re - σ) (by linarith) (by linarith) (x := (i : ℝ))
      (by exact_mod_cast hi)
    simp only [f]; push_cast; exact this
  have hlogN : 0 ≤ Real.log (2 * (N : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := by
    have : (0:ℝ) ≤ T + 2 * N := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0.le this) hlogN) hQ0
  have hmv : ∀ i, N ≤ i → i ≤ M → ∑ k ∈ S, ‖G k i‖ ^ 2 ≤ B := by
    intro i hNi hiM
    set b : ℕ → ℂ := fun n => if N < n then c n * (n : ℂ) ^ (-(σ : ℂ)) else 0
    have hG : ∀ k, G k i = ∑ n ∈ Finset.Icc 1 i, b n * (n : ℂ) ^ (-(Complex.I * (ρ k).im)) := by
      intro k
      have e1 : G k i = ∑ n ∈ Finset.Ioc N i, b n * (n : ℂ) ^ (-(Complex.I * (ρ k).im)) :=
        sum_congr rfl fun n hn => by simp only [b, g, if_pos (Finset.mem_Ioc.1 hn).1]
      rw [e1]
      apply sum_subset
      · intro n hn; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
      · intro n hn hn'
        have : ¬ N < n := by simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn hn'; omega
        simp only [b, if_neg this, zero_mul]
    have hmv0 := MV_fam hC i b T₀ T hT S (fun k => (ρ k).im) hγ hsep
    have hbsum : ∑ n ∈ Finset.Icc 1 i, ‖b n‖ ^ 2 ≤ Q := by
      calc ∑ n ∈ Finset.Icc 1 i, ‖b n‖ ^ 2 = ∑ n ∈ Finset.Ioc N i, ‖b n‖ ^ 2 := by
            symm; apply sum_subset
            · intro n hn; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
            · intro n hn hn'
              have : ¬ N < n := by simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn hn'; omega
              simp only [b, if_neg this, norm_zero]; norm_num
        _ = ∑ n ∈ Finset.Ioc N i, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 :=
            sum_congr rfl fun n hn => by simp only [b, if_pos (Finset.mem_Ioc.1 hn).1]
        _ ≤ Q := sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hiM)
            (fun _ _ _ => sq_nonneg _)
    have hi2 : (i : ℝ) ≤ 2 * N := by exact_mod_cast (le_trans hiM hM)
    have hlog : Real.log (i + 2) ≤ Real.log (2 * N + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog0 : 0 ≤ Real.log ((i : ℝ) + 2) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
    calc ∑ k ∈ S, ‖G k i‖ ^ 2 = ∑ k ∈ S,
          ‖∑ n ∈ Finset.Icc 1 i, b n * (n : ℂ) ^ (-(Complex.I * (ρ k).im))‖ ^ 2 :=
          sum_congr rfl fun k _ => by rw [hG k]
      _ ≤ C * (T + i) * Real.log (i + 2) * ∑ n ∈ Finset.Icc 1 i, ‖b n‖ ^ 2 := hmv0
      _ ≤ B := by
          have hT0 : (0:ℝ) ≤ T + i := by positivity
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC0.le) hlog hlog0
            (by positivity)) hbsum (sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg (by positivity) hlogN)
  have hsumi : ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) ≤ 1 := by
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have h1 : ∀ i ∈ Finset.Ico N M, (1 / (i : ℝ)) ≤ 1 / N := fun i hi =>
      one_div_le_one_div_of_le hN0 (by exact_mod_cast (Finset.mem_Ico.1 hi).1)
    calc _ ≤ ∑ i ∈ Finset.Ico N M, (1 / (N : ℝ)) := sum_le_sum h1
      _ = ((M - N : ℕ) : ℝ) * (1 / (N : ℝ)) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (1 / (N : ℝ)) := by
          gcongr; exact_mod_cast (by omega : M - N ≤ N)
      _ = 1 := by field_simp
  calc ∑ k ∈ S, ‖∑ n ∈ Finset.Ioc N M, c n * (n : ℂ) ^ (-ρ k)‖ ^ 2
      ≤ ∑ k ∈ S, (‖G k M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) * ‖G k i‖ ^ 2) :=
        sum_le_sum hab
    _ = ∑ k ∈ S, ‖G k M‖ ^ 2 + ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) * ∑ k ∈ S, ‖G k i‖ ^ 2 := by
        rw [sum_add_distrib, sum_comm]; simp_rw [mul_sum]
    _ ≤ B + ∑ i ∈ Finset.Ico N M, (1 / (i : ℝ)) * B :=
        add_le_add (hmv M hNM le_rfl) (sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hmv i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2.le)
            (by positivity))
    _ = B + (∑ i ∈ Finset.Ico N M, (1 / (i : ℝ))) * B := by rw [sum_mul]
    _ ≤ B + 1 * B := by gcongr
    _ = 2 * B := by ring

lemma blockQ {C₃ σ : ℝ} (hσ : 0 ≤ σ) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ C₃ * divFn n)
    {N M : ℕ} (hN : 1 ≤ N) (hM : M ≤ 2 * N) :
    ∑ n ∈ Finset.Ioc N M, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 ≤
      C₃ ^ 2 * ((N : ℝ) ^ (-σ)) ^ 2 *
        (((2 * N : ℕ) : ℝ) * (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ 3) := by
  have h2N : 1 ≤ 2 * N := by omega
  calc ∑ n ∈ Finset.Ioc N M, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2
      ≤ ∑ n ∈ Finset.Ioc N M, C₃ ^ 2 * ((N : ℝ) ^ (-σ)) ^ 2 * divFn n ^ 2 := by
        refine sum_le_sum fun n hn => ?_
        have hn1 : N < n := (Finset.mem_Ioc.1 hn).1
        have hnpos : 0 < n := by omega
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos]
        have e : (-(σ : ℂ)).re = -σ := by simp
        rw [e]
        have h1 : (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hN) (by exact_mod_cast hn1.le)
            (by linarith)
        have h2 : ‖c n‖ ≤ C₃ * divFn n := hc n
        have h3 : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        calc (‖c n‖ * (n : ℝ) ^ (-σ)) ^ 2 ≤ (C₃ * divFn n * (N : ℝ) ^ (-σ)) ^ 2 := by
              apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) h3)
              exact mul_le_mul h2 h1 h3 (le_trans (norm_nonneg _) h2)
          _ = _ := by ring
    _ = C₃ ^ 2 * ((N : ℝ) ^ (-σ)) ^ 2 * ∑ n ∈ Finset.Ioc N M, divFn n ^ 2 := by
        rw [mul_sum]
    _ ≤ C₃ ^ 2 * ((N : ℝ) ^ (-σ)) ^ 2 * ∑ n ∈ Finset.Icc 1 (2 * N), divFn n ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => sq_nonneg _)
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (sum_divFn_sq_le h2N) (by positivity)

lemma sep_aux {γ : ℕ → ℝ} {k k' : ℕ} (hk : (k : ℝ) < γ k ∧ γ k ≤ k + 1)
    (hk' : (k' : ℝ) < γ k' ∧ γ k' ≤ k' + 1) (hne : k ≠ k') (hpar : k % 2 = k' % 2) :
    1 ≤ |γ k - γ k'| := by
  rcases (by omega : k + 2 ≤ k' ∨ k' + 2 ≤ k) with h | h
  · have : (k : ℝ) + 2 ≤ k' := by exact_mod_cast h
    rw [abs_sub_comm]; exact le_abs.2 (Or.inl (by linarith))
  · have : (k' : ℝ) + 2 ≤ k := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))

lemma typeI_total {C₄ C₃ σ T : ℝ} (hC0 : 0 < C₄) (hC : (fun (C : ℝ) => ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (P : Finset ℝ), 1 ≤ T →
    (∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
    ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * x))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) C₄) (hC3 : 0 < C₃) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ C₃ * divFn n) (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (hT : 1 ≤ T) (S : Finset ℕ)
    (ρ : ℕ → ℂ)
    (hγ : ∀ k ∈ S, T ≤ (ρ k).im ∧ (ρ k).im ≤ 2 * T ∧ (k : ℝ) < (ρ k).im ∧ (ρ k).im ≤ k + 1)
    (hβ : ∀ k ∈ S, σ ≤ (ρ k).re ∧ (ρ k).re ≤ σ + 1) {X Z : ℕ} (hX : 1 ≤ X) (hXZ : X ≤ Z) :
    ∑ k ∈ S, ‖∑ n ∈ Finset.Ioc X Z, c n * (n : ℂ) ^ (-ρ k)‖ ^ 2 ≤
      ((Nat.log 2 Z + 1 : ℕ) : ℝ) ^ 2 * (4 * C₄ * C₃ ^ 2 * (Real.log (2 * Z + 2) + 1) ^ 4 *
        (2 * T * (X : ℝ) ^ (1 - 2 * σ) + 4 * (Z : ℝ) ^ (2 - 2 * σ))) := by
  set J := Nat.log 2 Z + 1
  set L := Real.log (2 * Z + 2) + 1
  set R := 4 * C₄ * C₃ ^ 2 * L ^ 4 * (2 * T * (X : ℝ) ^ (1 - 2 * σ) + 4 * (Z : ℝ) ^ (2 - 2 * σ))
  set F : ℕ → ℕ → ℂ := fun j k =>
    ∑ n ∈ Finset.Ioc (min (X * 2 ^ j) Z) (min (X * 2 ^ (j + 1)) Z), c n * (n : ℂ) ^ (-ρ k)
  have hZ1 : (1:ℝ) ≤ Z := by exact_mod_cast le_trans hX hXZ
  have hblock : ∀ j, ∑ k ∈ S, ‖F j k‖ ^ 2 ≤ R := by
    intro j
    set N := min (X * 2 ^ j) Z with hNdef
    set M := min (X * 2 ^ (j + 1)) Z with hMdef
    have hXN : X ≤ N := le_min (Nat.le_mul_of_pos_right _ (by positivity)) hXZ
    have hN1 : 1 ≤ N := le_trans hX hXN
    have hNZ : N ≤ Z := min_le_right _ _
    have hNM : N ≤ M := min_le_min_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))
    have hM2 : M ≤ 2 * N := by
      have e : X * 2 ^ (j + 1) = 2 * (X * 2 ^ j) := by ring
      rw [hMdef, hNdef, e]; omega
    have hpart : ∀ (q : ℕ → Prop) [DecidablePred q], (∀ k k', q k → q k' → k % 2 = k' % 2) →
        ∑ k ∈ S.filter q, ‖F j k‖ ^ 2 ≤ 2 * (C₄ * (T + 2 * N) * Real.log (2 * N + 2) *
          ∑ n ∈ Finset.Ioc N M, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2) := by
      intro q _ hq
      refine typeI_block hC0 hC c σ (S.filter q) ρ T T hT (fun k hk => ?_)
        (fun k hk k' hk' hne => ?_) (fun k hk => hβ k (Finset.mem_filter.1 hk).1) hN1 hNM hM2
      · obtain ⟨h1, h2, -, -⟩ := hγ k (Finset.mem_filter.1 hk).1; constructor <;> linarith
      · rw [Finset.mem_filter] at hk hk'
        obtain ⟨-, -, a1, a2⟩ := hγ k hk.1
        obtain ⟨-, -, b1, b2⟩ := hγ k' hk'.1
        exact sep_aux (γ := fun k => (ρ k).im) ⟨a1, a2⟩ ⟨b1, b2⟩ hne (hq k k' hk.2 hk'.2)
    have h0 := hpart (fun k => k % 2 = 0) (fun k k' h h' => by omega)
    have h1 := hpart (fun k => ¬ k % 2 = 0) (fun k k' h h' => by omega)
    rw [← sum_filter_add_sum_filter_not S (fun k => k % 2 = 0)]
    have hQ := blockQ (σ := σ) (by linarith) c hc hN1 hM2
    set Q := ∑ n ∈ Finset.Ioc N M, ‖c n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2
    suffices hs : 2 * (C₄ * (T + 2 * N) * Real.log (2 * N + 2) * Q) ≤ R / 2 by linarith
    push_cast at hQ
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
    have hXN' : (X:ℝ) ≤ N := by exact_mod_cast hXN
    have hNZ' : (N:ℝ) ≤ Z := by exact_mod_cast hNZ
    have hX0 : (0:ℝ) < X := by exact_mod_cast hX
    set u := (N : ℝ) ^ (-σ)
    have e0 : u ^ 2 = (N : ℝ) ^ (-2 * σ) := by
      rw [show (-2 * σ) = (-σ) * 2 by ring, Real.rpow_mul hN0.le, Real.rpow_two]
    have e1 : u ^ 2 * N = (N : ℝ) ^ (1 - 2 * σ) := by
      rw [e0, ← Real.rpow_add_one hN0.ne']; congr 1; ring
    have e2 : (N : ℝ) ^ (1 - 2 * σ) * N = (N : ℝ) ^ (2 - 2 * σ) := by
      rw [← Real.rpow_add_one hN0.ne']; congr 1; ring
    have i1 : (N : ℝ) ^ (1 - 2 * σ) ≤ (X : ℝ) ^ (1 - 2 * σ) :=
      Real.rpow_le_rpow_of_nonpos hX0 hXN' (by linarith)
    have i2 : (N : ℝ) ^ (2 - 2 * σ) ≤ (Z : ℝ) ^ (2 - 2 * σ) :=
      Real.rpow_le_rpow hN0.le hNZ' (by linarith)
    have hA : (T + 2 * N) * (u ^ 2 * (2 * N)) ≤
        2 * T * (X : ℝ) ^ (1 - 2 * σ) + 4 * (Z : ℝ) ^ (2 - 2 * σ) := by
      calc (T + 2 * N) * (u ^ 2 * (2 * N)) = 2 * T * (u ^ 2 * N) + 4 * ((u ^ 2 * N) * N) := by
            ring
        _ = 2 * T * (N : ℝ) ^ (1 - 2 * σ) + 4 * (N : ℝ) ^ (2 - 2 * σ) := by rw [e1, e2]
        _ ≤ _ := by gcongr
    have hlog1 : Real.log (2 * N + 2) ≤ L := by
      have : Real.log (2 * (N:ℝ) + 2) ≤ Real.log (2 * Z + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      simp only [L]; linarith
    have hlog2 : Real.log (2 * N) + 1 ≤ L := by
      have : Real.log (2 * (N:ℝ)) ≤ Real.log (2 * Z + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      simp only [L]; linarith
    have hN1' : (1:ℝ) ≤ N := by exact_mod_cast hN1
    have hlog2' : 0 ≤ Real.log (2 * (N:ℝ)) + 1 := by
      have : 0 ≤ Real.log (2 * (N:ℝ)) := Real.log_nonneg (by linarith)
      linarith
    have hlog0 : 0 ≤ Real.log (2 * (N:ℝ) + 2) := Real.log_nonneg (by linarith)
    have hQ' : Q ≤ C₃ ^ 2 * u ^ 2 * ((2 * N) * L ^ 3) := by
      refine hQ.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlog2' hlog2 3) (by positivity)) (by positivity))
    have hT2 : (0:ℝ) ≤ T + 2 * N := by positivity
    calc 2 * (C₄ * (T + 2 * N) * Real.log (2 * N + 2) * Q)
        ≤ 2 * (C₄ * (T + 2 * N) * L * (C₃ ^ 2 * u ^ 2 * ((2 * N) * L ^ 3))) := by
          have hL0 : 0 ≤ L := le_trans hlog0 hlog1
          have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
          exact mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left hlog1 (mul_nonneg hC0.le hT2)) hQ' hQ0
            (mul_nonneg (mul_nonneg hC0.le hT2) hL0)) (by norm_num)
      _ = 2 * C₄ * C₃ ^ 2 * L ^ 4 * ((T + 2 * N) * (u ^ 2 * (2 * N))) := by ring
      _ ≤ 2 * C₄ * C₃ ^ 2 * L ^ 4 *
          (2 * T * (X : ℝ) ^ (1 - 2 * σ) + 4 * (Z : ℝ) ^ (2 - 2 * σ)) := by
          gcongr
      _ = R / 2 := by simp only [R]; ring
  calc ∑ k ∈ S, ‖∑ n ∈ Finset.Ioc X Z, c n * (n : ℂ) ^ (-ρ k)‖ ^ 2
      ≤ ∑ k ∈ S, (J : ℝ) * ∑ j ∈ Finset.range J, ‖F j k‖ ^ 2 :=
        sum_le_sum fun k _ => dyadic_split (fun n => c n * (n : ℂ) ^ (-ρ k)) hX hXZ
    _ = (J : ℝ) * ∑ j ∈ Finset.range J, ∑ k ∈ S, ‖F j k‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ ≤ (J : ℝ) * ∑ j ∈ Finset.range J, R := by
        gcongr with j; exact hblock j
    _ = (J : ℝ) ^ 2 * R := by rw [sum_const, card_range, nsmul_eq_mul]; ring

lemma cont_dir (b : ℕ → ℂ) (N : ℕ) (s : ℝ → ℂ) (hs : Continuous s) :
    Continuous fun t => ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (s t) :=
  continuous_finsetSum _ fun n hn => continuous_const.mul (hs.const_cpow (Or.inl (by
    have := (Finset.mem_Icc.1 hn).1; exact_mod_cast (by omega : n ≠ 0))))

lemma nat_sep {m m' : ℕ} (h : m ≠ m') (u : ℝ) : 1 ≤ |(u + m) - (u + m')| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast h
    rw [abs_sub_comm]; exact le_abs.2 (Or.inl (by linarith))
  · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))

lemma cont_mv {C : ℝ} (hC : (fun (C : ℝ) => ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (P : Finset ℝ), 1 ≤ T →
    (∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
    ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * x))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) C) (b : ℕ → ℂ) (N K : ℕ) (hK : 1 ≤ K) :
    ∫ t in (0 : ℝ)..K, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * t))‖ ^ 2 ≤
      C * (K + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
  set h : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * t))‖ ^ 2
  have hc : Continuous h := ((cont_dir b N _ (by fun_prop)).norm).pow 2
  set Bd := C * (K + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2
  have h1 : ∫ t in (0 : ℝ)..K, h t = ∑ m ∈ Finset.range K, ∫ u in (0:ℝ)..1, h (u + m) := by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => (m : ℝ)) (n := K)
      (f := h) (μ := MeasureTheory.volume) (fun k _ => hc.intervalIntegrable _ _)
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at this
    rw [← this]
    refine sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_comp_add_right h (m : ℝ), zero_add, add_comm (1:ℝ)]
  have hcm : ∀ m : ℕ, Continuous fun u : ℝ => h (u + m) := fun m =>
    hc.comp (continuous_id.add continuous_const)
  have h2 : ∑ m ∈ Finset.range K, ∫ u in (0:ℝ)..1, h (u + m) =
      ∫ u in (0:ℝ)..1, ∑ m ∈ Finset.range K, h (u + m) :=
    (intervalIntegral.integral_finsetSum fun m _ => (hcm m).intervalIntegrable _ _).symm
  rw [h1, h2]
  calc ∫ u in (0:ℝ)..1, ∑ m ∈ Finset.range K, h (u + m) ≤ ∫ u in (0:ℝ)..1, Bd := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
          fun u hu => ?_
        · exact (continuous_finsetSum _ fun m _ => hcm m).intervalIntegrable _ _
        · refine MV_fam hC N b 0 K (by exact_mod_cast hK) (Finset.range K) (fun m => u + m)
            (fun m hm => ?_) (fun m _ m' _ hne => nat_sep hne u)
          have : (m : ℝ) + 1 ≤ K := by exact_mod_cast (Finset.mem_range.1 hm)
          constructor <;> linarith [hu.1, hu.2, (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    _ = Bd := by simp

lemma adj (g : ℝ → ℝ) (hg : Continuous g) (c : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ t in c + k..c + k + 1, g t = ∫ t in c..c + n, g t := by
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => c + k) (n := n)
    (f := g) (μ := MeasureTheory.volume) (fun k _ => hg.intervalIntegrable _ _)
  simpa [add_assoc] using this

lemma window_cover {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (c : ℝ) (n m : ℕ) :
    ∑ i ∈ Finset.range n, ∫ t in c + i..c + i + m, g t ≤ m * ∫ t in c..c + m + n, g t := by
  have h1 : ∀ i : ℕ, ∫ t in c + i..c + i + m, g t =
      ∑ j ∈ Finset.range m, ∫ t in (c + j) + i..(c + j) + i + 1, g t := by
    intro i
    rw [← adj g hg (c + i) m]
    refine sum_congr rfl fun j _ => by ring_nf
  simp_rw [h1]
  rw [sum_comm]
  calc ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n, ∫ t in c + j + i..c + j + i + 1, g t
      = ∑ j ∈ Finset.range m, ∫ t in c + j..c + j + n, g t :=
        sum_congr rfl fun j _ => adj g hg (c + j) n
    _ ≤ ∑ j ∈ Finset.range m, ∫ t in c..c + m + n, g t := by
        refine sum_le_sum fun j hj => ?_
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hj
        exact intervalIntegral.integral_mono_interval
          (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
          (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (by linarith)
          (Filter.Eventually.of_forall fun t => hg0 t) (hg.intervalIntegrable _ _)
    _ = m * ∫ t in c..c + m + n, g t := by
        rw [sum_const, card_range, nsmul_eq_mul]

-- Type II. Control the overlapping windows on the critical line.
lemma typeII_count {C₃ W m : ℝ} (hC3 : 0 < C₃) (hW : 0 ≤ W) (hm : 0 < m) {g h : ℝ → ℝ}
    (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hh : Continuous h)
    (hamgm : ∀ t, h t ≤ m * g t + 1 / (4 * m ^ 3))
    (S : Finset ℕ) (γ : ℕ → ℝ) (L₁ : ℝ) (L : ℕ) (hL : L₁ ≤ L) (hm3 : 2 * C₃ * W * L₁ ≤ m ^ 3)
    (K0 n : ℕ) (hS : ∀ k ∈ S, K0 ≤ k ∧ k < K0 + n)
    (hγ : ∀ k ∈ S, (k : ℝ) < γ k ∧ γ k ≤ k + 1 ∧ 0 ≤ Real.log (γ k) ∧ Real.log (γ k) ≤ L₁)
    (hdet : ∀ k ∈ S,
      1 / 2 ≤ C₃ * W * ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), h t) :
    (S.card : ℝ) ≤ 4 * C₃ * W * m * (((2 * L + 1 : ℕ) : ℝ) *
      ∫ t in ((K0 : ℝ) - L)..((K0 : ℝ) - L + ((2 * L + 1 : ℕ) : ℝ) + n), g t) := by
  set m' : ℕ := 2 * L + 1 with hm'
  have hm'c : (m' : ℝ) = 2 * L + 1 := by simp [m']
  set f : ℕ → ℝ := fun k => ∫ t in ((k : ℝ) - L)..((k : ℝ) - L + m'), g t
  have hf0 : ∀ k, 0 ≤ f k := fun k => intervalIntegral.integral_nonneg
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (fun t _ => hg0 t)
  have hCW : 0 ≤ C₃ * W := mul_nonneg hC3.le hW
  have hk : ∀ k ∈ S, 1 / 4 ≤ C₃ * W * m * f k := by
    intro k hkS
    obtain ⟨g1, g2, g3, g4⟩ := hγ k hkS
    have hwin_le : γ k - Real.log (γ k) ≤ γ k + Real.log (γ k) := by linarith
    have hwin : ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), g t ≤ f k :=
      intervalIntegral.integral_mono_interval (by linarith) hwin_le (by rw [hm'c]; linarith)
        (Filter.Eventually.of_forall fun t => hg0 t) (hg.intervalIntegrable _ _)
    have hI : ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), h t ≤
        m * f k + 2 * L₁ * (1 / (4 * m ^ 3)) := by
      calc ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), h t
          ≤ ∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), (m * g t + 1 / (4 * m ^ 3)) :=
            intervalIntegral.integral_mono_on hwin_le (hh.intervalIntegrable _ _)
              (((continuous_const.mul hg).add continuous_const).intervalIntegrable _ _)
              fun t _ => hamgm t
        _ = m * (∫ t in (γ k - Real.log (γ k))..(γ k + Real.log (γ k)), g t) +
              2 * Real.log (γ k) * (1 / (4 * m ^ 3)) := by
            rw [intervalIntegral.integral_add (f := fun t => m * g t) (g := fun _ => 1 / (4 * m ^ 3))
              ((continuous_const.mul hg).intervalIntegrable _ _)
              intervalIntegrable_const, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ m * f k + 2 * L₁ * (1 / (4 * m ^ 3)) :=
            add_le_add (mul_le_mul_of_nonneg_left hwin hm.le)
              (mul_le_mul_of_nonneg_right (show 2 * Real.log (γ k) ≤ 2 * L₁ by linarith)
                (by positivity))
    have hsmall : C₃ * W * (2 * L₁ * (1 / (4 * m ^ 3))) ≤ 1 / 4 := by
      rw [show C₃ * W * (2 * L₁ * (1 / (4 * m ^ 3))) = (2 * C₃ * W * L₁) / (4 * m ^ 3) by
        field_simp]
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 := mul_le_mul_of_nonneg_left hI hCW
    have e : C₃ * W * (m * f k + 2 * L₁ * (1 / (4 * m ^ 3))) =
        C₃ * W * m * f k + C₃ * W * (2 * L₁ * (1 / (4 * m ^ 3))) := by ring
    linarith [hdet k hkS]
  have hsum : (S.card : ℝ) * (1 / 4) ≤ C₃ * W * m * ∑ k ∈ S, f k := by
    rw [mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, sum_mul]
    exact sum_le_sum fun k hkS => by simpa using hk k hkS
  have hsub : ∑ k ∈ S, f k ≤ ∑ i ∈ Finset.range n, f (K0 + i) := by
    calc ∑ k ∈ S, f k ≤ ∑ k ∈ Finset.Ico K0 (K0 + n), f k :=
          sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_Ico.2 (hS k hk))
            (fun k _ _ => hf0 k)
      _ = _ := by rw [sum_Ico_eq_sum_range]; simp
  have hfi : ∀ i, f (K0 + i) = ∫ t in ((K0 : ℝ) - L) + i..((K0 : ℝ) - L) + i + m', g t := by
    intro i; simp only [f]; push_cast; ring_nf
  rw [sum_congr rfl (fun i _ => hfi i)] at hsub
  have hwc := window_cover hg hg0 ((K0 : ℝ) - L) n m'
  have hCWm : 0 ≤ C₃ * W * m := mul_nonneg hCW hm.le
  have := mul_le_mul_of_nonneg_left (hsub.trans hwc) hCWm
  linarith

lemma one_le_log {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; linarith

lemma log_le_two_fifths {T : ℝ} (hT : 25 ≤ T) : Real.log T ≤ 2 * T / 5 := by
  have h1 := Real.log_le_rpow_div (x := T) (by linarith) (by norm_num : (0:ℝ) < 1 / 2)
  have hs : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hs5 : 5 ≤ T ^ (1 / 2 : ℝ) := by
    have : (25:ℝ) ^ (1 / 2 : ℝ) = 5 := by
      rw [show (25:ℝ) = 5 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← this]; exact Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  have h1' : Real.log T ≤ 2 * T ^ (1 / 2 : ℝ) := by
    linarith [h1, show T ^ (1 / 2 : ℝ) / (1 / 2) = 2 * T ^ (1 / 2 : ℝ) by ring]
  nlinarith

lemma log_pow_le {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) (p : ℕ) (hp : 0 < p) :
    Real.log T ^ p ≤ (p / δ) ^ p * T ^ δ := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h := Real.log_le_rpow_div (x := T) (by linarith) (by positivity : 0 < δ / p)
  have h0 : 0 ≤ Real.log T := Real.log_nonneg hT
  calc Real.log T ^ p ≤ (T ^ (δ / p) / (δ / p)) ^ p := pow_le_pow_left₀ h0 h p
    _ = (p / δ) ^ p * T ^ δ := by
      rw [div_pow, ← Real.rpow_natCast (T ^ (δ / p)), ← Real.rpow_mul (by linarith)]
      have : δ / p * (p : ℝ) = δ := by field_simp
      rw [this, div_pow, div_pow]; field_simp

lemma natlog_le {Z : ℕ} (hZ : 1 ≤ Z) : ((Nat.log 2 Z : ℕ) : ℝ) ≤ 2 * Real.log Z := by
  have h1 : (2:ℝ) ^ (Nat.log 2 Z) ≤ Z := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_gt_d9
  have h0 : (0:ℝ) ≤ Nat.log 2 Z := Nat.cast_nonneg _
  nlinarith

lemma cont_zeta_half : Continuous fun t : ℝ => riemannZeta (1 / 2 + Complex.I * t) := by
  rw [continuous_iff_continuousAt]; intro t
  have hne : (1 / 2 + Complex.I * t : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 2 + Complex.I * t : ℂ)) (x := t)
    (differentiableAt_riemannZeta hne).continuousAt
    (by fun_prop : Continuous fun t : ℝ => (1 / 2 + Complex.I * t : ℂ)).continuousAt

lemma ingham_exp {σ : ℝ} (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 7 / 10) :
    3 / (4 - 2 * σ) * (2 - 2 * σ) = 3 * (1 - σ) / (2 - σ) ∧
    3 / (4 - 2 * σ) * (4 * ((1 / 2 - σ) / 3)) + 1 = 3 * (1 - σ) / (2 - σ) ∧
    2 - 2 * σ ≤ 3 * (1 - σ) / (2 - σ) ∧ 3 * (1 - σ) / (2 - σ) ≤ 1 ∧ 0 ≤ 3 * (1 - σ) / (2 - σ) := by
  have h1 : (0:ℝ) < 4 - 2 * σ := by linarith
  have h2 : (0:ℝ) < 2 - σ := by linarith
  refine ⟨by field_simp; ring, by field_simp; ring, ?_, ?_, div_nonneg (by linarith) h2.le⟩
  · rw [le_div_iff₀ h2]; nlinarith
  · rw [div_le_iff₀ h2]; linarith

lemma typeI_final {C₄ C₃ σ T θ η : ℝ} (hC₄ : 0 < C₄) (hC₃ : 0 < C₃) (hσ : 1 / 2 ≤ σ)
    (hσ1 : σ ≤ 7 / 10) (hT : 25 ≤ T) (hθ : θ = 3 / (4 - 2 * σ)) (hη0 : 0 ≤ η)
    (hθ2 : θ * (1 + η) ≤ 2) {K0 Zn : ℕ} (hK0 : T - 1 < K0) (hK0Z : K0 ≤ Zn) (hK01 : 1 ≤ K0)
    (hZn : (Zn : ℝ) ≤ T ^ (θ * (1 + η))) :
    ((Nat.log 2 Zn + 1 : ℕ) : ℝ) ^ 2 * (4 * C₄ * C₃ ^ 2 * (Real.log (2 * Zn + 2) + 1) ^ 4 *
        (2 * T * (K0 : ℝ) ^ (1 - 2 * σ) + 4 * (Zn : ℝ) ^ (2 - 2 * σ))) ≤
      2 ^ 18 * C₄ * C₃ ^ 2 * Real.log T ^ 6 * T ^ (3 * (1 - σ) / (2 - σ) + η) := by
  obtain ⟨e1, -, e3, e4, e5⟩ := ingham_exp hσ hσ1
  set a0 := 3 * (1 - σ) / (2 - σ)
  set ℓ := Real.log T
  have hT0 : 0 < T := by linarith
  have hℓ : 1 ≤ ℓ := one_le_log (by linarith)
  have hZ1 : 1 ≤ Zn := le_trans hK01 hK0Z
  have hZ1' : (1:ℝ) ≤ Zn := by exact_mod_cast hZ1
  have hZT : (Zn : ℝ) ≤ T ^ 2 := by
    refine hZn.trans ?_
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hθ2

  have hJ : ((Nat.log 2 Zn + 1 : ℕ) : ℝ) ≤ 5 * ℓ := by
    have h1 := natlog_le hZ1
    have h2 : Real.log Zn ≤ 2 * ℓ := by
      have := Real.log_le_log (by positivity) hZT
      rwa [Real.log_pow] at this
    push_cast; linarith

  have hL : Real.log (2 * Zn + 2) + 1 ≤ 4 * ℓ := by
    have h1 : 2 * (Zn:ℝ) + 2 ≤ T ^ 3 := by nlinarith
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hL0 : 0 ≤ Real.log (2 * Zn + 2) + 1 := by
    have : 0 ≤ Real.log (2 * (Zn:ℝ) + 2) := Real.log_nonneg (by linarith)
    linarith

  set E := T ^ (a0 + η)
  have hK0' : T / 2 ≤ K0 := by linarith
  have hP1 : 2 * T * (K0 : ℝ) ^ (1 - 2 * σ) ≤ 4 * E := by
    have i1 : (K0 : ℝ) ^ (1 - 2 * σ) ≤ (T / 2) ^ (1 - 2 * σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hK0' (by linarith)
    have i2 : (T / 2) ^ (1 - 2 * σ) ≤ 2 * T ^ (1 - 2 * σ) := by
      rw [Real.div_rpow hT0.le (by norm_num)]
      have h2 : (2:ℝ) ^ (-1:ℝ) ≤ 2 ^ (1 - 2 * σ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_neg_one] at h2
      have hpos : 0 < (2:ℝ) ^ (1 - 2 * σ) := by positivity
      rw [div_le_iff₀ hpos]
      have : 0 ≤ T ^ (1 - 2 * σ) := by positivity
      nlinarith
    have i3 : T * T ^ (1 - 2 * σ) = T ^ (2 - 2 * σ) := by
      rw [mul_comm, ← Real.rpow_add_one hT0.ne']; congr 1; ring
    have i4 : T ^ (2 - 2 * σ) ≤ E := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hK0pos : 0 ≤ (K0 : ℝ) ^ (1 - 2 * σ) := by positivity
    nlinarith
  have hP2 : (Zn : ℝ) ^ (2 - 2 * σ) ≤ E := by
    calc (Zn : ℝ) ^ (2 - 2 * σ) ≤ (T ^ (θ * (1 + η))) ^ (2 - 2 * σ) :=
          Real.rpow_le_rpow (by positivity) hZn (by linarith)
      _ = T ^ (a0 * (1 + η)) := by
          rw [← Real.rpow_mul hT0.le]; congr 1; rw [← e1, hθ]; ring
      _ ≤ E := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have hE0 : 0 ≤ E := by positivity
  have hP : 2 * T * (K0 : ℝ) ^ (1 - 2 * σ) + 4 * (Zn : ℝ) ^ (2 - 2 * σ) ≤ 8 * E := by linarith
  have hP0 : 0 ≤ 2 * T * (K0 : ℝ) ^ (1 - 2 * σ) + 4 * (Zn : ℝ) ^ (2 - 2 * σ) := by positivity
  calc ((Nat.log 2 Zn + 1 : ℕ) : ℝ) ^ 2 * (4 * C₄ * C₃ ^ 2 * (Real.log (2 * Zn + 2) + 1) ^ 4 *
        (2 * T * (K0 : ℝ) ^ (1 - 2 * σ) + 4 * (Zn : ℝ) ^ (2 - 2 * σ)))
      ≤ (5 * ℓ) ^ 2 * (4 * C₄ * C₃ ^ 2 * (4 * ℓ) ^ 4 * (8 * E)) := by
        apply mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2) _ (by positivity)
          (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL 4) (by positivity))
          hP hP0 (by positivity)
    _ = 204800 * C₄ * C₃ ^ 2 * ℓ ^ 6 * E := by ring
    _ ≤ 2 ^ 18 * C₄ * C₃ ^ 2 * ℓ ^ 6 * E := by gcongr; norm_num

lemma band_occ {A : ℝ}
    (hA1 : ∀ k : ℕ, ((zeroCountOn riemannZeta) {z : ℂ | 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k+1} : ℝ)
      ≤ A * Real.log (k+3)) (hA : 0 < A) {σ T : ℝ} (hσ : 1 / 2 ≤ σ) (hT : 1 ≤ T) :
    ((zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ A * Real.log (2 * T + 3) *
      ((Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter (fun k => (zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) ≠ 0)).card := by
  have h1 := zc_le_boxes (S := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) (a := T) (b := 2 * T) (by linarith)
    (bx_bdd _ _ _) (fun z hz => ⟨hz.2.2.1, hz.2.2.2⟩)
  change (zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) ≤ ∑ k ∈ Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊, (zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) at h1
  rw [← sum_filter_ne_zero] at h1
  calc ((zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ)
      ≤ ∑ k ∈ (Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter (fun k => (zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) ≠ 0),
          ((zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ k ∈ (Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter (fun k => (zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) ≠ 0),
          A * Real.log (2 * T + 3) := by
        refine sum_le_sum fun k hk => ?_
        have hkT : (k : ℝ) ≤ 2 * T := by
          have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2
          exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
        have hsub : (fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k ⊆ (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) k (k + 1) := fun z hz =>
          ⟨le_trans hσ hz.1.1, hz.1.2.1, hz.2.1, hz.2.2⟩
        have hm : ((zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) : ℝ) ≤ (zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) k (k + 1)) := by
          exact_mod_cast zc_mono hsub (bx_bdd _ _ _)
        refine hm.trans ((hA1 k).trans ?_)
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hA.le
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

lemma le_sq_of {T x : ℝ} (hT : 25 ≤ T) (hx : x ≤ 3 * T + 2) : x ≤ T ^ 2 := by nlinarith

set_option maxHeartbeats 1000000 in
lemma band_bound (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D T₁ : ℝ, 0 < D ∧ 25 ≤ T₁ ∧ ∀ σ T : ℝ, 1 / 2 + ε / 4 ≤ σ → σ ≤ 7 / 10 → T₁ ≤ T →
      ((zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ D * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
  obtain ⟨A, hA, hA1⟩ := hH1
  obtain ⟨C₂, hC₂, hC2⟩ := hH2
  obtain ⟨C₃, T₀, hC₃, hC3⟩ := hH3 (ε / 4) (by positivity) (by linarith)
  obtain ⟨C₄, hC₄, hMV⟩ := hH4
  refine ⟨2 * A * (4 * (2 ^ 18 * C₄ * C₃ ^ 2) + 56 * C₃ * (2 * C₃ + 1) * (12 * C₂ + 10 * C₄)) *
    (14 / ε) ^ 7, max T₀ 25, by positivity, le_max_right _ _, ?_⟩
  intro σ T hσ1 hσ2 hT
  have hT25 : 25 ≤ T := le_trans (le_max_right _ _) hT
  have hTT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := by linarith
  have hσh : 1 / 2 ≤ σ := by linarith
  obtain ⟨e1, e2, e3, e4, e5⟩ := ingham_exp hσh hσ2
  set ℓ := Real.log T with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_log (by linarith)
  have hℓT : ℓ ≤ 2 * T / 5 := log_le_two_fifths hT25
  set η := ε / 4 with hη
  set θ := 3 / (4 - 2 * σ) with hθ
  set a0 := 3 * (1 - σ) / (2 - σ) with ha0
  have hθ1 : 1 ≤ θ := by rw [hθ, le_div_iff₀ (by linarith)]; linarith
  have hθ2 : θ * (1 + η) ≤ 2 := by
    rw [hθ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  set Y := T ^ θ with hY
  have hTY : T ≤ Y := by
    calc T = T ^ (1:ℝ) := (Real.rpow_one T).symm
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
  have hY1 : 1 ≤ Y := by linarith
  have hYT2 : Y ≤ T ^ 2 := by
    have : θ ≤ θ * (1 + η) := le_mul_of_one_le_right (by linarith) (by linarith)
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hYη : Y ^ (1 + η) = T ^ (θ * (1 + η)) := by rw [hY, ← Real.rpow_mul hT0.le]
  obtain ⟨c, hc, hdet⟩ := hC3 T Y hTT₀ hTY
  set K0 := ⌊T⌋₊ with hK0
  set K1 := ⌊2 * T⌋₊ with hK1
  set Zn := ⌊Y ^ (1 + η)⌋₊ with hZn
  have hK0T : (K0 : ℝ) ≤ T := Nat.floor_le hT0.le
  have hK0l : T - 1 < K0 := by have := Nat.lt_floor_add_one T; linarith
  have hK01 : 1 ≤ K0 := Nat.le_floor (by norm_num; linarith)
  have hK1T : (K1 : ℝ) ≤ 2 * T := Nat.floor_le (by linarith)
  have hK01' : K0 ≤ K1 := Nat.floor_le_floor (by linarith)
  have hYYη : Y ≤ Y ^ (1 + η) := by
    calc Y = Y ^ (1:ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hK0Z : K0 ≤ Zn := Nat.floor_le_floor (by linarith)
  have hZnT : (Zn : ℝ) ≤ T ^ (θ * (1 + η)) :=
    (Nat.floor_le (by linarith)).trans (le_of_eq hYη)
  set O := (Finset.Icc K0 K1).filter (fun k => (zeroCountOn riemannZeta) ((fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k) ≠ 0) with hO
  have hocc : ((zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ A * Real.log (2 * T + 3) * O.card :=
    band_occ hA1 hA hσh (by linarith)
  have hex : ∀ k ∈ O, ∃ ρ ∈ (fun (σ T : ℝ) (k : ℕ) => (((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T) ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : Set ℂ)) σ T k, riemannZeta ρ = 0 := fun k hk =>
    exists_zero (Finset.mem_filter.1 hk).2
  choose! ρ hρB hρz using hex
  have hP : ∀ k ∈ O, σ ≤ (ρ k).re ∧ (ρ k).re ≤ 1 ∧ T < (ρ k).im ∧ (ρ k).im ≤ 2 * T ∧
      (k : ℝ) < (ρ k).im ∧ (ρ k).im ≤ k + 1 := fun k hk => by
    obtain ⟨⟨a, b, c', d⟩, e, f⟩ := hρB k hk; exact ⟨a, b, c', d, e, f⟩
  have hOK : ∀ k ∈ O, K0 ≤ k ∧ k ≤ K1 := fun k hk =>
    Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
  set F : ℂ → ℂ := fun s => ∑ n ∈ Finset.Ioc K0 Zn, c n * (n : ℂ) ^ (-s) with hF
  set O₁ := O.filter (fun k => 1 / 2 ≤ ‖F (ρ k)‖) with hO₁
  set O₂ := O.filter (fun k => ¬ 1 / 2 ≤ ‖F (ρ k)‖) with hO₂
  have hcard : (O.card : ℝ) = O₁.card + O₂.card := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]

  have hI1 : (O₁.card : ℝ) ≤ 4 * ∑ k ∈ O₁, ‖F (ρ k)‖ ^ 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have := (Finset.mem_filter.1 hk).2
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ ‖F (ρ k)‖ ^ 2 := pow_le_pow_left₀ (by norm_num) this 2
    push_cast; linarith
  have hI2 := typeI_total (T := T) (σ := σ) hC₄ hMV hC₃ c hc hσh (by linarith) (by linarith) O₁ ρ
    (fun k hk => by
      obtain ⟨-, -, a, b, c', d⟩ := hP k (Finset.mem_filter.1 hk).1; exact ⟨a.le, b, c', d⟩)
    (fun k hk => by
      obtain ⟨a, b, -⟩ := hP k (Finset.mem_filter.1 hk).1; exact ⟨a, by linarith⟩) hK01 hK0Z
  have hI3 := typeI_final hC₄ hC₃ hσh hσ2 hT25 rfl (by linarith) hθ2 hK0l hK0Z hK01 hZnT
  have hI : (O₁.card : ℝ) ≤ 4 * (2 ^ 18 * C₄ * C₃ ^ 2 * ℓ ^ 6 * T ^ (a0 + η)) := by
    linarith

  set M : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 K0,
    ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t)) with hM
  set Zt : ℝ → ℂ := fun t => riemannZeta (1 / 2 + Complex.I * t) with hZt
  have hZc : Continuous Zt := cont_zeta_half
  have hMc : Continuous M := cont_dir _ K0 _ (by fun_prop)
  set g : ℝ → ℝ := fun t => ‖Zt t‖ ^ 4 / 4 + ‖M t‖ ^ 2 / 2 with hg
  set h : ℝ → ℝ := fun t => ‖Zt t * M t‖ with hh
  have hgc : Continuous g := by
    simp only [g]; exact ((hZc.norm.pow 4).div_const 4).add ((hMc.norm.pow 2).div_const 2)
  have hg0 : ∀ t, 0 ≤ g t := fun t => by simp only [g]; positivity
  have hhc : Continuous h := (hZc.mul hMc).norm
  set W := Y ^ (1 / 2 - σ) with hW
  set w := Y ^ ((1 / 2 - σ) / 3) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by linarith) _
  have hWw : W = w ^ 3 := by
    have h := Real.rpow_mul (by linarith : (0:ℝ) ≤ Y) ((1 / 2 - σ) / 3) ((3:ℕ):ℝ)
    rw [Real.rpow_natCast, show (1 / 2 - σ) / 3 * ((3:ℕ):ℝ) = 1 / 2 - σ by push_cast; ring] at h
    exact h
  have hW0 : 0 ≤ W := by rw [hWw]; positivity
  set L₁ := 2 * ℓ with hL₁
  set m := (2 * C₃ + 1) * L₁ * w with hm
  have hm0 : 0 < m := mul_pos (mul_pos (by linarith) (by linarith)) hw0
  have hm3 : 2 * C₃ * W * L₁ ≤ m ^ 3 := by
    have h1 : 2 * C₃ + 1 ≤ (2 * C₃ + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : L₁ ≤ L₁ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : 2 * C₃ * L₁ ≤ (2 * C₃ + 1) ^ 3 * L₁ ^ 3 := by
      calc 2 * C₃ * L₁ ≤ (2 * C₃ + 1) * L₁ := by nlinarith
        _ ≤ (2 * C₃ + 1) ^ 3 * L₁ ^ 3 := mul_le_mul h1 h2 (by linarith) (by positivity)
    rw [hWw, hm, mul_pow, mul_pow]
    have : 0 ≤ w ^ 3 := by positivity
    calc 2 * C₃ * w ^ 3 * L₁ = (2 * C₃ * L₁) * w ^ 3 := by ring
      _ ≤ ((2 * C₃ + 1) ^ 3 * L₁ ^ 3) * w ^ 3 := mul_le_mul_of_nonneg_right h3 this
  have hamgm : ∀ t, h t ≤ m * g t + 1 / (4 * m ^ 3) := fun t => by
    simp only [h, g, norm_mul]; exact amgm4 hm0 (norm_nonneg _) (norm_nonneg _)
  have hII := typeII_count hC₃ hW0 hm0 hgc hg0 hhc hamgm O₂ (fun k => (ρ k).im) L₁ ⌈L₁⌉₊
    (Nat.le_ceil _) hm3 K0 (K1 + 1 - K0)
    (fun k hk => by have := hOK k (Finset.mem_filter.1 hk).1; omega)
    (fun k hk => by
      obtain ⟨-, -, a, b, c', d⟩ := hP k (Finset.mem_filter.1 hk).1
      refine ⟨c', d, Real.log_nonneg (by linarith), ?_⟩
      have h1 : (ρ k).im ≤ T ^ 2 := le_sq_of hT25 (by linarith)
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2; push_cast at h2; exact h2)
    (fun k hk => by
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      obtain ⟨a, b, c', d, -, -⟩ := hP k hk1
      have hd' : 1 ≤ ‖F (ρ k)‖ + C₃ * Y ^ (1 / 2 - (ρ k).re) *
          ∫ t in ((ρ k).im - Real.log (ρ k).im)..((ρ k).im + Real.log (ρ k).im), h t :=
        hdet (ρ k) (hρz k hk1) (by linarith) c'.le (hYT2.trans (pow_le_pow_left₀ hT0.le c'.le 2))
      have hI0 : 0 ≤ ∫ t in ((ρ k).im - Real.log (ρ k).im)..((ρ k).im + Real.log (ρ k).im), h t :=
        intervalIntegral.integral_nonneg (by
          have := Real.log_nonneg (show (1:ℝ) ≤ (ρ k).im by linarith); linarith)
          (fun t _ => norm_nonneg _)
      have hYW : Y ^ (1 / 2 - (ρ k).re) ≤ W := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYW hC₃.le) hI0
      push Not at hk2
      linarith)

  set L' := ⌈L₁⌉₊ with hL'
  have hL'1 : (L' : ℝ) < L₁ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hncast : ((K1 + 1 - K0 : ℕ) : ℝ) = K1 + 1 - K0 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm'cast : ((2 * L' + 1 : ℕ) : ℝ) = 2 * L' + 1 := by push_cast; ring
  rw [hncast, hm'cast] at hII
  have hint1 : ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t ≤
      ∫ t in (0:ℝ)..3 * T, g t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t => hg0 t) (hgc.intervalIntegrable _ _)
  have hgint : ∫ t in (0:ℝ)..3 * T, g t = (∫ t in (0:ℝ)..3 * T, ‖Zt t‖ ^ 4) / 4 +
      (∫ t in (0:ℝ)..3 * T, ‖M t‖ ^ 2) / 2 := by
    simp only [g]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_div, intervalIntegral.integral_div]
    · exact ((hZc.norm.pow 4).div_const 4).intervalIntegrable _ _
    · exact ((hMc.norm.pow 2).div_const 2).intervalIntegrable _ _
  have hz4 : ∫ t in (0:ℝ)..3 * T, ‖Zt t‖ ^ 4 ≤ C₂ * (3 * T) * Real.log (3 * T) ^ 4 :=
    hC2 (3 * T) (by linarith)
  have hlog3 : Real.log (3 * T) ≤ 2 * ℓ := by
    have h1 : 3 * T ≤ T ^ 2 := le_sq_of hT25 (by linarith)
    have := Real.log_le_log (by linarith) h1; rw [Real.log_pow] at this; push_cast at this
    exact this
  have hlog30 : 0 ≤ Real.log (3 * T) := Real.log_nonneg (by linarith)
  have hz4' : ∫ t in (0:ℝ)..3 * T, ‖Zt t‖ ^ 4 ≤ C₂ * (3 * T) * (2 * ℓ) ^ 4 :=
    hz4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog30 hlog3 4) (by positivity))
  set Kc := ⌈3 * T⌉₊ with hKc
  have hKc : 3 * T ≤ Kc := Nat.le_ceil _
  have hKc' : (Kc : ℝ) < 3 * T + 1 := Nat.ceil_lt_add_one (by linarith)
  have hKc1 : 1 ≤ Kc := by exact_mod_cast (show (1:ℝ) ≤ Kc by linarith)
  set b : ℕ → ℂ := fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ))
    with hb
  have hMb : ∀ t : ℝ, M t = ∑ n ∈ Finset.Icc 1 K0, b n * (n : ℂ) ^ (-(Complex.I * t)) := fun t => by
    simp only [M, b]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hn).1; exact_mod_cast (by omega : n ≠ 0)
    rw [neg_add, cpow_add _ _ hn0]; ring
  have hm2 : ∫ t in (0:ℝ)..3 * T, ‖M t‖ ^ 2 ≤
      C₄ * (Kc + K0) * Real.log (K0 + 2) * ∑ n ∈ Finset.Icc 1 K0, ‖b n‖ ^ 2 := by
    calc ∫ t in (0:ℝ)..3 * T, ‖M t‖ ^ 2 ≤ ∫ t in (0:ℝ)..Kc, ‖M t‖ ^ 2 :=
          intervalIntegral.integral_mono_interval le_rfl (by linarith) hKc
            (Filter.Eventually.of_forall fun t => sq_nonneg ‖M t‖)
            ((hMc.norm.pow 2).intervalIntegrable _ _)
      _ = ∫ t in (0:ℝ)..Kc, ‖∑ n ∈ Finset.Icc 1 K0, b n * (n : ℂ) ^ (-(Complex.I * t))‖ ^ 2 := by
          simp_rw [hMb]
      _ ≤ _ := cont_mv hMV b K0 Kc hKc1
  have hbsum : ∑ n ∈ Finset.Icc 1 K0, ‖b n‖ ^ 2 ≤ Real.log K0 + 1 := by
    refine le_trans (sum_le_sum fun n hn => ?_) (harmonic_Icc_le K0 hK01)
    have hn1 := (Finset.mem_Icc.1 hn).1
    have hnpos : 0 < n := by omega
    simp only [b]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos, Complex.norm_intCast]
    have hmu : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hre : (-(1 / 2 : ℂ)).re = -(1 / 2) := by norm_num
    rw [hre]
    have hn' : (0:ℝ) < n := by exact_mod_cast hnpos
    have hsq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le,
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
    have h0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    calc (|((ArithmeticFunction.moebius n : ℤ) : ℝ)| * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2
        ≤ (1 * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by gcongr
      _ = 1 / (n : ℝ) := by rw [one_mul, hsq]
  have hlogK : Real.log ((K0 : ℝ) + 2) ≤ 2 * ℓ := by
    have h1 : (K0 : ℝ) + 2 ≤ T ^ 2 := le_sq_of hT25 (by linarith)
    have := Real.log_le_log (by positivity) h1; rw [Real.log_pow] at this; push_cast at this
    exact this
  have hlogK0 : 0 ≤ Real.log ((K0 : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlogK1 : Real.log (K0 : ℝ) + 1 ≤ 2 * ℓ := by
    have := Real.log_le_log (by linarith) hK0T; linarith
  have hlogK10 : 0 ≤ Real.log (K0 : ℝ) + 1 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ K0 by linarith); linarith
  have hm2' : ∫ t in (0:ℝ)..3 * T, ‖M t‖ ^ 2 ≤ C₄ * (5 * T) * (2 * ℓ) * (2 * ℓ) := by
    refine hm2.trans ?_
    have hbs0 : 0 ≤ ∑ n ∈ Finset.Icc 1 K0, ‖b n‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hKK : (Kc : ℝ) + K0 ≤ 5 * T := by linarith
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hKK hC₄.le) hlogK hlogK0
      (by positivity)) (hbsum.trans hlogK1) hbs0 (by positivity)
  have hgI : ∫ t in (0:ℝ)..3 * T, g t ≤ (12 * C₂ + 10 * C₄) * T * ℓ ^ 4 := by
    rw [hgint]
    have hℓ4 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ1 (by norm_num)
    have := mul_le_mul_of_nonneg_left hℓ4 (by positivity : 0 ≤ C₄ * T)
    linarith
  have hint0 : 0 ≤ ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hg0 t)
  have hL'7 : 2 * (L' : ℝ) + 1 ≤ 7 * ℓ := by linarith
  have hw4 : w ^ 4 = T ^ (θ * (4 * ((1 / 2 - σ) / 3))) := by
    rw [hw, hY, ← Real.rpow_mul hT0.le, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1; push_cast; ring
  have hTw : T * w ^ 4 = T ^ a0 := by
    rw [hw4, mul_comm, ← Real.rpow_add_one hT0.ne', e2]
  have hII' : (O₂.card : ℝ) ≤ 56 * C₃ * (2 * C₃ + 1) * (12 * C₂ + 10 * C₄) * ℓ ^ 6 * T ^ a0 := by
    refine hII.trans ?_
    rw [← hTw, hWw, hm]
    have hL0 : 0 ≤ 2 * (L' : ℝ) + 1 := by positivity
    have step : (2 * (L' : ℝ) + 1) *
        ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t ≤
        (7 * ℓ) * ((12 * C₂ + 10 * C₄) * T * ℓ ^ 4) :=
      mul_le_mul hL'7 (hint1.trans hgI) hint0 (by positivity)
    have hpos : 0 ≤ 4 * C₃ * w ^ 3 * ((2 * C₃ + 1) * L₁ * w) := by positivity
    calc 4 * C₃ * w ^ 3 * ((2 * C₃ + 1) * L₁ * w) * ((2 * (L' : ℝ) + 1) *
          ∫ t in ((K0 : ℝ) - L')..((K0 : ℝ) - L' + (2 * L' + 1) + (K1 + 1 - K0)), g t)
        ≤ 4 * C₃ * w ^ 3 * ((2 * C₃ + 1) * L₁ * w) * ((7 * ℓ) * ((12 * C₂ + 10 * C₄) * T * ℓ ^ 4)) :=
          mul_le_mul_of_nonneg_left step hpos
      _ = 56 * C₃ * (2 * C₃ + 1) * (12 * C₂ + 10 * C₄) * ℓ ^ 6 * (T * w ^ 4) := by
          rw [hL₁]; ring

  have hlog23 : Real.log (2 * T + 3) ≤ 2 * ℓ := by
    have h1 : 2 * T + 3 ≤ T ^ 2 := le_sq_of hT25 (by linarith)
    have := Real.log_le_log (by linarith) h1; rw [Real.log_pow] at this; push_cast at this
    exact this
  have hlog230 : 0 ≤ Real.log (2 * T + 3) := Real.log_nonneg (by linarith)
  have hE : T ^ a0 ≤ T ^ (a0 + η) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  set E := T ^ (a0 + η) with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hK2 : 0 ≤ 56 * C₃ * (2 * C₃ + 1) * (12 * C₂ + 10 * C₄) * ℓ ^ 6 := by positivity
  have hII'' := hII'.trans (mul_le_mul_of_nonneg_left hE hK2)
  have hcount : (O.card : ℝ) ≤ (4 * (2 ^ 18 * C₄ * C₃ ^ 2) +
      56 * C₃ * (2 * C₃ + 1) * (12 * C₂ + 10 * C₄)) * ℓ ^ 6 * E := by
    rw [hcard]; linarith
  have hℓ7 := log_pow_le (T := T) (δ := ε / 2) (by linarith) (by positivity) 7 (by norm_num)
  rw [← hℓ, show ((7:ℕ) : ℝ) / (ε / 2) = 14 / ε by field_simp; norm_num] at hℓ7
  set K := 4 * (2 ^ 18 * C₄ * C₃ ^ 2) + 56 * C₃ * (2 * C₃ + 1) * (12 * C₂ + 10 * C₄) with hK
  have hK0' : 0 < K := by positivity
  have hexp : T ^ (ε / 2) * E ≤ T ^ (a0 + ε) := by
    rw [hEdef, ← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc ((zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ A * Real.log (2 * T + 3) * O.card := hocc
    _ ≤ A * (2 * ℓ) * (K * ℓ ^ 6 * E) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog23 hA.le) hcount (Nat.cast_nonneg _)
          (by positivity)
    _ = 2 * A * K * E * ℓ ^ 7 := by ring
    _ ≤ 2 * A * K * E * ((14 / ε) ^ 7 * T ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left hℓ7 (by positivity)
    _ = 2 * A * K * (14 / ε) ^ 7 * (T ^ (ε / 2) * E) := by ring
    _ ≤ 2 * A * K * (14 / ε) ^ 7 * T ^ (a0 + ε) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

lemma band_all (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ T : ℝ, 1 / 2 + ε / 4 ≤ σ → σ ≤ 7 / 10 → 2 ≤ T →
      ((zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ D * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
  obtain ⟨D, T₁, hD, hT₁, hB⟩ := band_bound hH1 hH2 hH3 hH4 hε hε1
  refine ⟨D + (zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 (2 * T₁)), by positivity, fun σ T hσ1 hσ2 hT => ?_⟩
  obtain ⟨-, -, -, -, e5⟩ := ingham_exp (by linarith : 1 / 2 ≤ σ) hσ2
  have hT1 : 1 ≤ T ^ (3 * (1 - σ) / (2 - σ) + ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hN0 : (0:ℝ) ≤ (zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 (2 * T₁)) := Nat.cast_nonneg _
  by_cases h : T₁ ≤ T
  · calc _ ≤ D * T ^ (3 * (1 - σ) / (2 - σ) + ε) := hB σ T hσ1 hσ2 h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hle : ((zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ (zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 (2 * T₁)) := by
      exact_mod_cast zc_mono (S := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) (S' := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 (2 * T₁))
        (fun z hz => ⟨by linarith [hz.1], hz.2.1, by linarith [hz.2.2.1],
        by linarith [hz.2.2.2]⟩) (bx_bdd _ _ _)
    calc _ ≤ ((zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 (2 * T₁)) : ℝ) := hle
      _ ≤ (D + (zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 (2 * T₁))) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hT1 (by positivity)

lemma power_two_bounds {T : ℝ} (hT : 2 ≤ T) :
    ∃ k : ℕ, 2 ≤ (2 : ℝ) ^ (k + 1) ∧ T ≤ (2 : ℝ) ^ (k + 1) ∧ (2 : ℝ) ^ (k + 1) ≤ 2 * T := by
  let P (k : ℕ) := T ≤ (2 : ℝ) ^ (k + 1)
  have hP : ∃ k, P k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))⟩
  let k := Nat.find hP
  have hk : P k := Nat.find_spec hP
  refine ⟨k, ?_, hk, ?_⟩
  · simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ k + 1 by omega))
  · by_cases hk0 : k = 0
    · rw [hk0]
      norm_num
      linarith
    · have hSmall := Nat.find_min hP
        (show k - 1 < Nat.find hP from Nat.sub_lt (Nat.pos_of_ne_zero hk0) (by decide))
      change ¬T ≤ (2 : ℝ) ^ ((k - 1) + 1) at hSmall
      rw [show k - 1 + 1 = k by omega] at hSmall
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (lt_of_not_ge hSmall).le (by norm_num)

-- Sum the bands uniformly in the real part of the zero.
lemma dyadic {ε C amax : ℝ} (hε : 0 < ε) (hC : 0 < C) (P : ℝ → Prop) (a : ℝ → ℝ)
    (ha : ∀ σ, P σ → ε ≤ a σ ∧ a σ ≤ amax ∧ 1 / 2 ≤ σ)
    (hBand : ∀ σ T, P σ → 2 ≤ T → ((zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) : ℝ) ≤ C * T ^ a σ) :
    ∃ D, 0 < D ∧ ∀ σ T, P σ → 2 ≤ T → (zetaZeroCount σ T : ℝ) ≤ D * T ^ a σ := by
  let base := (zetaZeroCount (1 / 2) 2 : ℝ)
  let K := base + C / ((2 : ℝ) ^ ε - 1)
  have hε2 : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hε2' : 0 < (2 : ℝ) ^ ε - 1 := sub_pos.mpr hε2
  have hK : 0 < K := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos hC hε2')
  refine ⟨K * (2 : ℝ) ^ amax, by positivity, ?_⟩
  intro σ T hσ hT
  obtain ⟨hεa, hUp, hσh⟩ := ha σ hσ
  have ha0 : 0 < a σ := hε.trans_le hεa
  have hGa : (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ a σ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hεa
  have hRec : K + C ≤ K * (2 : ℝ) ^ a σ := by
    have hbase : 0 ≤ base := by positivity
    have hQuot : C / ((2 : ℝ) ^ ε - 1) ≤ K := le_add_of_nonneg_left hbase
    have hQ := (div_le_iff₀ hε2').mp hQuot
    have hdiff := mul_le_mul_of_nonneg_left hGa hK.le
    linarith
  have hDyadic (k : ℕ) :
      (zetaZeroCount σ ((2 : ℝ) ^ (k + 1)) : ℝ) ≤ K * ((2 : ℝ) ^ (k + 1)) ^ a σ := by
    induction k with
    | zero =>
      norm_num only [zero_add, pow_one]
      have hb : (zetaZeroCount σ 2 : ℝ) ≤ base := by
        change (zetaZeroCount σ 2 : ℝ) ≤ (zetaZeroCount (1 / 2) 2 : ℝ)
        exact_mod_cast count_mono (σ := 1 / 2) (τ := σ) hσh (le_refl (2 : ℝ))
      have hbaseK : base ≤ K := le_add_of_nonneg_right (div_pos hC hε2').le
      exact hb.trans (hbaseK.trans
        (le_mul_of_one_le_right hK.le (Real.one_le_rpow (by norm_num) ha0.le)))
    | succ k ih =>
      let s := (2 : ℝ) ^ (k + 1)
      have hs : 2 ≤ s := by
        change 2 ≤ (2 : ℝ) ^ (k + 1)
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k + 1 by omega)
      have he : (2 : ℝ) ^ (k.succ + 1) = 2 * s := by
        change (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1)
        rw [pow_succ, mul_comm]
      rw [he, count_split σ s (by linarith), Nat.cast_add]
      calc
        _ ≤ K * s ^ a σ + C * s ^ a σ := add_le_add ih (hBand σ s hσ hs)
        _ = (K + C) * s ^ a σ := (add_mul _ _ _).symm
        _ ≤ (K * (2 : ℝ) ^ a σ) * s ^ a σ := mul_le_mul_of_nonneg_right hRec (by positivity)
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
  obtain ⟨k, _, hk, hk'⟩ := power_two_bounds hT
  have hTP : 0 ≤ T := by linarith
  have hcount : (zetaZeroCount σ T : ℝ) ≤ (zetaZeroCount σ ((2 : ℝ) ^ (k + 1)) : ℝ) :=
    by exact_mod_cast count_mono (le_refl σ) hk
  calc
    _ ≤ K * ((2 : ℝ) ^ (k + 1)) ^ a σ := hcount.trans (hDyadic k)
    _ ≤ K * (2 * T) ^ a σ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hk' ha0.le) hK.le
    _ = K * (2 : ℝ) ^ a σ * T ^ a σ := by rw [Real.mul_rpow (by norm_num) hTP, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hUp) hK.le)
      (by positivity)

lemma near_half (hH1 : H1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 / 2 + ε / 4 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
  obtain ⟨A, hA, hA1⟩ := hH1
  refine ⟨12 * A / ε, by positivity, fun σ T hσ1 hσ2 hT => ?_⟩
  have hT0 : 0 < T := by linarith
  set ℓ := Real.log T with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)

  have h1 := zc_le_boxes (S := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 T) (a := 0) (b := T) le_rfl (bx_bdd _ _ _)
    (fun z hz => ⟨hz.2.2.1, hz.2.2.2⟩)
  rw [Nat.floor_zero] at h1
  have hbox : ∀ k ∈ Finset.Icc 0 ⌊T⌋₊,
      ((zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 T ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : ℝ) ≤
        A * Real.log (T + 3) := by
    intro k hk
    have hkT : (k : ℝ) ≤ T :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2).trans (Nat.floor_le hT0.le)
    have hm : ((zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 T ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) : ℝ) ≤
        (zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) k (k + 1)) := by
      exact_mod_cast zc_mono (S := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 T ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1})
        (S' := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) k (k + 1)) (fun z hz => ⟨hz.1.1, hz.1.2.1, hz.2.1, hz.2.2⟩) (bx_bdd _ _ _)
    exact hm.trans ((hA1 k).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hA.le))
  have hN : (zetaZeroCount σ T : ℝ) ≤ (T + 1) * (A * Real.log (T + 3)) := by
    have hmono : (zetaZeroCount σ T : ℝ) ≤ (zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) (1 / 2) 0 T) := by
      exact_mod_cast count_mono (σ := 1 / 2) (τ := σ) hσ1 (le_refl T)
    refine hmono.trans ((Nat.cast_le.2 h1).trans ?_)
    push_cast
    refine (sum_le_sum hbox).trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : ((⌊T⌋₊ + 1 - 0 : ℕ) : ℝ) ≤ T + 1 := by
      push_cast; linarith [Nat.floor_le hT0.le]
    have hl : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hlog3 : Real.log (T + 3) ≤ 3 * ℓ := by
    have h1 : T + 3 ≤ T ^ 3 := by
      have h4 : 4 ≤ T * T := by nlinarith
      have h5 : 4 * T ≤ T * T * T := by nlinarith
      nlinarith
    have := Real.log_le_log (by linarith) h1; rw [Real.log_pow] at this; push_cast at this
    exact this
  have hℓ1 := log_pow_le (T := T) (δ := ε / 2) (by linarith) (by positivity) 1 (by norm_num)
  rw [pow_one, pow_one, ← hℓ, show ((1:ℕ) : ℝ) / (ε / 2) = 2 / ε by field_simp; norm_num] at hℓ1
  have hexp : 1 + ε / 2 ≤ 3 * (1 - σ) / (2 - σ) + ε := by
    have h2 : (0:ℝ) < 2 - σ := by linarith
    have : 1 - ε / 2 ≤ 3 * (1 - σ) / (2 - σ) := by
      rw [le_div_iff₀ h2]; nlinarith
    linarith
  have hTp : T ^ (1 + ε / 2) ≤ T ^ (3 * (1 - σ) / (2 - σ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  have hTe : T * T ^ (ε / 2) = T ^ (1 + ε / 2) := by
    rw [mul_comm, ← Real.rpow_add_one hT0.ne']; congr 1; ring
  calc (zetaZeroCount σ T : ℝ) ≤ (T + 1) * (A * Real.log (T + 3)) := hN
    _ ≤ (2 * T) * (A * (3 * ((2 / ε) * T ^ (ε / 2)))) := by
        have hl : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
        apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (hlog3.trans (by linarith)) hA.le
    _ = 12 * A / ε * (T * T ^ (ε / 2)) := by field_simp; ring
    _ ≤ 12 * A / ε * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
        rw [hTe]; exact mul_le_mul_of_nonneg_left hTp (by positivity)

theorem main : H1 → H2 → H3 → H4 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R1.H1 := by
  intro hH1 hH2 hH3 hH4 ε hε
  set ε' := min ε 1 with hε'def
  have hε' : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'e : ε' ≤ ε := min_le_left _ _
  obtain ⟨C₀, hC₀, hnear⟩ := near_half hH1 hε' hε'1
  obtain ⟨Cb, hCb, hband⟩ := band_all hH1 hH2 hH3 hH4 hε' hε'1
  obtain ⟨D, hD, hdy⟩ := dyadic (ε := ε') (amax := 1 + ε') hε' hCb
    (fun σ => 1 / 2 + ε' / 4 ≤ σ ∧ σ ≤ 7 / 10) (fun σ => 3 * (1 - σ) / (2 - σ) + ε')
    (fun σ hσ => by
      obtain ⟨-, -, -, e4, e5⟩ := ingham_exp (by linarith [hσ.1] : 1 / 2 ≤ σ) hσ.2
      exact ⟨by linarith, by linarith, by linarith [hσ.1]⟩)
    (fun σ T hσ hT => hband σ T hσ.1 hσ.2 hT)
  refine ⟨C₀ + D, by positivity, fun σ T hσ1 hσ2 hT => ?_⟩
  have hTe : T ^ (3 * (1 - σ) / (2 - σ) + ε') ≤ T ^ (3 * (1 - σ) / (2 - σ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpos : 0 ≤ T ^ (3 * (1 - σ) / (2 - σ) + ε') := by positivity
  by_cases h : σ ≤ 1 / 2 + ε' / 4
  · exact (hnear σ T hσ1 h hT).trans
      (mul_le_mul (by linarith) hTe hpos (by positivity))
  · exact (hdy σ T ⟨by linarith, hσ2⟩ hT).trans
      (mul_le_mul (by linarith) hTe hpos (by positivity))

end Ingham

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1.H1 := by
  exact Ingham.main local_count fourth_moment detection discrete_mean
