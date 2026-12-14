/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 @deetilya
Proof and rational series by @deetilya.
The step-function bound below is adapted from @JaviSoto's Constant1a.mem_Ico_c1a,
and the normalization from @JasperFrancois's Constant1a.mem_Ioc_c1a,
both at open-math-agents commit 3a940323db2d.
-/

import FormalConjectures.OptimizationConstants.«1a»
import Mathlib

/-!
A finite formula with a quantitative error bound.

Put k = d+1 and N = k(k+1). Enumerate polynomials with N coefficients in
{0,...,N} whose coefficient sum is at least dN. Let B be the smallest
possible largest coefficient of the square. We prove
  2 B / (N (d+2)^2) ≤ C1a ≤ 2 B / (N d^2).
For the lower estimate, slide a window of width k mesh spaces over a
probability density. Split one window into k slices. On each antidiagonal,
a slice and the opposite window add into an interval of width k+1.
For fixed slice offset the slices are disjoint, so Fubini bounds the whole
antidiagonal. Rounding down loses at most one unit per coefficient.
-/

/-
The step-function argument in the first namespace comes from the upper
certificate by JaviSoto, based on work of Willy Nilsson (PR #6085)
and Will Kirschenman (optimization-certificates, c1ead4cfdde623a57d3a60f8b8abe56337095927).
The original certificate also credits Josh Hurst (c1a-n262144-lean,
4a317a4f5819308ed7fbb91332a78479e9554ae6). Its license follows.

MIT License

Copyright (c) 2026 Will Kirschenman
Copyright (c) 2026 Josh Hurst

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace C1aUpper
open Finset
/-- Discrete autoconvolution of `a` restricted to indices `< N`. -/
def conv (N : ℕ) (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ range N, ∑ j ∈ range N, if i + j = m then a i * a j else 0

end C1aUpper

namespace C1aUpper

open MeasureTheory Set Finset

/-- The `k`-th step cell `(-1/4 + k h, -1/4 + (k + 1) h]`. -/
def cell (h : ℝ) (k : ℕ) : Set ℝ := Ioc (-1 / 4 + k * h) (-1 / 4 + (k + 1) * h)

/-- The step function with heights `a i` on the cells `i < N`. -/
noncomputable def stepF (N : ℕ) (a : ℕ → ℕ) (h : ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range N, (cell h i).indicator (fun _ => (a i : ℝ)) x

lemma cell_meas (h : ℝ) (k : ℕ) : MeasurableSet (cell h k) := measurableSet_Ioc

lemma vol_cell (h : ℝ) (k : ℕ) : volume (cell h k) = ENNReal.ofReal h := by
  rw [cell, Real.volume_Ioc]; congr 1; ring

lemma cell_disj {h : ℝ} (hh : 0 < h) {k l : ℕ} (hkl : k ≠ l) : Disjoint (cell h k) (cell h l) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [cell, Set.mem_Ioc] at hx hx'
  have h1 : (k : ℝ) * h < (l + 1) * h := by linarith
  have h2 : (l : ℝ) * h < (k + 1) * h := by linarith
  have h1' : (k : ℝ) < l + 1 := lt_of_mul_lt_mul_right h1 hh.le
  have h2' : (l : ℝ) < k + 1 := lt_of_mul_lt_mul_right h2 hh.le
  have : k < l + 1 := by exact_mod_cast h1'
  have : l < k + 1 := by exact_mod_cast h2'
  omega

lemma stepF_nonneg (N : ℕ) (a : ℕ → ℕ) (h : ℝ) : 0 ≤ stepF N a h := by
  intro x
  apply Finset.sum_nonneg
  intro i _
  apply Set.indicator_nonneg
  intro _ _; positivity

lemma stepF_meas (N : ℕ) (a : ℕ → ℕ) (h : ℝ) : Measurable (stepF N a h) := by
  unfold stepF
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.indicator (cell_meas h i)

lemma stepF_memLp (N : ℕ) (a : ℕ → ℕ) (h : ℝ) : MemLp (stepF N a h) 2 := by
  unfold stepF
  apply memLp_finsetSum
  intro i _
  apply memLp_indicator_const 2 (cell_meas h i)
  right; rw [vol_cell]; exact ENNReal.ofReal_ne_top

lemma stepF_integral (N : ℕ) (hN : 0 < N) (a : ℕ → ℕ) :
    ∫ x in (-1 / 4)..(1 / 4), stepF N a (1 / (2 * N)) x
      = (1 / (2 * N)) * (∑ i ∈ range N, (a i : ℝ)) := by
  set h : ℝ := 1 / (2 * N) with hdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := by positivity
  have hNh : (N : ℝ) * h = 1 / 2 := by rw [hdef]; field_simp
  rw [intervalIntegral.integral_of_le (by norm_num)]
  unfold stepF
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_indicator_const _ (cell_meas h i)]
    have hsub : cell h i ⊆ Ioc (-1 / 4) (1 / 4) := by
      have hi' : (i : ℝ) + 1 ≤ N := by
        have := Finset.mem_range.mp hi
        exact_mod_cast this
      intro x hx
      simp only [cell, Set.mem_Ioc] at hx ⊢
      constructor
      · have : 0 ≤ (i : ℝ) * h := by positivity
        linarith
      · have : ((i : ℝ) + 1) * h ≤ N * h := mul_le_mul_of_nonneg_right hi' hh.le
        linarith
    rw [Measure.real, Measure.restrict_apply (cell_meas h i), Set.inter_eq_left.mpr hsub,
      vol_cell, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
  · intro i _
    rw [integrable_indicator_iff (cell_meas h i)]
    exact integrableOn_const (by
      rw [Measure.restrict_apply (cell_meas h i)]
      exact ne_top_of_le_ne_top (by rw [vol_cell]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_left))

/-- Pairwise overlap set: `x ∈ cell i` and `t - x ∈ cell j`. -/
def pairSet (h t : ℝ) (i j : ℕ) : Set ℝ := cell h i ∩ {x | t - x ∈ cell h j}

lemma pairSet_meas (h t : ℝ) (i j : ℕ) : MeasurableSet (pairSet h t i j) :=
  (cell_meas h i).inter ((cell_meas h j).preimage (measurable_const.sub measurable_id))

lemma pairSet_shift (h t : ℝ) (i j : ℕ) :
    pairSet h t i j = (fun x => x + (-(i * h))) ⁻¹' pairSet h t 0 (i + j) := by
  ext x
  simp only [pairSet, cell, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma vol_pairSet (h t : ℝ) (i j : ℕ) :
    volume (pairSet h t i j) = volume (pairSet h t 0 (i + j)) := by
  rw [pairSet_shift, measure_preimage_add_right]

lemma sum_vol_pairSet {h : ℝ} (hh : 0 < h) (t : ℝ) (K : ℕ) :
    ∑ k ∈ range K, volume (pairSet h t 0 k) ≤ ENNReal.ofReal h := by
  rw [← measure_biUnion_finset]
  · calc volume (⋃ k ∈ range K, pairSet h t 0 k) ≤ volume (cell h 0) := by
          apply measure_mono
          intro x hx
          simp only [mem_iUnion] at hx
          obtain ⟨k, _, hk⟩ := hx
          exact hk.1
      _ = ENNReal.ofReal h := vol_cell h 0
  · intro k _ l _ hkl
    exact Disjoint.mono (fun x hx => hx.2) (fun x hx => hx.2)
      (Disjoint.preimage _ (cell_disj hh hkl))
  · intro k _; exact pairSet_meas h t 0 k

lemma integrand_eq (N : ℕ) (a : ℕ → ℕ) (h t x : ℝ) :
    ENNReal.ofReal (stepF N a h (t - x) * stepF N a h x)
      = ∑ i ∈ range N, ∑ j ∈ range N,
          ((a i * a j : ℕ) : ENNReal) * (pairSet h t i j).indicator 1 x := by
  unfold stepF
  rw [mul_comm, Finset.sum_mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hx : x ∈ cell h i <;> by_cases hy : t - x ∈ cell h j <;>
        simp [Set.indicator, pairSet, hx, hy, ENNReal.ofReal_mul]
    · intro j _
      apply mul_nonneg <;> apply Set.indicator_nonneg <;> intro _ _ <;> positivity
  · intro i _
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg <;> apply Set.indicator_nonneg <;> intro _ _ <;> positivity

lemma autoconv_le (N : ℕ) (a : ℕ → ℕ) {h : ℝ} (hh : 0 < h) (M : ℕ)
    (hM : ∀ m < 2 * N, conv N a m ≤ M) (t : ℝ) :
    ∫ x, stepF N a h (t - x) * stepF N a h x ≤ h * M := by
  have hmeas : Measurable fun x => stepF N a h (t - x) * stepF N a h x :=
    ((stepF_meas N a h).comp (measurable_const.sub measurable_id)).mul (stepF_meas N a h)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => mul_nonneg (stepF_nonneg N a h _) (stepF_nonneg N a h _))
    hmeas.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  simp_rw [integrand_eq]
  rw [lintegral_finsetSum (range N) (f := fun i x => ∑ j ∈ range N,
      ((a i * a j : ℕ) : ENNReal) * (pairSet h t i j).indicator 1 x)
    (fun i _ => Finset.measurable_sum _ (fun j _ =>
      (measurable_one.indicator (pairSet_meas h t i j)).const_mul _))]
  have hL : ∀ i ∈ range N, ∫⁻ x, ∑ j ∈ range N,
        ((a i * a j : ℕ) : ENNReal) * (pairSet h t i j).indicator 1 x
      = ∑ j ∈ range N, ((a i * a j : ℕ) : ENNReal) * volume (pairSet h t 0 (i + j)) := by
    intro i _
    rw [lintegral_finsetSum (range N) (f := fun j x =>
        ((a i * a j : ℕ) : ENNReal) * (pairSet h t i j).indicator 1 x)
      (fun j _ => (measurable_one.indicator (pairSet_meas h t i j)).const_mul _)]
    apply Finset.sum_congr rfl
    intro j _
    rw [lintegral_const_mul _ (measurable_one.indicator (pairSet_meas h t i j)),
      lintegral_indicator_one (pairSet_meas h t i j), vol_pairSet]
  rw [Finset.sum_congr rfl hL]
  set L : ℕ → ENNReal := fun k => volume (pairSet h t 0 k) with hLdef
  have hre : ∑ i ∈ range N, ∑ j ∈ range N, ((a i * a j : ℕ) : ENNReal) * L (i + j)
      = ∑ k ∈ range (2 * N), (conv N a k : ENNReal) * L k := by
    have h1 : ∀ i ∈ range N, ∀ j ∈ range N, ((a i * a j : ℕ) : ENNReal) * L (i + j)
        = ∑ k ∈ range (2 * N), if i + j = k then ((a i * a j : ℕ) : ENNReal) * L k else 0 := by
      intro i hi j hj
      rw [Finset.sum_ite_eq, if_pos (by simp at hi hj ⊢; omega)]
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => h1 i hi j hj))]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [conv, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp
  rw [hre]
  calc ∑ k ∈ range (2 * N), (conv N a k : ENNReal) * L k
      ≤ ∑ k ∈ range (2 * N), (M : ENNReal) * L k := by
        apply Finset.sum_le_sum
        intro k hk
        gcongr
        exact_mod_cast hM k (Finset.mem_range.mp hk)
    _ = (M : ENNReal) * ∑ k ∈ range (2 * N), L k := by rw [Finset.mul_sum]
    _ ≤ (M : ENNReal) * ENNReal.ofReal h := by
        gcongr; exact sum_vol_pairSet hh t _
    _ = ENNReal.ofReal (h * M) := by
        rw [ENNReal.ofReal_mul hh.le, ENNReal.ofReal_natCast, mul_comm]

/-- **Step-function upper bound.** -/
theorem C1a_le_of_steps (N : ℕ) (hN : 0 < N) (a : ℕ → ℕ) (M S0 : ℕ) (hS0 : 0 < S0)
    (hS : S0 ≤ ∑ i ∈ range N, a i) (hM : ∀ m < 2 * N, conv N a m ≤ M) :
    Constant1a.C1a ≤ (2 * N * M : ℝ) / (S0 : ℝ) ^ 2 := by
  set h : ℝ := 1 / (2 * N) with hdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := by positivity
  have hS0r : (0 : ℝ) < S0 := by exact_mod_cast hS0
  have hSr : (S0 : ℝ) ≤ ∑ i ∈ range N, (a i : ℝ) := by exact_mod_cast hS
  set S : ℝ := ∑ i ∈ range N, (a i : ℝ) with hSdef
  unfold Constant1a.C1a
  apply Real.sSup_le _ (by positivity)
  intro C hC
  have hsup : sSup {∫ x, stepF N a h (t - x) * stepF N a h x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
      ≤ h * M := by
    apply Real.sSup_le _ (by positivity)
    rintro _ ⟨t, _, rfl⟩
    exact autoconv_le N a hh M hM t
  have key := hC (stepF_nonneg N a h) (stepF_memLp N a h)
  rw [stepF_integral N hN a] at key
  have key2 : C * (h * S) ^ 2 ≤ h * M := le_trans key hsup
  rw [le_div_iff₀ (by positivity)]
  have hMr : (0 : ℝ) ≤ M := by positivity
  rcases le_or_gt C 0 with hC0 | hC0
  · have : C * (S0 : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 (by positivity)
    have : (0 : ℝ) ≤ 2 * N * M := by positivity
    linarith
  · have h2 : C * (S0 : ℝ) ^ 2 ≤ C * S ^ 2 := by
      gcongr
    have h3 : C * S ^ 2 * h ≤ M := by
      have : h * (C * S ^ 2 * h) ≤ h * M := by nlinarith
      exact le_of_mul_le_mul_left this hh
    have h4 : (2 * N : ℝ) * h = 1 := by rw [hdef]; field_simp
    have h5 : C * S ^ 2 ≤ 2 * N * M := by
      have : C * S ^ 2 = (C * S ^ 2 * h) * (2 * N) := by
        rw [mul_assoc (C * S ^ 2), mul_comm h, h4, mul_one]
      rw [this]
      have : (0 : ℝ) ≤ 2 * N := by positivity
      nlinarith
    linarith

end C1aUpper

namespace C1aLower
open MeasureTheory Set Real

lemma integral_mul_sq_le {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ)
    (hv : Integrable (fun x => v x ^ 2) μ)
    (huv : Integrable (fun x => u x * v x) μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  set A := ∫ x, u x ^ 2 ∂μ
  set B := ∫ x, u x * v x ∂μ
  set C := ∫ x, v x ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg (fun x => sq_nonneg (u x))
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * A - 2 * c * B + C := by
    intro c
    have h0 : 0 ≤ ∫ x, (c * u x - v x) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
    have h12 : Integrable (fun x => c ^ 2 * u x ^ 2 - 2 * c * (u x * v x)) μ :=
      (hu.const_mul (c ^ 2)).sub (huv.const_mul (2 * c))
    have hpt : (fun x => (c * u x - v x) ^ 2) =
        fun x => (c ^ 2 * u x ^ 2 - 2 * c * (u x * v x)) + v x ^ 2 := by
      ext x; ring
    rw [hpt, integral_add h12 hv, integral_sub (hu.const_mul _) (huv.const_mul _),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hAeq, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp
      linarith
    rw [hB0, ← hAeq]
    norm_num
  · have hq := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp
      ring
    rw [hsimp] at hq
    have hnonneg : 0 ≤ A * C - B ^ 2 := (div_nonneg_iff.mp hq).elim
      (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hApos))
    linarith

lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ)
    (hv : Integrable (fun x => v x ^ 2) μ)
    (huv : Integrable (fun x => u x * v x) μ) :
    ∫ x, u x * v x ∂μ ≤ Real.sqrt ((∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ)) :=
  Real.le_sqrt_of_sq_le (integral_mul_sq_le hu hv huv)

noncomputable def conv (h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, h (t - x) * h x

lemma conv_eq_zero_of_lt {h : ℝ → ℝ} (hh_supp : ∀ x, 1 / 4 < |x| → h x = 0)
    {t : ℝ} (ht : 1 / 2 < |t|) : conv h t = 0 := by
  unfold conv
  have hzero : (fun x => h (t - x) * h x) = 0 := by
    ext x
    by_cases hx : 1 / 4 < |x|
    · simp [hh_supp x hx]
    · have htx : 1 / 4 < |t - x| := by
        have htri : |t| ≤ |t - x| + |x| := by
          simpa [sub_add_cancel] using abs_add_le (t - x) x
        linarith
      simp [hh_supp (t - x) htx]
  rw [hzero]
  simp

lemma conv_integrable_mul {h : ℝ → ℝ} (hh_l2 : MemLp h 2) (t : ℝ) :
    Integrable (fun x => h (t - x) * h x) :=
  (hh_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hh_l2

lemma conv_le_sq {h : ℝ → ℝ} (hh_l2 : MemLp h 2) (t : ℝ) :
    conv h t ≤ ∫ x, h x ^ 2 := by
  unfold conv
  have h1 : Integrable (fun x => h (t - x) ^ 2) :=
    (hh_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_sq
  have h2 : Integrable (fun x => h x ^ 2) := hh_l2.integrable_sq
  have hcs := integral_mul_le_sqrt_mul_sqrt h1 h2 (conv_integrable_mul hh_l2 t)
  have heq : (∫ x, h (t - x) ^ 2) = ∫ x, h x ^ 2 :=
    integral_sub_left_eq_self (fun x => h x ^ 2) volume t
  rw [heq, ← sq, Real.sqrt_sq (integral_nonneg (fun x => sq_nonneg (h x)))] at hcs
  exact hcs

lemma C1a_set_bddAbove : BddAbove
    {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
      C * (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) ^ 2 ≤
        sSup {∫ x, f (t - x) * f x | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}} := by
  refine ⟨2, fun C hC => ?_⟩
  let f0 : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun _ => (1 : ℝ))
  have hf0_0 : 0 ≤ f0 := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hf0_int : Integrable f0 :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hf0_sq : (fun x => f0 x ^ 2) = f0 := by
    ext x
    by_cases hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
    · simp only [f0, Set.indicator_of_mem hx, one_pow]
    · simp only [f0, Set.indicator_of_notMem hx, zero_pow (by norm_num : 2 ≠ 0)]
  have hf0_l2 : MemLp f0 2 :=
    (memLp_two_iff_integrable_sq (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable).mpr
      (by rw [hf0_sq]; exact hf0_int)
  have hI : (∫ x in (-1 / 4 : ℝ)..(1 / 4), f0 x) = 1 / 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, Set.inter_self, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, mul_one]
    norm_num
  have hconv_le : ∀ t, (∫ x, f0 (t - x) * f0 x) ≤ 1 / 2 := by
    intro t
    calc (∫ x, f0 (t - x) * f0 x) ≤ ∫ x, f0 x ^ 2 := conv_le_sq hf0_l2 t
      _ = ∫ x, f0 x := by rw [hf0_sq]
      _ = 1 / 2 := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const,
            Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, mul_one]
          norm_num
  have hsup_le : sSup {∫ x, f0 (t - x) * f0 x | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} ≤ 1 / 2 := by
    have hne : {∫ x, f0 (t - x) * f0 x | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}.Nonempty :=
      ⟨∫ x, f0 (0 - x) * f0 x, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    apply csSup_le hne
    rintro y ⟨t, _, rfl⟩
    exact hconv_le t
  have hC0 := hC hf0_0 hf0_l2
  rw [hI] at hC0
  linarith

lemma C1a_ge_of_normalized_bound {C0 : ℝ} (_hC0_nonneg : 0 ≤ C0)
    (hbound : ∀ h : ℝ → ℝ, Measurable h → (∀ x, 0 ≤ h x) → (∀ x, 1 / 4 < |x| → h x = 0) →
      MemLp h 2 → Integrable h → (∫ x, h x = 1) →
      ∀ M_sup : ℝ, (∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), conv h t ≤ M_sup) → C0 ≤ M_sup) :
    C0 ≤ Constant1a.C1a := by
  unfold Constant1a.C1a
  apply le_csSup C1a_set_bddAbove
  intro f hf0 hfl2
  let S_f : Set ℝ := {∫ x, f (t - x) * f x | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
  have hSf_ne : S_f.Nonempty := ⟨∫ x, f (0 - x) * f x, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hSf_bdd : BddAbove S_f := by
    refine ⟨∫ x, f x ^ 2, ?_⟩
    rintro y ⟨t, _, rfl⟩
    exact conv_le_sq hfl2 t
  have hSf_nonneg : 0 ≤ sSup S_f := by
    have h0 : 0 ≤ ∫ x, f (0 - x) * f x := integral_nonneg (fun x => mul_nonneg (hf0 _) (hf0 _))
    exact h0.trans (le_csSup hSf_bdd ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩)
  set I := ∫ x in (-1 / 4 : ℝ)..(1 / 4), f x
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) (fun x _ => hf0 x)
  rcases eq_or_lt_of_le hI0 with hIeq | hIpos
  · rw [← hIeq, zero_pow (by norm_num), mul_zero]
    exact hSf_nonneg
  · let g0 := hfl2.aestronglyMeasurable.mk f
    let g : ℝ → ℝ := fun x => max 0 (g0 x)
    have hg_meas : Measurable g :=
      measurable_const.max hfl2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hfg : f =ᵐ[volume] g := by
      filter_upwards [hfl2.aestronglyMeasurable.ae_eq_mk] with x hx
      dsimp only [g, g0]
      rw [← hx]
      exact (max_eq_right (hf0 x)).symm
    have hgl2 : MemLp g 2 := hfl2.ae_eq hfg
    let h : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun x => (1 / I) * g x)
    have hh_meas : Measurable h := ((hg_meas.const_mul (1 / I)).indicator measurableSet_Icc)
    have hh0 : ∀ x, 0 ≤ h x := fun x =>
      Set.indicator_nonneg (fun _ _ => mul_nonneg (by positivity) (le_max_left _ _)) x
    have hh_supp : ∀ x, 1 / 4 < |x| → h x = 0 := by
      intro x hx
      have hn : x ∉ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
        simp only [Set.mem_Icc, not_and, not_le]
        intro _
        rcases le_or_gt 0 x with h1 | h1
        · rwa [abs_of_nonneg h1] at hx
        · rw [abs_of_neg h1] at hx; linarith
      exact Set.indicator_of_notMem hn _
    have hhg_le : ∀ x, h x ≤ (1 / I) * g x := fun x => by
      by_cases hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
      · exact (Set.indicator_of_mem hx _).le
      · rw [show h x = 0 from Set.indicator_of_notMem hx _]
        exact mul_nonneg (by positivity) (le_max_left _ _)
    have hh_l2 : MemLp h 2 :=
      (hgl2.const_mul (1 / I)).mono' hh_meas.aestronglyMeasurable (ae_of_all _ (fun x => by
        rw [Real.norm_of_nonneg (hh0 x)]
        exact hhg_le x))
    have hh_int : Integrable h := by
      let ind : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun _ => (1 : ℝ))
      have hind_int : Integrable ind :=
        (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
      have hind_add : Integrable (fun x => ind x + h x ^ 2) := hind_int.add hh_l2.integrable_sq
      refine hind_add.mono hh_meas.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (hh0 x)]
      have hsq0 : 0 ≤ h x ^ 2 := sq_nonneg _
      have hind0 : 0 ≤ ind x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
      rw [Real.norm_of_nonneg (add_nonneg hind0 hsq0)]
      by_cases hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
      · have hind_x : ind x = 1 := Set.indicator_of_mem hx _
        rw [hind_x]
        nlinarith [hh0 x]
      · have hx0 : h x = 0 := Set.indicator_of_notMem hx _
        rw [hx0]
        linarith
    have hh_one : ∫ x, h x = 1 := by
      have hg_eq_f : (∫ x in Set.Icc (-1 / 4 : ℝ) (1 / 4), g x) =
          ∫ x in Set.Icc (-1 / 4 : ℝ) (1 / 4), f x :=
        setIntegral_congr_ae measurableSet_Icc (by filter_upwards [hfg] with x hx _; exact hx.symm)
      have hg_int_Icc : (∫ x in Set.Icc (-1 / 4 : ℝ) (1 / 4), g x) = I := by
        rw [hg_eq_f, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      rw [integral_indicator measurableSet_Icc, integral_const_mul, hg_int_Icc]
      field_simp
    have hM_bdd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), conv h t ≤ sSup S_f / I ^ 2 := by
      intro t ht
      have hfg_sub : (fun x => f (t - x)) =ᵐ[volume] (fun x => g (t - x)) :=
        (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae_eq_comp hfg
      have hint_fg : (∫ x, g (t - x) * g x) = ∫ x, f (t - x) * f x :=
        integral_congr_ae (hfg_sub.mul hfg).symm
      have hpt_le : ∀ x, (I * h (t - x)) * (I * h x) ≤ g (t - x) * g x := by
        intro x
        have h1 : I * h (t - x) ≤ g (t - x) := by
          have := mul_le_mul_of_nonneg_left (hhg_le (t - x)) hI0
          rwa [← mul_assoc, mul_one_div_cancel hIpos.ne', one_mul] at this
        have h2 : I * h x ≤ g x := by
          have := mul_le_mul_of_nonneg_left (hhg_le x) hI0
          rwa [← mul_assoc, mul_one_div_cancel hIpos.ne', one_mul] at this
        exact mul_le_mul h1 h2 (mul_nonneg hI0 (hh0 x)) (le_max_left _ _)
      have hint_h : Integrable (fun x => (I * h (t - x)) * (I * h x)) := by
        have : (fun x => (I * h (t - x)) * (I * h x)) = fun x => I ^ 2 * (h (t - x) * h x) := by
          ext x; ring
        rw [this]
        exact (conv_integrable_mul hh_l2 t).const_mul _
      have hint_g : Integrable (fun x => g (t - x) * g x) := conv_integrable_mul hgl2 t
      have hconv_mul : I ^ 2 * conv h t ≤ sSup S_f := by
        calc I ^ 2 * conv h t
            = ∫ x, (I * h (t - x)) * (I * h x) := by
                unfold conv; rw [← integral_const_mul]; congr 1; ext x; ring
          _ ≤ ∫ x, g (t - x) * g x := integral_mono hint_h hint_g hpt_le
          _ = ∫ x, f (t - x) * f x := hint_fg
          _ ≤ sSup S_f := le_csSup hSf_bdd ⟨t, ht, rfl⟩
      exact (le_div_iff₀ (sq_pos_of_pos hIpos)).mpr (by linarith)
    have hC0_le := hbound h hh_meas hh0 hh_supp hh_l2 hh_int hh_one (sSup S_f / I ^ 2) hM_bdd
    exact (le_div_iff₀ (sq_pos_of_pos hIpos)).mp hC0_le

end C1aLower

namespace SidonSeries
open MeasureTheory Set Finset C1aLower

noncomputable def grid (z h : ℝ) (i p : ℕ) : ℝ := z + i * h + p * h

noncomputable def mass (f : ℝ → ℝ) (z h : ℝ) (k i : ℕ) : ℝ :=
  ∫ x in grid z h i 0..grid z h i k, f x

noncomputable def slice (f : ℝ → ℝ) (z h : ℝ) (i p : ℕ) : ℝ :=
  ∫ x in grid z h i p..grid z h i (p+1), f x

lemma grid_le {h : ℝ} (hh : 0 < h) (z : ℝ) (i p : ℕ) :
    grid z h i p ≤ grid z h i (p+1) := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  linarith

lemma grid_span {h : ℝ} (hh : 0 < h) (z : ℝ) (i k : ℕ) :
    grid z h i 0 ≤ grid z h i k := by
  simp only [grid, Nat.cast_zero, zero_mul, add_zero]
  exact le_add_of_nonneg_right (by positivity)

lemma slices {f : ℝ → ℝ} (hf : Integrable f) (z h : ℝ) (k i : ℕ) :
    ∑ p ∈ range k, slice f z h i p = mass f z h k i :=
  intervalIntegral.sum_integral_adjacent_intervals (a := grid z h i)
    (fun _ _ => hf.intervalIntegrable)

lemma sum_slices {f : ℝ → ℝ} (hf : Integrable f) (z h : ℝ) (N p : ℕ) :
    ∑ i ∈ range N, slice f z h i p =
      ∫ x in grid z h 0 p..grid z h N p, f x := by
  have e : ∀ i : ℕ, grid z h i (p+1) = grid z h (i+1) p := by
    intro i
    unfold grid
    push_cast
    ring
  simp only [slice, e]
  exact intervalIntegral.sum_integral_adjacent_intervals (a := fun i => grid z h i p)
    (fun _ _ => hf.intervalIntegrable)

lemma total {f : ℝ → ℝ} (hf : Integrable f) (hs : ∀ x, 1 / 4 < |x| → f x = 0)
    (ho : ∫ x, f x = 1) (z h : ℝ) (hh : 0 < h) (N k : ℕ)
    (hz : z + k*h = -1/4) (hN : z + N*h = 1/4) :
    ∑ i ∈ range N, mass f z h k i = (k : ℝ) := by
  simp_rw [← slices hf]
  rw [sum_comm]
  calc
    _ = ∑ _p ∈ range k, (1 : ℝ) := by
      refine sum_congr rfl fun p hp => ?_
      have hp' : (p : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hp).le
      have hl : grid z h 0 p ≤ -1/4 := by
        simp only [grid, Nat.cast_zero, zero_mul, add_zero]
        linarith [mul_le_mul_of_nonneg_right hp' hh.le]
      have hr : 1/4 ≤ grid z h N p := by
        unfold grid
        linarith [show 0 ≤ (p : ℝ)*h by positivity]
      rw [sum_slices hf, intervalIntegral.integral_of_le (by linarith),
        ← integral_Icc_eq_integral_Ioc, ← ho]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      apply hs
      by_contra! h
      obtain ⟨hl',hr'⟩ := abs_le.mp h
      exact hx ⟨by linarith, by linarith⟩
    _ = _ := by simp

lemma strip {f : ℝ → ℝ} (hm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (h2 : MemLp f 2) (M : ℝ) (hM : ∀ t, conv f t ≤ M)
    (a b : ℝ) (hab : a ≤ b) :
    Integrable (fun x => ∫ t in a..b, f (t-x) * f x) ∧
    (∫ x, ∫ t in a..b, f (t-x) * f x) ≤ (b-a)*M := by
  let F := fun (x t : ℝ) => f (t-x) * f x
  have hp : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioc a b))) := by
    have hm' : Measurable (Function.uncurry F) :=
      (hm.comp (measurable_snd.sub measurable_fst)).mul (hm.comp measurable_fst)
    apply (integrable_prod_iff' hm'.aestronglyMeasurable).2
    refine ⟨ae_of_all _ (fun t => conv_integrable_mul h2 t), ?_⟩
    have hi : IntegrableOn (conv f) (Ioc a b) := by
      have hm'' : Measurable (fun p : ℝ × ℝ => f (p.1-p.2) * f p.2) :=
        (hm.comp (measurable_fst.sub measurable_snd)).mul (hm.comp measurable_snd)
      have hmconv : Measurable (conv f) := hm''.stronglyMeasurable.integral_prod_right'.measurable
      apply (integrableOn_const (C := M) measure_Ioc_lt_top.ne).mono' hmconv.aestronglyMeasurable
      filter_upwards with t
      rw [Real.norm_of_nonneg (show 0 ≤ conv f t from
        integral_nonneg fun x => mul_nonneg (hf0 _) (hf0 _))]
      exact hM t
    have hn : ∀ t x, ‖f (t-x) * f x‖ = f (t-x) * f x :=
      fun t x => Real.norm_of_nonneg (mul_nonneg (hf0 _) (hf0 _))
    change Integrable (fun t => ∫ x, ‖f (t-x) * f x‖) (volume.restrict (Ioc a b))
    simp_rw [hn]
    exact hi
  simp only [intervalIntegral.integral_of_le hab]
  refine ⟨hp.integral_prod_left, ?_⟩
  rw [integral_integral_swap hp]
  calc
    _ ≤ ∫ _t in Ioc a b, M :=
      integral_mono hp.integral_prod_right (integrableOn_const measure_Ioc_lt_top.ne) hM
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]

lemma diagonal {f : ℝ → ℝ} (hm : Measurable f) (hf : Integrable f)
    (hf0 : ∀ x, 0 ≤ f x) (h2 : MemLp f 2) (M : ℝ) (hM : ∀ t, conv f t ≤ M)
    (z h : ℝ) (hh : 0 < h) (N k m p : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N,
      if i+j = m then slice f z h i p * mass f z h k j else 0) ≤ (k+1 : ℝ)*h*M := by
  let a := 2*z + m*h + p*h
  let b := a + (k+1 : ℝ)*h
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  let g := fun x => ∫ t in a..b, f (t-x) * f x
  obtain ⟨hgi,hgb⟩ := strip hm hf0 h2 M hM a b hab
  have hg : ∀ x, 0 ≤ g x := fun x =>
    intervalIntegral.integral_nonneg hab (fun _ _ => mul_nonneg (hf0 _) (hf0 _))
  calc
    _ ≤ ∑ i ∈ range N, slice g z h i p := by
      refine sum_le_sum fun i _ => ?_
      by_cases he : ∃ j ∈ range N, i+j = m
      · obtain ⟨j,hj,e⟩ := he
        rw [sum_eq_single_of_mem j hj (fun l _ hl => if_neg (by omega)), if_pos e]
        unfold slice
        rw [← intervalIntegral.integral_mul_const]
        apply intervalIntegral.integral_mono_on (grid_le hh z i p)
          ((hf.mul_const _).intervalIntegrable) hgi.intervalIntegrable
        intro x hx
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_right, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (hf0 x)
        apply intervalIntegral.integral_mono_interval _ (grid_span hh z j k) _
          (ae_of_all _ hf0) hf.intervalIntegrable
        · have hxl := hx.1
          simp only [a, grid, ← e, Nat.cast_zero, zero_mul, add_zero] at hxl ⊢
          push_cast
          linarith
        · have hxr := hx.2
          simp only [b, a, grid, ← e] at hxr ⊢
          push_cast at hxr ⊢
          linarith
      · rw [sum_eq_zero fun j hj => if_neg (fun e => he ⟨j,hj,e⟩)]
        exact intervalIntegral.integral_nonneg (grid_le hh z i p) (fun x _ => hg x)
    _ = ∫ x in grid z h 0 p..grid z h N p, g x := sum_slices hgi z h N p
    _ ≤ ∫ x, g x := by
      rw [intervalIntegral.integral_of_le]
      · exact setIntegral_le_integral hgi (ae_of_all _ hg)
      · simp only [grid, Nat.cast_zero, zero_mul, add_zero]
        exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
    _ ≤ (b-a)*M := hgb
    _ = _ := by dsimp [b]; ring

lemma smooth {f : ℝ → ℝ} (hm : Measurable f) (hf : Integrable f)
    (hf0 : ∀ x, 0 ≤ f x) (h2 : MemLp f 2) (M : ℝ) (hM : ∀ t, conv f t ≤ M)
    (z h : ℝ) (hh : 0 < h) (N k m : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N,
      if i+j = m then mass f z h k i * mass f z h k j else 0) ≤
        k * ((k+1 : ℝ)*h*M) := by
  calc
    _ = ∑ p ∈ range k, ∑ i ∈ range N, ∑ j ∈ range N,
        if i+j = m then slice f z h i p * mass f z h k j else 0 := by
      rw [sum_comm (s := range k)]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm (s := range k)]
      refine sum_congr rfl fun j _ => ?_
      by_cases e : i+j = m
      · simp only [if_pos e, ← sum_mul, slices hf]
      · simp [e]
    _ ≤ ∑ _p ∈ range k, (k+1 : ℝ)*h*M :=
      sum_le_sum fun p _ => diagonal hm hf hf0 h2 M hM z h hh N k m p
    _ = _ := by simp

def size (d : ℕ) := (d+1)*(d+2)

def extend {N : ℕ} (v : Fin N → Fin (N+1)) (i : ℕ) : ℕ :=
  if hi : i < N then (v ⟨i,hi⟩).val else 0

def peak (N : ℕ) (a : ℕ → ℕ) := (range (2*N)).sup (C1aUpper.conv N a)

def candidates (d : ℕ) : Finset ℕ :=
  (univ.filter fun v : Fin (size d) → Fin (size d + 1) =>
    d * size d ≤ ∑ i ∈ range (size d), extend v i).image
      (fun v => peak (size d) (extend v))

lemma candidate {d : ℕ} {a : ℕ → ℕ} (ha : ∀ i, a i ≤ size d)
    (hs : d * size d ≤ ∑ i ∈ range (size d), a i) :
    peak (size d) a ∈ candidates d := by
  let v : Fin (size d) → Fin (size d+1) := fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩
  have e : ∀ i ∈ range (size d), extend v i = a i := by
    intro i hi
    simp [extend, mem_range.mp hi, v]
  apply mem_image.mpr
  refine ⟨v, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · rwa [sum_congr rfl e]
  · have he : C1aUpper.conv (size d) (extend v) = C1aUpper.conv (size d) a := by
      ext m
      unfold C1aUpper.conv
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      rw [e i hi, e j hj]
    unfold peak
    rw [he]

lemma exists_candidate (d : ℕ) : (candidates d).Nonempty := by
  have hd : d ≤ size d := by unfold size; nlinarith
  exact ⟨_, candidate (a := fun _ => d) (fun _ => hd) (by simp [mul_comm])⟩

def best (d : ℕ) : ℕ := (candidates d).min' (exists_candidate d)

def approx (d : ℕ) : ℚ := 2 * (best d : ℚ) / ((size d : ℚ) * (d : ℚ)^2)

lemma upper (d : ℕ) (hd : 0 < d) : Constant1a.C1a ≤ (approx d : ℝ) := by
  have hb : best d ∈ candidates d := min'_mem _ _
  obtain ⟨v,hv,he⟩ := mem_image.mp hb
  have hn : 0 < size d := by unfold size; positivity
  have h := C1aUpper.C1a_le_of_steps (size d) hn (extend v) (best d) (d*size d)
    (by positivity) (mem_filter.mp hv).2 (fun m hm => by
      rw [← he]
      exact Finset.le_sup (f := C1aUpper.conv (size d) (extend v)) (mem_range.mpr hm))
  refine h.trans_eq ?_
  unfold approx
  push_cast
  field_simp

lemma rounded (d : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    (hs : ∑ i ∈ range (size d), w i = (d : ℝ)+1)
    (B : ℝ) (hc : ∀ m : ℕ, (∑ i ∈ range (size d), ∑ j ∈ range (size d),
      if i+j = m then w i * w j else 0) ≤ B) :
    (best d : ℝ) ≤ (size d : ℝ)^2 * B := by
  set N := size d
  let a := fun i => ⌊(N : ℝ) * w i⌋₊
  have hle : ∀ i, (a i : ℝ) ≤ N * w i := fun i =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw i))
  have ha : ∀ i, a i ≤ N := by
    intro i
    exact_mod_cast (hle i).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (hw' i))
  have hs' : d * N ≤ ∑ i ∈ range N, a i := by
    have h : ∑ i ∈ range N, (N : ℝ) * w i ≤ ∑ i ∈ range N, ((a i : ℝ)+1) :=
      sum_le_sum fun i _ => (Nat.lt_floor_add_one _).le
    rw [← mul_sum, hs, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
    have hh : (d : ℝ) * N ≤ ∑ i ∈ range N, (a i : ℝ) := by linarith
    exact_mod_cast hh
  have hb : best d ≤ peak N a := min'_le _ _ (candidate ha hs')
  obtain ⟨m,_,he⟩ := Finset.exists_mem_eq_sup (range (2*N))
    (nonempty_range_iff.mpr (by unfold N size; positivity)) (C1aUpper.conv N a)
  unfold peak at hb
  rw [he] at hb
  refine le_trans (Nat.cast_le.mpr hb) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc m) (sq_nonneg (N : ℝ)))
  unfold C1aUpper.conv
  push_cast
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with e
  · calc
      _ ≤ ((N : ℝ)*w i) * ((N : ℝ)*w j) :=
        mul_le_mul (hle i) (hle j) (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hw i))
      _ = _ := by ring
  · simp

lemma lower (d : ℕ) :
    2 * (best d : ℝ) / ((size d : ℝ) * (d+2 : ℝ)^2) ≤ Constant1a.C1a := by
  apply C1a_ge_of_normalized_bound (by positivity)
  intro f hm hf0 hs h2 hf ho M hM
  have hm0 : 0 ≤ M := (show 0 ≤ conv f 0 from
    integral_nonneg fun x => mul_nonneg (hf0 _) (hf0 _)).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  have hm' : ∀ t, conv f t ≤ M := by
    intro t
    by_cases ht : |t| ≤ 1/2
    · exact hM t (by simpa only [Set.mem_Icc, neg_div] using abs_le.mp ht)
    rw [conv_eq_zero_of_lt hs (lt_of_not_ge ht)]
    exact hm0
  let h : ℝ := 1 / (2 * (d+1 : ℝ)^2)
  let z : ℝ := -1/4 - (d+1 : ℝ)*h
  have hh : 0 < h := by unfold h; positivity
  have hz : z + ((d+1 : ℕ) : ℝ)*h = -1/4 := by unfold z; push_cast; ring
  have hn : z + (size d : ℝ)*h = 1/4 := by
    unfold z h size
    push_cast
    field_simp
    ring
  let w := mass f z h (d+1)
  have hw : ∀ i, 0 ≤ w i := fun i =>
    intervalIntegral.integral_nonneg (grid_span hh z i _) (fun _ _ => hf0 _)
  have hw' : ∀ i, w i ≤ 1 := by
    intro i
    unfold w mass
    rw [intervalIntegral.integral_of_le (grid_span hh z i _), ← ho]
    exact setIntegral_le_integral hf (ae_of_all _ hf0)
  have ht : ∑ i ∈ range (size d), w i = (d : ℝ)+1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using total hf hs ho z h hh _ _ hz hn
  have hb := rounded d w hw hw' ht _ (smooth hm hf hf0 h2 M hm' z h hh (size d) (d+1))
  have hn' : (0 : ℝ) < size d := by unfold size; positivity
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  unfold size h
  push_cast
  field_simp
  ring

/-- The truncation error has a geometric majorant at dyadic parameters. -/
lemma error_bound (d : ℕ) (hd : 0 < d) :
    (approx d : ℝ) - Constant1a.C1a ≤ 8 * Constant1a.C1a / d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have hn : (0 : ℝ) < size d := by unfold size; positivity
  have hl := lower d
  have hc : 0 ≤ Constant1a.C1a := le_trans (by positivity) hl
  rw [div_le_iff₀ (by positivity)] at hl
  unfold approx
  push_cast
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  refine hl.trans ?_
  calc
    _ ≤ Constant1a.C1a * ((size d : ℝ) * ((d : ℝ)^2 + 8*d)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hn.le) hc
    _ = _ := by field_simp; ring

def term (n : ℕ) : ℚ := approx (2^n)

lemma summable_errors : Summable (fun n => (term n : ℝ) - Constant1a.C1a) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_left (8 * Constant1a.C1a)
  refine Summable.of_nonneg_of_le (fun n => sub_nonneg.mpr (upper (2^n) (by positivity)))
    (fun n => ?_) hs
  change (term n : ℝ) - Constant1a.C1a ≤ 8 * Constant1a.C1a * ((1 : ℝ)/2)^n
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  simpa only [term, Nat.cast_pow, Nat.cast_ofNat] using error_bound (2^n) (by positivity)

end SidonSeries

/-- A series of rationals given entirely by finite integer arithmetic. -/
noncomputable def OMA.answer : ℝ :=
  (SidonSeries.term 0 : ℝ) + ∑' n : ℕ,
    ((SidonSeries.term (n+1) : ℝ) - (SidonSeries.term n : ℝ))

theorem OMA.solution : Constant1a.c1a_eq.answer = OMA.answer → type_of% @Constant1a.c1a_eq := by
  intro h
  rw [h]
  let e := fun n => (SidonSeries.term n : ℝ) - Constant1a.C1a
  have hs : Summable e := SidonSeries.summable_errors
  have ht : Summable (fun n => e (n+1)) := (summable_nat_add_iff 1).mpr hs
  have he : ∀ n : ℕ, (SidonSeries.term (n+1) : ℝ) - (SidonSeries.term n : ℝ) =
      e (n+1) - e n := fun n => by dsimp [e]; ring
  unfold OMA.answer
  simp_rw [he]
  rw [ht.tsum_sub hs, hs.tsum_eq_zero_add]
  change Constant1a.C1a = (SidonSeries.term 0 : ℝ) +
    ((∑' n, e (n+1)) - (((SidonSeries.term 0 : ℝ) - Constant1a.C1a) + ∑' n, e (n+1)))
  ring
