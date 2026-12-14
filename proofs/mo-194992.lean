import OMAStatements.S_mo_194992
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BigOperators

namespace OMA.P_mo_194992

/-! ### Section 1: Product space of i.i.d. standard Gaussians -/

abbrev ΩW : Type := ℕ → ℝ

noncomputable def μW : Measure ΩW :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

instance instIsProbabilityMeasure_μW : IsProbabilityMeasure μW := by
  unfold μW
  infer_instance

def Z (n : ℕ) (ω : ΩW) : ℝ := ω n

lemma measurable_Z (n : ℕ) : Measurable (Z n) :=
  measurable_pi_apply n

lemma map_Z_μW (n : ℕ) : μW.map (Z n) = gaussianReal 0 1 := by
  unfold μW Z
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) n).map_eq

lemma iIndepFun_Z : iIndepFun Z μW := by
  unfold μW Z
  exact iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
    (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

lemma memLp_Z_four (n : ℕ) : MemLp (Z n) 4 μW := by
  have h : MemLp (id : ℝ → ℝ) 4 (μW.map (Z n)) := by
    rw [map_Z_μW]
    exact memLp_id_gaussianReal (4 : ℝ≥0)
  exact (memLp_map_measure_iff h.aestronglyMeasurable (measurable_Z n).aemeasurable).mp h

noncomputable def C4 : ℝ := ∫ x : ℝ, |x| ^ (4 : ℕ) ∂(gaussianReal 0 1)

lemma lintegral_abs_Z_pow_four (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|Z n ω| ^ (4 : ℕ)) ∂μW = ENNReal.ofReal C4 := by
  have h1 : Integrable (fun ω => |Z n ω| ^ (4 : ℕ)) μW := by
    simpa [Real.norm_eq_abs] using (memLp_Z_four n).integrable_norm_pow (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => by positivity)]
  congr 1
  have hm : ∫ x : ℝ, |x| ^ (4 : ℕ) ∂(μW.map (Z n)) = ∫ ω, |Z n ω| ^ (4 : ℕ) ∂μW :=
    integral_map (measurable_Z n).aemeasurable (by fun_prop)
  rw [← hm, map_Z_μW]
  rfl

lemma measure_abs_Z_ge_le (n : ℕ) {r : ℝ} (hr : 0 < r) :
    μW {ω | r ≤ |Z n ω|} ≤ ENNReal.ofReal (C4 / r ^ (4 : ℕ)) := by
  have hr4 : 0 < r ^ (4 : ℕ) := by positivity
  have hsub : {ω | r ≤ |Z n ω|} ⊆
      {ω | ENNReal.ofReal (r ^ (4 : ℕ)) ≤ ENNReal.ofReal (|Z n ω| ^ (4 : ℕ))} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hω 4)
  have hmeas : Measurable (fun ω => ENNReal.ofReal (|Z n ω| ^ (4 : ℕ))) :=
    ENNReal.measurable_ofReal.comp ((measurable_Z n).abs.pow_const 4)
  calc μW {ω | r ≤ |Z n ω|}
      ≤ μW {ω | ENNReal.ofReal (r ^ (4 : ℕ)) ≤ ENNReal.ofReal (|Z n ω| ^ (4 : ℕ))} :=
        measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (|Z n ω| ^ (4 : ℕ)) ∂μW) / ENNReal.ofReal (r ^ (4 : ℕ)) := by
        refine meas_ge_le_lintegral_div hmeas.aemeasurable ?_ ENNReal.ofReal_ne_top
        exact (ENNReal.ofReal_pos.mpr hr4).ne'
    _ = ENNReal.ofReal C4 / ENNReal.ofReal (r ^ (4 : ℕ)) := by
        rw [lintegral_abs_Z_pow_four]
    _ = ENNReal.ofReal (C4 / r ^ (4 : ℕ)) := by
        rw [← ENNReal.ofReal_div_of_pos hr4]

/-! ### Section 2: Dyadic averages, Schauder tent functions, and Parseval identity -/

/-- Average of `1_{[0, s]}` on the dyadic interval `[k / 2^n, (k + 1) / 2^n]`. -/
noncomputable def dyadicAvg (n k : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ n * (min s (((k : ℝ) + 1) / (2 : ℝ) ^ n) - min s ((k : ℝ) / (2 : ℝ) ^ n))

/-- The `(n, k)`-th Schauder tent function on `[0, 1]`. -/
noncomputable def schauder (n k : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (-((n : ℝ) / 2) - 1) * (dyadicAvg (n + 1) (2 * k) s - dyadicAvg (n + 1) (2 * k + 1) s)

lemma dyadicAvg_zero (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : dyadicAvg 0 0 s = s := by
  unfold dyadicAvg
  simp [min_eq_left hs1, min_eq_right hs0]

lemma dyadicAvg_split (n k : ℕ) (s : ℝ) :
    dyadicAvg n k s = (dyadicAvg (n + 1) (2 * k) s + dyadicAvg (n + 1) (2 * k + 1) s) / 2 := by
  unfold dyadicAvg
  have hmid : (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) =
      ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by push_cast; ring
  have hleft : ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / (2 : ℝ) ^ n := by
    push_cast; rw [pow_succ]; field_simp
  have hright : (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) = ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
    push_cast; rw [pow_succ]; field_simp; ring
  rw [hleft, hright, ← hmid, pow_succ]
  ring

lemma dyadicAvg_nonneg (n k : ℕ) (s : ℝ) : 0 ≤ dyadicAvg n k s := by
  unfold dyadicAvg
  apply mul_nonneg (by positivity)
  have hle : (k : ℝ) / (2 : ℝ) ^ n ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
    apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith [min_le_min_left s hle]

lemma dyadicAvg_le_one (n k : ℕ) (s : ℝ) : dyadicAvg n k s ≤ 1 := by
  unfold dyadicAvg
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiff : min s (((k : ℝ) + 1) / (2 : ℝ) ^ n) - min s ((k : ℝ) / (2 : ℝ) ^ n) ≤
      1 / (2 : ℝ) ^ n := by
    rcases le_total s ((k : ℝ) / (2 : ℝ) ^ n) with h1 | h1
    · have h2' : s ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n :=
        h1.trans (div_le_div_of_nonneg_right (by linarith) h2.le)
      rw [min_eq_left h2', min_eq_left h1, sub_self]
      positivity
    · rw [min_eq_right h1]
      have : min s (((k : ℝ) + 1) / (2 : ℝ) ^ n) ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n := min_le_right _ _
      linarith [show (((k : ℝ) + 1) / (2 : ℝ) ^ n) - (k : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n by ring]
  calc (2 : ℝ) ^ n * (min s (((k : ℝ) + 1) / (2 : ℝ) ^ n) - min s ((k : ℝ) / (2 : ℝ) ^ n))
      ≤ (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hdiff h2.le
    _ = 1 := by field_simp

lemma dyadicAvg_eq_one_of_le (n k : ℕ) {s : ℝ} (h : ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ s) :
    dyadicAvg n k s = 1 := by
  unfold dyadicAvg
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : (k : ℝ) / (2 : ℝ) ^ n ≤ s :=
    (div_le_div_of_nonneg_right (by linarith) h2.le).trans h
  rw [min_eq_right h, min_eq_right h1]
  field_simp
  ring

lemma dyadicAvg_eq_zero_of_le (n k : ℕ) {s : ℝ} (h : s ≤ (k : ℝ) / (2 : ℝ) ^ n) :
    dyadicAvg n k s = 0 := by
  unfold dyadicAvg
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : s ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n :=
    h.trans (div_le_div_of_nonneg_right (by linarith) h2.le)
  rw [min_eq_left h1, min_eq_left h, sub_self, mul_zero]

lemma schauder_continuous (n k : ℕ) : Continuous (schauder n k) := by
  unfold schauder dyadicAvg
  fun_prop

lemma schauder_nonneg (n k : ℕ) (s : ℝ) : 0 ≤ schauder n k s := by
  unfold schauder
  apply mul_nonneg (by positivity)
  have h1 : dyadicAvg (n + 1) (2 * k + 1) s ≤ dyadicAvg (n + 1) (2 * k) s := by
    rcases le_total s (((2 * k : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (n + 1)) with h | h
    · have h' : s ≤ ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
        simpa [Nat.cast_add, Nat.cast_mul] using h
      rw [dyadicAvg_eq_zero_of_le (n + 1) (2 * k + 1) h']
      exact dyadicAvg_nonneg _ _ _
    · rw [dyadicAvg_eq_one_of_le (n + 1) (2 * k) (by simpa [Nat.cast_add, Nat.cast_mul] using h)]
      exact dyadicAvg_le_one _ _ _
  linarith

lemma schauder_le (n k : ℕ) (s : ℝ) : schauder n k s ≤ (2 : ℝ) ^ (-((n : ℝ) / 2) - 1) := by
  unfold schauder
  have hdiff : dyadicAvg (n + 1) (2 * k) s - dyadicAvg (n + 1) (2 * k + 1) s ≤ 1 := by
    linarith [dyadicAvg_le_one (n + 1) (2 * k) s, dyadicAvg_nonneg (n + 1) (2 * k + 1) s]
  calc (2 : ℝ) ^ (-((n : ℝ) / 2) - 1) *
        (dyadicAvg (n + 1) (2 * k) s - dyadicAvg (n + 1) (2 * k + 1) s)
      ≤ (2 : ℝ) ^ (-((n : ℝ) / 2) - 1) * 1 :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = (2 : ℝ) ^ (-((n : ℝ) / 2) - 1) := mul_one _

lemma schauder_eq_zero_of_le_left (n k : ℕ) {s : ℝ} (h : s ≤ (k : ℝ) / (2 : ℝ) ^ n) :
    schauder n k s = 0 := by
  unfold schauder
  have h1 : s ≤ ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    push_cast; rw [pow_succ]
    linarith [show ((2 : ℝ) * k) / ((2 : ℝ) ^ n * 2) = (k : ℝ) / (2 : ℝ) ^ n by field_simp]
  have h2 : s ≤ ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) :=
    h1.trans (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity))
  rw [dyadicAvg_eq_zero_of_le (n + 1) (2 * k) h1,
      dyadicAvg_eq_zero_of_le (n + 1) (2 * k + 1) h2, sub_self, mul_zero]

lemma schauder_eq_zero_of_ge_right (n k : ℕ) {s : ℝ} (h : ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ s) :
    schauder n k s = 0 := by
  unfold schauder
  have h2 : (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) ≤ s := by
    push_cast; rw [pow_succ]
    have : (2 * (k : ℝ) + 1 + 1) / ((2 : ℝ) ^ n * 2) = ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
      field_simp; ring
    linarith
  have h1 : (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) ≤ s :=
    (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)).trans h2
  rw [dyadicAvg_eq_one_of_le (n + 1) (2 * k) h1,
      dyadicAvg_eq_one_of_le (n + 1) (2 * k + 1) h2, sub_self, mul_zero]

/-- At most one `k < 2^n` has `schauder n k s ≠ 0`. -/
lemma schauder_disjoint (n k₁ k₂ : ℕ) (hne : k₁ ≠ k₂) (s : ℝ) :
    schauder n k₁ s = 0 ∨ schauder n k₂ s = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : ((k₁ : ℝ) + 1) / (2 : ℝ) ^ n ≤ (k₂ : ℝ) / (2 : ℝ) ^ n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt hlt
    rcases le_total s (((k₁ : ℝ) + 1) / (2 : ℝ) ^ n) with hs | hs
    · exact Or.inr (schauder_eq_zero_of_le_left n k₂ (hs.trans hstep))
    · exact Or.inl (schauder_eq_zero_of_ge_right n k₁ hs)
  · have hstep : ((k₂ : ℝ) + 1) / (2 : ℝ) ^ n ≤ (k₁ : ℝ) / (2 : ℝ) ^ n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt hgt
    rcases le_total s (((k₂ : ℝ) + 1) / (2 : ℝ) ^ n) with hs | hs
    · exact Or.inl (schauder_eq_zero_of_le_left n k₁ (hs.trans hstep))
    · exact Or.inr (schauder_eq_zero_of_ge_right n k₂ hs)

lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Level-`N` covariance kernel of the Lévy-Ciesielski partial sum. -/
noncomputable def kernelN (N : ℕ) (s t : ℝ) : ℝ :=
  s * t + ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), schauder n k s * schauder n k t

/-- Exact dyadic Parseval identity for `kernelN`. -/
lemma kernelN_eq_dyadicAvg (N : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    kernelN N s t =
      ((2 : ℝ) ^ N)⁻¹ * ∑ k ∈ Finset.range (2 ^ N), dyadicAvg N k s * dyadicAvg N k t := by
  induction N with
  | zero =>
    simp [kernelN, dyadicAvg_zero s hs0 hs1, dyadicAvg_zero t ht0 ht1]
  | succ N ih =>
    have hstep : kernelN (N + 1) s t =
        kernelN N s t + ∑ k ∈ Finset.range (2 ^ N), schauder N k s * schauder N k t := by
      unfold kernelN
      rw [Finset.sum_range_succ]
      ring
    rw [hstep, ih]
    have hsplit : ∑ j ∈ Finset.range (2 ^ (N + 1)), dyadicAvg (N + 1) j s * dyadicAvg (N + 1) j t =
        ∑ k ∈ Finset.range (2 ^ N),
          (dyadicAvg (N + 1) (2 * k) s * dyadicAvg (N + 1) (2 * k) t +
           dyadicAvg (N + 1) (2 * k + 1) s * dyadicAvg (N + 1) (2 * k + 1) t) := by
      have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by ring
      rw [hpow, sum_range_two_mul]
    rw [hsplit]
    have hterm : ∀ k : ℕ,
        ((2 : ℝ) ^ N)⁻¹ * (dyadicAvg N k s * dyadicAvg N k t) + schauder N k s * schauder N k t =
        ((2 : ℝ) ^ (N + 1))⁻¹ *
          (dyadicAvg (N + 1) (2 * k) s * dyadicAvg (N + 1) (2 * k) t +
           dyadicAvg (N + 1) (2 * k + 1) s * dyadicAvg (N + 1) (2 * k + 1) t) := by
      intro k
      rw [dyadicAvg_split N k s, dyadicAvg_split N k t]
      unfold schauder
      have hrpow : (2 : ℝ) ^ (-((N : ℝ) / 2) - 1) * (2 : ℝ) ^ (-((N : ℝ) / 2) - 1) =
          ((2 : ℝ) ^ N)⁻¹ / 4 := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
        have hexp : -((N : ℝ) / 2) - 1 + (-((N : ℝ) / 2) - 1) = -((N : ℝ) + 2) := by ring
        rw [hexp, Real.rpow_neg (by positivity), Real.rpow_add (by positivity),
            Real.rpow_natCast, Real.rpow_two]
        ring
      have hpow : ((2 : ℝ) ^ (N + 1))⁻¹ = ((2 : ℝ) ^ N)⁻¹ / 2 := by
        rw [pow_succ]; field_simp
      rw [hpow]
      set a1 := dyadicAvg (N + 1) (2 * k) s
      set b1 := dyadicAvg (N + 1) (2 * k + 1) s
      set a2 := dyadicAvg (N + 1) (2 * k) t
      set b2 := dyadicAvg (N + 1) (2 * k + 1) t
      calc ((2 : ℝ) ^ N)⁻¹ * ((a1 + b1) / 2 * ((a2 + b2) / 2)) +
            (2 : ℝ) ^ (-((N : ℝ) / 2) - 1) * (a1 - b1) *
              ((2 : ℝ) ^ (-((N : ℝ) / 2) - 1) * (a2 - b2))
          = ((2 : ℝ) ^ N)⁻¹ * ((a1 + b1) / 2 * ((a2 + b2) / 2)) +
            ((2 : ℝ) ^ (-((N : ℝ) / 2) - 1) * (2 : ℝ) ^ (-((N : ℝ) / 2) - 1)) *
              ((a1 - b1) * (a2 - b2)) := by ring
        _ = ((2 : ℝ) ^ N)⁻¹ * ((a1 + b1) / 2 * ((a2 + b2) / 2)) +
            (((2 : ℝ) ^ N)⁻¹ / 4) * ((a1 - b1) * (a2 - b2)) := by rw [hrpow]
        _ = ((2 : ℝ) ^ N)⁻¹ / 2 * (a1 * a2 + b1 * b2) := by ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => hterm k)

/-- `kernelN N s t` converges to `min s t` as `N → ∞` for `s, t ∈ [0, 1]`. -/
lemma abs_kernelN_sub_min_le (N : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |kernelN N s t - min s t| ≤ ((2 : ℝ) ^ N)⁻¹ := by
  rw [kernelN_eq_dyadicAvg N hs0 hs1 ht0 ht1]
  have hsum_min : min s t =
      ((2 : ℝ) ^ N)⁻¹ * ∑ k ∈ Finset.range (2 ^ N), dyadicAvg N k (min s t) := by
    unfold dyadicAvg
    have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
    rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    have htel := Finset.sum_range_sub (fun k : ℕ => min (min s t) ((k : ℝ) / (2 : ℝ) ^ N)) (2 ^ N)
    have hcast : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) = ((k : ℝ) + 1) / (2 : ℝ) ^ N := by
      intro k; push_cast; rfl
    simp_rw [hcast] at htel
    rw [htel]
    have hmin0 : 0 ≤ min s t := le_min hs0 ht0
    have hmin1 : min s t ≤ 1 := (min_le_left s t).trans hs1
    simp [min_eq_left hmin1, min_eq_right hmin0]
  rw [hsum_min, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  let m := min s t
  have hm0 : 0 ≤ m := le_min hs0 ht0
  let k₀ : ℕ := Nat.floor (m * (2 : ℝ) ^ N)
  have hzero : ∀ k ∈ Finset.range (2 ^ N), k ≠ k₀ →
      dyadicAvg N k s * dyadicAvg N k t - dyadicAvg N k m = 0 := by
    intro k _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((k : ℝ) + 1) / (2 : ℝ) ^ N ≤ m := by
        rw [div_le_iff₀ (by positivity)]
        have hk1 : (k + 1 : ℕ) ≤ k₀ := Nat.succ_le_of_lt hlt
        have hk1' : ((k : ℝ) + 1) ≤ (k₀ : ℝ) := by exact_mod_cast hk1
        exact hk1'.trans (Nat.floor_le (mul_nonneg hm0 (by positivity)))
      rw [dyadicAvg_eq_one_of_le N k (hle.trans (min_le_left s t)),
          dyadicAvg_eq_one_of_le N k (hle.trans (min_le_right s t)),
          dyadicAvg_eq_one_of_le N k hle]
      ring
    · have hge : m ≤ (k : ℝ) / (2 : ℝ) ^ N := by
        rw [le_div_iff₀ (by positivity)]
        have hk1 : k₀ + 1 ≤ k := Nat.succ_le_of_lt hgt
        have hk1' : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk1
        exact (Nat.lt_floor_add_one (m * (2 : ℝ) ^ N)).le.trans hk1'
      rw [dyadicAvg_eq_zero_of_le N k hge]
      rcases le_total s t with hst | hts
      · have hs : s ≤ (k : ℝ) / (2 : ℝ) ^ N := by rwa [show m = s from min_eq_left hst] at hge
        rw [dyadicAvg_eq_zero_of_le N k hs]; ring
      · have ht : t ≤ (k : ℝ) / (2 : ℝ) ^ N := by rwa [show m = t from min_eq_right hts] at hge
        rw [dyadicAvg_eq_zero_of_le N k ht]; ring
  have hbound :
      |∑ k ∈ Finset.range (2 ^ N), (dyadicAvg N k s * dyadicAvg N k t - dyadicAvg N k m)| ≤ 1 := by
    by_cases hk₀ : k₀ ∈ Finset.range (2 ^ N)
    · rw [Finset.sum_eq_single k₀ hzero (fun h => absurd hk₀ h)]
      rw [abs_le]
      constructor
      · have h1 : 0 ≤ dyadicAvg N k₀ s * dyadicAvg N k₀ t :=
          mul_nonneg (dyadicAvg_nonneg _ _ _) (dyadicAvg_nonneg _ _ _)
        linarith [dyadicAvg_le_one N k₀ m]
      · have h1 : dyadicAvg N k₀ s * dyadicAvg N k₀ t ≤ 1 :=
          mul_le_one₀ (dyadicAvg_le_one _ _ _) (dyadicAvg_nonneg _ _ _) (dyadicAvg_le_one _ _ _)
        linarith [dyadicAvg_nonneg N k₀ m]
    · rw [Finset.sum_eq_zero (fun k hk => hzero k hk (fun heq => hk₀ (heq ▸ hk)))]
      simp
  calc ((2 : ℝ) ^ N)⁻¹ *
        |∑ k ∈ Finset.range (2 ^ N), (dyadicAvg N k s * dyadicAvg N k t - dyadicAvg N k m)|
      ≤ ((2 : ℝ) ^ N)⁻¹ * 1 := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((2 : ℝ) ^ N)⁻¹ := mul_one _

/-! ### Section 3: Lévy-Ciesielski Brownian motion stopped at `t = 1` -/

noncomputable def blockN (n : ℕ) (t : ℝ) (ω : ΩW) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), Z (2 ^ n + k) ω * schauder n k t

noncomputable def partialW (N : ℕ) (t : ℝ≥0) (ω : ΩW) : ℝ :=
  Z 0 ω * min (t : ℝ) 1 + ∑ n ∈ Finset.range N, blockN n (min (t : ℝ) 1) ω

def goodSet : Set ΩW :=
  {ω | ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k < 2 ^ n, |Z (2 ^ n + k) ω| ≤ (2 : ℝ) ^ ((n : ℝ) / 3)}

lemma measurableSet_goodSet : MeasurableSet goodSet := by
  have heq : goodSet = ⋃ N₀ : ℕ, ⋂ n ≥ N₀, ⋂ k < 2 ^ n,
      {ω : ΩW | |Z (2 ^ n + k) ω| ≤ (2 : ℝ) ^ ((n : ℝ) / 3)} := by
    ext ω; simp [goodSet]
  rw [heq]
  refine MeasurableSet.iUnion fun N₀ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (measurable_Z (2 ^ n + k)).abs measurable_const

lemma measure_goodSet_compl : μW goodSetᶜ = 0 := by
  let bad : ℕ → Set ΩW := fun n =>
    ⋃ k ∈ Finset.range (2 ^ n), {ω | (2 : ℝ) ^ ((n : ℝ) / 3) ≤ |Z (2 ^ n + k) ω|}
  have hsub : goodSetᶜ ⊆ limsup bad atTop := by
    intro ω hω
    rw [Set.mem_compl_iff, goodSet, Set.mem_ofPred_eq] at hω
    push Not at hω
    rw [limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      bad, Finset.mem_range, Set.mem_ofPred_eq]
    intro N₀
    obtain ⟨n, hn, k, hk, hgt⟩ := hω N₀
    exact ⟨n, hn, k, hk, hgt.le⟩
  refine measure_mono_null hsub (measure_limsup_atTop_eq_zero ?_)
  have hterm : ∀ n : ℕ, μW (bad n) ≤
      ENNReal.ofReal (|C4|) * (ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 3 : ℝ)))) ^ n := by
    intro n
    have hle1 : μW (bad n) ≤ ∑ k ∈ Finset.range (2 ^ n),
        μW {ω | (2 : ℝ) ^ ((n : ℝ) / 3) ≤ |Z (2 ^ n + k) ω|} :=
      measure_biUnion_finset_le _ _
    have hle2 : ∀ k ∈ Finset.range (2 ^ n),
        μW {ω | (2 : ℝ) ^ ((n : ℝ) / 3) ≤ |Z (2 ^ n + k) ω|} ≤
        ENNReal.ofReal (|C4| / ((2 : ℝ) ^ ((n : ℝ) / 3)) ^ (4 : ℕ)) := by
      intro k _
      refine (measure_abs_Z_ge_le (2 ^ n + k) (by positivity)).trans ?_
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_abs_self C4) (by positivity))
    calc μW (bad n)
        ≤ ∑ _k ∈ Finset.range (2 ^ n),
            ENNReal.ofReal (|C4| / ((2 : ℝ) ^ ((n : ℝ) / 3)) ^ (4 : ℕ)) :=
          hle1.trans (Finset.sum_le_sum hle2)
      _ = ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (|C4| / ((2 : ℝ) ^ ((n : ℝ) / 3)) ^ (4 : ℕ)) := by
          simp
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * (|C4| / ((2 : ℝ) ^ ((n : ℝ) / 3)) ^ (4 : ℕ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          simp
      _ = ENNReal.ofReal (|C4| * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ n) := by
          congr 1
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 3)) 4,
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 3 : ℝ))) n,
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast (2 : ℝ) n]
          have hdiv : (2 : ℝ) ^ (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 3 * (4 : ℕ)) =
              (2 : ℝ) ^ (-(1 / 3 : ℝ) * (n : ℝ)) := by
            rw [← Real.rpow_sub (by positivity : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          rw [mul_div_assoc', mul_comm ((2 : ℝ) ^ (n : ℝ)) |C4|, mul_div_assoc, hdiv]
      _ = ENNReal.ofReal |C4| * (ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 3 : ℝ)))) ^ n := by
          rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow (by positivity)]
  have hlt1 : ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 3 : ℝ))) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hsum : ∑' n : ℕ, ENNReal.ofReal |C4| * (ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 3 : ℝ)))) ^ n ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt1).ne')
  exact ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hterm)

lemma abs_blockN_le (n : ℕ) (t : ℝ) (ω : ΩW) {M : ℝ} (hM : 0 ≤ M)
    (hZ : ∀ k < 2 ^ n, |Z (2 ^ n + k) ω| ≤ M) :
    |blockN n t ω| ≤ M * (2 : ℝ) ^ (-((n : ℝ) / 2) - 1) := by
  unfold blockN
  by_cases hex : ∃ k ∈ Finset.range (2 ^ n), schauder n k t ≠ 0
  · obtain ⟨k₀, hk₀, hne⟩ := hex
    have hzero : ∀ k ∈ Finset.range (2 ^ n), k ≠ k₀ → Z (2 ^ n + k) ω * schauder n k t = 0 := by
      intro k _ hk
      rcases schauder_disjoint n k k₀ hk t with h1 | h2
      · rw [h1, mul_zero]
      · exact absurd h2 hne
    rw [Finset.sum_eq_single k₀ hzero (fun h => absurd hk₀ h), abs_mul,
        abs_of_nonneg (schauder_nonneg n k₀ t)]
    exact mul_le_mul (hZ k₀ (Finset.mem_range.mp hk₀)) (schauder_le n k₀ t)
      (schauder_nonneg n k₀ t) hM
  · push Not at hex
    rw [Finset.sum_eq_zero (fun k hk => by rw [hex k hk, mul_zero]), abs_zero]
    positivity

lemma summable_rpow_neg_sixth : Summable (fun n : ℕ => (2 : ℝ) ^ (-((n : ℝ) / 6) - 1)) := by
  have hrew : (fun n : ℕ => (2 : ℝ) ^ (-((n : ℝ) / 6) - 1)) =
      fun n => (2 : ℝ)⁻¹ * ((2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ n := by
    ext n
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 6 : ℝ))) n,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
        show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hrew]
  refine Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) ?_)
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- The Lévy-Ciesielski Brownian motion stopped at `t = 1`. -/
noncomputable def W (t : ℝ≥0) (ω : ΩW) : ℝ :=
  open Classical in
  if ω ∈ goodSet then Z 0 ω * min (t : ℝ) 1 + ∑' n : ℕ, blockN n (min (t : ℝ) 1) ω else 0

lemma continuous_W (ω : ΩW) : Continuous (fun t : ℝ≥0 => W t ω) := by
  classical
  unfold W
  split_ifs with hω
  · obtain ⟨N₀, hN₀⟩ := hω
    apply Continuous.add (by fun_prop)
    let M : ℕ → ℝ := fun n =>
      if n < N₀ then (∑ k ∈ Finset.range (2 ^ n), |Z (2 ^ n + k) ω|) * (2 : ℝ) ^ (-((n : ℝ) / 2) - 1)
      else (2 : ℝ) ^ (-((n : ℝ) / 6) - 1)
    have hM_bound : ∀ n : ℕ, ∀ t : ℝ≥0, ‖blockN n (min (t : ℝ) 1) ω‖ ≤ M n := by
      intro n t
      rw [Real.norm_eq_abs]
      dsimp only [M]
      split_ifs with hn
      · refine abs_blockN_le n _ ω (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
        intro k hk
        exact Finset.single_le_sum (fun j _ => abs_nonneg (Z (2 ^ n + j) ω))
          (Finset.mem_range.mpr hk)
      · push Not at hn
        have h1 := abs_blockN_le n (min (t : ℝ) 1) ω (by positivity) (hN₀ n hn)
        have h2 : (2 : ℝ) ^ ((n : ℝ) / 3) * (2 : ℝ) ^ (-((n : ℝ) / 2) - 1) =
            (2 : ℝ) ^ (-((n : ℝ) / 6) - 1) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
          congr 1; ring
        linarith
    have hM_summable : Summable M := by
      rw [← summable_nat_add_iff N₀]
      have heq : (fun n : ℕ => M (n + N₀)) = fun n => (2 : ℝ) ^ (-(((n + N₀ : ℕ) : ℝ) / 6) - 1) := by
        ext n
        dsimp only [M]
        rw [if_neg (by omega)]
      rw [heq]
      exact (summable_nat_add_iff N₀).mpr summable_rpow_neg_sixth
    refine continuous_tsum (fun n => ?_) hM_summable hM_bound
    unfold blockN
    refine continuous_finsetSum _ fun k _ => Continuous.mul continuous_const ?_
    exact (schauder_continuous n k).comp (Continuous.min NNReal.continuous_coe continuous_const)
  · exact continuous_const

lemma tendsto_partialW_W (t : ℝ≥0) {ω : ΩW} (hω : ω ∈ goodSet) :
    Tendsto (fun N => partialW N t ω) atTop (𝓝 (W t ω)) := by
  classical
  unfold partialW W
  rw [if_pos hω]
  apply Tendsto.const_add
  obtain ⟨N₀, hN₀⟩ := hω
  have hsum : Summable (fun n => blockN n (min (t : ℝ) 1) ω) := by
    refine Summable.of_norm_bounded_eventually_nat summable_rpow_neg_sixth ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    rw [Real.norm_eq_abs]
    have h1 := abs_blockN_le n (min (t : ℝ) 1) ω (by positivity) (hN₀ n hn)
    have h2 : (2 : ℝ) ^ ((n : ℝ) / 3) * (2 : ℝ) ^ (-((n : ℝ) / 2) - 1) =
        (2 : ℝ) ^ (-((n : ℝ) / 6) - 1) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
      congr 1; ring
    linarith
  exact hsum.hasSum.tendsto_sum_nat

lemma measurable_partialW (N : ℕ) (t : ℝ≥0) : Measurable (partialW N t) := by
  unfold partialW blockN
  refine Measurable.add ((measurable_Z 0).mul measurable_const) ?_
  refine Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_Z (2 ^ n + k)).mul measurable_const

lemma measurable_W (t : ℝ≥0) : Measurable (W t) := by
  classical
  refine measurable_of_tendsto_metrizable
    (f := fun N ω => if ω ∈ goodSet then partialW N t ω else 0)
    (fun N => Measurable.ite measurableSet_goodSet (measurable_partialW N t) measurable_const)
    (tendsto_pi_nhds.mpr fun ω => ?_)
  by_cases hω : ω ∈ goodSet
  · simp only [if_pos hω]
    exact tendsto_partialW_W t hω
  · simp only [if_neg hω, W]
    exact tendsto_const_nhds

lemma ae_tendsto_partialW_W (t : ℝ≥0) :
    ∀ᵐ ω ∂μW, Tendsto (fun N => partialW N t ω) atTop (𝓝 (W t ω)) := by
  have hgood : ∀ᵐ ω ∂μW, ω ∈ goodSet := by
    rw [ae_iff]
    exact measure_goodSet_compl
  filter_upwards [hgood] with ω hω using tendsto_partialW_W t hω

/-! ### Section 4: Gaussian law and covariance of `W` -/

/-- Any finite linear combination of i.i.d. standard Gaussians `Z m` has law `gaussianReal 0 (∑ c_m^2)`. -/
lemma map_sum_mul_Z (s : Finset ℕ) (c : ℕ → ℝ) :
    μW.map (fun ω => ∑ m ∈ s, c m * Z m ω) =
      gaussianReal 0 (Real.toNNReal (∑ m ∈ s, (c m) ^ 2)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [gaussianReal_zero_var]
  | @insert a s ha ih =>
    have hsum_eq : (fun ω => ∑ m ∈ insert a s, c m * Z m ω) =
        (fun ω => c a * Z a ω) + (fun ω => ∑ m ∈ s, c m * Z m ω) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hsum_eq]
    have hlaw_a : μW.map (fun ω => c a * Z a ω) = gaussianReal 0 (Real.toNNReal ((c a) ^ 2)) := by
      have h1 : μW.map (fun ω => c a * Z a ω) = (μW.map (Z a)).map (fun x => c a * x) := by
        rw [Measure.map_map (by fun_prop) (measurable_Z a)]
        rfl
      rw [h1, map_Z_μW, gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext
        simp [Real.coe_toNNReal _ (sq_nonneg _)]
    have hindep : IndepFun (fun ω => c a * Z a ω) (fun ω => ∑ m ∈ s, c m * Z m ω) μW := by
      have h0 := iIndepFun_Z.indepFun_finset {a} s (Finset.disjoint_singleton_left.mpr ha)
        (fun i => measurable_Z i)
      have h1 : IndepFun (Z a) (fun ω (m : s) => Z m ω) μW := by
        exact h0.comp (measurable_pi_apply ⟨a, Finset.mem_singleton_self a⟩) measurable_id
      have h2 : (fun ω => ∑ m ∈ s, c m * Z m ω) =
          (fun f : s → ℝ => ∑ m : s, c m * f m) ∘ (fun ω (m : s) => Z m ω) := by
        ext ω
        exact (Finset.sum_coe_sort s (fun m => c m * Z m ω)).symm
      rw [h2]
      exact h1.comp (by fun_prop)
        (Finset.measurable_sum _ fun m _ => measurable_const.mul (measurable_pi_apply m))
    have hres := gaussianReal_add_gaussianReal_of_indepFun hindep hlaw_a ih
    rw [hres]
    congr 1
    · ring
    · ext
      rw [Finset.sum_insert ha]
      simp [Real.coe_toNNReal _ (sq_nonneg _),
        Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.coe_toNNReal _ (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]

/-- Rewriting `∑ i ∈ I, a i * partialW N i ω` as a finite linear combination of `Z m` (`m < 2^N`). -/
lemma sum_mul_partialW_eq (N : ℕ) {ι : Type*} (I : Finset ι) (a : ι → ℝ) (t : ι → ℝ≥0) :
    ∃ c : ℕ → ℝ,
      (∀ ω, ∑ i ∈ I, a i * partialW N (t i) ω = ∑ m ∈ Finset.range (2 ^ N), c m * Z m ω) ∧
      ∑ m ∈ Finset.range (2 ^ N), (c m) ^ 2 =
        ∑ i ∈ I, ∑ j ∈ I, a i * a j * kernelN N (min (t i : ℝ) 1) (min (t j : ℝ) 1) := by
  let c : ℕ → ℝ := fun m =>
    if m = 0 then ∑ i ∈ I, a i * min (t i : ℝ) 1
    else ∑ i ∈ I, a i * schauder (Nat.log 2 m) (m - 2 ^ Nat.log 2 m) (min (t i : ℝ) 1)
  have hsplit : ∀ f : ℕ → ℝ, ∑ m ∈ Finset.range (2 ^ N), f m =
      f 0 + ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), f (2 ^ n + k) := by
    intro f
    induction N with
    | zero => simp
    | succ N ih =>
      have hpow : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by ring
      rw [hpow, Finset.sum_range_add, ih, Finset.sum_range_succ, add_assoc]
  have hcnk : ∀ n : ℕ, ∀ k < 2 ^ n,
      c (2 ^ n + k) = ∑ i ∈ I, a i * schauder n k (min (t i : ℝ) 1) := by
    intro n k hk
    have hpos : 2 ^ n + k ≠ 0 := by
      have : 0 < 2 ^ n := by positivity
      omega
    have hlog : Nat.log 2 (2 ^ n + k) = n := by
      apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega
    simp only [c, hpos, ↓reduceIte, hlog, Nat.add_sub_cancel_left]
  refine ⟨c, ?_, ?_⟩
  · intro ω
    rw [hsplit]
    have hc0 : c 0 = ∑ i ∈ I, a i * min (t i : ℝ) 1 := by simp [c]
    rw [hc0, Finset.sum_mul]
    have hdouble : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), c (2 ^ n + k) * Z (2 ^ n + k) ω =
        ∑ i ∈ I, a i * ∑ n ∈ Finset.range N, blockN n (min (t i : ℝ) 1) ω := by
      calc ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), c (2 ^ n + k) * Z (2 ^ n + k) ω
          = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
              ∑ i ∈ I, a i * (Z (2 ^ n + k) ω * schauder n k (min (t i : ℝ) 1)) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k hk => ?_
            rw [hcnk n k (Finset.mem_range.mp hk), Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ n ∈ Finset.range N, ∑ i ∈ I, ∑ k ∈ Finset.range (2 ^ n),
              a i * (Z (2 ^ n + k) ω * schauder n k (min (t i : ℝ) 1)) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_comm
        _ = ∑ i ∈ I, ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
              a i * (Z (2 ^ n + k) ω * schauder n k (min (t i : ℝ) 1)) := Finset.sum_comm
        _ = ∑ i ∈ I, a i * ∑ n ∈ Finset.range N, blockN n (min (t i : ℝ) 1) ω := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            unfold blockN
            rw [Finset.mul_sum]
    rw [hdouble, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold partialW
    ring
  · rw [hsplit]
    have hc0 : (c 0) ^ 2 = ∑ i ∈ I, ∑ j ∈ I, a i * a j * (min (t i : ℝ) 1 * min (t j : ℝ) 1) := by
      simp only [c, ↓reduceIte, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hdouble :
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), (c (2 ^ n + k)) ^ 2 =
          ∑ i ∈ I, ∑ j ∈ I, a i * a j *
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
              schauder n k (min (t i : ℝ) 1) * schauder n k (min (t j : ℝ) 1) := by
      calc ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), (c (2 ^ n + k)) ^ 2
          = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
              ∑ i ∈ I, ∑ j ∈ I, a i * a j *
                (schauder n k (min (t i : ℝ) 1) * schauder n k (min (t j : ℝ) 1)) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k hk => ?_
            rw [hcnk n k (Finset.mem_range.mp hk)]
            simp only [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ n ∈ Finset.range N, ∑ i ∈ I, ∑ k ∈ Finset.range (2 ^ n),
              ∑ j ∈ I, a i * a j *
                (schauder n k (min (t i : ℝ) 1) * schauder n k (min (t j : ℝ) 1)) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_comm
        _ = ∑ i ∈ I, ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
              ∑ j ∈ I, a i * a j *
                (schauder n k (min (t i : ℝ) 1) * schauder n k (min (t j : ℝ) 1)) := Finset.sum_comm
        _ = ∑ i ∈ I, ∑ n ∈ Finset.range N, ∑ j ∈ I, ∑ k ∈ Finset.range (2 ^ n),
              a i * a j *
                (schauder n k (min (t i : ℝ) 1) * schauder n k (min (t j : ℝ) 1)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => Finset.sum_comm
        _ = ∑ i ∈ I, ∑ j ∈ I, ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
              a i * a j *
                (schauder n k (min (t i : ℝ) 1) * schauder n k (min (t j : ℝ) 1)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i ∈ I, ∑ j ∈ I, a i * a j *
              ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
                schauder n k (min (t i : ℝ) 1) * schauder n k (min (t j : ℝ) 1) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.mul_sum]
    rw [hc0, hdouble, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold kernelN
    ring

/-- Every finite linear combination `∑ i ∈ I, a i * W (t i)` has a centered Gaussian law
with variance `∑ i ∈ I, ∑ j ∈ I, a i * a j * min (min (t i) 1) (min (t j) 1)`. -/
lemma map_sum_mul_W {ι : Type*} (I : Finset ι) (a : ι → ℝ) (t : ι → ℝ≥0) :
    ∃ (v : ℝ≥0), (v : ℝ) =
        ∑ i ∈ I, ∑ j ∈ I, a i * a j * min (min (t i : ℝ) 1) (min (t j : ℝ) 1) ∧
      μW.map (fun ω => ∑ i ∈ I, a i * W (t i) ω) = gaussianReal 0 v := by
  let L : ΩW → ℝ := fun ω => ∑ i ∈ I, a i * W (t i) ω
  let LN : ℕ → ΩW → ℝ := fun N ω => ∑ i ∈ I, a i * partialW N (t i) ω
  let vN : ℕ → ℝ := fun N =>
    ∑ i ∈ I, ∑ j ∈ I, a i * a j * kernelN N (min (t i : ℝ) 1) (min (t j : ℝ) 1)
  let vR : ℝ :=
    ∑ i ∈ I, ∑ j ∈ I, a i * a j * min (min (t i : ℝ) 1) (min (t j : ℝ) 1)
  have hLN_law : ∀ N : ℕ, 0 ≤ vN N ∧ μW.map (LN N) = gaussianReal 0 (Real.toNNReal (vN N)) := by
    intro N
    obtain ⟨c, hc_eq, hc_sq⟩ := sum_mul_partialW_eq N I a t
    have hvN : 0 ≤ vN N := by
      change 0 ≤ ∑ i ∈ I, ∑ j ∈ I, a i * a j * kernelN N (min (t i : ℝ) 1) (min (t j : ℝ) 1)
      rw [← hc_sq]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨hvN, ?_⟩
    have hfun : LN N = fun ω => ∑ m ∈ Finset.range (2 ^ N), c m * Z m ω := funext hc_eq
    rw [hfun, map_sum_mul_Z]
    congr 1
    exact congrArg Real.toNNReal hc_sq
  have hv_tendsto : Tendsto vN atTop (𝓝 vR) := by
    refine tendsto_finsetSum I fun i _ => tendsto_finsetSum I fun j _ => ?_
    refine Tendsto.const_mul (a i * a j) ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h2 : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
    rw [Metric.tendsto_atTop] at h2
    obtain ⟨N₀, hN₀⟩ := h2 ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have hbd := abs_kernelN_sub_min_le N (s := min (t i : ℝ) 1) (t := min (t j : ℝ) 1)
      (le_min (NNReal.coe_nonneg (t i)) zero_le_one) (min_le_right _ _)
      (le_min (NNReal.coe_nonneg (t j)) zero_le_one) (min_le_right _ _)
    have hN' := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    exact hbd.trans_lt hN'
  have hv_nonneg : 0 ≤ vR :=
    ge_of_tendsto hv_tendsto (Eventually.of_forall fun N => (hLN_law N).1)
  let vNN : ℝ≥0 := Real.toNNReal vR
  refine ⟨vNN, Real.coe_toNNReal vR hv_nonneg, ?_⟩
  have hL_meas : Measurable L :=
    Finset.measurable_sum I fun i _ => measurable_const.mul (measurable_W (t i))
  have hLN_meas : ∀ N, Measurable (LN N) := fun N =>
    Finset.measurable_sum I fun i _ => measurable_const.mul (measurable_partialW N (t i))
  have hae_lim : ∀ᵐ ω ∂μW, Tendsto (fun N => LN N ω) atTop (𝓝 (L ω)) := by
    have hall : ∀ᵐ ω ∂μW, ∀ i ∈ I, Tendsto (fun N => partialW N (t i) ω) atTop (𝓝 (W (t i) ω)) :=
      (ae_ball_iff I.countable_toSet).mpr fun i _ => ae_tendsto_partialW_W (t i)
    filter_upwards [hall] with ω hω
    exact tendsto_finsetSum I fun i hi => Tendsto.const_mul (a i) (hω i hi)
  have : IsFiniteMeasure (μW.map L) := Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_gaussianReal]
  have hchar_LN : ∀ N : ℕ, charFun (μW.map (LN N)) u =
      Complex.exp (-(↑(vN N) * (u : ℂ) ^ 2 / 2)) := by
    intro N
    obtain ⟨hvN, hmap⟩ := hLN_law N
    rw [hmap, charFun_gaussianReal]
    simp [Real.coe_toNNReal _ hvN]
  have hlim_rhs : Tendsto (fun N => Complex.exp (-(↑(vN N) * (u : ℂ) ^ 2 / 2))) atTop
      (𝓝 (Complex.exp (-(↑vR * (u : ℂ) ^ 2 / 2)))) := by
    have h1 : Tendsto (fun N => (vN N : ℂ)) atTop (𝓝 (vR : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hv_tendsto
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (((h1.mul_const ((u : ℂ) ^ 2)).div_const 2).neg)
  have hlim_lhs : Tendsto (fun N => charFun (μW.map (LN N)) u) atTop (𝓝 (charFun (μW.map L) u)) := by
    have hrew : ∀ (f : ΩW → ℝ), Measurable f →
        charFun (μW.map f) u = ∫ ω, Complex.exp (↑(u * f ω) * Complex.I) ∂μW := by
      intro f hf
      rw [charFun_apply_real, integral_map hf.aemeasurable (by fun_prop)]
      congr 1; ext ω; push_cast; ring_nf
    rw [hrew L hL_meas]
    simp_rw [fun N => hrew (LN N) (hLN_meas N)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => by fun_prop) (integrable_const 1) (fun N => ae_of_all _ fun ω => ?_) ?_
    · rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hae_lim] with ω hω
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hω.const_mul u)).mul_const Complex.I)
  have hlim_eq : charFun (μW.map L) u = Complex.exp (-(↑vR * (u : ℂ) ^ 2 / 2)) :=
    tendsto_nhds_unique hlim_lhs (by simpa [hchar_LN] using hlim_rhs)
  rw [hlim_eq]
  simp [vNN, Real.coe_toNNReal _ hv_nonneg]

/-! ### Section 5: `IsGaussianProcess W μW`, covariance, and independent increments -/

lemma isGaussianProcess_W : IsGaussianProcess W μW := by
  classical
  refine ⟨fun I => ⟨⟨fun L => ?_⟩⟩⟩
  have hL_eq : ∀ x : I → ℝ, L x = ∑ i : I, L (Pi.single i 1) * x i := by
    intro x
    have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hmeas_rest : Measurable (fun ω : ΩW => I.restrict (W · ω)) :=
    measurable_pi_lambda _ fun i => measurable_W i
  have hcomp : (μW.map (fun ω => I.restrict (W · ω))).map L =
      μW.map (fun ω => ∑ i : I, L (Pi.single i 1) * W i ω) := by
    rw [Measure.map_map L.continuous.measurable hmeas_rest]
    congr 1
    ext ω
    exact hL_eq (I.restrict (W · ω))
  obtain ⟨v, _, hv⟩ := map_sum_mul_W (Finset.univ : Finset I) (fun i => L (Pi.single i 1)) (fun i => i.1)
  have hmap : (μW.map (fun ω => I.restrict (W · ω))).map L = gaussianReal 0 v := hcomp.trans hv
  have hmean : ∫ x, L x ∂(μW.map (fun ω => I.restrict (W · ω))) = 0 := by
    have h := integral_map L.continuous.measurable.aemeasurable (f := fun y : ℝ => y)
      (μ := μW.map (fun ω => I.restrict (W · ω))) aestronglyMeasurable_id
    rw [hmap, integral_id_gaussianReal] at h
    exact h.symm
  have hvar : Var[L; μW.map (fun ω => I.restrict (W · ω))].toNNReal = v := by
    have h := variance_map (μ := μW.map (fun ω => I.restrict (W · ω))) (X := id) (Y := L)
      aemeasurable_id L.continuous.measurable.aemeasurable
    rw [hmap, variance_id_gaussianReal] at h
    have h' : Var[L; μW.map (fun ω => I.restrict (W · ω))] = (v : ℝ) := by simpa using h.symm
    rw [h', Real.toNNReal_coe]
  rw [hmean, hvar, hmap]

lemma map_W (t : ℝ≥0) : μW.map (W t) = gaussianReal 0 (min t 1) := by
  obtain ⟨v, hv_val, hv_map⟩ := map_sum_mul_W ({t} : Finset ℝ≥0) (fun _ => 1) id
  have hfun : (fun ω => ∑ i ∈ ({t} : Finset ℝ≥0), (1 : ℝ) * W (id i) ω) = W t := by
    ext ω; simp
  rw [hfun] at hv_map
  rw [hv_map]
  congr 1
  ext
  simp [hv_val]

lemma map_W_sub (s t : ℝ≥0) (hst : s ≤ t) :
    μW.map (fun ω => W t ω - W s ω) = gaussianReal 0 (min t 1 - min s 1) := by
  let a : Fin 2 → ℝ := ![1, -1]
  let ts : Fin 2 → ℝ≥0 := ![t, s]
  obtain ⟨v, hv_val, hv_map⟩ := map_sum_mul_W (Finset.univ : Finset (Fin 2)) a ts
  have hfun : (fun ω => ∑ i : Fin 2, a i * W (ts i) ω) = fun ω => W t ω - W s ω := by
    ext ω; simp [Fin.sum_univ_two, a, ts]; ring
  rw [hfun] at hv_map
  rw [hv_map]
  congr 1
  ext
  have hmin : min (min (s : ℝ) 1) (min (t : ℝ) 1) = min (s : ℝ) 1 :=
    min_eq_left (min_le_min_right 1 (NNReal.coe_le_coe.mpr hst))
  have hmin' : min (min (t : ℝ) 1) (min (s : ℝ) 1) = min (s : ℝ) 1 := by
    rw [min_comm]; exact hmin
  have hle : min s 1 ≤ min t 1 := min_le_min_right 1 hst
  rw [hv_val, NNReal.coe_sub hle]
  simp only [Fin.sum_univ_two, a, ts, Matrix.cons_val_zero, Matrix.cons_val_one,
    min_self, hmin, hmin']
  push_cast
  ring

lemma covariance_W (s t : ℝ≥0) : cov[W s, W t; μW] = min (min (s : ℝ) 1) (min (t : ℝ) 1) := by
  let a : Fin 2 → ℝ := ![1, 1]
  let ts : Fin 2 → ℝ≥0 := ![s, t]
  obtain ⟨v, hv_val, hv_map⟩ := map_sum_mul_W (Finset.univ : Finset (Fin 2)) a ts
  have hfun : (fun ω => ∑ i : Fin 2, a i * W (ts i) ω) = fun ω => W s ω + W t ω := by
    ext ω; simp [Fin.sum_univ_two, a, ts]
  rw [hfun] at hv_map
  have hvar_sum : Var[fun ω => W s ω + W t ω; μW] = (v : ℝ) := by
    have h := variance_map (μ := μW) (X := id) (Y := fun ω => W s ω + W t ω)
      aemeasurable_id ((measurable_W s).add (measurable_W t)).aemeasurable
    rw [hv_map, variance_id_gaussianReal] at h
    simpa using h.symm
  have hvar_s : Var[W s; μW] = min (s : ℝ) 1 := by
    have h := variance_map (μ := μW) (X := id) (Y := W s) aemeasurable_id (measurable_W s).aemeasurable
    rw [map_W s, variance_id_gaussianReal] at h
    simpa using h.symm
  have hvar_t : Var[W t; μW] = min (t : ℝ) 1 := by
    have h := variance_map (μ := μW) (X := id) (Y := W t) aemeasurable_id (measurable_W t).aemeasurable
    rw [map_W t, variance_id_gaussianReal] at h
    simpa using h.symm
  have hadd := variance_add (isGaussianProcess_W.hasGaussianLaw_eval s).memLp_two
    (isGaussianProcess_W.hasGaussianLaw_eval t).memLp_two
  have hv_expand : (v : ℝ) = min (s : ℝ) 1 + min (t : ℝ) 1 + 2 * min (min (s : ℝ) 1) (min (t : ℝ) 1) := by
    rw [hv_val]
    simp only [Fin.sum_univ_two, a, ts, Matrix.cons_val_zero, Matrix.cons_val_one,
      min_self, one_mul, min_comm (min (t : ℝ) 1) (min (s : ℝ) 1)]
    ring
  change Var[W s + W t; μW] = (v : ℝ) at hvar_sum
  linarith

lemma indepFun_W_sub_past (s t : ℝ≥0) (hst : s ≤ t) :
    IndepFun (fun ω => W t ω - W s ω) (fun ω (r : Set.Iic s) => W r ω) μW := by
  have hgp : IsGaussianProcess (Sum.elim (fun (_ : Unit) ω => W t ω - W s ω)
      (fun (r : Set.Iic s) ω => W r.1 ω)) μW := by
    refine isGaussianProcess_W.of_isGaussianProcess ?_
    rintro (u | ⟨r, hr⟩)
    · exact ⟨{s, t},
        { toFun x := x ⟨t, by simp⟩ - x ⟨s, by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp; ring }, by simp⟩
    · exact ⟨{r},
        { toFun x := x ⟨r, by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp }, by simp⟩
  have hind := hgp.indepFun_of_covariance_eq_zero
    (fun _ => ((measurable_W t).sub (measurable_W s)).aemeasurable)
    (fun r => (measurable_W r.1).aemeasurable)
    (fun _ ⟨r, hr⟩ => by
      rw [covariance_fun_sub_left (isGaussianProcess_W.hasGaussianLaw_eval t).memLp_two
        (isGaussianProcess_W.hasGaussianLaw_eval s).memLp_two
        (isGaussianProcess_W.hasGaussianLaw_eval r).memLp_two,
        covariance_W, covariance_W]
      have hr1 : min (r : ℝ) 1 ≤ min (s : ℝ) 1 := min_le_min_right 1 (NNReal.coe_le_coe.mpr hr)
      have hr2 : min (r : ℝ) 1 ≤ min (t : ℝ) 1 :=
        min_le_min_right 1 (NNReal.coe_le_coe.mpr (hr.trans hst))
      rw [min_eq_right hr2, min_eq_right hr1, sub_self])
  exact hind.comp (measurable_pi_apply ()) measurable_id

/-- Rescaled increments of `W` on a uniform partition of `[0, 1]` into `m ≥ 1` intervals. -/
noncomputable def dyadicInc (m : ℕ) (j : Fin m) (ω : ΩW) : ℝ :=
  Real.sqrt (m : ℝ) * (W (((j.1 + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) ω - W ((j.1 : ℝ≥0) / (m : ℝ≥0)) ω)

lemma measurable_dyadicInc (m : ℕ) (j : Fin m) : Measurable (dyadicInc m j) := by
  unfold dyadicInc
  exact measurable_const.mul ((measurable_W _).sub (measurable_W _))

lemma map_dyadicInc (m : ℕ) (hm : 0 < m) (j : Fin m) :
    μW.map (dyadicInc m j) = gaussianReal 0 1 := by
  unfold dyadicInc
  have hle : ((j.1 : ℝ≥0) / (m : ℝ≥0)) ≤ (((j.1 + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.le_succ j.1
  have h1 : (((j.1 + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast j.isLt
  have h0 : ((j.1 : ℝ≥0) / (m : ℝ≥0)) ≤ 1 := hle.trans h1
  have hcomp : μW.map (fun ω => Real.sqrt (m : ℝ) *
        (W (((j.1 + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) ω - W ((j.1 : ℝ≥0) / (m : ℝ≥0)) ω)) =
      (μW.map (fun ω => W (((j.1 + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) ω -
        W ((j.1 : ℝ≥0) / (m : ℝ≥0)) ω)).map (fun x => Real.sqrt (m : ℝ) * x) := by
    have hmeas_sub : Measurable (fun ω => W (((j.1 + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) ω -
        W ((j.1 : ℝ≥0) / (m : ℝ≥0)) ω) := (measurable_W _).sub (measurable_W _)
    rw [Measure.map_map (by fun_prop) hmeas_sub]
    rfl
  rw [hcomp, map_W_sub _ _ hle, gaussianReal_map_const_mul]
  congr 1
  · ring
  · ext
    rw [min_eq_left h1, min_eq_left h0]
    simp only [NNReal.coe_mul, NNReal.coe_sub hle, NNReal.coe_div,
      NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_mk, Real.sq_sqrt (Nat.cast_nonneg m)]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    field_simp
    ring

lemma iIndepFun_dyadicInc (m : ℕ) (hm : 0 < m) : iIndepFun (dyadicInc m) μW := by
  have hgauss : HasGaussianLaw (fun ω (j : Fin m) => dyadicInc m j ω) μW := by
    have hgp : IsGaussianProcess (dyadicInc m) μW := by
      refine isGaussianProcess_W.of_isGaussianProcess fun j => ?_
      refine ⟨{((j.1 : ℝ≥0) / (m : ℝ≥0)), (((j.1 + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0))},
        { toFun x := Real.sqrt (m : ℝ) *
            (x ⟨(((j.1 + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)), by simp⟩ -
             x ⟨((j.1 : ℝ≥0) / (m : ℝ≥0)), by simp⟩)
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring }, ?_⟩
      intro ω; rfl
    let U : Finset (Fin m) := Finset.univ
    have h := hgp.hasGaussianLaw U
    let e : (U → ℝ) →L[ℝ] (Fin m → ℝ) :=
      { toFun f j := f ⟨j, Finset.mem_univ j⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        cont := continuous_pi fun j => continuous_apply (⟨j, Finset.mem_univ j⟩ : U) }
    exact h.map e
  refine hgauss.iIndepFun_of_covariance_eq_zero fun i j hij => ?_
  have hcov : ∀ a b : Fin m, a < b → cov[dyadicInc m a, dyadicInc m b; μW] = 0 := by
    intro a b hab
    unfold dyadicInc
    have hmem_sub : MemLp (fun ω => W (((b.1 + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) ω -
        W ((b.1 : ℝ≥0) / (m : ℝ≥0)) ω) 2 μW :=
      (isGaussianProcess_W.hasGaussianLaw_eval _).memLp_two.sub
        (isGaussianProcess_W.hasGaussianLaw_eval _).memLp_two
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sub_left (isGaussianProcess_W.hasGaussianLaw_eval _).memLp_two
        (isGaussianProcess_W.hasGaussianLaw_eval _).memLp_two hmem_sub,
      covariance_fun_sub_right (isGaussianProcess_W.hasGaussianLaw_eval _).memLp_two
        (isGaussianProcess_W.hasGaussianLaw_eval _).memLp_two
        (isGaussianProcess_W.hasGaussianLaw_eval _).memLp_two,
      covariance_fun_sub_right (isGaussianProcess_W.hasGaussianLaw_eval _).memLp_two
        (isGaussianProcess_W.hasGaussianLaw_eval _).memLp_two
        (isGaussianProcess_W.hasGaussianLaw_eval _).memLp_two,
      covariance_W, covariance_W, covariance_W, covariance_W]
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have ha1 : (((a.1 + 1 : ℕ) : ℝ) / m) ≤ ((b.1 : ℝ) / m) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hab) hmpos.le
    have hb1 : ((b.1 : ℝ) / m) ≤ (((b.1 + 1 : ℕ) : ℝ) / m) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ b.1) hmpos.le
    have ha0 : ((a.1 : ℝ) / m) ≤ (((a.1 + 1 : ℕ) : ℝ) / m) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ a.1) hmpos.le
    have hb_le1 : (((b.1 + 1 : ℕ) : ℝ) / m) ≤ 1 := by
      rw [div_le_one hmpos]; exact_mod_cast b.isLt
    have ha1_le1 : (((a.1 + 1 : ℕ) : ℝ) / m) ≤ 1 := (ha1.trans hb1).trans hb_le1
    have ha0_le1 : ((a.1 : ℝ) / m) ≤ 1 := ha0.trans ha1_le1
    have hb0_le1 : ((b.1 : ℝ) / m) ≤ 1 := hb1.trans hb_le1
    simp only [NNReal.coe_div, NNReal.coe_natCast, min_eq_left hb_le1, min_eq_left ha1_le1,
      min_eq_left ha0_le1, min_eq_left hb0_le1,
      min_eq_left (ha1.trans hb1), min_eq_left ha1,
      min_eq_left (ha0.trans (ha1.trans hb1)), min_eq_left (ha0.trans ha1)]
    ring
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hcov i j hlt
  · rw [covariance_comm]; exact hcov j i hgt


/-! ### Section 6: Product space `(Ω, ℱ, P)`, continuous martingale `M`, bounded progressive `H`, and `N` -/

/-- Probability measure on `ℕ` with weights `2^{-(k + 1)}`. -/
noncomputable def μK : Measure ℕ :=
  Measure.sum (fun k : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac k)

instance instIsProbabilityMeasure_μK : IsProbabilityMeasure μK := by
  refine ⟨?_⟩
  unfold μK
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  have hpow : (fun k : ℕ => (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = fun k => (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k := by
    ext k; rw [pow_succ']
  rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have h2 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    exact ENNReal.sub_eq_of_eq_add (by simp) h2.symm
  rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- The counterexample sample space `Ω = ℕ × ΩW`. -/
abbrev Ω : Type := ℕ × ΩW

/-- The product probability measure `P = μK.prod μW`. -/
noncomputable def P : Measure Ω := μK.prod μW

instance instIsProbabilityMeasure_P : IsProbabilityMeasure P := by
  unfold P
  infer_instance

/-- Natural filtration of `W` on `ΩW`. -/
noncomputable abbrev ℱW (t : ℝ≥0) : MeasurableSpace ΩW :=
  ⨆ (r : ℝ≥0) (_ : r ≤ t), MeasurableSpace.comap (W r) inferInstance

lemma ℱW_eq_comap (t : ℝ≥0) :
    ℱW t = MeasurableSpace.comap (fun ω (r : Set.Iic t) => W r.1 ω) inferInstance := by
  unfold ℱW
  change (⨆ (r : ℝ≥0) (_ : r ≤ t), MeasurableSpace.comap (W r) inferInstance) =
    MeasurableSpace.comap (fun ω (r : Set.Iic t) => W r.1 ω)
      (⨆ r : Set.Iic t, MeasurableSpace.comap (fun f : Set.Iic t → ℝ => f r) inferInstance)
  rw [MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  exact iSup_subtype'

/-- The filtration `ℱ` on `Ω = ℕ × ΩW` generated by `Prod.fst` and `W_r` (`r ≤ t`). -/
noncomputable def ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) where
  seq t := MeasurableSpace.comap Prod.fst inferInstance ⊔
    ⨆ (r : ℝ≥0) (_ : r ≤ t), MeasurableSpace.comap (fun ω : Ω => W r ω.2) inferInstance
  mono' _ _ hst :=
    sup_le_sup_left (biSup_mono fun _ hr => hr.trans hst) _
  le' _ :=
    sup_le (Measurable.comap_le measurable_fst)
      (iSup₂_le fun r _ => Measurable.comap_le ((measurable_W r).comp measurable_snd))

lemma measurable_fst_ℱ (t : ℝ≥0) : Measurable[ℱ t] (Prod.fst : Ω → ℕ) :=
  (Measurable.of_comap_le le_rfl).mono le_sup_left le_rfl

lemma measurable_W_snd_ℱ (r t : ℝ≥0) (hrt : r ≤ t) :
    Measurable[ℱ t] (fun ω : Ω => W r ω.2) := by
  have hle : MeasurableSpace.comap (fun ω : Ω => W r ω.2) inferInstance ≤ ℱ t :=
    le_sup_of_le_right (le_iSup₂_of_le r hrt le_rfl)
  exact Measurable.of_comap_le hle

lemma measurable_slice_ℱ (t : ℝ≥0) (k : ℕ) :
    Measurable[ℱW t, ℱ t] (fun ω' : ΩW => (k, ω')) := by
  change Measurable[ℱW t, MeasurableSpace.comap Prod.fst inferInstance ⊔
    ⨆ (r : ℝ≥0) (_ : r ≤ t), MeasurableSpace.comap (fun ω : Ω => W r ω.2) inferInstance] _
  rw [measurable_iff_comap_le, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
  refine sup_le ?_ (iSup_le fun r => ?_)
  · rw [MeasurableSpace.comap_comp]
    exact measurable_const.comap_le
  · rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hr => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le r hr le_rfl

/-- Number of dyadic subintervals on fiber `k`: `mStep k = 2^(k + 2) ≥ 4`. -/
def mStep (k : ℕ) : ℕ := 2 ^ (k + 2)

lemma four_le_mStep (k : ℕ) : 4 ≤ mStep k := by
  unfold mStep
  have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 2 k)
  simpa using this

lemma mStep_pos (k : ℕ) : 0 < mStep k := lt_of_lt_of_le (by norm_num) (four_le_mStep k)

/-- Volatility parameter `σParam k = 10 * mStep k` on fiber `k`. -/
noncomputable def σParam (k : ℕ) : ℝ := 10 * (mStep k : ℝ)

/-- Drift-scaled exponential martingale parameter `cParam k = σParam k * √(mStep k)`. -/
noncomputable def cParam (k : ℕ) : ℝ := σParam k * Real.sqrt (mStep k : ℝ)

/-- The continuous exponential martingale `M t (k, ω') = exp(c_k W_t(ω') - c_k^2 (t ∧ 1) / 2)`. -/
noncomputable def M (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (cParam ω.1 * W t ω.2 - (cParam ω.1) ^ 2 * min (t : ℝ) 1 / 2)

lemma M_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ M t ω := Real.exp_nonneg _

lemma continuous_M (ω : Ω) : Continuous (fun t : ℝ≥0 => M t ω) := by
  unfold M
  refine Real.continuous_exp.comp ?_
  exact (continuous_const.mul (continuous_W ω.2)).sub
    ((continuous_const.mul ((NNReal.continuous_coe.min continuous_const))).div_const 2)

lemma adapted_M : Adapted ℱ M := by
  intro t
  have h1 : Measurable[ℱ t] (fun ω : Ω => cParam ω.1) :=
    (measurable_of_countable cParam).comp (measurable_fst_ℱ t)
  have h2 : Measurable[ℱ t] (fun ω : Ω => W t ω.2) := measurable_W_snd_ℱ t t le_rfl
  exact Real.continuous_exp.measurable.comp
    ((h1.mul h2).sub (((h1.pow_const 2).mul measurable_const).div_const 2))

lemma measurable_M (t : ℝ≥0) : Measurable (M t) :=
  (adapted_M t).mono (ℱ.le t) le_rfl

lemma integrable_exp_mul_W_sub (s t : ℝ≥0) (hst : s ≤ t) (c : ℝ) :
    Integrable (fun ω' : ΩW => Real.exp (c * (W t ω' - W s ω') - c ^ 2 * (min (t : ℝ) 1 - min (s : ℝ) 1) / 2)) μW ∧
    ∫ ω' : ΩW, Real.exp (c * (W t ω' - W s ω') - c ^ 2 * (min (t : ℝ) 1 - min (s : ℝ) 1) / 2) ∂μW = 1 := by
  have hmeas_sub : Measurable (fun ω' : ΩW => W t ω' - W s ω') :=
    (measurable_W t).sub (measurable_W s)
  have hint_exp : Integrable (fun ω' : ΩW => Real.exp (c * (W t ω' - W s ω'))) μW := by
    have h1 : Integrable (fun x : ℝ => Real.exp (c * x)) (μW.map (fun ω' => W t ω' - W s ω')) := by
      rw [map_W_sub s t hst]
      exact integrable_exp_mul_gaussianReal c
    exact (integrable_map_measure h1.aestronglyMeasurable hmeas_sub.aemeasurable).mp h1
  have hfactor : ∀ ω' : ΩW,
      Real.exp (c * (W t ω' - W s ω') - c ^ 2 * (min (t : ℝ) 1 - min (s : ℝ) 1) / 2) =
      Real.exp (-(c ^ 2 * (min (t : ℝ) 1 - min (s : ℝ) 1) / 2)) * Real.exp (c * (W t ω' - W s ω')) := by
    intro ω'
    rw [← Real.exp_add]
    congr 1; ring
  simp_rw [hfactor]
  refine ⟨hint_exp.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hmgf : ∫ ω' : ΩW, Real.exp (c * (W t ω' - W s ω')) ∂μW =
      Real.exp (↑(min t 1 - min s 1) * c ^ 2 / 2) := by
    have h := mgf_gaussianReal (map_W_sub s t hst) c
    simpa [mgf] using h
  rw [hmgf, ← Real.exp_add]
  have hle : min s 1 ≤ min t 1 := min_le_min_right 1 hst
  rw [NNReal.coe_sub hle]
  have heq : -(c ^ 2 * (min (t : ℝ) 1 - min (s : ℝ) 1) / 2) +
      (↑(min t 1) - ↑(min s 1)) * c ^ 2 / 2 = 0 := by
    push_cast; ring
  rw [heq, Real.exp_zero]

lemma W_zero (ω' : ΩW) : W 0 ω' = 0 := by
  unfold W
  split_ifs with h
  · have hblk : ∀ n : ℕ, blockN n 0 ω' = 0 := by
      intro n
      unfold blockN
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [schauder_eq_zero_of_le_left n k (by positivity), mul_zero]
    simp [hblk]
  · rfl

lemma integrable_M_fiber (t : ℝ≥0) (k : ℕ) :
    Integrable (fun ω' : ΩW => M t (k, ω')) μW ∧ ∫ ω' : ΩW, M t (k, ω') ∂μW = 1 := by
  have h := integrable_exp_mul_W_sub 0 t (by positivity) (cParam k)
  have heq : (fun ω' : ΩW => Real.exp (cParam k * (W t ω' - W 0 ω') -
      (cParam k) ^ 2 * (min (t : ℝ) 1 - min ((0 : ℝ≥0) : ℝ) 1) / 2)) =
      fun ω' : ΩW => M t (k, ω') := by
    ext ω'
    unfold M
    simp [W_zero ω']
  rw [← heq]
  exact h

lemma integrable_M (t : ℝ≥0) : Integrable (M t) P := by
  refine ⟨(measurable_M t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  unfold P
  rw [lintegral_prod _ (measurable_M t).enorm.aemeasurable]
  have hinner : ∀ k : ℕ, ∫⁻ ω' : ΩW, ‖M t (k, ω')‖ₑ ∂μW = 1 := by
    intro k
    obtain ⟨hint, hval⟩ := integrable_M_fiber t k
    have hnorm : (fun ω' : ΩW => ‖M t (k, ω')‖ₑ) = fun ω' => ENNReal.ofReal (M t (k, ω')) := by
      ext ω'
      rw [Real.enorm_eq_ofReal (M_nonneg t (k, ω'))]
    rw [hnorm, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω' => M_nonneg t (k, ω')), hval]
    simp
  simp_rw [hinner]
  simp

lemma martingale_M : Martingale M ℱ P := by
  refine ⟨fun t => (adapted_M t).stronglyMeasurable, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (integrable_M t)
    (fun A _ _ => (integrable_M s).integrableOn) (fun A hA _ => ?_)
    (adapted_M s).stronglyMeasurable.aestronglyMeasurable).symm
  have hA0 : MeasurableSet A := ℱ.le s A hA
  rw [← integral_indicator hA0, ← integral_indicator hA0]
  unfold P
  rw [integral_prod _ ((integrable_M s).indicator hA0),
    integral_prod _ ((integrable_M t).indicator hA0)]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  let Ak : Set ΩW := {ω' : ΩW | (k, ω') ∈ A}
  have hAk_ℱW : MeasurableSet[ℱW s] Ak := measurable_slice_ℱ s k hA
  have hAk_meas : MeasurableSet Ak := by
    have hle : ℱW s ≤ (inferInstance : MeasurableSpace ΩW) :=
      iSup₂_le fun r _ => Measurable.comap_le (measurable_W r)
    exact hle Ak hAk_ℱW
  let R : ΩW → ℝ := fun ω' =>
    Real.exp (cParam k * (W t ω' - W s ω') - (cParam k) ^ 2 * (min (t : ℝ) 1 - min (s : ℝ) 1) / 2)
  have hsplit : ∀ ω' : ΩW,
      A.indicator (M t) (k, ω') = Ak.indicator (fun ω' => M s (k, ω')) ω' * R ω' := by
    intro ω'
    by_cases hmem : (k, ω') ∈ A
    · have hmem' : ω' ∈ Ak := hmem
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', M, R, ← Real.exp_add]
      congr 1; ring
    · have hmem' : ω' ∉ Ak := hmem
      simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  have hlhs_eq : (fun ω' : ΩW => A.indicator (M s) (k, ω')) =
      Ak.indicator (fun ω' => M s (k, ω')) := by
    ext ω'
    by_cases hmem : (k, ω') ∈ A
    · have hmem' : ω' ∈ Ak := hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    · have hmem' : ω' ∉ Ak := hmem
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  simp_rw [hsplit]
  rw [hlhs_eq]
  have hindep : IndepFun (Ak.indicator (fun ω' => M s (k, ω'))) R μW := by
    have h1 : Indep (MeasurableSpace.comap (fun ω' => W t ω' - W s ω') inferInstance)
        (ℱW s) μW := by
      rw [ℱW_eq_comap s]
      exact indepFun_W_sub_past s t hst
    change Indep _ _ μW
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h1.symm ?_) ?_
    · have hR_meas : Measurable[MeasurableSpace.comap (fun ω' => W t ω' - W s ω') inferInstance] R := by
        have hcomp : R = (fun x : ℝ =>
            Real.exp (cParam k * x - (cParam k) ^ 2 * (min (t : ℝ) 1 - min (s : ℝ) 1) / 2)) ∘
            (fun ω' => W t ω' - W s ω') := rfl
        rw [hcomp]
        exact (by fun_prop : Measurable fun x : ℝ =>
            Real.exp (cParam k * x - (cParam k) ^ 2 * (min (t : ℝ) 1 - min (s : ℝ) 1) / 2)).comp
          (Measurable.of_comap_le le_rfl)
      exact hR_meas.comap_le
    · have hMs_ℱW : Measurable[ℱW s] (fun ω' => M s (k, ω')) :=
        (adapted_M s).comp (measurable_slice_ℱ s k)
      exact (hMs_ℱW.indicator hAk_ℱW).comap_le
  have hR_int := integrable_exp_mul_W_sub s t hst (cParam k)
  have hMs_meas : Measurable (fun ω' => M s (k, ω')) :=
    (measurable_M s).comp (measurable_const.prodMk measurable_id)
  rw [hindep.integral_fun_mul_eq_mul_integral
    (hMs_meas.indicator hAk_meas).aestronglyMeasurable hR_int.1.aestronglyMeasurable,
    hR_int.2, mul_one]

/-- Grid times `τStep j (k, ω') = min 1 (j / mStep k)`. -/
noncomputable def τStep (j : ℕ) (ω : Ω) : ℝ≥0 :=
  min 1 ((j : ℝ≥0) / (mStep ω.1 : ℝ≥0))

/-- Alternating signs `cCoeff j _ = (-1)^(j + 1)`. -/
def cCoeff (j : ℕ) (_ : Ω) : ℝ := (-1 : ℝ) ^ (j + 1)

/-- Bounded progressively measurable integrand `H`. -/
noncomputable def H (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (mStep ω.1), if τStep j ω < t ∧ t ≤ τStep (j + 1) ω then cCoeff j ω else 0

/-- Elementary stochastic integral `N = ∫₀^· H dM`. -/
noncomputable def N (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (mStep ω.1),
    cCoeff j ω * (M (min t (τStep (j + 1) ω)) ω - M (min t (τStep j ω)) ω)

lemma τStep_zero (ω : Ω) : τStep 0 ω = 0 := by
  simp [τStep]

lemma τStep_mono (ω : Ω) (j : ℕ) : τStep j ω ≤ τStep (j + 1) ω := by
  unfold τStep
  refine min_le_min_left 1 ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.le_succ j

lemma τStep_le_of_le (ω : Ω) {i j : ℕ} (hij : i ≤ j) : τStep i ω ≤ τStep j ω := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (τStep_mono ω _)

lemma abs_H_le_one (t : ℝ≥0) (ω : Ω) : |H t ω| ≤ 1 := by
  unfold H
  by_cases h : ∃ j ∈ Finset.range (mStep ω.1), τStep j ω < t ∧ t ≤ τStep (j + 1) ω
  · obtain ⟨j₀, hj₀, hlt₀, hle₀⟩ := h
    have huniq : ∀ j ∈ Finset.range (mStep ω.1), j ≠ j₀ → ¬ (τStep j ω < t ∧ t ≤ τStep (j + 1) ω) := by
      intro j _ hne ⟨hlt, hle⟩
      rcases lt_or_gt_of_ne hne with hltj | hgtj
      · have h1 : τStep (j + 1) ω ≤ τStep j₀ ω := τStep_le_of_le ω (Nat.succ_le_of_lt hltj)
        exact not_lt_of_ge (hle.trans h1) hlt₀
      · have h1 : τStep (j₀ + 1) ω ≤ τStep j ω := τStep_le_of_le ω (Nat.succ_le_of_lt hgtj)
        exact not_lt_of_ge (hle₀.trans h1) hlt
    rw [Finset.sum_eq_single j₀ (fun j hj hne => if_neg (huniq j hj hne)) (fun hmem => (hmem hj₀).elim)]
    rw [if_pos ⟨hlt₀, hle₀⟩]
    simp [cCoeff]
  · push Not at h
    have hzero : ∀ j ∈ Finset.range (mStep ω.1),
        (if τStep j ω < t ∧ t ≤ τStep (j + 1) ω then cCoeff j ω else 0) = 0 := by
      intro j hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact not_le_of_gt (h j hj h1) h2
    rw [Finset.sum_eq_zero hzero]
    simp

lemma isProgressive_H : IsProgressive ℱ H := by
  intro t
  let _ : MeasurableSpace Ω := ℱ t
  intro s hs
  have hpre : (fun p : Set.Iic t × Ω => H p.1.1 p.2) ⁻¹' s =
      ⋃ k : ℕ, {p : Set.Iic t × Ω | p.2.1 = k} ∩
        {p : Set.Iic t × Ω |
          (∑ j ∈ Finset.range (mStep k),
            if min 1 ((j : ℝ≥0) / (mStep k : ℝ≥0)) < p.1.1 ∧
               p.1.1 ≤ min 1 (((j + 1 : ℕ) : ℝ≥0) / (mStep k : ℝ≥0))
            then (-1 : ℝ) ^ (j + 1) else 0) ∈ s} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hp
      exact ⟨p.2.1, rfl, by simpa [H, τStep, cCoeff] using hp⟩
    · rintro ⟨k, hk, hp⟩
      simpa [H, τStep, cCoeff, hk] using hp
  rw [hpre]
  refine MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
  · exact ((measurable_fst_ℱ t).comp measurable_snd) (measurableSet_singleton k)
  · have hf_meas : Measurable (fun u : ℝ≥0 =>
        ∑ j ∈ Finset.range (mStep k),
          if min 1 ((j : ℝ≥0) / (mStep k : ℝ≥0)) < u ∧
             u ≤ min 1 (((j + 1 : ℕ) : ℝ≥0) / (mStep k : ℝ≥0))
          then (-1 : ℝ) ^ (j + 1) else 0) := by
      refine Finset.measurable_sum _ fun j _ => ?_
      exact measurable_const.piecewise (measurableSet_Ioc) measurable_const
    exact (hf_meas.comp (measurable_subtype_coe.comp measurable_fst)) hs

lemma continuous_N (ω : Ω) : Continuous (fun t : ℝ≥0 => N t ω) := by
  unfold N
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  exact ((continuous_M ω).comp (continuous_id.min continuous_const)).sub
    ((continuous_M ω).comp (continuous_id.min continuous_const))

lemma isElementaryStochasticIntegral_N :
    OMA.S_mo_194992.IsElementaryStochasticIntegral ℱ H M N := by
  refine ⟨fun ω => mStep ω.1, τStep, cCoeff, ?_, ?_, ?_, τStep_zero, τStep_mono,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · exact (measurable_of_countable mStep).comp (measurable_fst_ℱ 0)
  · intro j
    have hcomp : τStep j = (fun k : ℕ => min 1 ((j : ℝ≥0) / (mStep k : ℝ≥0))) ∘ Prod.fst := rfl
    rw [hcomp]
    exact (measurable_of_countable _).comp (measurable_fst_ℱ 0)
  · intro j
    exact measurable_const

/-! ### Section 7: Lower bound on `∫⁻ ‖N 1‖ₑ ∂P` and `¬ Martingale N ℱ P` -/

/-- Chebyshev tail bound for a standard normal random variable:
for `a > 0`, `(gaussianReal 0 1).real {y | a < y} ≤ a⁻²` and `(gaussianReal 0 1).real {y | y < -a} ≤ a⁻²`. -/
lemma gaussianReal_tail_le (a : ℝ) (ha : 0 < a) :
    (gaussianReal 0 1).real {y : ℝ | a < y} ≤ 1 / a ^ 2 ∧
    (gaussianReal 0 1).real {y : ℝ | y < -a} ≤ 1 / a ^ 2 := by
  have hsq : ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hv
    have hmean : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
    simp only [id_eq, hmean, sub_zero, NNReal.coe_one] at hv
    exact hv
  have hint_sq : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) := by
    have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    simpa [pow_two] using hmem.integrable_sq
  have hbound : ∀ S : Set ℝ, MeasurableSet S → (∀ y ∈ S, a ^ 2 ≤ y ^ 2) →
      (gaussianReal 0 1).real S ≤ 1 / a ^ 2 := by
    intro S hS hle
    have h1 : a ^ 2 * (gaussianReal 0 1).real S ≤ ∫ y in S, y ^ 2 ∂(gaussianReal 0 1) := by
      have hconst : ∫ _ in S, (a ^ 2 : ℝ) ∂(gaussianReal 0 1) = a ^ 2 * (gaussianReal 0 1).real S := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (by simp)) hint_sq.integrableOn hS hle
    have h2 : ∫ y in S, y ^ 2 ∂(gaussianReal 0 1) ≤ ∫ y, y ^ 2 ∂(gaussianReal 0 1) :=
      setIntegral_le_integral hint_sq (ae_of_all _ fun y => sq_nonneg y)
    rw [hsq] at h2
    have h3 : a ^ 2 * (gaussianReal 0 1).real S ≤ 1 := h1.trans h2
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    rw [le_div_iff₀ ha2, mul_comm]
    exact h3
  refine ⟨hbound _ measurableSet_Ioi fun y hy => ?_, hbound _ measurableSet_Iio fun y hy => ?_⟩
  · exact sq_le_sq.mpr (by rw [abs_of_pos ha, abs_of_pos (ha.trans hy)]; exact hy.le)
  · change y < -a at hy
    have hy' : a < -y := by linarith
    have hsqy : y ^ 2 = (-y) ^ 2 := by ring
    rw [hsqy]
    exact sq_le_sq.mpr (by rw [abs_of_pos ha, abs_of_pos (ha.trans hy')]; exact hy'.le)

/-- 1D Gaussian Girsanov shift identity:
`∫ x in Ici b, exp(σ x - σ^2 / 2) ∂(gaussianReal 0 1) = (gaussianReal 0 1).real (Ici (b - σ))`. -/
lemma setIntegral_exp_gaussianReal_Ici (σ b : ℝ) :
    ∫ x in Set.Ici b, Real.exp (σ * x - σ ^ 2 / 2) ∂(gaussianReal 0 1) =
      (gaussianReal 0 1).real (Set.Ici (b - σ)) := by
  have hhint : IntegrableOn (fun x : ℝ => Real.exp (σ * x - σ ^ 2 / 2)) (Set.Ici b) (gaussianReal 0 1) := by
    have h : Integrable (fun x : ℝ => Real.exp (-(σ ^ 2 / 2)) * Real.exp (σ * x)) (gaussianReal 0 1) :=
      (integrable_exp_mul_gaussianReal σ).const_mul _
    have heq : (fun x : ℝ => Real.exp (-(σ ^ 2 / 2)) * Real.exp (σ * x)) =
        fun x => Real.exp (σ * x - σ ^ 2 / 2) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [heq] at h
    exact h.integrableOn
  have hlint : ∫⁻ x in Set.Ici b, ENNReal.ofReal (Real.exp (σ * x - σ ^ 2 / 2)) ∂(gaussianReal 0 1) =
      (gaussianReal 0 1) (Set.Ici (b - σ)) := by
    rw [← lintegral_indicator measurableSet_Ici]
    conv_lhs => rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (σ * x - σ ^ 2 / 2))).indicator measurableSet_Ici)]
    have hmul : ∀ x : ℝ, (gaussianPDF 0 1 *
          (Set.Ici b).indicator (fun x => ENNReal.ofReal (Real.exp (σ * x - σ ^ 2 / 2)))) x =
        (Set.Ici b).indicator (gaussianPDF σ 1) x := by
      intro x
      change gaussianPDF 0 1 x *
          (Set.Ici b).indicator (fun x => ENNReal.ofReal (Real.exp (σ * x - σ ^ 2 / 2))) x = _
      by_cases hx : x ∈ Set.Ici b
      · simp only [Set.indicator_of_mem hx, gaussianPDF_def, gaussianPDFReal_def]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [NNReal.coe_one, mul_one, sub_zero]
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    simp_rw [hmul]
    rw [lintegral_indicator measurableSet_Ici, ← withDensity_apply _ measurableSet_Ici]
    rw [← gaussianReal_of_var_ne_zero σ (by norm_num : (1 : ℝ≥0) ≠ 0)]
    have hshift : gaussianReal σ 1 = (gaussianReal 0 1).map (fun y => y + σ) := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [hshift, Measure.map_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_Ici]
    constructor <;> intro hy <;> linarith
  have hreal := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => Real.exp_nonneg _)
    hhint.aestronglyMeasurable
  rw [hreal, hlint, Measure.real]

/-- Product of independent measurable integrable functions on `Fin m` integrates to the product of integrals. -/
lemma integral_fin_prod_of_iIndepFun {m : ℕ} {X : Fin m → ΩW → ℝ}
    (hind : iIndepFun X μW) (hX_meas : ∀ i, Measurable (X i))
    (f : Fin m → ℝ → ℝ) (hf_meas : ∀ i, Measurable (f i)) :
    ∫ ω, (∏ i : Fin m, f i (X i ω)) ∂μW = ∏ i : Fin m, ∫ ω, f i (X i ω) ∂μW := by
  have hsub : ∀ s : Finset (Fin m),
      ∫ ω, (∏ i ∈ s, f i (X i ω)) ∂μW = ∏ i ∈ s, ∫ ω, f i (X i ω) ∂μW := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      have hdisj : Disjoint ({a} : Finset (Fin m)) s := Finset.disjoint_singleton_left.mpr ha
      have hind_pair := hind.indepFun_finset {a} s hdisj hX_meas
      have h1 : IndepFun (fun ω => f a (X a ω)) (fun ω => ∏ i ∈ s, f i (X i ω)) μW := by
        have hcomp1 : (fun ω => f a (X a ω)) =
            (fun g : ({a} : Finset (Fin m)) → ℝ => f a (g ⟨a, Finset.mem_singleton_self a⟩)) ∘
              (fun ω (i : ({a} : Finset (Fin m))) => X i ω) := rfl
        have hcomp2 : (fun ω => ∏ i ∈ s, f i (X i ω)) =
            (fun g : s → ℝ => ∏ i : s, f i (g i)) ∘ (fun ω (i : s) => X i ω) := by
          ext ω
          exact (Finset.prod_coe_sort s (fun i => f i (X i ω))).symm
        rw [hcomp1, hcomp2]
        exact hind_pair.comp ((hf_meas a).comp (measurable_pi_apply _))
          (Finset.measurable_prod _ fun i _ => (hf_meas i).comp (measurable_pi_apply i))
      rw [h1.integral_fun_mul_eq_mul_integral
        ((hf_meas a).comp (hX_meas a)).aestronglyMeasurable
        (Finset.measurable_prod s fun i _ => (hf_meas i).comp (hX_meas i)).aestronglyMeasurable, ih]
  exact hsub Finset.univ

/-- On fiber `k`, `∫⁻ ω', ‖N 1 (k, ω')‖ₑ ∂μW ≥ 2^(k + 1)`. -/
lemma lintegral_N_one_fiber_ge (k : ℕ) :
    ((2 : ℝ≥0∞) ^ (k + 1)) ≤ ∫⁻ ω' : ΩW, ‖N 1 (k, ω')‖ₑ ∂μW := by
  let m : ℕ := mStep k
  have hm4 : 4 ≤ m := four_le_mStep k
  have hm_pos : 0 < m := mStep_pos k
  have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let σ : ℝ := σParam k
  have hσ_pos : 0 < σ := by
    change 0 < 10 * (m : ℝ)
    positivity
  let G : Fin m → ΩW → ℝ := dyadicInc m
  let Zs : Fin m → ΩW → ℝ := fun i ω' => Real.exp (σ * G i ω' - σ ^ 2 / 2)
  let X : ℕ → ΩW → ℝ := fun r ω' => M (min 1 ((r : ℝ≥0) / (m : ℝ≥0))) (k, ω')
  have hX_pos : ∀ r ω', 0 < X r ω' := fun r ω' => Real.exp_pos _
  -- Step 1: X r = ∏_{i < r} Zs i for r ≤ m
  have hX_eq_prod : ∀ r ≤ m, ∀ ω', X r ω' = ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < r), Zs i ω' := by
    intro r hr ω'
    induction r with
    | zero =>
      simp [X, M, W_zero]
    | succ r ih =>
      have hr' : r ≤ m := Nat.le_of_succ_le hr
      have hfil : Finset.univ.filter (fun i : Fin m => i.1 < r + 1) =
          insert (⟨r, hr⟩ : Fin m) (Finset.univ.filter (fun i : Fin m => i.1 < r)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨r, hr⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.1 < r) := by
        simp
      rw [hfil, Finset.prod_insert hnotmem, ← ih hr']
      have hle1 : (((r + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hr
      have hle0 : ((r : ℝ≥0) / (m : ℝ≥0)) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hr'
      simp only [X, Zs, M, min_eq_right hle1, min_eq_right hle0, ← Real.exp_add]
      congr 1
      have hmin1 : min (((((r + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) : ℝ≥0) : ℝ) 1 = ((r + 1 : ℕ) : ℝ) / m := by
        rw [min_eq_left]; · simp
        · exact_mod_cast hle1
      have hmin0 : min ((((r : ℝ≥0) / (m : ℝ≥0)) : ℝ≥0) : ℝ) 1 = (r : ℝ) / m := by
        rw [min_eq_left]; · simp
        · exact_mod_cast hle0
      rw [hmin1, hmin0]
      change cParam k * W (((r + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) ω' -
          (cParam k) ^ 2 * (((r + 1 : ℕ) : ℝ) / m) / 2 =
        σ * dyadicInc m ⟨r, hr⟩ ω' - σ ^ 2 / 2 +
          (cParam k * W ((r : ℝ≥0) / (m : ℝ≥0)) ω' - (cParam k) ^ 2 * ((r : ℝ) / m) / 2)
      unfold dyadicInc cParam
      change σ * Real.sqrt (m : ℝ) * W (((r + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) ω' -
          (σ * Real.sqrt (m : ℝ)) ^ 2 * (((r + 1 : ℕ) : ℝ) / m) / 2 =
        σ * (Real.sqrt (m : ℝ) *
          (W (((r + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) ω' - W ((r : ℝ≥0) / (m : ℝ≥0)) ω')) -
          σ ^ 2 / 2 +
          (σ * Real.sqrt (m : ℝ) * W ((r : ℝ≥0) / (m : ℝ≥0)) ω' -
            (σ * Real.sqrt (m : ℝ)) ^ 2 * ((r : ℝ) / m) / 2)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      have hm_ne : (m : ℝ) ≠ 0 := hmR_pos.ne'
      push_cast
      field_simp
      ring
  -- Step 2: Algebraic identity for N 1 (k, ω')
  have hN_eq : ∀ ω', N 1 (k, ω') =
      X 0 ω' + 2 * (∑ j ∈ Finset.Ico 1 m, (-1 : ℝ) ^ j * X j ω') + (-1 : ℝ) ^ m * X m ω' := by
    intro ω'
    have h1 : N 1 (k, ω') = ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) * (X (j + 1) ω' - X j ω') := by
      unfold N
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmin1 : min (1 : ℝ≥0) (τStep (j + 1) (k, ω')) = τStep (j + 1) (k, ω') :=
        min_eq_right (min_le_left _ _)
      have hmin0 : min (1 : ℝ≥0) (τStep j (k, ω')) = τStep j (k, ω') :=
        min_eq_right (min_le_left _ _)
      rw [hmin1, hmin0]
      rfl
    rw [h1]
    have hsplit : ∀ n : ℕ, 1 ≤ n →
        ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) * (X (j + 1) ω' - X j ω') =
        X 0 ω' + 2 * (∑ j ∈ Finset.Ico 1 n, (-1 : ℝ) ^ j * X j ω') + (-1 : ℝ) ^ n * X n ω' := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0
          simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one,
            Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, neg_one_mul]
          ring
        · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
          rw [Finset.sum_range_succ, ih hn1, Finset.sum_Ico_succ_top hn1]
          rw [pow_succ]
          ring
    exact hsplit m (by omega)
  -- Step 3: Disjoint product events E_j for j ∈ Ico 1 m
  let a : ℝ := σ / 2 - Real.log (4 * (m : ℝ)) / σ
  let b : ℝ := σ / 2 + Real.log (4 * (m : ℝ)) / σ
  have hlog_pos : 0 < Real.log (4 * (m : ℝ)) := by
    apply Real.log_pos
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    linarith
  have hab : a < b := by
    have hpos : 0 < Real.log (4 * (m : ℝ)) / σ := div_pos hlog_pos hσ_pos
    dsimp [a, b]; linarith
  let E : ℕ → Set ΩW := fun j =>
    ⋂ i : Fin m, G i ⁻¹' (if i.1 < j then Set.Ici b else Set.Iic a)
  have hE_meas : ∀ j, MeasurableSet (E j) := fun j =>
    MeasurableSet.iInter fun i =>
      (measurable_dyadicInc m i) (by split_ifs <;> [exact measurableSet_Ici; exact measurableSet_Iic])
  have hE_disj : Set.PairwiseDisjoint (Finset.Ico 1 m : Set ℕ) E := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω' h1 h2
    simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi1 := Set.mem_iInter.mp h1 ⟨j₁, hj₁.2⟩
      have hi2 := Set.mem_iInter.mp h2 ⟨j₁, hj₁.2⟩
      simp only [Set.mem_preimage, lt_irrefl, ↓reduceIte, hlt, Set.mem_Iic, Set.mem_Ici] at hi1 hi2
      linarith
    · have hi1 := Set.mem_iInter.mp h1 ⟨j₂, hj₂.2⟩
      have hi2 := Set.mem_iInter.mp h2 ⟨j₂, hj₂.2⟩
      simp only [Set.mem_preimage, lt_irrefl, ↓reduceIte, hgt, Set.mem_Iic, Set.mem_Ici] at hi1 hi2
      linarith
  -- Step 4: On E j, X j ω' ≤ |N 1 (k, ω')|
  have hdom : ∀ j ∈ Finset.Ico 1 m, ∀ ω' ∈ E j, X j ω' ≤ |N 1 (k, ω')| := by
    intro j hj ω' hω'
    simp only [Finset.mem_Ico] at hj
    have hZs_hi : ∀ i : Fin m, i.1 < j → 4 * (m : ℝ) ≤ Zs i ω' := by
      intro i hi
      have hmem := Set.mem_iInter.mp hω' i
      simp only [Set.mem_preimage, hi, ↓reduceIte, Set.mem_Ici, b] at hmem
      have harg : Real.log (4 * (m : ℝ)) ≤ σ * G i ω' - σ ^ 2 / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hmem hσ_pos.le
        have hsimp : σ * (σ / 2 + Real.log (4 * (m : ℝ)) / σ) = σ ^ 2 / 2 + Real.log (4 * (m : ℝ)) := by
          field_simp [hσ_pos.ne']
        linarith
      calc 4 * (m : ℝ) = Real.exp (Real.log (4 * (m : ℝ))) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (σ * G i ω' - σ ^ 2 / 2) := Real.exp_le_exp.mpr harg
    have hZs_lo : ∀ i : Fin m, j ≤ i.1 → Zs i ω' ≤ (4 * (m : ℝ))⁻¹ := by
      intro i hi
      have hmem := Set.mem_iInter.mp hω' i
      simp only [Set.mem_preimage, not_lt.mpr hi, ↓reduceIte, Set.mem_Iic, a] at hmem
      have harg : σ * G i ω' - σ ^ 2 / 2 ≤ -Real.log (4 * (m : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hmem hσ_pos.le
        have hsimp : σ * (σ / 2 - Real.log (4 * (m : ℝ)) / σ) = σ ^ 2 / 2 - Real.log (4 * (m : ℝ)) := by
          field_simp [hσ_pos.ne']
        linarith
      calc Real.exp (σ * G i ω' - σ ^ 2 / 2) ≤ Real.exp (-Real.log (4 * (m : ℝ))) :=
            Real.exp_le_exp.mpr harg
        _ = (4 * (m : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    have hXr_le : ∀ r ≤ m, r ≠ j → X r ω' ≤ (4 * (m : ℝ))⁻¹ * X j ω' := by
      intro r hr hne
      rw [hX_eq_prod r hr ω', hX_eq_prod j hj.2.le ω']
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : Finset.univ.filter (fun i : Fin m => i.1 < r) ⊆
            Finset.univ.filter (fun i : Fin m => i.1 < j) := by
          intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
        rw [← Finset.prod_sdiff hsub]
        let D := Finset.univ.filter (fun i : Fin m => i.1 < j) \
          Finset.univ.filter (fun i : Fin m => i.1 < r)
        have hprod_ge : 4 * (m : ℝ) ≤ ∏ i ∈ D, Zs i ω' := by
          have hr_mem : (⟨r, lt_of_lt_of_le hlt hj.2.le⟩ : Fin m) ∈ D := by
            simp [D, hlt]
          rw [← Finset.mul_prod_erase _ _ hr_mem]
          have h1 : 4 * (m : ℝ) ≤ Zs ⟨r, lt_of_lt_of_le hlt hj.2.le⟩ ω' := hZs_hi _ hlt
          have h2 : 1 ≤ ∏ i ∈ D.erase (⟨r, lt_of_lt_of_le hlt hj.2.le⟩ : Fin m), Zs i ω' := by
            calc (1 : ℝ) = ∏ _i ∈ D.erase (⟨r, lt_of_lt_of_le hlt hj.2.le⟩ : Fin m), (1 : ℝ) := by simp
              _ ≤ ∏ i ∈ D.erase (⟨r, lt_of_lt_of_le hlt hj.2.le⟩ : Fin m), Zs i ω' := by
                refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun i hi => ?_
                have hi' := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).1
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
                have h4m : (1 : ℝ) ≤ 4 * (m : ℝ) := by
                  have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
                  linarith
                exact h4m.trans (hZs_hi i hi')
          nlinarith
        have hprod_pos : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < r), Zs i ω' :=
          Finset.prod_nonneg fun i _ => Real.exp_nonneg _
        have h4m_pos : (0 : ℝ) < 4 * (m : ℝ) := by positivity
        rw [← mul_assoc]
        calc ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < r), Zs i ω'
            = (4 * (m : ℝ))⁻¹ * (4 * (m : ℝ)) *
                ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < r), Zs i ω' := by
              rw [inv_mul_cancel₀ h4m_pos.ne', one_mul]
          _ ≤ (4 * (m : ℝ))⁻¹ * (∏ i ∈ D, Zs i ω') *
                ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < r), Zs i ω' := by
              gcongr
      · have hsub : Finset.univ.filter (fun i : Fin m => i.1 < j) ⊆
            Finset.univ.filter (fun i : Fin m => i.1 < r) := by
          intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
        rw [← Finset.prod_sdiff hsub]
        let D := Finset.univ.filter (fun i : Fin m => i.1 < r) \
          Finset.univ.filter (fun i : Fin m => i.1 < j)
        have hprod_le : ∏ i ∈ D, Zs i ω' ≤ (4 * (m : ℝ))⁻¹ := by
          have hj_mem : (⟨j, hj.2⟩ : Fin m) ∈ D := by
            simp [D, hgt]
          rw [← Finset.mul_prod_erase _ _ hj_mem]
          have h1 : Zs ⟨j, hj.2⟩ ω' ≤ (4 * (m : ℝ))⁻¹ := hZs_lo _ le_rfl
          have h2 : ∏ i ∈ D.erase (⟨j, hj.2⟩ : Fin m), Zs i ω' ≤ 1 := by
            refine Finset.prod_le_one (fun i _ => Real.exp_nonneg _) fun i hi => ?_
            have hi' := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi'
            have h4m : (4 * (m : ℝ))⁻¹ ≤ 1 := by
              rw [inv_le_one₀ (by positivity)]
              have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
              linarith
            exact (hZs_lo i hi').trans h4m
          have h1_nonneg : 0 ≤ Zs ⟨j, hj.2⟩ ω' := Real.exp_nonneg _
          have h2_nonneg : 0 ≤ ∏ i ∈ D.erase (⟨j, hj.2⟩ : Fin m), Zs i ω' :=
            Finset.prod_nonneg fun i _ => Real.exp_nonneg _
          calc Zs ⟨j, hj.2⟩ ω' * ∏ i ∈ _, Zs i ω'
              ≤ Zs ⟨j, hj.2⟩ ω' * 1 := mul_le_mul_of_nonneg_left h2 h1_nonneg
            _ = Zs ⟨j, hj.2⟩ ω' := mul_one _
            _ ≤ (4 * (m : ℝ))⁻¹ := h1
        have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < j), Zs i ω' :=
          Finset.prod_nonneg fun i _ => Real.exp_nonneg _
        exact mul_le_mul_of_nonneg_right hprod_le hprod_nonneg
    -- Apply reverse triangle inequality to N 1 (k, ω')
    rw [hN_eq ω']
    have hsum_split : ∑ r ∈ Finset.Ico 1 m, (-1 : ℝ) ^ r * X r ω' =
        (-1 : ℝ) ^ j * X j ω' + ∑ r ∈ (Finset.Ico 1 m).erase j, (-1 : ℝ) ^ r * X r ω' :=
      (Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr hj)).symm
    rw [hsum_split]
    let mainTerm : ℝ := 2 * ((-1 : ℝ) ^ j * X j ω')
    let remTerm : ℝ := X 0 ω' + 2 * (∑ r ∈ (Finset.Ico 1 m).erase j, (-1 : ℝ) ^ r * X r ω') +
      (-1 : ℝ) ^ m * X m ω'
    have hrewrite : X 0 ω' + 2 * ((-1 : ℝ) ^ j * X j ω' +
          ∑ r ∈ (Finset.Ico 1 m).erase j, (-1 : ℝ) ^ r * X r ω') + (-1 : ℝ) ^ m * X m ω' =
        mainTerm + remTerm := by dsimp [mainTerm, remTerm]; ring
    rw [hrewrite]
    have hmain_abs : |mainTerm| = 2 * X j ω' := by
      dsimp [mainTerm]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hX_pos j ω')]
    have hrem_abs : |remTerm| ≤ (1 / 2 : ℝ) * X j ω' := by
      have h0 : |X 0 ω'| ≤ (4 * (m : ℝ))⁻¹ * X j ω' := by
        rw [abs_of_pos (hX_pos 0 ω')]
        exact hXr_le 0 (Nat.zero_le m) (by omega)
      have hm_bd : |(-1 : ℝ) ^ m * X m ω'| ≤ (4 * (m : ℝ))⁻¹ * X j ω' := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hX_pos m ω')]
        exact hXr_le m le_rfl (by omega)
      have hmid : |∑ r ∈ (Finset.Ico 1 m).erase j, (-1 : ℝ) ^ r * X r ω'| ≤
          ((m : ℝ) - 1) * ((4 * (m : ℝ))⁻¹ * X j ω') := by
        calc |∑ r ∈ (Finset.Ico 1 m).erase j, (-1 : ℝ) ^ r * X r ω'|
            ≤ ∑ r ∈ (Finset.Ico 1 m).erase j, |(-1 : ℝ) ^ r * X r ω'| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r ∈ (Finset.Ico 1 m).erase j, (4 * (m : ℝ))⁻¹ * X j ω' := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hmem := Finset.mem_Ico.mp (Finset.mem_of_mem_erase hr)
              have hne := Finset.ne_of_mem_erase hr
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hX_pos r ω')]
              exact hXr_le r hmem.2.le hne
          _ = (((Finset.Ico 1 m).erase j).card : ℝ) * ((4 * (m : ℝ))⁻¹ * X j ω') := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((m : ℝ) - 1) * ((4 * (m : ℝ))⁻¹ * X j ω') := by
              have hcard : ((Finset.Ico 1 m).erase j).card ≤ m - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_Ico.mpr hj), Nat.card_Ico]
                omega
              have hcardR : (((Finset.Ico 1 m).erase j).card : ℝ) ≤ (m : ℝ) - 1 := by
                have h1 : (1 : ℕ) ≤ m := by omega
                have h2 : (((Finset.Ico 1 m).erase j).card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
                  exact_mod_cast hcard
                rwa [Nat.cast_sub h1, Nat.cast_one] at h2
              exact mul_le_mul_of_nonneg_right hcardR
                (mul_nonneg (inv_nonneg.mpr (by positivity)) (hX_pos j ω').le)
      have htri : |remTerm| ≤ |X 0 ω'| + 2 * |∑ r ∈ (Finset.Ico 1 m).erase j, (-1 : ℝ) ^ r * X r ω'| +
          |(-1 : ℝ) ^ m * X m ω'| := by
        dsimp [remTerm]
        have h1 := abs_add_le (X 0 ω' + 2 * ∑ r ∈ (Finset.Ico 1 m).erase j, (-1 : ℝ) ^ r * X r ω')
          ((-1 : ℝ) ^ m * X m ω')
        have h2 := abs_add_le (X 0 ω') (2 * ∑ r ∈ (Finset.Ico 1 m).erase j, (-1 : ℝ) ^ r * X r ω')
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
        linarith
      have hcomb : (4 * (m : ℝ))⁻¹ * X j ω' + 2 * (((m : ℝ) - 1) * ((4 * (m : ℝ))⁻¹ * X j ω')) +
          (4 * (m : ℝ))⁻¹ * X j ω' = (1 / 2 : ℝ) * X j ω' := by
        have hm_ne : (m : ℝ) ≠ 0 := hmR_pos.ne'
        field_simp
        ring
      linarith
    have hrev : |mainTerm| - |remTerm| ≤ |mainTerm + remTerm| := by
      have h := abs_sub_abs_le_abs_add mainTerm remTerm
      linarith
    have hX_nonneg : 0 ≤ X j ω' := (hX_pos j ω').le
    linarith
  -- Step 5: Lower bound on ∫ ω' in E j, X j ω' ∂μW ≥ 3 / 4
  have hfactor_ge : ∀ j ∈ Finset.Ico 1 m, (3 / 4 : ℝ) ≤ ∫ ω' in E j, X j ω' ∂μW := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have ha_ge : 2 * Real.sqrt (m : ℝ) ≤ a := by
      have hlog_le : Real.log (4 * (m : ℝ)) ≤ 4 * (m : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 4 * (m : ℝ))
        linarith
      have hdiv_le : Real.log (4 * (m : ℝ)) / σ ≤ 2 / 5 := by
        rw [div_le_iff₀ hσ_pos]
        change Real.log (4 * (m : ℝ)) ≤ (2 / 5 : ℝ) * (10 * (m : ℝ))
        linarith
      have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = m := Real.sqrt_sq (Nat.cast_nonneg m)
      have hm4R : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      change 2 * Real.sqrt (m : ℝ) ≤ 10 * (m : ℝ) / 2 - Real.log (4 * (m : ℝ)) / σ
      linarith
    have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
    have hinv_a2 : 1 / a ^ 2 ≤ 1 / (4 * (m : ℝ)) := by
      have hsq : 4 * (m : ℝ) ≤ a ^ 2 := by
        have h1 : (2 * Real.sqrt (m : ℝ)) ^ 2 ≤ a ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_of_pos ha_pos]; exact ha_ge)
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at h1
        linarith
      exact one_div_le_one_div_of_le (by positivity) hsq
    have htail := gaussianReal_tail_le a ha_pos
    have hIic_ge : 1 - 1 / (4 * (m : ℝ)) ≤ (gaussianReal 0 1).real (Set.Iic a) := by
      have hcomp : (gaussianReal 0 1).real (Set.Iic a) + (gaussianReal 0 1).real (Set.Ioi a) = 1 := by
        have h := measureReal_add_measureReal_compl (μ := gaussianReal 0 1) (s := Set.Iic a) measurableSet_Iic
        simpa [Set.compl_Iic] using h
      have hgt : (gaussianReal 0 1).real (Set.Ioi a) ≤ 1 / (4 * (m : ℝ)) :=
        htail.1.trans hinv_a2
      linarith
    have hIci_ge : 1 - 1 / (4 * (m : ℝ)) ≤ (gaussianReal 0 1).real (Set.Ici (-a)) := by
      have hcomp : (gaussianReal 0 1).real (Set.Ici (-a)) + (gaussianReal 0 1).real (Set.Iio (-a)) = 1 := by
        have h := measureReal_add_measureReal_compl (μ := gaussianReal 0 1) (s := Set.Ici (-a)) measurableSet_Ici
        simpa [Set.compl_Ici] using h
      have hlt : (gaussianReal 0 1).real (Set.Iio (-a)) ≤ 1 / (4 * (m : ℝ)) :=
        htail.2.trans hinv_a2
      linarith
    -- Express E j.indicator (X j) as a product over Fin m
    let f : Fin m → ℝ → ℝ := fun i x =>
      if i.1 < j then (Set.Ici b).indicator (fun y => Real.exp (σ * y - σ ^ 2 / 2)) x
      else (Set.Iic a).indicator (fun _ => (1 : ℝ)) x
    have hprod_eq : (E j).indicator (X j) = fun ω' => ∏ i : Fin m, f i (G i ω') := by
      ext ω'
      by_cases hmem : ω' ∈ E j
      · rw [Set.indicator_of_mem hmem, hX_eq_prod j hj.2.le ω']
        have hprod_all : ∏ i : Fin m, f i (G i ω') =
            ∏ i : Fin m, (if i.1 < j then Zs i ω' else 1) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hi := Set.mem_iInter.mp hmem i
          simp only [Set.mem_preimage] at hi
          by_cases hij : i.1 < j
          · simp only [f, hij, ↓reduceIte] at hi ⊢
            rw [Set.indicator_of_mem hi]
          · simp only [f, hij, ↓reduceIte] at hi ⊢
            rw [Set.indicator_of_mem hi]
        rw [hprod_all, Finset.prod_ite, Finset.prod_const_one, mul_one]
      · rw [Set.indicator_of_notMem hmem]
        simp only [E, Set.mem_iInter, not_forall] at hmem
        obtain ⟨i₀, hi₀⟩ := hmem
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp only [Set.mem_preimage] at hi₀
        by_cases hij : i₀.1 < j
        · simp only [f, hij, ↓reduceIte] at hi₀ ⊢
          exact Set.indicator_of_notMem hi₀ _
        · simp only [f, hij, ↓reduceIte] at hi₀ ⊢
          exact Set.indicator_of_notMem hi₀ _
    rw [← integral_indicator (hE_meas j), hprod_eq]
    have hf_meas : ∀ i : Fin m, Measurable (f i) := by
      intro i
      dsimp [f]
      split_ifs
      · exact (by fun_prop : Measurable fun y : ℝ => Real.exp (σ * y - σ ^ 2 / 2)).indicator measurableSet_Ici
      · exact measurable_const.indicator measurableSet_Iic
    rw [integral_fin_prod_of_iIndepFun (iIndepFun_dyadicInc m hm_pos) (measurable_dyadicInc m) f hf_meas]
    have hterm_ge : ∀ i : Fin m, 1 - 1 / (4 * (m : ℝ)) ≤ ∫ ω', f i (G i ω') ∂μW := by
      intro i
      have hmap_int : ∫ ω', f i (G i ω') ∂μW = ∫ x, f i x ∂(gaussianReal 0 1) := by
        rw [← map_dyadicInc m hm_pos i,
          integral_map (measurable_dyadicInc m i).aemeasurable (hf_meas i).aestronglyMeasurable]
      rw [hmap_int]
      dsimp [f]
      split_ifs with hij
      · rw [integral_indicator measurableSet_Ici, setIntegral_exp_gaussianReal_Ici]
        have hba : b - σ = -a := by dsimp [a, b]; ring
        rw [hba]
        exact hIci_ge
      · rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
        exact hIic_ge
    have hbase_nonneg : 0 ≤ 1 - 1 / (4 * (m : ℝ)) := by
      have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      have h1 : 1 / (4 * (m : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    calc (3 / 4 : ℝ) = 1 + (m : ℝ) * (-(1 / (4 * (m : ℝ)))) := by
          have hm_ne : (m : ℝ) ≠ 0 := hmR_pos.ne'
          field_simp; ring
      _ ≤ (1 + (-(1 / (4 * (m : ℝ))))) ^ m :=
          one_add_mul_le_pow (by linarith) m
      _ = ∏ _i : Fin m, (1 - 1 / (4 * (m : ℝ))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring_nf
      _ ≤ ∏ i : Fin m, ∫ ω', f i (G i ω') ∂μW :=
          Finset.prod_le_prod (fun _ _ => hbase_nonneg) (fun i _ => hterm_ge i)
  -- Step 6: Sum over j ∈ Ico 1 m to get ∫⁻ ‖N 1 (k, ω')‖ₑ ∂μW ≥ 2^(k + 1)
  have hsum_le : ∑ j ∈ Finset.Ico 1 m, ∫⁻ ω' in E j, ‖N 1 (k, ω')‖ₑ ∂μW ≤
      ∫⁻ ω' : ΩW, ‖N 1 (k, ω')‖ₑ ∂μW := by
    rw [← lintegral_biUnion_finset hE_disj (fun j _ => hE_meas j)]
    exact setLIntegral_le_lintegral _ _
  have hterm_lint : ∀ j ∈ Finset.Ico 1 m, ENNReal.ofReal (3 / 4) ≤ ∫⁻ ω' in E j, ‖N 1 (k, ω')‖ₑ ∂μW := by
    intro j hj
    have hX_int : IntegrableOn (X j) (E j) μW := (integrable_M_fiber _ k).1.integrableOn
    have h1 : ENNReal.ofReal (3 / 4) ≤ ENNReal.ofReal (∫ ω' in E j, X j ω' ∂μW) :=
      ENNReal.ofReal_le_ofReal (hfactor_ge j hj)
    rw [ofReal_integral_eq_lintegral_ofReal hX_int (ae_of_all _ fun ω' => (hX_pos j ω').le)] at h1
    refine h1.trans (setLIntegral_mono' (hE_meas j) fun ω' hω' => ?_)
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hdom j hj ω' hω')
  have hcard_ge : ((2 : ℝ≥0∞) ^ (k + 1)) ≤ ∑ j ∈ Finset.Ico 1 m, ENNReal.ofReal (3 / 4) := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hreal : ((2 : ℝ) ^ (k + 1)) ≤ ((m - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) := by
      have hm_eq : (m : ℝ) = 2 * (2 : ℝ) ^ (k + 1) := by
        dsimp [m, mStep]
        rw [pow_succ']
        push_cast
        ring
      have h1 : (1 : ℕ) ≤ m := by omega
      rw [Nat.cast_sub h1, Nat.cast_one]
      have hm4R : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      linarith
    have hcast : ((2 : ℝ≥0∞) ^ (k + 1)) = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [hcast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hreal
  exact hcard_ge.trans ((Finset.sum_le_sum hterm_lint).trans hsum_le)

lemma not_martingale_N : ¬ Martingale N ℱ P := by
  intro hMart
  have hint : Integrable (N 1) P := hMart.integrable 1
  have hlt : ∫⁻ ω, ‖N 1 ω‖ₑ ∂P < ⊤ := by
    rw [← hasFiniteIntegral_iff_enorm]
    exact hint.hasFiniteIntegral
  have htop : ∫⁻ ω, ‖N 1 ω‖ₑ ∂P = ⊤ := by
    have hmeas_N1 : Measurable (N 1) := by
      have hN1_meas : Measurable (fun ω : Ω => N 1 ω) := by
        have hstep : ∀ k : ℕ, Measurable (fun ω' : ΩW => N 1 (k, ω')) := by
          intro k
          have hEq : (fun ω' : ΩW => N 1 (k, ω')) = fun ω' =>
              ∑ j ∈ Finset.range (mStep k), (-1 : ℝ) ^ (j + 1) *
                (M (min 1 (min 1 (((j + 1 : ℕ) : ℝ≥0) / (mStep k : ℝ≥0)))) (k, ω') -
                  M (min 1 (min 1 ((j : ℝ≥0) / (mStep k : ℝ≥0)))) (k, ω')) := by
            ext ω'; rfl
          rw [hEq]
          refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
          exact ((measurable_M _).comp (measurable_const.prodMk measurable_id)).sub
            ((measurable_M _).comp (measurable_const.prodMk measurable_id))
        intro s hs
        have hpre : (fun ω : Ω => N 1 ω) ⁻¹' s =
            ⋃ k : ℕ, {ω : Ω | ω.1 = k} ∩ {ω : Ω | N 1 (k, ω.2) ∈ s} := by
          ext ⟨k, ω'⟩
          simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · intro h; exact ⟨k, rfl, h⟩
          · rintro ⟨k', hk', h⟩; rwa [hk']
        rw [hpre]
        refine MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
        · exact measurable_fst (measurableSet_singleton k)
        · exact ((hstep k).comp measurable_snd) hs
      exact hN1_meas
    unfold P
    rw [lintegral_prod _ hmeas_N1.enorm.aemeasurable]
    unfold μK
    rw [lintegral_sum_measure]
    have hge_one : ∀ k : ℕ, (1 : ℝ≥0∞) ≤
        ∫⁻ x, (∫⁻ ω', ‖N 1 (x, ω')‖ₑ ∂μW) ∂(((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac k) := by
      intro k
      rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop)]
      calc (1 : ℝ≥0∞) = ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) * ((2 : ℝ≥0∞) ^ (k + 1)) := by
            rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
        _ ≤ ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) * ∫⁻ ω', ‖N 1 (k, ω')‖ₑ ∂μW :=
            mul_le_mul_of_nonneg_left (lintegral_N_one_fiber_ge k) zero_le
    exact eq_top_iff.mpr (by
      calc (⊤ : ℝ≥0∞) = ∑' _k : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
        _ ≤ ∑' k : ℕ, ∫⁻ x, (∫⁻ ω', ‖N 1 (x, ω')‖ₑ ∂μW) ∂(((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac k) :=
            ENNReal.tsum_le_tsum hge_one)
  exact hlt.ne htop

end OMA.P_mo_194992

/-- **Main solution for MathOverflow 194992**:
The elementary stochastic integral `N` of the uniformly bounded progressively measurable process `H`
with respect to the continuous martingale `M` is continuous yet fails to be a martingale. -/
theorem OMA.solution : type_of% @OMA.S_mo_194992.main :=
  ⟨OMA.P_mo_194992.Ω, inferInstance, OMA.P_mo_194992.P, inferInstance,
    OMA.P_mo_194992.ℱ, OMA.P_mo_194992.M, OMA.P_mo_194992.H, OMA.P_mo_194992.N,
    OMA.P_mo_194992.martingale_M, OMA.P_mo_194992.continuous_M,
    OMA.P_mo_194992.isProgressive_H, ⟨1, OMA.P_mo_194992.abs_H_le_one⟩,
    OMA.P_mo_194992.continuous_N, OMA.P_mo_194992.isElementaryStochasticIntegral_N,
    OMA.P_mo_194992.not_martingale_N⟩
