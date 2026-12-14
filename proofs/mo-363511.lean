import OMAStatements.S_mo_363511
import Mathlib

open scoped BigOperators
open Filter MeasureTheory Set
open scoped Topology NNReal
open OMA.S_mo_363511 in
theorem OMA.solution : type_of% @OMA.S_mo_363511.main := by
  intro μA μB _ _ hB2 hle
  have hnn : ∀ t : ℝ, 0 < t → ∀ s : ℝ≥0, 0 ≤ differenceKernel t s := by
    intro t ht s
    unfold differenceKernel
    apply div_nonneg _ ht.le
    have : Real.exp (-t * (s:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [s.2])
    linarith
  have hles : ∀ t : ℝ, 0 < t → ∀ s : ℝ≥0, differenceKernel t s ≤ s := by
    intro t ht s
    unfold differenceKernel
    rw [div_le_iff₀ ht]
    have := Real.add_one_le_exp (-t * (s:ℝ))
    nlinarith
  have hbdd : ∀ t : ℝ, 0 < t → ∀ s : ℝ≥0, differenceKernel t s ≤ 1 / t := by
    intro t ht s
    unfold differenceKernel
    apply div_le_div_of_nonneg_right _ ht.le
    linarith [Real.exp_pos (-t * (s:ℝ))]
  have hcont : ∀ t : ℝ, Continuous (fun s : ℝ≥0 => differenceKernel t s) := by
    intro t
    unfold differenceKernel
    fun_prop
  have hint : ∀ (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (t : ℝ), 0 < t →
      Integrable (fun s => differenceKernel t s) μ := by
    intro μ _ t ht
    refine (integrable_const (1 / t)).mono' (hcont t).aestronglyMeasurable (ae_of_all _ (fun s => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t ht s)]
    exact hbdd t ht s
  have htend : ∀ s : ℝ≥0, Tendsto (fun t => differenceKernel t s) (𝓝[>] 0) (𝓝 (s : ℝ)) := by
    intro s
    have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * (s:ℝ))) (s : ℝ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => -t * (s:ℝ)) (-(s:ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).neg).mul_const (s:ℝ)
      have h2 := (h1.exp).const_sub 1
      exact h2.congr_deriv (by simp)
    have := hd.tendsto_slope_zero_right
    refine this.congr (fun t => ?_)
    simp [differenceKernel, smul_eq_mul, div_eq_inv_mul]
  have hsB : Integrable (fun s : ℝ≥0 => (s : ℝ)) μB := by
    refine ((integrable_const (1:ℝ)).add hB2).mono' NNReal.continuous_coe.aestronglyMeasurable
      (ae_of_all _ (fun s => ?_))
    rw [Real.norm_eq_abs, NNReal.abs_eq]
    show (s:ℝ) ≤ 1 + (s:ℝ) ^ 2
    nlinarith [sq_nonneg ((s:ℝ) - 1)]
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  -- integrability of s for μA via Fatou
  have hsA : Integrable (fun s : ℝ≥0 => (s : ℝ)) μA := by
    refine ⟨NNReal.continuous_coe.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun s => s.2))]
    have hfatou := lintegral_liminf_le (μ := μA) (u := 𝓝[>] (0:ℝ))
      (f := fun t s => ENNReal.ofReal (differenceKernel t s))
      (fun t => (ENNReal.measurable_ofReal.comp (hcont t).measurable))
    have hlim : ∀ s : ℝ≥0, liminf (fun t => ENNReal.ofReal (differenceKernel t s)) (𝓝[>] (0:ℝ)) =
        ENNReal.ofReal s := fun s =>
      ((ENNReal.continuous_ofReal.tendsto _).comp (htend s)).liminf_eq
    simp only [hlim] at hfatou
    refine lt_of_le_of_lt hfatou (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∫ s, (s : ℝ) ∂μB)))
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hpos] with t ht
    rw [← ofReal_integral_eq_lintegral_ofReal (hint μA t ht) (ae_of_all _ (hnn t ht))]
    apply ENNReal.ofReal_le_ofReal
    exact (hle t ht).trans (integral_mono (hint μB t ht) hsB (hles t ht))
  have hDCT : ∀ (μ : Measure ℝ≥0) [IsFiniteMeasure μ], Integrable (fun s : ℝ≥0 => (s : ℝ)) μ →
      Tendsto (fun t => ∫ s, differenceKernel t s ∂μ) (𝓝[>] 0) (𝓝 (∫ s, (s : ℝ) ∂μ)) := by
    intro μ _ hs
    refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ≥0 => (s : ℝ))
      (Eventually.of_forall (fun t => (hcont t).aestronglyMeasurable)) ?_ hs (ae_of_all _ htend)
    filter_upwards [hpos] with t ht
    exact ae_of_all _ (fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn t ht s)]; exact hles t ht s)
  refine ⟨hsA, hDCT μA hsA, ?_⟩
  refine le_of_tendsto_of_tendsto (hDCT μA hsA) (hDCT μB hsB) ?_
  filter_upwards [hpos] with t ht
  exact hle t ht
