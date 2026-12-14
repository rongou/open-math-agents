import OMAStatements.S_mo_434293
import Mathlib
open MeasureTheory ProbabilityTheory FourierTransform Set Filter Topology OMA.S_mo_434293
open scoped NNReal ENNReal

private lemma polyMem : MemLp (fun x : ℝ => 1 + x^2) 2 (gaussianReal 0 1) := by
  have hx : MemLp (fun x : ℝ => x) 4 (gaussianReal 0 1) := memLp_id_gaussianReal (μ := 0) (v := 1) (p := 4)
  letI : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  have hh := hx.mul (r := 2) hx
  have hxx : MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) := by
    convert hh using 1
    funext x
    simp [pow_two]
  exact (memLp_const (μ := gaussianReal 0 1) (p := 2) (1:ℝ)).add hxx

private lemma freq {f : ℝ → ℂ} (hf : Integrable f) : MemLp (fun ξ : ℝ => (1 + ξ^2) * ‖𝓕 f ξ‖) 2 (gaussianReal 0 1) := by
  apply (polyMem.const_mul (∫ x, ‖f x‖)).mono'
  · have hc : Continuous (𝓕 f) := by
      apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar _ hf
      change Continuous (fun p : ℝ × ℝ => inner ℝ p.1 p.2)
      fun_prop
    exact ((continuous_const.add (continuous_id.pow 2)).mul hc.norm).aestronglyMeasurable
  · filter_upwards with ξ
    change ‖(1 + ξ ^ 2) * ‖𝓕 f ξ‖‖ ≤ (∫ x, ‖f x‖) * (1 + ξ^2)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply VectorFourier.norm_fourierIntegral_le_integral_norm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434293.main) := by
  intro h
  let f := (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ))
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (C := (1:ℂ)) (by simp))
  have hm : MemLp f 2 (gaussianReal 0 1) := MemLp.indicator measurableSet_Ioc (memLp_const (1:ℂ))
  obtain ⟨_, u, he, hu, _⟩ := (h f hf hm).2 (freq hf)
  have hc : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (hu (x-1) (x+1)).continuousOn.continuousAt
    rw [uIcc_of_le (by linarith)]
    exact Icc_mem_nhds (by linarith) (by linarith)
  have hl : EqOn u (fun _ => 0) (Iio 0) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Iio hc.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem (measurableSet_Iio (a := (0:ℝ)))] with x hx hn
    have hh : x ∉ Ioc (0:ℝ) 1 := fun hh => (lt_asymm hh.1 hn)
    simpa [f, indicator_of_notMem hh] using hx.symm
  have hr : EqOn u (fun _ => 1) (Ioo 0 1) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Ioo hc.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with x hx hn
    simpa [f, indicator_of_mem (Ioo_subset_Ioc_self hn)] using hx.symm
  have a : u 0 = 0 := hl.closure hc continuous_const (by simp)
  have b : u 0 = 1 := hr.closure hc continuous_const (by simp [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)])
  exact zero_ne_one (a.symm.trans b)
