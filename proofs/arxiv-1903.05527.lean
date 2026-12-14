import OMAStatements.S_arxiv_1903_05527
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05527.main := by
  intro u v hu hv
  have hcont : Continuous (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) := by
    have : Continuous (fun t : ℝ => t ^ u) := Real.continuous_rpow_const hu.le
    fun_prop
  have hg := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := u) (by linarith)
  have hint : IntegrableOn (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Ioi 0) := by
    refine hg.mono' hcont.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    nlinarith
  refine ⟨hint, ?_⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) ∩ Ioi 0 := by
      intro t ht
      refine ⟨?_, ht⟩
      have ht0 : 0 < t := ht
      simp only [Function.mem_support]
      positivity
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    simp
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht
    simp only [Pi.zero_apply]
    positivity
