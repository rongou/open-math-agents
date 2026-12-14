import OMAStatements.S_mo_155566
import Mathlib
open MeasureTheory Set OMA.S_mo_155566 Real
theorem calcAx (b z : ℝ) (hb : 0 < b) (m : _) : axial b z m = Real.sqrt (Real.pi / b) := by
  let f := fun s => exp (-b*(s-z)^2)
  have hf : Integrable f := (integrable_exp_neg_mul_sq hb).comp_sub_right z
  have hall : (∫ s, f s) = Real.sqrt (Real.pi / b) := by
    simpa [f] using (integral_sub_right_eq_self (fun x => exp (-b*x^2)) z).trans (integral_gaussian b)
  cases m
  · exact hall
  · change (∫ s in Ioi 0, f s + f (-s)) = _
    rw [integral_add hf.integrableOn hf.comp_neg.integrableOn]
    have h := ((volume : Measure ℝ).measurePreserving_neg.restrict_preimage (measurableSet_Iio (a := 0))).integral_comp (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding f
    simp only [neg_preimage, neg_Iio, neg_zero] at h
    rw [h, ← integral_Iic_eq_integral_Iio]
    simpa using (integral_add_compl (measurableSet_Ioi (a := 0)) hf).trans hall

theorem OMA.solution : type_of% @OMA.S_mo_155566.main := by
  intro J L D R d z a b hD c f g m
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [calcAx _ _ (by have : 0 < t := ht; positivity) m]
