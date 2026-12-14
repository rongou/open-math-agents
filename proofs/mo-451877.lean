import OMAStatements.S_mo_451877

open OMA.S_mo_451877
open MeasureTheory Filter Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_451877.main := by
  intro A E _ _ _ μ p p' x s bound hs hm hi hdm hbi hb hd hp hM
  have hdiff : HasFDerivAt (marginal μ p) (∫ a, p' x a ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs hm hi hdm hb hbi hd
  rw [(hdiff.log hM.ne').fderiv]
  unfold posterior
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hM.le]
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun a => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hd, hp] with a ha hpa
  rw [( (ha x (mem_of_mem_nhds hs)).log hpa.ne').fderiv]
  rw [ENNReal.toReal_ofReal hpa.le, smul_smul, mul_inv_cancel₀ hpa.ne', one_smul]
