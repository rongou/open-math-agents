import OMAStatements.S_mo_290828
import Mathlib

open MeasureTheory Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_290828.main := by
  intro n p hn μ _ _
  congr 1
  funext s
  have hc : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hu : ((Real.sqrt (n : ℝ))⁻¹ : ℝ) = ((Units.mk0 _ (inv_ne_zero hc.ne') : ℝˣ) : ℝ) := rfl
  unfold OMA.S_mo_290828.largestEigenvalue
  rw [hu, ← Units.smul_def, spectrum.unit_smul_eq_smul]
  change sSup ((Real.sqrt (n : ℝ))⁻¹ • spectrum ℝ _) = _
  rw [Real.sSup_smul_of_nonneg (inv_nonneg.mpr hc.le), smul_eq_mul, div_eq_inv_mul]
