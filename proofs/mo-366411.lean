import OMAStatements.S_mo_366411
import Mathlib

/-!
False: `f x = ‖x‖ ^ (-1/2)` is locally integrable on `ℝ`
(`MeasureTheory.locallyIntegrable_of_norm_le_rpow`, exponent `1/2 < 1`), but
`f x * f x = ‖x‖⁻¹`, which would make `x⁻¹` interval integrable on `[0, 1]`,
contradicting `intervalIntegrable_inv_iff`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366411.main) := by
  intro h
  have hf : MeasureTheory.LocallyIntegrable (fun x : ℝ => ‖x‖ ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume := by
    apply MeasureTheory.locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1 / 2)
    · rw [Module.finrank_self]
      norm_num
    · exact Filter.Eventually.of_forall fun x => by
        show ‖‖x‖ ^ (-(1 / 2 : ℝ))‖ ≤ 1 * ‖x‖ ^ (-(1 / 2 : ℝ))
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul]
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
    · exact (Module.finrank_self ℝ).ge
  have heq : (fun x : ℝ => ‖x‖ ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(1 / 2 : ℝ))) = fun x => ‖x‖⁻¹ := by
    funext x
    rw [← Real.rpow_add' (norm_nonneg x) (by norm_num), ← Real.rpow_neg_one]
    norm_num
  have h2 := h _ hf
  rw [heq] at h2
  have h3 : IntervalIntegrable (fun x : ℝ => ‖x‖⁻¹) MeasureTheory.volume 0 1 :=
    (h2.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have h4 : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 0 1 :=
    h3.mono_fun' measurable_inv.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (norm_inv x).le)
  rcases intervalIntegrable_inv_iff.mp h4 with h5 | h5
  · norm_num at h5
  · exact h5 Set.left_mem_uIcc
