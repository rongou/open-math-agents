import OMAStatements.S_mo_495734
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_495734.main := by
  intro Ω E mΩ _ _ _ μ _ ℱ X hX hM s t hst
  have hXs : Measurable (X s) := (hX s).mono (ℱ.le s) le_rfl
  have hXt : Measurable (X t) := (hX t).mono (ℱ.le t) le_rfl
  refine ⟨condDistrib (X t) (X s) μ, inferInstance, ?_⟩
  intro f hf hb
  obtain ⟨C, hC⟩ := hb
  have hint : Integrable (fun a => f (X t a)) μ := by
    apply Integrable.of_bound (hf.comp hXt).aestronglyMeasurable C
    exact Filter.Eventually.of_forall (fun a => by rw [Real.norm_eq_abs]; exact hC _)
  exact (hM s t hst f hf ⟨C, hC⟩).trans
    (condExp_ae_eq_integral_condDistrib hXs hXt.aemeasurable hf.stronglyMeasurable hint)
