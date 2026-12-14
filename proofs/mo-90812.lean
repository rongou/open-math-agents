import OMAStatements.S_mo_90812

open MeasureTheory ProbabilityTheory
open scoped ENNReal

-- Disintegrate the joint law of (g, id) using its conditional distribution over g.
theorem OMA.solution : type_of% @OMA.S_mo_90812.main := by
  intro A _ _ _ μ _ g hg
  refine ⟨condDistrib id g μ, inferInstance, ?_, ?_⟩
  · -- adapted from `map_identity_fiber` in proofs/Erdos173.erdos_173.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.lean
    -- adapted from `ae_in_own_fiber` in proofs/Erdos173.erdos_173.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.lean
    filter_upwards [condDistrib_comp g (measurable_id.aemeasurable (μ := μ)) hg,
      condDistrib_self (μ := μ) g] with r hmap hself
    have hdirac : (condDistrib id g μ r).map g = Measure.dirac r := by
      rw [← Kernel.map_apply _ hg, ← hmap]
      exact hself
    change condDistrib id g μ r (g ⁻¹' {r}) = 1
    rw [← Measure.map_apply hg (measurableSet_singleton r), hdirac]
    simp
  · intro f hf ⟨C, hC⟩
    have hf_int : Integrable f μ :=
      Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all μ fun x => by
        simpa only [Real.norm_eq_abs] using hC x)
    -- adapted from `comp_identity_fiber` in proofs/Erdos173.erdos_173.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.lean
    have hcomp : (condDistrib id g μ) ∘ₘ μ.map g = μ := by
      simpa using condDistrib_comp_map hg.aemeasurable
        (measurable_id.aemeasurable (μ := μ))
    -- adapted from `integral_fiber` in proofs/Erdos173.erdos_173.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.lean
    have hi : Integrable f ((condDistrib id g μ) ∘ₘ μ.map g) := by
      rwa [hcomp]
    rw [Measure.comp_eq_comp_const_apply] at hi
    simpa [Kernel.const_apply, ← Measure.comp_eq_comp_const_apply, hcomp]
      using (Kernel.integral_comp hi)
