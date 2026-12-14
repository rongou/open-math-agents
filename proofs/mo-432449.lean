import OMAStatements.S_mo_432449
import Mathlib
open MeasureTheory ProbabilityTheory Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_432449.main := by
  intro Z X _ _ _ _ _ _ _ _ _ _ π hπ γ _ μ
  haveI : Nonempty Z := nonempty_of_isProbabilityMeasure γ
  have hid : Measurable (id : Z → Z) := measurable_id
  have key : μ ⊗ₘ condDistrib id π γ = γ.map (fun z => (π z, id z)) :=
    compProd_map_condDistrib hid.aemeasurable
  have hS : MeasurableSet {p : X × Z | π p.2 ≠ p.1} :=
    (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst).compl
  have hae : ∀ᵐ x ∂μ, condDistrib id π γ x (π ⁻¹' {x})ᶜ = 0 := by
    have h0 : (μ ⊗ₘ condDistrib id π γ) {p : X × Z | π p.2 ≠ p.1} = 0 := by
      rw [key, Measure.map_apply (hπ.prodMk hid) hS]
      simp
    rw [Measure.compProd_apply hS] at h0
    have := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)).1 h0
    filter_upwards [this] with x hx
    have e : (π ⁻¹' {x})ᶜ = Prod.mk x ⁻¹' {p : X × Z | π p.2 ≠ p.1} := by
      ext z; simp [eq_comm]
    rw [e]; exact hx
  refine ⟨condDistrib id π γ, inferInstance, hae, ?_, ?_⟩
  · intro C hC
    exact ENNReal.measurable_toReal.comp ((Kernel.measurable_coe _ hC).comp hπ)
  · intro f hf
    have hm : AEStronglyMeasurable (fun p : X × Z => f p.2) (γ.map (fun z => (π z, id z))) := by
      have : AEStronglyMeasurable f (Measure.map Prod.snd (γ.map (fun z => (π z, id z)))) := by
        rw [Measure.map_map measurable_snd (hπ.prodMk hid)]
        simpa [Function.comp_def] using hf.1
      exact this.comp_measurable measurable_snd
    have hi : Integrable (fun p : X × Z => f p.2) (γ.map (fun z => (π z, id z))) :=
      (integrable_map_measure hm (hπ.prodMk hid).aemeasurable).2 hf
    have h1 : ∫ z, f z ∂γ = ∫ p, f p.2 ∂(γ.map (fun z => (π z, id z))) := by
      rw [integral_map (hπ.prodMk hid).aemeasurable hm]
      rfl
    rw [h1, ← key] at *
    rw [Measure.integral_compProd hi]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [Measure.restrict_eq_self_of_ae_mem]
    rw [ae_iff]; exact hx
