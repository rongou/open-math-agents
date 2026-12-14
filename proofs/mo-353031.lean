import OMAStatements.S_mo_353031
import Mathlib
open MeasureTheory hiding extend
open OMA.S_mo_353031 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_353031.main := by
  intro d _ L hm hex μ _ ν hν F
  have he (s : Finset (Site d)) : Continuous (extend s) := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simpa [extend, hi] using (continuous_apply (⟨i,hi⟩ : s) : Continuous (fun x : s → ℝ => x ⟨i,hi⟩))
    · simp [extend, hi, continuous_const]
  have hr (s : Finset (Site d)) : Continuous (fun (x : Site d → ℝ) (i : s) => x i.val) := continuous_pi fun i => continuous_apply _
  have eqn (s : Finset (Site d)) : (∫ x, F (extend s x) ∂ν s) = ∫ x, F (extend s (fun i => x i.val)) ∂μ := by
    rw [← hν s]
    exact integral_map (hr s).measurable.aemeasurable (F.continuous.comp (he s)).aestronglyMeasurable
  simp_rw [eqn]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
  · intro n
    exact (F.continuous.comp ((he _).comp (hr _))).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Filter.Eventually.of_forall fun x => F.norm_coe_le_norm _
  · apply Filter.Eventually.of_forall
    intro x
    apply F.continuous.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    obtain ⟨N,hN⟩ := hex i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [extend, hm hn hN]
