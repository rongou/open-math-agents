import OMAStatements.S_mo_204638
import Mathlib
open OMA.S_mo_204638 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204638.main) := by
  intro H
  let f : Cover → ℂ := fun p => p.2⁻¹
  have hi : invariantOn away f := by intro p hp a b c d; rfl
  have hd : DifferentiableOn ℂ f away := differentiable_snd.differentiableOn.inv (fun _ hp => hp)
  obtain ⟨g, _, hg, he⟩ := H f hi hd (fun _ hp => inv_ne_zero hp)
  let u : ℂ → ℂ := fun z => z * g ((0, 0), z)
  have hu : Continuous u := continuous_id.mul (hg.continuous.comp (continuous_const.prodMk continuous_id))
  have ha : (fun _ : ℂ => (1 : ℂ)) =ᶠ[𝓝[≠] (0 : ℂ)] u := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z ≠ 0 := hz
    have h := he (show ((0,0),z) ∈ away from hn)
    simp [u, h, f, hn]
  have ht : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 1) := tendsto_const_nhds.congr' ha
  have heq := tendsto_nhds_unique (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
  simp [u] at heq
