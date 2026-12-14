import OMAStatements.S_mo_208013
import Mathlib
open OMA.S_mo_208013 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_208013.main := by
  intro p hp H hc X _ _ U hu φ hφ x hx D hD g hg v
  obtain ⟨a, ha, hax⟩ := hφ x hx
  have hga := Units.ext (hg.trans hax.symm)
  have hgin : g⁻¹ ∈ H := H.inv_mem (hga ▸ ha)
  let line : ℝ → X := fun t => x + t • (-v)
  have h0 : line 0 = x := by simp [line]
  have hl : HasDerivAt line (-v) 0 := by
    simpa [line] using (((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add x)
  have hd : HasDerivAt (fun t => φ (line t)) (D (-v)) 0 :=
    (h0.symm ▸ hD).comp_hasDerivAt 0 hl
  refine ⟨fun t => φ (line t) * ↑(g⁻¹), ?_, ?_, ?_⟩
  · simp [h0, ← hg]
  · have hev := hl.continuousAt (hu.mem_nhds (h0.symm ▸ hx))
    filter_upwards [hev] with t ht
    obtain ⟨b, hb, hbt⟩ := hφ _ ht
    exact ⟨b * g⁻¹, H.mul_mem hb hgin, by simp [hbt]⟩
  · let V := Fin p → ℝ
    let L : Op p →L[ℝ] Op p := (ContinuousLinearMap.compL ℝ V V V).flip ↑(g⁻¹)
    have hh := L.hasFDerivAt.comp_hasDerivAt 0 hd
    rw [map_neg, map_neg] at hh
    exact hh

