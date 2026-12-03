import OMAStatements.S_mo_117288
import Mathlib
open Set Filter Topology OMA.S_mo_117288

theorem OMA.solution : type_of% @OMA.S_mo_117288.main := by
  intro k n hk hn _ _ loc g hg c hc
  have aux (t : ℝ) := loc (g t)
  constructor <;> intro h t <;> obtain ⟨u, hu, e⟩ := aux t <;> obtain ⟨v, hv, d⟩ := h t <;>
    refine ⟨g ⁻¹' u ∩ v, inter_mem (hg.continuousAt hu) hv, ?_⟩ <;> intro a ha b hb
  · exact (e _ ha.1 _ hb.1).trans (d _ ha.2 _ hb.2)
  · exact (e _ ha.1 _ hb.1).symm.trans (d _ ha.2 _ hb.2)
