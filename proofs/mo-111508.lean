import OMAStatements.S_mo_111508
open OMA.S_mo_111508 Subgroup
theorem OMA.solution : type_of% @OMA.S_mo_111508.main := by
  refine ⟨fun G _ L H => ⟨fun h x m => ?_, fun h K k x m => by_contra fun n => ?_⟩, fun h => ?_⟩
  · by_contra! n
    exact m (h _ (fun y ⟨a, b⟩ => by obtain ⟨z, rfl⟩ := mem_zpowers_iff.1 b; exact ⟨n z a, b⟩) (mem_zpowers x))
  · obtain ⟨z, a, b⟩ := h x n; exact b (k ⟨a, K.zpow_mem m z⟩).1
  · exact absurd (h _ (fun y ⟨a, b⟩ => by obtain ⟨z, rfl⟩ := mem_zpowers_iff.1 b; exact ⟨fun _ _ => a 0 rfl, b⟩) (mem_zpowers (fun _ => .ofAdd 1 : Fin 2 → Multiplicative (ZMod 2))) 1 rfl) (by simp)
