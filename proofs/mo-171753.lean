import OMAStatements.S_mo_171753
import Mathlib

open Finset OMA.S_mo_171753

theorem OMA.solution : type_of% @OMA.S_mo_171753.main := by
  classical
  intro n F hU
  refine ⟨((univ : Finset (Finset (Fin n) × Option (Fin n))).filter fun p => ∀ t ∈ F, SatisfiesCoHorn t ⟨p.1, p.2⟩).toList.map fun p => ⟨p.1, p.2⟩, fun s => ⟨fun h => ?_, fun hs c hc => ?_⟩⟩
  · by_contra hs
    set W := (univ.filter fun t => t ∈ F ∧ t ⊆ s).sup id
    have hW : ∀ t ∈ F, t ⊆ s → t ⊆ W := fun t ht h => le_sup (f := id) (by simp [ht, h])
    have hF : ∀ t ∈ F, t ⊆ s → W ∈ F := fun t ht h =>
      SupClosed.finsetSup_mem hU ⟨t, by simp [ht, h]⟩ fun u hu => (mem_filter.1 hu).2.1
    have hWs : W ⊆ s := Finset.sup_le fun t ht => (mem_filter.1 ht).2.2
    by_cases hsub : s ⊆ W
    · have := h ⟨univ \ s, none⟩ (List.mem_map.2 ⟨(univ \ s, none), by
        simp
        intro t ht
        left
        by_contra hc
        simp at hc
        exact hs (hWs.antisymm hsub ▸ hF t ht fun x hx => by_contra (hc x · hx)), rfl⟩)
      simp [SatisfiesCoHorn] at this
    · obtain ⟨i, hi, hiW⟩ := not_subset.1 hsub
      have := h ⟨univ \ s, some i⟩ (List.mem_map.2 ⟨(univ \ s, some i), by
        simp
        intro t ht
        by_cases hts : t ⊆ s
        · exact Or.inr ⟨i, rfl, fun h => hiW (hW t ht hts h)⟩
        · obtain ⟨x, h1, h2⟩ := not_subset.1 hts
          exact Or.inl ⟨x, by simpa, h1⟩, rfl⟩)
      simp [SatisfiesCoHorn, hi] at this
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact (mem_filter.1 (mem_toList.1 hp)).2 s hs
