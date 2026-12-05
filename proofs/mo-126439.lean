import OMAStatements.S_mo_126439
import Mathlib

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_126439.main := by
  intro V _ G d hd hdeg
  have h3 : ∀ w : Fin 4, ((⊤ : SimpleGraph (Fin 4)).neighborSet w).ncard ≤ 3 := by
    intro w
    have hsub : (⊤ : SimpleGraph (Fin 4)).neighborSet w ⊆ Set.univ \ {w} := by
      intro z hz
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.top_adj] at hz
      exact ⟨Set.mem_univ z, fun h => hz (Set.mem_singleton_iff.mp h).symm⟩
    calc ((⊤ : SimpleGraph (Fin 4)).neighborSet w).ncard
        ≤ (Set.univ \ {w} : Set (Fin 4)).ncard := Set.ncard_le_ncard hsub
      _ = 3 := by
        rw [Set.ncard_diff_singleton_of_mem (Set.mem_univ w), Set.ncard_univ, Nat.card_fin]
  have hmap : ∀ (u v : V) (w : G.Walk u v),
      ∃ w' : (G ⊕g (⊤ : SimpleGraph (Fin 4))).Walk (Sum.inl u) (Sum.inl v),
        w'.length = w.length := by
    intro u v w
    induction w with
    | nil => exact ⟨Walk.nil, rfl⟩
    | cons h p ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨Walk.cons (by simpa using h) w', by simp [hw']⟩
  refine ⟨G ⊕g (⊤ : SimpleGraph (Fin 4)), ?_, ?_, ?_⟩
  · rintro (v | w)
    · rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hdeg v
    · rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]
      exact (h3 w).trans hd
  · refine ⟨Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  · intro k C hC
    refine ⟨C.map ⟨Sum.inl, Sum.inl_injective⟩, Finset.card_map _, ?_⟩
    intro u hu v hv huv
    rw [Finset.mem_map] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    obtain ⟨w, hw⟩ := hC u' hu' v' hv' (fun h => huv (by rw [h]))
    obtain ⟨w', hw'⟩ := hmap u' v' w
    exact ⟨w', by rw [hw']; exact hw⟩
