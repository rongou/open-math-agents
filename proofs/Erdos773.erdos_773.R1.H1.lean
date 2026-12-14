import OMAReductions.R_Erdos773_erdos_773_R1
open Finset

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos773_erdos_773_R1.H1 := by
  intro M N hMN
  constructor
  · unfold maxSidonSubsetCard
    apply sup_mono
    intro B hB
    simp only [mem_filter, mem_powerset] at hB ⊢
    exact ⟨hB.1.trans (image_subset_image (Icc_subset_Icc le_rfl hMN)), hB.2⟩
  · intro A hA hS
    have hinj : Set.InjOn (fun n : ℕ => n ^ 2) A := fun x _ y _ h =>
      Nat.pow_left_injective (by norm_num : 2 ≠ 0) h
    rw [← card_image_of_injOn hinj]
    unfold maxSidonSubsetCard
    apply le_sup (f := card)
    simp only [mem_filter, mem_powerset]
    refine ⟨image_subset_image hA, ?_⟩
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
    simp only [coe_image, Set.mem_image, mem_coe] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a, ha, rfl⟩ := hi₁
    obtain ⟨c, hc, rfl⟩ := hj₁
    obtain ⟨b, hb, rfl⟩ := hi₂
    obtain ⟨d, hd, rfl⟩ := hj₂
    rcases hS a ha b hb c hc d hd h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by rw [h1], by rw [h2]⟩
    · right; exact ⟨by rw [h1], by rw [h2]⟩
