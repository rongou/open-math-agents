import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2
open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2.H2 := by
  intro N A hN hA
  refine ⟨fun r hr => by omega, ?_⟩
  have hsub : A ⊆ ((range 3).biUnion (fun r =>
      ((range (N / 3)).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3)))
        ∪ Ico (N / 3 * 3) N := by
    intro x hx
    have hxN : x < N := mem_range.1 (hA hx)
    rw [mem_union]
    by_cases h : x / 3 < N / 3
    · left
      have hx' : x % 3 + x / 3 * 3 = x := by omega
      rw [mem_biUnion]
      refine ⟨x % 3, mem_range.2 (Nat.mod_lt _ (by norm_num)), ?_⟩
      refine mem_image.2 ⟨x / 3, mem_filter.2 ⟨mem_range.2 h, ?_⟩, hx'⟩
      show x % 3 + x / 3 * 3 ∈ A
      rw [hx']
      exact hx
    · right
      rw [mem_Ico]
      omega
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : ((range 3).biUnion (fun r =>
      ((range (N / 3)).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3))).card
        ≤ ∑ r ∈ range 3, ((range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card :=
    card_biUnion_le.trans (sum_le_sum (fun r _ => card_image_le))
  have h3 : (Ico (N / 3 * 3) N).card ≤ 2 := by
    rw [Nat.card_Ico]
    omega
  omega
