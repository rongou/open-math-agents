import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H2 := by
  intro N A hN hA
  obtain ⟨m, hm⟩ : ∃ m, m = N / 4 := ⟨_, rfl⟩
  rw [← hm]
  have hm4 : 4 * m ≤ N := by omega
  have hmpos : 0 < m := by omega
  refine ⟨fun t ht => by interval_cases t <;> omega, ?_⟩
  have hsub : A ⊆ ((Finset.range 4).biUnion fun t =>
      ((Finset.range m).filter (fun i => t * m + i * 1 ∈ A)).image (fun i => t * m + i * 1)) ∪
        Finset.Ico (4 * m) N := by
    intro a ha
    have haN : a < N := Finset.mem_range.mp (hA ha)
    rw [Finset.mem_union]
    by_cases h : a < 4 * m
    · left
      rw [Finset.mem_biUnion]
      refine ⟨a / m, ?_, ?_⟩
      · rw [Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (by omega)
      · rw [Finset.mem_image]
        refine ⟨a % m, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨Nat.mod_lt _ hmpos, ?_⟩
          simp only [mul_one, Nat.div_add_mod']
          exact ha
        · simp only [mul_one, Nat.div_add_mod']
    · right
      rw [Finset.mem_Ico]
      omega
  calc A.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (∑ t ∈ Finset.range 4, ((Finset.range m).filter (fun i => t * m + i * 1 ∈ A)).card) + 3 := by
      apply add_le_add
      · refine le_trans Finset.card_biUnion_le ?_
        apply Finset.sum_le_sum
        intro t _
        exact Finset.card_image_le
      · rw [Nat.card_Ico]
        omega
