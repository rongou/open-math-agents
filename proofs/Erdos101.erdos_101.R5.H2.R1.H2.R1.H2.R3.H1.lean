import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3.H1 := by
  classical
  intro W f
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro bound
    rcases W.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, by simp⟩
    let F := fun i : Fin 3 => W.filter (fun v => f i v = f i a)
    let E := fun i : Fin 3 => (F i).erase a
    have hE (i : Fin 3) : (E i).card ≤ 3 := by
      have hm : a ∈ F i := Finset.mem_filter.mpr ⟨ha, rfl⟩
      have hc := Finset.card_erase_add_one hm
      have hb : (F i).card ≤ 4 := bound i (f i a)
      dsimp [E]
      omega
    let B := insert a (E 0 ∪ E 1 ∪ E 2)
    have hB : B.card ≤ 10 := by
      have h := Finset.card_insert_le a (E 0 ∪ E 1 ∪ E 2)
      have h01 := Finset.card_union_le (E 0) (E 1)
      have h012 := Finset.card_union_le (E 0 ∪ E 1) (E 2)
      dsimp only [B]
      have := hE 0
      have := hE 1
      have := hE 2
      omega
    have haB : a ∈ B := Finset.mem_insert_self ..
    have hEW (i : Fin 3) : E i ⊆ W :=
      (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
    have hBW : B ⊆ W := Finset.insert_subset ha
      (Finset.union_subset (Finset.union_subset (hEW 0) (hEW 1)) (hEW 2))
    have hsub : W \ B ⊆ W := Finset.sdiff_subset
    have hlt : W \ B ⊂ W := by
      refine ⟨hsub, fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h ha)).2 haB
    obtain ⟨T, hT, hc, hi⟩ := ih _ hlt (by
      intro i x
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (bound i x))
    have hna : a ∉ T := fun h => (Finset.mem_sdiff.mp (hT h)).2 haB
    refine ⟨insert a T, Finset.insert_subset ha (hT.trans hsub), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hna]
      have := Finset.card_sdiff_add_card_eq_card hBW
      omega
    · intro i
      rw [Finset.coe_insert, Set.injOn_insert hna]
      refine ⟨hi i, ?_⟩
      rintro ⟨v, hv, heq⟩
      obtain ⟨hvW, hvB⟩ := Finset.mem_sdiff.mp (hT hv)
      apply hvB
      by_cases hva : v = a
      · simpa [hva] using haB
      have hvE : v ∈ E i := Finset.mem_erase.mpr ⟨hva, Finset.mem_filter.mpr ⟨hvW, heq⟩⟩
      fin_cases i <;> simp_all [B, Finset.mem_union]
