import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R3

-- Step Erdos101.erdos_101.R9.H2.R2.H2.R1.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R2.H2.R1.H3.R3
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H1 has the same text as hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R2.H2.R1.H3.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R9.H2.R2.H2.R1.H3.R2.H1.lean

/-! Greedy packing of centers with disjoint neighborhoods. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R3.H1 := by
  classical
  intro α V T R hTV symm deg
  let N := fun x => V.filter (R x)
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    let reach := (N x).biUnion N
    let B := if (N x).Nonempty then reach else {x}
    have xv := hTV hx
    have xb : x ∈ B := by
      by_cases h : (N x).Nonempty
      · obtain ⟨z, hz⟩ := h
        have hz' := Finset.mem_filter.mp hz
        rw [show B = reach from if_pos ⟨z, hz⟩]
        exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨xv, symm x xv z hz'.1 hz'.2⟩⟩
      · simp [B, h]
    have bound : B.card ≤ 25 := by
      dsimp only [B]
      split
      · calc
          reach.card ≤ ∑ z ∈ N x, (N z).card := Finset.card_biUnion_le
          _ ≤ ∑ _z ∈ N x, 5 := Finset.sum_le_sum fun z hz => deg z (Finset.mem_filter.mp hz).1
          _ ≤ 25 := by simp; have := deg x xv; change (N x).card ≤ 5 at this; omega
      · simp
    have smaller : T \ B ⊂ T := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.sdiff_subset, fun e => (Finset.mem_sdiff.mp (e.symm ▸ hx)).2 xb⟩
    obtain ⟨U, hu, size, sep⟩ := ih _ smaller (Finset.sdiff_subset.trans hTV)
    have fresh : x ∉ U := fun h => (Finset.mem_sdiff.mp (hu h)).2 xb
    have compatible : ∀ y ∈ U, ∀ z ∈ V, R x z → ¬ R y z := by
      intro y hy z hz hxz hyz
      have zn : z ∈ N x := Finset.mem_filter.mpr ⟨hz, hxz⟩
      have yt := Finset.mem_sdiff.mp (hu hy)
      apply yt.2
      rw [show B = reach from if_pos ⟨z, zn⟩]
      exact Finset.mem_biUnion.mpr ⟨z, zn, Finset.mem_filter.mpr
        ⟨hTV yt.1, symm y (hTV yt.1) z hz hyz⟩⟩
    refine ⟨insert x U, Finset.insert_subset hx (hu.trans Finset.sdiff_subset), ?_, ?_⟩
    · have count := Finset.card_sdiff_add_card_inter T B
      have overlap := Finset.card_le_card (Finset.inter_subset_right : T ∩ B ⊆ B)
      rw [Finset.card_insert_of_notMem fresh]
      omega
    · intro a ha b hb hab z hz haz hbz
      rcases Finset.mem_insert.mp ha with ea | au
      · subst a
        rcases Finset.mem_insert.mp hb with eb | bu
        · exact hab eb.symm
        · exact compatible b bu z hz haz hbz
      · rcases Finset.mem_insert.mp hb with eb | bu
        · subst b
          exact compatible a au z hz hbz haz
        · exact sep a au b bu hab z hz haz hbz
