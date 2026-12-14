import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3
/-! Greedy selection of points with distinct lines through each of six anchors. -/

open EuclideanGeometry
open scoped Classical
private lemma line_card (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hs,hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..))) U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u,hu.symm⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3.H1 := by
  classical
  intro S B W cap hBS hB
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro hWS hd
    rcases W.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    let F := fun a : ℝ² => (W.erase w).filter (fun p => p ∈ line[ℝ,a,w])
    have bound (a) (ha : a ∈ B) : (F a).card ≤ 2 := by
      have haw := Finset.disjoint_left.mp hd ha
      have hwa : w ≠ a := fun e => haw (e ▸ hw)
      have hs : insert a (insert w (F a)) ⊆ S.filter (fun p => p ∈ line[ℝ,a,w]) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact Finset.mem_filter.mpr ⟨hBS ha, left_mem_affineSpan_pair ..⟩
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact Finset.mem_filter.mpr ⟨hWS hw, right_mem_affineSpan_pair ..⟩
        obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hWS (Finset.mem_of_mem_erase hm), hl⟩
      have hwF : w ∉ F a := by simp [F]
      have haF : a ∉ F a := fun h => haw (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
      have hc := (Finset.card_le_card hs).trans (line_card S cap a w)
      simp [Finset.card_insert_of_notMem, hwF, haF, Ne.symm hwa] at hc
      omega
    let D := insert w (B.biUnion F)
    have hD : D.card ≤ 13 := by
      have h := Finset.card_biUnion_le (s := B) (t := F)
      have hh := Finset.sum_le_sum bound
      have hh' : (∑ a ∈ B, (F a).card) ≤ 12 := by simpa [hB] using hh
      have hi := Finset.card_insert_le w (B.biUnion F)
      dsimp [D]
      omega
    let V := W \ D
    have vsub : V ⊆ W := Finset.sdiff_subset
    have hwD : w ∈ D := Finset.mem_insert_self ..
    have hwV : w ∉ V := fun h => (Finset.mem_sdiff.mp h).2 hwD
    obtain ⟨U, hu, hc, hinj⟩ := ih V (Finset.ssubset_iff_subset_ne.mpr
      ⟨vsub, fun e => hwV (e ▸ hw)⟩) (vsub.trans hWS) (hd.mono_right vsub)
    refine ⟨insert w U, Finset.insert_subset hw (hu.trans vsub), ?_, ?_⟩
    · have hcov : W ⊆ V ∪ D := by intro p hp; by_cases h : p ∈ D <;> simp [V, hp, h]
      have h := (Finset.card_le_card hcov).trans (Finset.card_union_le ..)
      rw [Finset.card_insert_of_notMem (fun h => hwV (hu h))]
      omega
    · intro a ha
      have sep (p) (hp : p ∈ U) : line[ℝ,a,p] ≠ line[ℝ,a,w] := by
        intro eqL
        have hv := hu hp
        apply (Finset.mem_sdiff.mp hv).2
        apply Finset.mem_insert_of_mem
        apply Finset.mem_biUnion.mpr
        refine ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, vsub hv⟩, ?_⟩⟩
        · rintro rfl
          exact hwV hv
        · rw [← eqL]
          exact right_mem_affineSpan_pair ..
      intro x hx y hy he
      rcases Finset.mem_insert.mp hx with ex | hx <;> rcases Finset.mem_insert.mp hy with ey | hy
      · exact ex.trans ey.symm
      · exact (sep _ hy (ex ▸ he.symm)).elim
      · exact (sep _ hx (ey ▸ he)).elim
      · exact hinj a ha hx hy he
