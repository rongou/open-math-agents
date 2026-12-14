import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2.H1 := by
  classical
  intro U A p d hp hd hsize
  induction U using Finset.strongInductionOn generalizing A with
  | _ U ih =>
    have hpos : 0 < (A.card : ℝ) := lt_of_le_of_lt (by positivity) hsize
    have hne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
    by_cases h : ∀ L ∈ A, ∀ i,
        d < ((A.filter (fun M => ∃ j, p M j = p L i)).card : ℝ)
    · exact ⟨A, Finset.Subset.rfl, hne, h⟩
    push_neg at h
    obtain ⟨L, hL, i, hlow⟩ := h
    let x := p L i
    let hit := fun M => ∃ j, p M j = x
    let C := A.filter (fun M => ¬ hit M)
    have hx : x ∈ U := hp L hL i
    have hsplit : ((A.filter hit).card : ℝ) + C.card = A.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) hit
    have herase : ((U.erase x).card : ℝ) + 1 = U.card := by
      exact_mod_cast Finset.card_erase_add_one hx
    change ((A.filter hit).card : ℝ) ≤ d at hlow
    have hsmall : d * ((U.erase x).card : ℝ) < C.card := by
      nlinarith [congrArg (fun t : ℝ => d * t) herase]
    have hmarks : ∀ M ∈ C, ∀ j, p M j ∈ U.erase x := by
      intro M hM j
      obtain ⟨hMA, hmiss⟩ := Finset.mem_filter.mp hM
      exact Finset.mem_erase.mpr ⟨fun he => hmiss ⟨j, he⟩, hp M hMA j⟩
    obtain ⟨B, hBC, hB, hdeg⟩ := ih _ (Finset.erase_ssubset hx) C hmarks hsmall
    exact ⟨B, hBC.trans (Finset.filter_subset _ _), hB, hdeg⟩
