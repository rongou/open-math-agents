import OMAStatements.S_mo_364121

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_364121.main := by
  intro n ω p G hn hω hp hE hbound
  set U : Finset (Finset (Fin n)) := Finset.univ.powersetCard ω
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    have hcard : U.card = Nat.choose n ω := by
      simp [U, Finset.card_powersetCard]
    rw [hcard]
    exact_mod_cast Nat.choose_pos hω
  set bad : Finset (Finset (Fin n)) :=
    U.filter (fun W => ¬ OMA.S_mo_364121.IsEdgeResolving G W)
  have hsub : bad ⊆ G.edgeFinset.offDiag.biUnion
      (fun e => U.filter (fun W => ¬ OMA.S_mo_364121.distinguishes G W e.1 e.2)) := by
    intro W hW
    simp only [bad, Finset.mem_filter, OMA.S_mo_364121.IsEdgeResolving, not_forall] at hW
    rcases hW with ⟨hWU, e₁, he₁, e₂, he₂, hne, hnd⟩
    rw [Finset.mem_biUnion]
    exact ⟨(e₁, e₂), Finset.mem_offDiag.mpr ⟨he₁, he₂, hne⟩,
      Finset.mem_filter.mpr ⟨hWU, hnd⟩⟩
  have hbad_le : (bad.card : ℝ) ≤
      ∑ e ∈ G.edgeFinset.offDiag,
        ((U.filter (fun W => ¬ OMA.S_mo_364121.distinguishes G W e.1 e.2)).card : ℝ) := by
    have h1 : bad.card ≤ ∑ e ∈ G.edgeFinset.offDiag,
        (U.filter (fun W => ¬ OMA.S_mo_364121.distinguishes G W e.1 e.2)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast h1
  have hterm : ∀ e ∈ G.edgeFinset.offDiag,
      ((U.filter (fun W => ¬ OMA.S_mo_364121.distinguishes G W e.1 e.2)).card : ℝ) ≤
        (U.card : ℝ) / ((n : ℝ) ^ 4 * p ^ 2) := by
    intro e he
    rcases Finset.mem_offDiag.mp he with ⟨he₁, he₂, hne⟩
    have h := hbound e.1 he₁ e.2 he₂ hne
    rw [div_le_iff₀ hU_pos] at h
    calc ((U.filter (fun W => ¬ OMA.S_mo_364121.distinguishes G W e.1 e.2)).card : ℝ)
        ≤ 1 / ((n : ℝ) ^ 4 * p ^ 2) * (U.card : ℝ) := h
      _ = (U.card : ℝ) / ((n : ℝ) ^ 4 * p ^ 2) := by ring
  have hsum_le : (bad.card : ℝ) ≤
      (G.edgeFinset.offDiag.card : ℝ) * ((U.card : ℝ) / ((n : ℝ) ^ 4 * p ^ 2)) := by
    calc (bad.card : ℝ)
        ≤ ∑ e ∈ G.edgeFinset.offDiag,
            ((U.filter (fun W => ¬ OMA.S_mo_364121.distinguishes G W e.1 e.2)).card : ℝ) := hbad_le
      _ ≤ ∑ _e ∈ G.edgeFinset.offDiag, ((U.card : ℝ) / ((n : ℝ) ^ 4 * p ^ 2)) :=
            Finset.sum_le_sum hterm
      _ = (G.edgeFinset.offDiag.card : ℝ) * ((U.card : ℝ) / ((n : ℝ) ^ 4 * p ^ 2)) := by
            simp
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 4 * p ^ 2 := by
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hoff_lt : (G.edgeFinset.offDiag.card : ℝ) < (n : ℝ) ^ 4 * p ^ 2 := by
    have hoff_eq : G.edgeFinset.offDiag.card = G.edgeFinset.card * (G.edgeFinset.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [hoff_eq]
    rcases Nat.eq_zero_or_pos G.edgeFinset.card with hm0 | hmpos
    · rw [hm0]
      simpa using hden_pos
    · have hm1 : ((G.edgeFinset.card * (G.edgeFinset.card - 1) : ℕ) : ℝ) < (G.edgeFinset.card : ℝ) ^ 2 := by
        have hnat : G.edgeFinset.card * (G.edgeFinset.card - 1) < G.edgeFinset.card * G.edgeFinset.card :=
          Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hmpos Nat.one_pos) hmpos
        have hcast : ((G.edgeFinset.card * (G.edgeFinset.card - 1) : ℕ) : ℝ) <
            ((G.edgeFinset.card * G.edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [sq, Nat.cast_mul] using hcast
      have hm2 : (G.edgeFinset.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 * p ^ 2 := by
        have hsq : (G.edgeFinset.card : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2 * p) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hE 2
        linarith [show ((n : ℝ) ^ 2 * p) ^ 2 = (n : ℝ) ^ 4 * p ^ 2 by ring]
      exact lt_of_lt_of_le hm1 hm2
  have hbad_lt : (bad.card : ℝ) < (U.card : ℝ) := by
    have hmul : (G.edgeFinset.offDiag.card : ℝ) * ((U.card : ℝ) / ((n : ℝ) ^ 4 * p ^ 2)) <
        ((n : ℝ) ^ 4 * p ^ 2) * ((U.card : ℝ) / ((n : ℝ) ^ 4 * p ^ 2)) :=
      mul_lt_mul_of_pos_right hoff_lt (div_pos hU_pos hden_pos)
    have hcancel : ((n : ℝ) ^ 4 * p ^ 2) * ((U.card : ℝ) / ((n : ℝ) ^ 4 * p ^ 2)) = (U.card : ℝ) :=
      mul_div_cancel₀ _ (ne_of_gt hden_pos)
    linarith
  have hbad_lt_nat : bad.card < U.card := by exact_mod_cast hbad_lt
  have hne_sdiff : (U \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub2 : U ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub2) (not_le.mpr hbad_lt_nat)
  rcases hne_sdiff with ⟨W, hW⟩
  rw [Finset.mem_sdiff] at hW
  rcases hW with ⟨hWU, hWnb⟩
  refine ⟨W, (Finset.mem_powersetCard.mp hWU).2, ?_⟩
  by_contra hnot
  exact hWnb (Finset.mem_filter.mpr ⟨hWU, hnot⟩)
