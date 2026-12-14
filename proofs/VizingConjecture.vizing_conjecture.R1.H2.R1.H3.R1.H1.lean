import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1

-- Credit: @Oceanswave

/-!
# Proof of `VizingConjecture.vizing_conjecture.R1.H2.R1.H3.R1.H1`

We prove both halves of `H1`:
1. **Antitonicity of `dominationNumber`**: any dominating set of `G` remains a dominating set
   of any supergraph `G' ≥ G`, so `G'.dominationNumber ≤ G.dominationNumber`. Applying this
   to `G □ H ≤ G' □ H'` immediately yields `(G' □ H').dominationNumber ≤ (G □ H).dominationNumber`.
2. **Domination-edge-critical supergraph completion**: measuring the number of missing directed
   adjacencies `Fintype.card (α × α) - ((Finset.univ : Finset (α × α)).filter (fun p => G.Adj p.1 p.2)).card`,
   every strict supergraph `G₁ > G` strictly reduces this measure. Strong induction on the
   measure therefore produces a supergraph `G' ≥ G` with `G'.dominationNumber = G.dominationNumber`
   such that no strict supergraph `G'' > G'` preserves the domination number; by antitonicity,
   every `G'' > G'` satisfies `G''.dominationNumber < G'.dominationNumber`.
-/

open SimpleGraph

private lemma dominationNumber_antitone {α : Type} [Fintype α] [DecidableEq α]
    {G G' : SimpleGraph α} (hle : G ≤ G') :
    G'.dominationNumber ≤ G.dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber G
  refine (dominationNumber_le_of_isDominating G' D fun v => ?_).trans hcard.le
  rcases hD v with hv | ⟨w, hw, hadj⟩
  · exact Or.inl hv
  · exact Or.inr ⟨w, hw, hle hadj⟩

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1.H1 := by
  classical
  constructor
  · intro α _ _ G
    have hstep : ∀ (m : ℕ) (H : SimpleGraph α),
        Fintype.card (α × α) -
          ((Finset.univ : Finset (α × α)).filter (fun p => H.Adj p.1 p.2)).card = m →
        ∃ G' : SimpleGraph α,
          H ≤ G' ∧ G'.dominationNumber = H.dominationNumber ∧
          ∀ G'' : SimpleGraph α, G' < G'' → G''.dominationNumber < G'.dominationNumber := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro H hm
        by_cases hex : ∃ H₁ : SimpleGraph α, H < H₁ ∧ H₁.dominationNumber = H.dominationNumber
        · obtain ⟨H₁, hlt, hdom⟩ := hex
          let S : Finset (α × α) := Finset.univ.filter (fun p => H.Adj p.1 p.2)
          let S₁ : Finset (α × α) := Finset.univ.filter (fun p => H₁.Adj p.1 p.2)
          have hsub : S ⊆ S₁ := by
            intro p hp
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨Finset.mem_univ p, hlt.le hp.2⟩
          have hne : S ≠ S₁ := by
            intro heq
            apply hlt.ne
            ext u v
            have hmem : (u, v) ∈ S ↔ (u, v) ∈ S₁ := by rw [heq]
            simp only [S, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact hmem
          have hssub : S ⊂ S₁ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
          have hcard_lt : S.card < S₁.card := Finset.card_lt_card hssub
          have hcard_le : S₁.card ≤ Fintype.card (α × α) := Finset.card_le_univ S₁
          have hm' : Fintype.card (α × α) - S₁.card < m := by
            change Fintype.card (α × α) - S.card = m at hm
            omega
          obtain ⟨G', hH₁G', hG'dom, hG'crit⟩ := ih (Fintype.card (α × α) - S₁.card) hm' H₁ rfl
          exact ⟨G', hlt.le.trans hH₁G', hG'dom.trans hdom, hG'crit⟩
        · refine ⟨H, le_rfl, rfl, fun G'' hHG'' => ?_⟩
          have hle : G''.dominationNumber ≤ H.dominationNumber :=
            dominationNumber_antitone hHG''.le
          have hneq : G''.dominationNumber ≠ H.dominationNumber :=
            fun heq => hex ⟨G'', hHG'', heq⟩
          omega
    exact hstep _ G rfl
  · intro α β _ _ _ _ G G' H H' hGG' hHH'
    refine dominationNumber_antitone (G := G □ H) (G' := G' □ H') ?_
    intro u v hadj
    rw [boxProd_adj] at hadj ⊢
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hGG' h1, h2⟩
    · exact Or.inr ⟨hHH' h1, h2⟩
