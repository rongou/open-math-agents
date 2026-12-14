import OMAStatements.S_arxiv_1812_05353

-- Credit: @Oceanswave
/-! Direct proof of `arxiv-1812.05353`: every finite rank-3 graph is strongly regular via automorphism invariance of degrees and common-neighbor counts. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_05353.main := by
  intro V _ G _ ⟨⟨u₀, v₀, h₀⟩, ⟨u₁, v₁, hne₁, h₁⟩, htrans⟩
  have hcn : ∀ {a b c d} (e : G ≃g G), e a = c → e b = d →
      Fintype.card (G.commonNeighbors c d) = Fintype.card (G.commonNeighbors a b) := fun {a b c d} e ha hb =>
    (Fintype.card_congr (Equiv.subtypeEquiv e.toEquiv fun x => by
      simp [SimpleGraph.commonNeighbors, ← ha, ← hb, e.map_adj_iff])).symm
  refine ⟨G.degree u₀, Fintype.card (G.commonNeighbors u₀ v₀), Fintype.card (G.commonNeighbors u₁ v₁),
    ⟨rfl, fun v => ?_, fun v w hvw => ?_, ?_⟩⟩
  · obtain ⟨e, he, _⟩ := htrans u₀ u₀ v v (iff_of_true rfl rfl) (iff_of_false (G.loopless.irrefl u₀) (G.loopless.irrefl v))
    simpa [SimpleGraph.commonNeighbors, G.card_neighborSet_eq_degree] using hcn e he he
  · obtain ⟨e, hv, hw⟩ := htrans u₀ v₀ v w (iff_of_false h₀.ne hvw.ne) (iff_of_true h₀ hvw); exact hcn e hv hw
  · intro v w hne hvw
    obtain ⟨e, hv, hw⟩ := htrans u₁ v₁ v w (iff_of_false hne₁ hne) (iff_of_false h₁ hvw); exact hcn e hv hw
