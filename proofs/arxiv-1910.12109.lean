import OMAStatements.S_arxiv_1910_12109

open OMA.S_arxiv_1910_12109 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_12109.main := by
  intro V G hd hc f hind
  classical
  let missed (v : V) : Finset (Fin 4) := univ.filter (fun i => ¬ G.Adj v (f i))
  have missed_card (v : V) (hv : ∃ i : Fin 4, G.Adj v (f i)) : (missed v).card ≤ 1 := by
    rw [card_le_one_iff]
    intro i j hi hj
    by_contra hij
    obtain ⟨k, hk⟩ := hv
    exact hc v (f k) (f i) (f j) (f.injective.ne hij) hk
      (by simpa [missed] using hi) (by simpa [missed] using hj)
      (hind k i) (hind k j) (hind i j)
  have no_edge_both (u v : V) (huv : G.Adj u v)
      (hu : ∃ i : Fin 4, G.Adj u (f i)) (hv : ∃ i : Fin 4, G.Adj v (f i)) : False := by
    let common : Finset (Fin 4) := univ \ (missed u ∪ missed v)
    have hmiss := card_union_le (missed u) (missed v)
    have hcard : common.card = 4 - (missed u ∪ missed v).card := by
      simp [common, card_sdiff_of_subset]
    have htwo : 1 < common.card := by
      have hu' := missed_card u hu
      have hv' := missed_card v hv
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp htwo
    have adj_common {k : Fin 4} (hk : k ∈ common) : G.Adj u (f k) ∧ G.Adj v (f k) := by
      simpa [common, missed] using hk
    exact hd u v (f i) (f j) (f.injective.ne hij) huv
      (adj_common hi).1 (adj_common hj).1 (adj_common hi).2 (adj_common hj).2 (hind i j)
  have no_edge_neither (u v : V) (huv : G.Adj u v)
      (hu : ¬ ∃ i : Fin 4, G.Adj u (f i)) (hv : ¬ ∃ i : Fin 4, G.Adj v (f i)) : False := by
    exact hc u v (f 0) (f 1) (f.injective.ne (by decide)) huv
      (fun h => hu ⟨0, h⟩) (fun h => hu ⟨1, h⟩)
      (fun h => hv ⟨0, h⟩) (fun h => hv ⟨1, h⟩) (hind 0 1)
  refine ⟨(fun v => if ∃ i : Fin 4, G.Adj v (f i) then (1 : Fin 2) else 0), fun {u v} huv => ?_⟩
  by_cases hu : ∃ i : Fin 4, G.Adj u (f i) <;> by_cases hv : ∃ i : Fin 4, G.Adj v (f i)
  · exact (no_edge_both u v huv hu hv).elim
  · simp [hu, hv]
  · simp [hu, hv]
  · exact (no_edge_neither u v huv hu hv).elim
