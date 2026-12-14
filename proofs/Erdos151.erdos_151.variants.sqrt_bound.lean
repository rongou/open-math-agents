import FormalConjectures.ErdosProblems.«151»

/-!
The neighborhood and independent-set argument builds on the formal proofs by Genbox
(upstream PR 7) and science-prince (the previous shortest proof).
-/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos151.erdos_151.variants.sqrt_bound := by
  classical
  intro n G
  have bound (s) (hs : n.sqrt ≤ #s) (ht : G.IsCliqueTransversal sᶜ) :
      G.cliqueTransversalNumber ≤ n - n.sqrt :=
    le_trans (csInf_le' ⟨sᶜ, ht, rfl⟩) (by simp [card_compl, Nat.sub_le_sub_left hs])
  by_cases hd : ∃ v, n.sqrt ≤ #(G.neighborFinset v)
  · obtain ⟨v, hv⟩ := hd
    refine bound _ hv fun t ht => ?_
    by_contra! h
    simp at h
    exact G.irrefl (h v (ht.1.2 (by simpa using ht.1.1.insert fun w hw _ => h w hw)
      (subset_insert v t) (by simp)))
  · push Not at hd
    obtain ⟨s, hi, hm⟩ := G.maximumIndepSet_exists
    refine bound s (by
      have := (card_le_card (s := univ) fun w _ => by
        by_contra hw
        simp at hw
        have := hm (insert w s) (by
          simpa using hi.insert fun v hv _ => ⟨(hw v hv).2 ∘ Adj.symm, (hw v hv).2⟩)
        grind [card_insert_eq_ite]).trans
        (card_biUnion_le_card_mul _ _ _ fun v _ => (card_insert_le v _).trans (hd v))
      simp at this
      nlinarith [Nat.sqrt_le n]) ?_
    rintro t ⟨⟨hc, _⟩, ht⟩
    simp
    simp [Set.Pairwise] at hi hc
    grind only [one_lt_card]
