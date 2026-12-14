import OMAReductions.R_arxiv_2610_41977_R1

-- Step arxiv-2610.41977.R1.H2: clique number of the categorical product is the minimum (projections plus a diagonal clique); an edgeless graph has OR-capacity <= 1.
-- uses clique_mono from the reduction file by @artnoage (reductions/arxiv-2610.41977.R1.lean)

namespace F2Cap

open SimpleGraph OMA.S_arxiv_2610_41977 OMA.R_arxiv_2610_41977_R1

theorem h2 : OMA.R_arxiv_2610_41977_R1.H2 := by
  refine ⟨fun n m G H => ?_, fun n G hcap => ?_⟩
  · classical
    apply le_antisymm
    · apply le_min
      · exact clique_mono ({ toFun := fun v => v.1, map_rel' := fun h => h.1 } :
          categoricalProduct G H →g G)
      · exact clique_mono ({ toFun := fun v => v.2, map_rel' := fun h => h.2 } :
          categoricalProduct G H →g H)
    · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
      obtain ⟨t, ht⟩ := H.exists_isNClique_cliqueNum
      obtain ⟨s', hs's, hs'c⟩ := Finset.exists_subset_card_eq
        (show min G.cliqueNum H.cliqueNum ≤ s.card by rw [hs.card_eq]; exact min_le_left _ _)
      obtain ⟨t', ht't, ht'c⟩ := Finset.exists_subset_card_eq
        (show min G.cliqueNum H.cliqueNum ≤ t.card by rw [ht.card_eq]; exact min_le_right _ _)
      let e1 : Fin (min G.cliqueNum H.cliqueNum) ≃ s' :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs'c)).symm
      let e2 : Fin (min G.cliqueNum H.cliqueNum) ≃ t' :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact ht'c)).symm
      let φ : Fin (min G.cliqueNum H.cliqueNum) → Fin n × Fin m :=
        fun i => ((e1 i : Fin n), (e2 i : Fin m))
      have hφ : Function.Injective φ := by
        intro i j hij
        have h1 : (e1 i : Fin n) = e1 j := congrArg Prod.fst hij
        exact e1.injective (Subtype.ext h1)
      have hcl : (categoricalProduct G H).IsClique
          ((Finset.univ.image φ : Finset (Fin n × Fin m)) : Set (Fin n × Fin m)) := by
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_image] at hx hy
        obtain ⟨i, -, rfl⟩ := hx
        obtain ⟨j, -, rfl⟩ := hy
        have hij : i ≠ j := fun h => hxy (congrArg φ h)
        refine ⟨?_, ?_⟩
        · exact hs.isClique (hs's (e1 i).2) (hs's (e1 j).2)
            (fun h => hij (e1.injective (Subtype.ext h)))
        · exact ht.isClique (ht't (e2 i).2) (ht't (e2 j).2)
            (fun h => hij (e2.injective (Subtype.ext h)))
      have hle := SimpleGraph.IsClique.card_le_cliqueNum (tc := hcl)
      rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_fin] at hle
      exact hle
  · by_contra hlt
    have hlt' : G.cliqueNum < 2 := lt_of_not_ge hlt
    have hnoedge : ∀ u v, ¬ G.Adj u v := by
      intro u v huv
      have h2 : G.IsClique (({u, v} : Finset (Fin n)) : Set (Fin n)) := by
        rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.mpr (fun _ => huv)
      have := SimpleGraph.IsClique.card_le_cliqueNum (tc := h2)
      rw [Finset.card_pair huv.ne] at this
      omega
    have hle : orCapacity G ≤ 1 := by
      unfold orCapacity
      apply csSup_le
      · exact ⟨_, 1, Nat.one_pos, rfl⟩
      · rintro c ⟨r, hr, rfl⟩
        have hcl : (orPower G r).cliqueNum ≤ 1 := by
          obtain ⟨s, hs⟩ := (orPower G r).exists_isNClique_cliqueNum
          rw [← hs.card_eq, Finset.card_le_one]
          intro a ha b hb
          by_contra hab
          have hadj := hs.isClique ha hb hab
          obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hadj
          exact hnoedge _ _ hi
        calc ((orPower G r).cliqueNum : ℝ) ^ (1 / (r : ℝ)) ≤ (1 : ℝ) ^ (1 / (r : ℝ)) :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcl) (by positivity)
          _ = 1 := Real.one_rpow _
    linarith

end F2Cap

theorem OMA.solution : OMA.R_arxiv_2610_41977_R1.H2 := F2Cap.h2
