import OMAStatements.S_mo_79198

open SimpleGraph
open scoped BigOperators

namespace OMA.S_mo_79198

lemma girth_sub_one_le_tree_dist {V : Type*} {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.Connected) {u v : V} (he : G.Adj u v) (hne : ¬ T.Adj u v) :
    G.girth - 1 ≤ T.dist u v := by
  obtain ⟨p, hp, hlength⟩ := hT.exists_path_of_dist v u
  have hedge : s(u, v) ∉ (p.mapLe hTG).edges := by
    rw [Walk.edges_mapLe_eq_edges]
    intro hmem
    apply hne
    simpa only [mem_edgeSet] using p.edges_subset_edgeSet hmem
  have hcycle := Path.cons_isCycle ⟨p.mapLe hTG, hp.mapLe hTG⟩ he hedge
  have hbound := girth_le_length hcycle
  rw [Walk.length_cons, Walk.length_mapLe, hlength, SimpleGraph.dist_comm] at hbound
  omega

end OMA.S_mo_79198

open OMA.S_mo_79198

theorem OMA.solution : type_of% @OMA.S_mo_79198.main := by
  classical
  intro V _ G hG
  let _ := Fintype.ofFinite G.edgeSet
  unfold minStretch
  obtain ⟨T₀, hT₀G, hT₀⟩ := hG.exists_isTree_le
  refine (le_csInf_iff'' ?_).2 ?_
  · exact ⟨_, T₀, hT₀G, hT₀, rfl⟩
  rintro _ ⟨T, hTG, hT, rfl⟩
  let _ := Fintype.ofFinite T.edgeSet
  have hsubset : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hTG
  have htreeCard : T.edgeFinset.card = Fintype.card V - 1 := by
    have h := hT.card_edgeFinset
    omega
  have hgraphCard : G.edgeFinset.card = Nat.card G.edgeSet := by
    rw [edgeFinset_card, Nat.card_eq_fintype_card]
  have htreeSum : ∑ e ∈ T.edgeFinset, edgeDistance T e = T.edgeFinset.card := by
    calc
      ∑ e ∈ T.edgeFinset, edgeDistance T e = ∑ _e ∈ T.edgeFinset, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro e
        induction e using Sym2.inductionOn with
        | _ u v =>
          intro he
          change T.dist u v = 1
          rw [dist_eq_one_iff_adj]
          simpa only [mem_edgeFinset, mem_edgeSet] using he
      _ = T.edgeFinset.card := by simp
  have hextraSum : (G.girth - 1) * (G.edgeFinset \ T.edgeFinset).card ≤
      ∑ e ∈ G.edgeFinset \ T.edgeFinset, edgeDistance T e := by
    calc
      _ = ∑ _e ∈ G.edgeFinset \ T.edgeFinset, (G.girth - 1) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro e
        induction e using Sym2.inductionOn with
        | _ u v =>
          intro he
          obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp he
          apply girth_sub_one_le_tree_dist hTG hT.connected
          · simpa only [mem_edgeFinset, mem_edgeSet] using hin
          · simpa only [mem_edgeFinset, mem_edgeSet] using hout
  rw [← Finset.sum_sdiff hsubset, htreeSum]
  rw [Finset.card_sdiff_of_subset hsubset, hgraphCard, htreeCard] at hextraSum
  rw [htreeCard, add_comm]
  exact Nat.add_le_add_right hextraSum _
