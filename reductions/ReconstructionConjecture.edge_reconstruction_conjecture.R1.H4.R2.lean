import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1

/-!
Reduction `ReconstructionConjecture.edge_reconstruction_conjecture.R1.H4.R2` of the sparse
non-regular frontier `H4` of the edge reconstruction conjecture.

Eliminates all graphs with a universal vertex (`Δ(G) = |V| - 1`), all graphs with maximum degree
at most 2 (paths `P_n`), all 4-vertex graphs, and all 4-edge graphs (the 5-vertex fork), forcing
`5 ≤ |V|`, `5 ≤ |E(G)|`, and `3 ≤ Δ(G) ≤ |V| - 2`. Splits the remaining frontier into minimum
degree 1 (`H1`) and minimum degree at least 2 (`H2`).
-/

-- Reduction ReconstructionConjecture.edge_reconstruction_conjecture.R1.H4.R2 of step ReconstructionConjecture.edge_reconstruction_conjecture.R1.H4
-- Credit: @danwahl

namespace OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R2

open Classical SimpleGraph ReconstructionConjecture

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma ncard_neighborSet_eq_degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card' (G.neighborSet v)]
  simp [Set.toFinset_card]

private lemma edgeFinset_card_induce_compl {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e => v ∉ e)
  have h1 : (G.edgeFinset.filter fun e => v ∉ e).card = (G.induce ({v}ᶜ : Set V)).edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        rw [Finset.mem_filter, mem_edgeFinset, Sym2.map_mk, mem_edgeSet]
        refine ⟨he, ?_⟩
        intro hv
        simp only [Sym2.mem_iff] at hv
        rcases hv with h | h
        · exact a.2 h.symm
        · exact b.2 h.symm
    · intro e1 _ e2 _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
        have ha : a ∈ ({v}ᶜ : Set V) := fun h => he.2 (by rw [Set.mem_singleton_iff.mp h]; exact Sym2.mem_mk_left _ _)
        have hb : b ∈ ({v}ᶜ : Set V) := fun h => he.2 (by rw [Set.mem_singleton_iff.mp h]; exact Sym2.mem_mk_right _ _)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        rw [mem_edgeFinset, mem_edgeSet]
        exact he.1
  have h2 : (G.edgeFinset.filter fun e => ¬ v ∉ e).card = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, not_not]
      exact ⟨(G.mem_neighborFinset v w).mp hw, Sym2.mem_mk_left _ _⟩
    · intro w1 hw1 w2 hw2 heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact ((G.ne_of_adj ((G.mem_neighborFinset v w2).mp hw2)) h).elim
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, not_not] at he
        rcases Sym2.mem_iff.mp he.2 with hva | hvb
        · subst a; exact ⟨b, (G.mem_neighborFinset v b).mpr he.1, rfl⟩
        · subst b; exact ⟨a, (G.mem_neighborFinset v a).mpr he.1.symm, Sym2.eq_swap⟩
  rw [← h1, ← h2]
  exact hpart

private lemma iso_edgeFinset_card_eq {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  refine Finset.card_bij (fun s _ => Sym2.map e s) ?_ ?_ ?_
  · intro s hs
    induction s using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at hs
      rw [mem_edgeFinset, Sym2.map_mk, mem_edgeSet]
      exact e.map_rel_iff.mpr hs
  · intro s1 _ s2 _ h
    exact Sym2.map.injective e.injective h
  · intro s hs
    induction s using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at hs
      refine ⟨s(e.symm a, e.symm b), ?_, ?_⟩
      · rw [mem_edgeFinset, mem_edgeSet]
        exact e.symm.map_rel_iff.mpr hs
      · simp
  
private lemma edgeFinset_card_eq_of_edgeHypo {V : Type} [Fintype V] {G H : SimpleGraph V}
    (hE : EdgeHypomorphic G H) : G.edgeFinset.card = H.edgeFinset.card := by
  obtain ⟨σ, _⟩ := hE
  rw [← G.card_edgeSet, ← H.card_edgeSet]
  exact Fintype.card_congr σ

private lemma degree_eq_of_hypo {V : Type} [Fintype V] {G H : SimpleGraph V}
    (hE : EdgeHypomorphic G H) (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty (G.induce ({v}ᶜ : Set V) ≃g H.induce ({σ v}ᶜ : Set V)))
    (v : V) : G.degree v = H.degree (σ v) := by
  have h1 := edgeFinset_card_induce_compl G v
  have h2 := edgeFinset_card_induce_compl H (σ v)
  have h3 := edgeFinset_card_eq_of_edgeHypo hE
  obtain ⟨φ⟩ := hσ v
  have h4 := iso_edgeFinset_card_eq φ
  have h4' : (G.induce ({v}ᶜ : Set V)).edgeFinset.card = (H.induce ({σ v}ᶜ : Set V)).edgeFinset.card := by
    convert h4
  omega

private lemma iso_of_universal_vertex {V : Type} [Fintype V] {G H : SimpleGraph V}
    (hE : EdgeHypomorphic G H) (hV : Hypomorphic G H)
    (v : V) (hv : G.degree v = Fintype.card V - 1) : Nonempty (G ≃g H) := by
  obtain ⟨σ, hσ⟩ := hV
  have hdv : H.degree (σ v) = Fintype.card V - 1 := by
    rw [← degree_eq_of_hypo hE σ hσ v, hv]
  have hG_univ : ∀ x : V, x ≠ v → G.Adj v x := by
    intro x hxv
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v z).mp hz)).symm, Finset.mem_univ z⟩
    have heq : G.neighborFinset v = Finset.univ.erase v :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        omega)
    exact (G.mem_neighborFinset v x).mp (heq.symm ▸ Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩)
  have hH_univ : ∀ y : V, y ≠ σ v → H.Adj (σ v) y := by
    intro y hyv
    have hsub : H.neighborFinset (σ v) ⊆ Finset.univ.erase (σ v) := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset (σ v) z).mp hz)).symm, Finset.mem_univ z⟩
    have heq : H.neighborFinset (σ v) = Finset.univ.erase (σ v) :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [H.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ (σ v)), Finset.card_univ]
        omega)
    exact (H.mem_neighborFinset (σ v) y).mp (heq.symm ▸ Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ y⟩)
  obtain ⟨φ⟩ := hσ v
  let toFun : V → V := fun x => if hx : x = v then σ v else (φ ⟨x, hx⟩).1
  let invFun : V → V := fun y => if hy : y = σ v then v else (φ.symm ⟨y, hy⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hx : x = v
    · subst hx; simp [toFun, invFun]
    · have hne : (φ ⟨x, hx⟩).1 ≠ σ v := (φ ⟨x, hx⟩).2
      simp only [toFun, hx, ↓reduceDIte, invFun, hne]
      exact congrArg Subtype.val (φ.symm_apply_apply ⟨x, hx⟩)
  have hright : Function.RightInverse invFun toFun := by
    intro y
    by_cases hy : y = σ v
    · subst hy; simp [toFun, invFun]
    · have hne : (φ.symm ⟨y, hy⟩).1 ≠ v := (φ.symm ⟨y, hy⟩).2
      simp only [invFun, hy, ↓reduceDIte, toFun, hne]
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)
  refine ⟨{ toEquiv := ⟨toFun, invFun, hleft, hright⟩, map_rel_iff' := ?_ }⟩
  intro a b
  dsimp only [Equiv.coe_fn_mk, toFun]
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb; simp
  · subst ha
    have hne : (φ ⟨b, hb⟩).1 ≠ σ a := (φ ⟨b, hb⟩).2
    simp only [↓reduceDIte, hb]
    exact iff_of_true (hH_univ _ hne) (hG_univ b hb)
  · subst hb
    have hne : (φ ⟨a, ha⟩).1 ≠ σ b := (φ ⟨a, ha⟩).2
    simp only [ha, ↓reduceDIte]
    exact iff_of_true (hH_univ _ hne).symm (hG_univ a ha).symm
  · simp only [ha, hb, ↓reduceDIte]
    exact φ.map_rel_iff

private lemma connected_card_edges_ge {V : Type} [Fintype V] (G : SimpleGraph V)
    (hC : G.Connected) : Fintype.card V - 1 ≤ G.edgeFinset.card := by
  -- Strong induction on G.edgeFinset.card: if G has a cycle, deleting an edge keeps G connected
  generalize hm : G.edgeFinset.card = m
  induction m using Nat.strongRecOn generalizing G with
  | ind m ih =>
    by_cases hacyc : G.IsAcyclic
    · have hT : G.IsTree := ⟨hC, hacyc⟩
      have hcard := hT.card_edgeFinset
      omega
    · rw [SimpleGraph.IsAcyclic] at hacyc
      push Not at hacyc
      obtain ⟨v, c, hc⟩ := hacyc
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | @cons _ u _ hvu p =>
        let e : Sym2 V := s(v, u)
        let G' : SimpleGraph V := G.deleteEdges {e}
        have he_mem : e ∈ G.edgeFinset := (G.mem_edgeFinset).mpr hvu
        have hG'_card : G'.edgeFinset.card = G.edgeFinset.card - 1 := by
          have hsub : G'.edgeFinset = G.edgeFinset.erase e := by
            ext s
            simp only [G', mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
              Set.mem_singleton_iff, Finset.mem_erase]
            tauto
          rw [hsub, Finset.card_erase_of_mem he_mem]
        have hpos : 1 ≤ G.edgeFinset.card := Finset.card_pos.mpr ⟨e, he_mem⟩
        -- The remainder walk p from u to v does not use e = s(v, u) (since cons hvu p is a cycle, hence a trail)
        have hp_no_e : e ∉ p.edges := by
          have hnd := hc.edges_nodup
          rw [Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hp_G' : G'.Reachable u v := by
          have hlift : ∀ {a b : V} (q : G.Walk a b), e ∉ q.edges → G'.Reachable a b := by
            intro a b q hq
            induction q with
            | nil => exact Reachable.refl _
            | @cons x y z hxy r ihq =>
              rw [Walk.edges_cons, List.mem_cons, not_or] at hq
              have hxy' : G'.Adj x y := deleteEdges_adj.mpr ⟨hxy, fun h => hq.1 (Set.mem_singleton_iff.mp h).symm⟩
              exact (Adj.reachable hxy').trans (ihq hq.2)
          exact hlift p hp_no_e
        have hC' : G'.Connected := by
          refine { preconnected := fun a b => ?_, nonempty := hC.nonempty }
          obtain ⟨q⟩ := hC a b
          induction q with
          | nil => exact Reachable.refl _
          | @cons x y z hxy r ihq =>
            by_cases hxe : s(x, y) = e
            · rw [Sym2.eq_iff] at hxe
              rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hp_G'.symm.trans ihq
              · exact hp_G'.trans ihq
            · exact (Adj.reachable (show G'.Adj x y from deleteEdges_adj.mpr ⟨hxy, fun h => hxe (Set.mem_singleton_iff.mp h)⟩)).trans ihq
        have hrec := ih G'.edgeFinset.card (by omega) G' hC' (by convert rfl)
        omega

private lemma connected_induce_compl_of_deg_one {V : Type} [Fintype V] (G : SimpleGraph V)
    (hC : G.Connected) (v₀ : V) (hv₀ : G.degree v₀ = 1) (hV : 2 ≤ Fintype.card V) :
    (G.induce ({v₀}ᶜ : Set V)).Connected := by
  have hne : Nonempty ({v₀}ᶜ : Set V) := by
    have hpos : 0 < (Finset.univ.erase v₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩⟩
  refine { preconnected := fun a b => ?_, nonempty := hne }
  obtain ⟨q0⟩ := hC a.1 b.1
  let q := q0.bypass
  have hqp : q.IsPath := q0.bypass_isPath
  have hv_not_mem : v₀ ∉ q.support := by
    intro hmem
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    have hi0 : i ≠ 0 := by
      intro h0; rw [h0, Walk.getVert_zero] at hi_eq; exact a.2 hi_eq
    have hil : i ≠ q.length := by
      intro hl; rw [hl, Walk.getVert_length] at hi_eq; exact b.2 hi_eq
    have hprev : G.Adj v₀ (q.getVert (i - 1)) := by
      have := q.adj_getVert_succ (show i - 1 < q.length by omega)
      rw [show i - 1 + 1 = i by omega, hi_eq] at this; exact this.symm
    have hnext : G.Adj v₀ (q.getVert (i + 1)) := by
      have := q.adj_getVert_succ (show i < q.length by omega)
      rw [hi_eq] at this; exact this
    have hne_nb : q.getVert (i - 1) ≠ q.getVert (i + 1) := by
      intro heq
      have hnd := hqp.support_nodup
      have hlen_s : q.support.length = q.length + 1 := q.length_support
      have h1 : q.support[i - 1]'(by omega) = q.getVert (i - 1) := (Walk.getVert_eq_support_getElem q (by omega)).symm
      have h2 : q.support[i + 1]'(by omega) = q.getVert (i + 1) := (Walk.getVert_eq_support_getElem q (by omega)).symm
      have h12 : q.support[(⟨i - 1, by omega⟩ : Fin q.support.length).val] =
          q.support[(⟨i + 1, by omega⟩ : Fin q.support.length).val] := by simpa [h1, h2] using heq
      have hinj := List.nodup_iff_injective_getElem.mp hnd h12
      have : i - 1 = i + 1 := congrArg Fin.val hinj
      omega
    have hsub : ({q.getVert (i - 1), q.getVert (i + 1)} : Finset V) ⊆ G.neighborFinset v₀ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [G.mem_neighborFinset]; rcases hz with rfl | rfl; exact hprev; exact hnext
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne_nb, G.card_neighborFinset_eq_degree, hv₀] at hcard
    omega
  -- Lift q to G.induce {v₀}ᶜ
  have hlift : ∀ {x y : V} (r : G.Walk x y) (hx : x ≠ v₀) (hy : y ≠ v₀),
      v₀ ∉ r.support → (G.induce ({v₀}ᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y r
    induction r with
    | nil => intro hx hy _; exact Reachable.refl _
    | @cons x y z hxy r ih =>
      intro hx hz hnot
      rw [Walk.support_cons, List.mem_cons, not_or] at hnot
      have hy : y ≠ v₀ := fun h => hnot.2 (h ▸ r.start_mem_support)
      have hadj : (G.induce ({v₀}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      exact (Adj.reachable hadj).trans (ih hy hz hnot.2)
  exact hlift q a.2 b.2 hv_not_mem

private lemma connected_H_of_leaf {V : Type} [Fintype V] {G H : SimpleGraph V}
    (hV : 2 ≤ Fintype.card V) (hC : G.Connected)
    (hE : EdgeHypomorphic G H) (hHypo : Hypomorphic G H)
    (v₀ : V) (hv₀ : G.degree v₀ = 1) : H.Connected := by
  obtain ⟨σ, hσ⟩ := hHypo
  have hGC : (G.induce ({v₀}ᶜ : Set V)).Connected :=
    connected_induce_compl_of_deg_one G hC v₀ hv₀ hV
  obtain ⟨φ⟩ := hσ v₀
  have hHC : (H.induce ({σ v₀}ᶜ : Set V)).Connected := by
    refine { preconnected := fun x y => ?_, nonempty := ⟨φ hGC.nonempty.some⟩ }
    obtain ⟨p⟩ := hGC (φ.symm x) (φ.symm y)
    have hmap : (H.induce ({σ v₀}ᶜ : Set V)).Walk (φ (φ.symm x)) (φ (φ.symm y)) := p.map φ.toHom
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at hmap
    exact ⟨hmap⟩
  have hdeg : H.degree (σ v₀) = 1 := by
    rw [← degree_eq_of_hypo hE σ hσ v₀, hv₀]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree, hdeg]; omega : 0 < (H.neighborFinset (σ v₀)).card)
  have hvw : H.Adj (σ v₀) w := (H.mem_neighborFinset (σ v₀) w).mp hw
  have hw_ne : w ≠ σ v₀ := (H.ne_of_adj hvw).symm
  have hreach_all : ∀ x : V, H.Reachable (σ v₀) x := by
    intro x
    by_cases hx : x = σ v₀
    · subst hx; exact Reachable.refl _
    · obtain ⟨p⟩ := hHC ⟨w, hw_ne⟩ ⟨x, hx⟩
      have hwx : H.Reachable w x := ⟨p.map (Embedding.induce ({σ v₀}ᶜ : Set V)).toHom⟩
      exact (Adj.reachable hvw).trans hwx
  exact { preconnected := fun a b => (hreach_all a).symm.trans (hreach_all b), nonempty := ⟨σ v₀⟩ }

private lemma path_iso_of_connected_deg_le_two {V : Type} [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) (hC : G.Connected)
    (hmax : ∀ v : V, G.degree v ≤ 2) (v₀ : V) (hv₀ : G.degree v₀ = 1) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  have hE_ge := connected_card_edges_ge G hC
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsum_le : ∑ v : V, G.degree v ≤ 2 * Fintype.card V - 1 := by
    have hsplit : ∑ v : V, G.degree v = G.degree v₀ + ∑ v ∈ Finset.univ.erase v₀, G.degree v :=
      (Finset.add_sum_erase Finset.univ (fun v => G.degree v) (Finset.mem_univ v₀)).symm
    have hrest : ∑ v ∈ Finset.univ.erase v₀, G.degree v ≤ ∑ _v ∈ Finset.univ.erase v₀, 2 :=
      Finset.sum_le_sum fun v _ => hmax v
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hrest
    omega
  have hE : G.edgeFinset.card = Fintype.card V - 1 := by omega
  have hT : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hC, by
    rw [Nat.card_eq_fintype_card, G.card_edgeSet, Nat.card_eq_fintype_card]
    omega⟩
  obtain ⟨w, _, hw_max'⟩ := Finset.exists_max_image Finset.univ (fun u => G.dist v₀ u) ⟨v₀, Finset.mem_univ _⟩
  have hw_max : ∀ u : V, G.dist v₀ u ≤ G.dist v₀ w := fun u => hw_max' u (Finset.mem_univ u)
  obtain ⟨p0, hp0_len⟩ := (hT.connected v₀ w).exists_walk_length_eq_dist
  let p : G.Walk v₀ w := p0.bypass
  have hp_path : p.IsPath := p0.bypass_isPath
  have hp_len : p.length = G.dist v₀ w := by
    have h1 : p.length ≤ p0.length := Walk.length_bypass_le_length p0
    have h2 : G.dist v₀ w ≤ p.length := G.dist_le p
    omega
  have hsupp_all : ∀ u : V, u ∈ p.support := by
    intro u
    by_contra hu
    obtain ⟨q⟩ := hT.connected v₀ u
    have hex_j : ∃ j : ℕ, j ≤ q.length ∧ q.getVert j ∉ p.support :=
      ⟨q.length, le_rfl, by rw [Walk.getVert_length]; exact hu⟩
    let j := Nat.find hex_j
    have hj_spec := Nat.find_spec hex_j
    have hj_pos : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      have h1 := hj_spec.2; change q.getVert j ∉ p.support at h1
      rw [hj0, Walk.getVert_zero] at h1
      exact h1 p.start_mem_support
    have hprev_in : q.getVert (j - 1) ∈ p.support := by
      by_contra hnot
      exact Nat.find_min hex_j (by omega : j - 1 < j) ⟨by omega, hnot⟩
    have hadj : G.Adj (q.getVert (j - 1)) (q.getVert j) := by
      have := q.adj_getVert_succ (show j - 1 < q.length by omega)
      rw [show j - 1 + 1 = j by omega] at this; exact this
    let x := q.getVert (j - 1)
    let y := q.getVert j
    have hy_not : y ∉ p.support := hj_spec.2
    obtain ⟨i, hx_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hprev_in
    by_cases hi0 : i = 0
    · have hp_pos : 1 ≤ p.length := by
        have h1 : 1 ≤ G.dist v₀ w := by
          obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hv₀]; omega : 0 < (G.neighborFinset v₀).card)
          have hvu : G.Adj v₀ u₁ := (G.mem_neighborFinset v₀ u₁).mp hu₁
          have hd1 : G.dist v₀ u₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvu
          have := hw_max u₁; omega
        omega
      have hx0 : x = v₀ := by dsimp only [x]; rw [← hx_eq, hi0, Walk.getVert_zero]
      have h1_adj : G.Adj v₀ (p.getVert 1) := by
        have := p.adj_getVert_succ (show 0 < p.length by omega); simpa using this
      have hy_ne : y ≠ p.getVert 1 := fun h => hy_not (h ▸ Walk.getVert_mem_support p 1)
      have hsub : ({y, p.getVert 1} : Finset V) ⊆ G.neighborFinset v₀ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [G.mem_neighborFinset]; rcases hz with rfl | rfl; exact hx0 ▸ hadj; exact h1_adj
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hy_ne, G.card_neighborFinset_eq_degree, hv₀] at h2
      omega
    · by_cases hil : i = p.length
      · have hxw : x = w := by dsimp only [x]; rw [← hx_eq, hil, Walk.getVert_length]
        let p' : G.Walk v₀ y := p.concat (hxw ▸ hadj)
        have hp'_path : p'.IsPath := by
          rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
          refine ⟨hp_path.support_nodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb; intro h; exact hy_not (h ▸ ha)
        have hdist_y : p'.length ≤ G.dist v₀ y := by
          obtain ⟨r, hr⟩ := (hT.connected v₀ y).exists_walk_length_eq_dist
          have hsub : Subsingleton (G.Path v₀ y) := hT.isAcyclic.subsingleton_path v₀ y
          have heq : (⟨p', hp'_path⟩ : G.Path v₀ y) = ⟨r.bypass, r.bypass_isPath⟩ := hsub.elim _ _
          have h1 : p'.length = r.bypass.length := congrArg (fun q : G.Path v₀ y => q.1.length) heq
          have h2 : r.bypass.length ≤ r.length := Walk.length_bypass_le_length r
          omega
        have hlen' : p'.length = p.length + 1 := Walk.length_concat p _
        have hmax_y := hw_max y
        omega
      · have hprev_adj : G.Adj x (p.getVert (i - 1)) := by
          have := p.adj_getVert_succ (show i - 1 < p.length by omega)
          rw [show i - 1 + 1 = i by omega, hx_eq] at this; exact this.symm
        have hnext_adj : G.Adj x (p.getVert (i + 1)) := by
          have := p.adj_getVert_succ (show i < p.length by omega)
          rw [hx_eq] at this; exact this
        have hne1 : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
          intro h
          have hnodup := hp_path.support_nodup
          have hlen_s : p.support.length = p.length + 1 := p.length_support
          have h1 : p.support[i - 1]'(by omega) = p.getVert (i - 1) := (Walk.getVert_eq_support_getElem p (by omega)).symm
          have h2 : p.support[i + 1]'(by omega) = p.getVert (i + 1) := (Walk.getVert_eq_support_getElem p (by omega)).symm
          have h12 : p.support[(⟨i - 1, by omega⟩ : Fin p.support.length).val] =
              p.support[(⟨i + 1, by omega⟩ : Fin p.support.length).val] := by simpa [h1, h2] using h
          have hinj := List.nodup_iff_injective_getElem.mp hnodup h12
          have : i - 1 = i + 1 := congrArg Fin.val hinj
          omega
        have hne2 : y ≠ p.getVert (i - 1) := fun h => hy_not (h ▸ Walk.getVert_mem_support p (i - 1))
        have hne3 : y ≠ p.getVert (i + 1) := fun h => hy_not (h ▸ Walk.getVert_mem_support p (i + 1))
        have hsub : ({y, p.getVert (i - 1), p.getVert (i + 1)} : Finset V) ⊆ G.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [G.mem_neighborFinset]; rcases hz with rfl | rfl | rfl; exact hadj; exact hprev_adj; exact hnext_adj
        have h3 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne2, hne3]),
          Finset.card_insert_of_notMem (by simp [hne1]), Finset.card_singleton,
          G.card_neighborFinset_eq_degree] at h3
        have := hmax x
        omega
  have hplen : p.length = Fintype.card V - 1 := by
    have hnodup := hp_path.support_nodup
    have htoF : p.support.toFinset = Finset.univ := by ext u; simp [hsupp_all u]
    have hcard := congrArg Finset.card htoF
    rw [List.toFinset_card_of_nodup hnodup, p.length_support, Finset.card_univ] at hcard
    omega
  have hget_inj : Function.Injective (fun i : Fin (Fintype.card V) => p.getVert i.val) := by
    intro i j hij
    have hnodup := hp_path.support_nodup
    have hlen_s : p.support.length = p.length + 1 := p.length_support
    have h1 : p.support[i.val]'(by omega) = p.getVert i.val := (Walk.getVert_eq_support_getElem p (by omega)).symm
    have h2 : p.support[j.val]'(by omega) = p.getVert j.val := (Walk.getVert_eq_support_getElem p (by omega)).symm
    have h12 : p.support[(⟨i.val, by omega⟩ : Fin p.support.length).val] =
        p.support[(⟨j.val, by omega⟩ : Fin p.support.length).val] := by simpa [h1, h2] using hij
    have hinj := List.nodup_iff_injective_getElem.mp hnodup h12
    exact Fin.ext (congrArg (Fin.val : Fin p.support.length → ℕ) hinj)
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective (fun i => p.getVert i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hget_inj, Fintype.card_fin _⟩)
  have hmap_sub : (pathGraph (Fintype.card V)).edgeFinset.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ ⊆ G.edgeFinset := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
    induction t using Sym2.ind with
    | _ i j =>
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj] at ht
      change s(e i, e j) ∈ G.edgeFinset
      rw [mem_edgeFinset, mem_edgeSet]
      rcases ht with h | h
      · have := p.adj_getVert_succ (show i.val < p.length by omega)
        simpa [e, h] using this
      · have := p.adj_getVert_succ (show j.val < p.length by omega)
        simpa [e, h] using this.symm
  have hpath_E : (pathGraph (Fintype.card V)).edgeFinset.card = Fintype.card V - 1 := by
    have hbij : (pathGraph (Fintype.card V)).edgeFinset.card = (Finset.range (Fintype.card V - 1)).card := by
      symm
      refine Finset.card_bij (fun i hi => s(⟨i, by have := Finset.mem_range.mp hi; omega⟩,
          ⟨i + 1, by have := Finset.mem_range.mp hi; omega⟩)) ?_ ?_ ?_
      · intro i hi; rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]; exact Or.inl rfl
      · intro i1 _ i2 _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact congrArg Fin.val h1
        · have h1v : i1 = i2 + 1 := congrArg Fin.val h1
          have h2v : i1 + 1 = i2 := congrArg Fin.val h2
          omega
      · intro s hs
        induction s using Sym2.ind with
        | _ a b =>
          rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj] at hs
          rcases hs with h | h
          · refine ⟨a.val, Finset.mem_range.mpr (by omega), ?_⟩
            rw [Sym2.eq_iff]; exact Or.inl ⟨Fin.ext rfl, Fin.ext h⟩
          · refine ⟨b.val, Finset.mem_range.mpr (by omega), ?_⟩
            rw [Sym2.eq_iff]; exact Or.inr ⟨Fin.ext rfl, Fin.ext h⟩
    rw [hbij, Finset.card_range]
  have hE_eq : (pathGraph (Fintype.card V)).edgeFinset.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hmap_sub (by rw [Finset.card_map, hpath_E, hE])
  refine ⟨SimpleGraph.Iso.symm
    { toEquiv := e
      map_rel_iff' := by
        intro i j
        constructor
        · intro hij
          have hmem : s(e i, e j) ∈ (pathGraph (Fintype.card V)).edgeFinset.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ :=
            hE_eq.symm ▸ (G.mem_edgeFinset).mpr hij
          obtain ⟨t, ht, hteq⟩ := Finset.mem_map.mp hmem
          have hts : t = s(i, j) := Sym2.map.injective e.injective hteq
          exact (pathGraph (Fintype.card V)).mem_edgeFinset.mp (hts ▸ ht)
        · intro hij
          have hmem : s(e i, e j) ∈ G.edgeFinset :=
            hE_eq ▸ Finset.mem_map.mpr ⟨s(i, j), (pathGraph (Fintype.card V)).mem_edgeFinset.mpr hij, rfl⟩
          exact (G.mem_edgeFinset).mp hmem }⟩

private lemma iso_of_max_deg_le_two {V : Type} [Fintype V] {G H : SimpleGraph V}
    (hV : 4 ≤ Fintype.card V) (hC : G.Connected)
    (hmin : ∀ v : V, 1 ≤ G.degree v)
    (hnonreg : ∃ u v : V, G.degree u ≠ G.degree v)
    (hmax : ∀ v : V, G.degree v ≤ 2)
    (hE : EdgeHypomorphic G H) (hHypo : Hypomorphic G H) : Nonempty (G ≃g H) := by
  have hex1 : ∃ v₀ : V, G.degree v₀ = 1 := by
    by_contra hno; push Not at hno
    obtain ⟨u, v, huv⟩ := hnonreg
    have hu1 := hmin u; have hu2 := hmax u; have hu3 := hno u
    have hv1 := hmin v; have hv2 := hmax v; have hv3 := hno v
    omega
  obtain ⟨v₀, hv₀⟩ := hex1
  obtain ⟨σ, hσ⟩ := hHypo
  have hHC : H.Connected := connected_H_of_leaf (by omega) hC hE ⟨σ, hσ⟩ v₀ hv₀
  have hHmax : ∀ y : V, H.degree y ≤ 2 := fun y => by
    rw [← Equiv.apply_symm_apply σ y, ← degree_eq_of_hypo hE σ hσ]
    exact hmax (σ.symm y)
  have hHv₀ : H.degree (σ v₀) = 1 := by
    rw [← degree_eq_of_hypo hE σ hσ v₀, hv₀]
  obtain ⟨eG⟩ := path_iso_of_connected_deg_le_two G (by omega) hC hmax v₀ hv₀
  obtain ⟨eH⟩ := path_iso_of_connected_deg_le_two H (by omega) hHC hHmax (σ v₀) hHv₀
  exact ⟨eG.trans eH.symm⟩

private lemma fork_iso_of_card_five {V : Type} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 5) (hC : G.Connected) (hE : G.edgeFinset.card = 4)
    (v₀ : V) (hv₀ : G.degree v₀ = 3) :
    ∃ e : V ≃ Fin 5, ∀ u v : V, G.Adj u v ↔
      (e u = 0 ∧ (e v = 1 ∨ e v = 2 ∨ e v = 3)) ∨
      (e v = 0 ∧ (e u = 1 ∨ e u = 2 ∨ e u = 3)) ∨
      (e u = 3 ∧ e v = 4) ∨ (e v = 3 ∧ e u = 4) := by
  have hN_card : (G.neighborFinset v₀).card = 3 := by rw [G.card_neighborFinset_eq_degree, hv₀]
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := Finset.card_eq_three.mp hN_card
  have ha : G.Adj v₀ a := (G.mem_neighborFinset v₀ a).mp (hN ▸ by simp)
  have hb : G.Adj v₀ b := (G.mem_neighborFinset v₀ b).mp (hN ▸ by simp)
  have hc : G.Adj v₀ c := (G.mem_neighborFinset v₀ c).mp (hN ▸ by simp)
  have hv0a : v₀ ≠ a := G.ne_of_adj ha
  have hv0b : v₀ ≠ b := G.ne_of_adj hb
  have hv0c : v₀ ≠ c := G.ne_of_adj hc
  have h4_card : ({v₀, a, b, c} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hv0a, hv0b, hv0c]),
      Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hrem_card : (Finset.univ \ ({v₀, a, b, c} : Finset V)).card = 1 := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) {v₀, a, b, c}
    simp only [Finset.univ_inter, Finset.card_univ] at this
    omega
  obtain ⟨v₄, hv₄_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hv₄_mem : v₄ ≠ v₀ ∧ v₄ ≠ a ∧ v₄ ≠ b ∧ v₄ ≠ c := by
    have hm : v₄ ∈ Finset.univ \ ({v₀, a, b, c} : Finset V) := hv₄_eq ▸ Finset.mem_singleton_self v₄
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hm
    exact hm
  have hV5 : ({v₀, a, b, c, v₄} : Finset V) = Finset.univ := by
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases hu : u ∈ ({v₀, a, b, c} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu; tauto
    · have : u ∈ ({v₄} : Finset V) := hv₄_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      simp only [Finset.mem_singleton] at this; tauto
  have hv₄_deg : 1 ≤ G.degree v₄ := by
    obtain ⟨q⟩ := hC v₄ v₀
    cases q with
    | nil => exact (hv₄_mem.1 rfl).elim
    | @cons _ u _ hu _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v₄ u).mpr hu⟩
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset v₄).card)
  have hvw : G.Adj v₄ w := (G.mem_neighborFinset v₄ w).mp hw
  have hw_mem : w ∈ ({v₀, a, b, c, v₄} : Finset V) := hV5.symm ▸ Finset.mem_univ w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
  have hw_abc : w = a ∨ w = b ∨ w = c := by
    rcases hw_mem with hw_eq | hw_eq | hw_eq | hw_eq | hw_eq <;> subst w
    · have := (G.mem_neighborFinset v₀ v₄).mpr hvw.symm; rw [hN] at this; simp [hv₄_mem] at this
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact (G.loopless.irrefl v₄ hvw).elim
  have hex_ord : ∃ v₁ v₂ v₃ : V,
      v₁ ≠ v₀ ∧ v₂ ≠ v₀ ∧ v₃ ≠ v₀ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      v₄ ≠ v₀ ∧ v₄ ≠ v₁ ∧ v₄ ≠ v₂ ∧ v₄ ≠ v₃ ∧
      G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧ G.Adj v₀ v₃ ∧ G.Adj v₃ v₄ := by
    rcases hw_abc with hw_eq | hw_eq | hw_eq <;> subst w
    · exact ⟨b, c, a, hv0b.symm, hv0c.symm, hv0a.symm, hbc, hab.symm, hac.symm,
        hv₄_mem.1, hv₄_mem.2.2.1, hv₄_mem.2.2.2, hv₄_mem.2.1, hb, hc, ha, hvw.symm⟩
    · exact ⟨a, c, b, hv0a.symm, hv0c.symm, hv0b.symm, hac, hab, hbc.symm,
        hv₄_mem.1, hv₄_mem.2.1, hv₄_mem.2.2.2, hv₄_mem.2.2.1, ha, hc, hb, hvw.symm⟩
    · exact ⟨a, b, c, hv0a.symm, hv0b.symm, hv0c.symm, hab, hac, hbc,
        hv₄_mem.1, hv₄_mem.2.1, hv₄_mem.2.2.1, hv₄_mem.2.2.2, ha, hb, hc, hvw.symm⟩
  obtain ⟨v₁, v₂, v₃, h10, h20, h30, h12, h13, h23, h40, h41, h42, h43, h01, h02, h03, h34⟩ := hex_ord
  let E4 : Finset (Sym2 V) := {s(v₀, v₁), s(v₀, v₂), s(v₀, v₃), s(v₃, v₄)}
  have hE4_sub : E4 ⊆ G.edgeFinset := by
    intro s hs; simp only [E4, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> rw [mem_edgeFinset]
    · exact h01
    · exact h02
    · exact h03
    · exact h34
  have hE4_card : E4.card = 4 := by
    dsimp only [E4]
    rw [Finset.card_insert_of_notMem (by simp [h10, h12, h13, h30.symm]),
      Finset.card_insert_of_notMem (by simp [h20, h23, h30.symm]),
      Finset.card_insert_of_notMem (by simp [h30.symm, h40.symm]),
      Finset.card_singleton]
  have hE4_eq : E4 = G.edgeFinset := Finset.eq_of_subset_of_card_le hE4_sub (by omega)
  let fn : Fin 5 → V := fun i =>
    match i with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
  have hfn_inj : Function.Injective fn := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [fn] at hij <;>
      (first
        | rfl | exact (h10 hij.symm).elim | exact (h20 hij.symm).elim | exact (h30 hij.symm).elim
        | exact (h40 hij.symm).elim | exact (h10 hij).elim | exact (h20 hij).elim | exact (h30 hij).elim
        | exact (h40 hij).elim | exact (h12 hij).elim | exact (h12 hij.symm).elim | exact (h13 hij).elim
        | exact (h13 hij.symm).elim | exact (h23 hij).elim | exact (h23 hij.symm).elim
        | exact (h41 hij).elim | exact (h41 hij.symm).elim | exact (h42 hij).elim | exact (h42 hij.symm).elim
        | exact (h43 hij).elim | exact (h43 hij.symm).elim)
  let eInv : Fin 5 ≃ V := Equiv.ofBijective fn
    ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hfn_inj, by rw [Fintype.card_fin, hV]⟩)
  let e : V ≃ Fin 5 := eInv.symm
  have he0 : e v₀ = 0 := eInv.symm_apply_eq.mpr rfl
  have he1 : e v₁ = 1 := eInv.symm_apply_eq.mpr rfl
  have he2 : e v₂ = 2 := eInv.symm_apply_eq.mpr rfl
  have he3 : e v₃ = 3 := eInv.symm_apply_eq.mpr rfl
  have he4 : e v₄ = 4 := eInv.symm_apply_eq.mpr rfl
  refine ⟨e, fun u v => ?_⟩
  rw [← mem_edgeSet, ← mem_edgeFinset, ← hE4_eq]
  simp only [E4, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  constructor
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
    · exact Or.inl ⟨he0, Or.inl he1⟩
    · exact Or.inr (Or.inl ⟨he0, Or.inl he1⟩)
    · exact Or.inl ⟨he0, Or.inr (Or.inl he2)⟩
    · exact Or.inr (Or.inl ⟨he0, Or.inr (Or.inl he2)⟩)
    · exact Or.inl ⟨he0, Or.inr (Or.inr he3)⟩
    · exact Or.inr (Or.inl ⟨he0, Or.inr (Or.inr he3)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨he3, he4⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨he3, he4⟩))
  · rintro (⟨hu, hv | hv | hv⟩ | ⟨hv, hu | hu | hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact Or.inl (Or.inl ⟨e.injective (hu.trans he0.symm), e.injective (hv.trans he1.symm)⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨e.injective (hu.trans he0.symm), e.injective (hv.trans he2.symm)⟩))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨e.injective (hu.trans he0.symm), e.injective (hv.trans he3.symm)⟩)))
    · exact Or.inl (Or.inr ⟨e.injective (hu.trans he1.symm), e.injective (hv.trans he0.symm)⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨e.injective (hu.trans he2.symm), e.injective (hv.trans he0.symm)⟩))
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨e.injective (hu.trans he3.symm), e.injective (hv.trans he0.symm)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.injective (hu.trans he3.symm), e.injective (hv.trans he4.symm)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.injective (hu.trans he4.symm), e.injective (hv.trans he3.symm)⟩)))

private lemma iso_of_four_edges {V : Type} [Fintype V] {G H : SimpleGraph V}
    (hV5 : 5 ≤ Fintype.card V) (hE4 : G.edgeFinset.card = 4) (hC : G.Connected)
    (hmin : ∀ v : V, 1 ≤ G.degree v) (hnuniv : ∀ v : V, G.degree v ≤ Fintype.card V - 2)
    (v₀ : V) (hv₀ : 3 ≤ G.degree v₀)
    (hE : EdgeHypomorphic G H) (hHypo : Hypomorphic G H) : Nonempty (G ≃g H) := by
  have hge := connected_card_edges_ge G hC
  have hV : Fintype.card V = 5 := by omega
  have hv₀3 : G.degree v₀ = 3 := by have := hnuniv v₀; omega
  have hex1 : ∃ vl : V, G.degree vl = 1 := by
    by_contra hno; push Not at hno
    have hge2 : ∀ v : V, 2 ≤ G.degree v := fun v => by have := hmin v; have := hno v; omega
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hle : 2 * Fintype.card V ≤ ∑ v : V, G.degree v := by
      calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => hge2 v
    omega
  obtain ⟨vl, hvl⟩ := hex1
  obtain ⟨σ, hσ⟩ := hHypo
  have hHC : H.Connected := connected_H_of_leaf (by omega) hC hE ⟨σ, hσ⟩ vl hvl
  have hHE4 : H.edgeFinset.card = 4 := (edgeFinset_card_eq_of_edgeHypo hE).symm.trans hE4
  have hHv₀3 : H.degree (σ v₀) = 3 := by rw [← degree_eq_of_hypo hE σ hσ v₀, hv₀3]
  obtain ⟨eG, heG⟩ := fork_iso_of_card_five G hV hC hE4 v₀ hv₀3
  obtain ⟨eH, heH⟩ := fork_iso_of_card_five H hV hHC hHE4 (σ v₀) hHv₀3
  refine ⟨{ toEquiv := eG.trans eH.symm, map_rel_iff' := ?_ }⟩
  intro u v
  simp only [Equiv.trans_apply, heH, Equiv.apply_symm_apply, heG]

/-- Sparse connected irregular doubly-hypomorphic graphs with `5 ≤ |V|`, `5 ≤ |E|`,
`3 ≤ Δ(G) ≤ |V| - 2`, and minimum degree 1 (containing a leaf). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
    5 ≤ Fintype.card V → 5 ≤ G.edgeSet.ncard →
    G.edgeSet.ncard < 1000 * Fintype.card V →
    2 ^ (G.edgeSet.ncard - 1) ≤ Nat.factorial (Fintype.card V) →
    G.Connected → (∀ v : V, ∃ w : V, G.Adj v w) →
    (∃ u v : V, (G.neighborSet u).ncard ≠ (G.neighborSet v).ncard) →
    (∀ v : V, (G.neighborSet v).ncard ≤ Fintype.card V - 2) →
    (∃ v : V, 3 ≤ (G.neighborSet v).ncard) →
    (∃ v : V, (G.neighborSet v).ncard = 1) →
    EdgeHypomorphic G H → Hypomorphic G H → Nonempty (G ≃g H)

/-- Sparse connected irregular doubly-hypomorphic graphs with `5 ≤ |V|`, `5 ≤ |E|`,
`3 ≤ Δ(G) ≤ |V| - 2`, and minimum degree at least 2. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
    5 ≤ Fintype.card V → 5 ≤ G.edgeSet.ncard →
    G.edgeSet.ncard < 1000 * Fintype.card V →
    2 ^ (G.edgeSet.ncard - 1) ≤ Nat.factorial (Fintype.card V) →
    G.Connected → (∀ v : V, ∃ w : V, G.Adj v w) →
    (∃ u v : V, (G.neighborSet u).ncard ≠ (G.neighborSet v).ncard) →
    (∀ v : V, (G.neighborSet v).ncard ≤ Fintype.card V - 2) →
    (∃ v : V, 3 ≤ (G.neighborSet v).ncard) →
    (∀ v : V, 2 ≤ (G.neighborSet v).ncard) →
    EdgeHypomorphic G H → Hypomorphic G H → Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1.H4 := by
  intro h1 h2 V _ G H hV4 hE4 hsparse hfact hC hiso hnonreg hEH hVH
  have hmin : ∀ v : V, 1 ≤ G.degree v := fun v => by
    obtain ⟨w, hw⟩ := hiso v
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw⟩
  have hnonreg' : ∃ u v : V, G.degree u ≠ G.degree v := by
    obtain ⟨u, v, huv⟩ := hnonreg
    exact ⟨u, v, by simpa only [ncard_neighborSet_eq_degree] using huv⟩
  by_cases huniv : ∃ v : V, G.degree v = Fintype.card V - 1
  · obtain ⟨v, hv⟩ := huniv
    exact iso_of_universal_vertex hEH hVH v hv
  · push Not at huniv
    have hnuniv_deg : ∀ v : V, G.degree v ≤ Fintype.card V - 2 := fun v => by
      have hlt := G.degree_lt_card_verts v
      have hne := huniv v
      omega
    have hnuniv : ∀ v : V, (G.neighborSet v).ncard ≤ Fintype.card V - 2 := fun v => by
      rw [ncard_neighborSet_eq_degree]; exact hnuniv_deg v
    by_cases hle2 : ∀ v : V, G.degree v ≤ 2
    · exact iso_of_max_deg_le_two hV4 hC hmin hnonreg' hle2 hEH hVH
    · push Not at hle2
      obtain ⟨v₀, hv₀⟩ := hle2
      have hV5 : 5 ≤ Fintype.card V := by have := hnuniv_deg v₀; omega
      have hdeg3 : ∃ v : V, 3 ≤ (G.neighborSet v).ncard :=
        ⟨v₀, by rw [ncard_neighborSet_eq_degree]; omega⟩
      by_cases hm4 : G.edgeSet.ncard = 4
      · have hE4' : G.edgeFinset.card = 4 := by rwa [← ncard_edgeSet_eq_card_edgeFinset]
        exact iso_of_four_edges hV5 hE4' hC hmin hnuniv_deg v₀ (by omega) hEH hVH
      · have hE5 : 5 ≤ G.edgeSet.ncard := by omega
        by_cases hleaf : ∃ v : V, (G.neighborSet v).ncard = 1
        · exact h1 G H hV5 hE5 hsparse hfact hC hiso hnonreg hnuniv hdeg3 hleaf hEH hVH
        · push Not at hleaf
          have hmin2 : ∀ v : V, 2 ≤ (G.neighborSet v).ncard := fun v => by
            rw [ncard_neighborSet_eq_degree]
            have h1v := hmin v
            have hne := hleaf v
            rw [ncard_neighborSet_eq_degree] at hne
            omega
          exact h2 G H hV5 hE5 hsparse hfact hC hiso hnonreg hnuniv hdeg3 hmin2 hEH hVH

end OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R2
