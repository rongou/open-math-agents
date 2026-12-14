import OMAReductions.R_opg_kriesells_conjecture_R1_H1_R1

/-!
# Proof of `opg-kriesells-conjecture.R1.H1.R1.H1`

Every nonempty finite `4`-edge-connected simple graph admits a `2`-coloring of its edges
crossing every nontrivial cut in both colors (the spanning `k = 2` case of Kriesell's
conjecture, i.e., Nash-Williams / Tutte tree packing for `k = 2`).

We take a pair of edge-disjoint forests `(F₀, F₁)` maximizing `|F₀| + |F₁|`.
Using an upper-triangular fundamental-cycle exchange lemma along a shortest augmenting
chain in the bipartite exchange graph, we show no augmenting chain reaches a cross-component
edge. Consequently the exchange-closure `A` of all uncolored edges induces the same connected
components in `A`, `A ∩ F₀`, and `A ∩ F₁`. If `|F₀| + |F₁| < 2(|V| - 1)`, those components
form a partition into `t ≥ 2` parts with strictly fewer than `2(t - 1)` cross-edges,
contradicting the `4`-edge-cut lower bound from `4` pairwise edge-disjoint paths.
-/

namespace OpgKriesellsH1Proof

open SimpleGraph OMA.S_opg_kriesells_conjecture
open scoped Classical

private def graphOf {V : Type} (G : SimpleGraph V) (F : Finset (Sym2 V)) : SimpleGraph V :=
  G ⊓ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))

private lemma graphOf_adj {V : Type} {G : SimpleGraph V} {F : Finset (Sym2 V)} {u v : V} :
    (graphOf G F).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ F := by
  simp only [graphOf, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1.ne⟩⟩

private lemma graphOf_mono {V : Type} {G : SimpleGraph V} {F₁ F₂ : Finset (Sym2 V)}
    (h : F₁ ⊆ F₂) : graphOf G F₁ ≤ graphOf G F₂ := by
  intro u v huv
  rw [graphOf_adj] at huv ⊢
  exact ⟨huv.1, h huv.2⟩

private lemma reachable_of_subset {V : Type} {G : SimpleGraph V} {F₁ F₂ : Finset (Sym2 V)}
    (h : F₁ ⊆ F₂) {u v : V} (hr : (graphOf G F₁).Reachable u v) :
    (graphOf G F₂).Reachable u v :=
  hr.map (SimpleGraph.Hom.ofLE (graphOf_mono h))

private lemma walk_edges_mem {V : Type} {G : SimpleGraph V} {F : Finset (Sym2 V)} {u v : V}
    (p : (graphOf G F).Walk u v) : ∀ e ∈ p.edges, e ∈ F := by
  induction p with
  | nil => intro e he; simp at he
  | @cons a b c hab p' ih =>
    intro e he
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact (graphOf_adj.mp hab).2
    · exact ih e he'

private lemma walk_lift {V : Type} {G : SimpleGraph V} {F₁ F₂ : Finset (Sym2 V)} {u v : V}
    (p : (graphOf G F₁).Walk u v) (hp : ∀ e ∈ p.edges, e ∈ F₂) :
    (graphOf G F₂).Reachable u v := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab p' ih =>
    have hmem : s(a, b) ∈ F₂ := hp _ (by simp)
    have hadj : (graphOf G F₂).Adj a b := graphOf_adj.mpr ⟨(graphOf_adj.mp hab).1, hmem⟩
    exact hadj.reachable.trans (ih (fun e he => hp e (by simp [he])))

private lemma exists_isPath_of_reachable {V : Type} {H : SimpleGraph V} {u v : V}
    (hr : H.Reachable u v) : ∃ p : H.Walk u v, p.IsPath := by
  rcases hr with ⟨p⟩
  exact ⟨p.toPath.1, p.toPath.2⟩

private lemma split_at_edge {V : Type} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {u v a b : V} (p : (graphOf G (insert s(u, v) F)).Walk a b)
    (hnodup : p.edges.Nodup) (hmem : s(u, v) ∈ p.edges) :
    ((graphOf G F).Reachable a u ∧ (graphOf G F).Reachable v b) ∨
    ((graphOf G F).Reachable a v ∧ (graphOf G F).Reachable u b) := by
  induction p with
  | nil => simp at hmem
  | @cons x y z hxy p' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup hmem
    by_cases heq : s(x, y) = s(u, v)
    · have hnotin : s(u, v) ∉ p'.edges := fun h => hnodup.1 (by rwa [heq])
      have hreach_yz : (graphOf G F).Reachable y z := by
        apply walk_lift p'
        intro e he
        have hne : e ≠ s(u, v) := fun h => hnotin (h ▸ he)
        exact (Finset.mem_insert.mp (walk_edges_mem p' e he)).resolve_left hne
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hreach_yz⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hreach_yz⟩
    · have hxyF : (graphOf G F).Adj x y := by
        obtain ⟨hg, hins⟩ := graphOf_adj.mp hxy
        exact graphOf_adj.mpr ⟨hg, (Finset.mem_insert.mp hins).resolve_left heq⟩
      have hmem' : s(u, v) ∈ p'.edges := hmem.resolve_left (Ne.symm heq)
      rcases ih hnodup.2 hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hxyF.reachable.trans h1, h2⟩
      · exact Or.inr ⟨hxyF.reachable.trans h1, h2⟩

private lemma reachable_insert_iff {V : Type} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {u v x y : V} (huv : G.Adj u v) :
    (graphOf G (insert s(u, v) F)).Reachable x y ↔
      (graphOf G F).Reachable x y ∨
      ((graphOf G F).Reachable x u ∧ (graphOf G F).Reachable v y) ∨
      ((graphOf G F).Reachable x v ∧ (graphOf G F).Reachable u y) := by
  constructor
  · intro hr
    obtain ⟨p, hp⟩ := exists_isPath_of_reachable hr
    by_cases hmem : s(u, v) ∈ p.edges
    · right
      exact split_at_edge p hp.edges_nodup hmem
    · left
      apply walk_lift p
      intro e he
      have hne : e ≠ s(u, v) := fun h => hmem (h ▸ he)
      exact (Finset.mem_insert.mp (walk_edges_mem p e he)).resolve_left hne
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reachable_of_subset (Finset.subset_insert _ _) h
    · have hadj : (graphOf G (insert s(u, v) F)).Adj u v :=
        graphOf_adj.mpr ⟨huv, Finset.mem_insert_self _ _⟩
      exact (reachable_of_subset (Finset.subset_insert _ _) h1).trans
        (hadj.reachable.trans (reachable_of_subset (Finset.subset_insert _ _) h2))
    · have hadj : (graphOf G (insert s(u, v) F)).Adj v u :=
        graphOf_adj.mpr ⟨huv.symm, by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _⟩
      exact (reachable_of_subset (Finset.subset_insert _ _) h1).trans
        (hadj.reachable.trans (reachable_of_subset (Finset.subset_insert _ _) h2))

private lemma isAcyclic_of_subset {V : Type} {G : SimpleGraph V} {F₁ F₂ : Finset (Sym2 V)}
    (hsub : F₁ ⊆ F₂) (hacyc : (graphOf G F₂).IsAcyclic) : (graphOf G F₁).IsAcyclic := by
  intro v c hc
  exact hacyc (c.map (SimpleGraph.Hom.ofLE (graphOf_mono hsub))) (hc.map Function.injective_id)

private lemma isAcyclic_insert {V : Type} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {u v : V} (hacyc : (graphOf G F).IsAcyclic) (hnot : ¬ (graphOf G F).Reachable u v) :
    (graphOf G (insert s(u, v) F)).IsAcyclic := by
  intro w c hc
  by_cases hmem : s(u, v) ∈ c.edges
  · rcases split_at_edge c hc.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot (h1.symm.trans h2.symm)
    · exact hnot (h2.trans h1)
  · have lift_cycle : ∀ {a b : V} (p : (graphOf G (insert s(u, v) F)).Walk a b),
        (∀ e ∈ p.edges, e ≠ s(u, v)) →
        ∃ q : (graphOf G F).Walk a b,
          q.map (SimpleGraph.Hom.ofLE (graphOf_mono (Finset.subset_insert s(u, v) F))) = p := by
      intro a b p hp
      induction p with
      | nil => exact ⟨.nil, rfl⟩
      | @cons x y z hxy p' ih =>
        have hne : s(x, y) ≠ s(u, v) := hp _ (by simp)
        have hxyF : (graphOf G F).Adj x y := by
          obtain ⟨hg, hins⟩ := graphOf_adj.mp hxy
          exact graphOf_adj.mpr ⟨hg, (Finset.mem_insert.mp hins).resolve_left hne⟩
        obtain ⟨q', hq'⟩ := ih (fun e he => hp e (by simp [he]))
        exact ⟨.cons hxyF q', by simp [hq']⟩
    obtain ⟨q, hq⟩ := lift_cycle c (fun e he h => hmem (h ▸ he))
    have hqc : q.IsCycle := by
      rw [← hq] at hc
      exact hc.of_map
    exact hacyc q hqc

/-! ## Part 1: Forest edge-component identity -/

private lemma card_add_components_of_isAcyclic {V : Type} [Fintype V]
    (G : SimpleGraph V) (F : Finset (Sym2 V))
    (hsub : F ⊆ G.edgeFinset) (hacyc : (graphOf G F).IsAcyclic) :
    F.card + Fintype.card (graphOf G F).ConnectedComponent = Fintype.card V := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_add]
    refine Fintype.card_congr ?_
    refine (Equiv.ofBijective (SimpleGraph.connectedComponentMk (graphOf G ∅)) ⟨?_, ?_⟩).symm
    · intro x y hxy
      have hr : (graphOf G ∅).Reachable x y := SimpleGraph.ConnectedComponent.exact hxy
      rcases hr with ⟨p⟩
      cases p with
      | nil => rfl
      | cons h _ => exact False.elim (Finset.notMem_empty _ (graphOf_adj.mp h).2)
    · intro c
      exact ⟨c.out, Quot.out_eq c⟩
  | @insert e F' he ih =>
    have hsub' : F' ⊆ G.edgeFinset := (Finset.subset_insert e F').trans hsub
    have hacyc' : (graphOf G F').IsAcyclic := isAcyclic_of_subset (Finset.subset_insert e F') hacyc
    have hih := ih hsub' hacyc'
    have heG : e ∈ G.edgeFinset := hsub (Finset.mem_insert_self e F')
    induction e using Sym2.ind with
    | h u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
      have hnot : ¬ (graphOf G F').Reachable u v := by
        intro hr
        obtain ⟨p, hp⟩ := exists_isPath_of_reachable hr
        have hadj : (graphOf G (insert s(u, v) F')).Adj v u :=
          graphOf_adj.mpr ⟨huv.symm, by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _⟩
        let p' := p.map (SimpleGraph.Hom.ofLE (graphOf_mono (Finset.subset_insert s(u, v) F')))
        have hpmap : p'.IsPath := hp.map Function.injective_id
        have hnotmem : s(v, u) ∉ p'.edges := by
          intro hmem
          rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
          obtain ⟨e', he', heq⟩ := hmem
          have he'eq : e' = s(u, v) := by
            have : Sym2.map id e' = s(v, u) := heq
            simpa [Sym2.eq_swap] using this
          exact he (he'eq ▸ walk_edges_mem p e' he')
        have hc : (SimpleGraph.Walk.cons hadj p').IsCycle :=
          ⟨⟨⟨by simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons]; exact ⟨hnotmem, hpmap.edges_nodup⟩⟩,
            by intro h; cases h⟩, by simpa using hpmap.support_nodup⟩
        exact hacyc _ hc
      let q : (graphOf G F').ConnectedComponent → (graphOf G (insert s(u, v) F')).ConnectedComponent :=
        SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (graphOf_mono (Finset.subset_insert s(u, v) F')))
      let cu := (graphOf G F').connectedComponentMk u
      let cv := (graphOf G F').connectedComponentMk v
      have hcne : cu ≠ cv := fun h => hnot (SimpleGraph.ConnectedComponent.exact h)
      have hq_eq : ∀ c₁ c₂, q c₁ = q c₂ ↔ c₁ = c₂ ∨ (c₁ = cu ∧ c₂ = cv) ∨ (c₁ = cv ∧ c₂ = cu) := by
        intro c₁ c₂
        refine SimpleGraph.ConnectedComponent.ind (fun x =>
          SimpleGraph.ConnectedComponent.ind (fun y => ?_) c₂) c₁
        change (graphOf G (insert s(u, v) F')).connectedComponentMk x =
          (graphOf G (insert s(u, v) F')).connectedComponentMk y ↔ _
        rw [SimpleGraph.ConnectedComponent.eq, reachable_insert_iff huv]
        simp only [cu, cv, SimpleGraph.ConnectedComponent.eq]
        constructor
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
          · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
          · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
      have himg : (Finset.univ.erase cv).image q = Finset.univ := by
        ext c
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
        refine SimpleGraph.ConnectedComponent.ind (fun x => ?_) c
        by_cases hxv : (graphOf G F').connectedComponentMk x = cv
        · refine ⟨cu, hcne, ?_⟩
          have : q cu = q cv := (hq_eq cu cv).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          rw [this, ← hxv]
          rfl
        · exact ⟨(graphOf G F').connectedComponentMk x, hxv, rfl⟩
      have hinj : Set.InjOn q (Finset.univ.erase cv : Set _) := by
        intro c₁ hc₁ c₂ hc₂ heq
        have hc₁' : c₁ ≠ cv := (Finset.mem_erase.mp hc₁).1
        have hc₂' : c₂ ≠ cv := (Finset.mem_erase.mp hc₂).1
        rcases (hq_eq c₁ c₂).mp heq with h | ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h hc₂'
        · exact absurd h hc₁'
      have hcard_cc : Fintype.card (graphOf G (insert s(u, v) F')).ConnectedComponent + 1 =
          Fintype.card (graphOf G F').ConnectedComponent := by
        have h1 : (Finset.univ : Finset (graphOf G (insert s(u, v) F')).ConnectedComponent).card =
            (Finset.univ.erase cv).card := by
          rw [← himg, Finset.card_image_of_injOn hinj]
        have h2 : (Finset.univ.erase cv).card + 1 =
            (Finset.univ : Finset (graphOf G F').ConnectedComponent).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ cv)]
          have hpos : 0 < (Finset.univ : Finset (graphOf G F').ConnectedComponent).card :=
            Finset.card_pos.mpr ⟨cv, Finset.mem_univ cv⟩
          omega
        simp only [Finset.card_univ] at h1 h2
        omega
      rw [Finset.card_insert_of_notMem he]
      omega

/-! ## Part 2: Cut and cross-edge lower bounds from 4 edge-disjoint paths -/

private noncomputable def cutEdges {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ x ∈ S, ∃ y ∉ S, e = s(x, y))

private lemma walk_crosses_cut {V : Type} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e ∈ p.edges, e ∈ cutEdges G S := by
  induction p with
  | nil => exact absurd hu hv
  | @cons x y z hxy p' ih =>
    by_cases hy : y ∈ S
    · obtain ⟨e, he, hcut⟩ := ih hy hv
      exact ⟨e, by simp [he], hcut⟩
    · refine ⟨s(x, y), by simp, Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxy, x, hu, y, hy, rfl⟩⟩

private lemma four_le_cutEdges {V : Type} [Fintype V] {G : SimpleGraph V}
    (hpaths : ∀ u v : V, HasEdgeDisjointPaths G u v 4)
    {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    4 ≤ (cutEdges G S).card := by
  obtain ⟨P, _, hdisj⟩ := hpaths u v
  have hex : ∀ i : Fin 4, ∃ e ∈ (P i).edges, e ∈ cutEdges G S := fun i =>
    walk_crosses_cut (P i) hu hv
  choose f hf_mem hf_cut using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hdisj i j hne (hf_mem i) (hij ▸ hf_mem j)
  calc 4 = (Finset.univ : Finset (Fin 4)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (cutEdges G S).card := Finset.card_le_card (by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact hf_cut i)

private lemma cross_edges_ge_two_mul_components {V : Type} [Fintype V]
    {G : SimpleGraph V} (hpaths : ∀ u v : V, HasEdgeDisjointPaths G u v 4)
    (A : Finset (Sym2 V))
    (ht : 2 ≤ Fintype.card (graphOf G A).ConnectedComponent) :
    2 * Fintype.card (graphOf G A).ConnectedComponent ≤
      (G.edgeFinset.filter (fun e => ∃ x y, e = s(x, y) ∧ ¬ (graphOf G A).Reachable x y)).card := by
  let H := graphOf G A
  let part (c : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter (fun x => H.connectedComponentMk x = c)
  let cross : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => ∃ x y, e = s(x, y) ∧ ¬ H.Reachable x y)
  have hcut_ge : ∀ c : H.ConnectedComponent, 4 ≤ (cutEdges G (part c)).card := by
    intro c
    have hu : c.out ∈ part c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.out_eq⟩
    have hex_other : ∃ c' : H.ConnectedComponent, c' ≠ c := by
      by_contra hall
      push Not at hall
      have hle : Fintype.card H.ConnectedComponent ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        rw [hall a, hall b]
      have ht' : 2 ≤ Fintype.card H.ConnectedComponent := ht
      omega
    obtain ⟨c', hc'⟩ := hex_other
    have hv : c'.out ∉ part c := by
      simp only [part, Finset.mem_filter, Finset.mem_univ, true_and]
      have hout : H.connectedComponentMk c'.out = c' := Quot.out_eq c'
      rw [hout]
      exact hc'
    exact four_le_cutEdges hpaths hu hv
  have hsum_lo : 4 * Fintype.card H.ConnectedComponent ≤
      ∑ c : H.ConnectedComponent, (cutEdges G (part c)).card := by
    calc 4 * Fintype.card H.ConnectedComponent
        = ∑ _c : H.ConnectedComponent, 4 := by simp [mul_comm]
      _ ≤ ∑ c : H.ConnectedComponent, (cutEdges G (part c)).card :=
        Finset.sum_le_sum (fun c _ => hcut_ge c)
  have hsum_eq : ∑ c : H.ConnectedComponent, (cutEdges G (part c)).card = 2 * cross.card := by
    have h1 : ∑ c : H.ConnectedComponent, (cutEdges G (part c)).card =
        ∑ e ∈ cross, (Finset.univ.filter (fun c : H.ConnectedComponent => e ∈ cutEdges G (part c))).card := by
      simp only [Finset.card_filter]
      trans ∑ c : H.ConnectedComponent, ∑ e ∈ cross, if e ∈ cutEdges G (part c) then 1 else 0
      · apply Finset.sum_congr rfl
        intro c _
        have hsub_cross : cutEdges G (part c) ⊆ cross := by
          intro e he
          obtain ⟨heG, x, hx, y, hy, rfl⟩ := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨heG, x, y, rfl, ?_⟩
          intro hr
          have hxc : H.connectedComponentMk x = c := (Finset.mem_filter.mp hx).2
          have hyc : H.connectedComponentMk y = c := (SimpleGraph.ConnectedComponent.eq.mpr hr).symm.trans hxc
          exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc⟩)
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_cross]
      · exact Finset.sum_comm
    rw [h1]
    have htwo : ∀ e ∈ cross,
        (Finset.univ.filter (fun c : H.ConnectedComponent => e ∈ cutEdges G (part c))).card = 2 := by
      intro e he
      obtain ⟨heG, x, y, rfl, hnr⟩ := Finset.mem_filter.mp he
      have hne : H.connectedComponentMk x ≠ H.connectedComponentMk y :=
        fun h => hnr (SimpleGraph.ConnectedComponent.exact h)
      have hset : Finset.univ.filter (fun c : H.ConnectedComponent => s(x, y) ∈ cutEdges G (part c)) =
          {H.connectedComponentMk x, H.connectedComponentMk y} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hcut
          obtain ⟨_, a, ha, b, hb, hab⟩ := Finset.mem_filter.mp hcut
          have hac : H.connectedComponentMk a = c := (Finset.mem_filter.mp ha).2
          rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl hac.symm
          · exact Or.inr hac.symm
        · rintro (rfl | rfl)
          · refine Finset.mem_filter.mpr ⟨heG, x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
              y, ?_, rfl⟩
            simp only [part, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hne.symm
          · refine Finset.mem_filter.mpr ⟨heG, y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
              x, ?_, Sym2.eq_swap⟩
            simp only [part, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hne
      rw [hset, Finset.card_pair hne]
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  change 2 * Fintype.card H.ConnectedComponent ≤ cross.card
  omega

/-! ## Part 3: Fundamental cycles and upper-triangular forest exchange -/

private def Crosses {V : Type} (G : SimpleGraph V) (F : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  ∃ u v, e = s(u, v) ∧ ¬ (graphOf G F).Reachable u v

private def InFundCycle {V : Type} (G : SimpleGraph V) (F : Finset (Sym2 V))
    (e f : Sym2 V) : Prop :=
  f ∈ F ∧ ∃ u v, e = s(u, v) ∧ (graphOf G F).Reachable u v ∧
    ¬ (graphOf G (F.erase f)).Reachable u v

private lemma inFundCycle_iff_mem_path {V : Type} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hacyc : (graphOf G F).IsAcyclic) {u v : V} (p : (graphOf G F).Walk u v) (hp : p.IsPath)
    {f : Sym2 V} (hf : f ∈ F) :
    InFundCycle G F s(u, v) f ↔ f ∈ p.edges := by
  constructor
  · rintro ⟨_, a, b, hab, _, hnot⟩
    by_contra hnotin
    have hreach : (graphOf G (F.erase f)).Reachable u v := by
      apply walk_lift p
      intro e he
      have hne : e ≠ f := fun h => hnotin (h ▸ he)
      exact Finset.mem_erase.mpr ⟨hne, walk_edges_mem p e he⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot hreach
    · exact hnot hreach.symm
  · intro hmem
    refine ⟨hf, u, v, rfl, ⟨p⟩, ?_⟩
    intro hr
    obtain ⟨q, hq⟩ := exists_isPath_of_reachable hr
    have hq' : (q.map (SimpleGraph.Hom.ofLE (graphOf_mono (Finset.erase_subset f F)))).IsPath :=
      hq.map Function.injective_id
    have heq : p = q.map (SimpleGraph.Hom.ofLE (graphOf_mono (Finset.erase_subset f F))) := by
      have : Subsingleton ((graphOf G F).Path u v) := hacyc.subsingleton_path u v
      exact congrArg Subtype.val (Subsingleton.elim ⟨p, hp⟩ ⟨_, hq'⟩)
    rw [heq, SimpleGraph.Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e', he', he'f⟩ := hmem
    have he'eq : e' = f := by simpa using he'f
    exact (Finset.mem_erase.mp (he'eq ▸ walk_edges_mem q e' he')).1 rfl

private lemma single_swap_forest {V : Type} [Fintype V] {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hsub : F ⊆ G.edgeFinset) (hacyc : (graphOf G F).IsAcyclic)
    {e f : Sym2 V} (heG : e ∈ G.edgeFinset) (hifc : InFundCycle G F e f) :
    (graphOf G (insert e (F.erase f))).IsAcyclic ∧
    (∀ x y, (graphOf G (insert e (F.erase f))).Reachable x y ↔ (graphOf G F).Reachable x y) := by
  obtain ⟨hfF, u, v, rfl, hruv, hnotuv⟩ := hifc
  have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
  have hacyc_er : (graphOf G (F.erase f)).IsAcyclic :=
    isAcyclic_of_subset (Finset.erase_subset f F) hacyc
  have hacyc_new : (graphOf G (insert s(u, v) (F.erase f))).IsAcyclic :=
    isAcyclic_insert hacyc_er hnotuv
  refine ⟨hacyc_new, ?_⟩
  have hfG : f ∈ G.edgeFinset := hsub hfF
  have hf_reach : ∀ a b, f = s(a, b) → (graphOf G (insert s(u, v) (F.erase f))).Reachable a b := by
    intro a b hfab
    have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hfab ▸ hfG)
    have hF_eq : F = insert s(a, b) (F.erase f) := by
      rw [← hfab, Finset.insert_erase hfF]
    rw [hF_eq, reachable_insert_iff hab] at hruv
    rcases hruv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h hnotuv
    · have he_adj : (graphOf G (insert s(u, v) (F.erase f))).Adj u v :=
        graphOf_adj.mpr ⟨huv, Finset.mem_insert_self _ _⟩
      exact (reachable_of_subset (Finset.subset_insert _ _) h1.symm).trans
        (he_adj.reachable.trans (reachable_of_subset (Finset.subset_insert _ _) h2.symm))
    · have he_adj : (graphOf G (insert s(u, v) (F.erase f))).Adj v u :=
        graphOf_adj.mpr ⟨huv.symm, by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _⟩
      exact (reachable_of_subset (Finset.subset_insert _ _) h2).trans
        (he_adj.reachable.trans (reachable_of_subset (Finset.subset_insert _ _) h1))
  intro x y
  constructor
  · intro hr
    rw [reachable_insert_iff huv] at hr
    rcases hr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact reachable_of_subset (Finset.erase_subset f F) h
    · exact (reachable_of_subset (Finset.erase_subset f F) h1).trans
        (hruv.trans (reachable_of_subset (Finset.erase_subset f F) h2))
    · exact (reachable_of_subset (Finset.erase_subset f F) h1).trans
        (hruv.symm.trans (reachable_of_subset (Finset.erase_subset f F) h2))
  · intro hr
    rcases hr with ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab p' ih =>
      obtain ⟨hg, hmemF⟩ := graphOf_adj.mp hab
      have step_ab : (graphOf G (insert s(u, v) (F.erase f))).Reachable a b := by
        by_cases hbf : s(a, b) = f
        · exact hf_reach a b hbf.symm
        · exact (graphOf_adj.mpr ⟨hg, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbf, hmemF⟩)⟩).reachable
      exact step_ab.trans ih

private lemma inFundCycle_after_swap {V : Type} [Fintype V] {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hsub : F ⊆ G.edgeFinset) (hacyc : (graphOf G F).IsAcyclic)
    {e f e' g : Sym2 V} (heG : e ∈ G.edgeFinset) (hifc : InFundCycle G F e f)
    (hnot : ¬ InFundCycle G F e' f) (hg : g ∈ F.erase f) :
    InFundCycle G (insert e (F.erase f)) e' g ↔ InFundCycle G F e' g := by
  have hacyc_new := (single_swap_forest hsub hacyc heG hifc).1
  have hreach_eq := (single_swap_forest hsub hacyc heG hifc).2
  induction e' using Sym2.ind with
  | h a b =>
    by_cases hr : (graphOf G F).Reachable a b
    · obtain ⟨p, hp⟩ := exists_isPath_of_reachable hr
      have hf_not_p : f ∉ p.edges := by
        intro hmem
        exact hnot ((inFundCycle_iff_mem_path hacyc p hp hifc.1).mpr hmem)
      have lift_p : ∀ {x y : V} (w : (graphOf G F).Walk x y),
          (∀ d ∈ w.edges, d ≠ f) →
          ∃ q : (graphOf G (F.erase f)).Walk x y,
            q.map (SimpleGraph.Hom.ofLE (graphOf_mono (Finset.erase_subset f F))) = w := by
        intro x y w hw
        induction w with
        | nil => exact ⟨.nil, rfl⟩
        | @cons x₁ y₁ z₁ h₁ q ih =>
          have hne : s(x₁, y₁) ≠ f := hw _ (by simp)
          have hadj : (graphOf G (F.erase f)).Adj x₁ y₁ :=
            graphOf_adj.mpr ⟨(graphOf_adj.mp h₁).1, Finset.mem_erase.mpr ⟨hne, (graphOf_adj.mp h₁).2⟩⟩
          obtain ⟨q', hq'⟩ := ih (fun d hd => hw d (by simp [hd]))
          exact ⟨.cons hadj q', by simp [hq']⟩
      obtain ⟨q, hq⟩ := lift_p p (fun d hd h => hf_not_p (h ▸ hd))
      let q_new : (graphOf G (insert e (F.erase f))).Walk a b :=
        q.map (SimpleGraph.Hom.ofLE (graphOf_mono (Finset.subset_insert e (F.erase f))))
      have hq_path : q.IsPath := by
        rw [← hq] at hp
        exact hp.of_map
      have hq_new_path : q_new.IsPath := hq_path.map Function.injective_id
      have hedges : q_new.edges = p.edges := by
        rw [← hq]
        simp [q_new, SimpleGraph.Walk.edges_map]
      change InFundCycle G (insert e (F.erase f)) s(a, b) g ↔ InFundCycle G F s(a, b) g
      rw [inFundCycle_iff_mem_path hacyc_new q_new hq_new_path (Finset.mem_insert_of_mem hg),
          inFundCycle_iff_mem_path hacyc p hp (Finset.mem_of_mem_erase hg), hedges]
    · constructor
      · rintro ⟨_, x, y, hxy, hr', _⟩
        rw [hreach_eq] at hr'
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hr' hr
        · exact absurd hr'.symm hr
      · rintro ⟨_, x, y, hxy, hr', _⟩
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hr' hr
        · exact absurd hr'.symm hr

/-- Upper-triangular batch swap on a forest preserves acyclicity, cardinality, and reachability. -/
private lemma upper_triangular_swap {V : Type} [Fintype V] {G : SimpleGraph V} :
    ∀ (pairs : List (Sym2 V × Sym2 V)) (F : Finset (Sym2 V)),
      F ⊆ G.edgeFinset →
      (graphOf G F).IsAcyclic →
      (∀ p ∈ pairs, p.1 ∈ G.edgeFinset ∧ p.1 ∉ F ∧ p.2 ∈ F) →
      (pairs.map Prod.fst).Nodup →
      (pairs.map Prod.snd).Nodup →
      (∀ p ∈ pairs, InFundCycle G F p.1 p.2) →
      (pairs.Pairwise (fun p q => ¬ InFundCycle G F p.1 q.2)) →
      let F' := (F \ (pairs.map Prod.snd).toFinset) ∪ (pairs.map Prod.fst).toFinset
      F' ⊆ G.edgeFinset ∧
      (graphOf G F').IsAcyclic ∧
      F'.card = F.card ∧
      (∀ x y, (graphOf G F').Reachable x y ↔ (graphOf G F).Reachable x y) := by
  intro pairs
  induction pairs using List.reverseRecOn with
  | nil =>
    intro F hsub hacyc _ _ _ _ _
    simp [hsub, hacyc]
  | append_singleton init last ih =>
    intro F hsub hacyc hmem hnodup1 hnodup2 hifc hpw
    have hlast_mem := hmem last (by simp)
    have hlast_ifc := hifc last (by simp)
    let F₁ := insert last.1 (F.erase last.2)
    have hsub₁ : F₁ ⊆ G.edgeFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hlast_mem.1
      · exact hsub (Finset.mem_of_mem_erase hx')
    have hswap := single_swap_forest hsub hacyc hlast_mem.1 hlast_ifc
    have hacyc₁ : (graphOf G F₁).IsAcyclic := hswap.1
    have hreach₁ := hswap.2
    have hcard₁ : F₁.card = F.card := by
      have hnotin : last.1 ∉ F.erase last.2 := fun h => hlast_mem.2.1 (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnotin, Finset.card_erase_of_mem hlast_mem.2.2]
      have hpos : 0 < F.card := Finset.card_pos.mpr ⟨last.2, hlast_mem.2.2⟩
      omega
    have hnodup1_init : (init.map Prod.fst).Nodup := by
      rw [List.map_append] at hnodup1
      exact hnodup1.of_append_left
    have hnodup2_init : (init.map Prod.snd).Nodup := by
      rw [List.map_append] at hnodup2
      exact hnodup2.of_append_left
    have hne1 : ∀ p ∈ init, p.1 ≠ last.1 := by
      intro p hp heq
      rw [List.map_append, List.nodup_append] at hnodup1
      exact hnodup1.2.2 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) last.1 (by simp) heq
    have hne2 : ∀ p ∈ init, p.2 ≠ last.2 := by
      intro p hp heq
      rw [List.map_append, List.nodup_append] at hnodup2
      exact hnodup2.2.2 p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩) last.2 (by simp) heq
    have hpw_split := List.pairwise_append.mp hpw
    have hnot_last : ∀ p ∈ init, ¬ InFundCycle G F p.1 last.2 := fun p hp =>
      hpw_split.2.2 p hp last (by simp)
    have hmem₁ : ∀ p ∈ init, p.1 ∈ G.edgeFinset ∧ p.1 ∉ F₁ ∧ p.2 ∈ F₁ := by
      intro p hp
      have hm := hmem p (by simp [hp])
      refine ⟨hm.1, ?_, ?_⟩
      · intro hin
        rcases Finset.mem_insert.mp hin with heq | her
        · exact hne1 p hp heq
        · exact hm.2.1 (Finset.mem_of_mem_erase her)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne2 p hp, hm.2.2⟩)
    have hifc₁ : ∀ p ∈ init, InFundCycle G F₁ p.1 p.2 := by
      intro p hp
      have hg : p.2 ∈ F.erase last.2 := Finset.mem_erase.mpr ⟨hne2 p hp, (hmem p (by simp [hp])).2.2⟩
      exact (inFundCycle_after_swap hsub hacyc hlast_mem.1 hlast_ifc (hnot_last p hp) hg).mpr
        (hifc p (by simp [hp]))
    have hpw₁ : init.Pairwise (fun p q => ¬ InFundCycle G F₁ p.1 q.2) := by
      refine List.Pairwise.imp_of_mem ?_ hpw_split.1
      intro p q hp hq hnot
      have hg : q.2 ∈ F.erase last.2 := Finset.mem_erase.mpr ⟨hne2 q hq, (hmem q (by simp [hq])).2.2⟩
      exact mt (inFundCycle_after_swap hsub hacyc hlast_mem.1 hlast_ifc (hnot_last p hp) hg).mp hnot
    obtain ⟨hsub', hacyc', hcard', hreach'⟩ :=
      ih F₁ hsub₁ hacyc₁ hmem₁ hnodup1_init hnodup2_init hifc₁ hpw₁
    have hFeq : (F₁ \ (init.map Prod.snd).toFinset) ∪ (init.map Prod.fst).toFinset =
        (F \ ((init ++ [last]).map Prod.snd).toFinset) ∪ ((init ++ [last]).map Prod.fst).toFinset := by
      ext x
      simp only [F₁, List.map_append, List.map_singleton, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
        List.mem_toFinset, List.mem_map]
      constructor
      · rintro (⟨rfl | ⟨hxne, hxF⟩, hxnot⟩ | ⟨p, hp, rfl⟩)
        · exact Or.inr (Or.inr rfl)
        · refine Or.inl ⟨hxF, ?_⟩
          rintro (h | h)
          · exact hxnot h
          · exact hxne h
        · exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
      · rintro (⟨hxF, hxnot⟩ | ⟨p, hp, rfl⟩ | rfl)
        · exact Or.inl ⟨Or.inr ⟨fun h => hxnot (Or.inr h), hxF⟩, fun h => hxnot (Or.inl h)⟩
        · exact Or.inr ⟨p, hp, rfl⟩
        · refine Or.inl ⟨Or.inl rfl, ?_⟩
          rintro ⟨p, hp, hp2⟩
          exact hlast_mem.2.1 (hp2 ▸ (hmem p (by simp [hp])).2.2)
    rw [← hFeq]
    refine ⟨hsub', hacyc', hcard'.trans hcard₁, fun x y => (hreach' x y).trans (hreach₁ x y)⟩

/-! ## Part 4: Augmenting chains and exchange closure -/

private def Step {V : Type} [Fintype V] (G : SimpleGraph V) (F₀ F₁ : Finset (Sym2 V))
    (e f : Sym2 V) : Prop :=
  (e ∈ F₀ ∧ InFundCycle G F₁ e f) ∨
  (e ∈ F₁ ∧ InFundCycle G F₀ e f) ∨
  (e ∈ G.edgeFinset ∧ e ∉ F₀ ∧ e ∉ F₁ ∧ (InFundCycle G F₀ e f ∨ InFundCycle G F₁ e f))

private def Target {V : Type} (G : SimpleGraph V) (F₀ F₁ : Finset (Sym2 V))
    (e : Sym2 V) : Prop :=
  (e ∈ F₀ ∧ Crosses G F₁ e) ∨ (e ∈ F₁ ∧ Crosses G F₀ e)

private lemma step_mem_target_forest {V : Type} [Fintype V] {G : SimpleGraph V}
    {F₀ F₁ : Finset (Sym2 V)} {e f : Sym2 V} (hs : Step G F₀ F₁ e f) :
    f ∈ F₀ ∨ f ∈ F₁ := by
  rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h | h⟩
  · exact Or.inr h.1
  · exact Or.inl h.1
  · exact Or.inl h.1
  · exact Or.inr h.1

private lemma step_swap_symm {V : Type} [Fintype V] {G : SimpleGraph V} {F₀ F₁ : Finset (Sym2 V)}
    {e f : Sym2 V} : Step G F₁ F₀ e f ↔ Step G F₀ F₁ e f := by
  simp only [Step]
  tauto

private lemma target_swap_symm {V : Type} {G : SimpleGraph V} {F₀ F₁ : Finset (Sym2 V)}
    {e : Sym2 V} : Target G F₁ F₀ e ↔ Target G F₀ F₁ e := by
  simp only [Target]
  tauto

private lemma reflTransGen_to_list {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ L : List α, L.head? = some a ∧ L.getLast? = some b ∧ L.IsChain R := by
  induction h with
  | refl => exact ⟨[a], rfl, rfl, List.isChain_singleton a⟩
  | @tail c d _ hcd ih =>
    obtain ⟨L, hhead, hlast, hchain⟩ := ih
    refine ⟨L ++ [d], ?_, ?_, ?_⟩
    · cases L with
      | nil => simp at hhead
      | cons x xs => simpa using hhead
    · simp
    · rw [List.isChain_append]
      refine ⟨hchain, List.isChain_singleton d, ?_⟩
      intro x hx y hy
      rw [hlast] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]
      exact hcd

/-- Helper using index-based construction of pairs for clean reasoning. -/
private def indexedPairs {α : Type*} (L : List α) (offset count : ℕ)
    (h : ∀ j < count, offset + 2 * j + 1 < L.length) : List (α × α) :=
  (List.finRange count).map (fun j =>
    (L[offset + 2 * j.val]'(by have := h j.val j.isLt; omega),
     L[offset + 2 * j.val + 1]'(h j.val j.isLt)))

private lemma getLast?_take_eq {α : Type*} (L : List α) (k : ℕ) (hk : k < L.length) :
    (L.take (k + 1)).getLast? = some (L[k]'hk) := by
  rw [List.getLast?_eq_getElem?]
  have hlen : (L.take (k + 1)).length = k + 1 := by simp; omega
  rw [hlen, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)]
  simp

private lemma no_augmenting_chain_wlog {V : Type} [Fintype V] {G : SimpleGraph V}
    {F₀ F₁ : Finset (Sym2 V)}
    (hsub₀ : F₀ ⊆ G.edgeFinset) (hsub₁ : F₁ ⊆ G.edgeFinset)
    (hacyc₀ : (graphOf G F₀).IsAcyclic) (hacyc₁ : (graphOf G F₁).IsAcyclic)
    (hdisj : Disjoint F₀ F₁)
    (hmax : ∀ A B : Finset (Sym2 V), A ⊆ G.edgeFinset → B ⊆ G.edgeFinset →
      (graphOf G A).IsAcyclic → (graphOf G B).IsAcyclic → Disjoint A B →
      A.card + B.card ≤ F₀.card + F₁.card)
    (L : List (Sym2 V))
    (hlen : 2 ≤ L.length)
    (hfree : L[0]'(by omega) ∈ G.edgeFinset ∧ L[0]'(by omega) ∉ F₀ ∧ L[0]'(by omega) ∉ F₁)
    (hfirst0 : L[1]'(by omega) ∈ F₀)
    (htarg : Target G F₀ F₁ (L[L.length - 1]'(by omega)))
    (hchain : L.IsChain (Step G F₀ F₁))
    (hmin : ∀ L' : List (Sym2 V), L'.length < L.length →
      ∀ (h1 : 0 < L'.length),
        L'[0]'h1 ∈ G.edgeFinset → L'[0]'h1 ∉ F₀ → L'[0]'h1 ∉ F₁ →
        Target G F₀ F₁ (L'[L'.length - 1]'(by omega)) →
        ¬ L'.IsChain (Step G F₀ F₁)) :
    False := by
  have hstep : ∀ i (hi : i + 1 < L.length), Step G F₀ F₁ (L[i]'(by omega)) (L[i + 1]'hi) := by
    intro i hi
    exact List.isChain_iff_getElem.mp hchain i hi
  -- No chord: for a + 1 < b, ¬ Step L[a] L[b]
  have hnochord : ∀ a b (ha : a < L.length) (hb : b < L.length), a + 1 < b →
      ¬ Step G F₀ F₁ (L[a]'ha) (L[b]'hb) := by
    intro a b ha hb hab hst
    let L' := L.take (a + 1) ++ L.drop b
    have hlen' : L'.length < L.length := by
      simp only [L', List.length_append, List.length_take, List.length_drop]
      omega
    have hpos' : 0 < L'.length := by
      simp only [L', List.length_append, List.length_take, List.length_drop]
      omega
    have h0' : L'[0]'hpos' = L[0]'(by omega) := by
      simp [L', List.getElem_append_left (by simp; omega : 0 < (L.take (a + 1)).length)]
    have hlast' : L'[L'.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
      have hlen_take : (L.take (a + 1)).length = a + 1 := by simp; omega
      have hlen_drop : (L.drop b).length = L.length - b := by simp
      have hge : (L.take (a + 1)).length ≤ L'.length - 1 := by
        simp only [L', List.length_append, hlen_take, hlen_drop]; omega
      rw [List.getElem_append_right hge]
      simp only [List.getElem_drop, L', List.length_append, hlen_take, hlen_drop]
      congr 1; omega
    have hchain' : L'.IsChain (Step G F₀ F₁) := by
      rw [List.isChain_append]
      refine ⟨hchain.take _, hchain.drop _, ?_⟩
      intro x hx y hy
      rw [getLast?_take_eq L a ha, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_drop, List.getElem?_eq_getElem hb, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]
      exact hst
    exact hmin L' hlen' hpos' (h0' ▸ hfree.1) (h0' ▸ hfree.2.1) (h0' ▸ hfree.2.2)
      (hlast' ▸ htarg) hchain'
  -- No repeated element (L.Nodup)
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    by_contra hne
    have hne' : a ≠ b := fun h => hne (Fin.ext h)
    have heq' : L[a]'ha = L[b]'hb := heq
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha heq.symm (fun h => hne h.symm) hne'.symm heq'.symm (by omega)
    let L' := L.take a ++ L.drop b
    have hlen' : L'.length < L.length := by
      simp only [L', List.length_append, List.length_take, List.length_drop]
      omega
    have hpos' : 0 < L'.length := by
      simp only [L', List.length_append, List.length_take, List.length_drop]
      omega
    have h0' : L'[0]'hpos' = L[0]'(by omega) := by
      by_cases ha0 : a = 0
      · subst ha0
        simp only [L', List.take_zero, List.nil_append, List.getElem_drop, Nat.add_zero]
        exact heq.symm
      · rw [List.getElem_append_left (by simp; omega)]
        simp
    have hlast' : L'[L'.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
      have hlen_take : (L.take a).length = a := by simp; omega
      have hlen_drop : (L.drop b).length = L.length - b := by simp
      have hge : (L.take a).length ≤ L'.length - 1 := by
        simp only [L', List.length_append, hlen_take, hlen_drop]; omega
      rw [List.getElem_append_right hge]
      simp only [List.getElem_drop, L', List.length_append, hlen_take, hlen_drop]
      congr 1; omega
    have hchain' : L'.IsChain (Step G F₀ F₁) := by
      rw [List.isChain_append]
      refine ⟨hchain.take _, hchain.drop _, ?_⟩
      intro x hx y hy
      have ha_pos : a ≠ 0 := by
        intro h0; subst h0; simp at hx
      have ha_eq : a = (a - 1) + 1 := by omega
      have hx' : x = L[a - 1]'(by omega) := by
        rw [ha_eq, getLast?_take_eq L (a - 1) (by omega), Option.mem_def, Option.some.injEq] at hx
        exact hx.symm
      have hy' : y = L[b]'hb := by
        rw [List.head?_drop, List.getElem?_eq_getElem hb, Option.mem_def, Option.some.injEq] at hy
        exact hy.symm
      rw [hx', hy', ← heq']
      have hst := hstep (a - 1) (by omega)
      have ha1 : a - 1 + 1 = a := by omega
      simpa [ha1] using hst
    exact hmin L' hlen' hpos' (h0' ▸ hfree.1) (h0' ▸ hfree.2.1) (h0' ▸ hfree.2.2)
      (hlast' ▸ htarg) hchain'
  -- Parity membership: odd i ≥ 1 -> L[i] ∈ F₀; even i ≥ 2 -> L[i] ∈ F₁
  have hparity : ∀ i (hi : i < L.length), 1 ≤ i →
      (i % 2 = 1 → L[i]'hi ∈ F₀) ∧ (i % 2 = 0 → L[i]'hi ∈ F₁) := by
    intro i
    induction i with
    | zero => intro _ h; omega
    | succ k ih =>
      intro hk _
      cases k with
      | zero =>
        exact ⟨fun _ => hfirst0, fun h => by omega⟩
      | succ k' =>
        have hprev := ih (by omega) (by omega)
        have hst := hstep (k' + 1) hk
        by_cases hpar : (k' + 1) % 2 = 1
        · have hmem0 : L[k' + 1]'(by omega) ∈ F₀ := hprev.1 hpar
          have hnot1 : L[k' + 1]'(by omega) ∉ F₁ := Finset.disjoint_left.mp hdisj hmem0
          have hnext1 : L[k' + 2]'hk ∈ F₁ := by
            rcases hst with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h, _, _⟩
            · exact h.1
            · exact absurd h hnot1
            · exact absurd hmem0 h
          exact ⟨fun h => by omega, fun _ => hnext1⟩
        · have hmem1 : L[k' + 1]'(by omega) ∈ F₁ := hprev.2 (by omega)
          have hnot0 : L[k' + 1]'(by omega) ∉ F₀ := Finset.disjoint_right.mp hdisj hmem1
          have hnext0 : L[k' + 2]'hk ∈ F₀ := by
            rcases hst with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
            · exact absurd h hnot0
            · exact h.1
            · exact absurd hmem1 h
          exact ⟨fun _ => hnext0, fun h => by omega⟩
  have hallG : ∀ i (hi : i < L.length), L[i]'hi ∈ G.edgeFinset := by
    intro i hi
    cases i with
    | zero => exact hfree.1
    | succ k =>
      by_cases h : (k + 1) % 2 = 1
      · exact hsub₀ ((hparity (k + 1) hi (by omega)).1 h)
      · exact hsub₁ ((hparity (k + 1) hi (by omega)).2 (by omega))
  let m := L.length - 1
  have hm_lt : m < L.length := by omega
  have hnodup_get : ∀ i j (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj → i = j := by
    intro i j hi hj heq
    exact (List.Nodup.getElem_inj_iff hnodup).mp heq
  by_cases hm_odd : m % 2 = 1
  · let r := m / 2
    have hm_eq : m = 2 * r + 1 := by omega
    have hLm0 : L[m]'hm_lt ∈ F₀ := (hparity m hm_lt (by omega)).1 hm_odd
    have hLm_cross : Crosses G F₁ (L[m]'hm_lt) := by
      rcases htarg with ⟨_, hc⟩ | ⟨h1, _⟩
      · exact hc
      · exact absurd h1 (Finset.disjoint_left.mp hdisj hLm0)
    let P₀ := indexedPairs L 0 (r + 1) (fun j hj => by omega)
    let P₁ := indexedPairs L 1 r (fun j hj => by omega)
    have hP₀_ok :
        let F'₀ := (F₀ \ (P₀.map Prod.snd).toFinset) ∪ (P₀.map Prod.fst).toFinset
        F'₀ ⊆ G.edgeFinset ∧ (graphOf G F'₀).IsAcyclic ∧ F'₀.card = F₀.card ∧
        (∀ x y, (graphOf G F'₀).Reachable x y ↔ (graphOf G F₀).Reachable x y) := by
      apply upper_triangular_swap P₀ F₀ hsub₀ hacyc₀
      · intro p hp
        rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
        have h1G : L[2 * j.val]'(by omega) ∈ G.edgeFinset := hallG _ _
        have h1not0 : L[2 * j.val]'(by omega) ∉ F₀ := by
          by_cases hj0 : j.val = 0
          · simpa [hj0] using hfree.2.1
          · have h1 := (hparity (2 * j.val) (by omega) (by omega)).2 (by omega)
            exact Finset.disjoint_right.mp hdisj h1
        have h2in0 : L[2 * j.val + 1]'(by omega) ∈ F₀ :=
          (hparity (2 * j.val + 1) (by omega) (by omega)).1 (by omega)
        exact ⟨by simpa using h1G, by simpa using h1not0, by simpa using h2in0⟩
      · dsimp only [P₀, indexedPairs]
        rw [List.map_map]
        refine (List.nodup_finRange _).map ?_
        intro a b hab
        exact Fin.ext (by have := hnodup_get _ _ _ _ hab; omega)
      · dsimp only [P₀, indexedPairs]
        rw [List.map_map]
        refine (List.nodup_finRange _).map ?_
        intro a b hab
        exact Fin.ext (by have := hnodup_get _ _ _ _ hab; omega)
      · intro p hp
        rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
        have hst := hstep (2 * j.val) (by omega)
        have h2in0 : L[2 * j.val + 1]'(by omega) ∈ F₀ :=
          (hparity (2 * j.val + 1) (by omega) (by omega)).1 (by omega)
        have h2not1 : L[2 * j.val + 1]'(by omega) ∉ F₁ := Finset.disjoint_left.mp hdisj h2in0
        simpa using show InFundCycle G F₀ (L[2 * j.val]'(by omega)) (L[2 * j.val + 1]'(by omega)) by
          rcases hst with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h | h⟩
          · exact absurd h.1 h2not1
          · exact h
          · exact h
          · exact absurd h.1 h2not1
      · refine List.Pairwise.map _ ?_ (List.pairwise_lt_finRange (r + 1))
        intro a b hab hifc
        have hst : Step G F₀ F₁ (L[0 + 2 * a.val]'(by omega)) (L[0 + 2 * b.val + 1]'(by omega)) := by
          by_cases ha0 : a.val = 0
          · refine Or.inr (Or.inr ⟨?_, ?_, ?_, Or.inl hifc⟩)
            · simpa [ha0] using hfree.1
            · simpa [ha0] using hfree.2.1
            · simpa [ha0] using hfree.2.2
          · have hin1 : L[0 + 2 * a.val]'(by omega) ∈ F₁ :=
              (hparity (0 + 2 * a.val) (by omega) (by omega)).2 (by omega)
            exact Or.inr (Or.inl ⟨hin1, hifc⟩)
        exact hnochord (0 + 2 * a.val) (0 + 2 * b.val + 1) (by omega) (by omega)
          (by have : a.val < b.val := hab; omega) hst
    have hP₁_ok :
        let F'₁ := (F₁ \ (P₁.map Prod.snd).toFinset) ∪ (P₁.map Prod.fst).toFinset
        F'₁ ⊆ G.edgeFinset ∧ (graphOf G F'₁).IsAcyclic ∧ F'₁.card = F₁.card ∧
        (∀ x y, (graphOf G F'₁).Reachable x y ↔ (graphOf G F₁).Reachable x y) := by
      apply upper_triangular_swap P₁ F₁ hsub₁ hacyc₁
      · intro p hp
        rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
        have h1in0 : L[1 + 2 * j.val]'(by omega) ∈ F₀ :=
          (hparity (1 + 2 * j.val) (by omega) (by omega)).1 (by omega)
        have h2in1 : L[1 + 2 * j.val + 1]'(by omega) ∈ F₁ :=
          (hparity (1 + 2 * j.val + 1) (by omega) (by omega)).2 (by omega)
        exact ⟨hsub₀ h1in0, Finset.disjoint_left.mp hdisj h1in0, h2in1⟩
      · dsimp only [P₁, indexedPairs]
        rw [List.map_map]
        refine (List.nodup_finRange _).map ?_
        intro a b hab
        exact Fin.ext (by have := hnodup_get _ _ _ _ hab; omega)
      · dsimp only [P₁, indexedPairs]
        rw [List.map_map]
        refine (List.nodup_finRange _).map ?_
        intro a b hab
        exact Fin.ext (by have := hnodup_get _ _ _ _ hab; omega)
      · intro p hp
        rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
        have hst := hstep (1 + 2 * j.val) (by omega)
        have h1in0 : L[1 + 2 * j.val]'(by omega) ∈ F₀ :=
          (hparity (1 + 2 * j.val) (by omega) (by omega)).1 (by omega)
        have h1not1 : L[1 + 2 * j.val]'(by omega) ∉ F₁ := Finset.disjoint_left.mp hdisj h1in0
        rcases hst with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h, _, _⟩
        · exact h
        · exact absurd h h1not1
        · exact absurd h1in0 h
      · refine List.Pairwise.map _ ?_ (List.pairwise_lt_finRange r)
        intro a b hab hifc
        have h1in0 : L[1 + 2 * a.val]'(by omega) ∈ F₀ :=
          (hparity (1 + 2 * a.val) (by omega) (by omega)).1 (by omega)
        exact hnochord (1 + 2 * a.val) (1 + 2 * b.val + 1) (by omega) (by omega)
          (by have : a.val < b.val := hab; omega) (Or.inl ⟨h1in0, hifc⟩)
    let F'₀ := (F₀ \ (P₀.map Prod.snd).toFinset) ∪ (P₀.map Prod.fst).toFinset
    let F'₁_mid := (F₁ \ (P₁.map Prod.snd).toFinset) ∪ (P₁.map Prod.fst).toFinset
    let F'₁ := insert (L[m]'hm_lt) F'₁_mid
    have hLm_notin_mid : L[m]'hm_lt ∉ F'₁_mid := by
      simp only [F'₁_mid, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_map, P₁,
        indexedPairs]
      rintro (⟨h1, _⟩ | ⟨_, ⟨j, _, rfl⟩, heq⟩)
      · exact Finset.disjoint_left.mp hdisj hLm0 h1
      · have := hnodup_get _ _ _ _ heq; omega
    have hF'₁_acyc : (graphOf G F'₁).IsAcyclic := by
      obtain ⟨u, v, huv, hnot⟩ := hLm_cross
      dsimp only [F'₁]
      rw [huv]
      apply isAcyclic_insert hP₁_ok.2.1
      rwa [hP₁_ok.2.2.2]
    have hF'₁_sub : F'₁ ⊆ G.edgeFinset :=
      Finset.insert_subset_iff.mpr ⟨hsub₀ hLm0, hP₁_ok.1⟩
    have hdisj' : Disjoint F'₀ F'₁ := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [F'₀, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_map, P₀,
        indexedPairs] at hx0
      simp only [F'₁, F'₁_mid, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
        List.mem_toFinset, List.mem_map, P₁, indexedPairs] at hx1
      rcases hx0 with ⟨hxF0, hxnotS0⟩ | ⟨_, ⟨a, _, rfl⟩, rfl⟩
      · rcases hx1 with rfl | ⟨hxF1, _⟩ | ⟨_, ⟨b, _, rfl⟩, rfl⟩
        · refine hxnotS0 ⟨(L[0 + 2 * r]'(by omega), L[0 + 2 * r + 1]'(by omega)),
            ⟨(⟨r, by omega⟩ : Fin (r + 1)), List.mem_finRange _, rfl⟩, ?_⟩
          dsimp only; congr 1; omega
        · exact Finset.disjoint_left.mp hdisj hxF0 hxF1
        · refine hxnotS0 ⟨(L[0 + 2 * b.val]'(by omega), L[0 + 2 * b.val + 1]'(by omega)),
            ⟨(⟨b.val, by omega⟩ : Fin (r + 1)), List.mem_finRange _, rfl⟩, ?_⟩
          dsimp only; congr 1; omega
      · rcases hx1 with heq | ⟨hxF1, hxnotS1⟩ | ⟨_, ⟨b, _, rfl⟩, heq⟩
        · have := hnodup_get _ _ _ _ heq; omega
        · by_cases ha0 : a.val = 0
          · exact hfree.2.2 (by simpa [ha0] using hxF1)
          · refine hxnotS1 ⟨(L[1 + 2 * (a.val - 1)]'(by omega), L[1 + 2 * (a.val - 1) + 1]'(by omega)),
              ⟨(⟨a.val - 1, by omega⟩ : Fin r), List.mem_finRange _, rfl⟩, ?_⟩
            dsimp only; congr 1; omega
        · have := hnodup_get _ _ _ _ heq; omega
    have hcard_big := hmax F'₀ F'₁ hP₀_ok.1 hF'₁_sub hP₀_ok.2.1 hF'₁_acyc hdisj'
    rw [hP₀_ok.2.2.1, Finset.card_insert_of_notMem hLm_notin_mid, hP₁_ok.2.2.1] at hcard_big
    omega
  · let r := m / 2
    have hm_eq : m = 2 * r := by omega
    have hr_pos : 1 ≤ r := by omega
    have hLm1 : L[m]'hm_lt ∈ F₁ := (hparity m hm_lt (by omega)).2 (by omega)
    have hLm_cross : Crosses G F₀ (L[m]'hm_lt) := by
      rcases htarg with ⟨h0, _⟩ | ⟨_, hc⟩
      · exact absurd h0 (Finset.disjoint_right.mp hdisj hLm1)
      · exact hc
    let P₀ := indexedPairs L 0 r (fun j hj => by omega)
    let P₁ := indexedPairs L 1 r (fun j hj => by omega)
    have hP₀_ok :
        let F'₀ := (F₀ \ (P₀.map Prod.snd).toFinset) ∪ (P₀.map Prod.fst).toFinset
        F'₀ ⊆ G.edgeFinset ∧ (graphOf G F'₀).IsAcyclic ∧ F'₀.card = F₀.card ∧
        (∀ x y, (graphOf G F'₀).Reachable x y ↔ (graphOf G F₀).Reachable x y) := by
      apply upper_triangular_swap P₀ F₀ hsub₀ hacyc₀
      · intro p hp
        rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
        have h1G : L[2 * j.val]'(by omega) ∈ G.edgeFinset := hallG _ _
        have h1not0 : L[2 * j.val]'(by omega) ∉ F₀ := by
          by_cases hj0 : j.val = 0
          · simpa [hj0] using hfree.2.1
          · have h1 := (hparity (2 * j.val) (by omega) (by omega)).2 (by omega)
            exact Finset.disjoint_right.mp hdisj h1
        have h2in0 : L[2 * j.val + 1]'(by omega) ∈ F₀ :=
          (hparity (2 * j.val + 1) (by omega) (by omega)).1 (by omega)
        exact ⟨by simpa using h1G, by simpa using h1not0, by simpa using h2in0⟩
      · dsimp only [P₀, indexedPairs]
        rw [List.map_map]
        refine (List.nodup_finRange _).map ?_
        intro a b hab
        exact Fin.ext (by have := hnodup_get _ _ _ _ hab; omega)
      · dsimp only [P₀, indexedPairs]
        rw [List.map_map]
        refine (List.nodup_finRange _).map ?_
        intro a b hab
        exact Fin.ext (by have := hnodup_get _ _ _ _ hab; omega)
      · intro p hp
        rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
        have hst := hstep (2 * j.val) (by omega)
        have h2in0 : L[2 * j.val + 1]'(by omega) ∈ F₀ :=
          (hparity (2 * j.val + 1) (by omega) (by omega)).1 (by omega)
        have h2not1 : L[2 * j.val + 1]'(by omega) ∉ F₁ := Finset.disjoint_left.mp hdisj h2in0
        simpa using show InFundCycle G F₀ (L[2 * j.val]'(by omega)) (L[2 * j.val + 1]'(by omega)) by
          rcases hst with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h | h⟩
          · exact absurd h.1 h2not1
          · exact h
          · exact h
          · exact absurd h.1 h2not1
      · refine List.Pairwise.map _ ?_ (List.pairwise_lt_finRange r)
        intro a b hab hifc
        have hst : Step G F₀ F₁ (L[0 + 2 * a.val]'(by omega)) (L[0 + 2 * b.val + 1]'(by omega)) := by
          by_cases ha0 : a.val = 0
          · refine Or.inr (Or.inr ⟨?_, ?_, ?_, Or.inl hifc⟩)
            · simpa [ha0] using hfree.1
            · simpa [ha0] using hfree.2.1
            · simpa [ha0] using hfree.2.2
          · have hin1 : L[0 + 2 * a.val]'(by omega) ∈ F₁ :=
              (hparity (0 + 2 * a.val) (by omega) (by omega)).2 (by omega)
            exact Or.inr (Or.inl ⟨hin1, hifc⟩)
        exact hnochord (0 + 2 * a.val) (0 + 2 * b.val + 1) (by omega) (by omega)
          (by have : a.val < b.val := hab; omega) hst
    have hP₁_ok :
        let F'₁ := (F₁ \ (P₁.map Prod.snd).toFinset) ∪ (P₁.map Prod.fst).toFinset
        F'₁ ⊆ G.edgeFinset ∧ (graphOf G F'₁).IsAcyclic ∧ F'₁.card = F₁.card ∧
        (∀ x y, (graphOf G F'₁).Reachable x y ↔ (graphOf G F₁).Reachable x y) := by
      apply upper_triangular_swap P₁ F₁ hsub₁ hacyc₁
      · intro p hp
        rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
        have h1in0 : L[1 + 2 * j.val]'(by omega) ∈ F₀ :=
          (hparity (1 + 2 * j.val) (by omega) (by omega)).1 (by omega)
        have h2in1 : L[1 + 2 * j.val + 1]'(by omega) ∈ F₁ :=
          (hparity (1 + 2 * j.val + 1) (by omega) (by omega)).2 (by omega)
        exact ⟨hsub₀ h1in0, Finset.disjoint_left.mp hdisj h1in0, h2in1⟩
      · dsimp only [P₁, indexedPairs]
        rw [List.map_map]
        refine (List.nodup_finRange _).map ?_
        intro a b hab
        exact Fin.ext (by have := hnodup_get _ _ _ _ hab; omega)
      · dsimp only [P₁, indexedPairs]
        rw [List.map_map]
        refine (List.nodup_finRange _).map ?_
        intro a b hab
        exact Fin.ext (by have := hnodup_get _ _ _ _ hab; omega)
      · intro p hp
        rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
        have hst := hstep (1 + 2 * j.val) (by omega)
        have h1in0 : L[1 + 2 * j.val]'(by omega) ∈ F₀ :=
          (hparity (1 + 2 * j.val) (by omega) (by omega)).1 (by omega)
        have h1not1 : L[1 + 2 * j.val]'(by omega) ∉ F₁ := Finset.disjoint_left.mp hdisj h1in0
        rcases hst with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h, _, _⟩
        · exact h
        · exact absurd h h1not1
        · exact absurd h1in0 h
      · refine List.Pairwise.map _ ?_ (List.pairwise_lt_finRange r)
        intro a b hab hifc
        have h1in0 : L[1 + 2 * a.val]'(by omega) ∈ F₀ :=
          (hparity (1 + 2 * a.val) (by omega) (by omega)).1 (by omega)
        exact hnochord (1 + 2 * a.val) (1 + 2 * b.val + 1) (by omega) (by omega)
          (by have : a.val < b.val := hab; omega) (Or.inl ⟨h1in0, hifc⟩)
    let F'₀_mid := (F₀ \ (P₀.map Prod.snd).toFinset) ∪ (P₀.map Prod.fst).toFinset
    let F'₀ := insert (L[m]'hm_lt) F'₀_mid
    let F'₁ := (F₁ \ (P₁.map Prod.snd).toFinset) ∪ (P₁.map Prod.fst).toFinset
    have hLm_notin_mid : L[m]'hm_lt ∉ F'₀_mid := by
      simp only [F'₀_mid, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_map, P₀,
        indexedPairs]
      rintro (⟨h0, _⟩ | ⟨_, ⟨j, _, rfl⟩, heq⟩)
      · exact Finset.disjoint_right.mp hdisj hLm1 h0
      · have := hnodup_get _ _ _ _ heq; omega
    have hF'₀_acyc : (graphOf G F'₀).IsAcyclic := by
      obtain ⟨u, v, huv, hnot⟩ := hLm_cross
      dsimp only [F'₀]
      rw [huv]
      apply isAcyclic_insert hP₀_ok.2.1
      rwa [hP₀_ok.2.2.2]
    have hF'₀_sub : F'₀ ⊆ G.edgeFinset :=
      Finset.insert_subset_iff.mpr ⟨hsub₁ hLm1, hP₀_ok.1⟩
    have hdisj' : Disjoint F'₀ F'₁ := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [F'₀, F'₀_mid, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
        List.mem_toFinset, List.mem_map, P₀, indexedPairs] at hx0
      simp only [F'₁, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_map, P₁,
        indexedPairs] at hx1
      rcases hx0 with rfl | ⟨hxF0, hxnotS0⟩ | ⟨_, ⟨a, _, rfl⟩, rfl⟩
      · rcases hx1 with ⟨_, hxnotS1⟩ | ⟨_, ⟨b, _, rfl⟩, heq⟩
        · refine hxnotS1 ⟨(L[1 + 2 * (r - 1)]'(by omega), L[1 + 2 * (r - 1) + 1]'(by omega)),
            ⟨(⟨r - 1, by omega⟩ : Fin r), List.mem_finRange _, rfl⟩, ?_⟩
          dsimp only; congr 1; omega
        · have := hnodup_get _ _ _ _ heq; omega
      · rcases hx1 with ⟨hxF1, _⟩ | ⟨_, ⟨b, _, rfl⟩, rfl⟩
        · exact Finset.disjoint_left.mp hdisj hxF0 hxF1
        · refine hxnotS0 ⟨(L[0 + 2 * b.val]'(by omega), L[0 + 2 * b.val + 1]'(by omega)),
            ⟨(⟨b.val, by omega⟩ : Fin r), List.mem_finRange _, rfl⟩, ?_⟩
          dsimp only; congr 1; omega
      · rcases hx1 with ⟨hxF1, hxnotS1⟩ | ⟨_, ⟨b, _, rfl⟩, heq⟩
        · by_cases ha0 : a.val = 0
          · exact hfree.2.2 (by simpa [ha0] using hxF1)
          · refine hxnotS1 ⟨(L[1 + 2 * (a.val - 1)]'(by omega), L[1 + 2 * (a.val - 1) + 1]'(by omega)),
              ⟨(⟨a.val - 1, by omega⟩ : Fin r), List.mem_finRange _, rfl⟩, ?_⟩
            dsimp only; congr 1; omega
        · have := hnodup_get _ _ _ _ heq; omega
    have hcard_big := hmax F'₀ F'₁ hF'₀_sub hP₁_ok.1 hF'₀_acyc hP₁_ok.2.1 hdisj'
    rw [Finset.card_insert_of_notMem hLm_notin_mid, hP₀_ok.2.2.1, hP₁_ok.2.2.1] at hcard_big
    omega

private lemma no_augmenting_reach {V : Type} [Fintype V] {G : SimpleGraph V}
    {F₀ F₁ : Finset (Sym2 V)}
    (hsub₀ : F₀ ⊆ G.edgeFinset) (hsub₁ : F₁ ⊆ G.edgeFinset)
    (hacyc₀ : (graphOf G F₀).IsAcyclic) (hacyc₁ : (graphOf G F₁).IsAcyclic)
    (hdisj : Disjoint F₀ F₁)
    (hmax : ∀ A B : Finset (Sym2 V), A ⊆ G.edgeFinset → B ⊆ G.edgeFinset →
      (graphOf G A).IsAcyclic → (graphOf G B).IsAcyclic → Disjoint A B →
      A.card + B.card ≤ F₀.card + F₁.card)
    {e₀ e : Sym2 V} (he₀G : e₀ ∈ G.edgeFinset) (he₀0 : e₀ ∉ F₀) (he₀1 : e₀ ∉ F₁)
    (hreach : Relation.ReflTransGen (Step G F₀ F₁) e₀ e)
    (htarg : Target G F₀ F₁ e) : False := by
  let P : ℕ → Prop := fun n =>
    ∃ L : List (Sym2 V), L.length = n ∧ ∃ (h1 : 0 < L.length),
      L[0]'h1 ∈ G.edgeFinset ∧ L[0]'h1 ∉ F₀ ∧ L[0]'h1 ∉ F₁ ∧
      Target G F₀ F₁ (L[L.length - 1]'(by omega)) ∧ L.IsChain (Step G F₀ F₁)
  have hP : ∃ n, P n := by
    obtain ⟨L, hhead, hlast, hchain⟩ := reflTransGen_to_list hreach
    have hpos : 0 < L.length := by cases L <;> simp at hhead ⊢
    have h0 : L[0]'hpos = e₀ := by
      cases L with
      | nil => simp at hhead
      | cons x xs => simpa using hhead
    have hl : L[L.length - 1]'(by omega) = e := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    exact ⟨L.length, L, rfl, hpos, h0 ▸ he₀G, h0 ▸ he₀0, h0 ▸ he₀1, hl ▸ htarg, hchain⟩
  obtain ⟨L, hlen_eq, hpos, h0G, h00, h01, hltarg, hchain⟩ := Nat.find_spec hP
  have hmin : ∀ L' : List (Sym2 V), L'.length < L.length →
      ∀ (h1 : 0 < L'.length),
        L'[0]'h1 ∈ G.edgeFinset → L'[0]'h1 ∉ F₀ → L'[0]'h1 ∉ F₁ →
        Target G F₀ F₁ (L'[L'.length - 1]'(by omega)) →
        ¬ L'.IsChain (Step G F₀ F₁) := by
    intro L' hlt h1 h1G h10 h11 h1t h1c
    have hle := Nat.find_min' hP ⟨L', rfl, h1, h1G, h10, h11, h1t, h1c⟩
    omega
  have hlen2 : 2 ≤ L.length := by
    by_contra hlt
    have h0eq : L[L.length - 1]'(by omega) = L[0]'hpos := by congr 1; omega
    rw [h0eq] at hltarg
    rcases hltarg with ⟨h, _⟩ | ⟨h, _⟩
    · exact h00 h
    · exact h01 h
  have hst0 := List.isChain_iff_getElem.mp hchain 0 (by omega)
  rcases step_mem_target_forest hst0 with h1in0 | h1in1
  · exact no_augmenting_chain_wlog hsub₀ hsub₁ hacyc₀ hacyc₁ hdisj hmax
      L hlen2 ⟨h0G, h00, h01⟩ h1in0 hltarg hchain hmin
  · have hmax' : ∀ A B : Finset (Sym2 V), A ⊆ G.edgeFinset → B ⊆ G.edgeFinset →
        (graphOf G A).IsAcyclic → (graphOf G B).IsAcyclic → Disjoint A B →
        A.card + B.card ≤ F₁.card + F₀.card := fun A B hA hB ha hb hd => by
      have := hmax A B hA hB ha hb hd; omega
    have hchain' : L.IsChain (Step G F₁ F₀) :=
      hchain.imp (fun _ _ h => step_swap_symm.mpr h)
    have hmin' : ∀ L' : List (Sym2 V), L'.length < L.length →
        ∀ (h1 : 0 < L'.length),
          L'[0]'h1 ∈ G.edgeFinset → L'[0]'h1 ∉ F₁ → L'[0]'h1 ∉ F₀ →
          Target G F₁ F₀ (L'[L'.length - 1]'(by omega)) →
          ¬ L'.IsChain (Step G F₁ F₀) := by
      intro L' hlt h1 h1G h11 h10 h1t h1c
      exact hmin L' hlt h1 h1G h10 h11 (target_swap_symm.mp h1t)
        (h1c.imp (fun _ _ h => step_swap_symm.mp h))
    exact no_augmenting_chain_wlog hsub₁ hsub₀ hacyc₁ hacyc₀ hdisj.symm hmax'
      L hlen2 ⟨h0G, h01, h00⟩ h1in1 (target_swap_symm.mpr hltarg) hchain' hmin'

/-! ## Part 5: Main theorem -/

private theorem kriesell_spanning_two :
    OMA.R_opg_kriesells_conjecture_R1_H1_R1.H1 := by
  intro V _ G hne hpaths_univ
  have hpaths : ∀ u v : V, HasEdgeDisjointPaths G u v 4 := fun u v =>
    hpaths_univ u (Set.mem_univ u) v (Set.mem_univ v)
  have hVpos : 1 ≤ Fintype.card V := by
    obtain ⟨v, _⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨v⟩
  let valid : Finset (Finset (Sym2 V) × Finset (Sym2 V)) :=
    (G.edgeFinset.powerset ×ˢ G.edgeFinset.powerset).filter (fun p =>
      (graphOf G p.1).IsAcyclic ∧ (graphOf G p.2).IsAcyclic ∧ Disjoint p.1 p.2)
  have hvalid_ne : valid.Nonempty := by
    refine ⟨(∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.empty_mem_powerset _,
      Finset.empty_mem_powerset _⟩, ?_, ?_, Finset.disjoint_empty_left _⟩⟩
    · intro v c hc
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons h _ => exact absurd (graphOf_adj.mp h).2 (Finset.notMem_empty _)
    · intro v c hc
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons h _ => exact absurd (graphOf_adj.mp h).2 (Finset.notMem_empty _)
  obtain ⟨⟨F₀, F₁⟩, hmem_v, hmax_v⟩ :=
    Finset.exists_max_image valid (fun p => p.1.card + p.2.card) hvalid_ne
  obtain ⟨hmem_prod, hacyc₀, hacyc₁, hdisj⟩ := Finset.mem_filter.mp hmem_v
  obtain ⟨hsub₀, hsub₁⟩ := Finset.mem_product.mp hmem_prod
  rw [Finset.mem_powerset] at hsub₀ hsub₁
  have hmax : ∀ A B : Finset (Sym2 V), A ⊆ G.edgeFinset → B ⊆ G.edgeFinset →
      (graphOf G A).IsAcyclic → (graphOf G B).IsAcyclic → Disjoint A B →
      A.card + B.card ≤ F₀.card + F₁.card := by
    intro A B hA hB ha hb hd
    exact hmax_v (A, B) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hA, Finset.mem_powerset.mpr hB⟩, ha, hb, hd⟩)
  have hsum_full : 2 * (Fintype.card V - 1) ≤ F₀.card + F₁.card := by
    by_contra hlt
    push Not at hlt
    let A : Finset (Sym2 V) := G.edgeFinset.filter (fun e =>
      ∃ e₀ ∈ G.edgeFinset, e₀ ∉ F₀ ∧ e₀ ∉ F₁ ∧ Relation.ReflTransGen (Step G F₀ F₁) e₀ e)
    have hfree_in_A : ∀ e ∈ G.edgeFinset, e ∉ F₀ → e ∉ F₁ → e ∈ A := fun e he h0 h1 =>
      Finset.mem_filter.mpr ⟨he, e, he, h0, h1, Relation.ReflTransGen.refl⟩
    have hA_reach0 : ∀ e ∈ A, ∀ u v, e = s(u, v) → (graphOf G (A ∩ F₀)).Reachable u v := by
      intro e he u v huv
      obtain ⟨heG, e₀, he₀G, he₀0, he₀1, hr⟩ := Finset.mem_filter.mp he
      by_cases he0 : e ∈ F₀
      · have hadj : (graphOf G (A ∩ F₀)).Adj u v :=
          graphOf_adj.mpr ⟨SimpleGraph.mem_edgeFinset.mp (huv ▸ heG),
            huv ▸ Finset.mem_inter.mpr ⟨he, he0⟩⟩
        exact hadj.reachable
      · have hreachF0 : (graphOf G F₀).Reachable u v := by
          by_contra hnot
          by_cases he1 : e ∈ F₁
          · exact no_augmenting_reach hsub₀ hsub₁ hacyc₀ hacyc₁ hdisj hmax
              he₀G he₀0 he₀1 hr (Or.inr ⟨he1, u, v, huv, hnot⟩)
          · have hacyc_ins : (graphOf G (insert e F₀)).IsAcyclic := by
              rw [huv]; exact isAcyclic_insert hacyc₀ hnot
            have hbig := hmax (insert e F₀) F₁ (Finset.insert_subset_iff.mpr ⟨heG, hsub₀⟩)
              hsub₁ hacyc_ins hacyc₁ (Finset.disjoint_insert_left.mpr ⟨he1, hdisj⟩)
            rw [Finset.card_insert_of_notMem he0] at hbig
            omega
        obtain ⟨p, hp⟩ := exists_isPath_of_reachable hreachF0
        apply walk_lift p
        intro f hf_p
        have hfF0 : f ∈ F₀ := walk_edges_mem p f hf_p
        have hifc : InFundCycle G F₀ e f := by
          rw [huv]
          exact (inFundCycle_iff_mem_path hacyc₀ p hp hfF0).mpr hf_p
        have hst : Step G F₀ F₁ e f := by
          by_cases he1 : e ∈ F₁
          · exact Or.inr (Or.inl ⟨he1, hifc⟩)
          · exact Or.inr (Or.inr ⟨heG, he0, he1, Or.inl hifc⟩)
        have hfA : f ∈ A := Finset.mem_filter.mpr
          ⟨hsub₀ hfF0, e₀, he₀G, he₀0, he₀1, hr.tail hst⟩
        exact Finset.mem_inter.mpr ⟨hfA, hfF0⟩
    have hA_reach1 : ∀ e ∈ A, ∀ u v, e = s(u, v) → (graphOf G (A ∩ F₁)).Reachable u v := by
      intro e he u v huv
      obtain ⟨heG, e₀, he₀G, he₀0, he₀1, hr⟩ := Finset.mem_filter.mp he
      by_cases he1 : e ∈ F₁
      · have hadj : (graphOf G (A ∩ F₁)).Adj u v :=
          graphOf_adj.mpr ⟨SimpleGraph.mem_edgeFinset.mp (huv ▸ heG),
            huv ▸ Finset.mem_inter.mpr ⟨he, he1⟩⟩
        exact hadj.reachable
      · have hreachF1 : (graphOf G F₁).Reachable u v := by
          by_contra hnot
          by_cases he0 : e ∈ F₀
          · exact no_augmenting_reach hsub₀ hsub₁ hacyc₀ hacyc₁ hdisj hmax
              he₀G he₀0 he₀1 hr (Or.inl ⟨he0, u, v, huv, hnot⟩)
          · have hacyc_ins : (graphOf G (insert e F₁)).IsAcyclic := by
              rw [huv]; exact isAcyclic_insert hacyc₁ hnot
            have hbig := hmax F₀ (insert e F₁) hsub₀
              (Finset.insert_subset_iff.mpr ⟨heG, hsub₁⟩) hacyc₀ hacyc_ins
              (Finset.disjoint_insert_right.mpr ⟨he0, hdisj⟩)
            rw [Finset.card_insert_of_notMem he1] at hbig
            omega
        obtain ⟨p, hp⟩ := exists_isPath_of_reachable hreachF1
        apply walk_lift p
        intro f hf_p
        have hfF1 : f ∈ F₁ := walk_edges_mem p f hf_p
        have hifc : InFundCycle G F₁ e f := by
          rw [huv]
          exact (inFundCycle_iff_mem_path hacyc₁ p hp hfF1).mpr hf_p
        have hst : Step G F₀ F₁ e f := by
          by_cases he0 : e ∈ F₀
          · exact Or.inl ⟨he0, hifc⟩
          · exact Or.inr (Or.inr ⟨heG, he0, he1, Or.inr hifc⟩)
        have hfA : f ∈ A := Finset.mem_filter.mpr
          ⟨hsub₁ hfF1, e₀, he₀G, he₀0, he₀1, hr.tail hst⟩
        exact Finset.mem_inter.mpr ⟨hfA, hfF1⟩
    have hreq0 : ∀ x y, (graphOf G A).Reachable x y ↔ (graphOf G (A ∩ F₀)).Reachable x y := by
      intro x y
      constructor
      · intro hr
        rcases hr with ⟨p⟩
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          exact (hA_reach0 s(a, b) (graphOf_adj.mp hab).2 a b rfl).trans ih
      · exact reachable_of_subset Finset.inter_subset_left
    have hreq1 : ∀ x y, (graphOf G A).Reachable x y ↔ (graphOf G (A ∩ F₁)).Reachable x y := by
      intro x y
      constructor
      · intro hr
        rcases hr with ⟨p⟩
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          exact (hA_reach1 s(a, b) (graphOf_adj.mp hab).2 a b rfl).trans ih
      · exact reachable_of_subset Finset.inter_subset_left
    let t := Fintype.card (graphOf G A).ConnectedComponent
    have hcc0 : Fintype.card (graphOf G (A ∩ F₀)).ConnectedComponent = t := by
      refine Fintype.card_congr ?_
      refine Equiv.ofBijective
        (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (graphOf_mono Finset.inter_subset_left)))
        ⟨?_, ?_⟩
      · intro c₁ c₂
        refine SimpleGraph.ConnectedComponent.ind (fun x =>
          SimpleGraph.ConnectedComponent.ind (fun y h => ?_) c₂) c₁
        exact SimpleGraph.ConnectedComponent.eq.mpr ((hreq0 x y).mp (SimpleGraph.ConnectedComponent.exact h))
      · intro c
        exact SimpleGraph.ConnectedComponent.ind (fun x =>
          ⟨(graphOf G (A ∩ F₀)).connectedComponentMk x, rfl⟩) c
    have hcc1 : Fintype.card (graphOf G (A ∩ F₁)).ConnectedComponent = t := by
      refine Fintype.card_congr ?_
      refine Equiv.ofBijective
        (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (graphOf_mono Finset.inter_subset_left)))
        ⟨?_, ?_⟩
      · intro c₁ c₂
        refine SimpleGraph.ConnectedComponent.ind (fun x =>
          SimpleGraph.ConnectedComponent.ind (fun y h => ?_) c₂) c₁
        exact SimpleGraph.ConnectedComponent.eq.mpr ((hreq1 x y).mp (SimpleGraph.ConnectedComponent.exact h))
      · intro c
        exact SimpleGraph.ConnectedComponent.ind (fun x =>
          ⟨(graphOf G (A ∩ F₁)).connectedComponentMk x, rfl⟩) c
    have hid0 := card_add_components_of_isAcyclic G (A ∩ F₀)
      (Finset.inter_subset_right.trans hsub₀) (isAcyclic_of_subset Finset.inter_subset_right hacyc₀)
    have hid1 := card_add_components_of_isAcyclic G (A ∩ F₁)
      (Finset.inter_subset_right.trans hsub₁) (isAcyclic_of_subset Finset.inter_subset_right hacyc₁)
    rw [hcc0] at hid0
    rw [hcc1] at hid1
    have hle0 : (A ∩ F₀).card ≤ F₀.card := Finset.card_le_card Finset.inter_subset_right
    have hle1 : (A ∩ F₁).card ≤ F₁.card := Finset.card_le_card Finset.inter_subset_right
    have ht2 : 2 ≤ t := by omega
    have hcross_lo := cross_edges_ge_two_mul_components hpaths A ht2
    have hcross_sub : G.edgeFinset.filter (fun e => ∃ x y, e = s(x, y) ∧ ¬ (graphOf G A).Reachable x y) ⊆
        (F₀ \ (A ∩ F₀)) ∪ (F₁ \ (A ∩ F₁)) := by
      intro e he
      obtain ⟨heG, x, y, rfl, hnr⟩ := Finset.mem_filter.mp he
      have henotA : s(x, y) ∉ A := fun h =>
        hnr (graphOf_adj.mpr ⟨SimpleGraph.mem_edgeFinset.mp heG, h⟩).reachable
      by_cases h0 : s(x, y) ∈ F₀
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h0, fun h => henotA (Finset.mem_inter.mp h).1⟩)
      · by_cases h1 : s(x, y) ∈ F₁
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h1, fun h => henotA (Finset.mem_inter.mp h).1⟩)
        · exact absurd (hfree_in_A _ heG h0 h1) henotA
    have hcross_hi : (G.edgeFinset.filter (fun e => ∃ x y, e = s(x, y) ∧ ¬ (graphOf G A).Reachable x y)).card ≤
        (F₀.card - (A ∩ F₀).card) + (F₁.card - (A ∩ F₁).card) := by
      calc _ ≤ ((F₀ \ (A ∩ F₀)) ∪ (F₁ \ (A ∩ F₁))).card := Finset.card_le_card hcross_sub
        _ ≤ (F₀ \ (A ∩ F₀)).card + (F₁ \ (A ∩ F₁)).card := Finset.card_union_le _ _
        _ = (F₀.card - (A ∩ F₀).card) + (F₁.card - (A ∩ F₁).card) := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
              Finset.card_sdiff_of_subset Finset.inter_subset_right]
    omega
  have hid0 := card_add_components_of_isAcyclic G F₀ hsub₀ hacyc₀
  have hid1 := card_add_components_of_isAcyclic G F₁ hsub₁ hacyc₁
  have hcc0_pos : 1 ≤ Fintype.card (graphOf G F₀).ConnectedComponent := by
    obtain ⟨v, _⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨(graphOf G F₀).connectedComponentMk v⟩
  have hcc1_pos : 1 ≤ Fintype.card (graphOf G F₁).ConnectedComponent := by
    obtain ⟨v, _⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨(graphOf G F₁).connectedComponentMk v⟩
  have hcc0_eq : Fintype.card (graphOf G F₀).ConnectedComponent = 1 := by omega
  have hcc1_eq : Fintype.card (graphOf G F₁).ConnectedComponent = 1 := by omega
  have hconn0 : ∀ u v : V, (graphOf G F₀).Reachable u v := fun u v =>
    SimpleGraph.ConnectedComponent.exact
      (Fintype.card_le_one_iff.mp (le_of_eq hcc0_eq) _ _)
  have hconn1 : ∀ u v : V, (graphOf G F₁).Reachable u v := fun u v =>
    SimpleGraph.ConnectedComponent.exact
      (Fintype.card_le_one_iff.mp (le_of_eq hcc1_eq) _ _)
  refine ⟨fun e => if e ∈ F₀ then 0 else 1, ?_⟩
  intro i S ⟨u, _, hu⟩ ⟨v, _, hv⟩
  fin_cases i
  · obtain ⟨p⟩ := hconn0 u v
    have hwalk : ∀ {a b : V} (q : (graphOf G F₀).Walk a b), a ∈ S → b ∉ S →
        ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ (if s(x, y) ∈ F₀ then (0 : Fin 2) else 1) = 0 := by
      intro a b q ha hb
      induction q with
      | nil => exact absurd ha hb
      | @cons x y z hxy q' ih =>
        by_cases hy : y ∈ S
        · exact ih hy hb
        · obtain ⟨hg, hf⟩ := graphOf_adj.mp hxy
          exact ⟨x, ha, y, hy, hg, by simp [hf]⟩
    exact hwalk p hu hv
  · obtain ⟨p⟩ := hconn1 u v
    have hwalk : ∀ {a b : V} (q : (graphOf G F₁).Walk a b), a ∈ S → b ∉ S →
        ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ (if s(x, y) ∈ F₀ then (0 : Fin 2) else 1) = 1 := by
      intro a b q ha hb
      induction q with
      | nil => exact absurd ha hb
      | @cons x y z hxy q' ih =>
        by_cases hy : y ∈ S
        · exact ih hy hb
        · obtain ⟨hg, hf⟩ := graphOf_adj.mp hxy
          have hnot0 : s(x, y) ∉ F₀ := Finset.disjoint_right.mp hdisj hf
          exact ⟨x, ha, y, hy, hg, by simp [hnot0]⟩
    exact hwalk p hu hv

end OpgKriesellsH1Proof

theorem OMA.solution : OMA.R_opg_kriesells_conjecture_R1_H1_R1.H1 :=
  OpgKriesellsH1Proof.kriesell_spanning_two
