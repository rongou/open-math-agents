import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H3.R1 of step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H3
-- Credit: @zepedroc

/-!
# A parity reduction for Fan's residual case

In a support-minimal bridgeless graph every series class contains at least two
edges. The complement of one representative from each class is a forest. If
the graph is bipartite and has more than `2n - 4` edges, this forest must be
spanning on the support. Each fundamental cycle then gives its representative
at least three mates, contradicting the edge count.

The resulting bound covers the case of two opposite odd vertices in a
four-cycle. Delete the two edges through one common neighbour, decompose the
even graph into cycles, and add the four-cycle. In the remaining odd-degree
case, it suffices to find finite edge sets of even incidence that collectively
meet every degree-two vertex within the length budget.
-/

open SimpleGraph Arxiv.«2607.06396»

namespace FanVertexSeries

variable {V : Type} {G : SimpleGraph V}

private theorem cycle_through_edge (hG : G.IsBridgeless) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ c : Cycle G, e ∈ c.edges := by
  have h := hG e he
  rw [isBridge_iff_forall_cycle_notMem he] at h
  push Not at h
  obtain ⟨u, p, hp, hep⟩ := h
  exact ⟨⟨u, p, hp⟩, hep⟩

private theorem support_witness
    (hmin : ∀ A : SimpleGraph V, A ≤ G → A.IsBridgeless → G.support ⊆ A.support → A = G)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ v ∈ G.support, ∀ c : Cycle G, v ∈ c.walk.support → e ∈ c.edges := by
  classical
  let used : Set (Sym2 V) := {f | ∃ c : Cycle G, e ∉ c.edges ∧ f ∈ c.edges}
  let A := G.deleteEdges usedᶜ
  have hused {f : Sym2 V} : f ∈ A.edgeSet ↔ f ∈ used := by
    change f ∈ (G.deleteEdges usedᶜ).edgeSet ↔ f ∈ used
    rw [G.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_compl_iff, not_not]
    exact ⟨And.right, fun ⟨c, hc, hf⟩ => ⟨c.walk.edges_subset_edgeSet hf, c, hc, hf⟩⟩
  have hbr : A.IsBridgeless := by
    intro f hf hb
    obtain ⟨c, hc, hfc⟩ := hused.mp hf
    have htransfer (d : Sym2 V) (hd : d ∈ c.walk.edges) : d ∈ A.edgeSet :=
      hused.mpr ⟨c, hc, hd⟩
    exact hb.notMem_edges_of_isCycle (c.isCycle.transfer htransfer)
      (by simpa only [Walk.edges_transfer, Cycle.edges] using hfc)
  have hne : A ≠ G := by
    intro h
    obtain ⟨c, hc, hce⟩ := hused.mp (show e ∈ A.edgeSet by rwa [h])
    exact hc hce
  have hnot : ¬ G.support ⊆ A.support := fun h => hne (hmin A (G.deleteEdges_le usedᶜ) hbr h)
  obtain ⟨v, hv, hva⟩ := Set.not_subset.mp hnot
  refine ⟨v, hv, fun c hvc => ?_⟩
  by_contra hce
  obtain ⟨f, hf, hvf⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil c.isCycle.not_nil).mp hvc
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
  have hadj : A.Adj v w := hused.mpr ⟨c, hce, hf⟩
  exact hva hadj.mem_support_left

private theorem reachable_of_edge_reachable {A B : SimpleGraph V}
    (h : ∀ ⦃u v⦄, A.Adj u v → B.Reachable u v) {u v : V} (p : A.Walk u v) :
    B.Reachable u v := by
  induction p with
  | nil => exact Reachable.refl _
  | cons huv _ ih => exact (h huv).trans ih

private theorem cycle_mem_iff_of_forces (hG : G.IsBridgeless)
    {e f : Sym2 V} (hf : f ∈ G.edgeSet)
    (h : ∀ c : Cycle G, f ∈ c.edges → e ∈ c.edges) (c : Cycle G) :
    e ∈ c.edges ↔ f ∈ c.edges := by
  classical
  refine ⟨fun hce => ?_, h c⟩
  by_contra hcf
  obtain ⟨a, b⟩ := e
  obtain ⟨u, v⟩ := f
  have hef : s(a, b) ≠ s(u, v) := fun heq =>
    hcf ((congrArg (fun d : Sym2 V => d ∈ c.edges) heq).mp hce)
  let A := G.deleteEdges {s(a, b)}
  have hfA : s(u, v) ∈ A.edgeSet := by simp [A, edgeSet_deleteEdges, hf, Ne.symm hef]
  have hb : A.IsBridge s(u, v) := by
    apply (isBridge_iff_forall_cycle_notMem hfA).mpr
    intro x p hp hpf
    let c' : Cycle G := ⟨x, p.mapLe (G.deleteEdges_le _), by simpa using hp⟩
    have hpfe : s(a, b) ∈ p.edges := by
      simpa only [c', Cycle.edges, Walk.edges_mapLe_eq_edges] using
        h c' (by simpa only [c', Cycle.edges, Walk.edges_mapLe_eq_edges] using hpf)
    simpa [A, edgeSet_deleteEdges] using p.edges_subset_edgeSet hpfe
  have hne : ¬ G.IsBridge s(u, v) := hG _ hf
  have hreach : (G.deleteEdges {s(u, v)}).Reachable u v := by
    simpa only [isBridge_iff, not_not] using hne
  let B := G.deleteEdges {s(u, v)}
  have htransfer (d : Sym2 V) (hd : d ∈ c.walk.edges) : d ∈ B.edgeSet := by
    change d ∈ (G.deleteEdges {s(u, v)}).edgeSet
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨c.walk.edges_subset_edgeSet hd, fun heq => hcf (by simpa only [heq, Cycle.edges] using hd)⟩
  have hnotBridge : ¬ B.IsBridge s(a, b) := fun he =>
    he.notMem_edges_of_isCycle (c.isCycle.transfer htransfer)
      (by simpa only [Walk.edges_transfer, Cycle.edges] using hce)
  have hpath : (B.deleteEdges {s(a, b)}).Reachable a b := by
    simpa only [isBridge_iff, not_not] using hnotBridge
  have hstep {x y : V} (hxy : B.Adj x y) : (B.deleteEdges {s(a, b)}).Reachable x y := by
    by_cases hxy' : s(x, y) = s(a, b)
    · rw [Sym2.eq, Sym2.rel_iff'] at hxy'
      rcases hxy' with hxy' | hxy' <;> cases hxy'
      · exact hpath
      · exact hpath.symm
    · exact (deleteEdges_adj.mpr ⟨hxy, hxy'⟩).reachable
  obtain ⟨p⟩ := hreach
  have hreach' : (B.deleteEdges {s(a, b)}).Reachable u v :=
    reachable_of_edge_reachable (fun ⦃_ _⦄ h => hstep h) p
  apply isBridge_iff.mp hb
  simpa only [A, B, deleteEdges_deleteEdges, Set.union_comm {s(a, b)} {s(u, v)}] using
    hreach'

private theorem neighbors_on_based_cycle {v : V} {p : G.Walk v v} (hp : p.IsCycle) (w : V) :
    s(v, w) ∈ p.edges → w = p.snd ∨ w = p.penultimate := by
  cases p with
  | nil => simp
  | @cons _ x _ h q =>
    intro he
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · exact Or.inl (by simpa only [Walk.snd_cons] using Sym2.congr_right.mp he)
    · have hq := ((Walk.cons_isCycle_iff q h).mp hp).1
      have hqx : ¬ q.Nil := Walk.not_nil_of_isCycle_cons hp
      exact Or.inr (by simpa only [Walk.penultimate_cons_of_not_nil h q hqx] using
        hq.eq_penultimate_of_mem_edges he)

/-- Every edge has a degree-two vertex whose occurrence in a cycle is equivalent to that edge's. -/
private theorem edge_has_degree_two_witness [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsBridgeless)
    (hmin : ∀ A : SimpleGraph V, A ≤ G → A.IsBridgeless → G.support ⊆ A.support → A = G)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ v, G.degree v = 2 ∧ ∀ c : Cycle G, v ∈ c.walk.support ↔ e ∈ c.edges := by
  classical
  obtain ⟨v, hv, hforce⟩ := support_witness hmin he
  have hseries (w : V) (hw : G.Adj v w) (c : Cycle G) : e ∈ c.edges ↔ s(v, w) ∈ c.edges :=
    cycle_mem_iff_of_forces hG hw (fun d hd => hforce d (d.walk.fst_mem_support_of_mem_edges hd)) c
  obtain ⟨w, hw⟩ := G.mem_support.mp hv
  obtain ⟨c, hc⟩ := cycle_through_edge hG he
  have hvc := c.walk.fst_mem_support_of_mem_edges ((hseries w hw c).mp hc)
  let p := c.walk.rotate v hvc
  have hp := (Walk.isCycle_rotate hvc).mpr c.isCycle
  refine ⟨v, ?_, fun d => ⟨hforce d, fun hde => ?_⟩⟩
  · have hn : G.neighborFinset v = {p.snd, p.penultimate} := by
      ext y
      rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hy
        have hmem : s(v, y) ∈ p.edges :=
          (c.walk.rotate_edges v hvc).perm.mem_iff.mpr ((hseries y hy c).mp hc)
        exact neighbors_on_based_cycle hp y hmem
      · rintro (rfl | rfl)
        · exact p.adj_snd hp.not_nil
        · exact (p.adj_penultimate hp.not_nil).symm
    rw [← card_neighborFinset_eq_degree, hn, Finset.card_pair hp.snd_ne_penultimate]
  · exact d.walk.fst_mem_support_of_mem_edges ((hseries w hw d).mp hde)

/-- It suffices to cover the degree-two vertices in the residual case. -/
private theorem edgeCover_of_degree_two_cover [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsBridgeless)
    (hmin : ∀ A : SimpleGraph V, A ≤ G → A.IsBridgeless → G.support ⊆ A.support → A = G)
    {C : Multiset (Cycle G)}
    (hC : ∀ v, G.degree v = 2 → ∃ c ∈ C, v ∈ c.walk.support) : IsCycleCover G C := by
  intro e he
  obtain ⟨v, hv, hve⟩ := edge_has_degree_two_witness hG hmin (mem_edgeFinset.mp he)
  obtain ⟨c, hc, hvc⟩ := hC v hv
  exact ⟨c, hc, (hve c).mp hvc⟩

end FanVertexSeries

/- The even-degree case of Fan's residual bound. The Veblen proof below is
adapted from the Alon–Tarsi R1.H2.R1 reduction by @sovrana. -/

open Finset SimpleGraph Arxiv.«2607.06396»

namespace FanVertexEven

/-- A graph with an edge in which every degree is even contains a cycle: the last vertex of a
longest path has a second neighbour, which must lie on the path. -/
private lemma exists_cycle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hev : ∀ v, Even (G.degree v)) {a b : V} (hab : G.Adj a b) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
  classical
  by_contra hno
  push Not at hno
  have hac : G.IsAcyclic := fun u c hc => hno u c hc
  let P : ℕ → Prop := fun n => ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n
  have hbound : ∀ n, P n → n ≤ Fintype.card V := by
    rintro n ⟨u, v, p, hp, rfl⟩
    exact hp.length_lt.le
  have h1 : P 1 := ⟨a, b, Walk.cons hab Walk.nil, by simp [hab.ne], by simp⟩
  have hN : P (Nat.findGreatest P (Fintype.card V)) := Nat.findGreatest_spec (hbound 1 h1) h1
  have hN1 : 1 ≤ Nat.findGreatest P (Fintype.card V) := Nat.le_findGreatest (hbound 1 h1) h1
  obtain ⟨u, v, p, hp, hlen⟩ := hN
  have hnil : ¬ p.Nil := by
    intro h
    rw [← Walk.length_eq_zero_iff] at h
    omega
  have hpen : G.Adj p.penultimate v := p.adj_penultimate hnil
  have hmem : p.penultimate ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]; exact hpen.symm
  have hpos : 0 < G.degree v := by
    rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨_, hmem⟩
  have h2 : 1 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    obtain ⟨k, hk⟩ := hev v
    omega
  obtain ⟨w, hw, hwne⟩ := exists_mem_ne h2 p.penultimate
  rw [mem_neighborFinset] at hw
  by_cases hws : w ∈ p.support
  · exact hwne (hac.eq_penultimate_of_adj_end hp hw hws)
  · have hp' : (p.concat hw).IsPath := hp.concat hws hw
    have hP : P (p.length + 1) := ⟨u, w, p.concat hw, hp', by simp⟩
    have hle := hbound _ hP
    exact Nat.findGreatest_is_greatest (by omega) hle hP

/-- Deleting the edges of a closed trail keeps every degree even. -/
private lemma even_degree_delete {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hev : ∀ v, Even (G.degree v)) {u : V} (c : G.Walk u u)
    (hc : c.IsTrail) [DecidableRel (G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).Adj] (x : V) :
    Even ((G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).degree x) := by
  set S : Finset (Sym2 V) := c.edges.toFinset with hS
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rw [hS, List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hcnt : Even (c.edges.countP fun e => decide (x ∈ e)) :=
    (hc.even_countP_edges_iff x).mpr (fun h => absurd rfl h)
  have hcnt' : (c.edges.countP fun e => decide (x ∈ e)) = (S.filter (x ∈ ·)).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hc.edges_nodup.filter _),
      hS, List.toFinset_filter]
    simp
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, edgeFinset_deleteEdges]
  have hfs : (G.edgeFinset \ S).filter (x ∈ ·) = (G.edgeFinset.filter (x ∈ ·)) \ (S.filter (x ∈ ·)) := by
    ext e; simp only [mem_filter, mem_sdiff]; tauto
  have hfsub : S.filter (x ∈ ·) ⊆ G.edgeFinset.filter (x ∈ ·) := filter_subset_filter _ hsub
  rw [hfs, card_sdiff_of_subset hfsub, ← hcnt']
  have hA : Even (G.edgeFinset.filter (x ∈ ·)).card := by
    rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]; exact hev x
  have hle : (c.edges.countP fun e => decide (x ∈ e)) ≤ (G.edgeFinset.filter (x ∈ ·)).card := by
    rw [hcnt']; exact card_le_card hfsub
  exact (Nat.even_sub hle).mpr (iff_of_true hA hcnt)

/-- Veblen's theorem, as a cycle cover: induction on the number of edges. -/
private theorem veblen {V : Type} [Fintype V] [DecidableEq V] : ∀ (n : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj], #G.edgeFinset = n → (∀ v, Even (G.degree v)) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        Arxiv.«2607.06396».totalLength C ≤ #G.edgeFinset := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ hn hev
  classical
  by_cases hE : G.edgeFinset = ∅
  · exact ⟨0, (Arxiv.«2607.06396».isCycleCover_zero_iff G).mpr hE, by simp⟩
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hE
  induction e using Sym2.ind with
  | _ a b =>
  have hab : G.Adj a b := mem_edgeFinset.mp he
  obtain ⟨u, c, hc⟩ := exists_cycle G hev hab
  set S : Finset (Sym2 V) := c.edges.toFinset with hS
  set G' := G.deleteEdges (S : Set (Sym2 V)) with hG'
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rw [hS, List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hScard : #S = c.length := by
    rw [hS, List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hE' : G'.edgeFinset = G.edgeFinset \ S := by
    convert edgeFinset_deleteEdges (G := G) S
  have hcard' : #G'.edgeFinset + c.length = #G.edgeFinset := by
    rw [hE', card_sdiff_of_subset hsub, hScard]
    have := card_le_card hsub
    omega
  have hev' : ∀ v, Even (G'.degree v) := fun v => even_degree_delete G hev c hc.isTrail v
  obtain ⟨C', hC', hlen'⟩ := ih #G'.edgeFinset (by omega) G' rfl hev'
  have hle : G' ≤ G := deleteEdges_le _
  let f : Cycle G' → Cycle G := fun d => ⟨d.base, d.walk.mapLe hle, (Walk.isCycle_mapLe hle).mpr d.isCycle⟩
  refine ⟨⟨u, c, hc⟩ ::ₘ C'.map f, ?_, ?_⟩
  · intro e he
    by_cases heS : e ∈ S
    · refine ⟨⟨u, c, hc⟩, Multiset.mem_cons_self _ _, ?_⟩
      rw [hS, List.mem_toFinset] at heS
      exact heS
    · have he' : e ∈ G'.edgeFinset := by rw [hE']; exact mem_sdiff.mpr ⟨he, heS⟩
      obtain ⟨d, hd, hed⟩ := hC' e he'
      refine ⟨f d, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem f hd), ?_⟩
      show e ∈ (d.walk.mapLe hle).edges
      rw [Walk.edges_mapLe_eq_edges]; exact hed
  · have hmap : Arxiv.«2607.06396».totalLength (C'.map f) = Arxiv.«2607.06396».totalLength C' := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      exact Walk.length_mapLe hle d.walk
    have hcons : Arxiv.«2607.06396».totalLength (⟨u, c, hc⟩ ::ₘ C'.map f) =
        c.length + Arxiv.«2607.06396».totalLength (C'.map f) := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_cons, Multiset.sum_cons]
      rfl
    rw [hcons, hmap]
    omega

end FanVertexEven

open Finset SimpleGraph Arxiv.«2607.06396»





namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H3_R1

private def OppositeOddVertices {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ a b x y : V, a ≠ b ∧ x ≠ y ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj a y ∧ G.Adj b y ∧
    ∀ z, ¬ Even (G.degree z) ↔ z = a ∨ z = b

private theorem cover_even_edges {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (A : SimpleGraph V) [DecidableRel A.Adj]
    (hAG : A ≤ G) (hev : ∀ v, Even (A.degree v)) :
    ∃ C : Multiset (Cycle G), (∀ e ∈ A.edgeFinset, ∃ c ∈ C, e ∈ c.edges) ∧
      totalLength C ≤ A.edgeFinset.card := by
  obtain ⟨C, hC, hlen⟩ := FanVertexEven.veblen _ A rfl hev
  let f (c : Cycle A) : Cycle G := ⟨c.base, c.walk.mapLe hAG, by simpa using c.isCycle⟩
  refine ⟨C.map f, ?_, ?_⟩
  · intro e he
    obtain ⟨c, hc, hce⟩ := hC e he
    exact ⟨f c, Multiset.mem_map_of_mem f hc, by simpa [f, Cycle.edges] using hce⟩
  · have hmap : totalLength (C.map f) = totalLength C := by
      simp only [totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro c _
      exact Walk.length_mapLe hAG c.walk
    exact hmap ▸ hlen

private theorem cover_even_family {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (family : List (Finset (Sym2 V)))
    (hf : ∀ S ∈ family, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) :
    ∃ C : Multiset (Cycle G), (∀ S ∈ family, ∀ e ∈ S, ∃ c ∈ C, e ∈ c.edges) ∧
      totalLength C ≤ (family.map Finset.card).sum := by
  classical
  induction family with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons S family ih =>
    obtain ⟨hS, hSev⟩ := hf S (by simp)
    let A := G.deleteEdges (↑S : Set (Sym2 V))ᶜ
    have hA : A.edgeFinset = S := by
      ext e
      simp only [A, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_compl_iff, not_not, Finset.mem_coe]
      exact ⟨And.right, fun he => ⟨mem_edgeFinset.mp (hS he), he⟩⟩
    have hAev (v : V) : Even (A.degree v) := by
      rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, hA]
      exact hSev v
    obtain ⟨D, hD, hDlen⟩ := cover_even_edges A (G.deleteEdges_le _) hAev
    obtain ⟨C, hC, hClen⟩ := ih (fun S hS => hf S (List.mem_cons_of_mem _ hS))
    refine ⟨D + C, ?_, ?_⟩
    · intro T hT e he
      rcases List.mem_cons.mp hT with hTS | hT
      · subst T
        have heA : e ∈ A.edgeFinset := by rw [hA]; exact he
        obtain ⟨c, hc, hce⟩ := hD e heA
        exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
      · obtain ⟨c, hc, hce⟩ := hC T hT e he
        exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
    · rw [hA] at hDlen
      simpa [totalLength] using Nat.add_le_add hDlen hClen

private theorem degree_delete_add {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset (Sym2 V)) (hD : D ⊆ G.edgeFinset) (z : V)
    [DecidableRel (G.deleteEdges (D : Set (Sym2 V))).Adj] :
    (G.deleteEdges (D : Set (Sym2 V))).degree z + (D.filter (z ∈ ·)).card = G.degree z := by
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, edgeFinset_deleteEdges,
    ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
  have hdiff : (G.edgeFinset \ D).filter (z ∈ ·) =
      (G.edgeFinset.filter (z ∈ ·)) \ (D.filter (z ∈ ·)) := by
    ext e
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [hdiff, card_sdiff_add_card_eq_card (filter_subset_filter _ hD)]

private theorem cover_opposite_odd {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hodd : OppositeOddVertices G)
    (hbudget : G.edgeFinset.card + 4 ≤ 2 * G.support.ncard) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ totalLength C + 2 ≤ 2 * G.support.ncard := by
  classical
  obtain ⟨a, b, x, y, hab, hxy, hax, hbx, hay, hby, hodd⟩ := hodd
  let D : Finset (Sym2 V) := {s(a, x), s(x, b)}
  have hne : s(a, x) ≠ s(x, b) := by
    rw [Sym2.eq_swap (a := a) (b := x)]
    exact fun h => hab (Sym2.congr_right.mp h)
  have hD : D ⊆ G.edgeFinset := by
    intro e he
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_edgeFinset.mpr hax
    · exact mem_edgeFinset.mpr hbx.symm
  let A := G.deleteEdges (D : Set (Sym2 V))
  have hA : A.edgeFinset = G.edgeFinset \ D := edgeFinset_deleteEdges D
  have hAcard : A.edgeFinset.card + 2 = G.edgeFinset.card := by
    have hDcard : D.card = 2 := Finset.card_pair hne
    rw [← hDcard, hA, card_sdiff_add_card_eq_card hD]
  have hAev (z : V) : Even (A.degree z) := by
    have hdeg := degree_delete_add G D hD z
    change A.degree z + (D.filter (z ∈ ·)).card = G.degree z at hdeg
    have hcount : (D.filter (z ∈ ·)).card =
        (if z = a ∨ z = x then 1 else 0) + (if z = x ∨ z = b then 1 else 0) := by
      simp only [D, Finset.filter_insert, Finset.filter_singleton, Sym2.mem_iff]
      split <;> split <;> simp [hne]
    rw [hcount] at hdeg
    rw [Nat.even_iff]
    by_cases hza : z = a
    · subst z
      have ho := (hodd a).mpr (Or.inl rfl)
      rw [Nat.even_iff] at ho
      simp [hab, hax.ne] at hdeg
      omega
    by_cases hzb : z = b
    · subst z
      have ho := (hodd b).mpr (Or.inr rfl)
      rw [Nat.even_iff] at ho
      simp [hab.symm, hbx.ne] at hdeg
      omega
    have ho := hodd z
    have he : Even (G.degree z) := by simpa [hza, hzb] using ho
    rw [Nat.even_iff] at he
    by_cases hzx : z = x <;> simp [hza, hzb, hzx] at hdeg <;> omega
  let p : G.Walk x a := Walk.cons hbx.symm (Walk.cons hby (Walk.cons hay.symm Walk.nil))
  have hp : p.IsPath := by
    simp [p, Walk.isPath_def, hbx.ne.symm, hxy, hax.ne.symm, hby.ne, hab.symm, hay.ne.symm]
  have hpe : s(a, x) ∉ p.edges := by
    simp [p, Sym2.eq, Sym2.rel_iff', hab, hxy, hax.ne, hay.ne]
  let w := Walk.cons hax p
  let c : Cycle G := ⟨a, w, (Walk.cons_isCycle_iff p hax).mpr ⟨hp, hpe⟩⟩
  obtain ⟨C, hC, hlen⟩ := cover_even_edges A (G.deleteEdges_le _) hAev
  refine ⟨c ::ₘ C, ?_, ?_⟩
  · intro e he
    by_cases heD : e ∈ D
    · refine ⟨c, Multiset.mem_cons_self _ _, ?_⟩
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at heD
      rcases heD with rfl | rfl <;> simp [c, w, p, Cycle.edges]
    · obtain ⟨d, hd, hde⟩ := hC e (hA ▸ mem_sdiff.mpr ⟨he, heD⟩)
      exact ⟨d, Multiset.mem_cons_of_mem hd, hde⟩
  · have hc : totalLength (c ::ₘ C) = 4 + totalLength C := by
      simp only [totalLength, Multiset.map_cons, Multiset.sum_cons]
      rfl
    omega

/-- A nonempty bipartite support-minimal bridgeless graph has at most 2n−4 edges. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → G.edgeFinset.Nonempty →
    (∃ side : V → Bool, ∀ u v, G.Adj u v → side u ≠ side v) →
    (∀ A : SimpleGraph V, A ≤ G → A.IsBridgeless → G.support ⊆ A.support → A = G) →
    G.edgeFinset.card + 4 ≤ 2 * G.support.ncard

/-- Find edge sets of even incidence that collectively meet the degree-two vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → G.edgeFinset.Nonempty →
    (∃ side : V → Bool, ∀ u v, G.Adj u v → side u ≠ side v) →
    6 * G.support.ncard < 5 * G.edgeFinset.card + 6 →
    (¬ ∃ (x : V) (S : Set V) (u v : V),
      u ≠ x ∧ v ≠ x ∧ u ∈ G.support ∧ v ∈ G.support ∧ u ∈ S ∧ v ∉ S ∧
      ∀ a b, a ≠ x → b ≠ x → G.Adj a b → (a ∈ S ↔ b ∈ S)) →
    (∀ A : SimpleGraph V, A ≤ G → A.IsBridgeless → G.support ⊆ A.support → A = G) →
    (∃ v, ¬ Even (G.degree v)) →
    ¬ (∃ a b x y : V, a ≠ b ∧ x ≠ y ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj a y ∧ G.Adj b y ∧
      ∀ z, ¬ Even (G.degree z) ↔ z = a ∨ z = b) →
    ∃ family : List (Finset (Sym2 V)),
      (∀ S ∈ family, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, G.degree v = 2 → ∃ S ∈ family, ∃ e ∈ S, v ∈ e) ∧
      (family.map Finset.card).sum + 2 ≤ 2 * G.support.ncard

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 V _ _ G _ hG hE hbip hd hs hm
  have hbudget := h1 V G hG hE hbip hm
  by_cases hev : ∀ v, Even (G.degree v)
  · obtain ⟨C, hC, hlen⟩ := FanVertexEven.veblen _ G rfl hev
    exact ⟨C, hC, by omega⟩
  by_cases hopp : OppositeOddVertices G
  · exact cover_opposite_odd G hopp hbudget
  push Not at hev
  obtain ⟨F, hF, hhit, hlen⟩ := h2 V G hG hE hbip hd hs hm hev hopp
  obtain ⟨C, hC, hClen⟩ := cover_even_family F hF
  refine ⟨C, FanVertexSeries.edgeCover_of_degree_two_cover hG hm ?_, by omega⟩
  intro v hv
  obtain ⟨S, hS, e, he, hve⟩ := hhit v hv
  obtain ⟨c, hc, hce⟩ := hC S hS e he
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact ⟨c, hc, c.walk.fst_mem_support_of_mem_edges hce⟩

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H3_R1
