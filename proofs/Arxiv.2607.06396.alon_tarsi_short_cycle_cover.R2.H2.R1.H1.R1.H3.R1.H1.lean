import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H3_R1

-- Proof of Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H3.R1.H1
-- Credit: @zepedroc

/-! A nonempty bipartite support-minimal bridgeless graph has at most `2n - 4` edges: the edges
split into series classes of size at least two; removing one representative per class leaves a
forest, and in the extremal case every representative closes an even cycle of length at least
four, forcing three further edges in its class. -/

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

private def cycleSeries (G : SimpleGraph V) : Setoid (Sym2 V) where
  r e f := ∀ c : Cycle G, e ∈ c.edges ↔ f ∈ c.edges
  iseqv := ⟨fun _ _ => Iff.rfl, fun h c => (h c).symm, fun h k c => (h c).trans (k c)⟩

private theorem has_series_mate [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsBridgeless)
    (hmin : ∀ A : SimpleGraph V, A ≤ G → A.IsBridgeless → G.support ⊆ A.support → A = G)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ f, f ≠ e ∧ (cycleSeries G).r e f := by
  classical
  obtain ⟨v, hv, hve⟩ := edge_has_degree_two_witness hG hmin he
  have hcard : 1 < (G.neighborFinset v).card := by simp [hv]
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  have hseries (w : V) (hw : G.Adj v w) : (cycleSeries G).r e s(v, w) :=
    fun c => cycle_mem_iff_of_forces hG hw (fun d hd =>
      (hve d).mp (d.walk.fst_mem_support_of_mem_edges hd)) c
  by_cases hx' : s(v, x) = e
  · refine ⟨s(v, y), ?_, hseries y (by simpa using hy)⟩
    exact fun hy' => hxy (Sym2.congr_right.mp (hx'.trans hy'.symm))
  · exact ⟨s(v, x), hx', hseries x (by simpa using hx)⟩

/-- The complement of one representative per series class is a forest. -/
private theorem edge_partition_into_forests [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsBridgeless) :
    ∃ A B : SimpleGraph V, B.IsAcyclic ∧ A ⊔ B = G ∧
      Disjoint A.edgeSet B.edgeSet ∧
      (∀ e ∈ G.edgeSet, ∃ f ∈ A.edgeSet, (cycleSeries G).r e f) ∧
      (∀ e ∈ A.edgeSet, ∀ f ∈ A.edgeSet, (cycleSeries G).r e f → e = f) := by
  classical
  let rep (e : Sym2 V) : Sym2 V := (Quotient.mk (cycleSeries G) e).out
  have hrep (e : Sym2 V) : (cycleSeries G).r e (rep e) :=
    Quotient.exact (Quotient.out_eq _).symm
  have hrep_eq {e f : Sym2 V} (h : (cycleSeries G).r e f) : rep e = rep f :=
    congrArg Quotient.out (Quotient.sound h : Quotient.mk (cycleSeries G) e = Quotient.mk _ f)
  let S : Set (Sym2 V) := {e | rep e = e}
  let A := G.deleteEdges Sᶜ
  let B := G.deleteEdges S
  have ha (e : Sym2 V) : e ∈ A.edgeSet ↔ e ∈ G.edgeSet ∧ rep e = e := by
    simp [A, edgeSet_deleteEdges, S]
  have hb (e : Sym2 V) : e ∈ B.edgeSet ↔ e ∈ G.edgeSet ∧ rep e ≠ e := by
    simp [B, edgeSet_deleteEdges, S]
  refine ⟨A, B, ?_, ?_, Set.disjoint_left.mpr (fun e he hf => (hb e |>.mp hf).2 (ha e |>.mp he).2), ?_, ?_⟩
  · intro u p hp
    let c : Cycle G := ⟨u, p.mapLe (G.deleteEdges_le _), by simpa using hp⟩
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil p.edges (Walk.edges_eq_nil.not.mpr hp.not_nil)
    have hec : e ∈ c.edges := by simpa only [c, Cycle.edges, Walk.edges_mapLe_eq_edges] using he
    have hrp : rep e ∈ p.edges := by
      simpa only [c, Cycle.edges, Walk.edges_mapLe_eq_edges] using (hrep e c).mp hec
    exact ((hb (rep e)).mp (p.edges_subset_edgeSet hrp)).2 (hrep_eq (hrep e)).symm
  · apply edgeSet_injective
    rw [edgeSet_sup]
    ext e
    simp only [Set.mem_union, ha, hb]
    tauto
  · intro e he
    obtain ⟨c, hc⟩ := cycle_through_edge hG he
    exact ⟨rep e, (ha _).mpr ⟨c.walk.edges_subset_edgeSet ((hrep e c).mp hc),
      (hrep_eq (hrep e)).symm⟩, hrep e⟩
  · intro e he f hf h
    exact ((ha e).mp he).2.symm.trans ((hrep_eq h).trans ((ha f).mp hf).2)


end FanVertexSeries

open Finset SimpleGraph Arxiv.«2607.06396»

namespace FanVertexSeries

private theorem series_card_le {V : Type} [Fintype V] {G A B : SimpleGraph V}
    [DecidableRel A.Adj] [DecidableRel B.Adj] (k : ℕ)
    (hunique : ∀ e ∈ A.edgeSet, ∀ f ∈ A.edgeSet, (cycleSeries G).r e f → e = f)
    (hmates : ∀ e : ↥A.edgeFinset, ∃ d : Fin k ↪ ↥B.edgeFinset,
      ∀ i, (cycleSeries G).r e (d i)) : k * A.edgeFinset.card ≤ B.edgeFinset.card := by
  choose d hd using hmates
  let f : ↥A.edgeFinset × Fin k → ↥B.edgeFinset := fun p => d p.1 p.2
  have hf : Function.Injective f := by
    rintro ⟨e, i⟩ ⟨g, j⟩ hij
    change d e i = d g j at hij
    have hr : (cycleSeries G).r (e : Sym2 V) g := fun c =>
      (hd e i c).trans (by rw [hij]; exact (hd g j c).symm)
    have h : e = g :=
      Subtype.ext (hunique e (mem_edgeFinset.mp e.property) g (mem_edgeFinset.mp g.property) hr)
    subst g
    cases (d e).injective hij
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.mul_comm] using Fintype.card_le_of_injective f hf

private theorem even_walk_length {V : Type} {G : SimpleGraph V}
    (side : V → Bool) (hc : ∀ u v, G.Adj u v → side u ≠ side v)
    {u v : V} (p : G.Walk u v) : Even p.length ↔ side u = side v := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
      have h := hc a b hab
      rw [Walk.length_cons, Nat.even_add_one, ih]
      cases ha : side a <;> cases hb : side b <;> cases hc : side c <;> simp_all

private theorem edge_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsBridgeless) (hE : G.edgeFinset.Nonempty)
    (hbip : ∃ side : V → Bool, ∀ u v, G.Adj u v → side u ≠ side v)
    (hmin : ∀ A : SimpleGraph V, A ≤ G → A.IsBridgeless → G.support ⊆ A.support → A = G) :
    G.edgeFinset.card + 4 ≤ 2 * G.support.ncard := by
  classical
  obtain ⟨A, B, hB, hAB, hdis, hrep, hunique⟩ := edge_partition_into_forests hG
  have hAG : A ≤ G := hAB ▸ le_sup_left
  have hBG : B ≤ G := hAB ▸ le_sup_right
  have hedge {e : Sym2 V} : e ∈ G.edgeSet ↔ e ∈ A.edgeSet ∨ e ∈ B.edgeSet := by
    rw [← hAB, edgeSet_sup]; rfl
  have hcard : G.edgeFinset.card = A.edgeFinset.card + B.edgeFinset.card := by
    have hdis' : Disjoint A.edgeFinset B.edgeFinset := by
      simpa [Finset.disjoint_left, Set.disjoint_left] using hdis
    rw [← Finset.card_union_of_disjoint hdis']
    congr 1
    ext e
    simpa only [Finset.mem_union, mem_edgeFinset] using hedge (e := e)
  have hA_ne : 0 < A.edgeFinset.card := by
    obtain ⟨e, he⟩ := hE
    obtain ⟨f, hf, _⟩ := hrep e (mem_edgeFinset.mp he)
    exact card_pos.mpr ⟨f, mem_edgeFinset.mpr hf⟩
  have hsmall : A.edgeFinset.card ≤ B.edgeFinset.card := by
    simpa using series_card_le (G := G) 1 hunique (by
      intro e
      have he := mem_edgeFinset.mp e.property
      obtain ⟨f, hfe, hrel⟩ := has_series_mate hG hmin (edgeSet_mono hAG he)
      obtain ⟨c, hc⟩ := cycle_through_edge hG (edgeSet_mono hAG he)
      have hf : f ∈ G.edgeSet := c.walk.edges_subset_edgeSet ((hrel c).mp hc)
      have hfB : f ∈ B.edgeSet := (hedge.mp hf).resolve_left
        (fun hfA => hfe (hunique e he f hfA hrel).symm)
      exact ⟨⟨fun _ => ⟨f, mem_edgeFinset.mpr hfB⟩, fun _ _ _ => Subsingleton.elim _ _⟩,
        fun _ => hrel⟩)
  by_contra! hbad
  obtain ⟨e, he⟩ := hE
  obtain ⟨u, v⟩ := e
  have huv : G.Adj u v := mem_edgeFinset.mp he
  let : Nonempty G.support := ⟨⟨u, huv.mem_support_left⟩⟩
  have hBcard : (B.induce G.support).edgeFinset.card = B.edgeFinset.card :=
    card_edgeFinset_induce_of_support_subset (support_mono hBG)
  have hV : Fintype.card G.support = G.support.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  obtain ⟨T, hT, _, htree⟩ :=
    connected_top.exists_isTree_le_of_le_of_isAcyclic le_top (hB.induce G.support)
  have hTcard := htree.card_edgeFinset
  have hTle := Finset.card_le_card (edgeFinset_mono hT)
  have hBtree : (B.induce G.support).Connected := by
    have hEq : (B.induce G.support).edgeFinset = T.edgeFinset := by
      apply Finset.eq_of_subset_of_card_le (edgeFinset_mono hT)
      omega
    have hgraph := edgeFinset_inj.mp hEq
    exact hgraph ▸ htree.connected
  have hlarge : 3 * A.edgeFinset.card ≤ B.edgeFinset.card := by
    apply series_card_le (G := G) 3 hunique
    intro e
    obtain ⟨e, he⟩ := e
    obtain ⟨a, b⟩ := e
    have heA : s(a, b) ∈ A.edgeSet := mem_edgeFinset.mp he
    have hab : G.Adj a b := hAG (mem_edgeFinset.mp he)
    obtain ⟨q, hq⟩ := hBtree.exists_isPath ⟨b, hab.mem_support_right⟩ ⟨a, hab.mem_support_left⟩
    let j : B.induce G.support →g B := ⟨Subtype.val, fun h => h⟩
    let p : B.Walk b a := q.map j
    have hp : p.IsPath := (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr hq
    have heB : s(a, b) ∉ B.edgeSet := Set.disjoint_left.mp hdis heA
    have hpe : s(a, b) ∉ (p.mapLe hBG).edges := by
      rw [Walk.edges_mapLe_eq_edges]
      exact fun he => heB (p.edges_subset_edgeSet he)
    let w := Walk.cons hab (p.mapLe hBG)
    have hw : w.IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨by simpa using hp, hpe⟩
    let c : Cycle G := ⟨a, w, hw⟩
    have hc : c.edges = s(a, b) :: p.edges := by
      simp [c, Cycle.edges, w]
    obtain ⟨side, hside⟩ := hbip
    have hlen : 3 ≤ p.edges.length := by
      have hmin := hw.three_le_length
      have hev := (even_walk_length side hside w).mpr rfl
      simp only [w, Walk.length_cons, Walk.length_mapLe] at hmin hev
      obtain ⟨k, hk⟩ := hev
      rw [Walk.length_edges]
      omega
    let idx (i : Fin 3) : Fin p.edges.length := ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩
    let f (i : Fin 3) : ↥B.edgeFinset :=
      ⟨p.edges.get (idx i), mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.get_mem _ _))⟩
    have hf : Function.Injective f := by
      intro i j h
      have hh := hp.isTrail.edges_nodup.injective_get (congrArg Subtype.val h)
      exact Fin.ext (congrArg (fun a : Fin p.edges.length => a.val) hh)
    refine ⟨⟨f, hf⟩, fun i => ?_⟩
    have hfc : (f i : Sym2 V) ∈ c.edges := hc ▸ List.mem_cons_of_mem _ (List.get_mem _ _)
    obtain ⟨g, hg, hfg⟩ := hrep _ (c.walk.edges_subset_edgeSet hfc)
    have hgc := (hfg c).mp hfc
    rw [hc, List.mem_cons] at hgc
    obtain rfl | hgB := hgc
    · exact fun d => (hfg d).symm
    · exact False.elim (Set.disjoint_left.mp hdis hg (p.edges_subset_edgeSet hgB))
  have hBmax : B.edgeFinset.card + 1 ≤ G.support.ncard := by omega
  omega

end FanVertexSeries

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro V _ _ G _ hG hE hbip hmin
  exact FanVertexSeries.edge_bound G hG hE hbip hmin
