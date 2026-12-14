import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1

-- Step opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H1: hypothesis H1 of reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1
-- Credit: @YevhenDiachenko0

/-!
# Minimal graphs with a prescribed number of spanning trees, step H1

`α (d * q) ≤ α d + α q` for `d, q ≥ 3`.

Take a graph `G₁` on `α d` vertices with exactly `d` spanning trees and a graph `G₂` on `α q`
vertices with exactly `q` spanning trees, and join them by one bridge edge. Every spanning tree
of the join contains the bridge and restricts to a spanning tree on each side, and conversely,
so the join has exactly `d * q` spanning trees on `α d + α q` vertices.

Both minima are attained because the cycle `C_n` (`n ≥ 3`) has exactly `n` spanning trees: its
edge set minus any one edge (every edge lies on the Eulerian cycle, so it is not a bridge).

Edge counts do the bookkeeping: a graph on finitely many vertices is a tree iff it is connected
with one edge fewer than vertices, and an acyclic graph extends to a spanning tree of the
complete graph, so it has at most that many edges and is a tree when equality holds.
-/

namespace OMA.K1_opg_mgst_H1

open SimpleGraph

variable {V W : Type*}

/-- The edge sets of spanning trees of `G` (the set counted by `numSpanningTrees`). -/
def ST (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {T | T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsTree}

theorem es_from {G : SimpleGraph V} {T : Set (Sym2 V)} (h : T ⊆ G.edgeSet) :
    (fromEdgeSet T).edgeSet = T := by
  ext e
  simp only [edgeSet_fromEdgeSet, Set.mem_diff]
  exact ⟨fun h' => h'.1, fun he => ⟨he, fun hd => G.not_isDiag_of_mem_edgeSet (h he) hd⟩⟩

theorem tree_iff_card [Finite V] {G : SimpleGraph V} {T : Set (Sym2 V)} (h : T ⊆ G.edgeSet) :
    (fromEdgeSet T).IsTree ↔ (fromEdgeSet T).Connected ∧ T.ncard + 1 = Nat.card V := by
  rw [isTree_iff_connected_and_card, es_from h, Nat.card_coe_set_eq]

theorem exists_tree_ge [Finite V] [Nonempty V] {H : SimpleGraph V} (h : H.IsAcyclic) :
    ∃ F : SimpleGraph V, H ≤ F ∧ F.IsTree := by
  obtain ⟨F, h1, -, h3⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top h
  exact ⟨F, h1, h3⟩

theorem acyc_card_le [Finite V] [Nonempty V] {H : SimpleGraph V} (h : H.IsAcyclic) :
    H.edgeSet.ncard + 1 ≤ Nat.card V := by
  classical
  haveI := Fintype.ofFinite V
  obtain ⟨F, hle, hF⟩ := exists_tree_ge h
  have h2 := (isTree_iff_connected_and_card.mp hF).2
  rw [Nat.card_coe_set_eq] at h2
  have : H.edgeSet.ncard ≤ F.edgeSet.ncard :=
    Set.ncard_le_ncard (edgeSet_subset_edgeSet.mpr hle) (Set.toFinite _)
  omega

theorem tree_of_acyc_card [Finite V] [Nonempty V] {H : SimpleGraph V} (h : H.IsAcyclic)
    (hc : H.edgeSet.ncard + 1 = Nat.card V) : H.IsTree := by
  classical
  haveI := Fintype.ofFinite V
  obtain ⟨F, hle, hF⟩ := exists_tree_ge h
  have h2 := (isTree_iff_connected_and_card.mp hF).2
  rw [Nat.card_coe_set_eq] at h2
  have hsub : H.edgeSet ⊆ F.edgeSet := edgeSet_subset_edgeSet.mpr hle
  have heq : H.edgeSet = F.edgeSet :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  have : H = F := edgeSet_inj.mp heq
  exact this ▸ hF

theorem fromEdgeSet_map_adj {f : V → W} (hf : Function.Injective f) (T : Set (Sym2 V))
    (a b : V) : (fromEdgeSet (Sym2.map f '' T)).Adj (f a) (f b) ↔ (fromEdgeSet T).Adj a b := by
  simp only [fromEdgeSet_adj, hf.ne_iff]
  rw [← Sym2.map_pair_eq, (Sym2.map.injective hf).mem_set_image]

/-- Isomorphic graphs have the same number of spanning trees (one inequality). -/
theorem st_le_of_iso [Finite W] {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    (ST G).ncard ≤ (ST G').ncard := by
  classical
  haveI := Fintype.ofFinite W
  have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
  refine Set.ncard_le_ncard_of_injOn (fun T => Sym2.map φ '' T) ?_ ?_ (Set.toFinite _)
  · rintro T ⟨hT, htree⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact (Iso.map_mem_edgeSet_iff φ).mpr (hT he)
    · let ψ : fromEdgeSet T ≃g fromEdgeSet (Sym2.map φ '' T) :=
        { toEquiv := φ.toEquiv
          map_rel_iff' := fun {a b} => fromEdgeSet_map_adj φ.injective T a b }
      exact ψ.isTree_iff.mp htree
  · intro T _ T' _ h
    exact (Set.image_injective.mpr hinj) h

section join

variable (x0 : V) (y0 : W)

/-- The edge set obtained from edge sets on both sides plus the bridge. -/
def Phi (T1 : Set (Sym2 V)) (T2 : Set (Sym2 W)) : Set (Sym2 (V ⊕ W)) :=
  Sym2.map Sum.inl '' T1 ∪ Sym2.map Sum.inr '' T2 ∪ {s(Sum.inl x0, Sum.inr y0)}

theorem inl_ne_inr (e : Sym2 V) (e' : Sym2 W) :
    Sym2.map (Sum.inl : V → V ⊕ W) e ≠ Sym2.map Sum.inr e' := by
  induction e using Sym2.ind with
  | h a b =>
    induction e' using Sym2.ind with
    | h c d => simp [Sym2.map_pair_eq, Sym2.eq_iff]

theorem inl_ne_br (e : Sym2 V) :
    Sym2.map (Sum.inl : V → V ⊕ W) e ≠ s(Sum.inl x0, Sum.inr y0) := by
  induction e using Sym2.ind with
  | h a b => simp [Sym2.map_pair_eq, Sym2.eq_iff]

theorem inr_ne_br (e : Sym2 W) :
    Sym2.map (Sum.inr : W → V ⊕ W) e ≠ s(Sum.inl x0, Sum.inr y0) := by
  induction e using Sym2.ind with
  | h a b => simp [Sym2.map_pair_eq, Sym2.eq_iff]

theorem pre_inl_Phi (T1 : Set (Sym2 V)) (T2 : Set (Sym2 W)) :
    Sym2.map Sum.inl ⁻¹' Phi x0 y0 T1 T2 = T1 := by
  ext e
  simp only [Phi, Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff,
    (Sym2.map.injective Sum.inl_injective).mem_set_image]
  constructor
  · rintro ((h | ⟨e', _, h⟩) | h)
    · exact h
    · exact absurd h.symm (inl_ne_inr e e')
    · exact absurd h (inl_ne_br x0 y0 e)
  · intro h
    exact Or.inl (Or.inl h)

theorem pre_inr_Phi (T1 : Set (Sym2 V)) (T2 : Set (Sym2 W)) :
    Sym2.map Sum.inr ⁻¹' Phi x0 y0 T1 T2 = T2 := by
  ext e
  simp only [Phi, Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff,
    (Sym2.map.injective Sum.inr_injective).mem_set_image]
  constructor
  · rintro ((⟨e', _, h⟩ | h) | h)
    · exact absurd h (inl_ne_inr e' e)
    · exact h
    · exact absurd h (inr_ne_br x0 y0 e)
  · intro h
    exact Or.inl (Or.inr h)

theorem disj12 (T1 : Set (Sym2 V)) (T2 : Set (Sym2 W)) :
    Disjoint (Sym2.map Sum.inl '' T1) (Sym2.map Sum.inr '' T2) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e, _, rfl⟩ ⟨e', _, h⟩
  exact inl_ne_inr e e' h.symm

theorem disj3 (T1 : Set (Sym2 V)) (T2 : Set (Sym2 W)) :
    Disjoint (Sym2.map Sum.inl '' T1 ∪ Sym2.map Sum.inr '' T2) {s(Sum.inl x0, Sum.inr y0)} := by
  rw [Set.disjoint_singleton_right]
  rintro (⟨e, _, h⟩ | ⟨e, _, h⟩)
  · exact inl_ne_br x0 y0 e h
  · exact inr_ne_br x0 y0 e h

theorem Phi_ncard [Finite V] [Finite W] (T1 : Set (Sym2 V)) (T2 : Set (Sym2 W)) :
    (Phi x0 y0 T1 T2).ncard = T1.ncard + T2.ncard + 1 := by
  classical
  haveI := Fintype.ofFinite V
  haveI := Fintype.ofFinite W
  rw [Phi, Set.ncard_union_eq (disj3 x0 y0 T1 T2) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq (disj12 T1 T2) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective), Set.ncard_singleton]

variable {G1 : SimpleGraph V} {G2 : SimpleGraph W}

theorem Phi_sub {T1 : Set (Sym2 V)} {T2 : Set (Sym2 W)} (h1 : T1 ⊆ G1.edgeSet)
    (h2 : T2 ⊆ G2.edgeSet) :
    Phi x0 y0 T1 T2 ⊆ ((G1 ⊕g G2) ⊔ edge (Sum.inl x0) (Sum.inr y0)).edgeSet := by
  rintro e ((⟨e1, he1, rfl⟩ | ⟨e2, he2, rfl⟩) | h)
  · have := h1 he1
    induction e1 using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet] at this
      rw [Sym2.map_pair_eq, mem_edgeSet, sup_adj]
      exact Or.inl (sum_adj_inl.mpr this)
  · have := h2 he2
    induction e2 using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet] at this
      rw [Sym2.map_pair_eq, mem_edgeSet, sup_adj]
      exact Or.inl (sum_adj_inr.mpr this)
  · rw [Set.mem_singleton_iff] at h
    subst h
    rw [mem_edgeSet, sup_adj, edge_adj]
    simp

theorem Phi_mem [Finite V] [Finite W] {T1 : Set (Sym2 V)} {T2 : Set (Sym2 W)}
    (h1 : T1 ∈ ST G1) (h2 : T2 ∈ ST G2) :
    Phi x0 y0 T1 T2 ∈ ST ((G1 ⊕g G2) ⊔ edge (Sum.inl x0) (Sum.inr y0)) := by
  obtain ⟨hs1, ht1⟩ := h1
  obtain ⟨hs2, ht2⟩ := h2
  have hsub := Phi_sub x0 y0 hs1 hs2
  refine ⟨hsub, ?_⟩
  rw [tree_iff_card hsub]
  obtain ⟨hc1, hn1⟩ := (tree_iff_card hs1).mp ht1
  obtain ⟨hc2, hn2⟩ := (tree_iff_card hs2).mp ht2
  refine ⟨?_, ?_⟩
  · have hc := Connected.sum_sup_edge hc1 hc2 (v := x0) (w := y0)
    refine hc.mono ?_
    intro u v huv
    rw [sup_adj] at huv
    rcases huv with h | h
    · rcases u with a | a <;> rcases v with b | b
      · have h' := (fromEdgeSet_map_adj (Sum.inl_injective (β := W)) T1 a b).mpr (sum_adj_inl.mp h)
        exact fromEdgeSet_mono (Set.subset_union_left.trans Set.subset_union_left) h'
      · simp at h
      · simp at h
      · have h' := (fromEdgeSet_map_adj (Sum.inr_injective (α := V)) T2 a b).mpr (sum_adj_inr.mp h)
        exact fromEdgeSet_mono (Set.subset_union_right.trans Set.subset_union_left) h'
    · rw [edge_adj] at h
      obtain ⟨h | h, hne⟩ := h
      · obtain ⟨rfl, rfl⟩ := h
        rw [fromEdgeSet_adj]
        exact ⟨Or.inr rfl, hne⟩
      · obtain ⟨rfl, rfl⟩ := h
        rw [fromEdgeSet_adj]
        exact ⟨Or.inr Sym2.eq_swap, hne⟩
  · rw [Phi_ncard, Nat.card_sum]
    omega

/-- Every spanning tree of the join contains the bridge and splits into spanning trees. -/
theorem decomp [Finite V] [Finite W] {T : Set (Sym2 (V ⊕ W))}
    (hT : T ∈ ST ((G1 ⊕g G2) ⊔ edge (Sum.inl x0) (Sum.inr y0))) :
    Sym2.map Sum.inl ⁻¹' T ∈ ST G1 ∧ Sym2.map Sum.inr ⁻¹' T ∈ ST G2 ∧
      T = Phi x0 y0 (Sym2.map Sum.inl ⁻¹' T) (Sym2.map Sum.inr ⁻¹' T) := by
  classical
  haveI := Fintype.ofFinite V
  haveI := Fintype.ofFinite W
  haveI : Nonempty V := ⟨x0⟩
  haveI : Nonempty W := ⟨y0⟩
  obtain ⟨hs, htree⟩ := hT
  set T1 := Sym2.map Sum.inl ⁻¹' T with hT1def
  set T2 := Sym2.map Sum.inr ⁻¹' T with hT2def
  have hcover : T ⊆ Phi x0 y0 T1 T2 := by
    intro e he
    have hK := hs he
    induction e using Sym2.ind with
    | h u v =>
      rw [mem_edgeSet, sup_adj] at hK
      rcases u with a | a <;> rcases v with c | c
      · left; left
        refine ⟨s(a, c), ?_, Sym2.map_pair_eq _ _ _⟩
        show Sym2.map Sum.inl s(a, c) ∈ T
        rw [Sym2.map_pair_eq]
        exact he
      · right
        rcases hK with h | h
        · simp at h
        · rw [edge_adj] at h
          obtain ⟨h | h, -⟩ := h
          · obtain ⟨h1, h2⟩ := h
            rw [h1, h2]
            exact Set.mem_singleton _
          · simp at h
      · right
        rcases hK with h | h
        · simp at h
        · rw [edge_adj] at h
          obtain ⟨h | h, -⟩ := h
          · simp at h
          · obtain ⟨h1, h2⟩ := h
            rw [h1, h2, Set.mem_singleton_iff]
            exact Sym2.eq_swap
      · left; right
        refine ⟨s(a, c), ?_, Sym2.map_pair_eq _ _ _⟩
        show Sym2.map Sum.inr s(a, c) ∈ T
        rw [Sym2.map_pair_eq]
        exact he
  have hs1 : T1 ⊆ G1.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h a c =>
      have hK := hs (show Sym2.map Sum.inl s(a, c) ∈ T from he)
      rw [Sym2.map_pair_eq, mem_edgeSet, sup_adj] at hK
      rw [mem_edgeSet]
      rcases hK with h | h
      · exact sum_adj_inl.mp h
      · rw [edge_adj] at h
        simp at h
  have hs2 : T2 ⊆ G2.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h a c =>
      have hK := hs (show Sym2.map Sum.inr s(a, c) ∈ T from he)
      rw [Sym2.map_pair_eq, mem_edgeSet, sup_adj] at hK
      rw [mem_edgeSet]
      rcases hK with h | h
      · exact sum_adj_inr.mp h
      · rw [edge_adj] at h
        simp at h
  have hac1 : (fromEdgeSet T1).IsAcyclic := by
    let f : fromEdgeSet T1 →g fromEdgeSet T :=
      { toFun := Sum.inl
        map_rel' := fun {a c} h => by
          rw [fromEdgeSet_adj] at h ⊢
          refine ⟨?_, fun h' => h.2 (Sum.inl_injective h')⟩
          have : Sym2.map Sum.inl s(a, c) ∈ T := h.1
          rw [Sym2.map_pair_eq] at this
          exact this }
    exact htree.IsAcyclic.comap f Sum.inl_injective
  have hac2 : (fromEdgeSet T2).IsAcyclic := by
    let f : fromEdgeSet T2 →g fromEdgeSet T :=
      { toFun := Sum.inr
        map_rel' := fun {a c} h => by
          rw [fromEdgeSet_adj] at h ⊢
          refine ⟨?_, fun h' => h.2 (Sum.inr_injective h')⟩
          have : Sym2.map Sum.inr s(a, c) ∈ T := h.1
          rw [Sym2.map_pair_eq] at this
          exact this }
    exact htree.IsAcyclic.comap f Sum.inr_injective
  have hTc : T.ncard + 1 = Nat.card V + Nat.card W := by
    have := ((tree_iff_card hs).mp htree).2
    rwa [Nat.card_sum] at this
  have h1 : T1.ncard + 1 ≤ Nat.card V := by
    have := acyc_card_le hac1
    rwa [es_from hs1] at this
  have h2 : T2.ncard + 1 ≤ Nat.card W := by
    have := acyc_card_le hac2
    rwa [es_from hs2] at this
  have hb : s(Sum.inl x0, Sum.inr y0) ∈ T := by
    by_contra hb
    have hsub : T ⊆ Sym2.map Sum.inl '' T1 ∪ Sym2.map Sum.inr '' T2 := by
      intro e he
      rcases hcover he with h | h
      · exact h
      · rw [Set.mem_singleton_iff] at h
        exact absurd (h ▸ he) hb
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq (disj12 T1 T2) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
      Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective)] at this
    omega
  have hle := Set.ncard_le_ncard hcover (Set.toFinite _)
  rw [Phi_ncard] at hle
  refine ⟨⟨hs1, tree_of_acyc_card hac1 ?_⟩, ⟨hs2, tree_of_acyc_card hac2 ?_⟩, ?_⟩
  · rw [es_from hs1]
    omega
  · rw [es_from hs2]
    omega
  · refine Set.Subset.antisymm hcover ?_
    rintro e ((⟨e1, he1, rfl⟩ | ⟨e2, he2, rfl⟩) | h)
    · exact he1
    · exact he2
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      exact hb

/-- The spanning-tree count of a bridge join is the product of the counts. -/
theorem st_join [Finite V] [Finite W] (A : SimpleGraph V) (B : SimpleGraph W) :
    (ST ((A ⊕g B) ⊔ edge (Sum.inl x0) (Sum.inr y0))).ncard = (ST A).ncard * (ST B).ncard := by
  rw [← Set.ncard_prod]
  symm
  refine Set.ncard_congr (fun p _ => Phi x0 y0 p.1 p.2) ?_ ?_ ?_
  · rintro ⟨T1, T2⟩ ⟨h1, h2⟩
    exact Phi_mem x0 y0 h1 h2
  · rintro ⟨T1, T2⟩ ⟨T1', T2'⟩ _ _ h
    simp only at h
    have e1 := congrArg (fun S => Sym2.map Sum.inl ⁻¹' S) h
    have e2 := congrArg (fun S => Sym2.map Sum.inr ⁻¹' S) h
    simp only [pre_inl_Phi, pre_inr_Phi] at e1 e2
    rw [e1, e2]
  · intro T hT
    obtain ⟨h1, h2, h3⟩ := decomp x0 y0 hT
    exact ⟨(_, _), ⟨h1, h2⟩, h3.symm⟩

end join

/-- The cycle `C_(m+3)` has exactly `m + 3` spanning trees. -/
theorem st_cycle (m : ℕ) : (ST (cycleGraph (m + 3))).ncard = m + 3 := by
  have hE : (cycleGraph (m + 3)).edgeSet.ncard = m + 3 := by
    have h := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
    simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    omega
  have hall : ∀ e ∈ (cycleGraph (m + 3)).edgeSet, e ∈ (cycleGraph.cycle m).edges := by
    have hnd : (cycleGraph.cycle m).edges.Nodup := cycleGraph.isCycle_cycle.edges_nodup
    have hsub : (cycleGraph.cycle m).edges.toFinset ⊆ (cycleGraph (m + 3)).edgeFinset := by
      intro e he
      rw [mem_edgeFinset]
      exact (cycleGraph.cycle m).edges_subset_edgeSet (List.mem_toFinset.mp he)
    have hcard : (cycleGraph.cycle m).edges.toFinset.card = m + 3 := by
      rw [List.toFinset_card_of_nodup hnd, Walk.length_edges, cycleGraph.length_cycle]
    have hEc : (cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset, hE]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro e he
    have : e ∈ (cycleGraph (m + 3)).edgeFinset := mem_edgeFinset.mpr he
    rw [← heq] at this
    exact List.mem_toFinset.mp this
  have hconn : ∀ e ∈ (cycleGraph (m + 3)).edgeSet, ((cycleGraph (m + 3)).deleteEdges {e}).Connected := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have hc : (cycleGraph (m + 3)).Connected := cycleGraph_connected
      refine hc.connected_delete_edge_of_not_isBridge ?_
      rw [isBridge_iff_forall_cycle_notMem he]
      intro hb
      exact hb (cycleGraph.cycle m) cycleGraph.isCycle_cycle (hall _ he)
  have hmem : ∀ T, T ∈ ST (cycleGraph (m + 3)) ↔ ∃ e ∈ (cycleGraph (m + 3)).edgeSet, T = (cycleGraph (m + 3)).edgeSet \ {e} := by
    intro T
    constructor
    · rintro ⟨hT, htree⟩
      have hc := ((tree_iff_card hT).mp htree).2
      rw [Nat.card_fin] at hc
      have hd : ((cycleGraph (m + 3)).edgeSet \ T).ncard = 1 := by
        rw [Set.ncard_sdiff hT (Set.toFinite _), hE]
        omega
      obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hd
      have heE : e ∈ (cycleGraph (m + 3)).edgeSet \ T := by
        rw [he]
        exact Set.mem_singleton e
      refine ⟨e, heE.1, ?_⟩
      rw [← he, Set.diff_diff_cancel_left hT]
    · rintro ⟨e, he, rfl⟩
      refine ⟨Set.diff_subset, ?_⟩
      rw [tree_iff_card Set.diff_subset]
      refine ⟨?_, ?_⟩
      · have : fromEdgeSet ((cycleGraph (m + 3)).edgeSet \ {e}) = (cycleGraph (m + 3)).deleteEdges {e} := by
          apply edgeSet_injective
          rw [es_from Set.diff_subset, edgeSet_deleteEdges]
        rw [this]
        exact hconn e he
      · rw [Set.ncard_sdiff_singleton_of_mem he, hE, Nat.card_fin]
        omega
  have hset : ST (cycleGraph (m + 3)) = (fun e => (cycleGraph (m + 3)).edgeSet \ {e}) '' (cycleGraph (m + 3)).edgeSet := by
    ext T
    rw [hmem]
    simp only [Set.mem_image]
    constructor
    · rintro ⟨e, he, h⟩
      exact ⟨e, he, h.symm⟩
    · rintro ⟨e, he, h⟩
      exact ⟨e, he, h.symm⟩
  rw [hset, Set.ncard_image_of_injOn, hE]
  intro e he e' he' h
  simp only at h
  by_contra hne
  have : e' ∈ (cycleGraph (m + 3)).edgeSet \ {e} := ⟨he', fun h' => hne (Set.mem_singleton_iff.mp h').symm⟩
  rw [h] at this
  exact this.2 rfl

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

theorem nonempty_S (n : ℕ) (hn : 3 ≤ n) :
    {k : ℕ | ∃ G : SimpleGraph (Fin k), numSpanningTrees G = n}.Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact ⟨m + 3, cycleGraph (m + 3), st_cycle m⟩

theorem pos_of_st {k : ℕ} (G : SimpleGraph (Fin k)) (h : (ST G).ncard ≠ 0) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exfalso
    apply h
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext T
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, ht⟩
    exact ht.isConnected.nonempty.elim fun x => x.elim0
  · exact hk

end OMA.K1_opg_mgst_H1

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees OMA.K1_opg_mgst_H1
  SimpleGraph in
theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1.H1 := by
  intro d q hd hq
  have hα : ∀ n, 3 ≤ n → ∃ G : SimpleGraph (Fin (α n)), (ST G).ncard = n :=
    fun n hn => Nat.sInf_mem (nonempty_S n hn)
  obtain ⟨G1, h1⟩ := hα d hd
  obtain ⟨G2, h2⟩ := hα q hq
  have ha : 0 < α d := pos_of_st G1 (by omega)
  have hb : 0 < α q := pos_of_st G2 (by omega)
  have hK : (ST ((G1 ⊕g G2) ⊔ edge (Sum.inl (⟨0, ha⟩ : Fin (α d)))
      (Sum.inr (⟨0, hb⟩ : Fin (α q))))).ncard = d * q := by
    rw [st_join, h1, h2]
  have φ := Iso.map (finSumFinEquiv (m := α d) (n := α q))
    ((G1 ⊕g G2) ⊔ edge (Sum.inl (⟨0, ha⟩ : Fin (α d))) (Sum.inr (⟨0, hb⟩ : Fin (α q))))
  have hK' := (le_antisymm (st_le_of_iso φ.symm) (st_le_of_iso φ)).trans hK
  show sInf {k : ℕ | ∃ G : SimpleGraph (Fin k), numSpanningTrees G = d * q} ≤ α d + α q
  exact Nat.sInf_le ⟨_, hK'⟩
