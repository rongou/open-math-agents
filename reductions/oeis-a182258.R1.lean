import OMAStatements.S_oeis_a182258

/-!
# Spanning-tree counts at primes and twice primes

The general conjecture is equivalent to its restrictions to primes and twice
primes. Along each fixed base b ≥ 2, the minimal order for b^r trees is
already of order r/log r. The lower and upper bounds are effective integer
inequalities in `OMA.SpanningTreeCounts.sharp_power_bounds`.

The Open Problem Garden version of this conjecture was reduced in PR #116213.
This file discharges the bridge and clique steps and proves the quantitative
fixed-base bounds in the OEIS representation. The rooted-forest counting
lemmas in namespace `OMA.CayleyH2Aux` are from PR #161081, commit
6fe42ccc7ba6e532e61b1b50680dd24705a3d339, under this repository's Apache-2.0
license. The counting proof is adapted with its auxiliary constructions scoped inside the lemma.
-/

/-! Spanning-tree counts multiply when two simple graphs are connected by one bridge. -/

namespace OMA.R_oeis_a182258_R1
open OMA.S_oeis_a182258

/-- Realize all sufficiently large prime counts with a sublogarithmic vertex budget. -/
def H1 : Prop := ∀ δ : ℝ, 0<δ → ∃ P : ℕ, ∀ p ≥ P, Nat.Prime p →
  (a p:ℝ) ≤ δ*Real.log (p:ℝ)

/-- Realize twice each sufficiently large prime count with a sublogarithmic vertex budget. -/
def H2 : Prop := ∀ δ : ℝ, 0<δ → ∃ P : ℕ, ∀ p ≥ P, Nat.Prime p →
  (a (2*p):ℝ) ≤ δ*Real.log ((2*p:ℕ):ℝ)

end OMA.R_oeis_a182258_R1

namespace OMA.SpanningTreeBridge
open SimpleGraph
variable {V W X Y : Type*}

variable {G : SimpleGraph V} {H : SimpleGraph W} {v a b : V} {w c d : W}

lemma join_ll : ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))).Adj (.inl a) (.inl b) ↔ G.Adj a b := by
  simp [edge_adj]

lemma join_rr : ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))).Adj (.inr c) (.inr d) ↔ H.Adj c d := by
  simp [edge_adj]

lemma join_lr : ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))).Adj (.inl a) (.inr c) ↔ a=v ∧ c=w := by
  simp [edge_adj]

lemma join_rl : ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))).Adj (.inr c) (.inl a) ↔ a=v ∧ c=w :=
  by simp [edge_adj,and_comm]

lemma project_reach {A : SimpleGraph X} {B : SimpleGraph Y} (f : X → Y)
    (step : ∀ {u v}, A.Adj u v → B.Reachable (f u) (f v)) {i j : X}
    (h : A.Reachable i j) : B.Reachable (f i) (f j) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | cons e p ih => exact (step e).trans ih

/-- A projection contracting one component takes a path avoiding an internal
edge to a path avoiding the corresponding edge of its image. -/
lemma lift_bridge {A : SimpleGraph X} {B : SimpleGraph Y} (i : X → Y) (f : Y → X)
    (left : Function.LeftInverse f i)
    (step : ∀ {u v}, B.Adj u v → f u=f v ∨ ∃ x y, u=i x ∧ v=i y ∧ A.Adj x y)
    {x y : X} (h : A.IsBridge s(x,y)) : B.IsBridge s(i x,i y) := by
  apply isBridge_iff.mpr
  intro path
  apply isBridge_iff.mp h
  have hstep {u v} (hadj : (B.deleteEdges {s(i x,i y)}).Adj u v) :
      (A.deleteEdges {s(x,y)}).Reachable (f u) (f v) := by
    obtain ⟨e,hne⟩ := deleteEdges_adj.mp hadj
    rcases step e with eq|⟨a,b,rfl,rfl,hab⟩
    · rw [eq]
    · rw [left a,left b]
      apply Adj.reachable
      refine deleteEdges_adj.mpr ⟨hab,?_⟩
      intro hmem
      apply hne
      have eq : s(a,b)=s(x,y) := hmem
      exact congrArg (Sym2.map i) eq
  simpa only [left x,left y] using project_reach f hstep path

private lemma sum_acyclic (g : G.IsAcyclic) (h : H.IsAcyclic) (v : V) (w : W) :
    (G.sum H).IsAcyclic := by
  apply isAcyclic_iff_forall_isBridge.mpr
  intro e he
  induction e using Sym2.inductionOn with
  | _ u t =>
    cases u with
    | inl a =>
      cases t with
      | inr c => exact (Bool.false_ne_true he).elim
      | inl b =>
        apply lift_bridge (A := G) Sum.inl (Sum.elim id (fun _ => v)) (fun _ => rfl) ?_
            (isAcyclic_iff_forall_isBridge.mp g he)
        rintro (u|u) (t|t) ha
        · exact Or.inr ⟨u,t,rfl,rfl,ha⟩
        · exact (Bool.false_ne_true ha).elim
        · exact (Bool.false_ne_true ha).elim
        · exact Or.inl rfl
    | inr a =>
      cases t with
      | inl b => exact (Bool.false_ne_true he).elim
      | inr b =>
        apply lift_bridge (A := H) Sum.inr (Sum.elim (fun _ => w) id) (fun _ => rfl) ?_
            (isAcyclic_iff_forall_isBridge.mp h he)
        rintro (u|u) (t|t) ha
        · exact Or.inl rfl
        · exact (Bool.false_ne_true ha).elim
        · exact (Bool.false_ne_true ha).elim
        · exact Or.inr ⟨u,t,rfl,rfl,ha⟩

theorem joined_tree (g : G.IsTree) (h : H.IsTree) (v : V) (w : W) :
    ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))).IsTree :=
  ⟨g.connected.sum_sup_edge h.connected,
    (sum_acyclic g.isAcyclic h.isAcyclic v w).sup_edge_of_not_reachable (not_reachable_sum_inl_inr v w)⟩

lemma project_left {x y : V} (hr : ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))).Reachable (.inl x) (.inl y)) :
    G.Reachable x y := by
  apply project_reach (B := G) (Sum.elim id (fun _ => v)) (i := Sum.inl x) (j := Sum.inl y) ?_ hr
  rintro (a|a) (b|b) e
  · exact (join_ll.mp e).reachable
  · obtain ⟨rfl,rfl⟩ := join_lr.mp e
    exact Reachable.rfl
  · obtain ⟨rfl,rfl⟩ := join_rl.mp e
    exact Reachable.rfl
  · exact Reachable.rfl

lemma project_right {x y : W} (hr : ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))).Reachable (.inr x) (.inr y)) :
    H.Reachable x y := by
  apply project_reach (B := H) (Sum.elim (fun _ => w) id) (i := Sum.inr x) (j := Sum.inr y) ?_ hr
  rintro (a|a) (b|b) e
  · exact Reachable.rfl
  · obtain ⟨rfl,rfl⟩ := join_lr.mp e
    exact Reachable.rfl
  · obtain ⟨rfl,rfl⟩ := join_rl.mp e
    exact Reachable.rfl
  · exact (join_rr.mp e).reachable


lemma trees_of_join (h : ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))).IsTree) : G.IsTree ∧ H.IsTree := by
  let : Nonempty V := ⟨v⟩
  let : Nonempty W := ⟨w⟩
  let i : V ↪ V ⊕ W := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
  let j : W ↪ V ⊕ W := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩
  have gl : ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))).comap i = G := by ext a b; exact join_ll
  have gr : ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))).comap j = H := by ext a b; exact join_rr
  exact ⟨⟨⟨fun x y => project_left (h.connected (.inl x) (.inl y))⟩,
      gl ▸ IsAcyclic.of_comap i h.isAcyclic⟩,
    ⟨⟨fun x y => project_right (h.connected (.inr x) (.inr y))⟩,
      gr ▸ IsAcyclic.of_comap j h.isAcyclic⟩⟩

variable {T : SimpleGraph (V ⊕ W)}

lemma contains_bridge (sub : T ≤ (G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))) (tree : T.IsTree) :
    T.Adj (.inl v) (.inr w) := by
  by_contra miss
  have inSum : T ≤ G.sum H := by
    rintro (a|a) (b|b) e
    · change G.Adj a b
      exact join_ll.mp (sub e)
    · obtain ⟨rfl,rfl⟩ := join_lr.mp (sub e)
      exact (miss e).elim
    · obtain ⟨rfl,rfl⟩ := join_rl.mp (sub e)
      exact (miss e.symm).elim
    · change H.Adj a b
      exact join_rr.mp (sub e)
  exact not_reachable_sum_inl_inr v w ((tree.connected (.inl v) (.inr w)).mono inSum)

lemma split_tree (sub : T ≤ (G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))) (tree : T.IsTree) :
    T = ((T.comap Sum.inl).sum (T.comap Sum.inr) ⊔ edge (Sum.inl v) (Sum.inr w)) := by
  have mid := contains_bridge sub tree
  ext (a|a) (b|b)
  · rw [join_ll]
    rfl
  · rw [join_lr]
    exact ⟨fun e => join_lr.mp (sub e),fun ⟨rfl,rfl⟩ => mid⟩
  · rw [join_rl]
    exact ⟨fun e => join_rl.mp (sub e),fun ⟨rfl,rfl⟩ => mid.symm⟩
  · rw [join_rr]
    rfl

/-- Each spanning tree contains the joining edge; its two restrictions are independent. -/
theorem tree_equiv (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W) :
    Nonempty ({T : SimpleGraph _ // T ≤ G ∧ T.IsTree} × {T : SimpleGraph _ // T ≤ H ∧ T.IsTree} ≃ {T : SimpleGraph _ // T ≤ ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))) ∧ T.IsTree}) := by
  let correspondence : {T : SimpleGraph _ // T ≤ G ∧ T.IsTree} × {T : SimpleGraph _ // T ≤ H ∧ T.IsTree} ≃ {T : SimpleGraph _ // T ≤ ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))) ∧ T.IsTree} := {
    toFun p := ⟨(p.1.val.sum p.2.val ⊔ edge (Sum.inl v) (Sum.inr w)), by
      rintro (a|a) (b|b) e
      · exact join_ll.mpr (p.1.property.1 (join_ll.mp e))
      · exact join_lr.mpr (join_lr.mp e)
      · exact join_rl.mpr (join_rl.mp e)
      · exact join_rr.mpr (p.2.property.1 (join_rr.mp e)),
      joined_tree p.1.property.2 p.2.property.2 v w⟩
    invFun T := by
      have eq := split_tree T.property.1 T.property.2
      have ht := trees_of_join (eq ▸ T.property.2)
      exact ⟨⟨T.val.comap Sum.inl,fun _ _ e => join_ll.mp (T.property.1 e),ht.1⟩,
        ⟨T.val.comap Sum.inr,fun _ _ e => join_rr.mp (T.property.1 e),ht.2⟩⟩
    left_inv p := by
      apply Prod.ext
      · apply Subtype.ext
        ext a b
        exact join_ll
      · apply Subtype.ext
        ext a b
        exact join_rr
    right_inv T := Subtype.ext (split_tree T.property.1 T.property.2).symm
  }
  exact ⟨correspondence⟩

theorem count_join (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W) :
    Nat.card ({T : SimpleGraph _ // T ≤ ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))) ∧ T.IsTree}) = Nat.card ({T : SimpleGraph _ // T ≤ G ∧ T.IsTree}) * Nat.card ({T : SimpleGraph _ // T ≤ H ∧ T.IsTree}) :=
  (Nat.card_congr (Classical.choice (tree_equiv G H v w)).symm).trans (Nat.card_prod _ _)


theorem relabel_trees (G : SimpleGraph X) (e : Y ≃ X) :
    Nonempty ({T : SimpleGraph _ // T ≤ G ∧ T.IsTree} ≃ {T : SimpleGraph _ // T ≤ (G.comap e) ∧ T.IsTree}) := by
  let correspondence : {T : SimpleGraph _ // T ≤ G ∧ T.IsTree} ≃ {T : SimpleGraph _ // T ≤ (G.comap e) ∧ T.IsTree} := {
    toFun T := ⟨T.val.comap e,fun _ _ h => T.property.1 h,(Iso.comap e T.val).isTree_iff.mpr T.property.2⟩
    invFun T := ⟨T.val.comap e.symm,by
      intro x y h
      have hg := T.property.1 h
      change G.Adj (e (e.symm x)) (e (e.symm y)) at hg
      simpa using hg,(Iso.comap e.symm T.val).isTree_iff.mpr T.property.2⟩
    left_inv T := by
      apply Subtype.ext
      ext x y
      change T.val.Adj (e (e.symm x)) (e (e.symm y)) ↔ _
      simp
    right_inv T := by
      apply Subtype.ext
      ext x y
      change T.val.Adj (e.symm (e x)) (e.symm (e y)) ↔ _
      simp
  }
  exact ⟨correspondence⟩

/-- A pair of graphs realizing x and y gives one on the sum of their vertex
counts realizing x*y. -/
theorem realizable_product {k l : ℕ} (G : SimpleGraph (Fin k)) (H : SimpleGraph (Fin l))
    (v : Fin k) (w : Fin l) : ∃ J : SimpleGraph (Fin (k+l)),
      OMA.S_oeis_a182258.numTrees J =
        OMA.S_oeis_a182258.numTrees G * OMA.S_oeis_a182258.numTrees H := by
  refine ⟨((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))).comap finSumFinEquiv.symm,?_⟩
  exact (Nat.card_congr (Classical.choice (relabel_trees ((G.sum H ⊔ edge (Sum.inl v) (Sum.inr w))) finSumFinEquiv.symm)).symm).trans
    (count_join G H v w)

/-- If deleting any edge of a unicyclic connected graph leaves it connected,
deleting that edge accounts for every spanning tree exactly once. -/
theorem unicyclic_count {k : ℕ} (G : SimpleGraph (Fin k))
    (size : Nat.card G.edgeSet=k)
    (connected : ∀ e : G.edgeSet, (G.deleteEdges {e.val}).Connected) :
    OMA.S_oeis_a182258.numTrees G = k := by
  classical
  have cardG : G.edgeFinset.card=k := by simpa only [Nat.card_eq_fintype_card,←edgeFinset_card] using size
  have isTree (e : G.edgeSet) : (G.deleteEdges {e.val}).IsTree := by
    apply isTree_iff_connected_and_card.mpr
    refine ⟨connected e,?_⟩
    rw [Nat.card_eq_fintype_card,←edgeFinset_card,Nat.card_eq_fintype_card,Fintype.card_fin]
    have erased : (G.deleteEdges {e.val}).edgeFinset = G.edgeFinset \ {e.val} := by
      ext d
      simp only [Finset.mem_sdiff,mem_edgeFinset,edgeSet_deleteEdges,Set.mem_sdiff,
        Set.mem_singleton_iff,Finset.mem_singleton]
    rw [erased, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (mem_edgeFinset.mpr e.property)),
      Finset.card_singleton]
    have pos := Finset.card_pos.mpr ⟨e.val,mem_edgeFinset.mpr e.property⟩
    omega
  let F (e : G.edgeSet) : {T : SimpleGraph _ // T ≤ G ∧ T.IsTree} := ⟨G.deleteEdges {e.val},G.deleteEdges_le _,isTree e⟩
  have inj : Function.Injective F := by
    intro e f eq
    apply Subtype.ext
    by_contra ne
    have same := congrArg (fun T : {T : SimpleGraph _ // T ≤ G ∧ T.IsTree} => T.val.edgeSet) eq
    change (G.deleteEdges {e.val}).edgeSet=(G.deleteEdges {f.val}).edgeSet at same
    rw [edgeSet_deleteEdges,edgeSet_deleteEdges] at same
    have mem : e.val ∈ G.edgeSet \ {f.val} := ⟨e.property,ne⟩
    rw [←same] at mem
    exact mem.2 rfl
  have surj : Function.Surjective F := by
    intro T
    have tsize := (isTree_iff_connected_and_card.mp T.property.2).2
    rw [Nat.card_eq_fintype_card,←edgeFinset_card,Nat.card_eq_fintype_card,Fintype.card_fin] at tsize
    have sub := edgeFinset_subset_edgeFinset.mpr T.property.1
    have one : (G.edgeFinset \ T.val.edgeFinset).card=1 := by
      rw [Finset.card_sdiff_of_subset sub]
      omega
    obtain ⟨e,he⟩ := Finset.card_eq_one.mp one
    have em : e ∈ G.edgeFinset \ T.val.edgeFinset := he.symm ▸ Finset.mem_singleton_self e
    obtain ⟨eg,et⟩ := Finset.mem_sdiff.mp em
    refine ⟨⟨e,mem_edgeFinset.mp eg⟩,Subtype.ext (edgeSet_inj.mp ?_)⟩
    change (G.deleteEdges {e}).edgeSet=T.val.edgeSet
    rw [edgeSet_deleteEdges]
    ext d
    constructor
    · rintro ⟨hd,hde⟩
      by_contra hdt
      have both : d ∈ G.edgeFinset \ T.val.edgeFinset :=
        Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hd,fun ht => hdt (mem_edgeFinset.mp ht)⟩
      rw [he,Finset.mem_singleton] at both
      exact hde both
    · intro hd
      exact ⟨edgeSet_mono T.property.1 hd,fun eq => et (eq ▸ mem_edgeFinset.mpr hd)⟩
  exact (Nat.card_congr (Equiv.ofBijective F ⟨inj,surj⟩).symm).trans size

theorem cycle_count (n : ℕ) :
    OMA.S_oeis_a182258.numTrees (cycleGraph (n+3))=n+3 := by
  let G := cycleGraph (n+3)
  have d (v : Fin (n+3)) : G.degree v=2 := cycleGraph_degree_three_le
  have count := G.sum_degrees_eq_twice_card_edges
  simp only [d,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at count
  have edges : Nat.card G.edgeSet=n+3 := by
    rw [Nat.card_eq_fintype_card,←edgeFinset_card]
    omega
  have cyc : G.IsCycles := by
    intro v _
    change Nat.card (G.neighborSet v)=2
    rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
    exact d v
  apply unicyclic_count G edges
  rintro ⟨⟨u,v⟩,he⟩
  apply (show G.Connected from cycleGraph_connected).connected_delete_edge_of_not_isBridge
  rw [isBridge_iff,not_not]
  exact IsCycles.reachable_deleteEdges (G.mem_edgeSet.mp he) cyc

theorem exists_graph (n : ℕ) (hn : 3≤n) :
    ∃ G : SimpleGraph (Fin n), OMA.S_oeis_a182258.numTrees G=n := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
  exact ⟨_,cycle_count m⟩


open OMA.S_oeis_a182258

theorem minimizer (n : ℕ) (hn : 3≤n) : ∃ G : SimpleGraph (Fin (OMA.S_oeis_a182258.a n)), numTrees G=n :=
  Nat.sInf_mem (s := {k : ℕ | ∃ G : SimpleGraph (Fin k), numTrees G=n}) ⟨n,exists_graph n hn⟩

lemma vertices_ge_three {k n : ℕ} (G : SimpleGraph (Fin k)) (hn : 3≤n) (hc : numTrees G=n) :
    3 ≤ k := by
  by_contra! small
  have forest : G.IsAcyclic := IsAcyclic.of_card_le_two (by
    rw [ENat.card_eq_coe_fintype_card,Fintype.card_fin]
    exact_mod_cast (show k ≤ 2 by omega))
  have one : numTrees G ≤ 1 := by
    unfold numTrees
    apply (Set.ncard_le_one (Set.toFinite _)).mpr
    rintro A ⟨sa,ta⟩ B ⟨sb,tb⟩
    exact ((isTree_iff_maximal_isAcyclic.mp ta).2.eq_of_le forest sa).trans
      ((isTree_iff_maximal_isAcyclic.mp tb).2.eq_of_le forest sb).symm
  omega

/-- Product inequality with every existence condition discharged in the catalogue's model. -/
theorem product_bound (x y : ℕ) (hx : 3≤x) (hy : 3≤y) :
    OMA.S_oeis_a182258.a (x*y) ≤ OMA.S_oeis_a182258.a x + OMA.S_oeis_a182258.a y := by
  obtain ⟨G,hG⟩ := minimizer x hx
  obtain ⟨H,hH⟩ := minimizer y hy
  have gx := vertices_ge_three G hx hG
  have gy := vertices_ge_three H hy hH
  obtain ⟨J,hJ⟩ := realizable_product G H ⟨0,by omega⟩ ⟨0,by omega⟩
  exact Nat.sInf_le ⟨J,by simpa [hG,hH] using hJ⟩

end OMA.SpanningTreeBridge

namespace OMA.SpanningTreeEncoding
open SimpleGraph

private theorem edge_round_trip {k : ℕ} {G : SimpleGraph (Fin k)} {s : Set (Sym2 (Fin k))}
    (hs : s ⊆ G.edgeSet) : (fromEdgeSet s).edgeSet = s := by
  rw [edgeSet_fromEdgeSet]
  ext e
  exact ⟨fun h => h.1, fun h => ⟨h,G.not_isDiag_of_mem_edgeSet (hs h)⟩⟩

theorem treeEquiv {k : ℕ} (G : SimpleGraph (Fin k)) :
    Nonempty ({T : SimpleGraph (Fin k) // T ≤ G ∧ T.IsTree} ≃
      {s : Set (Sym2 (Fin k)) // s ⊆ G.edgeSet ∧ (fromEdgeSet s).IsTree}) := by
  let correspondence : {T : SimpleGraph (Fin k) // T ≤ G ∧ T.IsTree} ≃
      {s : Set (Sym2 (Fin k)) // s ⊆ G.edgeSet ∧ (fromEdgeSet s).IsTree} := {
    toFun T := ⟨T.val.edgeSet,edgeSet_mono T.property.1,by simpa using T.property.2⟩
    invFun s := ⟨fromEdgeSet s.val,(fromEdgeSet_le G).mpr (fun _ h => s.property.1 h.1),s.property.2⟩
    left_inv T := Subtype.ext (fromEdgeSet_edgeSet T.val)
    right_inv s := Subtype.ext (edge_round_trip s.property.1)
  }
  exact ⟨correspondence⟩

end OMA.SpanningTreeEncoding

/-!
Cayley's formula for the complete graph on `Fin k`.

Proof: a spanning tree is encoded by its parent map towards the root (each non-root vertex points
to a neighbour strictly closer to the root). Parent maps are counted through rooted forest maps
(non-root vertices `U` pointing into `U ∪ R`, with a strictly decreasing rank), using the
first-layer recursion `F(U, R) = ∑_{A ⊆ U} |R| ^ |A| F(U - A, A)` and the binomial theorem,
giving `F(U, R) = |R| (|U| + |R|) ^ (|U| - 1)`.
-/

namespace OMA.CayleyH2Aux
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem cayley_gen (rootVertex : α) (cardAtLeastTwo : 2 ≤ Fintype.card α) :
    {T : Set (Sym2 α) | T ⊆ (⊤ : SimpleGraph α).edgeSet ∧
      (SimpleGraph.fromEdgeSet T).IsTree}.ncard =
      Fintype.card α ^ (Fintype.card α - 2) := by
  classical
  let Fo (U R : Finset α) : Finset (α → α) := by
    classical
    exact Finset.univ.filter (fun f => (∀ x, x ∉ U → f x = x) ∧ (∀ x ∈ U, f x ∈ U ∪ R) ∧
      ∃ ρ : α → ℕ, ∀ x ∈ U, ρ (f x) < ρ x)

  have mem_Fo {U R : Finset α} {f : α → α} : f ∈ Fo U R ↔
      (∀ x, x ∉ U → f x = x) ∧ (∀ x ∈ U, f x ∈ U ∪ R) ∧
        ∃ ρ : α → ℕ, ∀ x ∈ U, ρ (f x) < ρ x := by
    unfold Fo; simp

  let Pm (A R : Finset α) : Finset (α → α) := by
    classical
    exact Finset.univ.filter (fun h => (∀ x, x ∉ A → h x = x) ∧ ∀ x ∈ A, h x ∈ R)

  have mem_Pm {A R : Finset α} {h : α → α} : h ∈ Pm A R ↔
      (∀ x, x ∉ A → h x = x) ∧ ∀ x ∈ A, h x ∈ R := by
    unfold Pm; simp

  have card_Pm (A R : Finset α) : (Pm A R).card = R.card ^ A.card := by
    rw [← Finset.prod_const, ← Finset.card_pi]
    apply Finset.card_nbij' (fun h a _ => h a) (fun p x => if hx : x ∈ A then p x hx else x)
    · intro h hh
      rw [Finset.mem_coe, mem_Pm] at hh
      rw [Finset.mem_coe, Finset.mem_pi]
      intro a ha
      exact hh.2 a ha
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_pi] at hp
      rw [Finset.mem_coe, mem_Pm]
      refine ⟨fun x hx => by simp [hx], fun x hx => by simp [hx, hp x hx]⟩
    · intro h hh
      rw [Finset.mem_coe, mem_Pm] at hh
      funext x
      by_cases hx : x ∈ A
      · simp [hx]
      · simp [hx, hh.1 x hx]
    · intro p _
      funext a ha
      simp [ha]

  have exists_root {U R : Finset α} {f : α → α} (hf : f ∈ Fo U R) (hU : U.Nonempty) :
      ∃ x ∈ U, f x ∈ R := by
    rw [mem_Fo] at hf
    obtain ⟨_, hmap, ρ, hρ⟩ := hf
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image U ρ hU
    refine ⟨x, hx, ?_⟩
    rcases Finset.mem_union.mp (hmap x hx) with h | h
    · exact absurd (hmin _ h) (not_le.mpr (hρ x hx))
    · exact h

  have card_fiber {U R A : Finset α} (hUR : Disjoint U R) (hA : A ⊆ U) :
      ((Fo U R).filter (fun f => U.filter (fun x => f x ∈ R) = A)).card =
        (Fo (U \ A) A).card * R.card ^ A.card := by
    rw [← card_Pm, ← Finset.card_product]
    apply Finset.card_nbij'
      (fun f => ((fun x => if x ∈ A then x else f x), (fun x => if x ∈ A then f x else x)))
      (fun p x => if x ∈ A then p.2 x else p.1 x)
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_filter, mem_Fo] at hf
      obtain ⟨⟨hfix, hmap, ρ, hρ⟩, hfA⟩ := hf
      have hAiff : ∀ x, x ∈ A ↔ x ∈ U ∧ f x ∈ R := by
        intro x; rw [← hfA, Finset.mem_filter]
      rw [Finset.mem_coe, Finset.mem_product, mem_Fo, mem_Pm]
      refine ⟨⟨?_, ?_, ρ, ?_⟩, ?_, ?_⟩
      · intro x hx
        by_cases hxA : x ∈ A
        · simp [hxA]
        · simp only [hxA, if_false]
          apply hfix
          intro hxU
          exact hx (Finset.mem_sdiff.mpr ⟨hxU, hxA⟩)
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        simp only [hx.2, if_false]
        have h1 := hmap x hx.1
        have h2 : f x ∉ R := fun h => hx.2 ((hAiff x).mpr ⟨hx.1, h⟩)
        have h3 : f x ∈ U := by
          rcases Finset.mem_union.mp h1 with h | h
          · exact h
          · exact absurd h h2
        by_cases h4 : f x ∈ A
        · exact Finset.mem_union_right _ h4
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h3, h4⟩)
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        have := hρ x hx.1
        simp only [hx.2, if_false]
        exact this
      · intro x hx
        simp [hx]
      · intro x hx
        simp only [hx, if_true]
        exact ((hAiff x).mp hx).2
    · rintro ⟨g, h⟩ hgh
      rw [Finset.mem_coe, Finset.mem_product, mem_Fo, mem_Pm] at hgh
      obtain ⟨⟨gfix, gmap, ρ, hρ⟩, hfixh, hmaph⟩ := hgh
      rw [Finset.mem_coe, Finset.mem_filter, mem_Fo]
      refine ⟨⟨?_, ?_, fun x => if x ∈ U then ρ x + 1 else 0, ?_⟩, ?_⟩
      · intro x hx
        have hxA : x ∉ A := fun h' => hx (hA h')
        simp only [hxA, if_false]
        exact gfix x (fun h' => hx (Finset.mem_sdiff.mp h').1)
      · intro x hx
        by_cases hxA : x ∈ A
        · simp only [hxA, if_true]
          exact Finset.mem_union_right _ (hmaph x hxA)
        · simp only [hxA, if_false]
          have := gmap x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
          rcases Finset.mem_union.mp this with h' | h'
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h').1
          · exact Finset.mem_union_left _ (hA h')
      · intro x hx
        by_cases hxA : x ∈ A
        · simp only [hxA, if_true, hx]
          have hR := hmaph x hxA
          have hnU : h x ∉ U := fun h' => Finset.disjoint_left.mp hUR h' hR
          simp [hnU]
        · simp only [hxA, if_false, hx]
          have hx' : x ∈ U \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
          have := gmap x hx'
          have hgU : g x ∈ U := by
            rcases Finset.mem_union.mp this with h' | h'
            · exact (Finset.mem_sdiff.mp h').1
            · exact hA h'
          simp only [hgU, if_true]
          have := hρ x hx'
          dsimp only at this ⊢
          omega
      · ext x
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨hx, hxR⟩
          by_contra hxA
          simp only [hxA, if_false] at hxR
          have := gmap x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
          have hgU : g x ∈ U := by
            rcases Finset.mem_union.mp this with h' | h'
            · exact (Finset.mem_sdiff.mp h').1
            · exact hA h'
          exact Finset.disjoint_left.mp hUR hgU hxR
        · intro hxA
          refine ⟨hA hxA, ?_⟩
          simp only [hxA, if_true]
          exact hmaph x hxA
    · intro f _
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
    · rintro ⟨g, h⟩ hgh
      rw [Finset.mem_coe, Finset.mem_product, mem_Fo, mem_Pm] at hgh
      obtain ⟨⟨gfix, _, _⟩, hfixh, _⟩ := hgh
      ext x
      · by_cases hx : x ∈ A
        · simp only [hx, if_true]
          exact (gfix x (fun h' => (Finset.mem_sdiff.mp h').2 hx)).symm
        · simp [hx]
      · by_cases hx : x ∈ A
        · simp [hx]
        · simp only [hx, if_false]
          exact (hfixh x hx).symm

  have card_rec {U R : Finset α} (hUR : Disjoint U R) :
      (Fo U R).card = ∑ A ∈ U.powerset, (Fo (U \ A) A).card * R.card ^ A.card := by
    classical
    rw [Finset.card_eq_sum_card_fiberwise (f := fun f => U.filter (fun x => f x ∈ R))
      (t := U.powerset)]
    · apply Finset.sum_congr rfl
      intro A hA
      exact card_fiber hUR (Finset.mem_powerset.mp hA)
    · intro f _
      simp only [Finset.mem_coe, Finset.mem_powerset]
      exact Finset.filter_subset _ _

  have card_empty_roots {U : Finset α} (hU : U.Nonempty) : (Fo U (∅ : Finset α)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨x, _, hx⟩ := exists_root hf hU
    simp at hx

  have card_empty_U (R : Finset α) : (Fo (∅ : Finset α) R).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨id, ?_⟩
    ext f
    rw [mem_Fo, Finset.mem_singleton]
    constructor
    · rintro ⟨h, _⟩
      funext x
      exact h x (Finset.notMem_empty x)
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun x hx => absurd hx (Finset.notMem_empty x), fun _ => 0, fun x hx =>
        absurd hx (Finset.notMem_empty x)⟩

  let Tc (m k : ℕ) : ℕ := if m = 0 then 1 else k * (m + k) ^ (m - 1)
  have tc_formula (m k : ℕ) : Tc m k = (if m=0 then 1 else k*(m+k)^(m-1)) := rfl

  have sum_identity (n k : ℕ) :
      ∑ j ∈ range (n + 2), (n + 1).choose j • (Tc (n + 1 - j) j * k ^ j) = Tc (n + 1) k := by
    rw [Finset.sum_range_succ']
    have h0 : Tc (n + 1 - 0) 0 = 0 := by simp [Tc]
    rw [h0]
    simp only [zero_mul, smul_zero, add_zero]
    have hT : Tc (n + 1) k = k * (k + (n + 1)) ^ n := by
      rw [tc_formula, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]; ring
    rw [hT, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [smul_eq_mul]
    rcases Nat.lt_or_ge j n with hlt | hge
    · obtain ⟨d, rfl⟩ : ∃ d, n = j + d + 1 := ⟨n - j - 1, by omega⟩
      have hsub : j + d + 1 + 1 - (j + 1) = d + 1 := by omega
      have hsub2 : j + d + 1 - j = d + 1 := by omega
      rw [hsub, hsub2]
      have hTc : Tc (d + 1) (j + 1) = (j + 1) * (j + d + 1 + 1) ^ d := by
        rw [tc_formula, if_neg (Nat.succ_ne_zero d), Nat.add_sub_cancel]; ring
      rw [hTc]
      have hc := Nat.add_one_mul_choose_eq (j + d + 1) j
      calc (j + d + 1 + 1).choose (j + 1) * ((j + 1) * (j + d + 1 + 1) ^ d * k ^ (j + 1))
          = ((j + d + 1 + 1).choose (j + 1) * (j + 1)) * (j + d + 1 + 1) ^ d * k ^ (j + 1) := by
            ring
        _ = ((j + d + 1 + 1) * (j + d + 1).choose j) * (j + d + 1 + 1) ^ d * k ^ (j + 1) := by
            rw [hc]
        _ = _ := by simp only [Nat.cast_id]; ring
    · have hj : j = n := le_antisymm hjn hge
      subst hj
      simp [Tc]
      ring

  have card_Fo : ∀ m : ℕ, ∀ U R : Finset α, U.card = m → Disjoint U R →
      (Fo U R).card = Tc m R.card := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro U R hm hUR
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        rw [Finset.card_eq_zero.mp hm, card_empty_U]
        simp [Tc]
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
        rw [card_rec hUR]
        have key : ∀ A ∈ U.powerset, (Fo (U \ A) A).card * R.card ^ A.card =
            Tc (n + 1 - A.card) A.card * R.card ^ A.card := by
          intro A hA
          rw [Finset.mem_powerset] at hA
          congr 1
          rcases Finset.eq_empty_or_nonempty A with hAe | hAne
          · subst hAe
            rw [Finset.sdiff_empty, card_empty_roots hUne]
            simp [Tc]
          · have hcard : (U \ A).card = n + 1 - A.card := by
              rw [Finset.card_sdiff_of_subset hA, hm]
            apply ih (n + 1 - A.card) (by have := hAne.card_pos; omega) _ _ hcard
            exact Finset.sdiff_disjoint
        rw [Finset.sum_congr rfl key]
        rw [Finset.sum_powerset_apply_card (fun j => Tc (n + 1 - j) j * R.card ^ j), hm]
        exact sum_identity n R.card


  /- edges of a parent map -/
  let Phi (r : α) (f : α → α) : Set (Sym2 α) :=
    (fun x => s(x, f x)) '' ((univ.erase r : Finset α) : Set α)

  have injOn_edge {r : α} {f : α → α} {ρ : α → ℕ}
      (hρ : ∀ x ∈ univ.erase r, ρ (f x) < ρ x) :
      Set.InjOn (fun x => s(x, f x)) ((univ.erase r : Finset α) : Set α) := by
    intro x hx y hy hxy
    simp only [Sym2.eq_iff] at hxy
    rcases hxy with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · have a := hρ x hx
      have b := hρ y hy
      rw [h2] at a
      rw [← h1] at b
      omega

  have ncard_Phi {r : α} {f : α → α} {ρ : α → ℕ}
      (hρ : ∀ x ∈ univ.erase r, ρ (f x) < ρ x) :
      (Phi r f).ncard = Fintype.card α - 1 := by
    unfold Phi
    rw [(injOn_edge hρ).ncard_image, Set.ncard_coe_finset,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

  have exists_closer {G : SimpleGraph α} {x r : α} (h : G.Reachable x r) (hx : x ≠ r) :
      ∃ p, G.Adj x p ∧ G.dist p r < G.dist x r := by
    obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
    cases w with
    | nil => exact absurd rfl hx
    | cons hadj w' =>
      refine ⟨_, hadj, lt_of_le_of_lt (SimpleGraph.dist_le w') ?_⟩
      rw [← hw, SimpleGraph.Walk.length_cons]
      omega


  have Fo_fix {r : α} {f : α → α} (hf : f ∈ Fo (univ.erase r) {r}) : f r = r := by
    rw [mem_Fo] at hf
    exact hf.1 r (by simp)

  have Fo_rank {r : α} {f : α → α} (hf : f ∈ Fo (univ.erase r) {r}) : ∃ ρ : α → ℕ, ∀ x ∈ univ.erase r, ρ (f x) < ρ x := by
    rw [mem_Fo] at hf
    exact hf.2.2

  have Fo_ne {r : α} {f : α → α} (hf : f ∈ Fo (univ.erase r) {r}) {x : α} (hx : x ≠ r) : f x ≠ x := by
    obtain ⟨ρ, hρ⟩ := Fo_rank hf
    intro h
    have := hρ x (by simp [hx])
    rw [h] at this
    omega

  have Phi_sub_top {r : α} {f : α → α} (hf : f ∈ Fo (univ.erase r) {r}) : Phi r f ⊆ (⊤ : SimpleGraph α).edgeSet := by
    rintro e ⟨x, hx, rfl⟩
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    have hx' : x ≠ r := by simpa using hx
    exact (Fo_ne hf hx').symm

  have Phi_adj {r : α} {f : α → α} (hf : f ∈ Fo (univ.erase r) {r}) {x : α} (hx : x ≠ r) : (SimpleGraph.fromEdgeSet (Phi r f)).Adj x (f x) := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨x, by simp [hx], rfl⟩, (Fo_ne hf hx).symm⟩

  have Phi_reach {r : α} {f : α → α} (hf : f ∈ Fo (univ.erase r) {r}) (x : α) : (SimpleGraph.fromEdgeSet (Phi r f)).Reachable x r := by
    obtain ⟨ρ, hρ⟩ := Fo_rank hf
    induction hn : ρ x using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases hx : x = r
      · subst hx; rfl
      · have hlt := hρ x (by simp [hx])
        exact (Phi_adj hf hx).reachable.trans (ih _ (hn ▸ hlt) (f x) rfl)

  have Phi_tree {r : α} {f : α → α} (hf : f ∈ Fo (univ.erase r) {r}) : (SimpleGraph.fromEdgeSet (Phi r f)).IsTree := by
    have : Nonempty α := ⟨r⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun u v => (Phi_reach hf u).trans (Phi_reach hf v).symm⟩, ?_⟩
    obtain ⟨ρ, hρ⟩ := Fo_rank hf
    rw [SimpleGraph.edgeSet_fromEdgeSet, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hd : Phi r f \ Sym2.diagSet = Phi r f := by
      ext e
      refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
      have h1 := Phi_sub_top hf he
      rw [SimpleGraph.edgeSet_top] at h1
      exact h1
    rw [hd, ncard_Phi hρ]
    have : 0 < Fintype.card α := Fintype.card_pos
    omega

  have dist_dec {r : α} {f : α → α} (hf : f ∈ Fo (univ.erase r) {r}) : ∀ x ∈ univ.erase r, (SimpleGraph.fromEdgeSet (Phi r f)).dist (f x) r <
      (SimpleGraph.fromEdgeSet (Phi r f)).dist x r := by
    intro x hx
    induction hn : (SimpleGraph.fromEdgeSet (Phi r f)).dist x r using Nat.strong_induction_on
      generalizing x with
    | _ n ih =>
      have hxr : x ≠ r := by simpa using hx
      obtain ⟨p, hadj, hp⟩ := exists_closer (Phi_reach hf x) hxr
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      obtain ⟨⟨z, hz, hze⟩, _⟩ := hadj
      simp only [Sym2.eq_iff] at hze
      rcases hze with ⟨hz1, h2⟩ | ⟨hz1, h2⟩
      · subst hz1; rw [← hn, h2]; exact hp
      · subst hz1
        have := ih _ (hn ▸ hp) z hz rfl
        rw [h2] at this
        omega


  have Phi_inj {r : α} {f g : α → α} (hf : f ∈ Fo (univ.erase r) {r})
      (hg : g ∈ Fo (univ.erase r) {r}) (h : Phi r f = Phi r g) : f = g := by
    funext x
    by_cases hx : x = r
    · subst hx; rw [Fo_fix hf, Fo_fix hg]
    · have hxU : x ∈ univ.erase r := by simp [hx]
      have hmem : s(x, g x) ∈ Phi r f := by rw [h]; exact ⟨x, hxU, rfl⟩
      obtain ⟨z, hz, hze⟩ := hmem
      simp only [Sym2.eq_iff] at hze
      rcases hze with ⟨rfl, h1⟩ | ⟨hz1, h2⟩
      · exact h1
      · have a := dist_dec hf z hz
        have b := dist_dec hg x hxU
        rw [← h] at b
        rw [h2, hz1] at a
        omega

  have Phi_surj {r : α} {T : Set (Sym2 α)} (hT : T ⊆ (⊤ : SimpleGraph α).edgeSet)
      (htree : (SimpleGraph.fromEdgeSet T).IsTree) :
      ∃ f ∈ Fo (univ.erase r) {r}, Phi r f = T := by
    classical
    set G := SimpleGraph.fromEdgeSet T with hG
    have hp : ∀ x, x ≠ r → ∃ p, G.Adj x p ∧ G.dist p r < G.dist x r :=
      fun x hx => exists_closer (htree.connected.preconnected x r) hx
    let f : α → α := fun x => if h : x = r then r else Classical.choose (hp x h)
    have hfx : ∀ x (h : x ≠ r), f x = Classical.choose (hp x h) := by
      intro x h; simp [f, h]
    have hfo : f ∈ Fo (univ.erase r) {r} := by
      rw [mem_Fo]
      refine ⟨?_, ?_, fun x => G.dist x r, ?_⟩
      · intro x hx
        have : x = r := by simpa using hx
        subst this; simp [f]
      · intro x _
        by_cases h : f x = r
        · simp [h]
        · simp [h]
      · intro x hx
        have hxr : x ≠ r := by simpa using hx
        rw [hfx x hxr]
        exact (Classical.choose_spec (hp x hxr)).2
    refine ⟨f, hfo, ?_⟩
    obtain ⟨ρ, hρ⟩ := Fo_rank hfo
    apply Set.eq_of_subset_of_ncard_le
    · rintro e ⟨x, hx, rfl⟩
      have hxr : x ≠ r := by simpa using hx
      have := (Classical.choose_spec (hp x hxr)).1
      rw [← hfx x hxr, hG, SimpleGraph.fromEdgeSet_adj] at this
      exact this.1
    · rw [ncard_Phi hρ]
      have h1 := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
      rw [SimpleGraph.edgeSet_fromEdgeSet, Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h1
      have hd : T \ Sym2.diagSet = T := by
        ext e
        refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
        have h1 := hT he
        rw [SimpleGraph.edgeSet_top] at h1
        exact h1
      rw [hd] at h1
      omega
    · exact Set.toFinite T

  have hset : {T : Set (Sym2 α) | T ⊆ (⊤ : SimpleGraph α).edgeSet ∧
      (SimpleGraph.fromEdgeSet T).IsTree} =
      (Phi rootVertex) '' ((Fo (univ.erase rootVertex) {rootVertex} : Finset (α → α)) : Set (α → α)) := by
    ext T
    constructor
    · rintro ⟨hT, htree⟩
      obtain ⟨f, hf, rfl⟩ := Phi_surj (r := rootVertex) hT htree
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨Phi_sub_top hf, Phi_tree hf⟩
  rw [hset, Set.InjOn.ncard_image (fun f hf g hg h => Phi_inj hf hg h), Set.ncard_coe_finset,
    card_Fo (Fintype.card α - 1) _ _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ rootVertex),
      Finset.card_univ]) (by simp)]
  simp only [Tc, Finset.card_singleton]
  rw [if_neg (by omega), one_mul]
  congr 1
  omega

end OMA.CayleyH2Aux

/-!
# The minimum graph order along fixed-base powers
Using the bridge product and Cayley's formula, the order for exactly b^r spanning
trees is bounded above on the scale r/log r. Every graph realizing that count
also satisfies a lower bound on the same scale.
-/

namespace OMA.SpanningTreePowers
open OMA.S_oeis_a182258

private lemma large_power {b u : ℕ} (hb : 2 ≤ b) (hu : 2 ≤ u) : 3 ≤ b^u := by
  calc 3 ≤ 2^2 := by decide
       _ ≤ b^2 := Nat.pow_le_pow_left hb 2
       _ ≤ b^u := Nat.pow_le_pow_right (by omega) hu

/-- Residues are built from blocks with exponents 2 and 3; this includes base 2. -/
theorem residual_cost (bridge : (∀ x y : ℕ, 3 ≤ x → 3 ≤ y → a (x*y) ≤ a x+a y)) {b : ℕ} (hb : 2 ≤ b) :
    ∀ u : ℕ, 2 ≤ u → a (b^u) ≤ u * max (a (b^2)) (a (b^3)) := by
  let C := max (a (b^2)) (a (b^3))
  have h2 : a (b^2) ≤ C := le_max_left _ _
  have h3 : a (b^3) ≤ C := le_max_right _ _
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu
    change a (b^u) ≤ u*C
    by_cases small : u<4
    · interval_cases u <;> omega
    have ht : 2 ≤ u-2 := by omega
    have cost := bridge (b^(u-2)) (b^2) (large_power hb ht) (large_power hb le_rfl)
    have eq : b^(u-2)*b^2=b^u := by rw [←pow_add];congr 1;omega
    rw [eq] at cost
    have hi := ih (u-2) (by omega) ht
    change a (b^(u-2)) ≤ (u-2)*C at hi
    have e : u*C=(u-2)*C+2*C := by rw [←Nat.add_mul];congr 1;omega
    omega

private lemma repeated_blocks (bridge : (∀ x y : ℕ, 3 ≤ x → 3 ≤ y → a (x*y) ≤ a x+a y)) {b e t s : ℕ}
    (hb : 2 ≤ b) (he : 2 ≤ e) (ht : 2 ≤ t) (hs : a (b^e) ≤ s) (q : ℕ) :
    a (b^(q*e+t)) ≤ q*s+a (b^t) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := bridge (b^(q*e+t)) (b^e) (large_power hb (by omega)) (large_power hb he)
    have f : b^(q*e+t)*b^e=b^((q+1)*e+t) := by rw [←pow_add];congr 1;ring
    rw [f] at h
    have hq : (q+1)*s=q*s+s := Nat.succ_mul q s
    change a (b^((q+1)*e+t)) ≤ (q+1)*s+a (b^t)
    rw [hq]
    omega

private lemma square_le_exp (j : ℕ) (hj : 4 ≤ j) : j*j ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left j hj]

/-- Uniform vertex budget on every sufficiently large power of b. -/
theorem power_upper (bridge : (∀ x y : ℕ, 3 ≤ x → 3 ≤ y → a (x*y) ≤ a x+a y)) (cayley : (∀ s : ℕ, 3 ≤ s → numTrees (⊤ : SimpleGraph (Fin s)) = s^(s-2))) (b : ℕ) (hb : 2 ≤ b) :
    ∃ K : ℕ, ∀ r ≥ b^8, (Nat.log b r) * a (b^r) ≤ K*r := by
  let C := max (a (b^2)) (a (b^3))
  refine ⟨6+6*C,?_⟩
  intro r hr
  let j := (Nat.log b r)/2
  let s := b^j
  let e := j*(s-2)
  let q := (r-2)/e
  let t := (r-2)%e+2
  have hr4 : 4 ≤ r := by
    have hp := Nat.pow_le_pow_left hb 8
    omega
  have hlog := Nat.le_log_of_pow_le (show 1<b by omega) hr
  have hj : 4 ≤ j := by dsimp [j];omega
  have hjlog : Nat.log b r ≤ 3*j := by dsimp [j];omega
  have hs : 4 ≤ s :=
    (show 4 ≤ 2^2 by decide).trans ((Nat.pow_le_pow_left hb 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have he : 2 ≤ e := by dsimp [e];nlinarith [Nat.mul_le_mul_left j (show 2 ≤ s-2 by omega)]
  have ht : 2 ≤ t := by dsimp [t];omega
  have hrparts : q*e+t=r := by
    have eq := Nat.div_add_mod (r-2) e
    dsimp [q,t]
    rw [mul_comm e] at eq
    omega
  have hts : t ≤ e+1 := by
    have hl := Nat.mod_lt (r-2) (show 0<e by omega)
    dsimp [t]
    omega
  have hcl : a (b^e) ≤ s := by
    change a (b^(j*(s-2))) ≤ s
    rw [pow_mul]
    exact Nat.sInf_le ⟨⊤,cayley s (by omega)⟩
  have packed := repeated_blocks bridge hb he ht hcl q
  rw [hrparts] at packed
  have resid := residual_cost bridge hb t ht
  change a (b^t) ≤ t*C at resid
  have hcost : a (b^r) ≤ q*s+t*C := by omega
  have hs2 : s*s ≤ r := by
    have hle : j+j ≤ Nat.log b r := by dsimp [j];omega
    calc s*s = b^(j+j) := (pow_add b j j).symm
         _ ≤ b^(Nat.log b r) := Nat.pow_le_pow_right (by omega) hle
         _ ≤ r := Nat.pow_log_le_self b (by omega)
  have hj2 : j*j ≤ s := (square_le_exp j hj).trans (Nat.pow_le_pow_left hb j)
  have hjr : j ≤ r := by nlinarith
  have qt : j*(q*s) ≤ 2*r := by
    have hsdouble : s ≤ 2*(s-2) := by omega
    have prod := Nat.mul_le_mul_left (q*j) hsdouble
    have hqe : q*(j*(s-2)) ≤ r := by change q*e ≤ r;omega
    nlinarith only [prod,hqe]
  have jt : j*t ≤ 2*r := by
    have c1 := Nat.mul_le_mul_left j hts
    have c2 := Nat.mul_le_mul_right s hj2
    have c3 := Nat.mul_le_mul_left (j*j) (show s-2 ≤ s by omega)
    dsimp [e] at c1
    nlinarith only [c1,c2,c3,hs2,hjr]
  calc
    Nat.log b r * a (b^r) ≤ (3*j)*(q*s+t*C) := Nat.mul_le_mul hjlog hcost
    _ ≤ (6+6*C)*r := by nlinarith only [qt,Nat.mul_le_mul_right C jt]

theorem count_mono {k : ℕ} {G H : SimpleGraph (Fin k)} (h : G ≤ H) :
    numTrees G ≤ numTrees H := by
  unfold numTrees
  exact Set.ncard_le_ncard (fun T ht => ⟨ht.1.trans h,ht.2⟩)

/-- The matching lower bound applies to every realization of the spanning-tree count. -/
theorem power_lower (cayley : (∀ s : ℕ, 3 ≤ s → numTrees (⊤ : SimpleGraph (Fin s)) = s^(s-2))) {b r k : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin k)) (hG : numTrees G = b^r) :
    r ≤ (Nat.log b r + 1)*k := by
  have cap : b^r ≤ k^k := by
    rw [←hG]
    calc
      numTrees G ≤ numTrees (⊤ : SimpleGraph (Fin k)) := count_mono le_top
      _ = k^(k-2) := cayley k hk
      _ ≤ k^k := Nat.pow_le_pow_right (by omega) (by omega)
  by_cases big : r ≤ k
  · nlinarith
  have near := Nat.lt_pow_succ_log_self (show 1 < b by omega) r
  change r < b^(Nat.log b r+1) at near
  have hsmall : k ≤ b^(Nat.log b r+1) := by omega
  have bound := cap.trans (Nat.pow_le_pow_left hsmall k)
  rw [←pow_mul] at bound
  by_contra! hh
  exact (not_lt_of_ge bound) (Nat.pow_lt_pow_right (by omega) hh)

end OMA.SpanningTreePowers

/-!
# A reduction of the minimum-order spanning-tree conjecture

Cayley's complete graphs supply arbitrarily efficient powers of each fixed
prime. After removing those powers, an integer with only small prime divisors
has bounded size. The large factors can therefore be charged at the
prime bound, except that a remaining factor two has to be paired with a prime.
-/

namespace OMA.SpanningTreeArithmetic
open OMA.S_oeis_a182258
open Filter

/-- A complete graph of prime-power order gives an efficient single prime-power block. -/
theorem cheap_power (cayley : (∀ s : ℕ, 4 ≤ s → numTrees (⊤ : SimpleGraph (Fin s)) = s^(s-2))) {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : Nat.Prime p) :
    ∃ e : ℕ, 3 ≤ p^e ∧ ((a (p^e) : ℝ) ≤ δ*Real.log (((p^e) : ℕ) : ℝ)) := by
  have hp2 := hp.two_le
  have hl : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨j,hj⟩ := exists_nat_gt (max 4 (2/(δ*Real.log (p : ℝ))))
  have hj4 : 4 < (j : ℝ) := lt_of_le_of_lt (le_max_left _ _) hj
  have hjn : 4 < j := by exact_mod_cast hj4
  have hjratio := lt_of_le_of_lt (le_max_right _ _) hj
  have hf : 2 ≤ (j:ℝ)*(δ*Real.log (p:ℝ)) :=
    ((div_lt_iff₀ (mul_pos hδ hl)).mp hjratio).le
  let s := p^j
  have hs : 4 ≤ s := by
    have h1 : 2^2 ≤ p^2 := Nat.pow_le_pow_left hp2 2
    have h2 : p^2 ≤ p^j := Nat.pow_le_pow_right hp.pos (by omega)
    exact h1.trans h2
  have hu : a (s^(s-2)) ≤ s := Nat.sInf_le ⟨⊤,cayley s hs⟩
  have hsp : 3 ≤ s^(s-2) := by
    exact (show 3 ≤ s by omega).trans (Nat.le_pow (by omega))
  refine ⟨j*(s-2),?_,?_⟩
  · rw [pow_mul]
    exact hsp
  have hsl : Real.log ((p^(j*(s-2)) : ℕ) : ℝ) =
      (s-2 : ℕ) * ((j:ℝ)*Real.log (p:ℝ)) := by
    push_cast
    rw [Real.log_pow,Nat.cast_mul]
    ring
  have hc : (a (p^(j*(s-2))) : ℝ) ≤ s := by
    rw [pow_mul]
    exact_mod_cast hu
  have hsreal : (s : ℝ) ≤ 2*((s-2 : ℕ):ℝ) := by
    exact_mod_cast (show s ≤ 2*(s-2) by omega)
  have hprod := mul_le_mul_of_nonneg_left hf (show 0 ≤ ((s-2 : ℕ):ℝ) by positivity)
  change (a _ : ℝ) ≤ _
  rw [hsl]
  linarith only [hc,hsreal,hprod]

/-- Bounding every exponent and prime factor bounds their product. -/
theorem bounded_factors (P n : ℕ) (E : ℕ → ℕ) (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, p<P ∧ n.factorization p ≤ E p) :
    n ≤ ∏ p ∈ (Finset.range P).filter Nat.Prime, p^(E p) := by
  classical
  have sub : n.primeFactors ⊆ (Finset.range P).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h p hp).1, Nat.prime_of_mem_primeFactors hp⟩
  calc
    n = ∏ p ∈ n.primeFactors, p^(n.factorization p) := Nat.prod_primeFactors_pow_factorization hn
    _ ≤ ∏ p ∈ n.primeFactors, p^(E p) :=
      Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (h p hp).2
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' sub (by
      intro p hp _
      exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos)

/-- Every sufficiently large integer is already cheap or has a cheap factor with
a realizable remaining factor at least three. -/
theorem peel (cayley : (∀ s : ℕ, 4 ≤ s → numTrees (⊤ : SimpleGraph (Fin s)) = s^(s-2))) {δ : ℝ} (hδ : 0 < δ) (P : ℕ) (hP : 3 ≤ P)
    (large : ∀ p ≥ P, Nat.Prime p → ((a p : ℝ) ≤ δ*Real.log ((p : ℕ) : ℝ)) ∧ ((a (2*p) : ℝ) ≤ δ*Real.log (((2*p) : ℕ) : ℝ))) :
    ∃ B : ℕ, ∀ n > B, ((a n : ℝ) ≤ δ*Real.log ((n : ℕ) : ℝ)) ∨
      ∃ d t : ℕ, 3 ≤ d ∧ 3 ≤ t ∧ t < n ∧ n = d*t ∧ ((a d : ℝ) ≤ δ*Real.log ((d : ℕ) : ℝ)) := by
  classical
  have ex (p : ℕ) : ∃ e : ℕ, p.Prime → 3 ≤ p^e ∧ ((a (p^e) : ℝ) ≤ δ*Real.log (((p^e) : ℕ) : ℝ)) := by
    by_cases hp : p.Prime
    · obtain ⟨e,he⟩ := cheap_power cayley hδ hp
      exact ⟨e,fun _ => he⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose E hE using ex
  let B := ∏ p ∈ (Finset.range P).filter Nat.Prime, p^(E p)
  let M := (Finset.range P).sup (fun p => p^(E p))
  refine ⟨2*(B+M+1),?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have pick : ∃ p ∈ n.primeFactors, P ≤ p ∨ E p ≤ n.factorization p := by
    by_contra! fail
    have bound := bounded_factors P n E hn0 (fun p hp => ⟨(fail p hp).1,(fail p hp).2.le⟩)
    change n ≤ B at bound
    omega
  obtain ⟨p,hpn,choice⟩ := pick
  have hp := Nat.prime_of_mem_primeFactors hpn
  by_cases hpL : P ≤ p
  · have pp := large p hpL hp
    obtain ⟨t,ht⟩ := Nat.dvd_of_mem_primeFactors hpn
    have p3 : 3 ≤ p := by omega
    by_cases ht3 : 3 ≤ t
    · right
      exact ⟨p,t,p3,ht3, by rw [ht]; nlinarith [Nat.mul_le_mul_right t p3],ht,pp.1⟩
    · left
      interval_cases t <;> simp_all [mul_comm]
  · have hpE := choice.resolve_left hpL
    have hM : p^(E p) ≤ M :=
      Finset.le_sup (f := fun q => q^(E q)) (Finset.mem_range.mpr (show p<P by omega))
    obtain ⟨t,ht⟩ := (hp.pow_dvd_iff_le_factorization hn0).mpr hpE
    obtain ⟨hd,hdcheap⟩ := hE p hp
    have ht3 : 3 ≤ t := by
      by_contra! hh
      have hh' : t ≤ 2 := by omega
      have ht' := Nat.mul_le_mul_left (p^(E p)) hh'
      omega
    exact Or.inr ⟨_,t,hd,ht3,by rw [ht]; nlinarith [Nat.mul_le_mul_right t hd],ht,hdcheap⟩

/-- The bounded residual factor costs a single constant, independent of the factor count. -/
theorem affine_bound (bridge : (∀ x y : ℕ, 3 ≤ x → 3 ≤ y → a (x*y) ≤ a x+a y)) (cayley : (∀ s : ℕ, 4 ≤ s → numTrees (⊤ : SimpleGraph (Fin s)) = s^(s-2))) (primes : OMA.R_oeis_a182258_R1.H1) (twice : OMA.R_oeis_a182258_R1.H2)
    {δ : ℝ} (hδ : 0<δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (a n:ℝ) ≤ δ*Real.log (n:ℝ)+C := by
  classical
  obtain ⟨P,hP⟩ := primes δ hδ
  obtain ⟨Q,hQ⟩ := twice δ hδ
  obtain ⟨B,hB⟩ := peel cayley hδ (max 3 (max P Q)) (le_max_left _ _)
    (fun p hp pp => ⟨hP _ (by omega) pp,hQ _ (by omega) pp⟩)
  let C := (Finset.range (B+1)).sup a
  refine ⟨C,by positivity,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have log0 : 0 ≤ Real.log (n:ℝ) := by
      by_cases h : n=0
      · simp [h]
      · exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h))
    by_cases small : n ≤ B
    · have h : a n ≤ C := Finset.le_sup (Finset.mem_range.mpr (by omega))
      have h' : (a n:ℝ) ≤ C := by exact_mod_cast h
      linarith [mul_nonneg hδ.le log0]
    rcases hB n (by omega) with alone|⟨d,t,hd,ht,htn,eq,cheap⟩
    · exact le_add_of_le_of_nonneg alone (by positivity)
    · have via : (a (d*t) : ℝ) ≤ (a d : ℝ) + (a t : ℝ) := by exact_mod_cast bridge d t hd ht
      have logs : Real.log (n:ℝ)=Real.log (d:ℝ)+Real.log (t:ℝ) := by
        rw [eq,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      rw [← eq] at via
      change (a d:ℝ) ≤ _ at cheap
      linarith [ih t htn,cheap,via,congrArg (fun x : ℝ => δ*x) logs]

theorem bound_from_primes : (∀ x y : ℕ, 3 ≤ x → 3 ≤ y → a (x*y) ≤ a x+a y) → (∀ s : ℕ, 4 ≤ s → numTrees (⊤ : SimpleGraph (Fin s)) = s^(s-2)) → OMA.R_oeis_a182258_R1.H1 → OMA.R_oeis_a182258_R1.H2 → type_of% @OMA.S_oeis_a182258.main := by
  intro bridge cayley primes twice
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have h : 0 < ε/2 := by positivity
  obtain ⟨C,_,bound⟩ := affine_bound bridge cayley primes twice h
  have logs : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [logs.eventually_ge_atTop (C/(ε/2)), Filter.eventually_ge_atTop (1:ℕ)] with n hn h1
  have hC := (div_le_iff₀ h).mp hn
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast h1)
  simp only [Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg (show (0:ℝ) ≤ (a n:ℝ) by positivity)]
  linarith [bound n]

end OMA.SpanningTreeArithmetic


namespace OMA.SpanningTreeCounts
open OMA.S_oeis_a182258

/-- Cayley's exact count in the OEIS entry's graph-based representation. -/
theorem cayley (k : ℕ) (hk : 3 ≤ k) :
    numTrees (⊤ : SimpleGraph (Fin k)) = k^(k-2) := by
  have h := OMA.CayleyH2Aux.cayley_gen (α := Fin k) ⟨0,by omega⟩
    (by rw [Fintype.card_fin];omega)
  rw [Fintype.card_fin] at h
  exact (Nat.card_congr (Classical.choice (OMA.SpanningTreeEncoding.treeEquiv (⊤ : SimpleGraph (Fin k))))).trans h

/-- Along every fixed-base progression b^r the upper and lower vertex budgets
agree in order. The base may be composite and includes b=2. -/
theorem sharp_power_bounds (b : ℕ) (hb : 2 ≤ b) :
    ∃ K : ℕ, ∀ r ≥ b^8,
      r ≤ (Nat.log b r+1)*a (b^r) ∧ (Nat.log b r)*a (b^r) ≤ K*r := by
  obtain ⟨K,hK⟩ := OMA.SpanningTreePowers.power_upper OMA.SpanningTreeBridge.product_bound cayley b hb
  refine ⟨K,?_⟩
  intro r hr
  have hr2 : 2 ≤ r := by have h := Nat.pow_le_pow_left hb 8;omega
  have hn : 3 ≤ b^r := (show 3 ≤ 2^2 by decide).trans
    ((Nat.pow_le_pow_left hb 2).trans (Nat.pow_le_pow_right (by omega) hr2))
  obtain ⟨G,hG⟩ := OMA.SpanningTreeBridge.minimizer _ hn
  exact ⟨OMA.SpanningTreePowers.power_lower cayley hb (OMA.SpanningTreeBridge.vertices_ge_three G hn hG) G hG,
    hK r hr⟩

end OMA.SpanningTreeCounts

namespace OMA.R_oeis_a182258_R1
open OMA.S_oeis_a182258

theorem converse (h : type_of% @OMA.S_oeis_a182258.main) : H1 ∧ H2 := by
  have threshold (δ : ℝ) (hδ : 0<δ) :
      ∃ N : ℕ, ∀ n ≥ N, 1≤n → (a n:ℝ) ≤ δ*Real.log (n:ℝ) := by
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (Asymptotics.isLittleO_iff.mp h hδ)
    refine ⟨N,?_⟩
    intro n hn hn1
    have hl := Real.log_nonneg (show 1≤(n:ℝ) by exact_mod_cast hn1)
    simpa only [Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg (show 0≤(a n:ℝ) by positivity)] using hN n hn
  constructor
  · intro δ hδ
    obtain ⟨N,hN⟩ := threshold δ hδ
    exact ⟨N,fun p hp pp => hN p hp pp.one_lt.le⟩
  · intro δ hδ
    obtain ⟨N,hN⟩ := threshold δ hδ
    exact ⟨N,fun p hp pp => hN (2*p) (by omega) (by have := pp.pos;omega)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182258.main := by
  intro primes doubled
  exact OMA.SpanningTreeArithmetic.bound_from_primes OMA.SpanningTreeBridge.product_bound
    (fun k hk => OMA.SpanningTreeCounts.cayley k (by omega)) primes doubled

end OMA.R_oeis_a182258_R1
