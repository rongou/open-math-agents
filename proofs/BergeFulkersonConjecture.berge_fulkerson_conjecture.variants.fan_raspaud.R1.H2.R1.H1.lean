import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H2_R1

/-!
# Avoiding four edges of a perfect matching in a cubic graph

The weighted Tutte argument works for arbitrary finite graphs of even order.
For cubic graphs, capacities one on a chosen perfect matching and two off it
give degree five. An odd three-edge cut must contain at most one matching edge;
larger odd cuts automatically have capacity at least five.

The unweighted cut identities are adapted from the merged Fan–Raspaud R2
reduction in this repository. Its unweighted argument avoids two arbitrary edges.
Here an odd Tutte obstruction exceeds the size of its vertex set by at least two;
its capacity deficit is at least twice the weighted degree.
-/

open SimpleGraph BergeFulkersonConjecture
open scoped Classical BigOperators

namespace WeightedMatching

/-- Each crossing edge is oriented out of the indicated shore. -/
noncomputable def boundary {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Set V) :
    Finset (V × V) :=
  Finset.univ.filter fun p => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2

private lemma edges_mem {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (p : V × V) :
    p ∈ ((A ×ˢ B).filter fun p => G.Adj p.1 p.2) ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 := by
  simp [Finset.mem_product, and_assoc]

private lemma edges_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (((A ×ˢ B).filter fun p => G.Adj p.1 p.2)).card = ∑ x ∈ A, (G.neighborFinset x ∩ B).card := by
  have hproj : (↑(((A ×ˢ B).filter fun p => G.Adj p.1 p.2)) : Set (V × V)).MapsTo Prod.fst ↑A :=
    fun p hp => ((edges_mem G A B p).mp hp).1
  rw [Finset.card_eq_sum_card_fiberwise hproj]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.card_nbij' Prod.snd (fun y => (x, y))
  · intro p hp
    obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hb, hadj⟩ := (edges_mem G A B p).mp hmem
    exact Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset x p.2).mpr (heq ▸ hadj), hb⟩
  · intro y hy
    obtain ⟨hn, hb⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr
      ⟨(edges_mem G A B (x, y)).mpr ⟨hx, hb, (G.mem_neighborFinset x y).mp hn⟩, rfl⟩
  · intro p hp
    exact Prod.ext ((Finset.mem_filter.mp hp).2.symm) rfl
  · intro y _
    rfl

private lemma cut_mem {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Set V) (p : V × V) :
    p ∈ (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2) ↔ p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 := by
  simp

private lemma cut_balance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : IsCubic G)
    (A : Set V) :
    3 * A.ncard = 2 * (G.induce A).edgeFinset.card + ((Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2)).card := by
  let inside (v : V) := (G.neighborFinset v ∩ A.toFinset).card
  let outside (v : V) := (G.neighborFinset v ∩ Aᶜ.toFinset).card
  have hsplit (v : V) : inside v + outside v = G.degree v := by
    have hI : G.neighborFinset v ∩ A.toFinset = (G.neighborFinset v).filter (· ∈ A) := by
      ext w
      simp
    have hO : G.neighborFinset v ∩ Aᶜ.toFinset = (G.neighborFinset v).filter (· ∉ A) := by
      ext w
      simp
    dsimp [inside, outside]
    rw [hI, hO, Finset.card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree]
  have hinside (v : A) : inside v = (G.induce A).degree v := by
    calc
      inside v = (((G.induce A).neighborFinset v).map
          (Function.Embedding.subtype (· ∈ A))).card :=
        congrArg Finset.card (G.map_neighborFinset_induce v).symm
      _ = _ := by rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
  have hInSum : (∑ v ∈ A.toFinset, inside v) = 2 * (G.induce A).edgeFinset.card := by
    rw [← Finset.sum_set_coe A]
    calc
      (∑ v : A, inside v) = ∑ v : A, (G.induce A).degree v :=
        Finset.sum_congr rfl (fun v _ => hinside v)
      _ = _ := (G.induce A).sum_degrees_eq_twice_card_edges
  calc
    3 * A.ncard = ∑ v ∈ A.toFinset, G.degree v := by
      rw [Set.ncard_eq_toFinset_card' A]
      simp [show ∀ v : V, G.degree v = 3 from hcubic, Nat.mul_comm]
    _ = ∑ v ∈ A.toFinset, (inside v + outside v) :=
      Finset.sum_congr rfl (fun v _ => (hsplit v).symm)
    _ = _ := by
      have hcutEq : (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2) =
          ((A.toFinset ×ˢ Aᶜ.toFinset).filter fun p => G.Adj p.1 p.2) := by
        ext p
        simp [Finset.mem_product, and_assoc]
      rw [Finset.sum_add_distrib, hInSum, hcutEq, edges_count]

private lemma cut_not_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbridge : G.IsBridgeless) (A : Set V) :
    ((Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2)).card ≠ 1 := by
  intro hcard
  obtain ⟨⟨x, y⟩, hsingle⟩ := Finset.card_eq_one.mp hcard
  have hxy : (x, y) ∈ (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2) := by rw [hsingle]; simp
  obtain ⟨hxA, hyA, ha⟩ := (cut_mem G A (x, y)).mp hxy
  apply hbridge s(x, y) (show s(x, y) ∈ G.edgeSet from ha)
  rw [SimpleGraph.isBridge_iff]
  intro hReach
  let D := G.deleteEdges ({s(x, y)} : Set (Sym2 V))
  have hclosed {a b : V} (hA : a ∈ A) (hab : D.Adj a b) : b ∈ A := by
    by_contra hB
    obtain ⟨habG, hne⟩ := SimpleGraph.deleteEdges_adj.mp hab
    have habCut := (cut_mem G A (a, b)).mpr ⟨hA, hB, habG⟩
    rw [hsingle] at habCut
    have heq : (a, b) = (x, y) := Finset.mem_singleton.mp habCut
    exact hne (by rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]; simp)
  have hwalk {a b : V} (p : D.Walk a b) : a ∈ A → b ∈ A := by
    induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun ha => ih (hclosed ha hadj)
  obtain ⟨p⟩ := hReach
  exact hyA (hwalk p hxA)

private lemma cut_min {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : IsCubic G)
    (hbridge : G.IsBridgeless) (A : Set V) (hOdd : Odd A.ncard) :
    3 ≤ ((Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2)).card := by
  obtain ⟨a, ha⟩ := hOdd
  have hbalance := cut_balance G hcubic A
  have hsingle := cut_not_singleton G hbridge A
  omega

/-- A cubic graph has an even number of vertices. -/
private lemma even_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : IsCubic G) :
    Even (Fintype.card V) := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [show ∀ v : V, G.degree v = 3 from hcubic, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at h
  rw [Nat.even_iff]
  omega

/-- The capacity of a set of oriented edges. The weight belongs to the unordered edge. -/
def capacity {V : Type*} (w : Sym2 V → ℕ) (s : Finset (V × V)) : ℕ :=
  ∑ p ∈ s, w s(p.1, p.2)

private theorem incoming_mass {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (U : Set V) (k : ℕ)
    (degree : ∀ y, ∑ x ∈ G.neighborFinset y, w s(y, x) = k) :
    capacity w (U.toFinset.biUnion fun y => (G.neighborFinset y).image fun x => (x, y)) =
      k * U.ncard := by
  classical
  let into (y : V) := (G.neighborFinset y).image fun x => (x, y)
  have dis : (U.toFinset : Set V).PairwiseDisjoint into := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro p hp hq
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, _, eq⟩ := Finset.mem_image.mp hq
    exact ne (congrArg Prod.snd eq).symm
  change capacity w (U.toFinset.biUnion into) = _
  unfold capacity
  rw [Finset.sum_biUnion dis]
  calc
    _ = ∑ _ ∈ U.toFinset, k := by
      apply Finset.sum_congr rfl
      intro y _
      unfold into
      rw [Finset.sum_image (fun _ _ _ _ eq => congrArg Prod.fst eq)]
      simpa [Sym2.eq_swap] using degree y
    _ = k * U.ncard := by simp [Set.ncard_eq_toFinset_card', Nat.mul_comm]

private theorem forbidden_mass {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℕ) (F : Finset (Sym2 V)) :
    capacity w (Finset.univ.filter fun p : V × V => s(p.1, p.2) ∈ F) ≤
      2 * ∑ e ∈ F, w e := by
  classical
  let X := Finset.univ.filter fun p : V × V => s(p.1, p.2) ∈ F
  let edge (p : V × V) := s(p.1, p.2)
  have maps : ∀ p ∈ X, edge p ∈ F := fun _ hp => (Finset.mem_filter.mp hp).2
  change (∑ p ∈ X, w (edge p)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to maps, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have count : (X.filter fun p => edge p = e).card ≤ 2 := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      apply le_trans (Finset.card_le_card (t := {(a,b),(b,a)}) ?_) Finset.card_le_two
      intro p hp
      have eq : s(p.1, p.2) = s((a,b).1, (a,b).2) := (Finset.mem_filter.mp hp).2
      rw [Sym2.mk_eq_mk_iff] at eq
      rcases eq with h | h <;> simp [h]
  calc
    _ = (X.filter fun p => edge p = e).card * w e :=
      Finset.sum_const_nat fun p hp => congrArg w (Finset.mem_filter.mp hp).2
    _ ≤ _ := Nat.mul_le_mul_right _ count

/-- Deleting a set of total weight strictly less than the common weighted degree
preserves a perfect matching whenever every odd cut has at least that capacity. -/
theorem weighted_avoid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (even : Even (Fintype.card V))
    (w : Sym2 V → ℕ) (k : ℕ)
    (degree : ∀ y, ∑ x ∈ G.neighborFinset y, w s(y, x) = k)
    (cuts : ∀ A : Set V, Odd A.ncard → k ≤ capacity w (boundary G A))
    (F : Finset (Sym2 V)) (budget : ∑ e ∈ F, w e < k) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ e ∈ F, e ∉ M.edgeSet := by
  classical
  let G' := G.deleteEdges (F : Set (Sym2 V))
  have pm : ∃ M : G'.Subgraph, M.IsPerfectMatching := by
    apply (SimpleGraph.tutte (G := G')).mpr
    intro U bad
    let D := (⊤ : G'.Subgraph).deleteVerts U
    let C := D.coe
    let part (c : C.ConnectedComponent) : Set V := Subtype.val '' c.supp
    let O := C.oddComponents.toFinset
    let cut (c : C.ConnectedComponent) := boundary G (part c)
    let X := Finset.univ.filter fun p : V × V => s(p.1, p.2) ∈ F
    let incoming := U.toFinset.biUnion fun y => (G.neighborFinset y).image fun x => (x, y)
    have outside (v : V) : v ∈ D.verts ↔ v ∉ U := by simp [D]
    have dis : (O : Set C.ConnectedComponent).PairwiseDisjoint cut := by
      intro c _ d _ hne
      apply Finset.disjoint_left.mpr
      intro p h₁ h₂
      obtain ⟨a, ha, eq⟩ := (Finset.mem_filter.mp h₁).2.1
      obtain ⟨b, hb, eq'⟩ := (Finset.mem_filter.mp h₂).2.1
      have same : a = b := Subtype.val_injective (eq.trans eq'.symm)
      exact hne (ConnectedComponent.eq_of_common_vertex ha (same ▸ hb))
    have sub : O.biUnion cut ⊆ incoming ∪ X := by
      intro p hp
      obtain ⟨c, _, he⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hx, hy, adj⟩ := (Finset.mem_filter.mp he).2
      by_cases removed : s(p.1, p.2) ∈ F
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, removed⟩)
      · have hu : p.2 ∈ U := by
          by_contra hn
          apply hy
          refine ConnectedComponent.mem_coe_supp_of_adj hx ((outside _).mpr hn) ?_
          obtain ⟨v, _, eq⟩ := hx
          exact Subgraph.deleteVerts_adj.mpr ⟨by simp, (outside _).mp (eq ▸ v.property),
            by simp, hn, SimpleGraph.deleteEdges_adj.mpr ⟨adj, removed⟩⟩
        apply Finset.mem_union_left
        apply Finset.mem_biUnion.mpr
        exact ⟨p.2, Set.mem_toFinset.mpr hu, Finset.mem_image.mpr
          ⟨p.1, (G.mem_neighborFinset _ _).mpr adj.symm, rfl⟩⟩
    have lower : k * O.card ≤ capacity w (O.biUnion cut) := by
      unfold capacity
      rw [Finset.sum_biUnion dis]
      calc
        k * O.card = ∑ _ ∈ O, k := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun c hc => cuts _ (by
          have odd : Odd c.supp.ncard := (Set.mem_toFinset (s := C.oddComponents) (a := c)).mp hc
          simpa [part, Set.ncard_image_of_injective _ Subtype.val_injective] using odd)
    have upper : capacity w (O.biUnion cut) ≤ capacity w incoming + capacity w X := by
      apply (Finset.sum_le_sum_of_subset (f := fun p : V × V => w s(p.1, p.2)) sub).trans
      have eq := Finset.sum_union_inter (s₁ := incoming) (s₂ := X) (f := fun p => w s(p.1, p.2))
      unfold capacity
      omega
    have total := lower.trans upper
    rw [show capacity w incoming = k * U.ncard from incoming_mass G w U k degree] at total
    have lost : capacity w X < 2 * k := (forbidden_mass w F).trans_lt (by omega)
    have tooMany : U.ncard + 2 ≤ O.card := by
      have count : C.oddComponents.ncard = O.card := Set.ncard_eq_toFinset_card' _
      change U.ncard < C.oddComponents.ncard at bad
      rw [count] at bad
      have parity := odd_ncard_oddComponents (G := C)
      have size : Nat.card D.verts = Fintype.card V - U.ncard := by
        rw [Nat.card_coe_set_eq, show D.verts = Set.univ \ U by simp [D],
          Set.ncard_sdiff (Set.subset_univ U), Set.ncard_univ, Nat.card_eq_fintype_card]
      have u_le : U.ncard ≤ Fintype.card V := by
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
        exact Set.ncard_le_ncard (Set.subset_univ U)
      rw [size, count, Nat.odd_iff, Nat.odd_iff] at parity
      rw [Nat.even_iff] at even
      omega
    have mul := Nat.mul_le_mul_left k tooMany
    rw [Nat.mul_add, Nat.mul_comm k 2] at mul
    omega
  obtain ⟨M, hm⟩ := pm
  let lift : G.Subgraph :=
    { verts := M.verts, Adj := M.Adj, symm := M.symm, edge_vert := M.edge_vert
      adj_sub := fun h => (SimpleGraph.deleteEdges_adj.mp (M.adj_sub h)).1 }
  refine ⟨lift, Subgraph.isPerfectMatching_iff.mpr (Subgraph.isPerfectMatching_iff.mp hm), ?_⟩
  intro e he hmem
  have hg : e ∈ G'.edgeSet := M.edgeSet_subset hmem
  rw [SimpleGraph.edgeSet_deleteEdges] at hg
  exact hg.2 he

private theorem two_weight {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∑ i ∈ s, if p i then 1 else 2) + (s.filter p).card = 2 * s.card := by
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ ∈ s, (2 : ℕ) := Finset.sum_congr rfl fun i _ => by by_cases h : p i <;> simp [h]
    _ = _ := by simp [Nat.mul_comm]

/-- Count edges inside a chosen matching once and the remaining edges twice.
Any set of total weight at most four is simultaneously avoidable. -/
theorem avoid_weight_lt_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cubic : IsCubic G)
    (bridgeless : G.IsBridgeless) (P : G.Subgraph) (hP : P.IsPerfectMatching)
    (tight : ∀ A : Set V, Odd A.ncard → (boundary G A).card = 3 →
      ((boundary G A).filter fun p => s(p.1, p.2) ∈ P.edgeSet).card ≤ 1)
    (F : Finset (Sym2 V)) (budget : (∑ e ∈ F, if e ∈ P.edgeSet then 1 else 2) < 5) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ e ∈ F, e ∉ M.edgeSet := by
  classical
  let w (e : Sym2 V) : ℕ := if e ∈ P.edgeSet then 1 else 2
  apply weighted_avoid G (even_card G cubic) w 5
  · intro v
    obtain ⟨z, hz, uniq⟩ := Subgraph.isPerfectMatching_iff.mp hP v
    have single : ((G.neighborFinset v).filter fun x => s(v, x) ∈ P.edgeSet) = {z} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Subgraph.mem_edgeSet]
      constructor
      · exact fun h => uniq x h.2
      · rintro rfl
        exact ⟨(G.mem_neighborFinset _ _).mpr (P.adj_sub hz), hz⟩
    have calcDeg := two_weight (G.neighborFinset v) fun x => s(v, x) ∈ P.edgeSet
    rw [single, Finset.card_singleton, G.card_neighborFinset_eq_degree, cubic v] at calcDeg
    dsimp only [w]
    omega
  · intro A odd
    let S := boundary G A
    have calcCut := two_weight S fun p => s(p.1, p.2) ∈ P.edgeSet
    have minimum : 3 ≤ S.card := cut_min G cubic bridgeless A odd
    have balance : 3 * A.ncard = 2 * (G.induce A).edgeFinset.card + S.card := cut_balance G cubic A
    change 5 ≤ ∑ p ∈ S, if s(p.1, p.2) ∈ P.edgeSet then 1 else 2
    by_cases three : S.card = 3
    · have bound := tight A odd three
      change (S.filter fun p => s(p.1, p.2) ∈ P.edgeSet).card ≤ 1 at bound
      omega
    · have bound := Finset.card_filter_le S (fun p => s(p.1, p.2) ∈ P.edgeSet)
      obtain ⟨m, hm⟩ := odd
      omega
  · exact budget

/-- In particular, any four prescribed edges of the matching can all be omitted. -/
theorem avoid_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cubic : IsCubic G)
    (bridgeless : G.IsBridgeless) (P : G.Subgraph) (hP : P.IsPerfectMatching)
    (tight : ∀ A : Set V, Odd A.ncard → (boundary G A).card = 3 →
      ((boundary G A).filter fun p => s(p.1, p.2) ∈ P.edgeSet).card ≤ 1)
    (F : Finset (Sym2 V)) (subset : ↑F ⊆ P.edgeSet) (small : F.card ≤ 4) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ e ∈ F, e ∉ M.edgeSet := by
  apply avoid_weight_lt_five G cubic bridgeless P hP tight
  have mass : (∑ e ∈ F, if e ∈ P.edgeSet then 1 else 2) = F.card := by
    simpa using (Finset.sum_const_nat (m := 1) (f := fun e => if e ∈ P.edgeSet then 1 else 2)
      (fun e he => if_pos (subset he)))
  omega

/-- If a three-edge cut isolates a vertex on either shore, every perfect
matching crosses that cut at most once. -/
theorem tight_of_trivial_shores {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : G.Subgraph) (hP : P.IsPerfectMatching)
    (A : Set V) (shore : A.ncard ≤ 1 ∨ Aᶜ.ncard ≤ 1) :
    ((boundary G A).filter fun p => s(p.1, p.2) ∈ P.edgeSet).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd
  obtain ⟨cut₁, e₁⟩ := Finset.mem_filter.mp hab
  obtain ⟨cut₂, e₂⟩ := Finset.mem_filter.mp hcd
  obtain ⟨left₁, right₁, _⟩ := (Finset.mem_filter.mp cut₁).2
  obtain ⟨left₂, right₂, _⟩ := (Finset.mem_filter.mp cut₂).2
  have ab : P.Adj a b := P.mem_edgeSet.mp e₁
  have cd : P.Adj c d := P.mem_edgeSet.mp e₂
  rcases shore with hs | hs
  · have eq : a = c := (Set.ncard_le_one_iff_subsingleton.mp hs) left₁ left₂
    subst c
    exact Prod.ext rfl ((Subgraph.isPerfectMatching_iff.mp hP a).unique ab cd)
  · have eq : b = d := (Set.ncard_le_one_iff_subsingleton.mp hs) right₁ right₂
    subst d
    exact Prod.ext ((Subgraph.isPerfectMatching_iff.mp hP b).unique (P.adj_symm ab) (P.adj_symm cd)) rfl

end WeightedMatching

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H2_R1.H1 := by
  classical
  intro V _ _ G _ cubic bridgeless P Q hP _ cuts small
  have res := WeightedMatching.avoid_four G cubic bridgeless P hP cuts
    (P.edgeSet ∩ Q.edgeSet).toFinset (by simp) (by rwa [← Set.ncard_eq_toFinset_card'])
  simpa using res
